(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Single-session incremental Abella prover worker for [abella_mcp]. *)

open Abella_lib
open Extensions

module J = Yojson.Safe

(* Incremental session cache *)

type warning_item = {
  line : int ;
  col : int ;
  command : string ;
  message : string ;
  tactic_line : int option ;
  tactic_col : int option ;
}

type executed_cmd = {
  chunk : Session.command_chunk ;
  warnings : warning_item list ;
  interaction : J.t option ;
}

type cache = {
  mutable initialized : bool ;
  mutable path : string ;
  mutable strict : bool ;
  mutable name_mode : Session.name_mode ;
  mutable skip_to : Session.skip_target option ;
  mutable stop_after_target : bool ;
  mutable has_interactions : bool ;
  mutable executed : executed_cmd list ;
}

let cache : cache = {
  initialized = false ;
  path = "" ;
  strict = false ;
  name_mode = `relaxed ;
  skip_to = None ;
  stop_after_target = false ;
  has_interactions = false ;
  executed = [] ;
}

let reset_cache () =
  cache.initialized <- false ;
  cache.path <- "" ;
  cache.strict <- false ;
  cache.name_mode <- `relaxed ;
  cache.skip_to <- None ;
  cache.stop_after_target <- false ;
  cache.has_interactions <- false ;
  cache.executed <- []

let normalize_newlines text =
  let buf = Buffer.create (String.length text) in
  let len = String.length text in
  let rec loop i =
    if i < len then begin
      if text.[i] = '\r' then begin
        Buffer.add_char buf '\n' ;
        loop (if i + 1 < len && text.[i + 1] = '\n' then i + 2 else i + 1)
      end else begin
        Buffer.add_char buf text.[i] ;
        loop (i + 1)
      end
    end
  in
  loop 0 ;
  Buffer.contents buf

let read_file path =
  let ch = Stdlib.open_in_bin (Extensions.Filename.long_path path) in
  Fun.protect
    ~finally:(fun () -> Stdlib.close_in ch)
    (fun () ->
      let len = in_channel_length ch in
      (* Clients hold LF-normalized text; report offsets against
         that, not against CRLF bytes on disk. *)
      normalize_newlines (really_input_string ch len))

let is_undo_or_reset (c : Session.command_chunk) =
  let s = String.trim c.text in
  s = "#back" || s = "#reset" || s = "undo."

let common_prefix_len
    (a : executed_cmd list)
    (b : Session.command_chunk list) =
  let rec loop n xs ys =
    match xs, ys with
    | x :: xs', y :: ys'
      when x.chunk.Session.text = y.Session.text
           && x.chunk.Session.start = y.Session.start
           && not (is_undo_or_reset x.chunk) ->
        loop (n + 1) xs' ys'
    | _ -> n
  in
  loop 0 a b

let take n lst =
  let rec loop acc k = function
    | _ when k <= 0 -> List.rev acc
    | [] -> List.rev acc
    | x :: xs -> loop (x :: acc) (k - 1) xs
  in
  loop [] n lst

let extract_error_message (msgs : Json.t list) =
  let errs =
    List.filter_map
      (function
        | `Assoc fields -> begin
            match List.assoc_opt "type" fields,
                  List.assoc_opt "severity" fields,
                  List.assoc_opt "message" fields with
            | Some (`String "system_message"),
              Some (`String "error"),
              Some (`String m) -> Some m
            | _ -> None
          end
        | _ -> None)
      msgs
  in
  match errs with
  | [] -> "Command failed"
  | _ -> String.concat "\n" errs

let extract_messages_text (msgs : Json.t list) =
  List.filter_map
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"), Some (`String m) -> Some m
          | _ -> None
        end
      | _ -> None)
    msgs

let extract_warnings ?probe_line (c : Session.command_chunk)
    (msgs : Json.t list) =
  let chunk_line = c.Session.start.line in
  let chunk_col = c.Session.start.offset - c.Session.start.bol + 1 in
  let (line, tactic_line, tactic_col) =
    match probe_line with
    | None -> (chunk_line, None, None)
    | Some base -> (base + chunk_line - 1, Some chunk_line, Some chunk_col)
  in
  let command = String.trim c.Session.text in
  List.filter_map
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"), Some (`String m) ->
              let trimmed = String.trim m in
              if String.starts_with ~prefix:"Warning:" trimmed then
                Some {
                  line ; col = chunk_col ; command ; message = trimmed ;
                  tactic_line ; tactic_col ;
                }
              else None
          | _ -> None
        end
      | _ -> None)
    msgs

let warning_to_json (w : warning_item) : J.t =
  let base = [
    "line", `Int w.line ;
    "col", `Int w.col ;
    "command", `String w.command ;
    "message", `String w.message ;
  ] in
  let tactic_origin =
    match w.tactic_line, w.tactic_col with
    | Some tactic_line, Some tactic_col ->
        ["tactic_line", `Int tactic_line ; "tactic_col", `Int tactic_col]
    | _ -> []
  in
  `Assoc (base @ tactic_origin)

let cached_warnings () =
  List.concat_map (fun e -> e.warnings) cache.executed

let cached_interactions () =
  List.filter_map (fun e -> e.interaction) cache.executed

(* The driver reports how a proof ended as a system message. Distinguish
   aborted and skipped proofs from completed ones in interaction traces. *)
let proof_end_status (messages : J.t list) =
  let has_text text =
    List.exists
      (function
        | `Assoc fields -> begin
            match List.assoc_opt "type" fields,
                  List.assoc_opt "message" fields with
            | Some (`String "system_message"), Some (`String s) -> s = text
            | _ -> false
          end
        | _ -> false)
      messages
  in
  if has_text "Proof ABORTED" then "aborted"
  else if has_text "Proof completed *** USING skip ***" then "skipped"
  else "completed"

let record_interaction (c : Session.command_chunk) ~was_in_proof ~prev_thm
    ~messages =
  let now_in_proof = Session.in_proof () in
  if not was_in_proof && not now_in_proof then None
  else
    let thm =
      match Session.current_theorem () with
      | Some t -> Some t
      | None -> prev_thm
    in
    let base = [
      "line", `Int c.Session.start.line ;
      "command", `String (String.trim c.Session.text) ;
    ] in
    let base =
      match thm with
      | Some t -> base @ ["theorem", `String t]
      | None -> base
    in
    let extra =
      if now_in_proof then
        let subgoals = Session.all_subgoals () in
        let unfocused =
          match Session.next_bullet () with
          | Some b -> ["next_bullet", `String b]
          | None -> []
        in
        ("subgoals", `List subgoals) :: unfocused
      else
        [
          "status", `String (proof_end_status messages) ;
          "subgoals", `List [] ;
        ]
    in
    Some (`Assoc (base @ extra))

let sync_to ~path ~contents ~strict ~name_mode ?skip_to
    ?(stop_after_target = false) ?(interactions = false) ?until_line
    ?(position = `after) () =
  let all_cmds = Session.split_commands ~filename:path contents in
  let target_cmds =
    match until_line with
    | None -> all_cmds
    | Some line ->
        let stop (c : Session.command_chunk) =
          match position with
          | `after -> c.start.line > line
          | `before -> c.start.line >= line
        in
        let rec prefix acc = function
          | [] -> List.rev acc
          | (c : Session.command_chunk) :: rest ->
              if stop c then List.rev acc
              else prefix (c :: acc) rest
        in
        prefix [] all_cmds
  in
  let need_reinit =
    not cache.initialized
    || Filepath.canonical_key cache.path <> Filepath.canonical_key path
    || cache.strict <> strict
    || cache.name_mode <> name_mode
    || cache.skip_to <> skip_to
    || cache.stop_after_target <> stop_after_target
    || (interactions && not cache.has_interactions)
  in
  let init_res =
    if need_reinit then begin
      reset_cache () ;
      let out =
        Session.init ~root:path ~strict ~name_mode ?skip_to ~stop_after_target
          ~trust_compiled:false ~welcome:false ()
      in
      if not out.ok then
        Error (`Init_error (extract_error_message out.messages))
      else begin
        cache.initialized <- true ;
        cache.path <- path ;
        cache.strict <- strict ;
        cache.name_mode <- name_mode ;
        cache.skip_to <- skip_to ;
        cache.stop_after_target <- stop_after_target ;
        cache.has_interactions <- interactions ;
        cache.executed <- [] ;
        Ok ()
      end
    end else Ok ()
  in
  match init_res with
  | Error _ as e -> e
  | Ok () ->
      let common = common_prefix_len cache.executed target_cmds in
      let to_undo = List.length cache.executed - common in
      let undo_ok =
        if to_undo > 0 then begin
          let out = Session.back to_undo in
          if out.ok then begin
            cache.executed <- take common cache.executed ;
            true
          end else begin
            (* Fallback to clean reinit if undo stack cannot go back *)
            let init_out =
              Session.init ~root:path ~strict ~name_mode ?skip_to
                ~stop_after_target ~trust_compiled:false ~welcome:false ()
            in
            cache.initialized <- init_out.ok ;
            cache.has_interactions <- interactions ;
            cache.executed <- [] ;
            init_out.ok
          end
        end else true
      in
      if not undo_ok then
        Error (`Init_error "Failed to reinitialize session")
      else begin
        let rec drop k lst =
          if k <= 0 then lst
          else match lst with [] -> [] | _ :: xs -> drop (k - 1) xs
        in
        let reused = List.length cache.executed in
        let to_run = drop reused target_cmds in
        if to_run <> [] && not interactions then
          cache.has_interactions <- false ;
        let commit pending =
          cache.executed <- cache.executed @ List.rev pending
        in
        let target_finished () =
          stop_after_target
          && Session.skip_reached ()
          && not (Session.in_proof ())
        in
        let skip_target_error () =
          match skip_to with
          | Some (Session.Skip_theorem name)
            when not (Session.skip_reached ()) ->
              let flag = if stop_after_target then "only" else "skip" in
              let msg =
                match until_line with
                | None ->
                    Printf.sprintf
                      "Theorem %S not found (%s target)" name flag
                | Some line ->
                    Printf.sprintf
                      "Theorem %S not reached by line %d (%s target)"
                      name line flag
              in
              Some ("theorem_not_found", msg)
          | Some (Session.Skip_line n) -> begin
              match until_line with
              | None -> None
              | Some line ->
                  let reached =
                    List.exists
                      (fun (c : Session.command_chunk) ->
                         c.Session.start.line >= n)
                      target_cmds
                  in
                  if reached then None
                  else
                    Some
                      ("skip_line_not_reached",
                       Printf.sprintf
                         "Skip line %d not reached by line %d (skip target)"
                         n line)
            end
          | _ -> None
        in
        let rec run_all pending = function
          | _ when target_finished () ->
              commit pending ;
              Ok (List.length cache.executed, reused)
          | [] ->
              commit pending ;
              begin match skip_target_error () with
              | Some (code, msg) ->
                  Error (`Scope_error (code, msg, reused))
              | None -> Ok (List.length cache.executed, reused)
              end
          | (c : Session.command_chunk) :: rest ->
              let was_in_proof = Session.in_proof () in
              let prev_thm = Session.current_theorem () in
              let out = Session.process ~start:c.start c.text in
              let warnings = extract_warnings c out.messages in
              if out.ok then
                let interaction =
                  if interactions then
                    record_interaction c ~was_in_proof ~prev_thm
                      ~messages:out.Session.messages
                  else None
                in
                run_all ({ chunk = c ; warnings ; interaction } :: pending) rest
              else begin
                commit pending ;
                Error (`Cmd_error (c, out, reused, warnings))
              end
        in
        run_all [] to_run
      end

(* JSON argument helpers *)

let get_string args key =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt key fields with
      | Some (`String s) -> Some s
      | _ -> None
    end
  | _ -> None

let get_int args key =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt key fields with
      | Some (`Int n) -> Some n
      | _ -> None
    end
  | _ -> None

let get_bool args key ~default =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt key fields with
      | Some (`Bool b) -> b
      | _ -> default
    end
  | _ -> default

let default_timeout_s = 60.0

let get_timeout args =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt "timeout" fields with
      | None | Some `Null -> Ok default_timeout_s
      | Some (`Int n) ->
          if n > 0 then Ok (float_of_int n)
          else Error "Invalid timeout parameter: expected a positive \
                      number of seconds."
      | Some (`Float f) ->
          if f = f && f > 0. && f < infinity then Ok f
          else Error "Invalid timeout parameter: expected a positive \
                      number of seconds."
      | Some _ ->
          Error "Invalid timeout parameter: expected a positive number \
                 of seconds."
    end
  | _ -> Ok default_timeout_s

let interrupted_text = "Interrupted (use Ctrl-D to quit)"

let is_interrupted_text s =
  let needle = interrupted_text in
  let nl = String.length needle and hl = String.length s in
  let rec spin i =
    i + nl <= hl && (String.sub s i nl = needle || spin (i + 1))
  in
  nl = 0 || spin 0

let is_interrupted_messages (msgs : J.t list) =
  List.exists
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "severity" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"),
            Some (`String "error"),
            Some (`String msg) -> is_interrupted_text msg
          | _ -> false
        end
      | _ -> false)
    msgs

let is_interrupted_outcome (out : Session.outcome) =
  is_interrupted_messages out.Session.messages

(* Run [f] with a real-time alarm that raises [Driver.Setup.UserInterrupt]
   (the same exception as Ctrl-C) to abort a looping tactic. The driver
   catches it per command, undoes that command, and reports an
   "Interrupted" message, so the incremental prefix cache stays valid. *)
type 'a timeout_outcome =
  | Completed of 'a * bool
  | Timed_out

let timeout_fired = ref false

(* SIGALRM / ITIMER_REAL are unavailable on Windows (mingw), where
   Sys.signal raises Invalid_argument. Fall back to running without a
   timeout rather than crashing the worker. *)
let with_proof_timeout timeout_s f =
  timeout_fired := false ;
  let old_handler =
    try
      Some
        (Sys.signal Sys.sigalrm
           (Sys.Signal_handle
              (fun _ ->
                timeout_fired := true ;
                raise Driver.Setup.UserInterrupt)))
    with Invalid_argument _ -> None
  in
  match old_handler with
  | None -> Completed (f (), false)
  | Some handler ->
      let old_timer =
        try
          Some
            (Unix.setitimer Unix.ITIMER_REAL
               { Unix.it_interval = 0.0 ; it_value = timeout_s })
        with
        | Invalid_argument _ | Unix.Unix_error _ -> None
      in
      begin match old_timer with
      | None ->
          (try Sys.set_signal Sys.sigalrm handler with _ -> ()) ;
          Completed (f (), false)
      | Some timer ->
          let restore () =
            (try
               ignore
                 (Unix.setitimer Unix.ITIMER_REAL
                    { Unix.it_interval = 0.0 ; it_value = 0.0 })
             with _ -> ()) ;
            (try Sys.set_signal Sys.sigalrm handler with _ -> ()) ;
            ignore timer
          in
          try
            let r = f () in
            let was_fired = !timeout_fired in
            restore () ;
            Completed (r, was_fired)
          with
          | Driver.Setup.UserInterrupt when !timeout_fired ->
              restore () ;
              Timed_out
          | e ->
              restore () ;
              raise e
      end

let timeout_message timeout_s =
  Printf.sprintf
    "Timed out after %.1f seconds. Retry with a larger timeout or a \
     smaller scope (for example, an earlier line or a single theorem \
     with only/skip)."
    timeout_s

let parse_name_mode = function
  | None | Some "relaxed" -> Ok `relaxed
  | Some "warn" -> Ok `warn
  | Some "strict" -> Ok `strict
  | Some s ->
      Error (
        Printf.sprintf
          "Invalid name_mode %S: expected \"relaxed\", \"warn\", \
           or \"strict\"."
          s)

let parse_position = function
  | None | Some "after" -> Ok `after
  | Some "before" -> Ok `before
  | Some s ->
      Error (
        Printf.sprintf
          "Invalid position %S: expected \"after\" or \"before\"."
          s)

let get_skip_raw args =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt "skip" fields with
      | None | Some `Null -> Ok None
      | Some (`String s) -> Ok (Some (`String s))
      | Some (`Int n) -> Ok (Some (`Int n))
      | Some _ ->
          Error "Invalid skip parameter: expected a theorem name \
                 or line number."
    end
  | _ -> Ok None

let get_only_raw args =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt "only" fields with
      | None | Some `Null -> Ok None
      | Some (`String s) -> Ok (Some s)
      | Some _ ->
          Error "Invalid only parameter: expected a theorem name."
    end
  | _ -> Ok None

let parse_scope ~allow_only args =
  let only_res = if allow_only then get_only_raw args else Ok None in
  match only_res, get_skip_raw args with
  | Error msg, _ | _, Error msg -> Error msg
  | Ok (Some _), Ok (Some _) ->
      Error "Cannot specify both \"skip\" and \"only\"."
  | Ok None, Ok (Some (`Int n)) ->
      if n < 1 then Error "Invalid skip line: must be >= 1."
      else Ok (Some (Session.Skip_line n), false)
  | Ok None, Ok (Some (`String s)) ->
      let s = String.trim s in
      begin match int_of_string_opt s with
      | Some n ->
          if n < 1 then Error "Invalid skip line: must be >= 1."
          else Ok (Some (Session.Skip_line n), false)
      | None ->
          if s = "" then
            Error "Invalid skip parameter: must be a line number \
                   or a theorem name."
          else Ok (Some (Session.Skip_theorem s), false)
      end
  | Ok (Some s), Ok None ->
      let s = String.trim s in
      if s = "" then
        Error "Invalid only parameter: must be a theorem name."
      else Ok (Some (Session.Skip_theorem s), true)
  | Ok None, Ok None ->
      Ok (None, false)

let state_json_or_null () =
  match Session.current_state () with
  | Some s -> s
  | None -> `Null

let load_contents args path =
  match get_string args "contents" with
  | Some c -> Ok c
  | None ->
      try Ok (read_file path)
      with Sys_error msg -> Error msg

let generic_timeout_json ~timeout_s =
  `Assoc [
    "ok", `Bool false ;
    "recoverable", `Bool true ;
    "reused_prefix", `Int (List.length cache.executed) ;
    "warnings", `List (List.map warning_to_json (cached_warnings ())) ;
    "error", `Assoc [
      "code", `String "timeout" ;
      "message", `String (timeout_message timeout_s) ;
    ] ;
  ]

let try_tactic_timeout_json ~timeout_s ~tactic =
  `Assoc [
    "ok", `Bool false ;
    "recoverable", `Bool true ;
    "tactic", `String tactic ;
    "reused_prefix", `Int (List.length cache.executed) ;
    "warnings", `List (List.map warning_to_json (cached_warnings ())) ;
    "error", `Assoc [
      "code", `String "timeout" ;
      "message", `String (timeout_message timeout_s) ;
    ] ;
  ]

let timeout_exec_json ~timeout_s (c : Session.command_chunk)
    reused cmd_warnings =
  let all_warnings = cached_warnings () @ cmd_warnings in
  `Assoc [
    "ok", `Bool false ;
    "recoverable", `Bool true ;
    "reused_prefix", `Int reused ;
    "warnings", `List (List.map warning_to_json all_warnings) ;
    "error", `Assoc [
      "code", `String "timeout" ;
      "message", `String (timeout_message timeout_s) ;
      "line", `Int c.Session.start.line ;
      "col", `Int (c.Session.start.offset - c.Session.start.bol + 1) ;
      "command", `String (String.trim c.Session.text) ;
      "in_proof", `Bool (Session.in_proof ()) ;
      "state", state_json_or_null () ;
      "display", `String (Session.current_display ()) ;
    ] ;
  ]

let sync_from_args args ?(allow_only = false) ?(interactions = false)
    ?until_line ?(position = `after) () =
  match get_string args "path" with
  | None -> Error (`Arg_error "Missing required string parameter: path")
  | Some path ->
      match parse_name_mode (get_string args "name_mode") with
      | Error msg -> Error (`Arg_error msg)
      | Ok name_mode ->
          match parse_scope ~allow_only args with
          | Error msg -> Error (`Arg_error msg)
          | Ok (skip_to, stop_after_target) ->
              match load_contents args path with
              | Error msg -> Error (`Arg_error ("Cannot read file: " ^ msg))
              | Ok contents ->
                  let strict = get_bool args "strict" ~default:false in
                  match
                    sync_to ~path ~contents ~strict ~name_mode ?skip_to
                      ~stop_after_target ~interactions ?until_line ~position ()
                  with
                  | Ok res -> Ok res
                  | Error (`Init_error msg) -> Error (`Arg_error msg)
                  | Error (`Scope_error (code, msg, reused)) ->
                      Error (`Scope_error (code, msg, reused))
                  | Error (`Cmd_error (c, out, reused, cmd_warnings)) ->
                      Error (`Exec_error (c, out, reused, cmd_warnings))

let sync_error_json ?(interactions = false) = function
  | `Arg_error msg ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [ "message", `String msg ] ;
      ]
  | `Scope_error (code, msg, reused) ->
      let extra =
        if interactions then ["interactions", `List (cached_interactions ())]
        else []
      in
      `Assoc ([
        "ok", `Bool false ;
        "recoverable", `Bool true ;
        "reused_prefix", `Int reused ;
        "warnings", `List (List.map warning_to_json (cached_warnings ())) ;
        "error", `Assoc [
          "code", `String code ;
          "message", `String msg ;
        ] ;
      ] @ extra)
  | `Exec_error (c, out, reused, cmd_warnings) ->
      let msg = extract_error_message out.Session.messages in
      let all_warnings = cached_warnings () @ cmd_warnings in
      let extra =
        if interactions then ["interactions", `List (cached_interactions ())]
        else []
      in
      `Assoc ([
        "ok", `Bool false ;
        "recoverable", `Bool true ;
        "reused_prefix", `Int reused ;
        "warnings", `List (List.map warning_to_json all_warnings) ;
        "error", `Assoc [
          "line", `Int c.Session.start.line ;
          "col", `Int (c.Session.start.offset - c.Session.start.bol + 1) ;
          "command", `String (String.trim c.text) ;
          "message", `String msg ;
          "in_proof", `Bool (Session.in_proof ()) ;
          "state", state_json_or_null () ;
          "display", `String (Session.current_display ()) ;
        ] ;
      ] @ extra)

let unfocused_extra_fields () =
  match Session.next_unfocused_subgoal () with
  | None -> []
  | Some (bullet, st, _disp, _subgoals) ->
      [
        "next_bullet", `String bullet ;
        "next_subgoal", st ;
      ]

(* Tool implementations *)

let tool_check_file args =
  match get_timeout args with
  | Error msg -> sync_error_json (`Arg_error msg)
  | Ok timeout_s ->
      let interactions = get_bool args "interactions" ~default:false in
      let sync_call () =
        sync_from_args args ~allow_only:true ~interactions ()
      in
      match with_proof_timeout timeout_s sync_call with
      | Timed_out -> generic_timeout_json ~timeout_s
      | Completed (sync_res, fired) -> begin
          match sync_res with
          | Error (`Exec_error (c, out, reused, cmd_warnings))
            when fired && is_interrupted_outcome out ->
              timeout_exec_json ~timeout_s c reused cmd_warnings
          | Error (`Arg_error msg)
            when fired && is_interrupted_text msg ->
              generic_timeout_json ~timeout_s
          | Error e -> sync_error_json ~interactions e
          | Ok (checked, reused) ->
              let warnings = cached_warnings () in
              let extra =
                if interactions then
                  ["interactions", `List (cached_interactions ())]
                else []
              in
              `Assoc ([
                "ok", `Bool true ;
                "commands_checked", `Int checked ;
                "reused_prefix", `Int reused ;
                "in_proof", `Bool (Session.in_proof ()) ;
                "state", state_json_or_null () ;
                "display", `String (Session.current_display ()) ;
                "warnings", `List (List.map warning_to_json warnings) ;
              ] @ unfocused_extra_fields () @ extra)
        end

let tool_get_state args =
  match get_int args "line" with
  | None ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [
          "message", `String "Missing required integer parameter: line" ;
        ] ;
      ]
  | Some line ->
      match parse_position (get_string args "position") with
      | Error msg -> sync_error_json (`Arg_error msg)
      | Ok position ->
          match get_timeout args with
          | Error msg -> sync_error_json (`Arg_error msg)
          | Ok timeout_s ->
              let focus = get_bool args "focus" ~default:false in
              let all_subgoals = get_bool args "all_subgoals" ~default:false in
              let sync_call () =
                sync_from_args args ~until_line:line ~position ()
              in
              match with_proof_timeout timeout_s sync_call with
              | Timed_out -> generic_timeout_json ~timeout_s
              | Completed (sync_res, fired) -> begin
                  match sync_res with
                  | Error (`Exec_error (c, out, reused, cmd_warnings))
                    when fired && is_interrupted_outcome out ->
                      timeout_exec_json ~timeout_s c reused cmd_warnings
                  | Error (`Arg_error msg)
                    when fired && is_interrupted_text msg ->
                      generic_timeout_json ~timeout_s
                  | Error e -> sync_error_json e
                  | Ok (checked, reused) ->
                      let warnings = cached_warnings () in
                      let focus_result =
                        if focus then
                          Session.next_unfocused_subgoal
                            ~include_subgoals:all_subgoals ()
                        else None
                      in
                      let (state, display, extra) =
                        match focus_result with
                        | Some (bullet, st, disp, subgoals_opt) ->
                            let sg_field =
                              match subgoals_opt with
                              | Some sgs -> ["subgoals", `List sgs]
                              | None -> []
                            in
                            (st, disp,
                             ("focused_bullet", `String bullet) :: sg_field)
                        | None ->
                            let sg_field =
                              if all_subgoals then
                                ["subgoals", `List (Session.all_subgoals ())]
                              else []
                            in
                            (state_json_or_null (),
                             Session.current_display (),
                             unfocused_extra_fields () @ sg_field)
                      in
                      `Assoc ([
                        "ok", `Bool true ;
                        "line", `Int line ;
                        "commands_checked", `Int checked ;
                        "reused_prefix", `Int reused ;
                        "in_proof", `Bool (Session.in_proof ()) ;
                        "state", state ;
                        "display", `String display ;
                        "warnings", `List (List.map warning_to_json warnings) ;
                      ] @ extra)
                end

let normalize_tactic_text s =
  let s = String.trim s in
  if s = "" then s
  else
    let is_bullet =
      String.for_all (fun c -> c = '-' || c = '+' || c = '*') s
    in
    if is_bullet
       || s.[String.length s - 1] = '.'
       || String.ends_with ~suffix:Reserved.imp s
    then s
    else s ^ "."

let tactic_response
    ~tactic ~reused ~ok
    ?(commands_run = 0)
    ?failed_command
    ?failed_command_offset
    ?(completed_proof = false)
    ?error
    ?(warnings = [])
    ?(messages = [])
    () =
  let fields = [
    "ok", `Bool ok ;
    "tactic", `String tactic ;
    "commands_run", `Int commands_run ;
    "reused_prefix", `Int reused ;
  ] in
  let fields =
    match failed_command with
    | Some command -> fields @ ["failed_command", `String command]
    | None -> fields
  in
  let fields =
    match failed_command_offset with
    | Some offset -> fields @ ["failed_command_offset", `Int offset]
    | None -> fields
  in
  let fields =
    match error with
    | Some message ->
        fields @ ["recoverable", `Bool true ; "error", `String message]
    | None -> fields @ ["completed_proof", `Bool completed_proof]
  in
  let fields = fields @ [
    "in_proof", `Bool (Session.in_proof ()) ;
    "state", state_json_or_null () ;
    "display", `String (Session.current_display ()) ;
    "warnings", `List (List.map warning_to_json warnings) ;
    "messages", `List (List.map (fun s -> `String s) messages) ;
  ] in
  `Assoc (fields @ unfocused_extra_fields ())

let tool_try_tactic args =
  match get_int args "line", get_string args "tactic" with
  | None, _ ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [
          "message", `String "Missing required integer parameter: line" ;
        ] ;
      ]
  | _, None ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [
          "message", `String "Missing required string parameter: tactic" ;
        ] ;
      ]
  | Some line, Some raw_tactic ->
      match parse_position (get_string args "position") with
      | Error msg -> sync_error_json (`Arg_error msg)
      | Ok position ->
          match get_timeout args with
          | Error msg -> sync_error_json (`Arg_error msg)
          | Ok timeout_s ->
              let focus = get_bool args "focus" ~default:false in
              let run () =
                match sync_from_args args ~until_line:line ~position () with
                | Error (`Exec_error (c, out, reused, cmd_warnings))
                  when !timeout_fired && is_interrupted_outcome out ->
                    timeout_exec_json ~timeout_s c reused cmd_warnings
                | Error (`Arg_error msg)
                  when !timeout_fired && is_interrupted_text msg ->
                    generic_timeout_json ~timeout_s
                | Error e -> sync_error_json e
                | Ok (_checked, reused) ->
                    let tactic = normalize_tactic_text raw_tactic in
                    let scan =
                      Session.scan_commands ~filename:"<tactic>" tactic
                    in
                    if tactic = "" || scan.commands = [] then
                      tactic_response ~ok:false ~tactic ~reused
                        ~error:"Empty tactic" ()
                    else
                      match scan.error with
                      | Some err ->
                          tactic_response ~ok:false ~tactic ~reused
                            ~error:err.message ()
                      | None ->
                          let probe () =
                            Session.speculative (fun () ->
                              let focus_err =
                                if focus then
                                  match Session.next_bullet () with
                                  | Some b ->
                                      let out =
                                        Session.process ~filename:"<focus>" b
                                      in
                                      if out.ok then None
                                      else Some (b, out)
                                  | None -> None
                                else None
                              in
                              match focus_err with
                              | Some (_b, out)
                                when !timeout_fired
                                     && is_interrupted_outcome out ->
                                  `Timeout
                              | Some (b, out) ->
                                  `Response
                                    (tactic_response ~ok:false ~tactic ~reused
                                       ~failed_command:b
                                       ~error:(extract_error_message
                                                 out.messages)
                                       ~messages:(extract_messages_text
                                                    out.messages)
                                       ())
                              | None ->
                                  let rec run_chunks count acc_msgs acc_warns =
                                    function
                                    | [] ->
                                        let messages = List.rev acc_msgs in
                                        let warnings = List.rev acc_warns in
                                        let completed =
                                          List.exists
                                            (fun m ->
                                              String.starts_with
                                                ~prefix:"Proof completed" m)
                                            messages
                                        in
                                        `Response
                                          (tactic_response ~ok:true ~tactic
                                             ~reused ~commands_run:count
                                             ~completed_proof:completed
                                             ~warnings ~messages ())
                                    | (c : Session.command_chunk) :: rest ->
                                        let out =
                                          Session.process
                                            ~filename:"<tactic>"
                                            (String.trim c.text)
                                        in
                                        if !timeout_fired
                                           && is_interrupted_outcome out then
                                          `Timeout
                                        else begin
                                          let msgs =
                                            extract_messages_text out.messages
                                          in
                                          let warns =
                                            extract_warnings ~probe_line:line c
                                              out.messages
                                          in
                                          let acc_msgs =
                                            List.rev_append msgs acc_msgs
                                          in
                                          let acc_warns =
                                            List.rev_append warns acc_warns
                                          in
                                          if out.ok then
                                            run_chunks (count + 1) acc_msgs
                                              acc_warns rest
                                          else
                                            `Response
                                              (tactic_response ~ok:false
                                                 ~tactic ~reused
                                                 ~commands_run:count
                                                 ~failed_command:
                                                   (String.trim c.text)
                                                 ~failed_command_offset:
                                                   c.start.offset
                                                 ~warnings:(List.rev acc_warns)
                                                 ~messages:(List.rev acc_msgs)
                                                 ~error:(extract_error_message
                                                           out.messages)
                                                 ())
                                        end
                                  in
                                  run_chunks 0 [] [] scan.commands)
                          in
                          match probe () with
                          | `Timeout ->
                              try_tactic_timeout_json ~timeout_s ~tactic
                          | `Response json -> json
              in
              match with_proof_timeout timeout_s run with
              | Timed_out ->
                  let tactic = normalize_tactic_text raw_tactic in
                  try_tactic_timeout_json ~timeout_s ~tactic
              | Completed (json, fired) ->
                  if fired
                     && is_interrupted_text (J.to_string json) then
                    let tactic = normalize_tactic_text raw_tactic in
                    try_tactic_timeout_json ~timeout_s ~tactic
                  else json

let contains_ci ~needle haystack =
  let n = String.lowercase_ascii needle in
  let h = String.lowercase_ascii haystack in
  let nl = String.length n and hl = String.length h in
  if nl = 0 then true
  else
    let rec spin i =
      i + nl <= hl && (String.sub h i nl = n || spin (i + 1))
    in
    spin 0

let tool_search_lemmas args =
  match get_timeout args with
  | Error msg -> sync_error_json (`Arg_error msg)
  | Ok timeout_s ->
      let query = Option.value (get_string args "query") ~default:"" in
      let limit = Option.value (get_int args "limit") ~default:20 in
      let until_line = get_int args "line" in
      let sync_call () = sync_from_args args ?until_line () in
      match with_proof_timeout timeout_s sync_call with
      | Timed_out -> generic_timeout_json ~timeout_s
      | Completed (sync_res, fired) -> begin
          match sync_res with
          | Error (`Exec_error (c, out, reused, cmd_warnings))
            when fired && is_interrupted_outcome out ->
              timeout_exec_json ~timeout_s c reused cmd_warnings
          | Error (`Arg_error msg)
            when fired && is_interrupted_text msg ->
              generic_timeout_json ~timeout_s
          | Error e -> sync_error_json e
          | Ok _ ->
      let frames = Session.current_frames () in
      let matches =
        List.filter_map
          (fun (name, (le : Frame.lemma_entry)) ->
            let stmt =
              Format.asprintf "%t"
                (Prover.print_theorem name (le.typarams, le.stmt))
              |> String.trim
            in
            if contains_ci ~needle:query name
               || contains_ci ~needle:query stmt then
              Some (name, stmt)
            else None)
          (Frame.all_lemmas frames)
      in
      let sorted =
        List.sort (fun (a, _) (b, _) -> String.compare a b) matches
      in
      let total = List.length sorted in
      let limited = take (max 0 limit) sorted in
      `Assoc [
        "ok", `Bool true ;
        "total_matches", `Int total ;
        "matches", `List (List.map (fun (name, stmt) ->
            `Assoc [
              "name", `String name ;
              "statement", `String stmt ;
            ]) limited) ;
      ]
        end

let format_def (def : Types.def) =
  let kw = match def.flavor with
    | Types.Inductive -> "Define"
    | Types.CoInductive -> "CoDefine"
  in
  let preds =
    Term.Itab.bindings def.mutual
    |> List.map (fun (id, ty) -> id ^ " : " ^ Term.ty_to_string ty)
    |> String.concat ", "
  in
  let cls =
    List.map
      (fun (c : Types.def_clause) ->
        if c.body = Metaterm.True then
          Metaterm.metaterm_to_formatted_string c.head
        else
          Printf.sprintf "%s := %s"
            (Metaterm.metaterm_to_formatted_string c.head)
            (Metaterm.metaterm_to_formatted_string c.body))
      def.clauses
    |> String.concat ";\n"
  in
  Printf.sprintf "%s %s by\n%s." kw preds cls

let tool_show args =
  match get_string args "name" with
  | None ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [
          "message", `String "Missing required string parameter: name" ;
        ] ;
      ]
  | Some name ->
      match get_timeout args with
      | Error msg -> sync_error_json (`Arg_error msg)
      | Ok timeout_s ->
          let until_line = get_int args "line" in
          let sync_call () = sync_from_args args ?until_line () in
          match with_proof_timeout timeout_s sync_call with
          | Timed_out -> generic_timeout_json ~timeout_s
          | Completed (sync_res, fired) -> begin
              match sync_res with
              | Error (`Exec_error (c, out, reused, cmd_warnings))
                when fired && is_interrupted_outcome out ->
                  timeout_exec_json ~timeout_s c reused cmd_warnings
              | Error (`Arg_error msg)
                when fired && is_interrupted_text msg ->
                  generic_timeout_json ~timeout_s
              | Error e -> sync_error_json e
              | Ok _ ->
                  let frames = Session.current_frames () in
                  begin match Frame.get_lemma frames name with
                  | Some (tys, thm, _) ->
                      let text =
                        Format.asprintf "%t"
                          (Prover.print_theorem name (tys, thm))
                        |> String.trim
                      in
                      `Assoc [
                        "ok", `Bool true ;
                        "name", `String name ;
                        "kind", `String "theorem_or_sealed" ;
                        "definition", `String text ;
                      ]
                  | None ->
                      begin match Frame.get_def frames name with
                      | Some def ->
                          `Assoc [
                            "ok", `Bool true ;
                            "name", `String name ;
                            "kind", `String "definition" ;
                            "definition", `String (format_def def) ;
                          ]
                      | None ->
                        if Session.current_theorem () = Some name then
                          let msg =
                            Printf.sprintf "Theorem %s is still in progress"
                              name
                          in
                          `Assoc [
                            "ok", `Bool false ;
                            "recoverable", `Bool true ;
                            "name", `String name ;
                            "in_progress", `Bool true ;
                            "error", `Assoc [
                              "code", `String "theorem_in_progress" ;
                              "message", `String msg ;
                            ] ;
                          ]
                        else
                          let msg =
                            Printf.sprintf
                              "Unknown theorem, sealed type, or definition: %s"
                              name
                          in
                          `Assoc [
                            "ok", `Bool false ;
                            "recoverable", `Bool true ;
                            "name", `String name ;
                            "error", `Assoc [
                              "code", `String "not_found" ;
                              "message", `String msg ;
                            ] ;
                          ]
                    end
                  end
            end

let tool_reset _args =
  reset_cache () ;
  `Assoc [ "ok", `Bool true ]

let dispatch_tool name args =
  match name with
  | "check_file" -> tool_check_file args
  | "get_state" -> tool_get_state args
  | "try_tactic" -> tool_try_tactic args
  | "search_lemmas" -> tool_search_lemmas args
  | "show" -> tool_show args
  | "reset" -> tool_reset args
  | _ ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [ "message", `String ("Unknown tool: " ^ name) ] ;
      ]

let error_json msg =
  `Assoc [
    "ok", `Bool false ;
    "error", `Assoc [ "message", `String msg ] ;
  ]

let handle_worker_line line =
  match J.from_string line with
  | exception Yojson.Json_error e ->
      error_json ("Invalid worker request JSON: " ^ e)
  | `Assoc fields as req -> begin
      match get_string req "tool" with
      | None -> error_json "Missing string field: tool"
      | Some tool ->
          let args =
            Option.value
              (List.assoc_opt "arguments" fields)
              ~default:(`Assoc [])
          in
          try dispatch_tool tool args
          with e -> error_json (Printexc.to_string e)
    end
  | _ -> error_json "Worker request must be a JSON object"

let run ?cwd () =
  (* Redirect stdout to stderr so stray prints in abella_lib cannot corrupt
     the JSON-line protocol on proto_out. *)
  let proto_fd = Unix.dup Unix.stdout in
  Unix.set_close_on_exec proto_fd ;
  Unix.dup2 Unix.stderr Unix.stdout ;
  let proto_out = Unix.out_channel_of_descr proto_fd in
  (* SIGPIPE is unavailable on Windows; ignore failure there. *)
  (try Sys.set_signal Sys.sigpipe Sys.Signal_ignore with Invalid_argument _ -> ()) ;
  begin match cwd with
  | Some dir -> Unix.chdir dir
  | None -> ()
  end ;
  let rec loop () =
    match input_line stdin with
    | line ->
        let trimmed = String.trim line in
        if trimmed <> "" then begin
          let resp = handle_worker_line trimmed in
          output_string proto_out (J.to_string resp) ;
          output_char proto_out '\n' ;
          flush proto_out
        end ;
        loop ()
    | exception End_of_file -> 0
  in
  loop ()
