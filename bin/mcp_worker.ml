(*
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Single-session incremental Abella prover worker for [abella_mcp]. *)

open Abella_lib
open Extensions

module J = Yojson.Safe

(* Incremental session cache *)

type cache = {
  mutable initialized : bool ;
  mutable path : string ;
  mutable strict : bool ;
  mutable name_mode : Session.name_mode ;
  mutable executed : Session.command_chunk list ;
}

let cache : cache = {
  initialized = false ;
  path = "" ;
  strict = false ;
  name_mode = `relaxed ;
  executed = [] ;
}

let reset_cache () =
  cache.initialized <- false ;
  cache.path <- "" ;
  cache.strict <- false ;
  cache.name_mode <- `relaxed ;
  cache.executed <- []

let read_file path =
  let ch = Stdlib.open_in_bin path in
  Fun.protect
    ~finally:(fun () -> Stdlib.close_in ch)
    (fun () ->
      let len = in_channel_length ch in
      really_input_string ch len)

let is_undo_or_reset (c : Session.command_chunk) =
  let s = String.trim c.text in
  s = "#back" || s = "#reset" || s = "undo."

let common_prefix_len
    (a : Session.command_chunk list)
    (b : Session.command_chunk list) =
  let rec loop n xs ys =
    match xs, ys with
    | x :: xs', y :: ys'
      when x.Session.text = y.Session.text
           && x.Session.start = y.Session.start
           && not (is_undo_or_reset x) ->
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

let sync_to ~path ~contents ~strict ~name_mode ?until_line () =
  let all_cmds = Session.split_commands ~filename:path contents in
  let target_cmds =
    match until_line with
    | None -> all_cmds
    | Some line ->
        let rec prefix acc = function
          | [] -> List.rev acc
          | (c : Session.command_chunk) :: rest ->
              if c.start.line > line then List.rev acc
              else prefix (c :: acc) rest
        in
        prefix [] all_cmds
  in
  let need_reinit =
    not cache.initialized
    || cache.path <> path
    || cache.strict <> strict
    || cache.name_mode <> name_mode
  in
  let init_res =
    if need_reinit then begin
      let out =
        Session.init ~root:path ~strict ~name_mode
          ~trust_compiled:false ~welcome:false ()
      in
      if not out.ok then
        Error (`Init_error (extract_error_message out.messages))
      else begin
        cache.initialized <- true ;
        cache.path <- path ;
        cache.strict <- strict ;
        cache.name_mode <- name_mode ;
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
              Session.init ~root:path ~strict ~name_mode
                ~trust_compiled:false ~welcome:false ()
            in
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
        let commit pending =
          cache.executed <- cache.executed @ List.rev pending
        in
        let rec run_all pending = function
          | [] ->
              commit pending ;
              Ok (List.length target_cmds, reused)
          | (c : Session.command_chunk) :: rest ->
              let out = Session.process ~start:c.start c.text in
              if out.ok then run_all (c :: pending) rest
              else begin
                commit pending ;
                Error (`Cmd_error (c, out, reused))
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

let name_mode_of_opt = function
  | Some "warn" -> `warn
  | Some "strict" -> `strict
  | _ -> `relaxed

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

let sync_from_args args ?until_line () =
  match get_string args "path" with
  | None -> Error (`Arg_error "Missing required string parameter: path")
  | Some path ->
      match load_contents args path with
      | Error msg -> Error (`Arg_error ("Cannot read file: " ^ msg))
      | Ok contents ->
          let strict = get_bool args "strict" ~default:false in
          let name_mode = name_mode_of_opt (get_string args "name_mode") in
          match sync_to ~path ~contents ~strict ~name_mode ?until_line () with
          | Ok res -> Ok res
          | Error (`Init_error msg) -> Error (`Arg_error msg)
          | Error (`Cmd_error (c, out, reused)) ->
              Error (`Exec_error (c, out, reused))

let sync_error_json = function
  | `Arg_error msg ->
      `Assoc [
        "ok", `Bool false ;
        "error", `Assoc [ "message", `String msg ] ;
      ]
  | `Exec_error (c, out, reused) ->
      let msg = extract_error_message out.Session.messages in
      `Assoc [
        "ok", `Bool false ;
        "reused_prefix", `Int reused ;
        "error", `Assoc [
          "line", `Int c.Session.start.line ;
          "col", `Int (c.Session.start.offset - c.Session.start.bol + 1) ;
          "command", `String (String.trim c.text) ;
          "message", `String msg ;
          "in_proof", `Bool (Session.in_proof ()) ;
          "state", state_json_or_null () ;
          "display", `String (Session.current_display ()) ;
        ] ;
      ]

(* Tool implementations *)

let tool_check_file args =
  match sync_from_args args () with
  | Error e -> sync_error_json e
  | Ok (checked, reused) ->
      `Assoc [
        "ok", `Bool true ;
        "commands_checked", `Int checked ;
        "reused_prefix", `Int reused ;
        "in_proof", `Bool (Session.in_proof ()) ;
        "state", state_json_or_null () ;
        "display", `String (Session.current_display ()) ;
      ]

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
      match sync_from_args args ~until_line:line () with
      | Error e -> sync_error_json e
      | Ok (checked, reused) ->
          `Assoc [
            "ok", `Bool true ;
            "line", `Int line ;
            "commands_checked", `Int checked ;
            "reused_prefix", `Int reused ;
            "in_proof", `Bool (Session.in_proof ()) ;
            "state", state_json_or_null () ;
            "display", `String (Session.current_display ()) ;
          ]

let normalize_tactic_text s =
  let s = String.trim s in
  if s = "" then s
  else
    let is_bullet =
      String.for_all (fun c -> c = '-' || c = '+' || c = '*') s
    in
    if is_bullet || s.[String.length s - 1] = '.' then s
    else s ^ "."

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
      match sync_from_args args ~until_line:line () with
      | Error e -> sync_error_json e
      | Ok (_checked, reused) ->
          let tactic = normalize_tactic_text raw_tactic in
          let out = Session.try_command tactic in
          let msgs_text = extract_messages_text out.messages in
          let completed =
            List.exists
              (fun m -> String.starts_with ~prefix:"Proof completed" m)
              msgs_text
          in
          let result_state =
            let end_states =
              List.filter_map
                (function
                  | `Assoc fields -> begin
                      match List.assoc_opt "type" fields,
                            List.assoc_opt "end_state" fields with
                      | Some (`String "proof_command"), Some st -> Some st
                      | _ -> None
                    end
                  | _ -> None)
                out.messages
            in
            match List.rev end_states with
            | st :: _ -> st
            | [] -> `Null
          in
          if out.ok then
            `Assoc [
              "ok", `Bool true ;
              "tactic", `String tactic ;
              "reused_prefix", `Int reused ;
              "completed_proof", `Bool completed ;
              "state", result_state ;
              "messages", `List (List.map (fun s -> `String s) msgs_text) ;
            ]
          else
            `Assoc [
              "ok", `Bool false ;
              "tactic", `String tactic ;
              "reused_prefix", `Int reused ;
              "error", `String (extract_error_message out.messages) ;
              "messages", `List (List.map (fun s -> `String s) msgs_text) ;
            ]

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
  let query = Option.value (get_string args "query") ~default:"" in
  let limit = Option.value (get_int args "limit") ~default:20 in
  let until_line = get_int args "line" in
  match sync_from_args args ?until_line () with
  | Error e -> sync_error_json e
  | Ok _ ->
      let matches = ref [] in
      Hashtbl.iter
        (fun name (tys, thm) ->
          let stmt =
            Format.asprintf "%t" (Prover.print_theorem name (tys, thm))
            |> String.trim
          in
          if contains_ci ~needle:query name
             || contains_ci ~needle:query stmt then
            matches := (name, stmt) :: !matches)
        Prover.lemmas ;
      let sorted =
        List.sort (fun (a, _) (b, _) -> String.compare a b) !matches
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
      let until_line = get_int args "line" in
      match sync_from_args args ?until_line () with
      | Error e -> sync_error_json e
      | Ok _ ->
          try
            let text =
              Format.asprintf "%t" (Prover.show name) |> String.trim
            in
            `Assoc [
              "ok", `Bool true ;
              "name", `String name ;
              "kind", `String "theorem_or_sealed" ;
              "definition", `String text ;
            ]
          with _ ->
            begin match Hashtbl.find_opt Prover.defs_table name with
            | Some def ->
                `Assoc [
                  "ok", `Bool true ;
                  "name", `String name ;
                  "kind", `String "definition" ;
                  "definition", `String (format_def def) ;
                ]
            | None ->
                let msg =
                  Printf.sprintf
                    "Unknown theorem, sealed type, or definition: %s"
                    name
                in
                `Assoc [
                  "ok", `Bool false ;
                  "error", `Assoc [ "message", `String msg ] ;
                ]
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
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore ;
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
