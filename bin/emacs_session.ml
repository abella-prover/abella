(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Stateful JSON-line session engine for [abella_emacs]. *)

open Abella_lib
open Extensions

module J = Yojson.Safe

type step = {
  from_off : int ;
  to_off : int ;
  tip : int ;
  starts_theorem : bool ;
  theorem : string option ;
  skipped : bool ;
  text : string ;
}

type outcome_info = {
  status : string ;
  message : string ;
  theorem : string option ;
}

type output_entry = {
  severity : string ;
  message : string ;
}

type error_info = {
  message : string ;
  from_off : int ;
  to_off : int ;
}

type t = {
  mutable initialized : bool ;
  mutable root : string ;
  mutable strict : bool ;
  mutable name_mode : Session.name_mode ;
  mutable steps : step list ;
  mutable skip_boundary : int ;
  mutable last_outcome : outcome_info option ;
  mutable display_width : int ;
}

let create () = {
  initialized = false ;
  root = "" ;
  strict = false ;
  name_mode = `relaxed ;
  steps = [] ;
  skip_boundary = 0 ;
  last_outcome = None ;
  display_width = 78 ;
}

let current_tip st =
  match List.rev st.steps with
  | [] -> 0
  | s :: _ -> s.tip

let starts_with ~prefix s =
  let plen = String.length prefix in
  String.length s >= plen && String.sub s 0 plen = prefix

let contains_substring ~sub s =
  let slen = String.length sub in
  let len = String.length s in
  if slen = 0 then true
  else if slen > len then false
  else
    let rec loop i =
      if i > len - slen then false
      else if String.sub s i slen = sub then true
      else loop (i + 1)
    in
    loop 0

let is_proof_lifecycle_msg text =
  starts_with ~prefix:"Proof completed" text
  || starts_with ~prefix:"Proof ABORTED" text
  || starts_with ~prefix:"Proof NOT Completed" text

let proof_outcome_of_messages ?theorem (msgs : Json.t list) =
  let outcome = ref None in
  List.iter
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"), Some (`String text) ->
              if starts_with ~prefix:"Proof completed *** USING skip ***" text then
                outcome := Some { status = "completed-skip" ; message = text ; theorem }
              else if starts_with ~prefix:"Proof completed" text then
                outcome := Some { status = "completed" ; message = text ; theorem }
              else if starts_with ~prefix:"Proof ABORTED" text then
                outcome := Some { status = "aborted" ; message = text ; theorem }
              else if starts_with ~prefix:"Proof NOT Completed" text then
                outcome := Some { status = "not-completed" ; message = text ; theorem }
          | _ -> ()
        end
      | _ -> ())
    msgs ;
  !outcome

let theorem_from_messages (msgs : Json.t list) =
  let thm = ref None in
  List.iter
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "theorem" fields with
          | Some (`String "proof_command"), Some (`String t) -> thm := Some t
          | _ -> ()
        end
      | _ -> ())
    msgs ;
  !thm

let output_entries_of_messages (msgs : Json.t list) =
  List.filter_map
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "severity" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"),
            Some (`String severity),
            Some (`String message) ->
              if is_proof_lifecycle_msg message
                 || starts_with ~prefix:"Welcome to Abella" message
              then None
              else Some { severity ; message }
          | _ -> None
        end
      | _ -> None)
    msgs

let is_interrupted_messages (msgs : Json.t list) =
  List.exists
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "severity" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"),
            Some (`String "error"),
            Some (`String msg) ->
              contains_substring ~sub:"Interrupted (use Ctrl-D to quit)" msg
          | _ -> false
        end
      | _ -> false)
    msgs

let error_text_of_messages (msgs : Json.t list) =
  let last_err = ref None in
  List.iter
    (function
      | `Assoc fields -> begin
          match List.assoc_opt "type" fields,
                List.assoc_opt "severity" fields,
                List.assoc_opt "message" fields with
          | Some (`String "system_message"),
            Some (`String "error"),
            Some (`String msg) ->
              last_err := Some msg
          | _ -> ()
        end
      | _ -> ())
    msgs ;
  match !last_err with
  | Some m -> m
  | None -> "Abella reported an error."

type chunk_kind =
  | Theorem_start of string list
  | Axiom_start of string
  | Module_start of string
  | Module_end
  | Forbidden of string
  | Other

let classify_chunk (chunk : Session.command_chunk) =
  let lb = Lexing.from_string chunk.text in
  Lexer.comment_level := 0 ;
  let next_tok () =
    try Lexer.token lb with _ -> Parser.EOF
  in
  let res =
    match next_tok () with
    | Parser.BACK -> Forbidden "#back"
    | Parser.RESET -> Forbidden "#reset"
    | Parser.UNDO -> Forbidden "undo"
    | Parser.QUIT -> Forbidden "Quit"
    | Parser.THEOREM -> begin
        let parsed_names =
          let lb = Lexing.from_string chunk.text in
          Lexer.comment_level := 0 ;
          try
            match (Parser.top_command_start Lexer.token lb).el with
            | Types.Theorem (name, _, _) -> Some [name]
            | Types.TheoremBlock decls ->
                Some (List.map (fun (name, _, _) -> name) decls)
            | _ -> None
            with _ -> None
        in
        match parsed_names with
        | Some names -> Theorem_start names
        | None ->
            match next_tok () with
            | Parser.STRINGID name -> Theorem_start [name]
            | _ -> Other
      end
    | Parser.AXIOM -> begin
        match next_tok () with
        | Parser.STRINGID name -> Axiom_start name
        | _ -> Other
      end
    | Parser.RMODULE -> begin
        match next_tok () with
        | Parser.STRINGID name -> Module_start name
        | _ -> Other
      end
    | Parser.REND -> Module_end
    | _ -> Other
  in
  Lexer.comment_level := 0 ;
  res

let find_target_theorem ~cursor ?target (chunks : Session.command_chunk list) =
  let mod_stack = ref [] in
  let best = ref None in
  let exact = ref None in
  List.iter
    (fun (chunk : Session.command_chunk) ->
      match classify_chunk chunk with
      | Module_start m -> mod_stack := m :: !mod_stack
      | Module_end -> begin
          match !mod_stack with
          | _ :: rest -> mod_stack := rest
          | [] -> ()
        end
      | Theorem_start names ->
          let qnames =
            List.map
              (fun name ->
                 (name, String.concat "." (List.rev (name :: !mod_stack))))
              names
          in
          let label =
            String.concat ", " (List.map snd qnames)
          in
          begin match target with
          | Some t ->
              if !exact = None &&
                 List.exists (fun (name, qname) ->
                     qname = t || name = t) qnames
              then
                exact := Some (label, chunk.start.offset)
          | None ->
              if chunk.start.offset < cursor then
                best := Some (label, chunk.start.offset)
          end
      | Axiom_start _ | Forbidden _ | Other -> ())
    chunks ;
  match target with
  | Some _ -> !exact
  | None -> !best

let step_to_json (s : step) : J.t =
  `Assoc [
    "from", `Int s.from_off ;
    "to", `Int s.to_off ;
    "tip", `Int s.tip ;
    "startsTheorem", `Bool s.starts_theorem ;
    "theorem", (match s.theorem with Some t -> `String t | None -> `Null) ;
    "skipped", `Bool s.skipped ;
  ]

let outcome_to_json = function
  | None -> `Null
  | Some o ->
      let fields = [
        "status", `String o.status ;
        "message", `String o.message ;
      ] in
      let fields =
        match o.theorem with
        | Some t -> ("theorem", `String t) :: fields
        | None -> fields
      in
      `Assoc fields

let entry_to_json (e : output_entry) : J.t =
  `Assoc [
    "severity", `String e.severity ;
    "message", `String e.message ;
  ]

let error_to_json = function
  | None -> `Null
  | Some e ->
      `Assoc [
        "message", `String e.message ;
        "from", `Int e.from_off ;
        "to", `Int e.to_off ;
      ]

let make_response
    ?(status = "ok")
    ?(interrupted = false)
    ?(messages = [])
    ?error
    ?tip_override
    st : J.t =
  let tip =
    match tip_override with
    | Some t -> t
    | None -> current_tip st
  in
  (* Reporting a response must not itself fail: this is also the
     fallback path for unexpected exceptions, so guard the queries
     against the proof state and answer with no goal/display. *)
  let goal : J.t =
    match (try Session.current_state () with _ -> None) with
    | Some g -> g
    | None -> `Null
  in
  let display : J.t =
    if Session.in_proof () then
      `String
        (String.trim
           (try Session.current_display ~margin:st.display_width ()
            with _ -> ""))
    else `Null
  in
  `Assoc [
    "status", `String status ;
    "interrupted", `Bool interrupted ;
    "tip", `Int tip ;
    "skip_boundary", `Int st.skip_boundary ;
    "steps", `List (List.map step_to_json st.steps) ;
    "goal", goal ;
    "display", display ;
    "outcome", outcome_to_json st.last_outcome ;
    "messages", `List (List.map entry_to_json messages) ;
    "error", error_to_json error ;
  ]

let reset_internal st =
  let res =
    Session.init
      ~strict:st.strict
      ~name_mode:st.name_mode
      ~trust_compiled:true
      ~welcome:false
      ~root:st.root
      ()
  in
  st.steps <- [] ;
  st.skip_boundary <- 0 ;
  st.last_outcome <- None ;
  st.initialized <- res.ok ;
  res

let init_session st ~root ~strict ~name_mode =
  st.root <- root ;
  st.strict <- strict ;
  st.name_mode <- name_mode ;
  let res = reset_internal st in
  if res.ok then
    make_response st
  else
    make_response
      ~status:"error"
      ~error:{ message = error_text_of_messages res.messages ;
               from_off = 0 ;
               to_off = 0 }
      st

let common_prefix_len (steps : step list) (chunks : Session.command_chunk list) =
  let rec loop n ss cs =
    match ss, cs with
    | s :: ss', c :: cs'
      when s.text = c.Session.text && s.from_off = c.Session.start.offset ->
        loop (n + 1) ss' cs'
    | _ -> n
  in
  loop 0 steps chunks

let take n lst =
  let rec loop acc k = function
    | _ when k <= 0 -> List.rev acc
    | [] -> List.rev acc
    | x :: xs -> loop (x :: acc) (k - 1) xs
  in
  loop [] n lst

let drop n lst =
  let rec loop k = function
    | l when k <= 0 -> l
    | [] -> []
    | _ :: xs -> loop (k - 1) xs
  in
  loop n lst

let rewind_to st ~offset =
  if st.skip_boundary > 0 && offset < st.skip_boundary then begin
    ignore (reset_internal st) ;
    make_response st
  end else begin
    let kept, dropped =
      List.partition (fun (s : step) -> s.to_off <= offset) st.steps
    in
    let back_count =
      List.fold_left (fun acc s -> if s.skipped then acc else acc + 1) 0 dropped
    in
    if back_count > 0 then begin
      let res = Session.back back_count in
      if not res.ok then
        make_response
          ~status:"error"
          ~error:{ message = error_text_of_messages res.messages ;
                   from_off = 0 ;
                   to_off = 0 }
          st
      else begin
        st.steps <- kept ;
        if not (Session.in_proof ()) then st.last_outcome <- None ;
        make_response st
      end
    end else begin
      st.steps <- kept ;
      if not (Session.in_proof ()) then st.last_outcome <- None ;
      make_response st
    end
  end

let sync_prefix st (chunks : Session.command_chunk list) =
  let prefix = common_prefix_len st.steps chunks in
  if prefix = List.length st.steps then
    Ok ()
  else
    let diverged = drop prefix st.steps in
    let touches_skipped = List.exists (fun s -> s.skipped) diverged in
    if touches_skipped || (st.skip_boundary > 0 && prefix = 0) then begin
      let res = reset_internal st in
      if res.ok then Ok ()
      else Error (error_text_of_messages res.messages)
    end else begin
      let back_count = List.length diverged in
      let res = Session.back back_count in
      if res.ok then begin
        st.steps <- take prefix st.steps ;
        if not (Session.in_proof ()) then st.last_outcome <- None ;
        Ok ()
      end else
        Error (error_text_of_messages res.messages)
    end

let active_theorem_name st =
  match List.rev st.steps with
  | [] -> None
  | s :: _ -> if Session.in_proof () then s.theorem else None

let run_single_chunk st ~skip (chunk : Session.command_chunk) =
  let from_off = chunk.start.offset in
  let to_off = from_off + String.length chunk.text in
  let kind = classify_chunk chunk in
  match kind with
  | Forbidden cmd ->
      `Error ({ message = Printf.sprintf
                  "Interactive command '%s' is not allowed in checked scripts."
                  cmd ;
                from_off ;
                to_off },
              [])
  | _ ->
      let res =
        if skip then Session.process_skip ~start:chunk.start chunk.text
        else Session.process ~start:chunk.start chunk.text
      in
      let entries = output_entries_of_messages res.messages in
      if is_interrupted_messages res.messages then
        `Interrupted entries
      else if not res.ok then
        `Error ({ message = error_text_of_messages res.messages ;
                  from_off ;
                  to_off },
                entries)
      else
        let starts_theorem, thm_opt =
          match kind with
          | Theorem_start names ->
              (true, Some (String.concat ", " names))
          | Axiom_start name -> (true, Some name)
          | _ ->
              let msg_thm = theorem_from_messages res.messages in
              let thm =
                match msg_thm with
                | Some _ -> msg_thm
                | None -> active_theorem_name st
              in
              (false, thm)
        in
        let outcome =
          if skip then None
          else proof_outcome_of_messages ?theorem:thm_opt res.messages
        in
        let step = {
          from_off ;
          to_off ;
          tip = to_off ;
          starts_theorem ;
          theorem = thm_opt ;
          skipped = skip ;
          text = chunk.text ;
        } in
        st.steps <- st.steps @ [step] ;
        if not skip then begin
          match outcome with
          | Some _ -> st.last_outcome <- outcome
          | None ->
              if starts_theorem || not (Session.in_proof ()) then
                st.last_outcome <- None
        end ;
        `Ok entries

let check_to st ~cursor ~text ?target ?(no_skip = false) () =
  if not st.initialized then
    make_response
      ~status:"error"
      ~error:{ message = "Session not initialized" ; from_off = 0 ; to_off = 0 }
      st
  else if st.skip_boundary > 0 && cursor < st.skip_boundary then begin
    ignore (reset_internal st) ;
    make_response st
  end else
    let scan = Session.scan_commands ~filename:st.root text in
    let tip0 = current_tip st in
    if cursor < tip0 then
      rewind_to st ~offset:cursor
    else
      match sync_prefix st scan.commands with
      | Error msg ->
          make_response
            ~status:"error"
            ~error:{ message = msg ; from_off = 0 ; to_off = 0 }
            st
      | Ok () ->
          let all_msgs = ref [] in
          (* Show only the last executed chunk's output: earlier chunks in
             the same request are already behind the tip, so keeping their
             messages would display stale output (e.g. an "Imported module"
             line after a subsequent Define). *)
          let add_entries entries =
            all_msgs := entries
          in
          let skip_err = ref None in
          let interrupted = ref false in
          if st.steps = [] && not no_skip then begin
            match find_target_theorem ~cursor ?target scan.commands with
            | Some (_, target_from) when target_from > 0 ->
                let prefix_chunks =
                  List.filter
                    (fun (c : Session.command_chunk) ->
                      c.start.offset < target_from)
                    scan.commands
                in
                State.Undo.set_enabled false ;
                let rec run_skip = function
                  | [] -> ()
                  | c :: rest ->
                      begin match run_single_chunk st ~skip:true c with
                      | `Ok entries ->
                          add_entries entries ;
                          run_skip rest
                      | `Interrupted entries ->
                          add_entries entries ;
                          interrupted := true
                      | `Error (err, entries) ->
                          add_entries entries ;
                          skip_err := Some err
                      end
                in
                (try run_skip prefix_chunks
                 with Driver.Setup.UserInterrupt -> interrupted := true) ;
                State.Undo.set_enabled true ;
                if !interrupted || !skip_err <> None then begin
                  ignore (reset_internal st)
                end else begin
                  st.skip_boundary <- target_from ;
                  State.Undo.reset ()
                end
            | _ -> ()
          end ;
          if !interrupted then
            make_response ~interrupted:true ~messages:!all_msgs st
          else
            match !skip_err with
            | Some err ->
                make_response
                  ~status:"error"
                  ~messages:!all_msgs
                  ~error:err
                  ~tip_override:0
                  st
            | None ->
                let cur_tip = current_tip st in
                let to_run =
                  List.filter
                    (fun (c : Session.command_chunk) ->
                      c.start.offset >= cur_tip && c.start.offset < cursor)
                    scan.commands
                in
                let err_opt = ref None in
                let rec run_normal = function
                  | [] -> ()
                  | c :: rest ->
                      begin match run_single_chunk st ~skip:false c with
                      | `Ok entries ->
                          add_entries entries ;
                          run_normal rest
                      | `Interrupted entries ->
                          add_entries entries ;
                          interrupted := true
                      | `Error (err, entries) ->
                          add_entries entries ;
                          err_opt := Some err
                      end
                in
                (try run_normal to_run
                 with Driver.Setup.UserInterrupt -> interrupted := true) ;
                if !interrupted then
                  make_response ~interrupted:true ~messages:!all_msgs st
                else
                  match !err_opt with
                  | Some err ->
                      make_response
                        ~status:"error"
                        ~messages:!all_msgs
                        ~error:err
                        ~tip_override:err.from_off
                        st
                  | None ->
                      begin match scan.error with
                      | Some serr when serr.from_offset < cursor ->
                          make_response
                            ~status:"error"
                            ~messages:!all_msgs
                            ~error:{ message = serr.message ;
                                     from_off = serr.from_offset ;
                                     to_off = serr.to_offset }
                            st
                      | _ ->
                          make_response ~messages:!all_msgs st
                      end

let check_next st ~text =
  if not st.initialized then
    make_response
      ~status:"error"
      ~error:{ message = "Session not initialized" ; from_off = 0 ; to_off = 0 }
      st
  else
    let scan = Session.scan_commands ~filename:st.root text in
    match sync_prefix st scan.commands with
    | Error msg ->
        make_response
          ~status:"error"
          ~error:{ message = msg ; from_off = 0 ; to_off = 0 }
          st
    | Ok () ->
        let cur_tip = current_tip st in
        let next_chunk =
          List.find_opt
            (fun (c : Session.command_chunk) -> c.start.offset >= cur_tip)
            scan.commands
        in
        match next_chunk with
        | Some c -> begin
            try
              match run_single_chunk st ~skip:false c with
              | `Ok entries -> make_response ~messages:entries st
              | `Interrupted entries ->
                  make_response ~interrupted:true ~messages:entries st
              | `Error (err, entries) ->
                  make_response
                    ~status:"error"
                    ~messages:entries
                    ~error:err
                    ~tip_override:err.from_off
                    st
            with Driver.Setup.UserInterrupt ->
              make_response ~interrupted:true st
          end
        | None -> begin
            match scan.error with
            | Some serr ->
                make_response
                  ~status:"error"
                  ~error:{ message = serr.message ;
                           from_off = serr.from_offset ;
                           to_off = serr.to_offset }
                  st
            | None -> make_response st
          end

let undo_prev st =
  if not st.initialized then
    make_response
      ~status:"error"
      ~error:{ message = "Session not initialized" ; from_off = 0 ; to_off = 0 }
      st
  else
    match List.rev st.steps with
    | [] -> make_response st
    | last :: rev_rest ->
        if last.skipped || last.from_off < st.skip_boundary then
          make_response st
        else
          let res = Session.back 1 in
          if not res.ok then
            make_response
              ~status:"error"
              ~error:{ message = error_text_of_messages res.messages ;
                       from_off = 0 ;
                       to_off = 0 }
              st
          else begin
            st.steps <- List.rev rev_rest ;
            if not (Session.in_proof ()) then st.last_outcome <- None ;
            make_response st
          end

let get_string_opt fields key =
  match List.assoc_opt key fields with
  | Some (`String s) -> Some s
  | _ -> None

let get_int_opt fields key =
  match List.assoc_opt key fields with
  | Some (`Int n) -> Some n
  | _ -> None

let get_bool fields key ~default =
  match List.assoc_opt key fields with
  | Some (`Bool b) -> b
  | _ -> default

let name_mode_of_opt = function
  | Some "warn" -> `warn
  | Some "strict" -> `strict
  | _ -> `relaxed

let handle st (req : J.t) : J.t =
  match req with
  | `Assoc fields -> begin
      begin match get_int_opt fields "width" with
      | Some w -> st.display_width <- max 20 w
      | None -> ()
      end ;
      match get_string_opt fields "op" with
      | Some "init" ->
          let root = Option.value ~default:"" (get_string_opt fields "root") in
          let strict = get_bool fields "strict" ~default:false in
          let name_mode = name_mode_of_opt (get_string_opt fields "nameMode") in
          init_session st ~root ~strict ~name_mode
      | Some "format_goal" ->
          make_response st
      | Some "reset" ->
          let res = reset_internal st in
          if res.ok then make_response st
          else
            make_response
              ~status:"error"
              ~error:{ message = error_text_of_messages res.messages ;
                       from_off = 0 ;
                       to_off = 0 }
              st
      | Some "check_to" ->
          let cursor = Option.value ~default:0 (get_int_opt fields "cursor") in
          let text = Option.value ~default:"" (get_string_opt fields "text") in
          let target = get_string_opt fields "target" in
          let no_skip = get_bool fields "noSkip" ~default:false in
          check_to st ~cursor ~text ?target ~no_skip ()
      | Some "check_next" ->
          let text = Option.value ~default:"" (get_string_opt fields "text") in
          check_next st ~text
      | Some "undo_prev" ->
          undo_prev st
      | Some "check_all" ->
          let text = Option.value ~default:"" (get_string_opt fields "text") in
          check_to st ~cursor:(String.length text) ~text ~no_skip:true ()
      | Some "rewind" ->
          let offset = Option.value ~default:0 (get_int_opt fields "offset") in
          rewind_to st ~offset
      | Some op ->
          make_response
            ~status:"error"
            ~error:{ message = "Unknown operation: " ^ op ;
                     from_off = 0 ;
                     to_off = 0 }
            st
      | None ->
          make_response
            ~status:"error"
            ~error:{ message = "Missing 'op' field" ;
                     from_off = 0 ;
                     to_off = 0 }
            st
    end
  | _ ->
      make_response
        ~status:"error"
        ~error:{ message = "Request must be a JSON object" ;
                 from_off = 0 ;
                 to_off = 0 }
        st
