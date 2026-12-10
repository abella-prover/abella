(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Multi-session stdio MCP JSON-RPC 2.0 coordinator for [abella_mcp]. *)

open Abella_lib

module J = Yojson.Safe
module M = Mcp_session_manager

let get_string args key =
  match args with
  | `Assoc fields -> begin
      match List.assoc_opt key fields with
      | Some (`String s) -> Some s
      | _ -> None
    end
  | _ -> None

(* MCP tool schema registry *)

let prop_session_id =
  "session_id", `Assoc [
    "type", `String "string" ;
    "description", `String "Session ID returned by open_session." ;
  ]

let prop_path =
  "path", `Assoc [
    "type", `String "string" ;
    "description", `String "Path to the .thm or .thmod file." ;
  ]

let prop_contents =
  "contents", `Assoc [
    "type", `String "string" ;
    "description", `String
      "Optional unsaved file contents; if omitted, reads from disk." ;
  ]

let prop_line =
  "line", `Assoc [
    "type", `String "integer" ;
    "description", `String
      "1-based line number in the file. By default (position=\"after\"), \
       commands starting on or before this line are executed (inclusive)." ;
  ]

let prop_position =
  "position", `Assoc [
    "type", `String "string" ;
    "enum", `List [`String "after" ; `String "before"] ;
    "description", `String
      "Whether to inspect/probe \"after\" running commands starting on \
       line (default, inclusive) or \"before\" line (exclusive)." ;
  ]

let prop_focus =
  "focus", `Assoc [
    "type", `String "boolean" ;
    "description", `String
      "When the proof state is unfocused (waiting for a bullet), \
       speculatively focus the next expected subgoal." ;
  ]

let prop_strict =
  "strict", `Assoc [
    "type", `String "boolean" ;
    "description", `String "Treat stratification warnings as errors." ;
  ]

let prop_name_mode =
  "name_mode", `Assoc [
    "type", `String "string" ;
    "enum", `List [`String "relaxed" ; `String "warn" ; `String "strict"] ;
    "description", `String "Handling of system-generated names." ;
  ]

let prop_interactions =
  "interactions", `Assoc [
    "type", `String "boolean" ;
    "description", `String
      "Return the per-command proof interaction trace (all subgoals with \
       their variables, hypotheses, and goals after each proof step)." ;
  ]

let prop_only =
  "only", `Assoc [
    "type", `String "string" ;
    "description", `String
      "Admit earlier theorems, check only the named theorem, and stop \
       after it (mutually exclusive with skip)." ;
  ]

let prop_skip =
  "skip", `Assoc [
    "type", `String "string" ;
    "description", `String
      "Start checking from the named theorem or a 1-based line number \
       (written as a string) onwards, admitting earlier theorems \
       (mutually exclusive with only)." ;
  ]

let prop_all_subgoals =
  "all_subgoals", `Assoc [
    "type", `String "boolean" ;
    "description", `String
      "Include the focused subgoal (when present) plus all pending and \
       bulleted sibling subgoals (with their variables, hypotheses, and \
       goals) in display order as a \"subgoals\" array." ;
  ]

let prop_timeout =
  "timeout", `Assoc [
    "type", `String "number" ;
    "description", `String
      "Timeout in seconds for proof checking (default 60). The request \
       fails with a recoverable \"timeout\" error if exceeded; the \
       incremental prefix cache is preserved." ;
  ]

let tool_schema ~name ~description ~properties ~required =
  `Assoc [
    "name", `String name ;
    "description", `String description ;
    "inputSchema", `Assoc [
      "type", `String "object" ;
      "properties", `Assoc properties ;
      "required", `List (List.map (fun s -> `String s) required) ;
    ] ;
  ]

let tools_list_json : J.t =
  `Assoc [
    "tools", `List [
      tool_schema
        ~name:"open_session"
        ~description:
          "Open an isolated Abella prover session and return a session_id. \
           Call this before using any proof tools."
        ~properties:[
          ("cwd", `Assoc [
             "type", `String "string" ;
             "description", `String
               "Optional working directory for resolving relative paths and \
                imports in this session." ;
           ]) ;
          ("label", `Assoc [
             "type", `String "string" ;
             "description", `String
               "Optional short caller-chosen identifier for diagnostics." ;
           ]) ;
        ]
        ~required:[] ;
      tool_schema
        ~name:"close_session"
        ~description:
          "Close an Abella prover session and terminate its worker process."
        ~properties:[prop_session_id]
        ~required:["session_id"] ;
      tool_schema
        ~name:"list_sessions"
        ~description:
          "List active Abella prover sessions, their metadata, and capacity."
        ~properties:[]
        ~required:[] ;
      tool_schema
        ~name:"close_all_sessions"
        ~description:
          "Close all active Abella prover sessions and terminate their worker \
           processes."
        ~properties:[]
        ~required:[] ;
      tool_schema
        ~name:"check_file"
        ~description:
          "Incrementally check an Abella .thm/.thmod file using prefix-undo \
           caching. Supports theorem-scoped checking (only/skip) and full \
           per-command interaction traces (interactions=true)."
        ~properties:[
          prop_session_id ;
          prop_path ;
          prop_contents ;
          prop_strict ;
          prop_name_mode ;
          prop_interactions ;
          prop_only ;
          prop_skip ;
          prop_timeout ;
        ]
        ~required:["session_id" ; "path"] ;
      tool_schema
        ~name:"get_state"
        ~description:
          "Get the Abella proof state (hypotheses, variables, goals) at a \
           given line (inclusive by default; use position=\"before\" for \
           state before that line, focus=true for unfocused branches, and \
           all_subgoals=true to return the focused, pending, and bulleted \
           subgoals)."
        ~properties:[
          prop_session_id ;
          prop_path ;
          prop_line ;
          prop_position ;
          prop_focus ;
          prop_all_subgoals ;
          prop_contents ;
          prop_strict ;
          prop_name_mode ;
          prop_skip ;
          prop_timeout ;
        ]
        ~required:["session_id" ; "path" ; "line"] ;
      tool_schema
        ~name:"try_tactic"
        ~description:
          "Speculatively run one or more tactics/commands at a given line \
           (inclusive by default; use position=\"before\" to probe before \
           that line) without modifying the file or cached state. At an \
           unfocused subgoal, pass focus=true or include the leading bullet \
           in tactic. Warnings from the tactic include tactic_line and \
           tactic_col. A command from the tactic that fails is reported with \
           failed_command and its 0-based offset in the normalized tactic as \
           failed_command_offset."
        ~properties:[
          prop_session_id ;
          prop_path ;
          prop_line ;
          prop_position ;
          prop_focus ;
          ("tactic", `Assoc [
             "type", `String "string" ;
             "description", `String
               "Abella tactic, bullet, or multi-command sequence (e.g. \
                \"- apply H. search.\") to test (trailing '.' added if \
                omitted)." ;
           ]) ;
          prop_contents ;
          prop_strict ;
          prop_name_mode ;
          prop_skip ;
          prop_timeout ;
        ]
        ~required:["session_id" ; "path" ; "line" ; "tactic"] ;
      tool_schema
        ~name:"search_lemmas"
        ~description:
          "Search lemmas in scope by substring against name or statement."
        ~properties:[
          prop_session_id ;
          prop_path ;
          ("query", `Assoc [
             "type", `String "string" ;
             "description", `String
               "Case-insensitive substring to match (empty string lists all)." ;
           ]) ;
          prop_line ;
          ("limit", `Assoc [
             "type", `String "integer" ;
             "description", `String
               "Maximum number of matches to return (default 20)." ;
           ]) ;
          prop_contents ;
          prop_timeout ;
        ]
        ~required:["session_id" ; "path" ; "query"] ;
      tool_schema
        ~name:"show"
        ~description:
          "Show the statement or clauses of a theorem, sealed type, or \
           inductive definition in scope."
        ~properties:[
          prop_session_id ;
          prop_path ;
          ("name", `Assoc [
             "type", `String "string" ;
             "description", `String
               "Name of the theorem, sealed type, or defined predicate." ;
           ]) ;
          prop_line ;
          prop_contents ;
          prop_timeout ;
        ]
        ~required:["session_id" ; "path" ; "name"] ;
      tool_schema
        ~name:"reset"
        ~description:"Clear the incremental session cache."
        ~properties:[prop_session_id]
        ~required:["session_id"] ;
    ]
  ]

(* JSON-RPC 2.0 framing *)

let rpc_result id result =
  `Assoc [
    "jsonrpc", `String "2.0" ;
    "id", id ;
    "result", result ;
  ]

let rpc_error id code message =
  `Assoc [
    "jsonrpc", `String "2.0" ;
    "id", id ;
    "error", `Assoc [
      "code", `Int code ;
      "message", `String message ;
    ] ;
  ]

let error_payload ?code ?(extra = []) message =
  let err_fields =
    match code with
    | None -> ["message", `String message]
    | Some c -> ["code", `String c ; "message", `String message]
  in
  `Assoc (
    ("ok", `Bool false)
    :: ("error", `Assoc err_fields)
    :: extra
  )

let wrap_tool_result json =
  let is_error =
    match json with
    | `Assoc fields ->
        List.assoc_opt "ok" fields = Some (`Bool false)
        && List.assoc_opt "recoverable" fields <> Some (`Bool true)
    | _ -> false
  in
  `Assoc [
    "content", `List [
      `Assoc [
        "type", `String "text" ;
        "text", `String (J.to_string json) ;
      ]
    ] ;
    "isError", `Bool is_error ;
  ]

let send_json proto_out json =
  output_string proto_out (J.to_string json) ;
  output_char proto_out '\n' ;
  flush proto_out

let is_worker_tool = function
  | "check_file" | "get_state" | "try_tactic"
  | "search_lemmas" | "show" | "reset" -> true
  | _ -> false

let handle_open_session mgr ~now args =
  let cwd = get_string args "cwd" in
  let label = get_string args "label" in
  match M.open_session mgr ~now ?cwd ?label () with
  | Ok s ->
      let fields =
        [
          "ok", `Bool true ;
          "session_id", `String s.id ;
          "ttl_seconds", `Int (int_of_float (M.session_ttl mgr)) ;
          "active_sessions", `Int (M.active_count mgr) ;
          "max_sessions", `Int (M.max_sessions mgr) ;
        ]
      in
      let fields =
        match s.M.label with
        | Some label -> fields @ ["label", `String label]
        | None -> fields
      in
      `Assoc fields
  | Error (code, msg) ->
      let extra =
        if code = "max_sessions_reached" then
          [
            "active_sessions", `Int (M.active_count mgr) ;
            "max_sessions", `Int (M.max_sessions mgr) ;
          ]
        else []
      in
      error_payload ~code ~extra msg

let handle_close_session mgr proto_out args =
  match get_string args "session_id" with
  | None ->
      error_payload
        "Missing required string parameter: session_id. \
         Call open_session first to obtain a session_id."
  | Some id ->
      match M.close_session mgr id with
      | Error (code, msg) -> error_payload ~code msg
      | Ok orphaned ->
          List.iter
            (fun (r : M.pending_req) ->
              let err = error_payload ~code:"session_closed" "Session closed" in
              send_json proto_out (rpc_result r.rpc_id (wrap_tool_result err)))
            orphaned ;
          `Assoc [
            "ok", `Bool true ;
            "session_id", `String id ;
          ]

let session_info_json ~now (s : M.session) =
  let base =
    [
      "session_id", `String s.id ;
      "idle_seconds", `Float (max 0.0 (now -. s.last_active)) ;
      "busy", `Bool (s.in_flight <> None) ;
      "queued_requests", `Int (Queue.length s.pending) ;
    ]
  in
  let base =
    match s.label with
    | Some l -> base @ ["label", `String l]
    | None -> base
  in
  let base =
    match s.cwd with
    | Some d -> base @ ["cwd", `String d]
    | None -> base
  in
  `Assoc base

let handle_list_sessions mgr ~now =
  let sessions = M.list_sessions mgr ~now in
  `Assoc [
    "ok", `Bool true ;
    "active_sessions", `Int (List.length sessions) ;
    "max_sessions", `Int (M.max_sessions mgr) ;
    "ttl_seconds", `Int (int_of_float (M.session_ttl mgr)) ;
    "sessions", `List (List.map (session_info_json ~now) sessions) ;
  ]

let handle_close_all_sessions mgr proto_out =
  let closed = M.close_all_sessions mgr in
  List.iter
    (fun (_id, orphaned) ->
      List.iter
        (fun (r : M.pending_req) ->
          let err = error_payload ~code:"session_closed" "Session closed" in
          send_json proto_out (rpc_result r.rpc_id (wrap_tool_result err)))
        orphaned)
    closed ;
  let ids = List.map (fun (id, _) -> `String id) closed in
  `Assoc [
    "ok", `Bool true ;
    "closed_count", `Int (List.length closed) ;
    "closed_sessions", `List ids ;
  ]

let fail_crashed_session mgr proto_out s =
  let failed = M.handle_worker_crash mgr s in
  List.iter
    (fun (rpc_id, msg) ->
      let err = error_payload ~code:"worker_exited" msg in
      send_json proto_out (rpc_result rpc_id (wrap_tool_result err)))
    failed

let flush_session mgr proto_out s =
  match M.flush_writes s with
  | `Ok | `Again -> ()
  | `Broken -> fail_crashed_session mgr proto_out s

let handle_worker_call mgr proto_out ~now id name args =
  match get_string args "session_id" with
  | None ->
      let err =
        error_payload
          "Missing required string parameter: session_id. \
           Call open_session first to obtain a session_id."
      in
      send_json proto_out (rpc_result id (wrap_tool_result err))
  | Some session_id ->
      let req : M.pending_req = { rpc_id = id ; tool = name ; args } in
      match M.enqueue_request mgr ~now ~session_id req with
      | Error (code, msg) ->
          let err = error_payload ~code msg in
          send_json proto_out (rpc_result id (wrap_tool_result err))
      | Ok () ->
          Option.iter
            (fun s ->
              if M.has_pending_writes s then
                flush_session mgr proto_out s)
            (M.find_session mgr session_id)

let instructions_text session_ttl =
  Printf.sprintf
    "Call open_session once (optionally passing cwd) to obtain a \
     session_id, pass that session_id to all proof tools (check_file, \
     get_state, try_tactic, search_lemmas, show, reset), and call \
     close_session when done. Use list_sessions or close_all_sessions to \
     inspect or clean up active sessions. Sessions idle for %.0f seconds are \
     automatically reaped."
    session_ttl

let handle_stdin_line mgr proto_out line =
  let trimmed = String.trim line in
  if trimmed = "" then ()
  else
    match J.from_string trimmed with
    | exception Yojson.Json_error e ->
        send_json proto_out (rpc_error `Null (-32700) ("Parse error: " ^ e))
    | `Assoc fields -> begin
        let id_opt = List.assoc_opt "id" fields in
        let method_name =
          match List.assoc_opt "method" fields with
          | Some (`String m) -> Some m
          | _ -> None
        in
        let params =
          match List.assoc_opt "params" fields with
          | Some p -> p
          | None -> `Assoc []
        in
        match method_name, id_opt with
        | None, _ ->
            Option.iter
              (fun id ->
                send_json proto_out (rpc_error id (-32600) "Invalid Request"))
              id_opt
        | Some _, None -> ()
        | Some "initialize", Some id ->
            let instructions = instructions_text (M.session_ttl mgr) in
            send_json proto_out
              (rpc_result id (`Assoc [
                "protocolVersion", `String "2024-11-05" ;
                "capabilities", `Assoc [ "tools", `Assoc [] ] ;
                "serverInfo", `Assoc [
                  "name", `String "abella_mcp" ;
                  "version", `String Version.version ;
                ] ;
                "instructions", `String instructions ;
              ]))
        | Some "ping", Some id ->
            send_json proto_out (rpc_result id (`Assoc []))
        | Some "tools/list", Some id ->
            send_json proto_out (rpc_result id tools_list_json)
        | Some "tools/call", Some id -> begin
            match get_string params "name" with
            | None ->
                send_json proto_out (rpc_error id (-32602) "Missing tool name")
            | Some name ->
                let args =
                  match params with
                  | `Assoc pf ->
                      Option.value
                        (List.assoc_opt "arguments" pf)
                        ~default:(`Assoc [])
                  | _ -> `Assoc []
                in
                let now = Unix.gettimeofday () in
                if name = "open_session" then
                  let res = handle_open_session mgr ~now args in
                  send_json proto_out (rpc_result id (wrap_tool_result res))
                else if name = "close_session" then
                  let res = handle_close_session mgr proto_out args in
                  send_json proto_out (rpc_result id (wrap_tool_result res))
                else if name = "list_sessions" then
                  let res = handle_list_sessions mgr ~now in
                  send_json proto_out (rpc_result id (wrap_tool_result res))
                else if name = "close_all_sessions" then
                  let res = handle_close_all_sessions mgr proto_out in
                  send_json proto_out (rpc_result id (wrap_tool_result res))
                else if is_worker_tool name then
                  handle_worker_call mgr proto_out ~now id name args
                else
                  let err = error_payload ("Unknown tool: " ^ name) in
                  send_json proto_out (rpc_result id (wrap_tool_result err))
          end
        | Some m, Some id ->
            send_json proto_out
              (rpc_error id (-32601) ("Method not found: " ^ m))
      end
    | _ ->
        send_json proto_out (rpc_error `Null (-32600) "Invalid Request")

let handle_worker_readable mgr proto_out (s : M.session) =
  match M.read_lines s with
  | `Again -> ()
  | `Eof -> fail_crashed_session mgr proto_out s
  | `Lines lines ->
      List.iter
        (fun line ->
          let trimmed = String.trim line in
          if trimmed <> "" then begin
            s.last_active <- Unix.gettimeofday () ;
            let json =
              try J.from_string trimmed
              with Yojson.Json_error e ->
                error_payload ("Invalid worker response JSON: " ^ e)
            in
            begin match s.in_flight with
            | None -> ()
            | Some req ->
                s.in_flight <- None ;
                send_json proto_out
                  (rpc_result req.rpc_id (wrap_tool_result json)) ;
                M.start_next_if_idle s ;
                if M.has_pending_writes s then
                  flush_session mgr proto_out s
            end
          end)
        lines

let read_stdin_lines stdin_buf =
  let scratch = Bytes.create 8192 in
  let rec drain () =
    match Unix.read Unix.stdin scratch 0 8192 with
    | 0 -> true
    | n ->
        Buffer.add_subbytes stdin_buf scratch 0 n ;
        drain ()
    | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) ->
        false
    | exception Unix.Unix_error (Unix.EINTR, _, _) ->
        drain ()
    | exception Unix.Unix_error _ ->
        true
  in
  let eof = drain () in
  let lines = M.extract_lines stdin_buf in
  (lines, eof)

let run ~max_sessions ~session_ttl () =
  let proto_fd = Unix.dup Unix.stdout in
  Unix.set_close_on_exec proto_fd ;
  Unix.dup2 Unix.stderr Unix.stdout ;
  let proto_out = Unix.out_channel_of_descr proto_fd in
  (* SIGPIPE / SIGTERM are unavailable on Windows; ignore failure there. *)
  let try_set_signal s h =
    try Sys.set_signal s h with Invalid_argument _ -> ()
  in
  try_set_signal Sys.sigpipe Sys.Signal_ignore ;
  let shutdown_requested = ref false in
  let request_shutdown _ = shutdown_requested := true in
  try_set_signal Sys.sigterm (Sys.Signal_handle request_shutdown) ;
  try_set_signal Sys.sigint (Sys.Signal_handle request_shutdown) ;
  Unix.set_nonblock Unix.stdin ;
  let mgr = M.create ~max_sessions ~session_ttl () in
  let stdin_buf = Buffer.create 4096 in
  let stdin_eof = ref false in
  let loop () =
    while not !shutdown_requested && not !stdin_eof do
      let now = Unix.gettimeofday () in
      ignore (M.reap_stale mgr ~now) ;
      let read_fds = ref [Unix.stdin] in
      let write_fds = ref [] in
      M.iter_sessions mgr (fun (s : M.session) ->
        begin match s.from_worker with
        | Some fd -> read_fds := fd :: !read_fds
        | None -> ()
        end ;
        if M.has_pending_writes s then
          match s.to_worker with
          | Some fd -> write_fds := fd :: !write_fds
          | None -> ()) ;
      let timeout = M.next_reap_timeout mgr ~now in
      match Unix.select !read_fds !write_fds [] timeout with
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
      | (ready_r, ready_w, _) ->
          let sessions_snapshot =
            let acc = ref [] in
            M.iter_sessions mgr (fun s -> acc := s :: !acc) ;
            !acc
          in
          List.iter
            (fun (s : M.session) ->
              match s.to_worker with
              | Some fd when List.mem fd ready_w ->
                  flush_session mgr proto_out s
              | _ -> ())
            sessions_snapshot ;
          List.iter
            (fun (s : M.session) ->
              match s.from_worker with
              | Some fd when List.mem fd ready_r ->
                  handle_worker_readable mgr proto_out s
              | _ -> ())
            sessions_snapshot ;
          if List.mem Unix.stdin ready_r then begin
            let (lines, eof) = read_stdin_lines stdin_buf in
            List.iter (handle_stdin_line mgr proto_out) lines ;
            if eof then begin
              let trailing = Buffer.contents stdin_buf in
              Buffer.clear stdin_buf ;
              if String.trim trailing <> "" then
                handle_stdin_line mgr proto_out trailing ;
              stdin_eof := true
            end
          end
    done
  in
  Fun.protect ~finally:(fun () -> M.shutdown_all mgr) loop ;
  0
