(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Alcotest

module J = Yojson.Safe
module M = Mcp_session_manager

let mcp_exe () =
  let candidates = [
    Filename.concat (Sys.getcwd ()) "../bin/abella_mcp.exe" ;
    Filename.concat (Sys.getcwd ()) "_build/default/bin/abella_mcp.exe" ;
  ] in
  match List.find_opt Sys.file_exists candidates with
  | Some p -> p
  | None -> failf "Cannot find abella_mcp.exe in %s" (Sys.getcwd ())

let field key = function
  | `Assoc fields -> List.assoc_opt key fields
  | _ -> None

let get_bool key json =
  match field key json with
  | Some (`Bool b) -> b
  | _ -> failf "Expected bool field %s in %s" key (J.to_string json)

let get_int key json =
  match field key json with
  | Some (`Int n) -> n
  | _ -> failf "Expected int field %s in %s" key (J.to_string json)

let get_string key json =
  match field key json with
  | Some (`String s) -> s
  | _ -> failf "Expected string field %s in %s" key (J.to_string json)

let contains_sub ~needle haystack =
  let nl = String.length needle and hl = String.length haystack in
  let rec spin i =
    i + nl <= hl && (String.sub haystack i nl = needle || spin (i + 1))
  in
  nl = 0 || spin 0

(* Coordinator process harness *)

type proc = {
  pid : int ;
  to_srv : out_channel ;
  from_srv : in_channel ;
  mutable closed : bool ;
}

let spawn_coordinator ?(args = []) () =
  let exe = mcp_exe () in
  let argv = Array.of_list (exe :: args) in
  let (in_r, in_w) = Unix.pipe () in
  let (out_r, out_w) = Unix.pipe () in
  Unix.set_close_on_exec in_w ;
  Unix.set_close_on_exec out_r ;
  let pid = Unix.create_process exe argv in_r out_w Unix.stderr in
  Unix.close in_r ;
  Unix.close out_w ;
  {
    pid ;
    to_srv = Unix.out_channel_of_descr in_w ;
    from_srv = Unix.in_channel_of_descr out_r ;
    closed = false ;
  }

let close_coordinator p =
  if not p.closed then begin
    p.closed <- true ;
    (try close_out p.to_srv with _ -> ()) ;
    (try close_in p.from_srv with _ -> ()) ;
    let rec wait () =
      match Unix.waitpid [] p.pid with
      | (_, st) -> st
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait ()
      | exception Unix.Unix_error (Unix.ECHILD, _, _) -> Unix.WEXITED 0
    in
    ignore (wait ())
  end

let with_coordinator ?args f =
  let p = spawn_coordinator ?args () in
  Fun.protect ~finally:(fun () -> close_coordinator p) (fun () -> f p)

let send_rpc p req =
  output_string p.to_srv (J.to_string req) ;
  output_char p.to_srv '\n' ;
  flush p.to_srv

let read_rpc p =
  let line = input_line p.from_srv in
  J.from_string line

let rpc_call p ~id ~tool ~args =
  let req =
    `Assoc [
      "jsonrpc", `String "2.0" ;
      "id", `Int id ;
      "method", `String "tools/call" ;
      "params", `Assoc [
        "name", `String tool ;
        "arguments", args ;
      ] ;
    ]
  in
  send_rpc p req ;
  read_rpc p

let unwrap_tool_result resp =
  let result =
    match field "result" resp with
    | Some r -> r
    | None -> failf "Expected result in RPC response: %s" (J.to_string resp)
  in
  let is_err = get_bool "isError" result in
  let text =
    match field "content" result with
    | Some (`List (`Assoc item :: _)) -> begin
        match List.assoc_opt "text" item with
        | Some (`String s) -> s
        | _ -> failf "Missing text in content item"
      end
    | _ -> failf "Unexpected content in tool result: %s" (J.to_string result)
  in
  (is_err, J.from_string text)

let open_session p ?cwd ?label ~id () =
  let fields =
    (match cwd with Some d -> ["cwd", `String d] | None -> [])
    @ (match label with Some l -> ["label", `String l] | None -> [])
  in
  let resp = rpc_call p ~id ~tool:"open_session" ~args:(`Assoc fields) in
  unwrap_tool_result resp

let close_session p ~id ~session_id =
  let resp =
    rpc_call p ~id ~tool:"close_session"
      ~args:(`Assoc ["session_id", `String session_id])
  in
  unwrap_tool_result resp

let sample_thm_a =
  "Theorem t_one : true -> true.\n\
   intros.\n\
   search.\n"

let sample_thm_b =
  "Theorem t_two : true -> true -> true.\n\
   intros.\n\
   search.\n"

(* 1. Negotiation enforcement *)
let test_negotiation_enforcement () =
  with_coordinator (fun p ->
    let init_req =
      `Assoc [
        "jsonrpc", `String "2.0" ;
        "id", `Int 1 ;
        "method", `String "initialize" ;
        "params", `Assoc [] ;
      ]
    in
    send_rpc p init_req ;
    let init_resp = read_rpc p in
    let result = Option.get (field "result" init_resp) in
    let instr = get_string "instructions" result in
    check bool "instructions mention open_session" true
      (contains_sub ~needle:"open_session" instr) ;

    (* Missing session_id *)
    let (is_err, body) =
      rpc_call p ~id:2 ~tool:"check_file"
        ~args:(`Assoc [
          "path", `String "a.thm" ;
          "contents", `String sample_thm_a ;
        ])
      |> unwrap_tool_result
    in
    check bool "missing session_id isError" true is_err ;
    check bool "missing session_id ok=false" false (get_bool "ok" body) ;
    let msg = get_string "message" (Option.get (field "error" body)) in
    check bool "actionable missing session_id msg" true
      (contains_sub ~needle:"open_session" msg) ;

    (* Bogus session_id *)
    let (is_err, body) =
      rpc_call p ~id:3 ~tool:"reset"
        ~args:(`Assoc ["session_id", `String "deadbeef00000000"])
      |> unwrap_tool_result
    in
    check bool "bogus session_id isError" true is_err ;
    check string "session_not_found code" "session_not_found"
      (get_string "code" (Option.get (field "error" body))) ;

    (* Open, use, close, then reuse closed session *)
    let (is_err, opened) = open_session p ~id:4 () in
    check bool "open ok" false is_err ;
    let sid = get_string "session_id" opened in
    let (is_err, closed) = close_session p ~id:5 ~session_id:sid in
    check bool "close ok" false is_err ;
    check string "closed id matches" sid (get_string "session_id" closed) ;

    let (is_err, after_close) =
      rpc_call p ~id:6 ~tool:"reset"
        ~args:(`Assoc ["session_id", `String sid])
      |> unwrap_tool_result
    in
    check bool "closed session rejected" true is_err ;
    check string "closed session code" "session_not_found"
      (get_string "code" (Option.get (field "error" after_close))))

(* 2. Multi-session cache isolation *)
let test_multi_session_isolation () =
  with_coordinator (fun p ->
    let (_, o1) = open_session p ~id:1 ~label:"s1" () in
    let (_, o2) = open_session p ~id:2 ~label:"s2" () in
    let s1 = get_string "session_id" o1 in
    let s2 = get_string "session_id" o2 in
    check bool "distinct session ids" true (s1 <> s2) ;
    check string "open echoes label" "s1" (get_string "label" o1) ;

    let (e1, r1) =
      rpc_call p ~id:3 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String s1 ;
          "path", `String "virtual_iso.thm" ;
          "contents", `String sample_thm_a ;
        ])
      |> unwrap_tool_result
    in
    check bool "s1 check ok" false e1 ;
    check int "s1 reused 0" 0 (get_int "reused_prefix" r1) ;

    let (e2, r2) =
      rpc_call p ~id:4 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String s2 ;
          "path", `String "virtual_iso.thm" ;
          "contents", `String sample_thm_b ;
        ])
      |> unwrap_tool_result
    in
    check bool "s2 check ok" false e2 ;
    check int "s2 reused 0" 0 (get_int "reused_prefix" r2) ;

    (* Reset s2; s1's prefix cache must remain intact *)
    let (er, _) =
      rpc_call p ~id:5 ~tool:"reset" ~args:(`Assoc ["session_id", `String s2])
      |> unwrap_tool_result
    in
    check bool "s2 reset ok" false er ;

    let (e1b, r1b) =
      rpc_call p ~id:6 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String s1 ;
          "path", `String "virtual_iso.thm" ;
          "contents", `String sample_thm_a ;
        ])
      |> unwrap_tool_result
    in
    check bool "s1 re-check ok" false e1b ;
    check bool "s1 kept prefix cache" true (get_int "reused_prefix" r1b > 0))

(* 3. Max session multiplicity *)
let test_max_sessions () =
  with_coordinator ~args:["--max-sessions"; "2"] (fun p ->
    let (e1, o1) = open_session p ~id:1 () in
    let (e2, _) = open_session p ~id:2 () in
    check bool "s1 opened" false e1 ;
    check bool "s2 opened" false e2 ;
    let (e3, o3) = open_session p ~id:3 () in
    check bool "s3 rejected" true e3 ;
    check string "max_sessions_reached" "max_sessions_reached"
      (get_string "code" (Option.get (field "error" o3))) ;

    let s1 = get_string "session_id" o1 in
    let (ec, _) = close_session p ~id:4 ~session_id:s1 in
    check bool "close s1 ok" false ec ;

    let (e3b, _) = open_session p ~id:5 () in
    check bool "s3 succeeds after close" false e3b)

(* 4. Stale session reaping *)
let test_stale_session_reaping () =
  let args = ["--max-sessions"; "2"; "--session-ttl"; "0.6"] in
  with_coordinator ~args (fun p ->
    let (_, o1) = open_session p ~id:1 () in
    let (_, o2) = open_session p ~id:2 () in
    let s1 = get_string "session_id" o1 in
    let s2 = get_string "session_id" o2 in

    (* Keep s2 active past s1's 0.6s TTL *)
    for i = 1 to 3 do
      Unix.sleepf 0.3 ;
      let (e2, _) =
        rpc_call p ~id:(10 + i) ~tool:"reset"
          ~args:(`Assoc ["session_id", `String s2])
        |> unwrap_tool_result
      in
      check bool "s2 stays alive" false e2
    done ;

    (* s1 should now be reaped *)
    let (e1, r1) =
      rpc_call p ~id:20 ~tool:"reset"
        ~args:(`Assoc ["session_id", `String s1])
      |> unwrap_tool_result
    in
    check bool "s1 reaped" true e1 ;
    check string "s1 session_not_found" "session_not_found"
      (get_string "code" (Option.get (field "error" r1))) ;

    (* Capacity slot was reclaimed *)
    let (e3, _) = open_session p ~id:21 () in
    check bool "new session succeeds in freed slot" false e3)

(* 5. Concurrent multiplexing *)
let test_concurrent_multiplexing () =
  with_coordinator (fun p ->
    let (_, o1) = open_session p ~id:1 () in
    let (_, o2) = open_session p ~id:2 () in
    let s1 = get_string "session_id" o1 in
    let s2 = get_string "session_id" o2 in

    let req1 =
      `Assoc [
        "jsonrpc", `String "2.0" ;
        "id", `Int 10 ;
        "method", `String "tools/call" ;
        "params", `Assoc [
          "name", `String "check_file" ;
          "arguments", `Assoc [
            "session_id", `String s1 ;
            "path", `String "m1.thm" ;
            "contents", `String sample_thm_a ;
          ] ;
        ] ;
      ]
    in
    let req2 =
      `Assoc [
        "jsonrpc", `String "2.0" ;
        "id", `Int 11 ;
        "method", `String "tools/call" ;
        "params", `Assoc [
          "name", `String "check_file" ;
          "arguments", `Assoc [
            "session_id", `String s2 ;
            "path", `String "m2.thm" ;
            "contents", `String sample_thm_b ;
          ] ;
        ] ;
      ]
    in
    (* Send both before reading either *)
    send_rpc p req1 ;
    send_rpc p req2 ;
    let r_a = read_rpc p in
    let r_b = read_rpc p in
    let ids =
      List.sort compare [get_int "id" r_a ; get_int "id" r_b]
    in
    check (list int) "both rpc ids returned" [10; 11] ids ;
    let (ea, _) = unwrap_tool_result r_a in
    let (eb, _) = unwrap_tool_result r_b in
    check bool "first response ok" false ea ;
    check bool "second response ok" false eb)

(* 6. Worker crash containment *)
let test_worker_crash_containment () =
  let mgr =
    M.create ~max_sessions:4 ~session_ttl:60.0 ~worker_exe:(mcp_exe ()) ()
  in
  Fun.protect
    ~finally:(fun () -> M.shutdown_all mgr)
    (fun () ->
      let now = Unix.gettimeofday () in
      let s1 = Result.get_ok (M.open_session mgr ~now ()) in
      let s2 = Result.get_ok (M.open_session mgr ~now ()) in
      let req1 : M.pending_req = {
        rpc_id = `Int 1 ;
        tool = "reset" ;
        args = `Assoc [] ;
      } in
      let req2 : M.pending_req = {
        rpc_id = `Int 2 ;
        tool = "reset" ;
        args = `Assoc [] ;
      } in
      (* Enqueue on s1, then kill s1's worker *)
      ignore (M.enqueue_request mgr ~now ~session_id:s1.id req1) ;
      Unix.kill s1.pid Sys.sigkill ;
      let failed = M.handle_worker_crash mgr s1 in
      check int "one orphaned request reported" 1 (List.length failed) ;
      check int "active count decremented" 1 (M.active_count mgr) ;

      (* s2 remains healthy *)
      ignore (M.enqueue_request mgr ~now ~session_id:s2.id req2) ;
      let rec flush_loop () =
        match M.flush_writes s2 with
        | `Ok -> ()
        | `Again -> Unix.sleepf 0.005 ; flush_loop ()
        | `Broken -> fail "s2 unexpectedly broken"
      in
      flush_loop () ;
      let rec read_loop () =
        match M.read_lines s2 with
        | `Lines (line :: _) ->
            let json = J.from_string line in
            check bool "s2 reset ok after s1 crash" true (get_bool "ok" json)
        | `Lines [] | `Again -> Unix.sleepf 0.005 ; read_loop ()
        | `Eof -> fail "s2 unexpectedly hit EOF"
      in
      read_loop ())

(* 7. Per-session cwd isolation *)
let make_temp_dir prefix =
  let base = Filename.temp_dir prefix "" in
  base

let write_text path content =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch)
    (fun () -> output_string ch content)

let rec rm_rf path =
  if Sys.file_exists path then
    if Sys.is_directory path then begin
      Array.iter (fun f -> rm_rf (Filename.concat path f)) (Sys.readdir path) ;
      Unix.rmdir path
    end else
      Unix.unlink path

let test_cwd_isolation () =
  let d1 = make_temp_dir "abella_mcp_d1" in
  let d2 = make_temp_dir "abella_mcp_d2" in
  Fun.protect
    ~finally:(fun () -> rm_rf d1 ; rm_rf d2)
    (fun () ->
      write_text (Filename.concat d1 "foo.thm") sample_thm_a ;
      write_text (Filename.concat d2 "foo.thm") sample_thm_b ;
      with_coordinator (fun p ->
        (* Invalid cwd rejected *)
        let (ebad, rbad) =
          open_session p ~id:1 ~cwd:"/nonexistent_abella_mcp_dir_xyz" ()
        in
        check bool "invalid cwd rejected" true ebad ;
        check string "invalid_cwd code" "invalid_cwd"
          (get_string "code" (Option.get (field "error" rbad))) ;

        let (e1, o1) = open_session p ~id:2 ~cwd:d1 () in
        let (e2, o2) = open_session p ~id:3 ~cwd:d2 () in
        check bool "open d1 ok" false e1 ;
        check bool "open d2 ok" false e2 ;
        let s1 = get_string "session_id" o1 in
        let s2 = get_string "session_id" o2 in

        let (ec1, _) =
          rpc_call p ~id:4 ~tool:"check_file"
            ~args:(`Assoc ["session_id", `String s1; "path", `String "foo.thm"])
          |> unwrap_tool_result
        in
        let (ec2, _) =
          rpc_call p ~id:5 ~tool:"check_file"
            ~args:(`Assoc ["session_id", `String s2; "path", `String "foo.thm"])
          |> unwrap_tool_result
        in
        check bool "s1 relative check ok" false ec1 ;
        check bool "s2 relative check ok" false ec2 ;

        let (es1, rs1) =
          rpc_call p ~id:6 ~tool:"show"
            ~args:(`Assoc [
              "session_id", `String s1 ;
              "path", `String "foo.thm" ;
              "name", `String "t_one" ;
            ])
          |> unwrap_tool_result
        in
        let (es2, rs2) =
          rpc_call p ~id:7 ~tool:"show"
            ~args:(`Assoc [
              "session_id", `String s2 ;
              "path", `String "foo.thm" ;
              "name", `String "t_two" ;
            ])
          |> unwrap_tool_result
        in
        check bool "s1 sees t_one" false es1 ;
        check string "s1 show name" "t_one" (get_string "name" rs1) ;
        check bool "s2 sees t_two" false es2 ;
        check string "s2 show name" "t_two" (get_string "name" rs2)))

let sample_strict_thm =
  "Kind s_i type.\n\
   Type s_p s_i -> prop.\n\
   Theorem s_t : forall (x y : s_i), s_p x -> s_p y -> s_p x.\n\
   intros.\n\
   clear H2.\n\
   search.\n"

(* 8. Per-call name_mode *)
let test_name_mode_per_call () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let check_with id name_mode =
      let fields =
        [
          "session_id", `String sid ;
          "path", `String "name_mode.thm" ;
          "contents", `String sample_strict_thm ;
        ]
        @ (match name_mode with
           | Some m -> ["name_mode", `String m]
           | None -> [])
      in
      rpc_call p ~id ~tool:"check_file" ~args:(`Assoc fields)
      |> unwrap_tool_result
    in
    let (e1, r1) = check_with 2 None in
    check bool "default name_mode isError=false" false e1 ;
    check bool "default name_mode ok=true" true (get_bool "ok" r1) ;

    let (e2, r2) = check_with 3 (Some "strict") in
    check bool "strict name_mode isError=false" false e2 ;
    check bool "strict name_mode ok=false" false (get_bool "ok" r2) ;
    check bool "strict name_mode is recoverable" true
      (get_bool "recoverable" r2) ;
    let msg = get_string "message" (Option.get (field "error" r2)) in
    check bool "strict error mentions system-generated" true
      (contains_sub ~needle:"system-generated" msg) ;

    let (e3, _) = check_with 4 (Some "relaxed") in
    check bool "relaxed override wins" false e3 ;

    let (e4, r4) = check_with 5 (Some "bogus") in
    check bool "invalid name_mode isError=true" true e4 ;
    check bool "invalid name_mode not recoverable" false
      (match field "recoverable" r4 with
       | Some (`Bool true) -> true
       | _ -> false) ;
    let msg4 = get_string "message" (Option.get (field "error" r4)) in
    check bool "invalid name_mode message" true
      (contains_sub ~needle:"Invalid name_mode" msg4))

(* 9. Clean coordinator shutdown *)
let test_clean_shutdown () =
  let p = spawn_coordinator () in
  let (e1, _) = open_session p ~id:1 () in
  let (e2, _) = open_session p ~id:2 () in
  check bool "s1 opened" false e1 ;
  check bool "s2 opened" false e2 ;
  close_out p.to_srv ;
  close_in p.from_srv ;
  p.closed <- true ;
  let rec wait () =
    match Unix.waitpid [] p.pid with
    | (_, st) -> st
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait ()
  in
  let st = wait () in
  check bool "coordinator exited cleanly" true (st = Unix.WEXITED 0)

(* 10. Warnings with locations and prefix cache reuse *)
let test_warnings_and_locations () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let check_once id =
      rpc_call p ~id ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "warn_test.thm" ;
          "contents", `String sample_strict_thm ;
          "name_mode", `String "warn" ;
        ])
      |> unwrap_tool_result
    in
    let (e1, r1) = check_once 2 in
    check bool "warn check isError=false" false e1 ;
    check bool "warn check ok=true" true (get_bool "ok" r1) ;
    let warnings1 =
      match field "warnings" r1 with
      | Some (`List ws) -> ws
      | _ -> fail "expected warnings list"
    in
    check bool "has warnings" true (List.length warnings1 > 0) ;
    let first_w = List.hd warnings1 in
    check int "warning line" 5 (get_int "line" first_w) ;
    check bool "warning col > 0" true (get_int "col" first_w > 0) ;
    check string "warning command" "clear H2." (get_string "command" first_w) ;
    check bool "warning message mentions system-generated" true
      (contains_sub ~needle:"system-generated" (get_string "message" first_w)) ;

    (* Re-check with reused prefix > 0 must preserve warnings *)
    let (e2, r2) = check_once 3 in
    check bool "re-check isError=false" false e2 ;
    check bool "re-check ok=true" true (get_bool "ok" r2) ;
    check bool "reused_prefix > 0" true (get_int "reused_prefix" r2 > 0) ;
    let warnings2 =
      match field "warnings" r2 with
      | Some (`List ws) -> ws
      | _ -> fail "expected warnings list on re-check"
    in
    check int "warnings preserved across prefix reuse"
      (List.length warnings1) (List.length warnings2))

(* 11. position: before vs after *)
let sample_pos_thm =
  "Theorem pos_t : true /\\ true.\n\
   split.\n\
   - search.\n\
   - search.\n"

let test_position_before_after () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let (_, r_after) =
      rpc_call p ~id:2 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "pos.thm" ;
          "contents", `String sample_pos_thm ;
          "line", `Int 2 ;
        ])
      |> unwrap_tool_result
    in
    let st_after = Option.get (field "state" r_after) in
    check string "after split goal is true" "true" (get_string "goal" st_after) ;
    check int "after split more=1" 1 (get_int "more" st_after) ;

    let (_, r_before) =
      rpc_call p ~id:3 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "pos.thm" ;
          "contents", `String sample_pos_thm ;
          "line", `Int 2 ;
          "position", `String "before" ;
        ])
      |> unwrap_tool_result
    in
    let st_before = Option.get (field "state" r_before) in
    check string "before split goal is true /\\ true" "true /\\ true"
      (get_string "goal" st_before) ;
    check int "before split more=0" 0 (get_int "more" st_before) ;

    let (et, rt) =
      rpc_call p ~id:4 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "pos.thm" ;
          "contents", `String sample_pos_thm ;
          "line", `Int 2 ;
          "position", `String "before" ;
          "tactic", `String "search" ;
        ])
      |> unwrap_tool_result
    in
    check bool "try_tactic before line 2 isError=false" false et ;
    check bool "try_tactic before line 2 ok=true" true (get_bool "ok" rt) ;
    check bool "try_tactic completed proof" true
      (get_bool "completed_proof" rt))

(* 12. Unfocused bullet lines and focus: true *)
let sample_branch_thm =
  "Theorem branch2 : true /\\ (true -> true).\n\
   split.\n\
   - search.\n\
   - intros. search.\n"

let test_unfocused_and_focus () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    (* Line 3 is `- search.` which finishes subgoal 1 and leaves proof unfocused *)
    let (e1, r1) =
      rpc_call p ~id:2 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "branch.thm" ;
          "contents", `String sample_branch_thm ;
          "line", `Int 3 ;
        ])
      |> unwrap_tool_result
    in
    check bool "unfocused get_state isError=false" false e1 ;
    check bool "unfocused get_state ok=true" true (get_bool "ok" r1) ;
    check string "next_bullet is -" "-" (get_string "next_bullet" r1) ;
    let next_sg = Option.get (field "next_subgoal" r1) in
    check string "next_subgoal goal" "true -> true" (get_string "goal" next_sg) ;

    (* Line 4 with position: before and focus: true focuses the second branch *)
    let (e2, r2) =
      rpc_call p ~id:3 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "branch.thm" ;
          "contents", `String sample_branch_thm ;
          "line", `Int 4 ;
          "position", `String "before" ;
          "focus", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "focused get_state ok" false e2 ;
    check string "focused_bullet is -" "-" (get_string "focused_bullet" r2) ;
    let st2 = Option.get (field "state" r2) in
    check string "focused state goal" "true -> true" (get_string "goal" st2) ;

    (* try_tactic with focus: true runs inside the branch *)
    let (e3, r3) =
      rpc_call p ~id:4 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "branch.thm" ;
          "contents", `String sample_branch_thm ;
          "line", `Int 4 ;
          "position", `String "before" ;
          "focus", `Bool true ;
          "tactic", `String "intros H1. search." ;
        ])
      |> unwrap_tool_result
    in
    check bool "try_tactic focus isError=false" false e3 ;
    check bool "try_tactic focus ok=true" true (get_bool "ok" r3) ;
    check bool "try_tactic focus completed_proof" true
      (get_bool "completed_proof" r3))

(* 13. Cache switching without reset & name_mode: null *)
let test_cache_switching () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    (* name_mode: null is treated as omitted, so it defaults to relaxed *)
    let (e_null, r_null) =
      rpc_call p ~id:2 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sw.thm" ;
          "contents", `String sample_strict_thm ;
          "name_mode", `Null ;
        ])
      |> unwrap_tool_result
    in
    check bool "null name_mode isError=false" false e_null ;
    check bool "null name_mode defaults relaxed" true (get_bool "ok" r_null) ;

    (* Switch to warn without reset *)
    let (_, r_warn) =
      rpc_call p ~id:3 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sw.thm" ;
          "contents", `String sample_strict_thm ;
          "name_mode", `String "warn" ;
        ])
      |> unwrap_tool_result
    in
    check bool "warn succeeds without reset" true (get_bool "ok" r_warn) ;
    check bool "warn has warnings" true
      (match field "warnings" r_warn with Some (`List (_ :: _)) -> true | _ -> false) ;

    (* Switch back to strict without reset *)
    let (_, r_strict) =
      rpc_call p ~id:4 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sw.thm" ;
          "contents", `String sample_strict_thm ;
          "name_mode", `String "strict" ;
        ])
      |> unwrap_tool_result
    in
    check bool "strict fails without reset" false (get_bool "ok" r_strict) ;

    (* Switch to relaxed without reset *)
    let (_, r_rel) =
      rpc_call p ~id:5 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sw.thm" ;
          "contents", `String sample_strict_thm ;
          "name_mode", `String "relaxed" ;
        ])
      |> unwrap_tool_result
    in
    check bool "relaxed succeeds without reset" true (get_bool "ok" r_rel) ;

    (* Switch to a different file without reset *)
    let (_, r_other) =
      rpc_call p ~id:6 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "other.thm" ;
          "contents", `String sample_thm_a ;
          "name_mode", `String "relaxed" ;
        ])
      |> unwrap_tool_result
    in
    check bool "other file succeeds without reset" true (get_bool "ok" r_other))

(* 14. list_sessions and close_all_sessions *)
let test_list_and_close_all_sessions () =
  with_coordinator (fun p ->
    let (_, o1) = open_session p ~id:1 ~label:"alpha" () in
    let (_, o2) = open_session p ~id:2 ~label:"beta" () in
    let s1 = get_string "session_id" o1 in
    let s2 = get_string "session_id" o2 in
    let (el, rl) =
      rpc_call p ~id:3 ~tool:"list_sessions" ~args:(`Assoc [])
      |> unwrap_tool_result
    in
    check bool "list_sessions isError=false" false el ;
    check bool "list_sessions ok=true" true (get_bool "ok" rl) ;
    check int "active_sessions=2" 2 (get_int "active_sessions" rl) ;
    let sessions =
      match field "sessions" rl with
      | Some (`List ss) -> ss
      | _ -> fail "expected sessions list"
    in
    check int "two sessions listed" 2 (List.length sessions) ;
    let ids = List.map (get_string "session_id") sessions in
    check bool "contains s1" true (List.mem s1 ids) ;
    check bool "contains s2" true (List.mem s2 ids) ;

    let (eca, rca) =
      rpc_call p ~id:4 ~tool:"close_all_sessions" ~args:(`Assoc [])
      |> unwrap_tool_result
    in
    check bool "close_all_sessions isError=false" false eca ;
    check bool "close_all_sessions ok=true" true (get_bool "ok" rca) ;
    check int "closed_count=2" 2 (get_int "closed_count" rca) ;

    let (er, rr) =
      rpc_call p ~id:5 ~tool:"reset" ~args:(`Assoc ["session_id", `String s1])
      |> unwrap_tool_result
    in
    check bool "s1 gone after close_all" true er ;
    check string "session_not_found after close_all" "session_not_found"
      (get_string "code" (Option.get (field "error" rr))))

(* 15. Multi-command try_tactic and <tactic> parse location *)
let test_multi_command_try_tactic () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let probe id tactic =
      rpc_call p ~id ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "multi_probe.thm" ;
          "contents", `String sample_pos_thm ;
          "line", `Int 1 ;
          "tactic", `String tactic ;
        ])
      |> unwrap_tool_result
    in
    (* split. bogus. *)
    let (e1, r1) = probe 2 "split. bogus." in
    check bool "bogus isError=false" false e1 ;
    check bool "bogus ok=false" false (get_bool "ok" r1) ;
    check string "bogus failed_command" "bogus."
      (get_string "failed_command" r1) ;
    check int "bogus failed_command_offset=7" 7
      (get_int "failed_command_offset" r1) ;
    let err1 = get_string "error" r1 in
    check bool "error uses <tactic>" true (contains_sub ~needle:"<tactic>" err1) ;
    check bool "error uses command-relative char 6" true
      (contains_sub ~needle:"character 6" err1) ;
    check bool "error does not use multi_probe.thm" false
      (contains_sub ~needle:"multi_probe.thm" err1) ;
    check bool "bogus failure includes state" true
      (match field "state" r1 with Some (`Assoc _) -> true | _ -> false) ;
    check bool "bogus failure includes display" true
      (String.length (get_string "display" r1) > 0) ;
    check bool "bogus failure is recoverable" true
      (get_bool "recoverable" r1) ;

    (* split. case H99. *)
    let (e2, r2) = probe 3 "split. case H99." in
    check bool "case H99 isError=false" false e2 ;
    check bool "case H99 ok=false" false (get_bool "ok" r2) ;
    check int "case H99 commands_run=1" 1 (get_int "commands_run" r2) ;
    check string "case H99 failed_command" "case H99."
      (get_string "failed_command" r2) ;
    check bool "case H99 failure includes state" true
      (match field "state" r2 with Some (`Assoc _) -> true | _ -> false) ;

    (* split. search. *)
    let (e3, r3) = probe 4 "split. search." in
    check bool "split. search. isError=false" false e3 ;
    check bool "split. search. ok=true" true (get_bool "ok" r3) ;
    check int "split. search. commands_run=2" 2 (get_int "commands_run" r3) ;
    check bool "split. search. not completed" false
      (get_bool "completed_proof" r3) ;

    (* split. search. search. *)
    let (e4, r4) = probe 5 "split. search. search." in
    check bool "split. search. search. isError=false" false e4 ;
    check bool "split. search. search. ok=true" true (get_bool "ok" r4) ;
    check int "split. search. search. commands_run=3" 3
      (get_int "commands_run" r4) ;
    check bool "split. search. search. completed" true
      (get_bool "completed_proof" r4) ;

    (* Empty tactic still returns the full failure shape *)
    let (e5, r5) = probe 6 "   " in
    check bool "empty tactic isError=false" false e5 ;
    check bool "empty tactic recoverable" true (get_bool "recoverable" r5) ;
    check bool "empty tactic has state" true
      (match field "state" r5 with Some _ -> true | _ -> false) ;
    check bool "empty tactic has display" true
      (String.length (get_string "display" r5) > 0) ;
    check bool "empty tactic has warnings" true
      (match field "warnings" r5 with Some (`List _) -> true | _ -> false) ;

    (* Scan errors use the same failure shape *)
    let (e6, r6) = probe 7 "split. /*" in
    check bool "scan error isError=false" false e6 ;
    check bool "scan error recoverable" true (get_bool "recoverable" r6) ;
    check bool "scan error has state" true
      (match field "state" r6 with Some _ -> true | _ -> false) ;
    check bool "scan error message" true
      (contains_sub ~needle:"Unclosed comment" (get_string "error" r6)))

(* 16. show in-progress vs not_found *)
let test_show_in_progress_and_not_found () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    (* Line 2 is mid-proof of pos_t *)
    let (e1, r1) =
      rpc_call p ~id:2 ~tool:"show"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "show_prog.thm" ;
          "contents", `String sample_pos_thm ;
          "line", `Int 2 ;
          "name", `String "pos_t" ;
        ])
      |> unwrap_tool_result
    in
    check bool "show in-progress isError=false" false e1 ;
    check bool "show in-progress ok=false" false (get_bool "ok" r1) ;
    check bool "show in-progress is recoverable" true
      (get_bool "recoverable" r1) ;
    check bool "in_progress=true" true (get_bool "in_progress" r1) ;
    let err1 = Option.get (field "error" r1) in
    check string "theorem_in_progress code" "theorem_in_progress"
      (get_string "code" err1) ;
    check bool "message mentions still in progress" true
      (contains_sub ~needle:"still in progress" (get_string "message" err1)) ;

    (* Unknown theorem *)
    let (e2, r2) =
      rpc_call p ~id:3 ~tool:"show"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "show_prog.thm" ;
          "contents", `String sample_pos_thm ;
          "line", `Int 4 ;
          "name", `String "no_such_thm" ;
        ])
      |> unwrap_tool_result
    in
    check bool "show not_found isError=false" false e2 ;
    check bool "show not_found ok=false" false (get_bool "ok" r2) ;
    check bool "show not_found is recoverable" true
      (get_bool "recoverable" r2) ;
    let err2 = Option.get (field "error" r2) in
    check string "not_found code" "not_found" (get_string "code" err2))

(* 17. try_tactic structured warnings *)
let test_try_tactic_warnings () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let (e, r) =
      rpc_call p ~id:2 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "warn_probe.thm" ;
          "contents", `String sample_strict_thm ;
          "line", `Int 5 ;
          "position", `String "before" ;
          "tactic", `String "clear H2. search." ;
          "name_mode", `String "warn" ;
        ])
      |> unwrap_tool_result
    in
    check bool "try_tactic warn isError=false" false e ;
    check bool "try_tactic warn ok=true" true (get_bool "ok" r) ;
    let warnings =
      match field "warnings" r with
      | Some (`List ws) -> ws
      | _ -> fail "expected structured warnings in try_tactic"
    in
    check bool "try_tactic has warnings" true (List.length warnings > 0) ;
    let w0 = List.hd warnings in
    check int "warning line=5" 5 (get_int "line" w0) ;
    check int "warning tactic_line=1" 1 (get_int "tactic_line" w0) ;
    check int "warning tactic_col=1" 1 (get_int "tactic_col" w0) ;
    check string "warning command" "clear H2." (get_string "command" w0) ;
    check bool "warning mentions system-generated" true
      (contains_sub ~needle:"system-generated" (get_string "message" w0)) ;

    let two_names =
      "Kind s_i type.\n\
       Type s_p s_i -> prop.\n\
       Theorem s_u : forall (x y z : s_i), \
       s_p x -> s_p y -> s_p z -> s_p x.\n\
       intros.\n\
       search.\n"
    in
    let (e2, r2) =
      rpc_call p ~id:3 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "warn_probe2.thm" ;
          "contents", `String two_names ;
          "line", `Int 4 ;
          "tactic", `String "clear H2.\nclear H3." ;
          "name_mode", `String "warn" ;
        ])
      |> unwrap_tool_result
    in
    check bool "multi-line warnings isError=false" false e2 ;
    check bool "multi-line warnings ok=true" true (get_bool "ok" r2) ;
    let warnings2 =
      match field "warnings" r2 with
      | Some (`List ws) -> ws
      | _ -> fail "expected warnings for a multi-line tactic"
    in
    begin match warnings2 with
    | [w1 ; w2] ->
        check int "first warning line=4" 4 (get_int "line" w1) ;
        check int "first warning tactic_line=1" 1
          (get_int "tactic_line" w1) ;
        check int "second warning line=5" 5 (get_int "line" w2) ;
        check int "second warning tactic_line=2" 2
          (get_int "tactic_line" w2) ;
        check string "second warning command" "clear H3."
          (get_string "command" w2)
    | _ -> fail "expected exactly two warnings"
    end)

(* 18. get_state with all_subgoals: true *)
let test_all_subgoals () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let src =
      "Kind tm type.\n\
       Type z tm.\n\
       Type s tm -> tm.\n\
       Define nat : tm -> prop by\n\
         nat z;\n\
         nat (s X) := nat X.\n\
       Theorem nat_cases : forall X, nat X -> nat X.\n\
       intros h.\n\
       case h.\n\
       - search.\n\
       - search.\n"
    in
    (* Without all_subgoals: no "subgoals" field *)
    let (e0, r0) =
      rpc_call p ~id:2 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sg.thm" ;
          "contents", `String src ;
          "line", `Int 9 ;
        ])
      |> unwrap_tool_result
    in
    check bool "default get_state isError=false" false e0 ;
    check bool "default get_state ok=true" true (get_bool "ok" r0) ;
    check bool "default get_state omits subgoals" true
      (field "subgoals" r0 = None) ;

    (* With all_subgoals: true right after `case h.` (line 9) *)
    let (e1, r1) =
      rpc_call p ~id:3 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sg.thm" ;
          "contents", `String src ;
          "line", `Int 9 ;
          "all_subgoals", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "all_subgoals isError=false" false e1 ;
    check bool "all_subgoals ok=true" true (get_bool "ok" r1) ;
    let sgs =
      match field "subgoals" r1 with
      | Some (`List xs) -> xs
      | _ -> fail "expected subgoals array"
    in
    check int "two subgoals after case h" 2 (List.length sgs) ;
    let sg1 = List.nth sgs 0 in
    let sg2 = List.nth sgs 1 in
    check string "sg1 goal" "nat z" (get_string "goal" sg1) ;
    check bool "sg2 goal mentions s" true
      (contains_sub ~needle:"nat (s" (get_string "goal" sg2)) ;
    check bool "sg2 has hypothesis" true
      (match field "hyps" sg2 with Some (`List (_ :: _)) -> true | _ -> false) ;

    (* Unfocused state after first bullet (line 10): all_subgoals shows bullet sibling *)
    let (e2, r2) =
      rpc_call p ~id:4 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sg.thm" ;
          "contents", `String src ;
          "line", `Int 10 ;
          "all_subgoals", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "unfocused all_subgoals isError=false" false e2 ;
    check bool "unfocused all_subgoals ok=true" true (get_bool "ok" r2) ;
    let sgs2 =
      match field "subgoals" r2 with
      | Some (`List xs) -> xs
      | _ -> fail "expected subgoals array when unfocused"
    in
    check int "one remaining bulleted subgoal" 1 (List.length sgs2) ;
    check string "remaining subgoal has bullet -" "-"
      (get_string "bullet" (List.hd sgs2)) ;

    (* With focus: true and all_subgoals: true on line 10 *)
    let (e3, r3) =
      rpc_call p ~id:5 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "sg.thm" ;
          "contents", `String src ;
          "line", `Int 10 ;
          "focus", `Bool true ;
          "all_subgoals", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "focused all_subgoals isError=false" false e3 ;
    check bool "focused all_subgoals ok=true" true (get_bool "ok" r3) ;
    check string "focused_bullet is -" "-" (get_string "focused_bullet" r3) ;
    let sgs3 =
      match field "subgoals" r3 with
      | Some (`List xs) -> xs
      | _ -> fail "expected subgoals array when focused"
    in
    check int "one focused subgoal" 1 (List.length sgs3) ;
    check bool "focused subgoal has no bullet tag" true
      (field "bullet" (List.hd sgs3) = None))

(* 19. check_file with interactions: true *)
let test_check_file_interactions () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let src =
      "Kind tm type.\n\
       Type z tm.\n\
       Type s tm -> tm.\n\
       Define nat : tm -> prop by\n\
         nat z;\n\
         nat (s X) := nat X.\n\
       Theorem nat_id : forall X, nat X -> nat X.\n\
       intros h.\n\
       case h.\n\
       - search.\n\
       - search.\n"
    in
    (* First without interactions *)
    let (_, r0) =
      rpc_call p ~id:2 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "inter.thm" ;
          "contents", `String src ;
        ])
      |> unwrap_tool_result
    in
    check bool "normal check ok" true (get_bool "ok" r0) ;
    check bool "normal check omits interactions" true
      (field "interactions" r0 = None) ;

    (* Now with interactions: true (must re-run to populate interactions) *)
    let (e1, r1) =
      rpc_call p ~id:3 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "inter.thm" ;
          "contents", `String src ;
          "interactions", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "interactions isError=false" false e1 ;
    check bool "interactions ok=true" true (get_bool "ok" r1) ;
    let entries =
      match field "interactions" r1 with
      | Some (`List xs) -> xs
      | _ -> fail "expected interactions array"
    in
    (* Theorem + intros + case + `-` + search + `-` + search = 7 entries *)
    check int "7 proof interaction entries" 7 (List.length entries) ;
    let case_entry = List.nth entries 2 in
    check string "case entry command" "case h." (get_string "command" case_entry) ;
    check string "case entry theorem" "nat_id" (get_string "theorem" case_entry) ;
    let case_sgs =
      match field "subgoals" case_entry with
      | Some (`List xs) -> xs
      | _ -> fail "expected subgoals in case entry"
    in
    check int "case entry has 2 subgoals" 2 (List.length case_sgs) ;
    let last_entry = List.nth entries 6 in
    check string "last entry completed" "completed"
      (get_string "status" last_entry) ;

    (* Repeated call with interactions: true hits incremental cache *)
    let (_, r2) =
      rpc_call p ~id:4 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "inter.thm" ;
          "contents", `String src ;
          "interactions", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "cached interactions ok" true (get_bool "ok" r2) ;
    check bool "cached interactions reused prefix" true
      (get_int "reused_prefix" r2 > 0) ;
    check int "cached interactions still 7 entries" 7
      (match field "interactions" r2 with
       | Some (`List xs) -> List.length xs
       | _ -> -1) ;

    (* Failing proof still returns interactions up to failure *)
    let bad_src =
      "Theorem fail_inter : true /\\ false.\n\
       split.\n\
       search.\n\
       search.\n"
    in
    let (e3, r3) =
      rpc_call p ~id:5 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "inter_fail.thm" ;
          "contents", `String bad_src ;
          "interactions", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "failing interactions isError=false" false e3 ;
    check bool "failing interactions ok=false" false (get_bool "ok" r3) ;
    check bool "failing interactions has entries before failure" true
      (match field "interactions" r3 with
       | Some (`List xs) -> List.length xs = 3
       | _ -> false) ;

    (* Aborted and skipped proofs are not reported as completed *)
    let end_status ~id ~path payload =
      let (_, r) =
        rpc_call p ~id ~tool:"check_file"
          ~args:(`Assoc [
            "session_id", `String sid ;
            "path", `String path ;
            "contents", `String payload ;
            "interactions", `Bool true ;
          ])
        |> unwrap_tool_result
      in
      match field "interactions" r with
      | Some (`List xs) ->
          get_string "status" (List.nth xs (List.length xs - 1))
      | _ -> fail "expected interactions for proof end status"
    in
    check string "abort status" "aborted"
      (end_status ~id:6 ~path:"inter_abort.thm"
         "Theorem aborted_thm : true.\nabort.\n") ;
    check string "skip status" "skipped"
      (end_status ~id:7 ~path:"inter_skip.thm"
         "Theorem skipped_thm : true.\nskip.\n"))

(* 20. Theorem-scoped checking with only and skip *)
let test_scoped_only_and_skip () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let src =
      "Kind s_i type.\n\
       Type s_p s_i -> prop.\n\
       Theorem t1 : forall (x y : s_i), s_p x -> s_p y -> s_p x.\n\
       intros.\n\
       clear H2.\n\
       search.\n\
       Theorem t2 : forall (x y : s_i), s_p x -> s_p y -> s_p x.\n\
       intros h1 h2.\n\
       clear h2.\n\
       search.\n\
       Theorem t3 : forall (x y : s_i), s_p x -> s_p y -> s_p x.\n\
       intros.\n\
       clear H2.\n\
       search.\n"
    in
    (* Whole file under strict fails on t1 *)
    let (_, r_full) =
      rpc_call p ~id:2 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "name_mode", `String "strict" ;
        ])
      |> unwrap_tool_result
    in
    check bool "full strict fails on t1" false (get_bool "ok" r_full) ;

    (* only=t2 under strict admits t1, checks t2, stops before t3 *)
    let (e_only, r_only) =
      rpc_call p ~id:3 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "name_mode", `String "strict" ;
          "only", `String "t2" ;
          "interactions", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "only=t2 isError=false" false e_only ;
    check bool "only=t2 ok=true" true (get_bool "ok" r_only) ;
    let inters =
      match field "interactions" r_only with
      | Some (`List xs) -> xs
      | _ -> fail "expected interactions for only=t2"
    in
    check int "only=t2 interactions cover only t2 (4 cmds)" 4
      (List.length inters) ;
    List.iter
      (fun entry ->
        check string "interaction belongs to t2" "t2"
          (get_string "theorem" entry))
      inters ;

    (* Second identical only=t2 call reuses cache *)
    let (_, r_only2) =
      rpc_call p ~id:4 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "name_mode", `String "strict" ;
          "only", `String "t2" ;
          "interactions", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "cached only=t2 ok=true" true (get_bool "ok" r_only2) ;
    check bool "cached only=t2 reused_prefix > 0" true
      (get_int "reused_prefix" r_only2 > 0) ;

    (* skip=t2 under strict admits t1, checks t2, fails on t3 *)
    let (e_skip, r_skip) =
      rpc_call p ~id:5 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "name_mode", `String "strict" ;
          "skip", `String "t2" ;
        ])
      |> unwrap_tool_result
    in
    check bool "skip=t2 isError=false" false e_skip ;
    check bool "skip=t2 fails on t3" false (get_bool "ok" r_skip) ;
    let err_skip = Option.get (field "error" r_skip) in
    check int "skip=t2 fails on line 13 (t3)" 13 (get_int "line" err_skip) ;

    (* skip=7 (line number) admits t1, checks t2, fails on t3 *)
    let (_, r_skip_line) =
      rpc_call p ~id:6 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "name_mode", `String "strict" ;
          "skip", `String "7" ;
        ])
      |> unwrap_tool_result
    in
    check bool "skip=7 fails on t3" false (get_bool "ok" r_skip_line) ;
    check int "skip=7 fails on line 13" 13
      (get_int "line" (Option.get (field "error" r_skip_line))) ;

    (* only + skip mutually exclusive *)
    let (e_both, r_both) =
      rpc_call p ~id:7 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "only", `String "t2" ;
          "skip", `String "t2" ;
        ])
      |> unwrap_tool_result
    in
    check bool "only+skip isError=true" true e_both ;
    check bool "only+skip ok=false" false (get_bool "ok" r_both) ;

    (* Missing theorem target *)
    let (e_miss, r_miss) =
      rpc_call p ~id:8 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "only", `String "no_such_thm" ;
        ])
      |> unwrap_tool_result
    in
    check bool "missing target isError=false (recoverable)" false e_miss ;
    check bool "missing target ok=false" false (get_bool "ok" r_miss) ;
    check string "missing target code" "theorem_not_found"
      (get_string "code" (Option.get (field "error" r_miss))) ;

    (* get_state and try_tactic with skip=t2 under strict *)
    let (e_gs, r_gs) =
      rpc_call p ~id:9 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "line", `Int 8 ;
          "name_mode", `String "strict" ;
          "skip", `String "t2" ;
        ])
      |> unwrap_tool_result
    in
    check bool "get_state skip=t2 isError=false" false e_gs ;
    check bool "get_state skip=t2 ok=true" true (get_bool "ok" r_gs) ;
    check bool "get_state skip=t2 in_proof" true (get_bool "in_proof" r_gs) ;

    let (e_tt, r_tt) =
      rpc_call p ~id:10 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "line", `Int 8 ;
          "tactic", `String "clear h2. search." ;
          "name_mode", `String "strict" ;
          "skip", `String "t2" ;
        ])
      |> unwrap_tool_result
    in
    check bool "try_tactic skip=t2 isError=false" false e_tt ;
    check bool "try_tactic skip=t2 ok=true" true (get_bool "ok" r_tt) ;
    check bool "try_tactic skip=t2 completes proof" true
      (get_bool "completed_proof" r_tt) ;

    (* A skip target after the requested line is an error, not a silent
       no-op *)
    let (e_gs_early, r_gs_early) =
      rpc_call p ~id:11 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "line", `Int 4 ;
          "name_mode", `String "strict" ;
          "skip", `String "t2" ;
        ])
      |> unwrap_tool_result
    in
    check bool "get_state before skip target isError=false" false e_gs_early ;
    check bool "get_state before skip target ok=false" false
      (get_bool "ok" r_gs_early) ;
    let err_early = Option.get (field "error" r_gs_early) in
    check string "get_state before skip target code" "theorem_not_found"
      (get_string "code" err_early) ;
    check bool "get_state before skip target message" true
      (contains_sub ~needle:"not reached by line 4"
         (get_string "message" err_early)) ;

    (* An unknown skip target is an error for try_tactic too *)
    let (e_tt_miss, r_tt_miss) =
      rpc_call p ~id:12 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "line", `Int 8 ;
          "tactic", `String "search." ;
          "name_mode", `String "strict" ;
          "skip", `String "no_such_thm" ;
        ])
      |> unwrap_tool_result
    in
    check bool "try_tactic unknown skip target isError=false" false e_tt_miss ;
    check bool "try_tactic unknown skip target ok=false" false
      (get_bool "ok" r_tt_miss) ;
    check string "try_tactic unknown skip target code" "theorem_not_found"
      (get_string "code" (Option.get (field "error" r_tt_miss))) ;

    (* A line-based skip target after the requested line is also an
       error *)
    let (e_gs_line, r_gs_line) =
      rpc_call p ~id:13 ~tool:"get_state"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "scoped.thm" ;
          "contents", `String src ;
          "line", `Int 4 ;
          "name_mode", `String "strict" ;
          "skip", `String "7" ;
        ])
      |> unwrap_tool_result
    in
    check bool "get_state before skip line isError=false" false e_gs_line ;
    check bool "get_state before skip line ok=false" false
      (get_bool "ok" r_gs_line) ;
    check string "get_state before skip line code" "skip_line_not_reached"
      (get_string "code" (Option.get (field "error" r_gs_line))))

(* 21. timeout parameter *)
let slow_timeout_thm =
  "Define q : prop by q := q; q := q; q := q; q := q; q := q; q := q.\n\
   Theorem t : q.\n\
   search 10.\n"

let slow_timeout_prefix =
  "Define q : prop by q := q; q := q; q := q; q := q; q := q; q := q.\n\
   Theorem t : q.\n"

let test_timeout () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let check_file id extra =
      rpc_call p ~id ~tool:"check_file"
        ~args:(`Assoc ([
          "session_id", `String sid ;
          "path", `String "slow.thm" ;
          "contents", `String slow_timeout_thm ;
        ] @ extra))
      |> unwrap_tool_result
    in
    let (e0, b0) = check_file 2 ["timeout", `Int 0] in
    check bool "timeout 0 isError=true" true e0 ;
    check bool "timeout 0 ok=false" false (get_bool "ok" b0) ;
    let (en, _) = check_file 3 ["timeout", `Int (-5)] in
    check bool "negative timeout isError=true" true en ;
    let (es, _) = check_file 4 ["timeout", `String "soon"] in
    check bool "string timeout isError=true" true es ;
    let (et, bt) = check_file 5 ["timeout", `Float 1.0] in
    check bool "timeout isError=false (recoverable)" false et ;
    check bool "timeout ok=false" false (get_bool "ok" bt) ;
    check bool "timeout recoverable" true (get_bool "recoverable" bt) ;
    check string "timeout code" "timeout"
      (get_string "code" (Option.get (field "error" bt))) ;
    let (eu, ru) =
      rpc_call p ~id:6 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "fast.thm" ;
          "contents", `String sample_thm_a ;
        ])
      |> unwrap_tool_result
    in
    check bool "usable after timeout" false eu ;
    check bool "fast check ok" true (get_bool "ok" ru) ;
    let (ep, rp) =
      rpc_call p ~id:7 ~tool:"try_tactic"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "slow.thm" ;
          "contents", `String slow_timeout_prefix ;
          "line", `Int 2 ;
          "tactic", `String "search 8." ;
          "timeout", `Float 1.0 ;
        ])
      |> unwrap_tool_result
    in
    check bool "probe timeout isError=false" false ep ;
    check bool "probe timeout ok=false" false (get_bool "ok" rp) ;
    check string "probe timeout code" "timeout"
      (get_string "code" (Option.get (field "error" rp))) ;
    let list_req =
      `Assoc [
        "jsonrpc", `String "2.0" ;
        "id", `Int 8 ;
        "method", `String "tools/list" ;
        "params", `Assoc [] ;
      ]
    in
    send_rpc p list_req ;
    let list_resp = read_rpc p in
    let tools =
      match list_resp with
      | `Assoc fs -> begin
          match List.assoc_opt "result" fs with
          | Some (`Assoc rfs) -> begin
              match List.assoc_opt "tools" rfs with
              | Some (`List ts) -> ts
              | _ -> fail "tools/list has no tools"
            end
          | _ -> fail "tools/list has no result"
        end
      | _ -> fail "bad tools/list response"
    in
    let find_tool name =
      match
        List.find_opt
          (fun t -> field "name" t = Some (`String name))
          tools
      with
      | Some t -> t
      | None -> fail ("missing tool " ^ name)
    in
    let has_timeout name =
      match find_tool name with
      | `Assoc fs -> begin
          match List.assoc_opt "inputSchema" fs with
          | Some (`Assoc sfs) -> begin
              match List.assoc_opt "properties" sfs with
              | Some (`Assoc ps) -> List.mem_assoc "timeout" ps
              | _ -> fail ("no properties for " ^ name)
            end
          | _ -> fail ("no inputSchema for " ^ name)
        end
      | _ -> fail ("bad schema for " ^ name)
    in
    List.iter
      (fun name ->
        check bool (name ^ " schema has timeout") true (has_timeout name))
      ["check_file" ; "get_state" ; "try_tactic" ; "search_lemmas" ; "show"])

(* 21b. theorem block scoping and in-progress names *)
let test_theorem_block_scope () =
  with_coordinator (fun p ->
    let (_, o) = open_session p ~id:1 () in
    let sid = get_string "session_id" o in
    let src =
      "Theorem first : true, second : true.\n\
       split.\n\
       - search.\n\
       - search.\n\
       Theorem third : true.\n\
       search.\n"
    in
    let (e_only, r_only) =
      rpc_call p ~id:2 ~tool:"check_file"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "block_scope.thm" ;
          "contents", `String src ;
          "only", `String "second" ;
          "interactions", `Bool true ;
        ])
      |> unwrap_tool_result
    in
    check bool "only=second isError=false" false e_only ;
    check bool "only=second ok=true" true (get_bool "ok" r_only) ;
    let inters =
      match field "interactions" r_only with
      | Some (`List xs) -> xs
      | _ -> fail "expected interactions"
    in
    check bool "no third interaction" true
      (List.for_all
         (fun entry ->
            get_string "theorem" entry = "first, second")
         inters) ;
    let (e_show, r_show) =
      rpc_call p ~id:3 ~tool:"show"
        ~args:(`Assoc [
          "session_id", `String sid ;
          "path", `String "block_scope.thm" ;
          "contents", `String src ;
          "line", `Int 2 ;
          "name", `String "second" ;
        ])
      |> unwrap_tool_result
    in
    check bool "show in progress isError=false" false e_show ;
    check bool "show in progress ok=false" false (get_bool "ok" r_show) ;
    check bool "show in progress recoverable" true
      (get_bool "recoverable" r_show) ;
    check bool "show in progress marker" true
      (get_bool "in_progress" r_show) ;
    let err = Option.get (field "error" r_show) in
    check string "show in progress code" "theorem_in_progress"
      (get_string "code" err))

(* 22. with_proof_timeout unit behavior *)
let test_proof_timeout_unit () =
  let quick = Mcp_worker.with_proof_timeout 5.0 (fun () -> 42) in
  check bool "quick work completes without firing" true
    (match quick with Mcp_worker.Completed (42, false) -> true | _ -> false) ;
  let res =
    Mcp_worker.with_proof_timeout 0.2 (fun () ->
      let acc = ref 0 in
      for i = 1 to 10000000000 do
        acc := Sys.opaque_identity (!acc + (i land 7))
      done ;
      !acc)
  in
  check bool "busy loop is interrupted as Timed_out" true
    (match res with Mcp_worker.Timed_out -> true | _ -> false)

let () =
  run "abella_mcp" [
    "multi-session", [
      test_case "negotiation enforcement" `Quick test_negotiation_enforcement ;
      test_case "multi-session cache isolation" `Quick
        test_multi_session_isolation ;
      test_case "max session multiplicity" `Quick test_max_sessions ;
      test_case "stale session reaping" `Quick test_stale_session_reaping ;
      test_case "concurrent multiplexing" `Quick test_concurrent_multiplexing ;
      test_case "worker crash containment" `Quick
        test_worker_crash_containment ;
      test_case "per-session cwd isolation" `Quick test_cwd_isolation ;
      test_case "per-call name_mode" `Quick test_name_mode_per_call ;
      test_case "clean coordinator shutdown" `Quick test_clean_shutdown ;
      test_case "warnings and locations" `Quick test_warnings_and_locations ;
      test_case "position before vs after" `Quick test_position_before_after ;
      test_case "unfocused and focus" `Quick test_unfocused_and_focus ;
      test_case "cache switching without reset" `Quick test_cache_switching ;
      test_case "list and close_all sessions" `Quick
        test_list_and_close_all_sessions ;
      test_case "multi-command try_tactic" `Quick test_multi_command_try_tactic ;
      test_case "show in-progress and not_found" `Quick
        test_show_in_progress_and_not_found ;
      test_case "try_tactic structured warnings" `Quick
        test_try_tactic_warnings ;
      test_case "get_state all_subgoals" `Quick test_all_subgoals ;
      test_case "check_file interactions" `Quick test_check_file_interactions ;
      test_case "scoped checking with only and skip" `Quick
        test_scoped_only_and_skip ;
      test_case "theorem block scope" `Quick test_theorem_block_scope ;
      test_case "timeout parameter" `Quick test_timeout ;
      test_case "with_proof_timeout unit" `Quick test_proof_timeout_unit ;
    ] ;
  ]
