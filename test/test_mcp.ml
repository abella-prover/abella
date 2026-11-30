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

(* 8. Clean coordinator shutdown *)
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
      test_case "clean coordinator shutdown" `Quick test_clean_shutdown ;
    ] ;
  ]
