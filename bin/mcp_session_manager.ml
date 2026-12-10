(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Multi-session worker subprocess manager for [abella_mcp]. *)

module J = Yojson.Safe

type pending_req = {
  rpc_id : J.t ;
  tool : string ;
  args : J.t ;
}

type session = {
  id : string ;
  label : string option ;
  cwd : string option ;
  pid : int ;
  mutable to_worker : Unix.file_descr option ;
  mutable from_worker : Unix.file_descr option ;
  write_buf : Buffer.t ;
  mutable write_off : int ;
  read_buf : Buffer.t ;
  mutable last_active : float ;
  mutable in_flight : pending_req option ;
  pending : pending_req Queue.t ;
}

type t = {
  max_sessions : int ;
  session_ttl : float ;
  worker_exe : string ;
  sessions : (string, session) Hashtbl.t ;
  rng : Random.State.t ;
}

let create ~max_sessions ~session_ttl ?worker_exe () =
  let worker_exe =
    match worker_exe with
    | Some p -> p
    | None -> Sys.executable_name
  in
  {
    max_sessions ;
    session_ttl ;
    worker_exe ;
    sessions = Hashtbl.create 16 ;
    rng = Random.State.make_self_init () ;
  }

let active_count t = Hashtbl.length t.sessions
let max_sessions t = t.max_sessions
let session_ttl t = t.session_ttl
let iter_sessions t f = Hashtbl.iter (fun _ s -> f s) t.sessions
let find_session t id = Hashtbl.find_opt t.sessions id

let hex_of_bytes b =
  let len = Bytes.length b in
  let out = Bytes.create (len * 2) in
  let hex = "0123456789abcdef" in
  for i = 0 to len - 1 do
    let v = Char.code (Bytes.get b i) in
    Bytes.set out (2 * i) hex.[(v lsr 4) land 0xf] ;
    Bytes.set out ((2 * i) + 1) hex.[v land 0xf]
  done ;
  Bytes.to_string out

let random_8_bytes rng =
  try
    let fd = Unix.openfile "/dev/urandom" [Unix.O_RDONLY] 0 in
    Fun.protect
      ~finally:(fun () -> try Unix.close fd with Unix.Unix_error _ -> ())
      (fun () ->
        let buf = Bytes.create 8 in
        let rec fill off =
          if off < 8 then
            let n = Unix.read fd buf off (8 - off) in
            if n = 0 then failwith "short read"
            else fill (off + n)
        in
        fill 0 ;
        buf)
  with _ ->
    let buf = Bytes.create 8 in
    for i = 0 to 7 do
      Bytes.set buf i (Char.chr (Random.State.bits rng land 0xff))
    done ;
    buf

let rec generate_id t =
  let id = hex_of_bytes (random_8_bytes t.rng) in
  if Hashtbl.mem t.sessions id then generate_id t else id

let safe_close fd =
  try Unix.close fd with Unix.Unix_error _ -> ()

let close_fds s =
  begin match s.to_worker with
  | Some fd -> safe_close fd ; s.to_worker <- None
  | None -> ()
  end ;
  begin match s.from_worker with
  | Some fd -> safe_close fd ; s.from_worker <- None
  | None -> ()
  end

let rec waitpid_nohang pid =
  try Unix.waitpid [Unix.WNOHANG] pid
  with
  | Unix.Unix_error (Unix.EINTR, _, _) -> waitpid_nohang pid
  | Unix.Unix_error (Unix.ECHILD, _, _) -> (pid, Unix.WEXITED 0)

let rec waitpid_blocking pid =
  try Unix.waitpid [] pid
  with
  | Unix.Unix_error (Unix.EINTR, _, _) -> waitpid_blocking pid
  | Unix.Unix_error (Unix.ECHILD, _, _) -> (pid, Unix.WEXITED 0)

let wait_exit ~timeout_s pid =
  let deadline = Unix.gettimeofday () +. timeout_s in
  let rec loop () =
    let (wpid, status) = waitpid_nohang pid in
    if wpid = pid then Some status
    else if Unix.gettimeofday () >= deadline then None
    else begin
      (try Unix.sleepf 0.01 with Unix.Unix_error (Unix.EINTR, _, _) -> ()) ;
      loop ()
    end
  in
  loop ()

let safe_kill pid sig_num =
  try Unix.kill pid sig_num
  with
  | Unix.Unix_error (Unix.ESRCH, _, _) -> ()
  (* On Windows only SIGKILL is emulated; SIGTERM raises Invalid_argument. *)
  | Invalid_argument _ -> ()

let terminate_worker_pid pid =
  match wait_exit ~timeout_s:0.25 pid with
  | Some status -> status
  | None ->
      safe_kill pid Sys.sigterm ;
      match wait_exit ~timeout_s:0.25 pid with
      | Some status -> status
      | None ->
          safe_kill pid Sys.sigkill ;
          snd (waitpid_blocking pid)

let is_stale t ~now s =
  s.in_flight = None
  && Queue.is_empty s.pending
  && (now -. s.last_active) >= t.session_ttl

let reap_stale t ~now =
  let stale =
    Hashtbl.fold
      (fun _ s acc -> if is_stale t ~now s then s :: acc else acc)
      t.sessions
      []
  in
  List.iter
    (fun s ->
      Hashtbl.remove t.sessions s.id ;
      close_fds s)
    stale ;
  List.iter (fun s -> ignore (terminate_worker_pid s.pid)) stale ;
  List.length stale

let next_reap_timeout t ~now =
  let min_rem =
    Hashtbl.fold
      (fun _ s acc ->
        if s.in_flight = None && Queue.is_empty s.pending then
          let rem = max 0.0 ((s.last_active +. t.session_ttl) -. now) in
          match acc with
          | None -> Some rem
          | Some best -> Some (min best rem)
        else acc)
      t.sessions
      None
  in
  match min_rem with
  | None -> -1.0
  | Some r -> r

let validate_cwd = function
  | None -> Ok ()
  | Some dir ->
      let ok =
        try Sys.file_exists dir && Sys.is_directory dir
        with Sys_error _ -> false
      in
      if ok then Ok ()
      else Error ("invalid_cwd", "Invalid cwd directory: " ^ dir)

let open_session t ~now ?cwd ?label () =
  match validate_cwd cwd with
  | Error _ as e -> e
  | Ok () ->
      ignore (reap_stale t ~now) ;
      if Hashtbl.length t.sessions >= t.max_sessions then
        let msg =
          Printf.sprintf
            "Maximum concurrent sessions (%d) reached. \
             Close an unused session or retry later."
            t.max_sessions
        in
        Error ("max_sessions_reached", msg)
      else begin
        let id = generate_id t in
        let (worker_stdin_r, worker_stdin_w) = Unix.pipe () in
        let (worker_stdout_r, worker_stdout_w) =
          try Unix.pipe ()
          with e ->
            safe_close worker_stdin_r ;
            safe_close worker_stdin_w ;
            raise e
        in
        let close_all_pipe_fds () =
          safe_close worker_stdin_r ;
          safe_close worker_stdin_w ;
          safe_close worker_stdout_r ;
          safe_close worker_stdout_w
        in
        try
          (* Parent pipe ends must be CLOEXEC so subsequent workers do not
             inherit them and keep EOF from firing when a session closes. *)
          Unix.set_close_on_exec worker_stdin_w ;
          Unix.set_close_on_exec worker_stdout_r ;
          let argv =
            match cwd with
            | None -> [| t.worker_exe ; "--worker" |]
            | Some dir -> [| t.worker_exe ; "--worker" ; "--cwd" ; dir |]
          in
          let pid =
            Unix.create_process
              t.worker_exe argv worker_stdin_r worker_stdout_w Unix.stderr
          in
          safe_close worker_stdin_r ;
          safe_close worker_stdout_w ;
          begin
            try
              Unix.set_nonblock worker_stdin_w ;
              Unix.set_nonblock worker_stdout_r
            with e ->
              (* Do not leak a worker whose pipes are unusable. *)
              ignore (terminate_worker_pid pid) ;
              raise e
          end ;
          let s = {
            id ;
            label ;
            cwd ;
            pid ;
            to_worker = Some worker_stdin_w ;
            from_worker = Some worker_stdout_r ;
            write_buf = Buffer.create 256 ;
            write_off = 0 ;
            read_buf = Buffer.create 4096 ;
            last_active = now ;
            in_flight = None ;
            pending = Queue.create () ;
          } in
          Hashtbl.add t.sessions id s ;
          Ok s
        with e ->
          close_all_pipe_fds () ;
          Error ("spawn_failed", Printexc.to_string e)
      end

let collect_orphaned s =
  let acc = ref [] in
  begin match s.in_flight with
  | Some r -> acc := r :: !acc ; s.in_flight <- None
  | None -> ()
  end ;
  Queue.iter (fun r -> acc := r :: !acc) s.pending ;
  Queue.clear s.pending ;
  List.rev !acc

let session_not_found_msg t id =
  Printf.sprintf
    "Unknown or expired session_id '%s'. It may have been closed or reaped \
     after %.0fs of inactivity. Call open_session to start a new session."
    id t.session_ttl

let close_session t id =
  match Hashtbl.find_opt t.sessions id with
  | None -> Error ("session_not_found", session_not_found_msg t id)
  | Some s ->
      Hashtbl.remove t.sessions id ;
      let orphaned = collect_orphaned s in
      close_fds s ;
      ignore (terminate_worker_pid s.pid) ;
      Ok orphaned

let send_req_payload s (req : pending_req) =
  s.in_flight <- Some req ;
  let payload =
    `Assoc [
      "tool", `String req.tool ;
      "arguments", req.args ;
    ]
  in
  Buffer.add_string s.write_buf (J.to_string payload) ;
  Buffer.add_char s.write_buf '\n'

let enqueue_request t ~now ~session_id req =
  match Hashtbl.find_opt t.sessions session_id with
  | None -> Error ("session_not_found", session_not_found_msg t session_id)
  | Some s ->
      s.last_active <- now ;
      begin match s.in_flight with
      | None -> send_req_payload s req
      | Some _ -> Queue.push req s.pending
      end ;
      Ok ()

let start_next_if_idle s =
  match s.in_flight with
  | Some _ -> ()
  | None ->
      if not (Queue.is_empty s.pending) then
        let next = Queue.pop s.pending in
        send_req_payload s next

let has_pending_writes s =
  s.to_worker <> None && Buffer.length s.write_buf > s.write_off

let flush_writes s =
  match s.to_worker with
  | None -> `Broken
  | Some fd ->
      let total = Buffer.length s.write_buf in
      let rec step () =
        if s.write_off >= total then begin
          Buffer.clear s.write_buf ;
          s.write_off <- 0 ;
          `Ok
        end else begin
          let len = total - s.write_off in
          match
            Unix.write_substring
              fd (Buffer.contents s.write_buf) s.write_off len
          with
          | n ->
              s.write_off <- s.write_off + n ;
              step ()
          | exception
              Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) ->
              `Again
          | exception Unix.Unix_error (Unix.EINTR, _, _) ->
              step ()
          | exception Unix.Unix_error _ ->
              `Broken
        end
      in
      step ()

let extract_lines buf =
  let content = Buffer.contents buf in
  let len = String.length content in
  let rec loop start acc =
    match String.index_from_opt content start '\n' with
    | None ->
        Buffer.clear buf ;
        if start < len then
          Buffer.add_substring buf content start (len - start) ;
        List.rev acc
    | Some nl ->
        let line = String.sub content start (nl - start) in
        loop (nl + 1) (line :: acc)
  in
  loop 0 []

let read_lines s =
  match s.from_worker with
  | None -> `Eof
  | Some fd ->
      let scratch = Bytes.create 8192 in
      let rec drain_fd () =
        match Unix.read fd scratch 0 8192 with
        | 0 -> true
        | n ->
            Buffer.add_subbytes s.read_buf scratch 0 n ;
            drain_fd ()
        | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) ->
            false
        | exception Unix.Unix_error (Unix.EINTR, _, _) ->
            drain_fd ()
        | exception Unix.Unix_error _ ->
            true
      in
      let eof = drain_fd () in
      let lines = extract_lines s.read_buf in
      if lines <> [] then `Lines lines
      else if eof then `Eof
      else `Again

let describe_status = function
  | Unix.WEXITED code -> Printf.sprintf "exited with status %d" code
  | Unix.WSIGNALED sig_num -> Printf.sprintf "killed by signal %d" sig_num
  | Unix.WSTOPPED sig_num -> Printf.sprintf "stopped by signal %d" sig_num

let describe_label s =
  match s.label with
  | None -> ""
  | Some label -> Printf.sprintf " (label '%s')" label

let handle_worker_crash t s =
  Hashtbl.remove t.sessions s.id ;
  let orphaned = collect_orphaned s in
  close_fds s ;
  let status = terminate_worker_pid s.pid in
  let msg =
    Printf.sprintf
      "Worker process for session '%s'%s %s unexpectedly. \
       Call open_session to start a new session."
      s.id (describe_label s) (describe_status status)
  in
  List.map (fun (r : pending_req) -> (r.rpc_id, msg)) orphaned

let shutdown_all t =
  let all =
    Hashtbl.fold (fun _ s acc -> s :: acc) t.sessions []
  in
  Hashtbl.clear t.sessions ;
  List.iter close_fds all ;
  List.iter (fun s -> ignore (terminate_worker_pid s.pid)) all

let list_sessions t ~now =
  ignore (reap_stale t ~now) ;
  let all =
    Hashtbl.fold (fun _ s acc -> s :: acc) t.sessions []
  in
  List.sort (fun a b -> String.compare a.id b.id) all

let close_all_sessions t =
  let all =
    Hashtbl.fold (fun _ s acc -> s :: acc) t.sessions []
  in
  Hashtbl.clear t.sessions ;
  let results =
    List.map
      (fun s ->
        let orphaned = collect_orphaned s in
        close_fds s ;
        (s.id, orphaned))
      all
  in
  List.iter (fun s -> ignore (terminate_worker_pid s.pid)) all ;
  List.sort (fun (a, _) (b, _) -> String.compare a b) results
