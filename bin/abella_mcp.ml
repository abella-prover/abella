(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Multi-session stdio MCP (Model Context Protocol) server for Abella. *)

open Abella_lib

let run_cmd max_sessions session_ttl worker cwd =
  if worker then
    Mcp_worker.run ?cwd ()
  else if max_sessions < 1 then begin
    Printf.eprintf "abella_mcp: --max-sessions must be >= 1\n%!" ;
    2
  end else if session_ttl <= 0.0 then begin
    Printf.eprintf "abella_mcp: --session-ttl must be > 0\n%!" ;
    2
  end else
    Mcp_server.run ~max_sessions ~session_ttl ()

let () =
  let open Cmdliner in
  let max_sessions_arg =
    let doc = "Maximum number of concurrent sessions." in
    Arg.(value & opt int 32 & info ["max-sessions"] ~docv:"INT" ~doc)
  in
  let session_ttl_arg =
    let doc = "Idle timeout in seconds before reaping a stale session." in
    Arg.(value & opt float 600.0 & info ["session-ttl"] ~docv:"SECONDS" ~doc)
  in
  let worker_arg =
    let doc = "Internal: run as a single-session worker subprocess." in
    Arg.(value & flag & info ["worker"] ~doc)
  in
  let cwd_arg =
    let doc = "Internal: working directory for worker mode." in
    Arg.(value & opt (some string) None & info ["cwd"] ~docv:"DIR" ~doc)
  in
  let doc = "Run the Abella multi-session stdio MCP server." in
  let info = Cmd.info "abella_mcp" ~doc ~version:Version.version in
  let term =
    Term.(
      const run_cmd
      $ max_sessions_arg
      $ session_ttl_arg
      $ worker_arg
      $ cwd_arg)
  in
  let cmd = Cmd.v info term in
  Stdlib.exit (Cmd.eval' cmd)
