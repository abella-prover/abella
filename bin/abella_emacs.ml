(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Stateful JSON-line helper process for Abella Emacs mode. *)

open Abella_lib

let () =
  let proto_fd = Unix.dup Unix.stdout in
  Unix.dup2 Unix.stderr Unix.stdout ;
  let proto_out = Unix.out_channel_of_descr proto_fd in
  Sys.set_signal Sys.sigint
    (Sys.Signal_handle (fun _ -> raise Driver.Setup.UserInterrupt)) ;
  let st = Emacs_session.create () in
  let send resp =
    output_string proto_out (Yojson.Safe.to_string resp) ;
    output_char proto_out '\n' ;
    flush proto_out
  in
  let rec loop () =
    match input_line stdin with
    | line ->
        let trimmed = String.trim line in
        if trimmed <> "" then begin
          let resp =
            try
              let req = Yojson.Safe.from_string trimmed in
              Emacs_session.handle st req
            with
            | Driver.Setup.UserInterrupt ->
                Emacs_session.make_response ~interrupted:true st
            | Yojson.Json_error msg ->
                Emacs_session.make_response
                  ~status:"error"
                  ~error:{ message = "Invalid JSON: " ^ msg ;
                           from_off = 0 ;
                           to_off = 0 }
                  st
            | e ->
                Emacs_session.make_response
                  ~status:"error"
                  ~error:{ message = Printexc.to_string e ;
                           from_off = 0 ;
                           to_off = 0 }
                  st
          in
          send resp
        end ;
        loop ()
    | exception Driver.Setup.UserInterrupt ->
        (* Ignore SIGINT arriving while idle on stdin. *)
        loop ()
    | exception End_of_file -> ()
  in
  loop ()
