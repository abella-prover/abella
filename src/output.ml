(*
 * This file is part of Abella
 * Copyright (C) 2023-2026  Inria
 * See LICENSE for licensing details.
 *)

(* All output from Abella *)

open Extensions

open struct
  let last_id : int ref = ref (-1)
end

type message = {
  kind : string ;
  id : int ;
  fields : (string * Json.t) list ;
}


let message ?(fields = []) kind =
  incr last_id ;
  { kind ; id = !last_id ; fields }

let extend msg k v =
  { msg with fields = (k, v) :: msg.fields }

let commit msg : Json.t =
  `Assoc (("id", `Int msg.id) ::
          ("type", `String msg.kind) ::
          msg.fields)

type t =
  | Channel of out_channel
  | Buffer of { out : Buffer.t ; err : Buffer.t ; base : out_channel }
  | Json of { mutable out : Json.t list ; base : out_channel option }
  | Collect of { mutable out : Json.t list }
  | Null

let dest : t ref = ref @@ Channel Stdlib.stdout

let annotation_mode () =
  match !dest with
  | Channel base
  | Buffer { base ; _ } ->
      dest := Json { out = [] ; base = Some base }
  | Json _ | Null | Collect _ -> ()

let collect_mode () =
  dest := Collect { out = [] }

let drain () =
  match !dest with
  | Collect js ->
      let out = List.rev js.out in
      js.out <- [] ;
      out
  | _ -> []

let json_field name = function
  | `Assoc fields -> begin
      match List.assoc_opt name fields with
      | Some (`String s) -> s
      | _ -> ""
    end
  | _ -> ""

let system_message_texts msgs =
  List.filter_map begin fun msg ->
    if json_field "type" msg = "system_message" then
      Some (json_field "message" msg)
    else None
  end msgs

let collected_messages () =
  drain () |> system_message_texts |> String.concat "\n"

(* Collected messages after the last completed proof.  When compiling an
   imported file fails, every earlier proof in that file succeeded, so
   its "Proof completed" notice is noise next to the failing theorem's
   error; keep only what follows the last one. *)
let collected_failure_messages () =
  let rec after_last_completed acc = function
    | [] -> List.rev acc
    | text :: rest when String.starts_with ~prefix:"Proof completed" text ->
        after_last_completed [] rest
    | text :: rest -> after_last_completed (text :: acc) rest
  in
  drain ()
  |> system_message_texts
  |> after_last_completed []
  |> String.concat "\n"

type severity = Info | Error

let msg_printfk k ?(post = fun x -> x) ?(severity = Info) fmt =
  Printf.ksprintf begin fun str ->
    let str = post str in
    let doit () =
      match !dest with
      | Channel out ->
          Printf.fprintf out "%s\n%!" str
      | Buffer { out ; err ; _ } ->
          let buf = if severity = Info then out else err in
          Buffer.add_string buf str ;
          Buffer.add_string buf "\n"
      | Json js -> begin
          let msg = message "system_message" ~fields:[
              "severity", `String (match severity with
                  | Info -> "info"
                  | Error -> "error") ;
              "message", `String str
            ] in
          js.out <- commit msg :: js.out
        end
      | Collect js ->
          let msg = message "system_message" ~fields:[
              "severity", `String (match severity with
                  | Info -> "info"
                  | Error -> "error") ;
              "message", `String str
            ] in
          js.out <- commit msg :: js.out
      | Null -> ()
    in
    doit () ; k str
  end fmt

let msg_printf ?post ?severity fmt =
  msg_printfk ignore ?post ?severity fmt

let msg_format ?post ?severity fmt =
  Format.kasprintf (msg_printf ?post ?severity "%s") fmt

let msg_formatk k ?post ?severity fmt =
  Format.kasprintf (msg_printfk k ?post ?severity "%s") fmt

let set_verbosity verb =
  Ppx_abella_lib.verbosity := verb

let () =
  let module Printer : Ppx_abella_lib.PRINTER = struct
    let format fmt = msg_format fmt
  end in
  Ppx_abella_lib.printer := (module Printer)

let link_message ~pos ~url =
  let fields = [
    "source", json_of_position pos ;
    "url", `String url
  ] in
  match !dest with
  | Json js ->
      js.out <- commit (message "link" ~fields) :: js.out
  | Collect js ->
      js.out <- commit (message "link" ~fields) :: js.out
  | _ -> ()

let non_annot fmt =
  Printf.ksprintf begin fun str ->
      match !dest with
      | Channel out ->
          output_string out str ;
          flush out
      | Buffer { out ; _ } ->
          Buffer.add_string out str
      | Json _ | Collect _ | Null -> ()
  end fmt

let json thing =
  match !dest with
  | Json js ->
      js.out <- thing :: js.out
  | Collect js ->
      js.out <- thing :: js.out
  | _ -> ()

let commit_message msg = commit msg |> json

let blank_line () =
  match !dest with
  | Channel out ->
      output_string out "\n" ;
      flush out
  | Buffer { out ; _ } ->
      Buffer.add_string out "\n"
  | _ -> ()

let flush () =
  let close_output () =
    match !dest with
    | Channel out ->
        close_out out ;
        dest := Null
    | Buffer { out ; err ; base } ->
        output_string base @@ Buffer.contents out ;
        output_string base "\n################################################################################\n" ;
        output_string base @@ Buffer.contents err ;
        close_out base ;
        dest := Null
    | Json { out ; base } -> begin
        begin match base with
        | Some base ->
            Json.to_channel base @@ `List (List.rev out) ;
            close_out base
        | None -> ()
        end ;
        dest := Null
      end
    | Collect _ | Null -> ()
  in
  begin
    try close_output ()
    with Sys_error msg ->
      dest := Null ;
      failwithf "Cannot write output: %s" msg
  end

let exit code = flush () ; Stdlib.exit code
