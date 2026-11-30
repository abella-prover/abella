(****************************************************************************)
(* Copyright (C) 2013-2026 Inria (Institut National de Recherche            *)
(*                                en Informatique et en Automatique)        *)
(*                                                                          *)
(* This file is part of Abella.                                             *)
(*                                                                          *)
(* Abella is free software: you can redistribute it and/or modify           *)
(* it under the terms of the GNU General Public License as published by     *)
(* the Free Software Foundation, either version 3 of the License, or        *)
(* (at your option) any later version.                                      *)
(*                                                                          *)
(* Abella is distributed in the hope that it will be useful,                *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of           *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the            *)
(* GNU General Public License for more details.                             *)
(*                                                                          *)
(* You should have received a copy of the GNU General Public License        *)
(* along with Abella.  If not, see <http://www.gnu.org/licenses/>.          *)
(****************************************************************************)

open Extensions

type name_mode = [`relaxed | `warn | `strict]

type skip_target = Driver.Setup.skip_target =
  | Skip_line of int
  | Skip_theorem of string

type start_pos = {
  offset : int ;
  line : int ;
  bol : int ;
}

type outcome = {
  ok : bool ;
  messages : Json.t list ;
}

type command_chunk = {
  text : string ;
  start : start_pos ;
  end_line : int ;
  end_col : int ;
}

type scan_error = {
  message : string ;
  from_offset : int ;
  to_offset : int ;
}

type scan_result = {
  commands : command_chunk list ;
  error : scan_error option ;
}

let system_message ~severity message : Json.t =
  `Assoc [
    "type", `String "system_message" ;
    "id", `Int (-1) ;
    "severity", `String severity ;
    "message", `String message ;
  ]

let is_thmod_path path =
  Filename.check_suffix path ".thmod"

let init
    ?(files = [])
    ?(strict = false)
    ?(name_mode = `relaxed)
    ?skip_to
    ?(stop_after_target = false)
    ?(thc_cache_limit = 64 * 1024 * 1024)
    ?(trust_compiled = true)
    ?(welcome = true)
    ~root
    () =
  try
    Checks.stratification_warnings_are_errors := strict ;
    Prover.strict_names := name_mode ;
    let file_kind = if is_thmod_path root then `thmod else `thm in
    State.reload Driver.initial_snapshot ;
    Driver.processing_state := Driver.Process_top ;
    State.Undo.set_enabled true ;
    State.Undo.reset () ;
    Driver.Setup.compiling := [] ;
    Accumulate.clear_specification_cache () ;
    Source.clear_virtual () ;
    Source.clear_thc_trust () ;
    Source.set_thc_cache_limit thc_cache_limit ;
    List.iter (fun (path, contents) -> Source.add_virtual path contents) files ;
    Driver.Setup.mode := `interactive ;
    Driver.Setup.file_kind := file_kind ;
    Driver.Setup.annotate := true ;
    Driver.Setup.recurse := false ;
    Driver.Setup.import_mode := `auto ;
    Driver.Setup.trust_compiled := trust_compiled ;
    Driver.Setup.input := root ;
    Driver.Setup.compiled := None ;
    Driver.Setup.unfinished := [] ;
    Driver.Setup.quiet := false ;
    Driver.Setup.print_interactions := false ;
    Driver.Setup.skip_to := skip_to ;
    Driver.Setup.skip_reached := false ;
    Driver.Setup.stop_after_target := stop_after_target ;
    Driver.Setup.state_at := None ;
    Output.collect_mode () ;
    ignore (Output.drain ()) ;
    if welcome then Output.msg_printf "%s" Driver.welcome_msg ;
    { ok = true ; messages = Output.drain () }
  with e ->
    { ok = false ;
      messages = [system_message ~severity:"error" (Printexc.to_string e)] }

let process_with fn ?filename ?start command =
  try
    let pos_fname =
      match filename with
      | Some f -> f
      | None -> !Driver.Setup.input
    in
    let lb = Lexing.from_string command in
    begin match start with
    | None ->
        lb.Lexing.lex_curr_p <- {
          lb.Lexing.lex_curr_p with
          Lexing.pos_fname ;
        }
    | Some { offset ; line ; bol } ->
        lb.Lexing.lex_curr_p <- {
          Lexing.pos_fname ;
          pos_lnum = line ;
          pos_bol = bol ;
          pos_cnum = offset ;
        } ;
        (* The lexer engine recomputes pos_cnum as lex_abs_pos + the
           command-relative offset after every token. *)
        lb.Lexing.lex_abs_pos <- offset
    end ;
    Driver.Setup.lexbuf := lb ;
    let ok =
      try
        match fn !Driver.processing_state with
        | Ok state ->
            Driver.processing_state := state ;
            true
        | Error _ -> false
      with
      | Driver.Setup.AbellaExit 0 -> true
      | Driver.Setup.AbellaExit _ -> false
      | e ->
          Output.msg_printf ~severity:Error "Error: %s" (sorry e) ;
          false
    in
    { ok ; messages = Output.drain () }
  with e ->
    let messages = Output.drain () in
    { ok = false ;
      messages = messages @ [system_message ~severity:"error" (sorry e)] }

let process ?filename ?start command =
  process_with Driver.process1 ?filename ?start command

let process_skip ?filename ?start command =
  process_with Driver.process1_skip ?filename ?start command

let back count =
  if count <= 0 then { ok = true ; messages = [] }
  else
    try
      State.Undo.back count ;
      { ok = true ; messages = Output.drain () }
    with e ->
      let messages = Output.drain () in
      { ok = false ;
        messages = messages @ [system_message ~severity:"error" (sorry e)] }

let speculative f =
  let snap = State.snapshot () in
  let undo = State.Undo.is_enabled () in
  Fun.protect
    ~finally:(fun () ->
      State.reload snap ;
      State.Undo.set_enabled undo)
    (fun () ->
      State.Undo.set_enabled false ;
      f ())

let try_command ?filename ?start command =
  speculative (fun () -> process ?filename ?start command)

let in_proof () =
  match !Driver.processing_state with
  | Driver.Process_top -> false
  | Driver.Process_proof _ -> true

let current_theorem () =
  match !Driver.processing_state with
  | Driver.Process_top -> None
  | Driver.Process_proof proc -> Some proc.thm

let skip_reached () = !(Driver.Setup.skip_reached)

let current_state () =
  if not (in_proof ()) then None
  else
    match !Driver.istate with
    | None -> None
    | Some st -> Some (Prover.state_json st)

let all_subgoals () =
  if not (in_proof ()) then []
  else
    match !Driver.istate with
    | None -> []
    | Some st -> Prover.all_subgoals_json st

let current_display ?margin () =
  if not (in_proof ()) then "\nNo proof in progress.\n\n"
  else Driver.get_display ?margin ()

let next_bullet () =
  if not (in_proof ()) then None
  else
    match !Driver.istate with
    | None -> None
    | Some st -> Prover.next_bullet st

let next_unfocused_subgoal ?(include_subgoals = false) () =
  match next_bullet () with
  | None -> None
  | Some b ->
      speculative (fun () ->
        let out = process ~filename:"<focus>" b in
        if out.ok then
          Option.map
            (fun st ->
              let subgoals =
                if include_subgoals then Some (all_subgoals ()) else None
              in
              (b, st, current_display (), subgoals))
            (current_state ())
        else None)

type hspec_state =
  | HInit
  | HPlain_expect_bang_name
  | HPlain_banged
  | HPlain_plain
  | HBrack_banged
  | HBrack_expect_bang_name
  | HBrack_plain
  | HBrack_done
  | HNot_hspec

let hspec_can_imp = function
  | HPlain_banged | HPlain_plain | HBrack_done -> true
  | HInit | HPlain_expect_bang_name | HBrack_banged
  | HBrack_expect_bang_name | HBrack_plain | HNot_hspec -> false

let hspec_step state tok =
  match state, tok with
  | HInit, Parser.LBRACK -> HBrack_banged
  | HInit, Parser.BANG -> HPlain_expect_bang_name
  | HInit, (Parser.STRINGID _ | Parser.UNDERSCORE) -> HPlain_plain
  | HPlain_expect_bang_name, (Parser.STRINGID _ | Parser.UNDERSCORE) ->
      HPlain_banged
  | HPlain_banged, Parser.BANG -> HPlain_expect_bang_name
  | HPlain_banged, (Parser.STRINGID _ | Parser.UNDERSCORE) -> HPlain_plain
  | HPlain_plain, (Parser.STRINGID _ | Parser.UNDERSCORE) -> HPlain_plain
  | HBrack_banged, Parser.BANG -> HBrack_expect_bang_name
  | HBrack_banged, (Parser.STRINGID _ | Parser.UNDERSCORE) -> HBrack_plain
  | HBrack_banged, Parser.BAR -> HBrack_banged
  | HBrack_banged, Parser.RBRACK -> HBrack_done
  | HBrack_expect_bang_name, (Parser.STRINGID _ | Parser.UNDERSCORE) ->
      HBrack_banged
  | HBrack_plain, (Parser.STRINGID _ | Parser.UNDERSCORE) -> HBrack_plain
  | HBrack_plain, Parser.BAR -> HBrack_banged
  | HBrack_plain, Parser.RBRACK -> HBrack_done
  | _ -> HNot_hspec

let scan_commands_internal ~include_incomplete ?(filename = "") content =
  let len = String.length content in
  let clamp n = max 0 (min len n) in
  let lb = Lexing.from_string content in
  Lexing.set_filename lb filename ;
  Lexer.comment_level := 0 ;
  Lexer.comment_start_pos := Lexing.dummy_pos ;
  let make_chunk (p1 : Lexing.position) (p2 : Lexing.position) =
    let off1 = clamp p1.pos_cnum in
    let off2 = max off1 (clamp p2.pos_cnum) in
    {
      text = String.sub content off1 (off2 - off1) ;
      start = {
        offset = off1 ;
        line = p1.pos_lnum ;
        bol = p1.pos_bol ;
      } ;
      end_line = p2.pos_lnum ;
      end_col = p2.pos_cnum - p2.pos_bol ;
    }
  in
  let eof_pos () =
    let p = lb.Lexing.lex_curr_p in
    { p with Lexing.pos_cnum = len }
  in
  let rec spin acc cmd_start hstate =
    match Lexer.token lb with
    | Parser.EOF ->
        if !Lexer.comment_level > 0 then begin
          let cpos = !Lexer.comment_start_pos in
          Lexer.comment_level := 0 ;
          let from_offset =
            if cpos == Lexing.dummy_pos then
              (match cmd_start with
               | Some (p1 : Lexing.position) -> clamp p1.pos_cnum
               | None -> len)
            else clamp cpos.Lexing.pos_cnum
          in
          let acc =
            if include_incomplete then
              match cmd_start with
              | None -> acc
              | Some p1 -> make_chunk p1 (eof_pos ()) :: acc
            else acc
          in
          { commands = List.rev acc ;
            error = Some { message = "Unclosed comment" ;
                           from_offset ;
                           to_offset = len } }
        end else begin
          match cmd_start with
          | None -> { commands = List.rev acc ; error = None }
          | Some p1 ->
              let acc =
                if include_incomplete then make_chunk p1 (eof_pos ()) :: acc
                else acc
              in
              { commands = List.rev acc ;
                error = Some { message = "Incomplete command (missing '.')" ;
                               from_offset = clamp p1.pos_cnum ;
                               to_offset = len } }
        end
    | (Parser.BULLET _ | Parser.STAR | Parser.STARS _
      | Parser.PLUS | Parser.PLUSES _ | Parser.BACK | Parser.RESET)
      when cmd_start = None ->
        let chunk = make_chunk lb.Lexing.lex_start_p lb.Lexing.lex_curr_p in
        spin (chunk :: acc) None HInit
    | Parser.IMP when hspec_can_imp hstate ->
        let p1 = match cmd_start with Some p -> p | None -> lb.Lexing.lex_start_p in
        let chunk = make_chunk p1 lb.Lexing.lex_curr_p in
        spin (chunk :: acc) None HInit
    | Parser.DOT ->
        let p1 = match cmd_start with Some p -> p | None -> lb.Lexing.lex_start_p in
        let chunk = make_chunk p1 lb.Lexing.lex_curr_p in
        spin (chunk :: acc) None HInit
    | tok ->
        let cmd_start =
          match cmd_start with
          | Some _ -> cmd_start
          | None -> Some lb.Lexing.lex_start_p
        in
        let hstate = hspec_step hstate tok in
        spin acc cmd_start hstate
    | exception e ->
        Lexer.comment_level := 0 ;
        let p1 = match cmd_start with Some p -> p | None -> lb.Lexing.lex_start_p in
        let from_offset = clamp p1.pos_cnum in
        let message =
          match e with
          | Failure msg -> msg
          | _ -> sorry e
        in
        let acc =
          if include_incomplete then make_chunk p1 (eof_pos ()) :: acc
          else acc
        in
        { commands = List.rev acc ;
          error = Some { message ; from_offset ; to_offset = len } }
  in
  spin [] None HInit

let scan_commands ?filename content =
  scan_commands_internal ~include_incomplete:false ?filename content

let split_commands ?filename content =
  (scan_commands_internal ~include_incomplete:true ?filename content).commands
