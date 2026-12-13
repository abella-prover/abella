(*
 * This file is part of Abella
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

(* Tests for the browser-facing core: virtual sources, collected output,
   the generated .thc cache, and shared driver commands. *)

open Abella_lib
open Extensions
open Test_helper

module D = Driver

let processing_state = D.processing_state

let start_web_session () =
  State.reload D.initial_snapshot ;
  processing_state := D.Process_top Frame.initial ;
  State.Undo.set_enabled true ;
  State.Undo.reset () ;
  Accumulate.clear_specification_cache () ;
  Source.clear_virtual () ;
  Source.clear_thc_trust () ;
  (* Web sessions serve Windows-authored projects on any host. *)
  Filepath.set_case_insensitive true ;
  D.Setup.compiling := [] ;
  D.Setup.mode := `interactive ;
  D.Setup.file_kind := `thm ;
  D.Setup.annotate := true ;
  D.Setup.recurse := false ;
  D.Setup.import_mode := `auto ;
  D.Setup.trust_compiled := true ;
  D.Setup.compiled := None ;
  D.Setup.unfinished := [] ;
  D.Setup.input := "main.thm" ;
  Output.collect_mode () ;
  ignore (Output.drain ())

(* Save and restore everything a prover session touches, so these tests
   do not disturb the rest of the suite. *)
let with_session f =
  let thc_cache_limit = !Source.thc_cache_limit in
  let saved_processing_state = !processing_state in
  let saved_case = Filepath.is_case_insensitive () in
  let cleanup () =
    Source.clear_virtual () ;
    Source.clear_thc_trust () ;
    Source.set_thc_cache_limit thc_cache_limit ;
    Accumulate.clear_specification_cache () ;
    Filepath.set_case_insensitive saved_case ;
    processing_state := saved_processing_state
  in
  Fun.protect ~finally:cleanup (fun () ->
    D.Setup.with_saved (fun () ->
      start_web_session () ;
      f ()))

let process_command command =
  let lb = Lexing.from_string command in
  lb.Lexing.lex_curr_p <- {
    lb.Lexing.lex_curr_p with
    Lexing.pos_fname = !D.Setup.input
  } ;
  D.Setup.lexbuf := lb ;
  let status =
    try
      match D.process1 !processing_state with
      | Ok state ->
          processing_state := state ;
          Ok ()
      | Error _ as status -> status
    with
    | D.Setup.AbellaExit 0 -> Ok ()
    | D.Setup.AbellaExit _ ->
        Error (D.Runtime_error "process aborted")
  in
  (status, Output.drain ())

let system_messages messages =
  List.filter_map begin function
    | `Assoc fields -> begin
        match List.assoc_opt "type" fields,
              List.assoc_opt "message" fields with
        | Some (`String "system_message"), Some (`String msg) -> Some msg
        | _ -> None
      end
    | _ -> None
  end messages

let messages_of_type kind messages =
  List.filter_map begin function
    | `Assoc fields -> begin
        match List.assoc_opt "type" fields with
        | Some (`String k) when k = kind -> Some fields
        | _ -> None
      end
    | _ -> None
  end messages

let error_messages messages =
  List.filter_map begin function
    | `Assoc fields -> begin
        match List.assoc_opt "severity" fields,
              List.assoc_opt "message" fields with
        | Some (`String "error"), Some (`String msg) -> Some msg
        | _ -> None
      end
    | _ -> None
  end messages

let assert_ok : ('a, 'b) Result.t -> unit = function
  | Ok _ -> ()
  | Error _ -> Alcotest.fail "command failed"

let contains_text needle text =
  let n = String.length needle and h = String.length text in
  let rec spin i =
    i + n <= h && (String.sub text i n = needle || spin (i + 1))
  in
  spin 0

let assert_contains needle haystack =
  let found = List.exists (contains_text needle) haystack in
  Alcotest.check Alcotest.bool ("expected message containing " ^ needle) true found

let assert_not_contains needle haystack =
  let found = List.exists (contains_text needle) haystack in
  Alcotest.check Alcotest.bool ("unexpected message containing " ^ needle)
    false found

let test_virtual_source () =
  Alcotest.check Alcotest.bool "canon strip ./" true (Source.canon "./a/b.thm" = "a/b.thm") ;
  Alcotest.check Alcotest.bool "canon collapse dot" true (Source.canon "a/./b.thm" = "a/b.thm") ;
  Alcotest.check Alcotest.bool "canon collapse dotdot" true (Source.canon "a/x/../b.thm" = "a/b.thm") ;
  Source.add_virtual "./a/b.thm" "contents" ;
  Alcotest.check Alcotest.bool "virtual exists" true (Source.virtual_exists "a/b.thm") ;
  Alcotest.check Alcotest.string "strings differ" "contents" (Source.virtual_contents "a/b.thm") ;
  let module Src = (val Source.read "a/b.thm") in
  Alcotest.check Alcotest.string "strings differ" "a/b.thm" Src.path ;
  Alcotest.check (Alcotest.option Alcotest.string) "dir" (Some "a") Src.dir ;
  Alcotest.check (Alcotest.float 1e-9) "mtime" 0. Src.mtime ;
  let lb = Src.lex true in
  Alcotest.check Alcotest.string "strings differ" "a/b.thm" lb.Lexing.lex_curr_p.Lexing.pos_fname ;
  Alcotest.check Alcotest.bool "missing file" true begin
    try ignore (Source.read "nope.thm") ; false with Failure _ -> true
  end ;
  let bytes = "\000\001\255\254thc" in
  Source.add_virtual "gen/binary.thc" bytes ;
  Alcotest.check Alcotest.string "strings differ" bytes (Source.virtual_contents "gen/binary.thc") ;
  Source.clear_virtual () ;
  Alcotest.check Alcotest.bool "cleared" true (not (Source.virtual_exists "a/b.thm"))

let test_thc_cache_bound () =
  Source.set_thc_cache_limit 10 ;
  Source.add_virtual_thc "a.thc" "12345" ;
  Source.set_thc_trusted "a.thc" true ;
  Source.add_virtual_thc "b.thc" "12345" ;
  Alcotest.check Alcotest.int "ints differ" 10 (Source.thc_cache_size ()) ;
  Source.add_virtual_thc "c.thc" "12345" ;
  Alcotest.check Alcotest.bool "oldest thc evicted" true (not (Source.virtual_exists "a.thc")) ;
  Alcotest.check Alcotest.bool "evicted thc trust removed" true
    (not (Source.is_thc_trusted "a.thc")) ;
  Alcotest.check Alcotest.bool "newest thc kept" true (Source.virtual_exists "c.thc") ;
  Alcotest.check Alcotest.int "ints differ" 10 (Source.thc_cache_size ()) ;
  Source.clear_virtual () ;
  Source.set_thc_cache_limit 0 ;
  Source.add_virtual_thc "large.thc" (String.make 100 'x') ;
  Alcotest.check Alcotest.bool "unlimited keeps large thc" true (Source.virtual_exists "large.thc") ;
  Alcotest.check Alcotest.int "ints differ" 100 (Source.thc_cache_size ()) ;
  Source.add_virtual_thc "large.thc" "tiny" ;
  Alcotest.check Alcotest.int "ints differ" 4 (Source.thc_cache_size ()) ;
  Source.clear_virtual () ;
  Alcotest.check Alcotest.int "ints differ" 0 (Source.thc_cache_size ())

let test_output_collect () =
  Output.collect_mode () ;
  ignore (Output.drain ()) ;
  Output.msg_printf "one" ;
  Output.msg_printf ~severity:Error "two" ;
  let msgs = Output.drain () in
  Alcotest.check Alcotest.int "ints differ" 2 (List.length msgs) ;
  let texts = system_messages msgs in
  Alcotest.check (Alcotest.list Alcotest.string) "string lists differ" ["one" ; "two"] texts ;
  let severities = List.filter_map begin function
      | `Assoc fields -> begin
          match List.assoc_opt "severity" fields with
          | Some (`String s) -> Some s
          | _ -> None
        end
      | _ -> None
    end msgs in
  Alcotest.check (Alcotest.list Alcotest.string) "string lists differ" ["info" ; "error"] severities ;
  Alcotest.check Alcotest.int "ints differ" 0 (List.length (Output.drain ()))

let test_theorem_state () =
  let (status, msgs) = process_command "Theorem t : true." in
  assert_ok status ;
  let states = messages_of_type "theorem_state" msgs in
  Alcotest.check Alcotest.int "one theorem state" 1 (List.length states) ;
  let fields = List.hd states in
  let state =
    match List.assoc_opt "state" fields with
    | Some (`Assoc fields) -> fields
    | _ -> failwith "missing theorem state"
  in
  let goal =
    match List.assoc_opt "goal" state with
    | Some (`String goal) -> goal
    | _ -> failwith "missing theorem goal"
  in
  Alcotest.check Alcotest.string "initial goal" "true" goal ;
  start_web_session () ;
  let (status, msgs) = process_command "Axiom ax : true." in
  assert_ok status ;
  Alcotest.check Alcotest.int "axiom has no theorem state" 0
    (List.length (messages_of_type "theorem_state" msgs))

let has_kind name =
  Frame.get_kind (D.current_frames ()) name <> None

let test_undo_back_counts () =
  let process_three prefix =
    let names = List.map (fun s -> prefix ^ s) ["a" ; "b" ; "c"] in
    List.iter (fun name ->
        assert_ok (fst (process_command ("Kind " ^ name ^ " type."))))
      names ;
    names
  in
  let check prefix n expected =
    start_web_session () ;
    let names = process_three prefix in
    State.Undo.back n ;
    List.iter2 (fun name present ->
        Alcotest.check Alcotest.bool
          (name ^ (if present then " is missing" else " should be gone"))
          true (has_kind name = present))
      names expected
  in
  check "u1" 1 [true ; true ; false] ;
  check "u2" 2 [true ; false ; false] ;
  check "u3" 3 [false ; false ; false]

let test_axiom_declaration () =
  let (status, msgs) = process_command "Axiom ax : true." in
  assert_ok status ;
  Alcotest.check (Alcotest.list Alcotest.string) "string lists differ" [] (error_messages msgs) ;
  Alcotest.check (Alcotest.list Alcotest.string) "string lists differ" ["ax"] !D.Setup.axioms ;
  Alcotest.check (Alcotest.list Alcotest.string) "string lists differ" [] !D.Setup.unfinished ;
  let (status, msgs) = process_command "Show ax." in
  assert_ok status ;
  assert_contains "Theorem ax" (system_messages msgs)

let test_thmod_virtual_import () =
  Source.add_virtual "Box.thmod" {|
Module Box[T].
  Kind box type.
  Type mk T -> box.
  Type p T -> prop.
End Box.
|} ;
  assert_ok (fst (process_command "Kind nat type.")) ;
  let (import_status, import_msgs) =
    process_command "Import Module B = \"Box\"[nat]."
  in
  if Result.is_error import_status then
    Alcotest.fail (String.concat "\n" (system_messages import_msgs)) ;
  Alcotest.check Alcotest.bool "box thmodc cache" true
    (Source.virtual_exists "Box.thmodc") ;
  Alcotest.check Alcotest.bool "box thmodc trusted" true
    (Source.is_thc_trusted "Box.thmodc") ;
  assert_ok (fst (process_command "Type c B.box.")) ;
  assert_ok (fst (process_command "Type d B.box."))

let test_interactive_thmod () =
  Source.add_virtual "List.thmod" {|
Module List.
  Kind lst type.
  Type lnil lst.
  Type lcons lst -> lst.
End List.
|} ;
  D.Setup.file_kind := `thmod ;
  D.Setup.input := "List.thmod" ;
  assert_ok (fst (process_command "Module List.")) ;
  assert_ok (fst (process_command "Kind lst type.")) ;
  assert_ok (fst (process_command "Type lnil lst.")) ;
  assert_ok (fst (process_command "Type lcons lst -> lst.")) ;
  assert_ok (fst (process_command "End List.")) ;
  Alcotest.check Alcotest.bool "thmod finished" true
    (Frame.get_completed_thmod (D.current_frames ()) <> None)

let test_back_across_proof_boundary () =
  Source.add_virtual "Eq.thmod" {|
Module Eq[T].
  Type eq T -> T -> prop.
  Axiom refl : forall (x:T), eq x x.
End Eq.
|} ;
  Source.add_virtual "EqUse.thmod" {|
Module EqUse.
  Kind nat type.
  Type z nat.
  Define nat_eq : nat -> nat -> prop by
    nat_eq X X.
  Theorem nat_eq_refl : forall (x:nat), nat_eq x x.
  intros. search.
  Import Module E = "Eq"[nat] with eq := nat_eq, refl := nat_eq_refl.
  Theorem t : forall (x:nat), nat_eq x x.
  intros. backchain E.refl.
End EqUse.
|} ;
  D.Setup.file_kind := `thmod ;
  D.Setup.input := "EqUse.thmod" ;
  List.iter (fun command -> assert_ok (fst (process_command command))) [
    "Module EqUse." ;
    "Kind nat type." ;
    "Type z nat." ;
    "Define nat_eq : nat -> nat -> prop by nat_eq X X." ;
    "Theorem nat_eq_refl : forall (x:nat), nat_eq x x." ;
    "intros." ;
    "search." ;
    "Import Module E = \"Eq\"[nat] with \
     eq := nat_eq, refl := nat_eq_refl." ;
    "Theorem t : forall (x:nat), nat_eq x x." ;
    "intros." ;
    "backchain E.refl." ;
  ] ;
  State.Undo.back 1 ;
  let (status, msgs) = process_command "backchain E.refl." in
  if Result.is_error status then
    Alcotest.fail (String.concat "\n" (system_messages msgs))

let test_back_command_across_proof_boundary () =
  List.iter (fun command -> assert_ok (fst (process_command command))) [
    "Theorem t : true." ;
    "search." ;
    "#back." ;
  ] ;
  let (status, msgs) = process_command "search." in
  if Result.is_error status then
    Alcotest.fail (String.concat "\n" (system_messages msgs))

let test_warn_names () =
  let saved = !Prover.strict_names in
  Fun.protect ~finally:(fun () -> Prover.strict_names := saved) begin fun () ->
    assert_ok (fst (process_command "Kind w_i type.")) ;
    assert_ok (fst (process_command "Type w_p w_i -> prop.")) ;

    assert_ok (fst (process_command
      "Theorem w_auto : forall (x y : w_i), \
       w_p x -> w_p y -> w_p x.")) ;
    assert_ok (fst (process_command "intros.")) ;
    let (status, msgs) = process_command "rename x to z." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    let (status, msgs) = process_command "clear H2." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    assert_ok (fst (process_command "search.")) ;

    Prover.strict_names := `warn ;
    assert_ok (fst (process_command
      "Theorem w_warn : forall (x y : w_i), \
       w_p x -> w_p y -> w_p x.")) ;
    assert_ok (fst (process_command "intros.")) ;
    let (status, msgs) = process_command "rename x to z." in
    assert_ok status ;
    assert_not_contains "Warning: variable name x is system-generated"
      (system_messages msgs) ;
    let (status, msgs) = process_command "clear H2." in
    assert_ok status ;
    assert_contains "Warning: hypothesis name H2 is system-generated"
      (system_messages msgs) ;
    assert_ok (fst (process_command "search.")) ;

    assert_ok (fst (process_command
      "Theorem w_user : forall (x y : w_i), \
       w_p x -> w_p y -> w_p x.")) ;
    assert_ok (fst (process_command "intros !U !V Hx Hy.")) ;
    let (status, msgs) = process_command "rename U to Z." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    let (status, msgs) = process_command "clear Hy." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    assert_ok (fst (process_command "search.")) ;

    assert_ok (fst (process_command
      "Theorem w_salted : forall (x y z : w_i), \
       w_p x -> w_p y -> w_p z -> w_p x.")) ;
    assert_ok (fst (process_command "intros H H H.")) ;
    let (status, msgs) = process_command "clear H1." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    let (status, msgs) = process_command "clear H2." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    assert_ok (fst (process_command "search.")) ;

    assert_ok (fst (process_command
      "Theorem w_term : forall (x : w_i), exists (y : w_i), w_p y.")) ;
    assert_ok (fst (process_command "intros.")) ;
    let (status, msgs) = process_command "exists x." in
    assert_ok status ;
    assert_not_contains "Warning: variable name x is system-generated"
      (system_messages msgs) ;
    let (status, msgs) = process_command "abort." in
    if Result.is_error status then
      Alcotest.fail (String.concat "\n" (system_messages msgs)) ;

    assert_ok (fst (process_command
      "Theorem w_term_user : forall (x : w_i), \
       exists (y : w_i), w_p y.")) ;
    assert_ok (fst (process_command "intros !U.")) ;
    let (status, msgs) = process_command "exists U." in
    assert_ok status ;
    assert_not_contains "Warning:" (system_messages msgs) ;
    assert_ok (fst (process_command "abort."))
  end

let test_strict_names () =
  let saved = !Prover.strict_names in
  Fun.protect ~finally:(fun () -> Prover.strict_names := saved)
  begin fun () ->
    assert_ok (fst (process_command "Kind s_i type.")) ;
    assert_ok (fst (process_command "Type s_p s_i -> prop.")) ;
    assert_ok (fst (process_command
      "Theorem s_auto : forall (x y : s_i), \
       s_p x -> s_p y -> s_p x.")) ;
    assert_ok (fst (process_command "intros.")) ;

    Prover.strict_names := `warn ;
    Prover.strict_names := `strict ;
    let (status, msgs) = process_command "clear H2." in
    assert_ok (match status with
        | Error _ -> Ok ()
        | Ok _ -> Error ()) ;
    assert_contains "Error: hypothesis name H2 is system-generated"
      (system_messages msgs) ;
    let (status, msgs) = process_command "rename x to z." in
    assert_ok status ;
    assert_not_contains "system-generated"
      (system_messages msgs) ;

    Prover.strict_names := `warn ;
    let (status, msgs) = process_command "clear H2." in
    assert_ok status ;
    assert_contains "Warning: hypothesis name H2 is system-generated"
      (system_messages msgs) ;
    assert_ok (fst (process_command "search."))
  end

let test_show_module () =
  Source.add_virtual "List.thmod" {|
Module List[T].
  Kind lst type.
  Type lnil lst.
  Axiom head : forall (xs:lst), xs = xs.
End List.
|} ;
  let (status, msgs) = process_command "Show Module \"List\"." in
  assert_ok status ;
  let text = String.concat "\n" (system_messages msgs) in
  assert_contains "Module List[T]." [text] ;
  assert_contains "Kind lst type." [text] ;
  assert_contains "End List." [text] ;
  assert_ok (fst (process_command "Module M.")) ;
  assert_ok (fst (process_command "Kind u type.")) ;
  assert_ok (fst (process_command "Type c u.")) ;
  assert_ok (fst (process_command "End M.")) ;
  let (status, msgs) = process_command "Show Module M." in
  assert_ok status ;
  assert_contains "Module M." (system_messages msgs) ;
  assert_contains "Type c u." (system_messages msgs) ;
  assert_ok (fst (process_command "Import Module I = M.")) ;
  let (status, msgs) = process_command "Show Module I." in
  Alcotest.check Alcotest.bool "Show Module on instance fails" true
    (Result.is_error status) ;
  assert_contains "Unknown module I" (system_messages msgs) ;
  assert_ok (fst (process_command "Theorem t : true.")) ;
  assert_ok (fst (process_command "intros.")) ;
  let (status, msgs) = process_command "Show Module M." in
  assert_ok status ;
  assert_contains "Module M." (system_messages msgs) ;
  assert_ok (fst (process_command "search."))

let proof_end_state msgs =
  match messages_of_type "proof_command" msgs with
  | [fields] -> begin
      match List.assoc_opt "end_state" fields with
      | Some (`Assoc st) -> st
      | _ -> Alcotest.fail "expected end_state object"
    end
  | _ -> Alcotest.fail "expected single proof_command message"

let assert_error status =
  match status with
  | Error _ -> ()
  | Ok () -> Alcotest.fail "expected command failure"

let test_bullets () =
  assert_ok (fst (process_command "Theorem t : true /\\ true.")) ;
  assert_ok (fst (process_command "split.")) ;
  assert_ok (fst (process_command "-")) ;
  let (status, msgs) = process_command "search." in
  assert_ok status ;
  let st = proof_end_state msgs in
  Alcotest.check Alcotest.int "remaining" 1
    (match List.assoc_opt "more" st with
     | Some (`Int n) -> n
     | _ -> Alcotest.fail "expected int more") ;
  let unfocused =
    match List.assoc_opt "unfocused" st with
    | Some (`String s) -> s
    | _ -> Alcotest.fail "expected unfocused string"
  in
  assert_contains
    "Focus next subgoal with bullet - (1 subgoal remaining)." [unfocused] ;
  let (status, msgs) = process_command "search." in
  assert_error status ;
  assert_contains "No focused subgoal" (error_messages msgs) ;
  let (status, msgs) = process_command "+" in
  assert_error status ;
  assert_contains "Wrong bullet +: expected -" (error_messages msgs) ;
  let (status, msgs) = process_command "-" in
  assert_ok status ;
  let st = proof_end_state msgs in
  Alcotest.check Alcotest.bool "focused has no unfocused field" false
    (List.mem_assoc "unfocused" st) ;
  Alcotest.check Alcotest.string "focused goal" "true"
    (match List.assoc_opt "goal" st with
     | Some (`String g) -> g
     | _ -> Alcotest.fail "expected goal string") ;
  assert_ok (fst (process_command "undo.")) ;
  let (status, msgs) = process_command "search." in
  assert_error status ;
  assert_contains "No focused subgoal" (error_messages msgs) ;
  assert_ok (fst (process_command "-")) ;
  let (status, msgs) = process_command "search." in
  assert_ok status ;
  assert_contains "Proof completed" (system_messages msgs)

let test_unexpected_cross_mode_commands () =
  let (status, msgs) = process_command "search." in
  assert_error status ;
  assert_contains
    "Unexpected proof command outside proof (no proof in progress?)"
    (error_messages msgs) ;
  assert_not_contains "Syntax error" (system_messages msgs) ;
  assert_ok (fst (process_command "Theorem t : true /\\ true.")) ;
  assert_ok (fst (process_command "split.")) ;
  let (status, msgs) = process_command "End Foo." in
  assert_error status ;
  assert_contains
    "Unexpected top-level command in proof mode (unfinished proof of t?)"
    (error_messages msgs) ;
  assert_not_contains "Syntax error" (system_messages msgs) ;
  assert_ok (fst (process_command "abort."))

let test_tacticals () =
  assert_ok (fst (process_command "Theorem t1 : true.")) ;
  assert_ok (fst (process_command "try search.")) ;
  assert_ok (fst (process_command "Theorem t2 : true /\\ true.")) ;
  assert_ok (fst (process_command "split ; search.")) ;
  State.Undo.back 1 ;
  let (status, msgs) = process_command "repeat (try split ; search)." in
  if Result.is_error status then
    Alcotest.fail (String.concat "\n" (system_messages msgs))

let test_session_split_commands () =
  let src =
    "% comment with dot.\n\
     Theorem t : true /\\ true.\n\
     /* block comment. */\n\
     split.\n\
     - search.\n\
     + search.\n"
  in
  let chunks = Session.split_commands ~filename:"foo.thm" src in
  let texts = List.map (fun (c : Session.command_chunk) -> c.text) chunks in
  Alcotest.check (Alcotest.list Alcotest.string) "split chunks"
    [ "Theorem t : true /\\ true." ;
      "split." ;
      "-" ;
      "search." ;
      "+" ;
      "search." ]
    texts ;
  let first = List.hd chunks in
  Alcotest.check Alcotest.int "first line" 2 first.start.line

let test_session_try_command_and_back_zero () =
  let init_out = Session.init ~root:"main.thm" ~welcome:false () in
  Alcotest.check Alcotest.bool "init ok" true init_out.ok ;
  Alcotest.check Alcotest.bool "back 0 ok" true (Session.back 0).ok ;
  Alcotest.check Alcotest.bool "thm ok" true
    (Session.process "Theorem t : true /\\ true.").ok ;
  Alcotest.check Alcotest.bool "split ok" true
    (Session.process "split.").ok ;
  let before_display = Session.current_display () in
  let try_ok = Session.try_command "search." in
  Alcotest.check Alcotest.bool "try search ok" true try_ok.ok ;
  Alcotest.check Alcotest.string "state unchanged after ok try"
    before_display (Session.current_display ()) ;
  let try_err = Session.try_command "apply Hmissing." in
  Alcotest.check Alcotest.bool "try bad tactic fails" false try_err.ok ;
  Alcotest.check Alcotest.string "state unchanged after failed try"
    before_display (Session.current_display ())

let test_session_scan_commands () =
  let src =
    "Theorem t : forall A, {A => A} -> true.\n\
     - H1 =>\n\
       search.\n\
     + [H2 | !x H3] =>\n\
       !_ !F H4 =>\n\
       Foo.bar.\n"
  in
  let res = Session.scan_commands src in
  Alcotest.check Alcotest.bool "no scan error" true (res.error = None) ;
  let texts = List.map (fun (c : Session.command_chunk) -> String.trim c.text) res.commands in
  Alcotest.check (Alcotest.list Alcotest.string) "scanned commands"
    [ "Theorem t : forall A, {A => A} -> true." ;
      "-" ;
      "H1 =>" ;
      "search." ;
      "+" ;
      "[H2 | !x H3] =>" ;
      "!_ !F H4 =>" ;
      "Foo.bar." ]
    texts ;
  let res_inc = Session.scan_commands "Theorem t : true.\nsearch" in
  Alcotest.check Alcotest.int "only complete command returned" 1 (List.length res_inc.commands) ;
  Alcotest.check Alcotest.bool "incomplete scan error" true (res_inc.error <> None) ;
  let res_cmt = Session.scan_commands "Theorem t : true. /* outer /* inner */" in
  Alcotest.check Alcotest.int "complete command before unclosed comment" 1 (List.length res_cmt.commands) ;
  Alcotest.check Alcotest.bool "unclosed comment error" true
    (match res_cmt.error with
     | Some e -> e.message = "Unclosed comment"
     | None -> false)

let test_session_process_skip () =
  let init = Session.init ~welcome:false ~root:"skip.thm" () in
  Alcotest.check Alcotest.bool "init ok" true init.ok ;
  let r1 = Session.process_skip "Theorem t1 : true." in
  Alcotest.check Alcotest.bool "admit t1 ok" true r1.ok ;
  Alcotest.check Alcotest.bool "not in proof after admit" false (Session.in_proof ()) ;
  let r2 = Session.process_skip "search." in
  Alcotest.check Alcotest.bool "proof body ignored" true r2.ok ;
  Alcotest.check Alcotest.bool "still not in proof" false (Session.in_proof ()) ;
  let r3 = Session.process "Theorem t2 : true." in
  Alcotest.check Alcotest.bool "t2 starts proof" true r3.ok ;
  Alcotest.check Alcotest.bool "in proof for t2" true (Session.in_proof ()) ;
  let r4 = Session.process "search." in
  Alcotest.check Alcotest.bool "t2 completed" true r4.ok ;
  Alcotest.check Alcotest.bool "proof finished" false (Session.in_proof ())

let test_virtual_case_fallback () =
  Source.add_virtual "Mods/Foo.thm" "contents" ;
  Alcotest.check Alcotest.bool "case-folded exists" true
    (Source.virtual_exists "mods/foo.thm") ;
  Alcotest.check Alcotest.string "case-folded contents" "contents"
    (Source.virtual_contents "mods/foo.thm") ;
  let module Src = (val Source.read "mods/foo.thm") in
  Alcotest.check Alcotest.string "matched key is the stored spelling"
    "Mods/Foo.thm" Src.path ;
  Source.clear_virtual () ;
  Source.add_virtual "Mods/Foo.thm" "one" ;
  Source.add_virtual "mods/foo.thm" "two" ;
  Alcotest.check Alcotest.bool "ambiguous folded match is not guessed"
    false (Source.virtual_exists "MODS/FOO.thm") ;
  Alcotest.check Alcotest.bool "exact match still wins" true
    (Source.virtual_exists "mods/foo.thm")

let test_canonical_keys () =
  let check = Alcotest.(check string) in
  check "dot and duplicate separators" "a/b.thm"
    (Filepath.canonical_key "./a//b.thm") ;
  (* `..` is preserved lexically so symlink-distinct paths do not
     alias; only `realpath`-existing files collapse. *)
  check "dotdot preserved" "a/x/../b.thm"
    (Filepath.canonical_key "a/x/../b.thm") ;
  check "rooted stays rooted" "/a/b.thm"
    (Filepath.canonical_key "/a/b.thm") ;
  if Filepath.windows_fs then
    check "windows separators and case fold" "a/b.thm"
      (Filepath.canonical_key "A\\B.thm") ;
  let st = Frame.mark_imported (D.current_frames ()) "sub/Lib" in
  Alcotest.check Alcotest.bool "imported exact" true
    (Frame.is_imported st "sub/Lib") ;
  Alcotest.check Alcotest.bool "imported dot spelling" true
    (Frame.is_imported st "./sub/Lib") ;
  Alcotest.check Alcotest.bool "imported backslash spelling"
    Filepath.windows_fs (Frame.is_imported st "sub\\Lib")

let test_filename_split_absolute () =
  let check = Alcotest.(check (list string)) in
  check "absolute path components" ["a" ; "b.thm"]
    (Extensions.Filename.split "/a/b.thm") ;
  check "parent components" [".." ; "a.thm"]
    (Extensions.Filename.split "../a.thm") ;
  check "root alone" ["."] (Extensions.Filename.split "/")

let tests = suite "web_core" [
  test_case "virtual_source" (fun () -> with_session test_virtual_source) ;
  test_case "virtual_case_fallback"
    (fun () -> with_session test_virtual_case_fallback) ;
  test_case "canonical_keys" (fun () -> with_session test_canonical_keys) ;
  test_case "filename_split_absolute" test_filename_split_absolute ;
  test_case "thc_cache_bound" (fun () -> with_session test_thc_cache_bound) ;
  test_case "output_collect" (fun () -> with_session test_output_collect) ;
  test_case "theorem_state" (fun () -> with_session test_theorem_state) ;
  test_case "undo_back_counts" (fun () -> with_session test_undo_back_counts) ;
  test_case "axiom_declaration" (fun () -> with_session test_axiom_declaration) ;
  test_case "thmod_virtual_import"
    (fun () -> with_session test_thmod_virtual_import) ;
  test_case "interactive_thmod"
    (fun () -> with_session test_interactive_thmod) ;
  test_case "show_module" (fun () -> with_session test_show_module) ;
  test_case "warn_names" (fun () -> with_session test_warn_names) ;
  test_case "strict_names" (fun () -> with_session test_strict_names) ;
  test_case "bullets" (fun () -> with_session test_bullets) ;
  test_case "unexpected cross-mode commands"
    (fun () -> with_session test_unexpected_cross_mode_commands) ;
  test_case "tacticals" (fun () -> with_session test_tacticals) ;
  test_case "session_split_commands"
    (fun () -> with_session test_session_split_commands) ;
  test_case "session_try_command_and_back_zero"
    (fun () -> with_session test_session_try_command_and_back_zero) ;
  test_case "back_across_proof_boundary"
    (fun () -> with_session test_back_across_proof_boundary) ;
  test_case "back_command_across_proof_boundary"
    (fun () -> with_session test_back_command_across_proof_boundary) ;
  test_case "session_scan_commands"
    (fun () -> with_session test_session_scan_commands) ;
  test_case "session_process_skip"
    (fun () -> with_session test_session_process_skip) ;
]
