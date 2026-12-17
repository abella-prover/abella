(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(* Tests for .thm sources, specifications, imports, and .thc artifacts. *)

open Abella_lib
open Types
open Extensions
open Term
open Typing
open Test_helper

module D = Driver

let processing_state = ref (D.Process_top Frame.initial)

let read_file path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch) begin fun () ->
    really_input_string ch (in_channel_length ch)
  end

let write_file path contents =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) begin fun () ->
    output_string ch contents
  end

let rec remove_tree path =
  if Sys.is_directory path then begin
    Array.iter (fun name -> remove_tree (Filename.concat path name))
      (Sys.readdir path) ;
    Unix.rmdir path
  end else
    Sys.remove path

let with_temp_dir f =
  let dir = Filename.temp_file "abella-thm-test" "" in
  Sys.remove dir ;
  Unix.mkdir dir 0o700 ;
  Fun.protect ~finally:(fun () -> remove_tree dir) (fun () -> f dir)

let start_thm_session () =
  State.reload D.initial_snapshot ;
  processing_state := D.Process_top Frame.initial ;
  State.Undo.set_enabled true ;
  State.Undo.reset () ;
  Accumulate.clear_specification_cache () ;
  Source.clear_virtual () ;
  Source.clear_thc_trust () ;
  D.Setup.compiling := [] ;
  D.Setup.on_import := None ;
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

let with_session f =
  let thc_cache_limit = !Source.thc_cache_limit in
  let saved_processing_state = !processing_state in
  let cleanup () =
    Source.clear_virtual () ;
    Source.clear_thc_trust () ;
    Source.set_thc_cache_limit thc_cache_limit ;
    Accumulate.clear_specification_cache () ;
    processing_state := saved_processing_state
  in
  Fun.protect ~finally:cleanup (fun () ->
    D.Setup.with_saved (fun () ->
      start_thm_session () ;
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

let assert_contains needle haystack =
  (* Paths in messages use the native separator (backslash on
     Windows), so fold separators before matching. *)
  let fold_sep s =
    String.map (fun c -> if c = '\\' then '/' else c) s
  in
  let needle = fold_sep needle in
  let found = List.exists begin fun text ->
      let text = fold_sep text in
      let n = String.length needle and h = String.length text in
      let rec spin i =
        i + n <= h && (String.sub text i n = needle || spin (i + 1))
      in
      spin 0
    end haystack
  in
  Alcotest.check Alcotest.bool
    ("expected message containing " ^ needle) true found

let all_message_strings msgs =
  let rec aux acc = function
    | `String s -> s :: acc
    | `Assoc fields ->
        List.fold_left (fun acc (_, v) -> aux acc v) acc fields
    | `List vs -> List.fold_left aux acc vs
    | _ -> acc
  in
  aux [] (`List msgs)

let assert_error_contains (status, msgs) needle =
  Alcotest.check Alcotest.bool "command failed" true
    (Result.is_error status) ;
  assert_contains needle (all_message_strings msgs)

let read_thc_file path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch) begin fun () ->
    let digest = (Marshal.from_channel ch : string) in
    let version = (Marshal.from_channel ch : string) in
    let sign = (Marshal.from_channel ch : Typing.sign) in
    let clauses = (Marshal.from_channel ch : clause list) in
    let predicates = (Marshal.from_channel ch : string list) in
    let content = (Marshal.from_channel ch : compiled list) in
    ignore digest ; ignore version ;
    (sign, clauses, predicates, content)
  end

let run_thm dir name source =
  let path = Filename.concat dir (name ^ ".thm") in
  write_file path source ;
  State.reload D.initial_snapshot ;
  State.Undo.set_enabled false ;
  D.Setup.compiling := [] ;
  D.Setup.mode := `batch ;
  D.Setup.annotate := false ;
  D.Setup.recurse := false ;
  D.Setup.import_mode := `thc ;
  D.Setup.trust_compiled := false ;
  D.Setup.unfinished := [] ;
  D.Setup.file_kind := `thm ;
  D.Setup.input := path ;
  let module Src = (val Thm.read path) in
  D.Setup.compiled := Some (module Src) ;
  D.Setup.lexbuf := Src.lex true ;
  Output.collect_mode () ;
  ignore (Output.drain ()) ;
  let rec drive state =
    try
      match D.process1 state with
      | Ok state -> drive state
      | Error _ -> drive state
    with
    | D.Setup.AbellaExit 0 -> ()
    | D.Setup.AbellaExit n -> raise (D.Setup.AbellaExit n)
  in
  try
    drive (D.Process_top Frame.initial) ;
    `Ok (read_file Src.thc_path)
  with
  | D.Setup.AbellaExit _ -> `Error (Output.collected_messages ())
  | e -> `Error (Printexc.to_string e)

let native_compile_thm dir name source =
  match run_thm dir name source with
  | `Ok bytes -> bytes
  | `Error msg -> Alcotest.fail msg

let expect_thm_error dir name source needle =
  match run_thm dir name source with
  | `Ok _ -> Alcotest.fail ("expected an error containing " ^ needle)
  | `Error msg ->
      Alcotest.check Alcotest.bool
        ("expected error containing " ^ needle) true
        (let n = String.length needle in
         let rec spin i =
           i + n <= String.length msg &&
           (String.sub msg i n = needle || spin (i + 1))
         in
         spin 0)

let run_thmod dir name source =
  let path = Filename.concat dir (name ^ ".thmod") in
  write_file path source ;
  State.reload D.initial_snapshot ;
  State.Undo.set_enabled false ;
  D.Setup.compiling := [] ;
  D.Setup.mode := `batch ;
  D.Setup.annotate := false ;
  D.Setup.recurse := false ;
  D.Setup.import_mode := `thc ;
  D.Setup.trust_compiled := false ;
  D.Setup.unfinished := [] ;
  D.Setup.file_kind := `thmod ;
  D.Setup.input := path ;
  let module Src = (val Thmod.read path) in
  D.Setup.compiled := Some (module Src) ;
  D.Setup.lexbuf := Src.lex true ;
  Output.collect_mode () ;
  ignore (Output.drain ()) ;
  let rec drive state =
    try
      match D.process1 state with
      | Ok state -> drive state
      | Error _ -> drive state
    with
    | D.Setup.AbellaExit 0 -> ()
    | D.Setup.AbellaExit n -> raise (D.Setup.AbellaExit n)
  in
  try
    drive (D.Process_top Frame.initial) ;
    `Ok (read_file Src.thc_path)
  with
  | D.Setup.AbellaExit _ -> `Error (Output.collected_messages ())
  | e -> `Error (Printexc.to_string e)

let native_compile_thmod dir name source =
  match run_thmod dir name source with
  | `Ok bytes -> bytes
  | `Error msg -> Alcotest.fail msg

let thm_module = {|
Kind tm type.
Type app tm -> tm -> tm.

Define is_app : tm -> prop by
  is_app (app A B).

Theorem mod_ok : forall A B, is_app (app A B).
intros. search.
|}

let spec_sig = {|
sig spec.
kind tm type.
type app tm -> tm -> tm.
type copy tm -> tm -> o.
|}

let spec_mod = {|
module spec.
copy (app N M) (app P Q) :- copy N P, copy M Q.
|}

let test_read_thm_defaults () =
  with_session begin fun () ->
    Source.add_virtual "mods/Foo.thm" "Theorem t : true. intros. search." ;
    let module Src = (val Thm.read "mods/Foo.thm") in
    Alcotest.check Alcotest.string "path" "mods/Foo.thm" Src.path ;
    Alcotest.check Alcotest.string "output path"
      "mods/Foo.out" Src.out_path ;
    Alcotest.check Alcotest.string "artifact path"
      "mods/Foo.thc" Src.thc_path ;
    Alcotest.check Alcotest.bool "is stale" true Src.is_stale ;
    Source.add_virtual "mods/Foo.thc" "artifact" ;
    Source.set_thc_trusted "mods/Foo.thc" true ;
    let module Src = (val Thm.read "mods/Foo.thm") in
    Alcotest.check Alcotest.bool "is stale after trust" false Src.is_stale ;
    Alcotest.check Alcotest.string "artifact contents"
      "artifact" (Src.thc_contents ())
  end

let test_thm_artifact_layout () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      let bytes = native_compile_thm dir "layout" {|
Kind u type.
Type c u.
Type p u -> prop.
Define d : u -> prop by d X.
Theorem t : forall (x:u), d x.
intros. search.
Axiom ax : forall (x:u), d x.
|} in
      ignore bytes ;
      let (sign, clauses, predicates, content) =
        read_thc_file (Filename.concat dir "layout.thc") in
      Alcotest.check Alcotest.bool "no specification kinds" true
        (Itab.is_empty (fst sign)) ;
      Alcotest.check Alcotest.bool "no specification constants" true
        (Itab.is_empty (snd sign)) ;
      Alcotest.check Alcotest.bool "no specification clauses" true
        (clauses = []) ;
      Alcotest.check Alcotest.bool "predicate recorded" true
        (List.mem "p" predicates) ;
      Alcotest.check Alcotest.bool "defined constant is not a predicate" true
        (not (List.mem "d" predicates)) ;
      Alcotest.check Alcotest.bool "non-prop constant is not a predicate" true
        (not (List.mem "c" predicates)) ;
      let has pred = List.exists pred content in
      Alcotest.check Alcotest.bool "kind declaration" true
        (has (function CKind (["u"], _) -> true | _ -> false)) ;
      Alcotest.check Alcotest.bool "type declaration" true
        (has (function CType (["c"], _, _) -> true | _ -> false)) ;
      Alcotest.check Alcotest.bool "definition" true
        (has (function CDefine (_, _, [("d", _)], _) -> true | _ -> false)) ;
      Alcotest.check Alcotest.bool "finished theorem" true
        (has (function
             | CTheorem ("t", [], _, Finished) -> true
             | _ -> false)) ;
      Alcotest.check Alcotest.bool "axiom tag" true
        (has (function
             | CTheorem ("ax", [], _, Axiomatic) -> true
             | _ -> false))
    end
  end

let test_specification_state () =
  with_session begin fun () ->
    Source.add_virtual "spec.sig" spec_sig ;
    Source.add_virtual "spec.mod" spec_mod ;
    let (status, _) = process_command "Specification \"spec\"." in
    assert_ok status ;
    let sp = Option.get (Frame.get_spec (D.current_frames ())) in
    Alcotest.check Alcotest.bool "specification consumed" false
      sp.can_read ;
    Alcotest.check Alcotest.bool "specification kind recorded" true
      (Term.Itab.mem "tm" (fst sp.spec_sign)) ;
    Alcotest.check Alcotest.bool "specification clauses recorded" true
      (sp.spec_clauses <> []) ;
    let (status, msgs) = process_command "Specification \"spec\"." in
    Alcotest.check Alcotest.bool "second specification fails" true
      (Result.is_error status) ;
    assert_contains "Specification can only be read"
      (system_messages msgs)
  end

let test_specification_artifact () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      write_file (Filename.concat dir "spec.sig") spec_sig ;
      write_file (Filename.concat dir "spec.mod") spec_mod ;
      ignore (native_compile_thm dir "withspec" {|
Specification "spec".
Theorem t : true.
intros. search.
|}) ;
      let (sign, clauses, _, content) =
        read_thc_file (Filename.concat dir "withspec.thc") in
      Alcotest.check Alcotest.bool "specification kind in artifact" true
        (Term.Itab.mem "tm" (fst sign)) ;
      Alcotest.check Alcotest.bool "specification clauses in artifact" true
        (clauses <> []) ;
      Alcotest.check Alcotest.bool "theorem after specification" true
        (List.exists (function
             | CTheorem ("t", [], _, Finished) -> true
             | _ -> false) content)
    end
  end

let test_specification_keyword_warning () =
  with_session begin fun () ->
    Source.add_virtual "kw.sig" {|
sig kw.
kind local type.
|} ;
    Source.add_virtual "kw.mod" "module kw.\n" ;
    let (status, msgs) = process_command "Specification \"kw\"." in
    assert_ok status ;
    assert_contains "keywords in Teyjus: local" (system_messages msgs)
  end

let test_source_import_cache () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "mod.thm" thm_module ;
    let hits = ref [] in
    D.Setup.on_import := Some (fun name -> hits := name :: !hits) ;
    let (status, msgs) = process_command "Import \"mod\"." in
    assert_ok status ;
    Alcotest.check Alcotest.bool "generated thc exists" true
      (Source.virtual_exists "mod.thc") ;
    Alcotest.check Alcotest.bool "generated thc trusted" true
      (Source.is_thc_trusted "mod.thc") ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "string lists differ" ["mod"] !hits ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "string lists differ" [] (error_messages msgs) ;

    (* Rewind over the import; the generated .thc stays in the virtual FS. *)
    assert_ok (try State.Undo.back 1 ; Ok () with Failure _ -> Error ()) ;
    hits := [] ;
    let (status, _) = process_command "Import \"mod\"." in
    assert_ok status ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "string lists differ" [] !hits ;

    let (status, _) = process_command
        "Theorem root_ok : forall A B, is_app (app A B)." in
    assert_ok status ;
    assert_ok (fst (process_command "intros.")) ;
    let (status, msgs) = process_command "search." in
    assert_ok status ;
    assert_contains "Proof completed" (system_messages msgs) ;

    let (status, msgs) = process_command "Import \"nope\"." in
    Alcotest.check Alcotest.bool "missing import fails" true
      (Result.is_error status) ;
    assert_contains "Opening: ./nope.thm" (system_messages msgs)
  end

let test_import_source_mode () =
  with_session begin fun () ->
    Source.add_virtual "mod.thm" thm_module ;
    Source.add_virtual "mod.thc" "not a real artifact" ;
    Source.set_thc_trusted "mod.thc" true ;
    D.Setup.import_mode := `source ;
    let (status, _) = process_command "Import \"mod\"." in
    assert_ok status ;
    let generated = Source.virtual_contents "mod.thc" in
    Alcotest.check Alcotest.bool "compiled from source" true
      (generated <> "not a real artifact") ;
    Alcotest.check Alcotest.bool "generated thc trusted" true
      (Source.is_thc_trusted "mod.thc")
  end

let test_import_failure_omits_completed_proofs () =
  with_session begin fun () ->
    Source.add_virtual "badlater.thm" {|
Kind tm type.
Type app tm -> tm -> tm.
Define is_app : tm -> prop by
  is_app (app A B).
Theorem mod_ok : forall A B, is_app (app A B).
intros. search.
Theorem mod_bad : forall A, is_app (app A A).
intros. apply nosuchlemma.
|} ;
    D.Setup.import_mode := `source ;
    let (status, msgs) = process_command "Import \"badlater\"." in
    Alcotest.check Alcotest.bool "bad import fails" true
      (Result.is_error status) ;
    assert_contains "nosuchlemma" (error_messages msgs) ;
    Alcotest.check Alcotest.bool "no completed proof in import error"
      false
      (List.exists (fun text ->
         let n = String.length "Proof completed" in
         let h = String.length text in
         let rec spin i =
           i + n <= h &&
           (String.sub text i n = "Proof completed" || spin (i + 1))
         in
         spin 0)
        (error_messages msgs))
  end

let test_input_path_relative_imports () =
  with_session begin fun () ->
    Source.add_virtual "nested/main.thm" "" ;
    Source.add_virtual "nested/mod.thm" thm_module ;
    D.Setup.input := "nested/main.thm" ;
    let module Src = (val Thm.read "nested/main.thm") in
    Alcotest.check Alcotest.string "input path"
      "nested/main.thm" Src.path ;
    Filepath.set_load_path ~wrt:!D.Setup.input "lib" ;
    Alcotest.check Alcotest.string "load path"
      "nested/lib" (Filepath.forward_slashes !Filepath.load_path) ;
    let (status, _) = process_command "Import \"mod\"." in
    assert_ok status ;
    Alcotest.check Alcotest.bool "nested thc" true
      (Source.virtual_exists "nested/mod.thc")
  end

let test_specification_accum_sibling () =
  with_session begin fun () ->
    Source.add_virtual "lib/base.sig" {|
sig base.
kind tm type.
type c tm.
|} ;
    Source.add_virtual "lib/base.mod" "module base.\n" ;
    Source.add_virtual "lib/main.sig" {|
sig main.
accum_sig base.
type d tm -> o.
|} ;
    Source.add_virtual "lib/main.mod" {|
module main.
accumulate base.
d c.
|} ;
    D.Setup.input := "lib/main.thm" ;
    let (status, msgs) = process_command "Specification \"main\"." in
    assert_ok status ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "string lists differ" [] (error_messages msgs) ;
    let sp = Option.get (Frame.get_spec (D.current_frames ())) in
    Alcotest.check Alcotest.bool "accumulated constant" true
      (Term.Itab.mem "c" (snd sp.spec_sign)) ;
    Alcotest.check Alcotest.bool "accumulated clause" true
      (sp.spec_clauses <> [])
  end

let test_ctype_stores_typarams () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Type decl_local A -> B -> prop.")) ;
    match (Thm.extract_artifact (D.current_frames ())).content with
    | [CType(["decl_local"], typarams, _)] ->
        Alcotest.check (Alcotest.list Alcotest.string)
          "type parameters differ" ["A" ; "B"] typarams
    | _ -> Alcotest.fail "expected a CType declaration"
  end

let test_decl_pred_replay_preserves_typarams () =
  with_session begin fun () ->
    let a = tybase (Tygenvar "A") in
    let b = tybase (Tygenvar "B") in
    let pred_ty = tyarrow [a; b] propty in
    let const_ty = tyarrow [a] b in
    let repl = Thm.Replacement.make Frame.initial [] in
    let frames =
      Thm.process_decls ~import:(fun st _ _ -> st)
        ~repl ~modname:"test" Frame.initial [
        CType(["decl_pred"], ["A"], pred_ty) ;
        CType(["decl_const"], ["A"], const_ty) ;
      ]
    in
    let check_scheme name expected ty =
      match Frame.get_const frames name with
      | Some {pty = {vars = typarams ; ty = scheme_ty} ; _} ->
          Alcotest.check (Alcotest.list Alcotest.string)
            (name ^ " type parameters") expected typarams ;
          Alcotest.check ty_testable (name ^ " type") ty scheme_ty
      | None ->
          Alcotest.fail ("missing declaration " ^ name)
    in
    check_scheme "decl_pred" ["A"] pred_ty ;
    check_scheme "decl_const" ["A"] const_ty
  end

let test_values_match_native () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      ignore (native_compile_thm dir "mod" thm_module) ;
      start_thm_session () ;
      Source.add_virtual "main.thm" "" ;
      Source.add_virtual "mod.thm" thm_module ;
      let (status, _) = process_command "Import \"mod\"." in
      assert_ok status ;
      let generated_path = Filename.concat dir "generated.thc" in
      write_file generated_path (Source.virtual_contents "mod.thc") ;
      let (ns, nc, np, nt) =
        read_thc_file (Filename.concat dir "mod.thc") in
      let (ws, wc, wp, wt) = read_thc_file generated_path in
      Alcotest.check Alcotest.bool "spec sign differs" true (ns = ws) ;
      Alcotest.check Alcotest.bool "spec clauses differ" true (nc = wc) ;
      Alcotest.check Alcotest.bool "predicates differ" true (np = wp) ;
      Alcotest.check Alcotest.bool "compiled content differs" true (nt = wt)
    end
  end

let test_virtual_native_thc () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      let native = native_compile_thm dir "mod" thm_module in
      start_thm_session () ;
      Source.add_virtual "main.thm" "" ;
      Source.add_virtual "mod.thm" thm_module ;
      Source.add_virtual "mod.thc" native ;
      Source.set_thc_trusted "mod.thc" true ;
      let hits = ref [] in
      D.Setup.on_import := Some (fun name -> hits := name :: !hits) ;
      let (status, _) = process_command "Import \"mod\"." in
      assert_ok status ;
      Alcotest.check (Alcotest.list Alcotest.string)
        "string lists differ" [] !hits ;
      let (status, _) = process_command
          "Theorem root_ok : forall A B, is_app (app A B)." in
      assert_ok status ;
      assert_ok (fst (process_command "intros.")) ;
      let (status, msgs) = process_command "search." in
      assert_ok status ;
      assert_contains "Proof completed" (system_messages msgs)
    end
  end

let test_nested_imports () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "inner.thm" {|
Kind tm type.
Type app tm -> tm -> tm.
Define is_inner : tm -> prop by is_inner (app A B).
|} ;
    Source.add_virtual "outer.thm" {|
Import "inner".
Theorem outer_ok : forall A B, is_inner (app A B).
intros. search.
|} ;
    let hits = ref [] in
    D.Setup.on_import := Some (fun name -> hits := name :: !hits) ;
    assert_ok (fst (process_command "Import \"outer\".")) ;
    Alcotest.check Alcotest.bool "inner thc" true
      (Source.is_thc_trusted "inner.thc") ;
    Alcotest.check Alcotest.bool "outer thc" true
      (Source.is_thc_trusted "outer.thc") ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "string lists differ" ["inner" ; "outer"] !hits
  end

let test_import_with_capture_avoidance () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "withmod.thm" {|
Kind nat type.
Type p nat -> prop.
Axiom foo : forall q, p q.
|} ;
    assert_ok (fst (process_command "Kind nat type.")) ;
    assert_ok (fst (process_command "Type p, q nat -> prop.")) ;
    let (status, _) = process_command
        "Import \"withmod\" with p := q." in
    assert_ok status ;
    let (_, thm, _) = Option.get (Frame.get_lemma (D.current_frames ()) "foo") in
    Alcotest.check Alcotest.string "imported theorem captured"
      "forall q1, q q1" (Metaterm.metaterm_to_string thm)
  end

let test_error_locations_use_input_path () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      let path = Filename.concat dir "Location.thm" in
      expect_thm_error dir "Location" {|
Kind u type.
Type c u.
Theorem bad : true.
nonsense.
|} path
    end
  end

let test_import_allows_shared_replacements () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "dup.thm" {|
Type p, q prop.
Axiom foo : p -> q -> p.
|} ;
    assert_ok (fst (process_command "Type r prop.")) ;
    assert_ok (fst
      (process_command "Import \"dup\" with p := r, q := r.")) ;
    let (_, thm, _) = Option.get (Frame.get_lemma (D.current_frames ()) "foo") in
    Alcotest.check Alcotest.string "shared replacements merge"
      "r -> r -> r" (Metaterm.metaterm_to_string thm)
  end

let test_import_rejects_duplicate_replacements () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "dupfrom.thm" "Type p prop." ;
    assert_ok (fst (process_command "Type q, r prop.")) ;
    let (status, msgs) =
      process_command "Import \"dupfrom\" with p := q, p := r." in
    Alcotest.check Alcotest.bool "duplicate replacements fail" true
      (Result.is_error status) ;
    assert_contains "Duplicate replacement" (system_messages msgs)
  end

let test_import_replacements_are_simultaneous () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "swap.thm" "Type p, q prop." ;
    assert_ok (fst (process_command "Type p, q prop.")) ;
    let (status, msgs) =
      process_command "Import \"swap\" with p := q, q := p." in
    assert_ok status ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "string lists differ" [] (error_messages msgs)
  end

let test_split_propagates_tags () =
  with_session begin fun () ->
    Source.add_virtual "skipmod.thm" {|
Theorem imported_skip : true /\ true.
skip.
|} ;
    let check_tag expected name =
      let (_, _, tag) = Option.get (Frame.get_lemma (D.current_frames ()) name) in
      Alcotest.check Alcotest.bool (name ^ " tag differs") true
        (tag = expected)
    in
    let check_names message expected names =
      Alcotest.check (Alcotest.list Alcotest.string) message
        (List.sort compare expected) (List.sort compare names)
    in
    assert_ok (fst (process_command "Axiom ax : true /\\ true.")) ;
    assert_ok (fst (process_command "Split ax as ax1, ax2.")) ;
    List.iter (check_tag Axiomatic) ["ax" ; "ax1" ; "ax2"] ;
    check_names "axioms differ" ["ax"] !D.Setup.axioms ;
    assert_ok (fst (process_command "Theorem skipped : true /\\ true.")) ;
    assert_ok (fst (process_command "skip.")) ;
    assert_ok (fst (process_command "Split skipped as sk1, sk2.")) ;
    List.iter (check_tag Unfinished) ["skipped" ; "sk1" ; "sk2"] ;
    check_names "unfinished differ" ["skipped" ; "sk1" ; "sk2"]
      !D.Setup.unfinished ;
    assert_ok (fst (process_command "Import \"skipmod\".")) ;
    assert_ok (fst (process_command "Split imported_skip as is1, is2.")) ;
    List.iter (check_tag Unfinished)
      ["imported_skip" ; "is1" ; "is2"] ;
    check_names "imported unfinished reported" ["skipped" ; "sk1" ; "sk2"]
      !D.Setup.unfinished ;
    assert_ok (fst (process_command "Theorem done : true /\\ true.")) ;
    assert_ok (fst (process_command "split.")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "Split done as done1, done2.")) ;
    List.iter (check_tag Finished) ["done" ; "done1" ; "done2"] ;
    check_names "unfinished changed" ["skipped" ; "sk1" ; "sk2"]
      !D.Setup.unfinished ;
    check_names "axioms changed" ["ax"] !D.Setup.axioms
  end

let test_import_cycle () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "a.thm" "Import \"b\"." ;
    Source.add_virtual "b.thm" "Import \"a\"." ;
    let (status, msgs) = process_command "Import \"a\"." in
    Alcotest.check Alcotest.bool "cycle fails" true
      (Result.is_error status) ;
    assert_contains "Cyclic import" (system_messages msgs)
  end

let test_module_already_imported () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Module X.")) ;
    assert_ok (fst (process_command "Kind u type.")) ;
    assert_ok (fst (process_command "End X.")) ;
    assert_ok (fst (process_command "Import Module M = X.")) ;
    let (status, msgs) = process_command "Module M." in
    Alcotest.check Alcotest.bool "conflicting module fails" true
      (Result.is_error status) ;
    assert_contains "Module name M is already imported"
      (system_messages msgs)
  end

let test_inline_module () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Module M.")) ;
    assert_ok (fst (process_command "Kind u type.")) ;
    assert_ok (fst (process_command "Type c u.")) ;
    assert_ok (fst (process_command "Define p : u -> prop by p X.")) ;
    assert_ok (fst (process_command "End M.")) ;
    assert_ok (fst (process_command "Import Module I = M.")) ;
    assert_ok (fst (process_command "Type d I.u.")) ;
    assert_ok (fst (process_command "Theorem t : I.p d.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "search.")) ;
    ignore (Frame.get_lemma (D.current_frames ()) "t")
  end

let test_inline_thm_modules () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      ignore (native_compile_thm dir "OnlyModule" {|
Module M.
  Kind u type.
  Type c u.
End M.
|}) ;
      let (_, _, _, content) =
        read_thc_file (Filename.concat dir "OnlyModule.thc") in
      Alcotest.check Alcotest.int "module definitions are not persisted"
        0 (List.length content) ;
      ignore (native_compile_thm dir "UseModule" {|
Module M.
  Kind u type.
  Type c u.
  Define p : u -> prop by
    p X.
End M.
Import Module I = M.
Type d I.u.
Theorem t : I.p d.
intros. search.
|}) ;
      let (_, _, _, content) =
        read_thc_file (Filename.concat dir "UseModule.thc") in
      let has_kind =
        List.exists (function CKind (["I.u"], _) -> true | _ -> false)
          content
      in
      let has_type =
        List.exists (function CType (["d"], _, _) -> true | _ -> false)
          content
      in
      let has_thm =
        List.exists (function
            | CTheorem ("t", [], _, Finished) -> true
            | _ -> false) content
      in
      Alcotest.check Alcotest.bool "imported internal kind" true has_kind ;
      Alcotest.check Alcotest.bool "declaration over imported kind" true
        has_type ;
      Alcotest.check Alcotest.bool "theorem over imported definition" true
        has_thm ;
      ignore (native_compile_thm dir "NestedInline" {|
Module Outer.
  Module Inner.
    Kind u type.
    Type c u.
    Define p : u -> prop by
      p X.
  End Inner.
  Import Module I = Inner.
  Type d I.u.
  Theorem t : I.p d.
  intros. search.
End Outer.
Import Module O = Outer.
Type e O.I.u.
Theorem u : O.I.p e.
intros. search.
|}) ;
      let (_, _, _, content) =
        read_thc_file (Filename.concat dir "NestedInline.thc") in
      let has_nested_kind =
        List.exists (function CKind (["O.I.u"], _) -> true | _ -> false)
          content
      in
      let has_nested_type =
        List.exists (function CType (["e"], _, _) -> true | _ -> false)
          content
      in
      Alcotest.check Alcotest.bool "nested internal kind" true
        has_nested_kind ;
      Alcotest.check Alcotest.bool "use of nested internal kind" true
        has_nested_type ;
      ignore (native_compile_thm dir "SeqInline" {|
Module SeqInline.
  Theorem t : forall (x:o), { x |- x }.
  intros. search.
End SeqInline.
|})
    end
  end

let test_inline_thm_errors () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      expect_thm_error dir "BadImport" {|
Module BadImport.
  Kind u type.
  Type c u.
  Import "x".
End BadImport.
|} "A module may not use ordinary Import" ;
      expect_thm_error dir "BadSpec" {|
Module BadSpec.
  Specification "x".
End BadSpec.
|} "Specification is not allowed in a module" ;
      expect_thm_error dir "BadClose" {|
Module BadClose.
  Kind u type.
  Close u.
End BadClose.
|} "Close is not allowed in a module" ;
      expect_thm_error dir "BadSuspend" {|
Module BadSuspend.
  Suspend p X.
End BadSuspend.
|} "Suspend is not allowed in a module" ;
      expect_thm_error dir "BadQuit" {|
Module BadQuit.
  Quit.
End BadQuit.
|} "Quit is not allowed in a module" ;
      expect_thm_error dir "DuplicateModule" {|
Module DuplicateModule.
End DuplicateModule.
Module DuplicateModule.
End DuplicateModule.
|} "already declared" ;
      expect_thm_error dir "BadEnd" {|
Module BadEnd.
End OtherEnd.
|} "does not match Module"
    end
  end

let test_import_thm_flattening () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      ignore (native_compile_thmod dir "Box4" {|
Module Box4[T].
  Type p T -> prop.
End Box4.
|}) ;
      begin match run_thm dir "b" {|
Kind w type.
Type cw w.
Import Module B = "Box4"[w].
Theorem bt : B.p cw -> B.p cw.
intros. search.
|} with
      | `Ok _ -> ()
      | `Error msg -> Alcotest.fail msg
      end ;
      begin match run_thm dir "c" {|
Import "b".
Theorem ct : B.p cw -> B.p cw.
intros. search.
|} with
      | `Ok _ -> ()
      | `Error msg -> Alcotest.fail msg
      end
    end
  end

let test_issue142_generic_case () =
  with_session begin fun () ->
    List.iter (fun cmd -> assert_ok (fst (process_command cmd))) [
      "Kind pair type -> type -> type." ;
      "Define map : (A -> B) -> prop by map F." ;
      "Theorem map_destr_cons [A,B]: \
       forall (F: (pair A B) -> A), map F -> false." ;
      "induction on 1." ;
      "intros." ;
      "case H1." ;
    ]
  end

let focused_sequent () =
  match (Option.get (D.current_proof ())).Prover.focused with
  | Some sq -> Prover.activate_sequent sq
  | None -> Alcotest.fail "expected a focused subgoal"

let pending_count () =
  List.length (Option.get (D.current_proof ())).Prover.pending

let focused_exists () =
  match D.current_proof () with
  | Some st -> Option.is_some st.Prover.focused
  | None -> false

let assert_proof_done () =
  match !processing_state with
  | D.Process_top _ -> ()
  | D.Process_proof _ -> Alcotest.fail "expected proof to be completed"

let assert_in_proof () =
  match !processing_state with
  | D.Process_proof _ -> ()
  | D.Process_top _ -> Alcotest.fail "expected to still be in proof"

let assert_command_error cmd =
  match fst (process_command cmd) with
  | Error _ -> ()
  | Ok () -> Alcotest.failf "%S unexpectedly succeeded" cmd

let test_try_tactical () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Theorem t1 : true.")) ;
    assert_ok (fst (process_command "try search.")) ;
    assert_proof_done () ;

    assert_ok (fst (process_command "Theorem t2 : true -> false.")) ;
    assert_ok (fst (process_command "try search.")) ;
    assert_in_proof () ;
    Alcotest.check Alcotest.string "goal preserved on try failure"
      "true -> false" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_ok (fst (process_command "abort.")) ;
    assert_proof_done () ;

    assert_ok
      (fst (process_command "Theorem t3 : true /\\ (true -> false).")) ;
    assert_ok (fst (process_command "try (split ; search).")) ;
    assert_in_proof () ;
    Alcotest.check Alcotest.string "compound try rolls back split"
      "true /\\ (true -> false)"
      (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    Alcotest.check Alcotest.int "compound try leaves 0 extra subgoals"
      0 (pending_count ()) ;
    assert_ok (fst (process_command "abort.")) ;
    assert_proof_done () ;

    assert_ok (fst (process_command "Kind k type.")) ;
    assert_ok (fst (process_command "Type a k.")) ;
    assert_ok (fst (process_command "Define r : k -> prop by r a.")) ;
    assert_ok
      (fst (process_command
              "Theorem t4 : (exists (X:k), r X) -> true.")) ;
    assert_ok (fst (process_command "intros H10.")) ;
    assert_ok (fst (process_command "try [!Z H] : case H10.")) ;
    Alcotest.check Alcotest.bool "variable hint applied" true
      (List.mem_assoc "Z" (focused_sequent ()).Prover.vars) ;
    Alcotest.check Alcotest.bool "hypothesis hint applied" true
      (List.exists (fun (h : Prover.hyp) -> h.id = "H")
         (focused_sequent ()).Prover.hyps) ;
    assert_ok (fst (process_command "try search.")) ;
    assert_proof_done ()
  end

let test_semicolon_tactical () =
  with_session begin fun () ->
    assert_ok
      (fst (process_command
              "Theorem s1 : (true -> true) /\\ (true -> true).")) ;
    assert_ok (fst (process_command "split ; intros ; search.")) ;
    assert_proof_done () ;

    assert_ok
      (fst (process_command
              "Theorem s2 : true /\\ (true /\\ false).")) ;
    assert_ok
      (fst (process_command "split ; try split ; try search.")) ;
    assert_in_proof () ;
    Alcotest.check Alcotest.string "only unsolvable leaf remains"
      "false" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    Alcotest.check Alcotest.int "no other subgoals remain"
      0 (pending_count ()) ;
    assert_ok (fst (process_command "#back.")) ;
    Alcotest.check Alcotest.string "#back restores goal before tactical"
      "true /\\ (true /\\ false)"
      (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_command_error "split ; search." ;
    Alcotest.check Alcotest.string "failed semicolon rolls back"
      "true /\\ (true /\\ false)"
      (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    Alcotest.check Alcotest.int "failed semicolon leaves 0 subgoals"
      0 (pending_count ()) ;
    assert_ok (fst (process_command "abort.")) ;

    assert_ok
      (fst (process_command
              "Theorem b1 : (true -> (true /\\ true)) /\\ true.")) ;
    assert_ok (fst (process_command "split.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "intros ; split ; search.")) ;
    Alcotest.check Alcotest.bool "bullet branch unfocused after tactical"
      false (focused_exists ()) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done () ;

    assert_ok (fst (process_command "Kind ty1 type.")) ;
    assert_ok (fst (process_command "Kind ty2 type.")) ;
    assert_ok
      (fst (process_command "Define eqp : A -> A -> prop by eqp X X.")) ;
    assert_ok
      (fst (process_command
              "Theorem poly : (forall (x:ty1), x = x -> eqp x x) /\\ \
               (forall (x:ty2), x = x -> eqp x x).")) ;
    assert_ok
      (fst (process_command "split ; intros ; assert (eqp x x) ; search.")) ;
    assert_proof_done ()
  end

let test_subgoal_spec_semicolon () =
  with_session begin fun () ->
    List.iter (fun cmd -> assert_ok (fst (process_command cmd))) [
      "Kind i type." ;
      "Type a, b i." ;
      "Type f i -> i." ;
      "Define p : i -> prop by p a ; p (f X) := p X /\\ p X." ;
      "Define q : i -> prop by q (f X)." ;
      "Theorem t : forall X, p X -> q X -> true." ;
      "intros Hx Hy." ;
      "case Hx ; case Hy." ;
    ] ;
    assert_ok (fst (process_command "Hp Hdbl =>")) ;
    let sq = focused_sequent () in
    Alcotest.check Alcotest.bool "Hp present" true
      (Prover.is_hyp sq "Hp") ;
    Alcotest.check Alcotest.bool "Hdbl present" true
      (Prover.is_hyp sq "Hdbl") ;
    Alcotest.check Alcotest.bool "old H1 gone" false
      (Prover.is_hyp sq "H1") ;
    let is_user_named name =
      List.exists
        (fun (h : Prover.hyp) -> h.id = name && h.user_named)
        sq.hyps
    in
    Alcotest.check Alcotest.bool "Hp user-named" true
      (is_user_named "Hp") ;
    Alcotest.check Alcotest.bool "Hdbl user-named" true
      (is_user_named "Hdbl") ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done () ;

    List.iter (fun cmd -> assert_ok (fst (process_command cmd))) [
      "Theorem t2 : forall X, p X -> q X -> true." ;
      "intros Hx Hy." ;
      "case Hx ; case Hy." ;
    ] ;
    assert_ok (fst (process_command "!Y Hp Hdbl =>")) ;
    let sq = focused_sequent () in
    Alcotest.check Alcotest.bool "Y renamed from first branch" true
      (List.mem_assoc "Y" sq.vars) ;
    Alcotest.check Alcotest.bool "old X1 gone" false
      (List.mem_assoc "X1" sq.vars) ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done ()
  end

let test_repeat_tactical () =
  with_session begin fun () ->
    assert_ok
      (fst (process_command
              "Theorem r1 : true -> (true /\\ (true -> (true /\\ true))).")) ;
    assert_ok (fst (process_command "repeat (intros ; try split).")) ;
    Alcotest.check Alcotest.int "three subgoals produced"
      3 (1 + pending_count ()) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done () ;

    assert_ok
      (fst (process_command
              "Theorem r2 : (true /\\ true) /\\ (true -> (true /\\ false)).")) ;
    assert_ok
      (fst (process_command "repeat (intros ; try split ; try search).")) ;
    assert_in_proof () ;
    Alcotest.check Alcotest.string "repeat solves provable leaves"
      "false" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    Alcotest.check Alcotest.int "one subgoal left"
      0 (pending_count ()) ;
    assert_ok (fst (process_command "abort.")) ;

    assert_ok
      (fst (process_command
              "Theorem r3 : false \\/ (false \\/ (false \\/ true)).")) ;
    assert_ok (fst (process_command "repeat 2 right.")) ;
    Alcotest.check Alcotest.string "repeat 2 stops after two iterations"
      "false \\/ true" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_ok (fst (process_command "right ; search.")) ;
    assert_proof_done () ;

    assert_ok
      (fst (process_command
              "Theorem r3b : \
               true -> (true /\\ (true -> (true /\\ (true -> true)))).")) ;
    assert_ok (fst (process_command "repeat 2 (intros ; split).")) ;
    Alcotest.check Alcotest.int "repeat 2 branches stops at depth 2"
      3 (1 + pending_count ()) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "search.")) ;
    Alcotest.check Alcotest.string "third subgoal unexpanded after repeat 2"
      "true -> true" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done () ;

    assert_ok (fst (process_command "Theorem r4 : true /\\ true.")) ;
    assert_ok (fst (process_command "repeat 0 split.")) ;
    Alcotest.check Alcotest.int "repeat 0 is a no-op"
      1 (1 + pending_count ()) ;
    assert_ok (fst (process_command "split ; search.")) ;
    assert_proof_done () ;

    assert_ok (fst (process_command "Theorem r5 : true \\/ false.")) ;
    assert_ok (fst (process_command "repeat left.")) ;
    Alcotest.check Alcotest.string "repeat left stops after progress"
      "true" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done () ;

    assert_ok (fst (process_command "Kind ik type.")) ;
    assert_ok
      (fst (process_command "Theorem r6 : forall (X:ik), X = X -> X = X.")) ;
    assert_ok (fst (process_command "repeat intros.")) ;
    Alcotest.check Alcotest.string "repeat intros stops after progress"
      "X = X" (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_ok (fst (process_command "search.")) ;
    assert_proof_done ()
  end

let test_issue181_then_normalizes_subgoals () =
  with_session begin fun () ->
    Source.add_virtual "repro181.sig"
      "sig repro181.\nkind i type.\ntype p o.\ntype q i -> o.\n" ;
    Source.add_virtual "repro181.mod"
      "module repro181.\np :- pi x\\ q x.\n" ;
    assert_ok (fst (process_command "Specification \"repro181\".")) ;
    assert_ok
      (fst (process_command "Theorem t181 : {p} -> {pi x\\ q x}.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "case H1 ; search.")) ;
    assert_proof_done () ;

    assert_ok
      (fst (process_command "Theorem t181_rep : {p} -> {pi x\\ q x}.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "repeat (case H1 || search).")) ;
    assert_proof_done ()
  end

let test_issue182_tactical_preserves_bind_states () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Kind tm type.")) ;
    assert_ok (fst (process_command "Type a, b tm.")) ;
    assert_ok
      (fst (process_command
              "Define p : tm -> prop by p a ; p b.")) ;

    assert_ok
      (fst (process_command "Theorem t182_then : forall X, p X -> X = b.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "case H1 ; try (case H1).")) ;
    Alcotest.check Alcotest.int "two subgoals remain"
      2 (1 + pending_count ()) ;
    Alcotest.check Alcotest.string "first subgoal keeps X = a"
      "a = b"
      (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_command_error "search." ;
    assert_ok (fst (process_command "abort.")) ;

    assert_ok
      (fst (process_command "Theorem t182_rep : forall X, p X -> X = b.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "repeat (case H1).")) ;
    Alcotest.check Alcotest.int "repeat keeps two subgoals"
      2 (1 + pending_count ()) ;
    Alcotest.check Alcotest.string "repeat first subgoal keeps X = a"
      "a = b"
      (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_command_error "search." ;
    assert_ok (fst (process_command "abort.")) ;

    assert_ok
      (fst (process_command
              "Theorem t182_rep1 : forall X, p X -> X = b.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "repeat 1 (case H1).")) ;
    Alcotest.check Alcotest.int "repeat 1 keeps two subgoals"
      2 (1 + pending_count ()) ;
    Alcotest.check Alcotest.string "repeat 1 first subgoal keeps X = a"
      "a = b"
      (Metaterm.metaterm_to_string (focused_sequent ()).Prover.goal) ;
    assert_command_error "search." ;
    assert_ok (fst (process_command "abort."))
  end

let test_theorem_block_proof () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Kind tm type.")) ;
    assert_ok (fst (process_command "Type p, q tm -> prop.")) ;
    assert_ok
      (fst (process_command
              "Theorem first : forall X, p X -> q X, \
               second : forall X, q X -> p X.")) ;
    assert_in_proof () ;
    begin match D.current_proof () with
    | Some { Prover.focused = Some sq ; _ } ->
        begin match sq.Prover.goal with
        | Metaterm.And _ -> ()
        | _ -> Alcotest.fail "block proof goal is not a conjunction"
        end
    | _ -> Alcotest.fail "expected a focused block proof goal"
    end ;
    Alcotest.check Alcotest.bool "first not installed yet" true
      (Frame.get_lemma (D.current_frames ()) "first" = None) ;
    Alcotest.check Alcotest.bool "second not installed yet" true
      (Frame.get_lemma (D.current_frames ()) "second" = None) ;
    assert_ok (fst (process_command "skip.")) ;
    assert_proof_done () ;
    let frames = D.current_frames () in
    let first = Option.get (Frame.get_lemma frames "first") in
    let second = Option.get (Frame.get_lemma frames "second") in
    Alcotest.check Alcotest.bool "first unfinished" true
      (let (_, _, fin) = first in fin = Unfinished) ;
    Alcotest.check Alcotest.bool "second unfinished" true
      (let (_, _, fin) = second in fin = Unfinished) ;
    Alcotest.check Alcotest.bool "no combined label" true
      (Frame.get_lemma frames "first, second" = None) ;
    Alcotest.check (Alcotest.list Alcotest.string)
      "unfinished includes both names" ["first"; "second"]
      !D.Setup.unfinished
  end ;
  with_session begin fun () ->
    assert_ok
      (fst (process_command "Theorem first : true, second : true.")) ;
    assert_ok (fst (process_command "split ; search.")) ;
    assert_proof_done () ;
    let frames = D.current_frames () in
    let fin_of name =
      let (_, _, fin) = Option.get (Frame.get_lemma frames name) in fin
    in
    Alcotest.check Alcotest.bool "first finished" true
      (fin_of "first" = Finished) ;
    Alcotest.check Alcotest.bool "second finished" true
      (fin_of "second" = Finished)
  end

let test_theorem_block_nested_conjunction () =
  with_session begin fun () ->
    assert_ok
      (fst (process_command "Theorem first : true /\\ true, \
                             second : true.")) ;
    assert_ok (fst (process_command "skip.")) ;
    let frames = D.current_frames () in
    let (_, first_stmt, _) = Option.get (Frame.get_lemma frames "first") in
    begin match first_stmt with
    | Metaterm.And _ -> ()
    | _ -> Alcotest.fail "nested conjunction declaration was flattened"
    end ;
    let (_, second_stmt, _) = Option.get (Frame.get_lemma frames "second") in
    Alcotest.check Alcotest.string "second statement" "true"
      (Metaterm.metaterm_to_string second_stmt) ;
    Alcotest.check Alcotest.bool "no generated split name" true
      (Frame.get_lemma frames "first1" = None)
  end

let test_theorem_block_rejects_bad_headers () =
  with_session begin fun () ->
    let (status, msgs) =
      process_command "Theorem first : true, first : false." in
    Alcotest.check Alcotest.bool "duplicate name rejected" true
      (Result.is_error status) ;
    assert_contains "declared more than once" (system_messages msgs) ;
    assert_proof_done () ;
    Alcotest.check Alcotest.bool "no partial declaration" true
      (Frame.get_lemma (D.current_frames ()) "first" = None)
  end ;
  with_session begin fun () ->
    assert_ok (fst (process_command "Kind tm type.")) ;
    assert_ok (fst (process_command "Type r tm -> prop.")) ;
    let (status, msgs) =
      process_command
        "Theorem first[T] : forall (x:T), x = x, second : true." in
    Alcotest.check Alcotest.bool "typaram mismatch rejected" true
      (Result.is_error status) ;
    assert_contains "same type parameters" (system_messages msgs) ;
    assert_ok
      (fst (process_command
              "Theorem first[T] : forall (x:T), x = x, \
               second[T] : true.")) ;
    assert_ok (fst (process_command "skip.")) ;
    let frames = D.current_frames () in
    let tys name =
      let (tys, _, _) = Option.get (Frame.get_lemma frames name) in tys
    in
    Alcotest.check (Alcotest.list Alcotest.string) "first typarams"
      ["T"] (tys "first") ;
    Alcotest.check (Alcotest.list Alcotest.string) "second typarams"
      ["T"] (tys "second")
  end

let test_theorem_block_abort () =
  with_session begin fun () ->
    assert_ok
      (fst (process_command "Theorem first : true, second : true.")) ;
    assert_in_proof () ;
    assert_ok (fst (process_command "abort.")) ;
    assert_proof_done () ;
    let frames = D.current_frames () in
    Alcotest.check Alcotest.bool "aborted first absent" true
      (Frame.get_lemma frames "first" = None) ;
    Alcotest.check Alcotest.bool "aborted second absent" true
      (Frame.get_lemma frames "second" = None) ;
    Alcotest.check (Alcotest.list Alcotest.string) "no unfinished added"
      [] !D.Setup.unfinished
  end

let test_inductive_type_declaration () =
  with_session begin fun () ->
    let (status, _) =
      process_command
        "Inductive Type nat : type by ; z : nat ; s : nat -> nat."
    in
    assert_ok status ;
    let (status, _) =
      process_command
        "Inductive Type lst : type -> type by ; lnil : lst A ; cons : A -> lst A -> lst A."
    in
    assert_ok status ;
    let (status, _) = process_command "Kind w type." in
    assert_ok status ;
    let (status, _) = process_command "Type g nat -> w." in
    assert_ok status ;
    let (status, _) = process_command "Theorem tg : g z = g z." in
    assert_ok status ;
    let (status, _) = process_command "intros." in
    assert_ok status ;
    let (status, _) = process_command "search." in
    assert_ok status ;
    let (status, _) = process_command "Theorem tz : z = z." in
    assert_ok status ;
    let (status, _) = process_command "intros." in
    assert_ok status ;
    let (status, _) = process_command "search." in
    assert_ok status
  end

let test_inductive_type_rejections () =
  let rejects prelude source needle =
    with_session begin fun () ->
      List.iter begin fun command ->
        let (status, _) = process_command command in
        assert_ok status
      end prelude ;
      assert_error_contains (process_command source) needle
    end
  in
  rejects ["Kind nat type."]
    "Inductive Type box : type -> type by ; mk : box nat."
    "indexed" ;
  rejects []
    "Inductive Type tm : type by ; lam : (tm -> tm) -> tm."
    "first-order" ;
  rejects ["Kind nat type."]
    "Inductive Type holder : type by ; mk : list (nat -> nat) -> holder."
    "first-order" ;
  rejects []
    "Inductive Type t : type -> type by ; mk : t (t A) -> t A."
    "nested" ;
  rejects ["Kind w2 type."]
    "Inductive Type w : type by ; mk : w2."
    "does not return" ;
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Inductive Type nat : type by ; z : nat ; s : nat -> nat."
    "already exists" ;
  rejects []
    "Inductive Type w : type by ; mk : B -> w."
    "not a parameter" ;
  rejects []
    "Inductive Type both : type -> type -> type by ; mk : A -> both A A."
    "distinct" ;
  rejects ["Kind nat type."]
    "Inductive Type nat : type by ; z : nat ; s : nat -> nat."
    "already exists" ;
  rejects []
    "Inductive Type nat : type by ; z : nat ; z : nat."
    "Duplicate" ;
  rejects []
    "Inductive Type nat : type, nat : type by ; z : nat."
    "Duplicate" ;
  rejects ["Kind w type."; "Type z w."]
    "Inductive Type nat : type by ; z : nat."
    "already exists" ;
  rejects []
    "Inductive Type list : type -> type by ; nil : list A ; cons : A -> list A -> list A."
    "already exists" ;
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Type j nat."
    "fixed constructors" ;
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Type f nat -> nat."
    "fixed constructors" ;
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Inductive Type w : type by ; mk : nat."
    "does not return" ;
  with_session begin fun () ->
    assert_ok (fst (process_command "Module M.")) ;
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_error_contains (process_command "Type j nat.")
      "fixed constructors"
  end

let test_inductive_type_junk_import () =
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "a.thm" {|
Kind w type.
Type c w.
|} ;
    Source.add_virtual "b.thm" {|
Inductive Type w : type by
; z : w
; s : w -> w.
|} ;
    assert_ok (fst (process_command "Import \"a\".")) ;
    let (status, msgs) = process_command "Import \"b\"." in
    Alcotest.check Alcotest.bool "junk-then-inductive import fails" true
      (Result.is_error status) ;
    assert_contains "already exists" (all_message_strings msgs) ;
    Alcotest.check Alcotest.bool "no mangled name leaks" true
      (not (List.exists
              (fun text -> String.exists (fun c -> c = '\x01') text)
              (all_message_strings msgs)))
  end

let nats_source = {|
Inductive Type nat : type by
; z : nat
; s : nat -> nat.
Theorem szz : s z = s z.
intros. search.
|}

let test_inductive_type_thc_import () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      let native = native_compile_thm dir "nats" nats_source in
      let (_, _, _, content) =
        read_thc_file (Filename.concat dir "nats.thc") in
      Alcotest.check Alcotest.bool "inductive declaration stored" true
        (List.exists (function
             | CInductiveType decl ->
                 List.map (fun (id, _, _) -> id) decl.tycons = ["nat"]
             | _ -> false) content) ;
      start_thm_session () ;
      Source.add_virtual "main.thm" "" ;
      Source.add_virtual "nats.thm" nats_source ;
      Source.add_virtual "nats.thc" native ;
      Source.set_thc_trusted "nats.thc" true ;
      assert_ok (fst (process_command "Import \"nats\".")) ;
      assert_ok (fst (process_command "Theorem t : s z = s z.")) ;
      assert_ok (fst (process_command "intros.")) ;
      assert_ok (fst (process_command "search."))
    end
  end

let test_inductive_type_show_module () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Module M.")) ;
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "End M.")) ;
    let (_, msgs) = process_command "Show Module M." in
    let texts = system_messages msgs in
    assert_contains "Inductive Type nat" texts ;
    Alcotest.check Alcotest.bool "no mangled name leaks" true
      (not (List.exists
              (fun text -> String.exists (fun c -> c = '\x01') text)
              texts))
  end

let test_inductive_type_module_collision () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Module A.")) ;
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "End A.")) ;
    assert_ok (fst (process_command "Module B.")) ;
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "End B.")) ;
    assert_ok (fst (process_command "Import Module A.")) ;
    let (status, _) = process_command "Import Module B." in
    Alcotest.check Alcotest.bool "second nat inductive collides" true
      (Result.is_error status)
  end

let find_sub haystack needle =
  let n = String.length needle and h = String.length haystack in
  let rec spin i =
    if i + n > h then -1
    else if String.sub haystack i n = needle then i
    else spin (i + 1)
  in
  spin 0

let count_sub haystack needle =
  let n = String.length needle in
  let rec spin i acc =
    if i + n > String.length haystack then acc
    else if String.sub haystack i n = needle then spin (i + n) (acc + 1)
    else spin (i + 1) acc
  in
  spin 0 0

let test_retro_inductive_declaration () =
  with_session begin fun () ->
    let ok cmds =
      List.iter (fun c -> assert_ok (fst (process_command c))) cmds
    in
    ok [
      "Kind nat type."; "Type z nat."; "Type s nat -> nat.";
      "Inductive Type nat.";
      "Kind lst type -> type."; "Type lnil lst A.";
      "Type cons A -> lst A -> lst A."; "Inductive Type lst.";
      "Kind even type."; "Kind odd type.";
      "Type ez even."; "Type so odd -> even."; "Type se even -> odd.";
      "Inductive Type even, odd.";
      "Kind empty type."; "Inductive Type empty.";
    ] ;
    ok ["Theorem tz : z = z."; "intros."; "search."]
  end

let test_retro_inductive_rejections () =
  let rejects prelude source needle =
    with_session begin fun () ->
      List.iter begin fun command ->
        assert_ok (fst (process_command command))
      end prelude ;
      assert_error_contains (process_command source) needle
    end
  in
  rejects [] "Inductive Type nat." "not declared directly" ;
  with_session begin fun () ->
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "a.thm" "Kind n type.\nType z n.\n" ;
    assert_ok (fst (process_command "Import \"a\".")) ;
    assert_error_contains (process_command "Inductive Type n.")
      "not declared directly"
  end ;
  with_session begin fun () ->
    List.iter begin fun command ->
      assert_ok (fst (process_command command))
    end ["Module Outer."; "Kind nat type."; "Module Inner."] ;
    assert_error_contains (process_command "Inductive Type nat.")
      "not declared directly"
  end ;
  rejects ["Kind nat type."] "Inductive Type nat, nat." "Duplicate" ;
  rejects ["Kind list type -> type."] "Inductive Type list." "already exists" ;
  rejects
    ["Kind nat type."; "Kind vec type -> type."; "Type vnil vec nat."]
    "Inductive Type vec." "indexed" ;
  rejects ["Kind tm type."; "Type lam (tm -> tm) -> tm."]
    "Inductive Type tm." "first-order" ;
  rejects
    ["Kind nat type."; "Kind holder type.";
     "Type mk list (nat -> nat) -> holder."]
    "Inductive Type holder." "first-order" ;
  rejects ["Kind t type -> type."; "Type mk t (t A) -> t A."]
    "Inductive Type t." "nested" ;
  rejects ["Kind w type."; "Type mk B -> w."]
    "Inductive Type w." "not a parameter" ;
  rejects ["Kind both type -> type -> type."; "Type mk both A A."]
    "Inductive Type both." "distinct" ;
  with_session begin fun () ->
    List.iter begin fun command ->
      assert_ok (fst (process_command command))
    end ["Kind nat type."; "Type z nat."; "Inductive Type nat."] ;
    assert_error_contains (process_command "Inductive Type nat.")
      "not declared directly"
  end ;
  with_session begin fun () ->
    List.iter begin fun command ->
      assert_ok (fst (process_command command))
    end ["Kind nat type."; "Type z nat."; "Inductive Type nat."] ;
    assert_error_contains (process_command "Type c nat.")
      "fixed constructors"
  end

let test_retro_inductive_log_placement () =
  with_session begin fun () ->
    let ok cmds =
      List.iter (fun c -> assert_ok (fst (process_command c))) cmds
    in
    ok [
      "Module M."; "Kind nat type."; "Type z nat.";
      "Kind box type."; "Type mk box -> nat.";
      "Define p : nat -> prop by p z."; "Inductive Type nat."; "End M.";
    ] ;
    let (_, msgs) = process_command "Show Module M." in
    let full = String.concat "\n" (system_messages msgs) in
    let box = find_sub full "Kind box" in
    let ind = find_sub full "Inductive Type nat : type by" in
    let def = find_sub full "Define p" in
    let z = find_sub full "; z : nat" in
    let mk = find_sub full "; mk : box -> nat" in
    Alcotest.check Alcotest.bool "box before inductive" true
      (box >= 0 && box < ind) ;
    Alcotest.check Alcotest.bool "inductive before define" true
      (ind >= 0 && ind < def) ;
    Alcotest.check Alcotest.bool "ctor declaration order" true (z >= 0 && z < mk) ;
    Alcotest.check Alcotest.int "duplicate root Type deduped" 1
      (count_sub full "; z : nat") ;
    Alcotest.check Alcotest.int "old Kind nat removed" (-1)
      (find_sub full "Kind nat") ;
    Alcotest.check Alcotest.int "old Type z removed" (-1)
      (find_sub full "Type z") ;
    ok [
      "Module N."; "Kind nat, box type."; "Type z nat.";
      "Inductive Type nat."; "End N.";
    ] ;
    let (_, msgs) = process_command "Show Module N." in
    let full = String.concat "\n" (system_messages msgs) in
    assert_contains "Kind box type." [full] ;
    Alcotest.check Alcotest.int "group id stripped from Kind" (-1)
      (find_sub full "Kind nat")
  end

let test_retro_inductive_imported_module_rejected () =
  with_session begin fun () ->
    List.iter begin fun command ->
      assert_ok (fst (process_command command))
    end [
      "Module N."; "Kind n type."; "Type z n."; "End N.";
      "Import Module N.";
    ] ;
    assert_error_contains (process_command "Inductive Type n.")
      "not declared directly"
  end

let test_retro_inductive_explicit_dep_placement () =
  with_session begin fun () ->
    List.iter begin fun command ->
      assert_ok (fst (process_command command))
    end [
      "Module M."; "Kind a type.";
      "Inductive Type b : type by ; zb : b.";
      "Type ca b -> a."; "Inductive Type a."; "End M.";
    ] ;
    let (_, msgs) = process_command "Show Module M." in
    let full = String.concat "\n" (system_messages msgs) in
    let b = find_sub full "Inductive Type b : type by" in
    let a = find_sub full "Inductive Type a : type by" in
    Alcotest.check Alcotest.bool "dependency before retro" true
      (b >= 0 && b < a)
  end

let test_retro_inductive_order_conflict () =
  with_session begin fun () ->
    List.iter begin fun command ->
      assert_ok (fst (process_command command))
    end [
      "Kind a type."; "Type ca a."; "Define pa : a -> prop by pa ca.";
      "Kind b type."; "Type fab b -> a." ;
    ] ;
    assert_error_contains (process_command "Inductive Type a.") "used before"
  end

let check_no_mangled msgs =
  let texts = all_message_strings msgs in
  Alcotest.check Alcotest.bool "no mangled name leaks" true
    (not (List.exists
            (fun text -> String.exists (fun c -> c = '\x01') text)
            texts))

let test_retro_inductive_induction_and_undo () =
  with_session begin fun () ->
    let ok cmds =
      List.iter (fun c -> assert_ok (fst (process_command c))) cmds
    in
    ok [
      "Kind nat type."; "Type z nat."; "Type s nat -> nat.";
      "Inductive Type nat."; "#back."; "Inductive Type nat.";
    ] ;
    ok ["Theorem nat_cases : forall x, x = z \\/ exists y, x = s y."] ;
    ok ["IH : induction on x."; "intros !X Hx."; "case Hx (keep)."] ;
    ok ["-"; "search."; "-"; "H1 =>";
        "right ; witness X1 ; search."]
  end

let test_retro_inductive_module_import () =
  with_session begin fun () ->
    let ok cmds =
      List.iter (fun c -> assert_ok (fst (process_command c))) cmds
    in
    ok [
      "Module Nats."; "Kind nat type."; "Type z nat.";
      "Type s nat -> nat."; "Inductive Type nat."; "End Nats.";
    ] ;
    let (_, msgs) = process_command "Show Module Nats." in
    check_no_mangled msgs ;
    assert_contains "Inductive Type nat : type by"
      (system_messages msgs) ;
    ok ["Import Module M = Nats."] ;
    ok ["Theorem t : forall x, x = M.z \\/ exists y, x = M.s y."] ;
    let (status, msgs) = process_command "IH : induction on x." in
    assert_ok status ;
    check_no_mangled msgs ;
    ok ["intros !X Hx."; "case Hx (keep)."] ;
    ok ["-"; "search."; "-"; "H1 =>";
        "right ; witness X1 ; search."]
  end

let retro_nats_source = {|
Kind nat type.
Type z nat.
Type z nat.
Type s nat -> nat.
Inductive Type nat.
Theorem tz : z = z.
intros. search.
|}

let test_retro_inductive_thc_roundtrip () =
  with_session begin fun () ->
    with_temp_dir begin fun dir ->
      let native = native_compile_thm dir "nats" retro_nats_source in
      let (_, _, _, content) =
        read_thc_file (Filename.concat dir "nats.thc")
      in
      let has_inductive =
        List.exists (function
          | CInductiveType decl ->
              List.map (fun (id, _, _) -> id) decl.tycons = ["nat"]
              && List.map fst decl.ctors = ["z"; "s"]
          | _ -> false) content
      in
      Alcotest.check Alcotest.bool "inductive declaration stored" true
        has_inductive ;
      let has_old =
        List.exists (function
          | CKind (ids, _) -> List.mem "nat" ids
          | CType (ids, _, _) ->
              List.exists (fun id -> List.mem id ["z"; "s"]) ids
          | _ -> false) content
      in
      Alcotest.check Alcotest.bool "old declarations removed" false has_old ;
      start_thm_session () ;
      Source.add_virtual "main.thm" "" ;
      Source.add_virtual "nats.thm" retro_nats_source ;
      Source.add_virtual "nats.thc" native ;
      Source.set_thc_trusted "nats.thc" true ;
      assert_ok (fst (process_command "Import \"nats\".")) ;
      assert_ok (fst (process_command
        "Theorem t : forall x, x = z \\/ exists y, x = s y.")) ;
      assert_ok (fst (process_command "IH : induction on x.")) ;
      assert_ok (fst (process_command "intros !X Hx.")) ;
      assert_ok (fst (process_command "case Hx (keep).")) ;
      assert_ok (fst (process_command "-")) ;
      assert_ok (fst (process_command "search.")) ;
      assert_ok (fst (process_command "-")) ;
      assert_ok (fst (process_command "H1 =>")) ;
      assert_ok (fst (process_command "right ; witness X1 ; search."))
    end
  end

let test_induction_on_ident () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command
      "Define my_nat : nat -> prop by ; my_nat z ; my_nat (s X) := my_nat X.")) ;
    assert_ok (fst (process_command
      "Theorem nat_cases : forall x, x = z \\/ exists y, x = s y.")) ;
    let (status, msgs) = process_command "IH : induction on x." in
    assert_ok status ;
    let texts = all_message_strings msgs in
    assert_contains "(x : nat) * ->" texts ;
    assert_contains "(x : nat) @ ->" texts ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "right ; witness X1 ; search.")) ;
    assert_ok (fst (process_command
      "Theorem my_nat_charac : forall x, my_nat x.")) ;
    assert_ok (fst (process_command "IH : induction on x.")) ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "apply IH to H1.")) ;
    assert_ok (fst (process_command "search."))
  end

let test_induction_on_ident_empty_and_undo () =
  with_session begin fun () ->
    let decl =
      "Inductive Type void : type by."
    in
    assert_ok (fst (process_command decl)) ;
    assert_ok (fst (process_command "#back.")) ;
    assert_ok (fst (process_command decl)) ;
    assert_ok (fst (process_command "Theorem v : forall (x:void), x = x.")) ;
    assert_ok (fst (process_command "induction on x.")) ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx."))
  end

let test_induction_on_ident_errors () =
  let rejects prelude theorem needle =
    with_session begin fun () ->
      List.iter begin fun command ->
        assert_ok (fst (process_command command))
      end prelude ;
      assert_ok (fst (process_command theorem)) ;
      assert_error_contains (process_command "induction on x.") needle
    end
  in
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Theorem t : forall y, y = z." "No forall-bound variable" ;
  rejects ["Kind w type."; "Type c w."]
    "Theorem t : forall x, x = c." "not an inductive type" ;
  rejects ["Kind nat type."]
    "Theorem t : nabla (x:nat), true." "nabla" ;
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Theorem t : forall (x:nat), forall (x:nat), x = x." "Ambiguous" ;
  rejects ["Inductive Type nat : type by ; z : nat ; s : nat -> nat."]
    "Theorem t : (forall (x:nat), true) /\\ (forall (x:nat), true)."
    "Expecting 2 induction arguments but got 1" ;
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "Theorem t : forall (x:nat), x = x.")) ;
    assert_error_contains (process_command "induction on x x.")
      "Expecting 1 induction arguments but got 2"
  end ;
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command
      "Theorem t : (forall (x:nat), true) /\\ (forall (y:nat), true).")) ;
    assert_error_contains (process_command "induction on x x.")
      "No forall-bound variable named x"
  end ;
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    Alcotest.check Alcotest.bool "printed form rejected" true
      (Result.is_error
         (fst (process_command
                 "Theorem t : forall x, (x : nat) * -> x = x.")))
  end

let test_induction_on_ident_crossing_nabla () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command
      "Theorem tn : nabla (y:nat), forall x, x = z \\/ exists u, x = s u.")) ;
    assert_ok (fst (process_command "IH : induction on x.")) ;
    assert_ok (fst (process_command "intros !n1 !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "right ; witness X1 ; search."))
  end

let test_inductive_type_module_import () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Module Nats.")) ;
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "End Nats.")) ;
    assert_ok (fst (process_command "Import Module M = Nats.")) ;
    assert_ok (fst (process_command
      "Theorem t : forall x, x = M.z \\/ exists y, x = M.s y.")) ;
    assert_ok (fst (process_command "IH : induction on x.")) ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "right ; witness X1 ; search."))
  end

let test_inductive_type_module_param () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "Module Wrap[P].")) ;
    assert_ok (fst (process_command
      "Inductive Type wrap : type by ; mk : P -> wrap.")) ;
    assert_ok (fst (process_command "End Wrap.")) ;
    assert_ok (fst (process_command "Import Module W = Wrap[nat].")) ;
    assert_ok (fst (process_command "Theorem t : exists w, w = W.mk z.")) ;
    assert_ok (fst (process_command "intros.")) ;
    assert_ok (fst (process_command "witness W.mk z.")) ;
    assert_ok (fst (process_command "search."))
  end

let test_inductive_type_duplicate_import () =
  with_session begin fun () ->
    let decl = {|
Inductive Type nat : type by
; z : nat
; s : nat -> nat.
|} in
    Source.add_virtual "main.thm" "" ;
    Source.add_virtual "a.thm" decl ;
    Source.add_virtual "b.thm" decl ;
    assert_ok (fst (process_command "Import \"a\".")) ;
    let (status, msgs) = process_command "Import \"b\"." in
    Alcotest.check Alcotest.bool "duplicate inductive import fails" true
      (Result.is_error status) ;
    assert_contains "already exists" (all_message_strings msgs) ;
    Alcotest.check Alcotest.bool "no mangled name leaks" true
      (not (List.exists
              (fun text -> String.exists (fun c -> c = '\x01') text)
              (all_message_strings msgs)))
  end

let test_induction_on_idents_conjuncts () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type even : type, odd : type by ; ez : even ; so : odd -> even ; se : even -> odd.")) ;
    assert_ok (fst (process_command
      "Theorem even_odd : (forall x, x = ez \\/ exists y, x = so y) /\\ (forall x, exists y, x = se y).")) ;
    let (status, msgs) = process_command "IH IH1 : induction on x x." in
    assert_ok status ;
    let texts = all_message_strings msgs in
    assert_contains "(x : even) @" texts ;
    assert_contains "(x : odd) @" texts ;
    assert_ok (fst (process_command "split.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "*")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "*")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "right ; witness X1 ; search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "*")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "witness X1 ; search."))
  end

let test_case_on_inductive_var () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type even : type, odd : type by ; ez : even ; so : odd -> even ; se : even -> odd.")) ;
    assert_ok (fst (process_command
      "Theorem odd_cases : forall x, exists y, x = se y.")) ;
    assert_ok (fst (process_command "intros !X.")) ;
    assert_ok (fst (process_command "case X.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "!Y =>")) ;
    assert_ok (fst (process_command "witness Y ; search.")) ;
    assert_ok (fst (process_command
      "Theorem odd_keep : forall x, exists y, x = se y.")) ;
    assert_ok (fst (process_command "intros !X.")) ;
    let (status, msgs) = process_command "case X (keep)." in
    assert_ok status ;
    let texts = all_message_strings msgs in
    assert_contains "(se" texts ;
    assert_contains ": even)" texts ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "!Y =>")) ;
    assert_ok (fst (process_command "witness Y ; search."))
  end

let test_case_on_var_errors () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Kind w type.")) ;
    assert_ok (fst (process_command "Type c w.")) ;
    assert_ok (fst (process_command "Theorem t : forall (x:w), x = x.")) ;
    assert_ok (fst (process_command "intros !X.")) ;
    assert_error_contains (process_command "case X.")
      "not an inductive type"
  end ;
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "Theorem t : nabla (y:nat), true.")) ;
    assert_ok (fst (process_command "intros !n1.")) ;
    assert_error_contains (process_command "case n1.") "nominal"
  end ;
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Inductive Type nat : type by ; z : nat ; s : nat -> nat.")) ;
    assert_ok (fst (process_command "Theorem t : forall (x:nat), x = x.")) ;
    assert_ok (fst (process_command "intros !X.")) ;
    assert_error_contains (process_command "case Z.")
      "Could not find hypothesis or lemma Z"
  end

let test_builtin_list_inductive () =
  with_session begin fun () ->
    assert_ok (fst (process_command
      "Define my_list : list A -> prop by ; my_list nil ; my_list (X :: Y) := my_list Y.")) ;
    assert_ok (fst (process_command
      "Theorem list_charac[A] : forall (x : list A), my_list x.")) ;
    assert_ok (fst (process_command "IH : induction on x.")) ;
    assert_ok (fst (process_command "intros !X Hx.")) ;
    assert_ok (fst (process_command "case Hx (keep).")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "H1 =>")) ;
    assert_ok (fst (process_command "apply IH to H1.")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command
      "Theorem tl[A] : forall (x : list A), x = nil \\/ exists y z, x = y :: z.")) ;
    assert_ok (fst (process_command "intros !X.")) ;
    assert_ok (fst (process_command "case X.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "search.")) ;
    assert_ok (fst (process_command "-")) ;
    assert_ok (fst (process_command "!Y !Z =>")) ;
    assert_ok (fst (process_command "right ; witness Z, Y ; search."))
  end

let test_builtin_list_sealed () =
  with_session begin fun () ->
    assert_ok (fst (process_command "Type nil list A.")) ;
    assert_error_contains (process_command "Type j list A.")
      "fixed constructors" ;
    assert_error_contains (process_command "Type f A -> list A.")
      "fixed constructors"
  end ;
  with_session begin fun () ->
    Source.add_virtual "junk.sig" {|
sig junk.
kind nat type.
type c list nat.
|} ;
    Source.add_virtual "junk.mod" {|
module junk.
|} ;
    assert_error_contains (process_command "Specification \"junk\".")
      "fixed constructors"
  end

let tests = suite "thm" [
    test_case "read thm defaults" test_read_thm_defaults ;
    test_case "artifact layout" test_thm_artifact_layout ;
    test_case "specification state" test_specification_state ;
    test_case "specification artifact" test_specification_artifact ;
    test_case "specification keyword warning"
      test_specification_keyword_warning ;
    test_case "source import cache" test_source_import_cache ;
    test_case "import source mode" test_import_source_mode ;
    test_case "import failure omits completed proofs"
      test_import_failure_omits_completed_proofs ;
    test_case "input path relative imports"
      test_input_path_relative_imports ;
    test_case "specification accum sibling"
      test_specification_accum_sibling ;
    test_case "ctype stores typarams" test_ctype_stores_typarams ;
    test_case "decl pred replay preserves typarams"
      test_decl_pred_replay_preserves_typarams ;
    test_case "values match native" test_values_match_native ;
    test_case "virtual native thc" test_virtual_native_thc ;
    test_case "nested imports" test_nested_imports ;
    test_case "import with capture avoidance"
      test_import_with_capture_avoidance ;
    test_case "error locations use input path"
      test_error_locations_use_input_path ;
    test_case "import allows shared replacements"
      test_import_allows_shared_replacements ;
    test_case "import rejects duplicate replacements"
      test_import_rejects_duplicate_replacements ;
    test_case "import replacements are simultaneous"
      test_import_replacements_are_simultaneous ;
    test_case "split propagates tags" test_split_propagates_tags ;
    test_case "theorem block proof" test_theorem_block_proof ;
    test_case "theorem block nested conjunction"
      test_theorem_block_nested_conjunction ;
    test_case "theorem block rejects bad headers"
      test_theorem_block_rejects_bad_headers ;
    test_case "theorem block abort" test_theorem_block_abort ;
    test_case "import cycle" test_import_cycle ;
    test_case "module already imported" test_module_already_imported ;
    test_case "inline module" test_inline_module ;
    test_case "inline thm modules" test_inline_thm_modules ;
    test_case "inline thm errors" test_inline_thm_errors ;
    test_case "import thm flattening" test_import_thm_flattening ;
    test_case "issue142 generic case" test_issue142_generic_case ;
    test_case "try tactical" test_try_tactical ;
    test_case "semicolon tactical" test_semicolon_tactical ;
    test_case "subgoal spec across semicolon tactical"
      test_subgoal_spec_semicolon ;
    test_case "repeat tactical" test_repeat_tactical ;
    test_case "issue181 then normalizes subgoals"
      test_issue181_then_normalizes_subgoals ;
    test_case "issue182 tactical preserves bind states"
      test_issue182_tactical_preserves_bind_states ;
    test_case "inductive type declaration"
      test_inductive_type_declaration ;
    test_case "inductive type rejections"
      test_inductive_type_rejections ;
    test_case "inductive type thc import"
      test_inductive_type_thc_import ;
    test_case "inductive type show module"
      test_inductive_type_show_module ;
    test_case "inductive type module collision"
      test_inductive_type_module_collision ;
    test_case "retro inductive declaration"
      test_retro_inductive_declaration ;
    test_case "retro inductive rejections"
      test_retro_inductive_rejections ;
    test_case "retro inductive log placement"
      test_retro_inductive_log_placement ;
    test_case "retro inductive imported module rejected"
      test_retro_inductive_imported_module_rejected ;
    test_case "retro inductive explicit dep placement"
      test_retro_inductive_explicit_dep_placement ;
    test_case "retro inductive order conflict"
      test_retro_inductive_order_conflict ;
    test_case "retro inductive induction and undo"
      test_retro_inductive_induction_and_undo ;
    test_case "retro inductive module import"
      test_retro_inductive_module_import ;
    test_case "retro inductive thc roundtrip"
      test_retro_inductive_thc_roundtrip ;
    test_case "induction on ident"
      test_induction_on_ident ;
    test_case "induction on ident empty and undo"
      test_induction_on_ident_empty_and_undo ;
    test_case "induction on ident errors"
      test_induction_on_ident_errors ;
    test_case "induction on ident crossing nabla"
      test_induction_on_ident_crossing_nabla ;
    test_case "inductive type module import"
      test_inductive_type_module_import ;
    test_case "inductive type module param"
      test_inductive_type_module_param ;
    test_case "inductive type duplicate import"
      test_inductive_type_duplicate_import ;
    test_case "induction on idents conjuncts"
      test_induction_on_idents_conjuncts ;
    test_case "inductive type junk import"
      test_inductive_type_junk_import ;
    test_case "case on inductive var"
      test_case_on_inductive_var ;
    test_case "case on var errors"
      test_case_on_var_errors ;
    test_case "builtin list inductive"
      test_builtin_list_inductive ;
    test_case "builtin list sealed"
      test_builtin_list_sealed ;
  ]
