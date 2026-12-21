(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Test_helper
open Abella_lib
open Term
open Metaterm
open Types

let test_initial () =
  let st = Frame.initial in
  Alcotest.check Alcotest.bool "o kind" true (Frame.get_kind st Reserved.o <> None) ;
  Alcotest.check Alcotest.bool "member def" true (Frame.is_defined st Reserved.member) ;
  Alcotest.check Alcotest.int "member guard" 1
    (List.length (Frame.get_guards st Reserved.member)) ;
  Alcotest.check Alcotest.bool "not in module" false (Frame.in_module st)

let test_push_pop_and_lookup () =
  let st = Frame.initial in
  let st = Frame.add_kind st ["nat"] (Knd ([], KType)) in
  let nat_ty = tybase (atybase "nat") in
  let st = Frame.add_type st ["z"] [] nat_ty in
  let st = Frame.push_module st "M" ["T"] in
  Alcotest.check Alcotest.bool "in module" true (Frame.in_module st) ;
  Alcotest.check (Alcotest.option Alcotest.string) "current_name"
    (Some "M") (Frame.current_name st) ;
  Alcotest.check (Alcotest.list Alcotest.string) "all_params"
    ["T"] (Frame.all_params st) ;
  (* Parent items visible from inner frame *)
  Alcotest.check Alcotest.bool "parent kind visible"
    true (Frame.get_kind st "nat" <> None) ;
  Alcotest.check Alcotest.bool "parent const visible"
    true (Frame.get_const st "z" <> None) ;
  let t_ty = tybase (Tygenvar "T") in
  let st = Frame.add_type st ["c"] [] t_ty in
  let ax = Binding (Forall, [("x", t_ty)], Eq (const "x" t_ty, const "x" t_ty)) in
  let st = Frame.add_lemma st "refl" [] ax Axiomatic in
  let (tmpl, st) = Frame.pop_module st "M" in
  Alcotest.check Alcotest.bool "back at top" false (Frame.in_module st) ;
  Alcotest.check Alcotest.bool "inner const gone"
    true (Frame.get_const st "c" = None) ;
  Alcotest.check Alcotest.bool "template registered"
    true (Frame.get_template st "M" <> None) ;
  let decls = Frame.reconstruct_decls tmpl in
  Alcotest.check Alcotest.int "2 decls in template" 2 (List.length decls) ;
  match decls with
  | [CType (["c"], [], _); CTheorem ("refl", [], _, Axiomatic)] -> ()
  | _ -> Alcotest.fail "unexpected reconstructed declarations"

let test_no_shadowing () =
  let st = Frame.initial in
  let st = Frame.add_kind st ["nat"] (Knd ([], KType)) in
  let st = Frame.push_module st "M" ["T"] in
  Alcotest.check_raises "kind shadowing rejected"
    (Failure "Type constructor nat shadows a declaration in an enclosing module")
    (fun () -> ignore (Frame.add_kind st ["nat"] (Knd ([], KType)))) ;
  Alcotest.check_raises "param shadowing rejected"
    (Failure "Module parameter T shadows an enclosing parameter")
    (fun () -> ignore (Frame.push_module st "Inner" ["T"])) ;
  Alcotest.check_raises "module name shadowing rejected"
    (Failure "Module M is already declared")
    (fun () -> ignore (Frame.push_module st "M" []))

let tests =
  suite "Frame" [
    test_case "initial frame has pervasive and member" test_initial ;
    test_case "push/pop and lookup" test_push_pop_and_lookup ;
    test_case "no shadowing across frames" test_no_shadowing ;
  ]
