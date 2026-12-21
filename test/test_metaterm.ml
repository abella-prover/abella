(*
 * This file is part of Abella
 * Copyright (C) 2007-2026  Inria
 * See LICENSE for licensing details.
 *)

open Test_helper
open Abella_lib
open Term
open Term.Notations
open Metaterm

let var_a = uvar Eigen "A" 0
let var_b = uvar Eigen "B" 0
let var_c = uvar Eigen "C" 0

let a = termobj var_a
let b = termobj var_b
let c = termobj var_c

let assert_raises_unify_failure f =
  try
    f () ;
    Alcotest.fail "Expected UnifyFailure"
  with
    | Unify.UnifyFailure _ -> ()

let assert_metaterm_unify s1 s2 =
  let ctx = List.map (fun id -> (id, var Logic id 0 ity)) ["?1"; "?2"; "?3"] in
  let t1 = parse_metaterm ~ctx s1 in
  let t2 = parse_metaterm ~ctx s2 in
    meta_right_unify t1 t2 ;
    assert_metaterm_equal t1 t2

let tests =
  suite "Metaterm" [
      test_case "Print equality"
        (fun () ->
           let t = Eq(var_a, var_b) in
             assert_pprint_equal "A = B" t) ;

      test_case "Print object"
        (fun () ->
           let eval = uconst "eval" in
           let t = termobj (eval ^^ [var_a; var_b]) in
             assert_pprint_equal "{eval A B}" t) ;

      test_case "Print arrow"
        (fun () ->
           let t = arrow a b  in
             assert_pprint_equal "{A} -> {B}" t) ;

      test_case "Print multiple arrows"
        (fun () ->
           let t = arrow a (arrow b c)  in
             assert_pprint_equal "{A} -> {B} -> {C}" t) ;

      test_case "Print forall"
        (fun () ->
           let t = forall [("A", emptyty)] b in
             assert_pprint_equal "forall A, {B}" t) ;

      test_case "Print exists"
        (fun () ->
           let t = exists [("A", emptyty)] b in
             assert_pprint_equal "exists A, {B}" t) ;

      test_case "Print smaller restricted object"
        (fun () ->
           let t = set_restriction (Smaller 1) a in
             assert_pprint_equal "{A}*" t) ;

      test_case "Print equal restricted object"
        (fun () ->
           let t = set_restriction (Equal 1) a in
             assert_pprint_equal "{A}@" t) ;

      test_case "Print co-smaller restricted object"
        (fun () ->
           let t = set_restriction (CoSmaller 1) a in
             assert_pprint_equal "{A}+" t) ;

      test_case "Print co-equal restricted object"
        (fun () ->
           let t = set_restriction (CoEqual 1) a in
             assert_pprint_equal "{A}#" t) ;

      test_case "Print second smaller restricted object"
        (fun () ->
           let t = set_restriction (Smaller 2) a in
             assert_pprint_equal "{A}**" t) ;

      test_case "Print OR"
        (fun () ->
           let t = meta_or a b in
             assert_pprint_equal "{A} \\/ {B}" t) ;

      test_case "Print AND"
        (fun () ->
           let t = meta_and a b in
             assert_pprint_equal "{A} /\\ {B}" t) ;

      test_case "Print multiple \\/"
        (fun () ->
           let t = meta_or (meta_or a b) c in
             assert_pprint_equal "{A} \\/ {B} \\/ {C}" t) ;

      test_case "Print multiple OR (right assoc)"
        (fun () ->
           let t = meta_or a (meta_or b c) in
             assert_pprint_equal "{A} \\/ ({B} \\/ {C})" t) ;

      test_case "Print OR within arrow"
        (fun () ->
           let t = arrow a (meta_or b c) in
             assert_pprint_equal "{A} -> {B} \\/ {C}" t) ;

      test_case "Print arrow within OR"
        (fun () ->
           let t = meta_or (arrow a b) c in
             assert_pprint_equal "({A} -> {B}) \\/ {C}" t) ;

      test_case "Print OR within AND"
        (fun () ->
           let t = meta_and a (meta_or b c) in
             assert_pprint_equal "{A} /\\ ({B} \\/ {C})" t) ;

      test_case "Print AND within OR"
        (fun () ->
           let t = meta_or a (meta_and b c) in
             assert_pprint_equal "{A} \\/ {B} /\\ {C}" t) ;

      test_case "Print exists left of OR"
        (fun () ->
           let t = meta_or (exists [("A", emptyty)] b) c in
             assert_pprint_equal "(exists A, {B}) \\/ {C}" t) ;

      test_case "Replace should descend underneath exists"
        (fun () ->
           let t = exists [("A", emptyty)] b in
           let t' = replace_metaterm_vars [("B", var_c)] t in
             assert_pprint_equal "exists A, {C}" t') ;

      test_case "Replace should not descend underneath exists if names are equal"
        (fun () ->
           let t = exists [("A", emptyty)] a in
           let t' = replace_metaterm_vars [("A", var_b)] t in
             assert_pprint_equal "exists A, {A}" t') ;

      test_case "Replace should not capture exists variables"
        (fun () ->
           let t = exists [("A", emptyty)] b in
           let t' = replace_metaterm_vars [("B", var_a)] t in
             assert_pprint_equal "exists A1, {A}" t') ;

      test_case "Cascading capture"
        (fun () ->
           let t = forall [("E2", emptyty)]
             (arrow (Eq(uconst "E2", uvar Eigen "E" 0))
                (exists [("E1", emptyty)] (Eq(uconst "E1", uconst "E2")))) in
           let t' = replace_metaterm_vars [("E", uvar Eigen "E1" 0)] t in
             assert_pprint_equal
               "forall E2, E2 = E1 -> (exists E3, E3 = E2)" t');

      test_case "Replace with Constant tag leaves Eigen variables alone"
        (fun () ->
           let t = Eq (uvar Eigen "A" 0, uconst "B") in
           let t' =
             replace_metaterm_vars ~tag:Term.Constant
               [("A", uconst "C")] t
           in
             assert_pprint_equal "A = B" t') ;

      test_case "Replace with Eigen tag renames capturing Constant binder"
        (fun () ->
           let body =
             Pred (uconst "p" ^^ [uconst "t"; uvar Eigen "X" 0],
                   Irrelevant)
           in
           let t = forall [("t", emptyty)] body in
           let t' =
             replace_metaterm_vars ~tag:Term.Eigen
               [("X", uconst "t")] t
           in
             assert_pprint_equal "forall t1, p t1 t" t') ;

      test_case "Replace with Eigen tag keeps binder when variable is absent"
        (fun () ->
           let t = forall [("t", emptyty)]
             (Pred (uconst "q" ^^ [uconst "t"], Irrelevant)) in
           let t' =
             replace_metaterm_vars ~tag:Term.Eigen
               [("X", uconst "t")] t
           in
             assert_pprint_equal "forall t, q t" t') ;

      test_case "Print non-empty context"
        (fun () ->
           let context = Context.add (uconst "L") Context.empty in
           let t = Obj ({context ; right = var_a ; mode = Async}, Irrelevant) in
             assert_pprint_equal "{L |- A}" t) ;

      test_case "Print predicate"
        (fun () ->
           let p = uconst "head" ^^ [var_a; var_b] in
           let t = Pred(p, Irrelevant) in
             assert_pprint_equal "head A B" t) ;

      test_case "Print restricted predicate"
        (fun () ->
           let p = uconst "head" ^^ [var_a; var_b] in
           let t = Pred(p, Smaller 1) in
             assert_pprint_equal "head A B *" t) ;

      test_case "Print hidden predicate"
        (fun () ->
           let natty = tybase (atybase "nat") in
           let x = var Eigen "X" 0 natty in
           let p =
             const (hidden_name_for_tycon "nat")
               (tyarrow [natty] propty) ^^ [x]
           in
             assert_pprint_equal "(X : nat) *" (Pred (p, Smaller 1)) ;
             assert_pprint_equal "(X : nat) @" (Pred (p, Equal 1)) ;
             assert_pprint_equal "(X : nat)" (Pred (p, Irrelevant))) ;

      test_case "Print object quantifier inside of predicate"
        (fun () ->
           let t = pred (uconst "prove" ^^
                           [uconst Reserved.pi ^^ [uconst "G"]]) in
             assert_pprint_equal "prove (pi G)" t) ;

      test_case "Normalize should move all implications to the context"
        (fun () ->
           let context = Context.add (uconst "L") Context.empty in
           let bc = uconst Reserved.imp ^^ [uconst "B"; uconst "C"] in
           let right = uconst Reserved.imp ^^ [uconst "A"; bc] in
           let t = Obj ({context ; right ; mode = Async}, Irrelevant) in
           assert_pprint_equal "{L |- A => B => C}" t ;
           assert_pprint_equal "{L, A, B |- C}" (normalize t)) ;

      test_case "Normalize should instantiate pi x\\ with nominal constant"
        (fun () ->
           let pi = const Reserved.pi iiity in
           let pred = const "pred" iiity in
           let t = pi ^^ [[("x",ity)] // (pred ^^ [db 1; db 1])] in
           let t = termobj t in
             assert_pprint_equal "{pi x1\\pred x1 x1}" t ;
             assert_pprint_equal "{pred n1 n1}" (normalize t)) ;

      test_case "Normalize should rename bound variables if needed"
        (fun () ->
           let const_a = uconst "A" in
           let p = uconst "p" in
           let t = forall [("A", emptyty)]
             (arrow (pred (p ^^ [var_a])) (pred (p ^^ [const_a])))
           in
             assert_pprint_equal "forall A1, p A -> p A1" (normalize t)) ;

      test_case "Normalize should rename bound nabla variables if needed"
        (fun () ->
           let const_n1 = uconst "n1" in
           let nom_n1 = nominal_var "n1" emptyty in
           let p = uconst "p" in
           let t = forall [("n1", emptyty)]
             (arrow (pred (p ^^ [nom_n1])) (pred (p ^^ [const_n1])))
           in
             assert_pprint_equal "forall n2, p n1 -> p n2" (normalize t)) ;

      test_case "Normalize should rename nested binders"
        (fun () ->
           (* The var_a should force renaming of the A which should
              cascade and force renaming of A1 *)
           let eq = Eq(uconst "A", uconst "A1") in
           let t = Binding(Forall, [("A", emptyty)],
                           Arrow(pred var_a,
                                 Binding(Forall, [("A1", emptyty)], eq)))
           in
             assert_pprint_equal "forall A1, A -> (forall A2, A1 = A2)"
               (normalize t) );

      test_case "Normalize should rename nested binders (2)"
        (fun () ->
           let eq = Eq(uconst "A1", uconst "A1") in
           let t = Binding(Forall, [("A1", emptyty)],
                           Arrow(Eq(var_a, uvar Eigen "A1" 0),
                                 Binding(Forall, [("A1", emptyty)], eq)))
           in
             assert_pprint_equal "forall A2, A = A1 -> (forall A1, A1 = A1)"
               (normalize t) );

      test_case "Normalize keeps sibling binder when var is not free"
        (fun () ->
           let eigen_t = uvar Eigen "t" 0 in
           let left =
             Pred (uconst "p" ^^ [eigen_t], Irrelevant)
           in
           let right =
             forall [("t", emptyty)]
               (Pred (uconst "q" ^^ [uconst "t"], Irrelevant))
           in
           let t = arrow left right in
             assert_pprint_equal "p t -> (forall t, q t)" (normalize t)) ;

      test_case "Normalize renames binder when var is free in scope"
        (fun () ->
           let eigen_t = uvar Eigen "t" 0 in
           let t =
             forall [("t", emptyty)]
               (Pred (uconst "p" ^^ [eigen_t; uconst "t"], Irrelevant))
           in
             assert_pprint_equal "forall t1, p t t1" (normalize t)) ;

      test_case "Normalize should rename nominals of different types"
        (fun () ->
           let t = pred ((uconst "foo") ^^ [nominal_var "n1" aty;
                                            nominal_var "n1" bty;
                                            nominal_var "n2" aty])
           in
             assert_pprint_equal "foo n3 n1 n2" (normalize t)) ;

      test_case "Meta right unify - equality"
        (fun () ->
           assert_metaterm_unify
             "t1 = t2"
             "?1 = ?2") ;

      test_case "Meta right unify - pred"
        (fun () ->
           assert_metaterm_unify
             "foo t1"
             "foo ?1") ;

      test_case "Meta right unify - arrow"
        (fun () ->
           assert_metaterm_unify
             "foo t1 -> bar t2"
             "foo ?1 -> bar ?2") ;

      test_case "Meta right unify - forall"
        (fun () ->
           assert_metaterm_unify
             "forall A, rel1 t1 A"
             "forall A, rel1 ?1 A") ;

      test_case "Meta right unify - obj"
        (fun () ->
           assert_metaterm_unify
             "{p2 t2 |- p1 t1}"
             "{p2 t2 |- p1 ?1}") ;

      test_case "Meta right unify - variable capture"
        (fun () ->
           assert_raises_unify_failure
             (fun () ->
                assert_metaterm_unify
                  "forall A, rel1 A A"
                  "forall A, rel1 A ?1")) ;

      test_case "Meta right unify - variable renaming"
        (fun () ->
           let t1 = parse_metaterm "forall A, foo A" in
           let t2 = parse_metaterm "forall B, foo B" in
             meta_right_unify t1 t2) ;

      test_case "Meta right unify - variable renaming (2)"
        (fun () ->
           let ctx = [("?1", var Logic "?1" 0 (tyarrow [iity] ity))] in
           let t1 = parse_metaterm ~ctx "forall A, foo (iabs A)" in
           let t2 = parse_metaterm ~ctx "forall B, foo (?1 B)" in
             meta_right_unify t1 t2 ;
             assert_pprint_equal "forall B, foo (iabs B)" t2) ;

      test_case "Meta right unify - lambda binder types must match"
        (fun () ->
           assert_raises_unify_failure
             (fun () ->
                assert_metaterm_unify
                  "x:nat \\ x = x:nat \\ x"
                  "x:i \\ x = x:i \\ x")) ;

      test_case "Meta right unify - quantified binder types must match"
        (fun () ->
           assert_raises_unify_failure
             (fun () ->
                assert_metaterm_unify
                  "forall (x:nat), poly x"
                  "forall (x:i), poly x")) ;

      test_case "Meta right unify - alpha equivalent lambdas"
        (fun () ->
           assert_metaterm_unify
             "x:nat \\ x = x:nat \\ x"
             "y:nat \\ y = y:nat \\ y") ;

      test_case "Meta right unify - failed check leaves no type bindings"
        (fun () ->
           let tv1 = fresh_tyvar () in
           let tv2 = fresh_tyvar () in
           let c1 = const "c1" ity in
           let c2 = const "c2" aty in
           let l1 = lambda [("x", tv1)] c1 in
           let l2 = lambda [("x", tv2)] c2 in
           let t1 = Eq(l1, l1) in
           let t2 = Eq(l2, l2) in
             Alcotest.check Alcotest.bool "should fail" false
               (try_meta_right_unify t1 t2) ;
             Alcotest.check Alcotest.bool "type binding leaked" true
               (eq_ty (observe_ty tv1) tv1)) ;

      test_case "tids_unifyable restores type bindings on success"
        (fun () ->
           let tv1 = fresh_tyvar () in
           let tv2 = fresh_tyvar () in
             Alcotest.check Alcotest.bool "should unify" true
               (tids_unifyable [("x", tv1)] [("x", tv2)]) ;
             Alcotest.check Alcotest.bool "type binding leaked" true
               (eq_ty (observe_ty tv1) tv1)) ;

      test_case "tids_unifyable restores partial bindings on failure"
        (fun () ->
           let tv1 = fresh_tyvar () in
           let tv2 = fresh_tyvar () in
           let natty = tybase (atybase "nat") in
             Alcotest.check Alcotest.bool "should not unify" false
               (tids_unifyable
                  [("x", tv1); ("y", natty)]
                  [("x", tv2); ("y", ity)]) ;
             Alcotest.check Alcotest.bool "type binding leaked" true
               (eq_ty (observe_ty tv1) tv1)) ;

      test_case "Meta right unify - rigid binder type rejects binding"
        (fun () ->
           assert_raises_unify_failure
             (fun () ->
                assert_metaterm_unify
                  "forall (x:A), poly x"
                  "forall (x:nat), poly x")) ;

      test_case "Meta right unify - fresh binder type may be bound"
        (fun () ->
           let tv = fresh_tyvar () in
           let natty = tybase (atybase "nat") in
           let forall_p binder_ty =
             let p = const "p" (tyarrow [binder_ty] propty) in
             let x = const "x" binder_ty in
             Binding(Forall, [("x", binder_ty)],
                     Pred(p ^^ [x], Irrelevant))
           in
             meta_right_unify (forall_p tv) (forall_p natty)) ;

      test_case "Meta right unify - fresh binder types unify pairwise"
        (fun () ->
           let tv1 = fresh_tyvar () in
           let tv2 = fresh_tyvar () in
           let forall_p binder_ty =
             let p = const "p" (tyarrow [binder_ty] propty) in
             let x = const "x" binder_ty in
             Binding(Forall, [("x", binder_ty)],
                     Pred(p ^^ [x], Irrelevant))
           in
             meta_right_unify (forall_p tv1) (forall_p tv2) ;
             Alcotest.check Alcotest.bool "binder types did not unify" true
               (eq_ty (observe_ty tv1) (observe_ty tv2))) ;

      test_case "Meta right unify - binder types unify when bodies agree"
        (fun () ->
           let tv1 = fresh_tyvar () in
           let tv2 = fresh_tyvar () in
             meta_right_unify
               (Binding(Forall, [("x", tv1)], True))
               (Binding(Forall, [("x", tv2)], True)) ;
             Alcotest.check Alcotest.bool "binder types did not unify" true
               (eq_ty (observe_ty tv1) (observe_ty tv2))) ;

      test_case "Meta right unify - failed binding unification rolls back"
        (fun () ->
           let tv1 = fresh_tyvar () in
           let tv2 = fresh_tyvar () in
           let t1 =
             Binding(Forall, [("x", tv1)],
                     Pred(const "x" tv1, Irrelevant))
           in
           let t2 =
             Binding(Forall, [("x", tv2)],
                     Pred(const "z" tv2, Irrelevant))
           in
             Alcotest.check Alcotest.bool "should fail" false
               (try_meta_right_unify t1 t2) ;
             Alcotest.check Alcotest.bool "type binding leaked" true
               (eq_ty (observe_ty tv1) tv1)) ;

      test_case "Meta right unify distinguishes Eigen vars from binders"
        (fun () ->
           let eigen_a = uvar Eigen "A" 0 in
           let left =
             arrow (Eq (eigen_a, eigen_a))
               (forall [("A", emptyty)]
                  (Pred (uconst "p" ^^ [eigen_a; uconst "A"],
                         Irrelevant)))
           in
           let logic_a = uvar Logic "?1" 0 in
           let right =
             arrow (Eq (logic_a, logic_a))
               (forall [("A", emptyty)]
                  (Pred (uconst "p" ^^ [logic_a; uconst "A"],
                         Irrelevant)))
           in
           meta_right_unify left right) ;

      test_case "Fresh raised alist with subordination"
        (fun () ->
           let tm = tybase (atybase "tm") in
           let tp = tybase (atybase "tp") in
           let t_lam = tyarrow [tp; tyarrow [tm] tm] tm in
           let sr = Subordination.update Subordination.empty t_lam in
           let sr = Subordination.close sr [atybase "tp"; atybase "tm"] in
           let support = [nominal_var "n1" tm; nominal_var "n2" tp] in
           let tids = [("X", tm); ("Y", tp)] in
             match
               fresh_raised_alist ~used:[] ~sr ~tag:Eigen ~support tids
             with
               | ([(_, rx); (_, ry)], [x'; y']) ->
                   assert_term_pprint_equal ((term_to_string x') ^ " n1 n2") rx ;
                   assert_term_pprint_equal ((term_to_string y') ^ " n2") ry ;
               | _ -> assert false
        ) ;

    ]
