(*
 * This file is part of Abella
 * Copyright (C) 2007-2026  Inria
 * See LICENSE for licensing details.
 *)

open Abella_lib
open Types
open Test_helper
open Metaterm
open Prover

let keep id = Keep (id, [])
let remove id = Remove (id, [])
let no_hints = Hint.{ vars = [] ; hyps = [] }
let hyp_hint name =
  Some Hint.[{ vars = [] ; hyps = [User name] }]
let user_alt vars hyps =
  Hint.{ vars = List.map (fun name -> User name) vars ;
         hyps = List.map (fun name -> User name) hyps }


(* Explicit proof-state harness over the immutable engine *)

let placeholder_goal = Metaterm.termobj (Term.const "placeholder" Term.propty)

let st : proof_state ref =
  State.rref (start_proof (empty_sequent placeholder_goal))

let or_fail = function
  | Result.Ok x -> x
  | Result.Error msg -> failwith msg

let focused () =
  match (!st).focused with
  | Some sq -> activate_sequent sq
  | None -> begin
      match (!st).bullets with
      | [] -> Alcotest.fail "expected a focused subgoal"
      | f :: _ ->
          failwith
            (Printf.sprintf
               "No focused subgoal. Use bullet %s to focus the next subgoal"
               f.bullet)
    end

let normalize_focused_state s =
  match s.focused with
  | None -> s
  | Some sq ->
      { s with focused = Some (normalize_sequent (activate_sequent sq)) }

let install_updated sq' = st := { !st with focused = Some sq' }

let install_branched sq subs =
  let s = push_subgoals { !st with focused = Some sq } subs in
  let s =
    match s.focused with
    | Some _ -> s
    | None -> next_subgoal s
  in
  st := normalize_focused_state s

let run_updated f = install_updated (f (focused ()))

let run_branched f =
  let sq = focused () in
  install_branched sq (f sq)

let run_delayed f =
  let sq = focused () in
  begin match f sq with
  | Solved sq' -> install_updated sq'
  | Delayed gs -> install_branched sq gs
  end

let search ?depth () =
  run_branched (fun sq ->
      or_fail
        (Prover.search !frames sq ?depth ~witness:WMagic ~handle_witness:ignore ()))

let assert_search_fails () =
  let outcome =
    try search () ; `found
    with Failure msg when msg = "Search failed" -> `failed
  in
  match outcome with
  | `failed -> ()
  | `found -> Alcotest.fail "Search unexpectedly found a proof"

let add_defs_for ids flavor clauses =
  let idtys =
    List.map (fun id -> (id, Typing.lookup_const (sign ()) id)) ids
  in
  let typarams =
    Extensions.List.unique
      (Extensions.List.flatten_map (fun (_, ty) -> Typing.get_typaram ty) idtys)
  in
  let mutual =
    List.fold_left (fun m (id, ty) -> Term.Itab.add id ty m) Term.Itab.empty idtys
  in
  let def = { flavor ; typarams ; mutual ; clauses } in
  frames := Frame.add_define ~override:true !frames def

let split_theorem_bodies t =
  List.map snd (Prover.split_theorem !frames ([], t))

let assert_n_subgoals n =
  let s = !st in
  let m =
    (match s.focused with None -> 0 | Some _ -> 1)
    + List.length s.pending
  in
  if n <> m then
    Alcotest.fail ("Expected " ^ (string_of_int n) ^ " subgoal(s), " ^
                      "but current proof state is,\n\n" ^
                        Prover.get_display s)

let assert_proof proof_function =
  proof_function () ;
  if not (is_completed !st) then
    Alcotest.fail ("Proof not completed,\n\n" ^ Prover.get_display !st)

let assert_goal goal =
  Alcotest.check Alcotest.string "strings differ" goal
    (metaterm_to_string (focused ()).goal)

let get_display () = Prover.get_display !st
let state_json () = Prover.state_json !st
let is_focused () = Option.is_some (!st).focused
let expected_bullet () =
  match (!st).bullets with
  | [] -> None
  | f :: _ -> Some f.bullet

let get_hyp name =
  match Prover.get_hyp (focused ()) name with
  | Some t -> t
  | None -> Alcotest.fail ("no such hypothesis: " ^ name)

let add_hyp ?name term =
  install_updated (Prover.add_hyp (focused ()) ?name term)
let case ?hint h =
  run_branched (fun sq ->
      or_fail (Prover.case !frames sq ?hint h))
let intros alt =
  run_updated (fun sq ->
      or_fail (Prover.intros !frames sq alt))
let split propagate =
  run_branched (fun sq ->
      or_fail (Prover.split sq propagate))
let left () =
  run_updated (fun sq ->
      or_fail (Prover.left sq))
let right () =
  run_updated (fun sq ->
      or_fail (Prover.right sq))
let exists ew =
  run_updated (fun sq ->
      or_fail (Prover.exists_tac !frames sq ew))
let apply ?depth ?hint ?(term_witness = ignore) h args ws =
  run_branched (fun sq ->
      or_fail
        (Prover.apply !frames sq ?depth ?hint ~term_witness h args ws))
let backchain ?depth ?(term_witness = ignore) h ws =
  run_branched (fun sq ->
      or_fail
        (Prover.backchain !frames sq ?depth ~term_witness h ws))
let induction ?hint ind_args =
  run_updated (fun sq ->
      or_fail
        (Prover.induction !frames sq ?hint ind_args))
let coinduction ?hint () =
  run_updated (fun sq ->
      or_fail (Prover.coinduction !frames sq ?hint ()))
let assert_hyp ?hint ?depth term =
  run_delayed (fun sq ->
      or_fail
        (Prover.assert_hyp !frames sq ?hint ?depth term))
let monotone ?hint h t =
  run_delayed (fun sq ->
      or_fail (Prover.monotone !frames sq ?hint h t))
let cut ?hint h arg =
  run_updated (fun sq ->
      or_fail (Prover.cut !frames sq ?hint h arg))
let cut_from ?hint h arg term =
  run_updated (fun sq ->
      or_fail
        (Prover.cut_from !frames sq ?hint h arg term))
let search_cut ?hint h =
  run_updated (fun sq ->
      or_fail (Prover.search_cut !frames sq ?hint h))
let inst ?hint h ws =
  run_updated (fun sq ->
      or_fail (Prover.inst !frames sq ?hint h ws))
let clear cm hs =
  run_updated (fun sq ->
      or_fail (Prover.clear sq cm hs))
let clear_duplicates () =
  install_updated (Prover.clear_duplicates (focused ()))
let abbrev ids str =
  install_updated (Prover.abbrev (focused ()) ids str)
let unabbrev ids =
  install_updated (Prover.unabbrev (focused ()) ids)
let rename xfr xto =
  run_updated (fun sq ->
      or_fail (Prover.rename !frames sq xfr xto))
let unfold clause_sel sol_sel =
  run_branched (fun sq ->
      or_fail
        (Prover.unfold !frames sq clause_sel sol_sel))
let permute_nominals ids form =
  run_updated (fun sq ->
      or_fail (Prover.permute sq ids form))
let rewrite ?hint ?(dir = Left_to_right) ?(occs = [])
    ?(target = Rewrite_goal) eq =
  run_updated (fun sq ->
      or_fail (Prover.rewrite sq ?hint dir eq occs target))
let saturate ?hint ?depth lemmas =
  run_branched (fun sq ->
      or_fail
        (Prover.saturate !frames sq ?hint ?depth lemmas))

let compute ?hint ?gas hs =
  run_branched (fun sq ->
      or_fail
        (Compute.compute !frames sq ?hint ?gas hs))

(* Mirror [Driver.eval_tac] on [Try]: recover to a no-op on [Error]. *)
let try_compute ?hint ?gas hs =
  let sq = focused () in
  let snap = State.snapshot () in
  begin match Compute.compute !frames sq ?hint ?gas hs with
  | Ok subs -> install_branched sq subs
  | Error _ -> State.reload snap
  end

(* Mirror [Driver.repeat_tac]: iterate until the first [Error]. *)
let repeat_compute ?(limit = 5) hs =
  let rec loop n =
    if n <= 0 then Alcotest.fail "repeat_compute exceeded limit"
    else
      let snap = State.snapshot () in
      begin match Compute.compute !frames (focused ()) hs with
      | Error _ -> State.reload snap
      | Ok subs ->
          install_branched (focused ()) subs ;
          loop (n - 1)
      end
  in
  loop limit
let skip () =
  let s = !st in
  match s.focused with
  | None -> ignore (focused ())
  | Some sq ->
      st := { s with skip_seen = true } ;
      install_branched sq (Prover.skip sq)
let bullet b =
  st :=
    normalize_focused_state
      (or_fail (Prover.bullet !st b))
let subgoal_spec alt =
  run_updated (fun sq ->
      or_fail (Prover.subgoal_spec sq alt))
let start_proof () = st := { !st with skip_seen = false ; bullets = [] }

let initial_bind_state = Term.get_bind_state ()
let initial_frames = !frames

let setup_prover ?(clauses=[])
    ?(goal="") ?(lemmas=[]) () =
  State.Undo.set_enabled true ;
  State.Undo.reset () ;
  Term.set_bind_state initial_bind_state ;
  frames := initial_frames ;
  if clauses <> [] then begin
    let spec : Frame.spec_state = {
      can_read = false ;
      spec_sign = Frame.sign_of_stack !frames ;
      spec_clauses = clauses ;
      clauses ;
      clause_map = Term.Itab.empty ;
      imported = Term.Iset.empty ;
    } in
    frames := Frame.set_spec !frames (Frame.get_sr !frames) spec
  end ;
  let goal =
    if goal = "" then parse_metaterm "true" else freshen goal
  in
  st := Prover.start_proof
      (theorem (empty_sequent placeholder_goal) goal) ;
  frames :=
    List.fold_left
      (fun fr (name, body) ->
        Frame.add_lemma ~override:true fr name [] (parse_metaterm body) Finished)
      !frames lemmas

let tests =
  suite "Prover" [
      test_case "New variables added to context"
        (fun () ->
           setup_prover ()
             ~clauses:eval_clauses ;

           add_hyp (freshen "{eval A B}") ;
           case (remove "H1") ;
           Alcotest.check Alcotest.bool
             "R should be added to variable list" true
             (List.mem_assoc "R" (focused ()).vars)
        ) ;

      test_case "Intros should raise over support"
        (fun () ->
           setup_prover ()
             ~goal:"forall L, rel1 n1 L" ;

           intros no_hints ;
           assert_goal "rel1 n1 (L n1)"
        ) ;

      test_case "Intros on multiple nabla variables"
        (fun () ->
           setup_prover ()
             ~goal:"nabla (x:i) y, x = y" ;

           intros no_hints ;
           assert_goal "n1 = n2"
        ) ;

      test_case "Assert test"
        (fun () ->
           setup_prover ()
             ~goal:"{a}" ;

           assert_hyp (parse_umetaterm "{b}") ;
           assert_n_subgoals 2 ;

           assert_pprint_equal "{b}" (focused ()).goal ;
           skip () ;
           assert_n_subgoals 1 ;

           assert_pprint_equal "{a}" (focused ()).goal ;
           match (focused ()).hyps with
             | [h] -> assert_pprint_equal "{b}" h.term
             | _ -> Alcotest.fail "Expected one hypothesis"
        ) ;

      test_case "Monotone test"
        (fun () ->
           setup_prover () ;

           add_hyp (freshen "{L, E |- conc A}*") ;

           monotone (keep "H1") (parse_uterm "a :: b :: nil") ;

           assert_n_subgoals 2 ;
           assert_pprint_equal
             "forall X, member X (E :: L) -> member X (a :: b :: nil)"
             (focused ()).goal ;

           skip () ;
           assert_n_subgoals 1 ;
           match (focused ()).hyps with
             | [_; h] ->
                 assert_pprint_equal "{b, a |- conc A}*" h.term
             | _ -> Alcotest.fail "Expected two hypotheses"
        ) ;

      test_case "Split test"
        (fun () ->
           setup_prover ()
             ~goal:"{A} /\\ {B}" ;

           split false ;
           assert_n_subgoals 2 ;

           assert_pprint_equal "{A}" (focused ()).goal ;

           skip () ;
           match (focused ()).hyps with
             | [] -> assert_pprint_equal "{B}" (focused ()).goal
             | _ -> Alcotest.fail "Expected no hypotheses"
        ) ;

      test_case "SplitStar test"
        (fun () ->
           setup_prover ()
             ~goal:"{A} /\\ {B}" ;

           split true ;
           assert_n_subgoals 2 ;

           assert_pprint_equal "{A}" (focused ()).goal ;

           skip () ;
           match (focused ()).hyps with
             | [h] ->
                 assert_pprint_equal "{A}" h.term ;
                 assert_pprint_equal "{B}" (focused ()).goal
             | _ -> Alcotest.fail "Expected one hypothesis"
        ) ;

      test_case "Split many test"
        (fun () ->
           setup_prover ()
             ~goal:"({A} /\\ {B}) /\\ ({C} /\\ {D})" ;

           split false ;
           assert_n_subgoals 4 ;

           assert_pprint_equal "{A}" (focused ()).goal ;
           skip () ;
           assert_pprint_equal "{B}" (focused ()).goal ;
           skip () ;
           assert_pprint_equal "{C}" (focused ()).goal ;
           skip () ;
           assert_pprint_equal "{D}" (focused ()).goal
        ) ;

      test_case "SplitStar many test"
        (fun () ->
           setup_prover ()
             ~goal:"{A} /\\ {B} /\\ {C}" ;

           split true ;
           assert_n_subgoals 3 ;

           assert_pprint_equal "{A}" (focused ()).goal ;

           skip () ;
           begin match (focused ()).hyps with
             | [h] ->
                 assert_pprint_equal "{A}" h.term ;
                 assert_pprint_equal "{B}" (focused ()).goal
             | _ -> Alcotest.fail "Expected one hypothesis"
           end ;

           skip () ;
           begin match (focused ()).hyps with
             | [h1; h2] ->
                 assert_pprint_equal "{A}" h1.term ;
                 assert_pprint_equal "{B}" h2.term ;
                 assert_pprint_equal "{C}" (focused ()).goal
             | _ -> Alcotest.fail "Expected two hypotheses"
           end
        ) ;

      test_case "Needless split"
        (fun () ->
           setup_prover ()
             ~goal:"{A}" ;

           Alcotest.check_raises "Needless use of split"
             (Failure "Needless use of split")
             (fun () -> ignore (split false))
        ) ;

      test_case "Exists test"
        (fun () ->
           setup_prover ()
             ~goal:"exists A, foo A" ;

           exists (ETerm (parse_uterm "t1")) ;

           assert_pprint_equal "foo t1" (focused ()).goal) ;

      test_case "Obligations from apply should be added as subgoals"
        (fun () ->
           setup_prover ()
             ~goal:"baz B" ;

           add_hyp
             (freshen ("forall A, foo A -> bar A -> baz A")) ;
           add_hyp (freshen "foo B") ;

           assert_n_subgoals 1 ;

           apply (keep "H1") (List.map keep ["H2"; "_"]) [] ;
           assert_n_subgoals 2 ;
           assert_pprint_equal "bar B" (focused ()).goal ;

           skip () ;
           assert_n_subgoals 1 ;
           assert_pprint_equal "baz B" (focused ()).goal ;
        );

      test_case "Apply should trigger case analysis"
        (fun () ->
           setup_prover () ;

           add_hyp (freshen "forall A, foo A -> bar A /\\ baz A") ;
           add_hyp (freshen "foo B") ;

           apply (keep "H1") (List.map keep ["H2"]) [] ;
           assert_pprint_equal "bar B" (get_hyp "H3") ;
           assert_pprint_equal "baz B" (get_hyp "H4") ;
        );

      test_case "Cases should not consume fresh hyp names"
        (fun () ->
           setup_prover ()
             ~clauses:eval_clauses
             ~goal:"forall P V, {typeof P V} -> {typeof P V}" ;

           intros no_hints ;
           case (keep "H1") ;
           assert_n_subgoals 2 ;
           Alcotest.check (Alcotest.list Alcotest.string) "string lists differ" ["H1"; "H2"]
             (List.map (fun h -> h.id) (focused ()).hyps) ;

           search () ;
           assert_n_subgoals 1 ;

           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H2"; "H3"] (List.map (fun h -> h.id) (focused ()).hyps)
        ) ;

      test_case "Skip should remove current subcase"
        (fun () ->
           setup_prover ()
             ~clauses:eval_clauses
             ~goal:"forall P V, {typeof P V} -> {typeof P V}" ;

           intros no_hints ;
           case (remove "H1") ;
           assert_n_subgoals 2 ;

           skip () ;
           assert_n_subgoals 1 ;
        ) ;

      test_case "Add example (lemmas)"
        (fun () ->
           let addition_clauses = parse_clauses "
             add z N N.
             add (s A) B (s C) :- add A B C.
             nat z.
             nat (s N) :- nat N."
           in
             setup_prover ()
               ~clauses:addition_clauses
               ~goal:"forall A B C, {nat B} -> {add A B C} -> {add B A C}"
               ~lemmas:[
                 ("base", "forall N, {nat N} -> {add N z N}") ;
                 ("step", "forall A B C, {add A B C} -> {add A (s B) (s C)}")] ;

             assert_proof
               (fun () ->
                  induction [Pos 2] ;
                  intros no_hints ;
                  case (remove "H2") ;
                  assert_n_subgoals 2 ;

                  apply (keep "base") (List.map keep ["H1"]) [] ;
                  search () ;
                  assert_n_subgoals 1 ;

                  apply (keep "IH") (List.map keep ["H1"; "H3"]) [] ;
                  apply (keep "step") (List.map keep ["H4"]) [] ;
                  search () ;
               )
        ) ;

      test_case "Get lemma should reject instantiation with prop"
        (fun () ->
           setup_prover () ;
           frames :=
             Frame.add_lemma !frames "bad" ["A"]
               (parse_metaterm "forall (x:A), poly x") Types.Finished ;
           Alcotest.check_raises
             "Explicit instantiation with prop"
             (Failure "Type argument bad may not contain prop")
             (fun () ->
                ignore (or_fail
                          (Prover.get_lemma !frames ~tys:[Some Term.propty] "bad"))) ;
           Alcotest.check_raises
             "Explicit instantiation with type containing prop"
             (Failure "Type argument bad may not contain prop")
             (fun () ->
                ignore (or_fail
                          (Prover.get_lemma !frames
                             ~tys:[Some (Term.tyarrow [Term.propty] Term.propty)]
                             "bad"))) ;
           ignore (or_fail
                     (Prover.get_lemma !frames ~tys:[Some ity] "bad"))
        ) ;

      test_case "Undo should restore previous save state"
        (fun () ->
           setup_prover ()
             ~clauses:eval_clauses
             ~goal:"forall P V T, {eval P V} -> {typeof P T} -> {typeof V T}" ;

           induction [Pos 1] ;
           intros no_hints ;
           assert_n_subgoals 1 ;

           State.Undo.push () ;
           case (remove "H1") ;
           assert_n_subgoals 2 ;

           State.Undo.undo () ;
           assert_n_subgoals 1 ;

           case (remove "H1") ;
           assert_n_subgoals 2 ;
        ) ;

      test_case "Inst should error on vacuous"
        (fun () ->
           setup_prover ()
             ~goal:"{b}" ;

           add_hyp (freshen "{a}") ;
           Alcotest.match_raises "Vacuous instantiation"
             (function
               | Failure msg ->
                   String.starts_with ~prefix:"Nominal constant n1" msg
               | _ -> false)
             (fun () -> ignore (inst (keep "H1") [("n1", (parse_uterm "t1"))]))
        ) ;

      test_case "Proving OR"
        (fun () ->
           let clauses = parse_clauses "p1 t1. p1 t2. eq X X." in

             setup_prover ()
               ~clauses:clauses
               ~goal:"forall X, {p1 X} -> {eq X t1} \\/ {eq X t2}" ;

             assert_proof
               (fun () ->
                  induction [Pos 1] ;
                  intros no_hints ;

                  case (remove "H1") ;
                  assert_n_subgoals 2 ;

                  search () ;
                  assert_n_subgoals 1 ;

                  search () ;
               )
        ) ;

      test_case "OR on left side of arrow"
        (fun () ->
           let clauses = parse_clauses "p1 t1. p1 t2. eq X X." in

             setup_prover ()
               ~clauses:clauses
               ~goal:"forall X, {eq X t1} \\/ {eq X t2} -> {p1 X}" ;

             assert_proof
               (fun () ->
                  intros no_hints ;
                  case (remove "H1") ;
                  assert_n_subgoals 2 ;

                  case (remove "H2") ;
                  search () ;
                  assert_n_subgoals 1 ;

                  case (remove "H2") ;
                  search () ;
               )
        ) ;

      test_case "Using IH with OR"
        (fun () ->
           let clauses = parse_clauses
             ("nat z. nat (s X) :- nat X. " ^
                "even z. even (s X) :- odd X. " ^
                "odd (s z). odd (s X) :- even X.") in

             setup_prover ()
               ~clauses:clauses
               ~goal:"forall X, {nat X} -> {even X} \\/ {odd X}" ;

             assert_proof
               (fun () ->
                  induction [Pos 1] ;
                  intros no_hints ;

                  case (remove "H1") ;
                  assert_n_subgoals 2 ;

                  search () ;
                  assert_n_subgoals 1 ;

                  apply (keep "IH") (List.map keep ["H2"]) [] ;
                  case (remove "H3") ;
                  assert_n_subgoals 2 ;

                  search () ;
                  assert_n_subgoals 1 ;

                  search () ;
               )
        ) ;

      test_case "Toplevel logic variable should produce error in apply"
        (fun () ->
           setup_prover () ;

           add_hyp (freshen "forall A, {a} -> bar A") ;
           add_hyp (freshen "{a}") ;

           try
             apply (keep "H1") (List.map keep ["H2"]) [] ;
             Alcotest.fail ("Logic variable did not produce error\n\n" ^
                               get_display ())
           with
             | Failure msg
               when String.starts_with ~prefix:"Found logic variable at toplevel"
                      msg -> ()
        ) ;

      test_case "Search should not find the inductive hypothesis"
        (fun () ->
           setup_prover ()
             ~goal:"forall X, {p1 X} -> {p2 X}" ;

           induction [Pos 1] ;
           assert_search_fails ()
        );

      test_case "Search should not find complex co-inductive hypothesis"
        (fun () ->
           setup_prover ()
             ~goal:"forall X, foo X -> bar X" ;

           add_defs_for ["bar"] Types.CoInductive
             (parse_defs "bar X := bar X.") ;

           coinduction () ;
           assert_search_fails ()
        );

      test_case "Search should find simple co-inductive hypothesis"
        (fun () ->
           setup_prover ()
             ~goal:"bar X" ;

           add_defs_for ["bar"] Types.CoInductive
             (parse_defs "bar X := bar X.") ;

           assert_proof
             (fun () ->
                coinduction () ;
                search ())
        );

      test_case "Apply should not work with IH as argument"
        (fun () ->
           setup_prover ()
             ~lemmas:[("lem", "(forall X, foo X -> bar X) -> {a}")]
             ~goal:"forall X, foo X -> bar X" ;

           add_defs_for ["foo"] Types.Inductive
             (parse_defs "foo X := foo X.") ;

           induction [Pos 1] ;
           Alcotest.match_raises "expected exception" (fun _ -> true)
             (fun () -> ignore (apply (keep "lem") (List.map keep ["IH"]) [])) ;
        );

      test_case "Apply should not work with CH as argument"
        (fun () ->
           setup_prover ()
             ~lemmas:[("lem", "(forall X, foo X -> bar X) -> {a}")]
             ~goal:"forall X, foo X -> bar X" ;

           add_defs_for ["bar"] Types.CoInductive
             (parse_defs "bar X := bar X.") ;

           coinduction () ;
           Alcotest.match_raises "expected exception" (fun _ -> true)
             (fun () -> ignore (apply (keep "lem") (List.map keep ["CH"]) [])) ;
        );

      test_case "Apply should not work with coinductively restricted argument"
        (fun () ->
           setup_prover ()
             ~lemmas:[("lem", "forall X, foo X -> bar X")]
             ~goal:"forall X, foo X + -> bar X" ;

           intros no_hints ;
           Alcotest.match_raises "expected exception" (fun _ -> true)
             (fun () -> ignore (apply (keep "lem") (List.map keep ["H1"]) [])) ;
        );

      test_case "Case-analysis with nabla in the head, two in a row"
        (fun () ->
           setup_prover ()
             ~goal:"forall X Y, foo X -> foo Y -> \
                          (X = Y \\/ (X = Y -> false))" ;

           add_defs_for ["foo"] Types.Inductive
             (parse_defs "nabla x, foo x.") ;

           assert_proof
             (fun () ->
                intros no_hints ;
                case (remove "H1") ;
                assert_n_subgoals 1 ;

                case (remove "H2") ;
                assert_n_subgoals 2 ;

                right () ;
                intros no_hints ;
                case (remove "H3") ;
                assert_n_subgoals 1 ;

                search ()
             )
        ) ;

      test_case "Induction within coinduction should fail"
        (fun () ->
           setup_prover ()
             ~goal:"forall X, foo X -> bar X" ;

           add_defs_for ["foo"] Types.Inductive
             (parse_defs "foo X := foo X.") ;
           add_defs_for ["bar"] Types.CoInductive
             (parse_defs "bar X := bar X.") ;

           coinduction () ;
           Alcotest.check_raises
             "Induction within coinduction is not allowed"
             (Failure "Induction within coinduction is not allowed")
             (fun () -> ignore (induction [Pos 1])) ;
        ) ;


      test_case "Coinduction within induction should fail"
        (fun () ->
           setup_prover ()
             ~goal:"forall X, foo X -> bar X" ;

           add_defs_for ["foo"] Types.Inductive
             (parse_defs "foo X := foo X.") ;
           add_defs_for ["bar"] Types.CoInductive
             (parse_defs "bar X := bar X.") ;

           induction [Pos 1] ;
           Alcotest.check_raises
             "Coinduction within induction is not allowed"
             (Failure "Coinduction within induction is not allowed")
             (fun () -> ignore (coinduction ())) ;
        ) ;

      test_case "Huet's unification example"
        (fun () ->
           setup_prover ()
             ~goal:"forall F X, F (F X) = r1 (r1 t1) ->
                      (F = x1\\r1 (r1 t1)) \\/
                      (F = x1\\r1 x1 /\\ X = t1) \\/
                      (F = x1\\x1 /\\ X = r1 (r1 t1))" ;

           assert_proof
             (fun () ->
                intros no_hints ;
                case (remove "H1") ;
                assert_n_subgoals 2 ;

                case (remove "H2") ;
                assert_n_subgoals 3 ;

                case (remove "H3") ;
                assert_n_subgoals 3 ;
                search () ;
                assert_n_subgoals 2 ;

                search () ;
                assert_n_subgoals 1 ;

                search () ;
             );
        ) ;

      test_case "Split theorem"
        (fun () ->
           let t =
             parse_metaterm
               ("forall X, foo X -> " ^
                  "(forall Y, nabla Z, bar Y -> bar Z) /\\" ^
                  "(forall W, baz W)")
           in
             match split_theorem_bodies t with
               | [t1; t2] ->
                   assert_pprint_equal
                     "forall X Y, nabla Z, foo X -> bar Y -> bar Z" t1 ;
                   assert_pprint_equal
                     "forall X W, foo X -> baz W" t2 ;
               | ts -> Alcotest.check Alcotest.int "ints differ" 2 (List.length ts)
        );

      test_case "Split with raising"
        (fun () ->
           let t =
             parse_metaterm
               ("forall X, nabla Z, rel1 X Z -> " ^
                  "(forall Y, nabla Z', rel2 Y Z') /\\" ^
                  "(forall W, foo W)")
           in
             match split_theorem_bodies t with
               | [t1; t2] ->
                   assert_pprint_equal
                     "forall X Y, nabla Z Z', rel1 X Z -> rel2 (Y Z) Z'" t1 ;
                   assert_pprint_equal
                     "forall X W, nabla Z, rel1 X Z -> foo (W Z)" t2 ;
               | ts -> Alcotest.check Alcotest.int "ints differ" 2 (List.length ts)
        );

      test_case "Split with raising (types test)"
        (fun () ->
           let t = parse_metaterm "nabla (Z1:tm) (Z2:ty), forall Y, foo Y" in
             match split_theorem_bodies t with
               | [t1] ->
                   assert_pprint_equal
                     "forall Y, nabla Z1 Z2, foo (Y Z1 Z2)" t1 ;
                   begin match t1 with
                     | Binding(Forall, [(_, ty)], _) ->
                         assert_ty_pprint_equal "tm -> ty -> i" ty ;
                     | _ -> assert false
                   end
               | ts -> Alcotest.check Alcotest.int "ints differ" 1 (List.length ts)
        );

      test_case "Split with raising and subordination"
        (fun () ->
           let t =
             parse_metaterm "nabla (x:sr_a) (y:sr_b), forall A B, sr_a_b A B"
           in
             match split_theorem_bodies t with
               | [t1] ->
                   assert_pprint_equal
                     "forall A B, nabla x y, sr_a_b (A x) (B x y)" t1 ;
               | ts -> Alcotest.check Alcotest.int "ints differ" 1 (List.length ts)
        );

      test_case "Intros should use subordination information"
        (fun () ->
             setup_prover ()
               ~goal:"nabla x y, forall X Y, sr_a_b x y -> sr_a_b X Y" ;

             intros no_hints ;
             assert_goal "sr_a_b (X n1) (Y n2 n1)" ;
        );

      test_case "Should not be able to close built-in types"
        (fun () ->
           let should_not_close name msg aty =
             Alcotest.check_raises
               ("Cannot close " ^ name)
               (Failure ("Cannot close " ^ msg))
               (fun () ->
                  ignore (Prover.close_types !frames [aty]))
           in
             should_not_close Reserved.o Reserved.o Term.oaty ;
             should_not_close "olist" "list o" Term.olistaty ;
             should_not_close Reserved.prop Reserved.prop Term.propaty ;
        );

      test_case "Saturate should add consequences as hypotheses"
        (fun () ->
           setup_prover ()
             ~goal:"false"
             ~lemmas:[("p12", "forall X, foo X -> bar X")] ;

           add_hyp (freshen "foo t1") ;
           saturate ["p12"] ;

           assert_n_subgoals 1 ;
           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H2"] (List.map (fun h -> h.id) (focused ()).hyps) ;
           assert_pprint_equal "bar t1" (get_hyp "H2")
        ) ;

      test_case "Saturate should default depth to 1"
        (fun () ->
           setup_prover ()
             ~goal:"false"
             ~lemmas:[
               ("p12", "forall X, foo X -> bar X") ;
               ("pstep", "forall X, foo X -> foo (r1 X)")] ;

           add_hyp (freshen "foo t1") ;
           saturate ["p12"; "pstep"] ;

           assert_n_subgoals 1 ;
           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H2"; "H3"] (List.map (fun h -> h.id) (focused ()).hyps) ;
           assert_pprint_equal "bar t1" (get_hyp "H2") ;
           assert_pprint_equal "foo (r1 t1)" (get_hyp "H3")
        ) ;

      test_case "Saturate should count only the rightmost lemma toward depth"
        (fun () ->
           setup_prover ()
             ~goal:"false"
             ~lemmas:[
               ("p12", "forall X, foo X -> bar X") ;
               ("p23", "forall X, bar X -> baz X")] ;

           add_hyp (freshen "foo t1") ;
           saturate ~depth:1 ["p12"; "p23"] ;

           assert_n_subgoals 1 ;
           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H2"; "H3"] (List.map (fun h -> h.id) (focused ()).hyps) ;
           assert_pprint_equal "bar t1" (get_hyp "H2") ;
           assert_pprint_equal "baz t1" (get_hyp "H3")
        ) ;

      test_case "Saturate should stop after the rightmost lemma spends depth"
        (fun () ->
           setup_prover ()
             ~goal:"false"
             ~lemmas:[
               ("p12", "forall X, foo X -> bar X") ;
               ("pstep", "forall X, foo X -> foo (r1 X)")] ;

           add_hyp (freshen "foo t1") ;
           saturate ~depth:1 ["p12"; "pstep"] ;

           assert_n_subgoals 1 ;
           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H2"; "H3"] (List.map (fun h -> h.id) (focused ()).hyps) ;
           assert_pprint_equal "bar t1" (get_hyp "H2") ;
           assert_pprint_equal "foo (r1 t1)" (get_hyp "H3")
        ) ;

      test_case "Saturate should use hypotheses as lemmas"
        (fun () ->
           setup_prover () ~goal:"false" ;

           add_hyp (freshen "forall X, foo X -> bar X") ;
           add_hyp (freshen "foo t1") ;
           saturate ["H1"] ;

           assert_n_subgoals 1 ;
           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H2"; "H3"] (List.map (fun h -> h.id) (focused ()).hyps) ;
           assert_pprint_equal "bar t1" (get_hyp "H3")
        ) ;

      test_case "Saturate should not release non-ground formulas"
        (fun () ->
           setup_prover ()
             ~goal:"false"
             ~lemmas:[("ng", "forall X, bar X")] ;

           saturate ["ng"] ;

           assert_n_subgoals 1 ;
           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             [] (List.map (fun h -> h.id) (focused ()).hyps)
        ) ;

      test_case "Clear should remove duplicate hypotheses"
        (fun () ->
           setup_prover () ;

           add_hyp (freshen "foo t1") ;
           add_hyp (freshen "foo t1") ;
           add_hyp (freshen "{a}") ;
           add_hyp (freshen "{a}") ;

           clear_duplicates () ;

           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             ["H1"; "H3"; "H4"] (List.map (fun h -> h.id) (focused ()).hyps)
        ) ;

      test_case "Skip should mark the proof as unfinished"
        (fun () ->
           setup_prover () ~goal:"true /\\ true" ;

           split false ;
           start_proof () ;
           skip () ;
           search () ;
           Alcotest.check Alcotest.bool
             "proof should be unfinished" true
             (is_completed !st && (!st).skip_seen)
        ) ;

      test_case "Start proof should reset the skipped status"
        (fun () ->
           setup_prover () ~goal:"true" ;

           start_proof () ;
           search () ;
           Alcotest.check Alcotest.bool
             "proof should be finished" true
             (is_completed !st && not (!st).skip_seen)
        ) ;

      test_case "Lemma tags should be tracked"
        (fun () ->
           setup_prover ()
             ~lemmas:[("done", "true")] ;

           let get_tag name =
             match Frame.get_lemma !frames name with
             | Some (_, _, fin) -> fin
             | None ->
                 failwith ("Could not find theorem named " ^
                           Printf.sprintf "%S" name)
           in
           Alcotest.check Alcotest.bool "default tag should be finished"
             true (get_tag "done" = Finished) ;

           frames :=
             Frame.add_lemma !frames "skipped" []
               (parse_metaterm "true") Unfinished ;
           Alcotest.check Alcotest.bool "explicit tag should be kept"
             true (get_tag "skipped" = Unfinished) ;

           Alcotest.check_raises "unknown lemma should fail"
             (Failure "Could not find theorem named \"unknown\"")
             (fun () -> ignore (get_tag "unknown"))
        ) ;

      test_case "State JSON should describe the sequent"
        (fun () ->
           setup_prover () ~goal:"{a}" ;

           add_hyp (freshen "{b}") ;
           let fields =
             match state_json () with
             | `Assoc fields -> fields
             | _ -> Alcotest.fail "State JSON should be an object"
           in
           let field name =
             try List.assoc name fields
             with Not_found -> Alcotest.fail ("Missing field " ^ name)
           in
           let string_field name =
             match field name with
             | `String s -> s
             | _ -> Alcotest.fail ("Field " ^ name ^ " should be a string")
           in
           let int_field name =
             match field name with
             | `Int n -> n
             | _ -> Alcotest.fail ("Field " ^ name ^ " should be an integer")
           in
           Alcotest.check Alcotest.string "goal differs" "{a}"
             (string_field "goal") ;
           Alcotest.check Alcotest.string "name differs" ""
             (string_field "name") ;
           Alcotest.check Alcotest.int "subgoal count differs" 0
             (int_field "more") ;
           Alcotest.check Alcotest.string "hyps differ" {|[["H1","{b}"]]|}
             (Extensions.Json.to_string (field "hyps")) ;
           Alcotest.check Alcotest.string "vars differ" "[]"
             (Extensions.Json.to_string (field "vars"))
        ) ;

      test_case "State JSON should describe subgoals"
        (fun () ->
           setup_prover () ~goal:"{a} /\\ {b}" ;

           split false ;

           match state_json () with
           | `Assoc fields ->
               let string_field name =
                 match List.assoc name fields with
                 | `String s -> s
                 | _ ->
                     Alcotest.fail (name ^ " should be a string")
               in
               let int_field name =
                 match List.assoc name fields with
                 | `Int n -> n
                 | _ ->
                     Alcotest.fail (name ^ " should be an integer")
               in
               Alcotest.check Alcotest.string "name differs" "1"
                 (string_field "name") ;
               Alcotest.check Alcotest.int "subgoal count differs" 1
                 (int_field "more") ;
               Alcotest.check Alcotest.string "goal differs" "{a}"
                 (string_field "goal")
           | _ -> Alcotest.fail "State JSON should be an object"
        ) ;

      test_case "Backchain should discharge obligations by search"
        (fun () ->
           setup_prover () ~goal:"baz B" ;

           add_hyp (freshen "forall A, foo A -> baz A") ;
           add_hyp (freshen "foo B") ;

           assert_proof
             (fun () -> backchain (keep "H1") [])
        ) ;

      test_case "Backchain should leave unsolved obligations as subgoals"
        (fun () ->
           setup_prover () ~goal:"baz B" ;

           add_hyp (freshen "forall A, foo A -> baz A") ;

           backchain (keep "H1") [] ;

           assert_n_subgoals 1 ;
           assert_goal "foo B"
        ) ;

      test_case "Cut should add the cut formula as a hypothesis"
        (fun () ->
           setup_prover () ~goal:"{b}" ;

           add_hyp (freshen "{a |- b}") ;
           add_hyp (freshen "{a}") ;

           cut (keep "H1") (keep "H2") ;

           assert_pprint_equal "{b}" (get_hyp "H3")
        ) ;

      test_case "Search cut should remove provable context items"
        (fun () ->
           setup_prover ()
             ~clauses:(parse_clauses "p1 t1.")
             ~goal:"{a}" ;

           add_hyp (freshen "{p1 t1, p2 t1 |- a}") ;
           search_cut (keep "H1") ;

           assert_pprint_equal "{p2 t1 |- a}" (get_hyp "H2")
        ) ;

      test_case "Cut from should replace the cut term with the context"
        (fun () ->
           setup_prover () ~goal:"{c}" ;

           add_hyp (freshen "{a, b |- c}") ;
           add_hyp (freshen "{d |- b}") ;

           cut_from (keep "H1") (keep "H2") (parse_uterm "b") ;

           assert_pprint_equal "{d, a |- c}" (get_hyp "H3")
        ) ;

      test_case "Abbrev should apply to several hypotheses"
        (fun () ->
           setup_prover () ;

           add_hyp (freshen "{a}") ;
           add_hyp (freshen "{b}") ;

           abbrev (Term.Iset.of_list ["H1"; "H2"]) "both" ;
           Alcotest.check Alcotest.bool "both should be abbreviated" true
             (List.for_all
                (fun h -> h.abbrev = Some "both") (focused ()).hyps) ;

           unabbrev (Term.Iset.of_list ["H1"]) ;
           match (focused ()).hyps with
           | [h1; h2] ->
               Alcotest.check Alcotest.bool "H1 should be unabbreviated"
                 true (h1.abbrev = None) ;
               Alcotest.check Alcotest.bool "H2 should stay abbreviated"
                 true (h2.abbrev = Some "both")
           | _ -> Alcotest.fail "Expected two hypotheses"
        ) ;

      test_case "Monotone should honor a hypothesis name hint"
        (fun () ->
           setup_prover () ;

           add_hyp (freshen "{L, E |- conc A}*") ;

           monotone ?hint:(hyp_hint "M") (keep "H1")
             (parse_uterm "a :: b :: nil") ;

           assert_n_subgoals 2 ;
           skip () ;
           assert_n_subgoals 1 ;
           match (focused ()).hyps with
           | [_; h] ->
               Alcotest.check Alcotest.string "hypothesis name differs"
                 "M" h.id ;
               assert_pprint_equal "{b, a |- conc A}*" h.term
           | _ -> Alcotest.fail "Expected two hypotheses"
        ) ;

      test_case "Apply should respect an explicit search depth"
        (fun () ->
           setup_prover ()
             ~clauses:(parse_clauses "foo t1.")
             ~goal:"bar t1" ;

           add_hyp (freshen "forall X, foo X -> bar X") ;

           apply ~depth:0 (keep "H1") (List.map keep ["_"])
             [("X", parse_uterm "t1")] ;

           assert_n_subgoals 2 ;
           assert_goal "foo t1"
        ) ;

      test_case "Clear should extrude a hypothesis into the goal"
        (fun () ->
           setup_prover () ~goal:"{b}" ;

           add_hyp (freshen "{a}") ;

           clear Clear_extro ["H1"] ;

           Alcotest.check (Alcotest.list Alcotest.string) "hypotheses"
             [] (List.map (fun h -> h.id) (focused ()).hyps) ;
           assert_goal "{a} -> {b}"
        ) ;

      test_case "Split theorem should allow repeated binder names"
        (fun () ->
           let t =
             parse_metaterm
               ("(forall (A:i), A = A) -> " ^
                  "(forall (A:i), A = A) /\\ " ^
                  "(forall (A:i), A = A)")
           in
           match split_theorem_bodies t with
           | [t1; t2] ->
               assert_pprint_equal
                 "forall A, (forall A, A = A) -> A = A" t1 ;
               assert_pprint_equal
                 "forall A, (forall A, A = A) -> A = A" t2
           | ts ->
               Alcotest.check Alcotest.int "ints differ" 2
                 (List.length ts)
        ) ;

      test_case "Search should not lower eigenvariable timestamps"
        (fun () ->
           setup_prover ()
             ~goal:"forall (v:i), exists y, \
                      forall u, v = r1 u -> y = u" ;

           assert_search_fails ()
        ) ;

      test_case "Apply should avoid capture of sequent variables"
        (fun () ->
           setup_prover ()
             ~goal:"forall (E':i), true"
             ~lemmas:[
               ("foo",
                "forall (E:i), (E = E) -> \
                 (forall E', E = E' -> true) -> true")] ;

           assert_proof
             (fun () ->
                start_proof () ;
                intros no_hints ;
                assert_hyp (parse_umetaterm "E' = E'") ;
                assert_hyp (parse_umetaterm "forall Y, E' = Y -> true") ;
                apply (keep "foo") (List.map keep ["H1"; "_"]) [] ;
                apply (keep "foo") (List.map keep ["_"; "H2"]) [] ;
                apply (keep "foo") (List.map keep ["H1"; "H2"]) [] ;
                search ())
        ) ;

      test_case "Apply keeps with-binder name when sequent var is not free"
        (fun () ->
           setup_prover ()
             ~goal:"forall (t:i), foo t -> bar t"
             ~lemmas:[
               ("myih",
                "forall (X:i), foo X -> forall (t:i), bar t")] ;

           assert_proof
             (fun () ->
                start_proof () ;
                intros no_hints ;
                apply (keep "myih") (List.map keep ["H1"]) [] ;
                assert_pprint_equal "forall t, bar t" (get_hyp "H2") ;
                apply (keep "H2") [] [("t", parse_uterm "t")] ;
                search ())
        ) ;

      test_case "Apply with clause keeps with-binder name"
        (fun () ->
           setup_prover ()
             ~goal:"forall (t:i), foo t -> bar t"
             ~lemmas:[
               ("myih",
                "forall (X:i), foo X -> forall (t:i), bar t")] ;

           assert_proof
             (fun () ->
                start_proof () ;
                intros no_hints ;
                apply (keep "myih") (List.map keep ["H1"])
                  [("X", parse_uterm "t")] ;
                assert_pprint_equal "forall t, bar t" (get_hyp "H2") ;
                apply (keep "H2") [] [("t", parse_uterm "t")] ;
                search ())
        ) ;

      test_case "Intros keeps binder when Eigen var is not free in scope"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i), foo X -> \
                    (forall (t:i), bar t) -> bar X" ;

           intros (user_alt ["t"] []) ;
           assert_pprint_equal "forall t, bar t" (get_hyp "H2")
        ) ;

      test_case "Intros renames binder when Eigen var occurs in scope"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i), foo X -> \
                    (forall (t:i), foo X) -> bar X" ;

           intros (user_alt ["t"] []) ;
           assert_pprint_equal "forall t1, foo t" (get_hyp "H2")
        ) ;

      test_case "Case analysis should preserve the lambda prefix"
        (fun () ->
           setup_prover () ;
           process_top_command "Kind expr155 type." ;
           process_top_command
             "Type mu155 ((expr155 -> expr155) -> expr155) -> \
              expr155." ;
           process_top_command
             "Type foo155 expr155 -> expr155 -> prop." ;
           st := Prover.start_proof
               (theorem (empty_sequent placeholder_goal)
                  (freshen "forall E E', nabla (x:expr155), \
                            foo155 (E x) (E' x) -> true")) ;
           add_defs_for ["foo155"] Types.Inductive
             (parse_defs "foo155 (mu155 k\\ E k) \
                          (mu155 k_\\ E (o\\ o)).") ;
           intros no_hints ;
           case (keep "H1") ;
           assert_n_subgoals 1 ;
           assert_pprint_equal
             "foo155 (mu155 (x1\\E1 n1 x1)) (mu155 (x1\\E1 n1 x2\\x2))"
             (get_hyp "H1")
        ) ;

      test_case "Case hspec names variables and hypotheses per subgoal"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i), \
                    (exists (Y:i), rel1 X Y) \\/ \
                    (exists (Z:i), rel1 X Z) -> false" ;
           intros no_hints ;
           let hint =
             Some [ user_alt ["U"] ["H1"] ;
                    user_alt ["V"] ["H2"] ]
           in
           case ?hint (remove "H1") ;
           assert_n_subgoals 2 ;
           Alcotest.check Alcotest.bool "first variable" true
             (List.mem_assoc "U" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "first hypothesis" true
             (List.exists (fun h -> h.id = "H1") (focused ()).hyps) ;
           skip () ;
           Alcotest.check Alcotest.bool "second variable" true
             (List.mem_assoc "V" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "second hypothesis" true
             (List.exists (fun h -> h.id = "H2") (focused ()).hyps)
        ) ;

      test_case "A single hspec alternative applies to every subgoal"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i), \
                    (exists (Y:i), rel1 X Y) \\/ \
                    (exists (Z:i), rel1 X Z) -> false" ;
           intros no_hints ;
           let hint = Some [ user_alt ["U"] ["H"] ] in
           case ?hint (remove "H1") ;
           assert_n_subgoals 2 ;
           Alcotest.check Alcotest.bool "first variable" true
             (List.mem_assoc "U" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "first hypothesis" true
             (List.exists (fun h -> h.id = "H") (focused ()).hyps) ;
           skip () ;
           Alcotest.check Alcotest.bool "second variable" true
             (List.mem_assoc "U" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "second hypothesis" true
             (List.exists (fun h -> h.id = "H") (focused ()).hyps)
        ) ;

      test_case "Intros hspec names variables and hypotheses"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i) (Y:i), rel1 X Y -> rel1 X Y" ;
           intros (user_alt ["U"; "V"] ["H"]) ;
           Alcotest.check Alcotest.bool "first variable" true
             (List.mem_assoc "U" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "second variable" true
             (List.mem_assoc "V" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "hypothesis" true
             (List.exists (fun h -> h.id = "H") (focused ()).hyps)
        ) ;

      test_case "Intros hspec does not repeat last hyp or last var"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i) (Y:i), \
                    rel1 X Y -> rel1 X Y -> rel1 X Y" ;
           intros Hint.{ vars = [User "U"] ;
                         hyps = [User "Foo"] } ;
           Alcotest.check Alcotest.bool "first variable" true
             (List.mem_assoc "U" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "second variable was not hinted"
             false (List.mem_assoc "U1" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "first hypothesis" true
             (List.exists (fun h -> h.id = "Foo") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "extra hypothesis was not hinted"
             false
             (List.exists (fun h -> h.id = "Foo1") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "extra hypotheses are system-named"
             true
             (List.exists (fun h -> h.id = "H1") (focused ()).hyps)
        ) ;

      test_case "Intros hspec repeats trailing H*"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i) (Y:i), \
                    rel1 X Y -> rel1 X Y -> rel1 X Y -> rel1 X Y" ;
           intros Hint.{ vars = [] ;
                         hyps = [Repeat "Foo"] } ;
           Alcotest.check Alcotest.bool "first hypothesis" true
             (List.exists (fun h -> h.id = "Foo") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "second hypothesis repeats" true
             (List.exists (fun h -> h.id = "Foo1") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "third hypothesis repeats" true
             (List.exists (fun h -> h.id = "Foo2") (focused ()).hyps)
        ) ;

      test_case "Intros hspec ignores star on non-final hyp"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i) (Y:i), \
                    rel1 X Y -> rel1 X Y -> rel1 X Y -> rel1 X Y" ;
           intros Hint.{ vars = [] ;
                         hyps = [Repeat "Foo"; User "Bar"] } ;
           Alcotest.check Alcotest.bool "first hypothesis" true
             (List.exists (fun h -> h.id = "Foo") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "second hypothesis" true
             (List.exists (fun h -> h.id = "Bar") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "extra hypothesis is system-named"
             true
             (List.exists (fun h -> h.id = "H1") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "no Foo1" false
             (List.exists (fun h -> h.id = "Foo1") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "no Bar1" false
             (List.exists (fun h -> h.id = "Bar1") (focused ()).hyps)
        ) ;

      test_case "Intros hspec honors don't-care"
        (fun () ->
           setup_prover ()
             ~goal:"forall (X:i) (Y:i), \
                    rel1 X Y -> rel1 X Y -> rel1 X Y" ;
           intros Hint.{ vars = [User "U"; System] ;
                         hyps = [User "Foo"; System] } ;
           Alcotest.check Alcotest.bool "first variable" true
             (List.mem_assoc "U" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "second variable was not hinted"
             false (List.mem_assoc "U1" (focused ()).vars) ;
           Alcotest.check Alcotest.bool "first hypothesis" true
             (List.exists (fun h -> h.id = "Foo") (focused ()).hyps) ;
           Alcotest.check Alcotest.bool "second hypothesis was not hinted"
             false
             (List.exists (fun h -> h.id = "Foo1") (focused ()).hyps)
        ) ;

      test_case "Intros names a nabla variable with a nominal hint"
        (fun () ->
           setup_prover ~goal:"nabla (x:i), x = x" () ;
           intros { vars = [User "n34"] ; hyps = [] } ;
           assert_pprint_equal "n34 = n34" (focused ()).goal
        ) ;

      test_case "A nominal hint already free in the body is an error"
        (fun () ->
           setup_prover ~goal:"nabla (x:i), x = n34" () ;
           Alcotest.check_raises
             "free nominal hint"
             (Failure "Nominal hint \"n34\" is already free in the subgoal")
             (fun () ->
                intros { vars = [User "n34"] ;
                         hyps = [] })
        ) ;

      test_case "An eigenvariable hint cannot be a nominal name"
        (fun () ->
           setup_prover ~goal:"forall (X:i), X = X" () ;
           Alcotest.check_raises
             "reserved nominal hint"
             (Failure "Hint \"n34\" is reserved for nominal constants")
             (fun () ->
                intros { vars = [User "n34"] ; hyps = [] })
        ) ;

      test_case "A nabla hint must be a nominal name"
        (fun () ->
           setup_prover ~goal:"nabla (x:i), x = x" () ;
           Alcotest.check_raises
             "non-nominal nabla hint"
             (Failure
                "Hint \"u\" is not a valid nominal constant name; \
                 use n<number>")
             (fun () ->
                intros { vars = [User "u"] ; hyps = [] })
        ) ;

      test_case "Nested bullets and unfocused display"
        (fun () ->
           setup_prover
             ~goal:"(true -> true /\\ true) /\\ \
                    (true -> true /\\ (true -> true /\\ true))" () ;
           start_proof () ;
           assert_proof begin fun () ->
             split false ;
             bullet "-" ;
               intros no_hints ;
               split false ;
               bullet "+" ; search () ;
               Alcotest.check Alcotest.bool "unfocused at +" false
                 (is_focused ()) ;
               Alcotest.check (Alcotest.option Alcotest.string) "expect +"
                 (Some "+") (expected_bullet ()) ;
               Alcotest.check Alcotest.string "unfocused display"
                 "\nSubgoal completed. Focus next subgoal with bullet + \
                  (2 subgoals remaining).\n\n"
                 (get_display ()) ;
               bullet "+" ; search () ;
             Alcotest.check Alcotest.bool "unfocused at -" false
               (is_focused ()) ;
             Alcotest.check (Alcotest.option Alcotest.string) "expect -"
               (Some "-") (expected_bullet ()) ;
             bullet "-" ;
               intros no_hints ;
               split false ;
               bullet "+" ; search () ;
               bullet "+" ;
                 intros no_hints ;
                 split false ;
                 bullet "*" ; search () ;
                 bullet "*" ; search ()
           end
        ) ;

      test_case "Tactic fails while unfocused"
        (fun () ->
           setup_prover ~goal:"true /\\ true" () ;
           start_proof () ;
           split false ;
           bullet "-" ;
           search () ;
           Alcotest.check Alcotest.bool "unfocused" false (is_focused ()) ;
           Alcotest.check_raises "tactic unfocused"
             (Failure
                "No focused subgoal. Use bullet - to focus the next subgoal")
             (fun () -> search ())
        ) ;

      test_case "Wrong bullet fails while unfocused"
        (fun () ->
           setup_prover ~goal:"true /\\ true" () ;
           start_proof () ;
           split false ;
           bullet "-" ;
           search () ;
           Alcotest.check_raises "wrong bullet"
             (Failure "Wrong bullet +: expected -")
             (fun () -> bullet "+")
        ) ;

      test_case "Reusing enclosing bullet fails while focused"
        (fun () ->
           setup_prover ~goal:"(true -> true /\\ true) /\\ true" () ;
           start_proof () ;
           split false ;
           bullet "-" ;
           intros no_hints ;
           split false ;
           Alcotest.check_raises "reused enclosing bullet"
             (Failure "Bullet - is already active in an enclosing subgoal")
             (fun () -> bullet "-")
        ) ;

      test_case "Strict sibling bullets and inner bullet auto-close"
        (fun () ->
           setup_prover
             ~goal:"(true -> true /\\ true) /\\ \
                    (true -> true /\\ true) /\\ true" () ;
           start_proof () ;
           assert_proof begin fun () ->
             split false ;
             bullet "-" ;
               intros no_hints ;
               split false ;
               bullet "+" ; search () ;
               bullet "+" ; search () ;
             Alcotest.check Alcotest.bool "second - unfocused" false
               (is_focused ()) ;
             bullet "-" ;
               intros no_hints ;
               split false ;
               bullet "+" ; search () ;
               bullet "+" ; search () ;
             Alcotest.check Alcotest.bool "third - unfocused" false
               (is_focused ()) ;
             Alcotest.check (Alcotest.option Alcotest.string) "expect -"
               (Some "-") (expected_bullet ()) ;
             bullet "-" ;
               search ()
           end
        ) ;

      test_case "Undo restores bullet stack and focus"
        (fun () ->
           setup_prover ~goal:"true /\\ true" () ;
           start_proof () ;
           split false ;
           bullet "-" ;
           search () ;
           Alcotest.check Alcotest.bool "unfocused before bullet" false
             (is_focused ()) ;
           State.Undo.push () ;
           bullet "-" ;
           Alcotest.check Alcotest.bool "focused after bullet" true
             (is_focused ()) ;
           State.Undo.undo () ;
           Alcotest.check Alcotest.bool "unfocused after undo" false
             (is_focused ()) ;
           Alcotest.check (Alcotest.option Alcotest.string)
             "expected bullet after undo" (Some "-") (expected_bullet ())
        ) ;

      test_case "Nested bullet pushes rather than replaces outer frame"
        (fun () ->
           setup_prover ~goal:"(true -> true /\\ true) /\\ true" () ;
           start_proof () ;
           split false ;
           bullet "-" ;
           intros no_hints ;
           split false ;
           bullet "+" ;
           Alcotest.check Alcotest.int "bullet depth" 2
             (List.length (!st).bullets) ;
           Alcotest.check Alcotest.int "outer siblings kept" 1
             (match (!st).bullets with
              | _ :: outer :: _ -> List.length outer.siblings
              | _ -> Alcotest.fail "expected nested bullet frames") ;
           search () ;
           Alcotest.check Alcotest.bool "unfocused at +" false
             (is_focused ()) ;
           bullet "+" ;
           search () ;
           Alcotest.check Alcotest.bool "unfocused at -" false
             (is_focused ()) ;
           Alcotest.check (Alcotest.option Alcotest.string) "expect -"
             (Some "-") (expected_bullet ()) ;
           bullet "-" ;
           search () ;
           Alcotest.check Alcotest.bool "proof completed" true
             (is_completed !st)
        ) ;

      test_case "Completed state JSON reports proof completed"
        (fun () ->
           setup_prover ~goal:"true" () ;
           start_proof () ;
           search () ;
           Alcotest.check Alcotest.bool "proof completed" true
             (is_completed !st) ;
           Alcotest.check Alcotest.string "completed display"
             "\nProof completed.\n\n" (get_display ()) ;
           match state_json () with
           | `Assoc fields ->
               let string_field name =
                 match List.assoc name fields with
                 | `String s -> s
                 | _ -> Alcotest.fail (name ^ " should be a string")
               in
               let int_field name =
                 match List.assoc name fields with
                 | `Int n -> n
                 | _ -> Alcotest.fail (name ^ " should be an integer")
               in
               Alcotest.check Alcotest.string "unfocused differs"
                 "Proof completed." (string_field "unfocused") ;
               Alcotest.check Alcotest.int "more differs" 0
                 (int_field "more")
           | _ -> Alcotest.fail "State JSON should be an object"
        ) ;

      test_case "Try compute recovers from failure"
        (fun () ->
           setup_prover ~goal:"{a}" () ;
           add_hyp (freshen "{b}") ;
           let goal_before = metaterm_to_string (focused ()).goal in
           begin match Compute.compute !frames (focused ()) [remove "H9"] with
           | Ok _ -> Alcotest.fail "compute with unknown hyp should fail"
           | Error msg ->
               Alcotest.check Alcotest.string "error string"
                 "Could not find hypothesis or lemma H9" msg
           end ;
           try_compute [remove "H9"] ;
           assert_n_subgoals 1 ;
           Alcotest.check Alcotest.string "goal unchanged" goal_before
             (metaterm_to_string (focused ()).goal) ;
           compute [] ;
           assert_n_subgoals 1
        ) ;

      test_case "Repeat compute stops on failure"
        (fun () ->
           setup_prover ~goal:"{a}" () ;
           add_hyp (freshen "{b}") ;
           let goal_before = metaterm_to_string (focused ()).goal in
           repeat_compute [remove "H9"] ;
           assert_n_subgoals 1 ;
           Alcotest.check Alcotest.string "goal unchanged" goal_before
             (metaterm_to_string (focused ()).goal)
        ) ;

      test_case "SubgoalSpec with case (bulleted and unbulleted single-branch)"
        (fun () ->
           let clauses =
             parse_clauses "nat z. nat (s X) :- nat X. even (s z)."
           in
           setup_prover ~clauses ~goal:"forall X, {nat X} -> {nat X}" () ;
           start_proof () ;
           assert_proof begin fun () ->
             intros (user_alt ["X"] ["Hnat"]) ;
             case (remove "Hnat") ;
             bullet "-" ;
             subgoal_spec no_hints ;
             search () ;
             bullet "-" ;
             subgoal_spec Hint.{ vars = [User "N"] ; hyps = [User "Hsub"] } ;
             Alcotest.check Alcotest.bool "N in vars" true
               (List.mem_assoc "N" (focused ()).vars) ;
             Alcotest.check Alcotest.bool "Hsub exists" true
               (Prover.is_hyp (focused ()) "Hsub") ;
             search ()
           end ;
           setup_prover ~clauses ~goal:"forall X, {even X} -> {nat X}" () ;
           start_proof () ;
           assert_proof begin fun () ->
             intros (user_alt ["X"] ["Heven"]) ;
             case (remove "Heven") ;
             subgoal_spec no_hints ;
             search ()
           end
        ) ;

      test_case "SubgoalSpec category-wise override and strict names"
        (fun () ->
           let clauses =
             parse_clauses "nat z. nat (s N) :- nat N."
           in
           setup_prover ~clauses ~goal:"forall X, {nat X} -> {nat X}" () ;
           start_proof () ;
           intros (user_alt ["X"] ["Hnat"]) ;
           let hint =
             Hint.[
               { vars = [] ; hyps = [] } ;
               { vars = [User "Y"] ; hyps = [User "H2"] }
             ]
           in
           case ~hint (remove "Hnat") ;
           bullet "-" ;
           search () ;
           bullet "-" ;
           subgoal_spec Hint.{ vars = [] ; hyps = [User "H2_override"] } ;
           let sq = focused () in
           Alcotest.check Alcotest.bool "Y preserved in vars" true
             (List.mem_assoc "Y" sq.vars) ;
           Alcotest.check Alcotest.bool "H2_override present" true
             (Prover.is_hyp sq "H2_override") ;
           Alcotest.check Alcotest.bool "H2 replaced" false
             (Prover.is_hyp sq "H2") ;
           Fun.protect
             ~finally:(fun () -> Prover.strict_names := `relaxed)
             (fun () ->
               Prover.strict_names := `strict ;
               Alcotest.check_raises "H2 rejected"
                 (Failure "Unknown hypothesis or variable H2")
                 (fun () ->
                   ignore (or_fail
                             (Prover.clear sq Clear_delete ["H2"]))) ;
               ignore (or_fail
                         (Prover.clear sq Clear_delete ["H2_override" ; "Y"])))
        ) ;

      test_case "SubgoalSpec explicit discard with !_"
        (fun () ->
           let clauses =
             parse_clauses "nat z. nat (s N) :- nat N."
           in
           setup_prover ~clauses ~goal:"forall X, {nat X} -> {nat X}" () ;
           start_proof () ;
           intros (user_alt ["X"] ["Hnat"]) ;
           let hint =
             Hint.[
               { vars = [] ; hyps = [] } ;
               { vars = [User "Y"] ; hyps = [User "H2"] }
             ]
           in
           case ~hint (remove "Hnat") ;
           bullet "-" ;
           search () ;
           bullet "-" ;
           subgoal_spec Hint.{ vars = [System] ; hyps = [User "H2_override"] } ;
           let sq = focused () in
           Alcotest.check Alcotest.bool "Y not in vars" false
             (List.mem_assoc "Y" sq.vars) ;
           Alcotest.check Alcotest.bool "H2_override present" true
             (Prover.is_hyp sq "H2_override") ;
           let sys_var =
             sq.vars
             |> List.find Tactics.is_uninstantiated
             |> fst
           in
           Fun.protect
             ~finally:(fun () -> Prover.strict_names := `relaxed)
             (fun () ->
               Prover.strict_names := `strict ;
               Alcotest.check_raises "system var rejected under strict-names"
                 (Prover.Strict_name
                    ("variable name " ^ sys_var ^ " is system-generated"))
                 (fun () ->
                   ignore (Prover.clear sq Clear_delete [sys_var])))
        ) ;

      test_case "SubgoalSpec bind-state consistency across sibling branches"
        (fun () ->
           let clauses =
             parse_clauses "nat z. nat (s X) :- nat X."
           in
           setup_prover ~clauses ~goal:"forall X, {nat X} -> {nat X}" () ;
           start_proof () ;
           assert_proof begin fun () ->
             intros (user_alt ["X"] ["Hp"]) ;
             let hint =
               Hint.[
                 { vars = [] ; hyps = [] } ;
                 { vars = [User "Z"] ; hyps = [User "Hz"] }
               ]
             in
             case ~hint (remove "Hp") ;
             bullet "-" ;
             search () ;
             bullet "-" ;
             subgoal_spec Hint.{ vars = [User "W"] ; hyps = [User "Hw"] } ;
             Alcotest.check Alcotest.bool "W in vars" true
               (List.mem_assoc "W" (focused ()).vars) ;
             Alcotest.check Alcotest.bool "Z not in vars" false
               (List.mem_assoc "Z" (focused ()).vars) ;
             assert_goal "{nat (s W)}" ;
             search ()
           end
        ) ;

      test_case "Case hint colliding with raw var keeps user status"
        (fun () ->
           let clauses =
             parse_clauses
               "pr t1 t1. pr (r1 X) (r1 Y) :- pr X Y."
           in
           setup_prover ~clauses
             ~goal:"forall U V, {pr U V} -> {pr U V}" () ;
           start_proof () ;
           intros (user_alt ["U" ; "V"] ["H"]) ;
           let hint =
             Hint.[
               { vars = [] ; hyps = [] } ;
               { vars = [User "X" ; User "Z"] ; hyps = [User "H2"] }
             ]
           in
           case ~hint (remove "H") ;
           bullet "-" ;
           search () ;
           bullet "-" ;
           let sq = focused () in
           Alcotest.check Alcotest.bool "X in vars" true
             (List.mem_assoc "X" sq.vars) ;
           Alcotest.check Alcotest.bool "Z in vars" true
             (List.mem_assoc "Z" sq.vars) ;
           Alcotest.check Alcotest.bool "X user-named" true
             (Term.Iset.mem "X" sq.user_vars) ;
           Alcotest.check Alcotest.bool "Z user-named" true
             (Term.Iset.mem "Z" sq.user_vars)
         ) ;

      test_case "SubgoalSpec position errors"
        (fun () ->
           setup_prover ~goal:"true -> true /\\ true" () ;
           start_proof () ;
           Alcotest.check_raises "at theorem start"
             (Failure
                "Subgoal naming hint (=>) can only be used at the start of a \
                 subgoal")
             (fun () -> subgoal_spec (user_alt [] ["H"])) ;
           intros (user_alt [] ["H1"]) ;
           Alcotest.check_raises "after intros"
             (Failure
                "Subgoal naming hint (=>) can only be used at the start of a \
                 subgoal")
             (fun () -> subgoal_spec (user_alt [] ["H"])) ;
           split false ;
           subgoal_spec no_hints ;
           Alcotest.check_raises "twice in same subgoal"
             (Failure
                "Subgoal naming hint (=>) has already been given for this \
                 subgoal")
             (fun () -> subgoal_spec no_hints)
        ) ;

      test_case "SubgoalSpec with split*"
        (fun () ->
           setup_prover ~goal:"true /\\ {b}" () ;
           start_proof () ;
           split true ;
           search () ;
           subgoal_spec (user_alt [] ["Hprev"]) ;
           let sq = focused () in
           Alcotest.check Alcotest.bool "Hprev in hyps" true
             (Prover.is_hyp sq "Hprev") ;
           let h = List.find (fun h -> h.id = "Hprev") sq.hyps in
           Alcotest.check Alcotest.bool "Hprev user_named" true h.user_named ;
           assert_pprint_equal "true" h.term
        ) ;

      test_case "SubgoalSpec variable hint then case on nabla clause (#183)"
        (fun () ->
           setup_prover ()
             ~goal:"forall X, foo X -> exists Y, X = Y" ;
           add_defs_for ["foo"] Types.Inductive
             (parse_defs "nabla x, foo x ; foo (r1 X) := foo X.") ;
           assert_proof begin fun () ->
             intros no_hints ;
             case (remove "H1") ;
             bullet "-" ;
             search () ;
             bullet "-" ;
             subgoal_spec (user_alt ["E"] []) ;
             Alcotest.check Alcotest.bool "E in vars" true
               (List.mem_assoc "E" (focused ()).vars) ;
             case (remove "H2") ;
             bullet "+" ;
             search () ;
             bullet "+" ;
             search ()
           end
        ) ;

      test_case "Case variable hint then case on nabla clause (#183)"
        (fun () ->
           setup_prover ()
             ~goal:"forall X, foo X -> exists Y, X = Y" ;
           add_defs_for ["foo"] Types.Inductive
             (parse_defs "nabla x, foo x ; foo (r1 X) := foo X.") ;
           assert_proof begin fun () ->
             intros no_hints ;
             let hint1 =
               Hint.[{ vars = [] ; hyps = [] } ;
                     { vars = [User "E"] ; hyps = [] }]
             in
             case ~hint:hint1 (remove "H1") ;
             bullet "-" ;
             search () ;
             bullet "-" ;
             let hint2 =
               Hint.[{ vars = [] ; hyps = [] } ;
                     { vars = [User "F"] ; hyps = [] }]
             in
             case ~hint:hint2 (remove "H2") ;
             bullet "+" ;
             search () ;
             bullet "+" ;
             Alcotest.check Alcotest.bool "F in vars" true
               (List.mem_assoc "F" (focused ()).vars) ;
             search ()
           end
        ) ;

      test_case "Rewrite issue #131 flex-flex congruence"
        (fun () ->
           setup_prover ()
             ~goal:"forall (T : i -> i) U V, T U = T V -> r1 (T U) = r1 (T V)" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite (keep "H1") ;
             search ()
           end
        ) ;

      test_case "Rewrite issue #11 backward in hypothesis without capture"
        (fun () ->
           setup_prover ()
             ~goal:"forall (P1 P2 : i -> i -> i) X Y, \
                    (forall A B, rel1 (P1 A B) (P1 A B) -> foo X) -> \
                    rel1 (P1 X Y) (P2 X Y) -> P1 X Y = P2 X Y -> foo X" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite ~dir:Right_to_left ~target:(Rewrite_hyps ["H2"])
               (keep "H3") ;
             Alcotest.check Alcotest.string "H1 untouched"
               "forall A B, rel1 (P1 A B) (P1 A B) -> foo X"
               (metaterm_to_string (get_hyp "H1")) ;
             apply (keep "H1") [keep "H2"] [] ;
             search ()
           end
        ) ;

      test_case "Rewrite issue #131 comment 2 nabla and curried prefix"
        (fun () ->
           setup_prover ()
             ~goal:"forall (A B : i -> i), \
                    (nabla x, A x = B x) -> iabs A = iabs B" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite (keep "H1") ;
             search ()
           end ;
           setup_prover ()
             ~goal:"forall (X X1 : i -> i -> i) U1 U, \
                    (nabla x, X U1 x = X1 U1 x) -> X U1 U = X1 U1 U" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite (keep "H1") ;
             search ()
           end
        ) ;

      test_case "Rewrite clear (*H), naming hint, in *, and abbrev"
        (fun () ->
           setup_prover ()
             ~goal:"forall X Y, X = Y -> rel1 X Y -> rel1 X X -> rel2 X Y" ;
           intros no_hints ;
           abbrev (Term.Iset.singleton "H2") "my_rel" ;
           abbrev (Term.Iset.singleton "H3") "other_rel" ;
           rewrite ~hint:(Option.get (hyp_hint "H2'"))
             ~target:(Rewrite_hyps ["H2"]) (keep "H1") ;
           Alcotest.check Alcotest.bool "H2 kept" true
             (Prover.is_hyp (focused ()) "H2") ;
           assert_pprint_equal "rel1 Y Y" (get_hyp "H2'") ;
           let sq = focused () in
           let h2 = List.find (fun h -> h.id = "H2") sq.hyps in
           let h3 = List.find (fun h -> h.id = "H3") sq.hyps in
           Alcotest.check (Alcotest.option Alcotest.string)
             "H2 abbrev intact" (Some "my_rel") h2.abbrev ;
           Alcotest.check (Alcotest.option Alcotest.string)
             "H3 abbrev intact" (Some "other_rel") h3.abbrev ;
           rewrite ~target:Rewrite_all (remove "H1") ;
           Alcotest.check Alcotest.bool "H1 cleared" false
             (Prover.is_hyp (focused ()) "H1") ;
           assert_pprint_equal "rel1 Y Y" (get_hyp "H2") ;
           assert_pprint_equal "rel1 Y Y" (get_hyp "H3") ;
           assert_goal "rel2 Y Y" ;
           let sq' = focused () in
           let h2' = List.find (fun h -> h.id = "H2") sq'.hyps in
           let h3' = List.find (fun h -> h.id = "H3") sq'.hyps in
           Alcotest.check (Alcotest.option Alcotest.string)
             "H2 abbrev cleared" None h2'.abbrev ;
           Alcotest.check (Alcotest.option Alcotest.string)
             "H3 abbrev cleared" None h3'.abbrev ;
           (* Failure on *H leaves H intact *)
           Alcotest.check_raises "missing eq leaves *H intact"
             (Failure "No occurrences of t1 (from H4) found in goal")
             (fun () ->
                add_hyp (freshen "t1 = t2") ;
                rewrite (remove "H4")) ;
           Alcotest.check Alcotest.bool "H4 kept on failure" true
             (Prover.is_hyp (focused ()) "H4")
        ) ;

      test_case "Rewrite preserves Ptr references for subsequent case"
        (fun () ->
           setup_prover ()
             ~goal:"forall (T : i -> i) X, T t1 = T t2 -> X = T t1 -> X = T t2" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite ~target:(Rewrite_hyps ["H2"]) (keep "H1") ;
             assert_pprint_equal "X = T t2" (get_hyp "H2") ;
             case (remove "H2") ;
             search ()
           end
        ) ;

      test_case "Rewrite on polymorphic generic-typed suspended equality"
        (fun () ->
           setup_prover () ;
           let thm =
             parse_metaterm
               "forall (T : A -> A) U V, \
                T U = T V -> poly (T U) -> poly (T V)"
           in
           st := Prover.start_proof (theorem (empty_sequent placeholder_goal) thm) ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite ~dir:Right_to_left (keep "H1") ;
             search ()
           end
        ) ;

      test_case "Rewrite preserves inductive restriction"
        (fun () ->
           setup_prover ()
             ~goal:"forall (T : i -> i) U V, \
                    foo (T U) -> T U = T V -> foo (T V)" ;
           add_defs_for ["foo"] Types.Inductive
             (parse_defs "foo t1 ; foo (r1 X) := foo X.") ;
           induction [Pos 1] ;
           intros no_hints ;
           assert_pprint_equal "foo (T U) @" (get_hyp "H1") ;
           rewrite ~target:(Rewrite_hyps ["H1"]) (keep "H2") ;
           assert_pprint_equal "foo (T V) @" (get_hyp "H1") ;
           let sq = focused () in
           let hr = match parse_metaterm ~ctx:sq.vars "foo (T V)" with
             | Pred (p, _) -> Pred (p, Smaller 1)
             | _ -> assert false
           in
           let sq = Prover.add_hyp sq ~name:"Hr" hr in
           install_updated sq ;
           rewrite ~dir:Right_to_left ~target:(Rewrite_hyps ["Hr"]) (keep "H2") ;
           assert_pprint_equal "foo (T U) *" (get_hyp "Hr")
        ) ;

      test_case "Rewrite drops vacuous nabla binders"
        (fun () ->
           setup_prover ()
             ~goal:"forall (F G : i -> i), \
                    (nabla (x : i) (y : i), F x = G x) -> iabs F = iabs G" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite (keep "H1") ;
             search ()
           end ;
           setup_prover ()
             ~goal:"forall C D, (nabla (x : i), C = D) -> rel1 C C -> rel1 D D" ;
           assert_proof begin fun () ->
             intros no_hints ;
             rewrite ~target:(Rewrite_hyps ["H2"]) (keep "H1") ;
             search ()
           end
        ) ;

      test_case "Rewrite error cases"
        (fun () ->
           setup_prover ()
             ~goal:"forall (T : i -> i) U V, \
                    T U = T V -> T U = T U -> foo U -> foo V -> \
                    rel1 (T U) (T U)" ;
           intros no_hints ;
           let check msg f =
             Alcotest.check_raises msg (Failure msg) f
           in
           check "Unknown hypothesis Hmissing"
             (fun () -> rewrite (keep "Hmissing")) ;
           check "Unknown hypothesis Hmissing"
             (fun () -> rewrite ~target:(Rewrite_hyps ["Hmissing"]) (keep "H1")) ;
           check "Hypothesis H3 is not an equality"
             (fun () -> rewrite (keep "H3")) ;
           check "Cannot rewrite with reflexive equality"
             (fun () -> rewrite (keep "H2")) ;
           check "Cannot rewrite hypothesis H1 using itself"
             (fun () -> rewrite ~target:(Rewrite_hyps ["H1"]) (keep "H1")) ;
           check "Duplicate target hypothesis in rewrite"
             (fun () -> rewrite ~target:(Rewrite_hyps ["H3"; "H3"]) (keep "H1")) ;
           check "Occurrence numbers must be positive"
             (fun () -> rewrite ~occs:[0] (keep "H1")) ;
           check "Occurrence selection (@) requires a single target"
             (fun () -> rewrite ~occs:[1] ~target:Rewrite_all (keep "H1")) ;
           check "Occurrence selection (@) requires a single target"
             (fun () ->
                rewrite ~occs:[1] ~target:(Rewrite_hyps ["H3"; "H4"])
                  (keep "H1")) ;
           check
             "Naming hint is only supported when rewriting a single hypothesis"
             (fun () ->
                rewrite ~hint:(Option.get (hyp_hint "Hn")) (keep "H1")) ;
           check
             "Naming hint is only supported when rewriting a single hypothesis"
             (fun () ->
                rewrite ~hint:(Option.get (hyp_hint "Hn"))
                  ~target:(Rewrite_hyps ["H3"; "H4"]) (keep "H1")) ;
           check "Type instantiations are not supported in rewrite"
             (fun () -> rewrite (Keep ("H1", [Some ity]))) ;
           check "No occurrences of T U (from H1) found in H3"
             (fun () -> rewrite ~target:(Rewrite_hyps ["H3"]) (keep "H1")) ;
           check "No occurrences of T U (from H1) found in target hypotheses"
             (fun () ->
                rewrite ~target:(Rewrite_hyps ["H3"; "H4"]) (keep "H1")) ;
           check "Occurrence 3 out of range (found 2)"
             (fun () -> rewrite ~occs:[3] (keep "H1")) ;
           setup_prover () ~goal:"forall X, X = t1 -> foo t2" ;
           intros no_hints ;
           check "No occurrences of X (from H1) found in goal"
             (fun () -> rewrite (keep "H1")) ;
           check "No occurrences of X (from H1) found"
             (fun () -> rewrite ~target:Rewrite_all (keep "H1"))
        ) ;

    ]
