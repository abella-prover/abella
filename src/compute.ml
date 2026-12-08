(*
 * Author: Kaustuv Chaudhuri <kaustuv.chaudhuri@inria.fr>
 * Copyright (C) 2024  Inria (Institut National de Recherche
 *                            en Informatique et en Automatique)
 * See LICENSE for licensing details.
 *)

open Extensions
open Term
open Typing
open Metaterm
open Types

open Result.Syntax

let format_guard ff guard =
  let format_term ff t = Term.format_term ff t in
  Format.fprintf ff "Suspend %a := @[<hov0>%a@]"
    (format_term) guard.pattern
    (Format.pp_print_list format_term
       ~pp_sep:Format.pp_print_commaspace) guard.condition

let standardize_predicate (ut : Typing.uterm) =
  let rec get_predicate = function
    | Typing.UCon (_, pred, _) -> pred
    | UApp (_, ut, _) -> get_predicate ut
    | ULam (pos, _, _, _) ->
        failwithf_at ~pos "Invalid lambda-abstraction in suspension head"
  in
  let pred = get_predicate ut in
  let rec get_vars ctx = function
    | Typing.UCon (pos, "_", _) ->
        let id = Term.fresh_name "#" ctx in
        let ty = fresh_tyvar () in
        let ctx = (id, ty) :: ctx in
        (ctx, Typing.UCon (pos, id, Some ty))
    | UCon (pos, id, _) when is_capital_name id ->
        if List.mem_assoc id ctx then
          failwithf_at ~pos "Repeated variable %s" id ;
        let ty = fresh_tyvar () in
        let ctx = (id, ty) :: ctx in
        (ctx, UCon (pos, id, Some ty))
    | UCon _ as ut -> (ctx, ut)
    | UApp (pos, ut1, ut2) ->
        let (ctx, ut1) = get_vars ctx ut1 in
        let (ctx, ut2) = get_vars ctx ut2 in
        (ctx, UApp (pos, ut1, ut2))
    | ULam (pos, id, tyo, ut) ->
        let (ctx, ut) = get_vars ctx ut in
        (ctx, ULam (pos, id, tyo, ut))
  in
  let (ctx, ut) = get_vars [] ut in
  (ctx, pred, ut)

module P = Prover

exception Out_of_gas

type compute_hyp = {
  clr : clearable ;
  form : metaterm ;
}

type compute_wait = {
  vars : (id * term) list ;
  chyp : compute_hyp ;
}

let is_free t =
  match Term.observe t with
  | Var { tag = Eigen ; _ } -> true
  | _ -> false

let is_unchanged wait =
  List.for_all (fun (_, t) -> is_free t) wait.vars

let get_wait clr form =
  let vars = get_metaterm_used form in
  { vars ; chyp = { clr ; form } }

let evaluate_guard guard t =
  let format_term ff t = Term.format_term ff t in
  [%trace 2 "@[<v0>Testing @[%a@]@,against @[%a@]@]"
      format_term t
      format_guard guard] ;
  let state = Term.get_scoped_bind_state () in
  let result = try
      Unify.left_unify t guard.pattern ;
      [%trace 2 "Unification resulted in %a"
          format_term guard.pattern] ;
      (* all test vars neeed to be eigen to stop *)
      List.for_all Term.has_eigen_head guard.condition
    with _ -> false
  in
  Term.set_scoped_bind_state state ;
  [%trace 2 "result: %b" result] ;
  result

let make_guard env ~head ~test =
  let (tyctx, predicate, pattern) = standardize_predicate head in
  let (pattern, ty, eqns) = Frame.Typing.infer_type_and_constraints env tyctx pattern in
  Unifyty.unify_constraints eqns ;
  let vars =
    List.map (fun (id, ty) -> (id, Term.fresh ~tag:Eigen 0 ty)) tyctx
  in
  let pattern = Typing.(uterm_to_term pattern |> replace_term_vars vars) in
  if not @@ Term.(eq_ty ty propty || eq_ty ty oty) then
    failwithf "Expected target type prop or o, got %s" (ty_to_string ty) ;
  let condition = match test with
    | None ->
        List.filter_map
          (fun (id, vtm) -> if id.[0] = '#' then None else Some vtm)
          vars
    | Some test ->
        List.unique test
        |> List.map begin fun vid ->
          match List.assoc_opt vid vars with
          | None -> failwithf "Unknown condition variable %s" vid
          | Some term -> term
        end
  in
  { predicate ; pattern ; condition }

let is_guarded env atm =
  let pred, _args =
    match Term.term_head atm with
    | Some pa -> pa
    | None ->
        failwithf "Cannot compute on non-predicate formula: %s"
          (term_to_string atm)
  in
  Term.term_to_name pred
  |> Frame.get_guards env
  |> List.exists (fun guard -> evaluate_guard guard atm)

let case_subgoals env (sq : P.sequent) clr =
  let global_support =
    List.flatten_map metaterm_support
      (List.map (fun (h : P.hyp) -> h.P.term) sq.P.hyps)
    @ metaterm_support sq.P.goal
  in
  let sq, term =
    match P.get_stmt_clearly env sq clr with
    | Ok x -> x
    | Error _ ->
        failwith "compute: cannot resolve case statement"
  in
  let mutual, defs = P.def_unfold env term in
  let state = Term.get_scoped_bind_state () in
  try
    ( sq,
      Tactics.case ~used:sq.P.vars ~sr:(Frame.get_sr env)
        ~clauses:(Frame.get_clauses env) ~mutual ~defs
        ~global_support term )
  with e ->
    Term.set_scoped_bind_state state ;
    raise e

let compute env sq ?hint ?(gas = 1_000) ?(warn = true) hs =
  let total_gas = gas in
  let gas = ref total_gas in
  let leaf_count = ref 0 in
  if warn then List.iter (P.warn_clearable sq) hs ;
  let fresh_compute_hyp =
    let count = ref @@ -1 in
    fun () ->
      incr count ;
      "<#" ^ string_of_int !count ^ ">"
  in
  let base = sq in
  let rec compute_all sq ~chs ~wait ~todo =
    match todo with
    | [] -> finish_branch sq chs
    | h :: todo -> compute_one sq ~chs ~wait ~todo h
  and compute_one sq ~chs ~wait ~todo ch =
    let suspend () =
      compute_all sq ~chs
        ~wait:(get_wait ch.clr ch.form :: wait)
        ~todo
    in
    let doit () = compute_case sq ~chs ~wait ~todo ch in
    match ch.form with
    | Binding (Forall, _, _)
    | Arrow _ ->
        suspend ()
    | Obj ({ mode = Async ; right = atm ; _ }, _)
    | Pred (atm, _)
      when is_guarded env atm ->
        suspend ()
    | Obj ({ mode = Sync f ; _ }, _) -> begin
        match Term.(observe @@ hnorm f) with
        | Var _ -> suspend ()
        | _ -> doit ()
      end
    | _ -> doit ()
  and compute_case sq ~chs ~wait ~todo ch =
    if !gas <= 0 then raise Out_of_gas ;
    match case_subgoals env sq ch.clr with
    | exception (Failure _ | Unify.UnifyFailure _) ->
        compute_all sq ~chs
          ~wait:(get_wait ch.clr ch.form :: wait)
          ~todo
    | sq, cases ->
        let chs =
          List.filter (fun oldch -> oldch.clr <> ch.clr) chs
        in
        List.fold_left
          (fun acc case ->
            match acc with
            | Result.Error _ as e -> e
            | Result.Ok subs -> begin
                match branch sq ch case ~chs ~wait ~todo with
                | Result.Error _ as e -> e
                | Result.Ok branch_subs ->
                    Result.ok (subs @ branch_subs)
              end)
          (Result.ok []) cases
  and branch sq _ch case ~chs ~wait ~todo =
    let sq, new_chs =
      List.fold_left
        (fun (sq, chs) h ->
          let name = fresh_compute_hyp () in
          let sq = P.unsafe_add_hyp sq name h in
          let ch = { clr = Remove (name, []) ; form = h } in
          (sq, ch :: chs))
        (sq, []) case.Tactics.new_hyps
    in
    let new_chs = List.rev new_chs in
    let sq =
      List.fold_left
        (fun sq v -> P.add_if_new_var sq v)
        sq case.Tactics.new_vars
    in
    Term.set_bind_state case.Tactics.bind_state ;
    let sq = P.update_self_bound_vars sq in
    decr gas ;
    let wait, newly_active =
      List.partition is_unchanged wait
    in
    let chs = List.rev_append new_chs chs in
    let todo =
      List.rev_map (fun w -> w.chyp) newly_active
      @ new_chs @ todo
    in
    compute_all sq ~chs ~wait ~todo
  and finish_branch sq chs =
    let idx = !leaf_count in
    incr leaf_count ;
    let alt = Prover.alt_for_subgoal ?hint idx in
    let res =
      List.fold_left
        (fun acc ch ->
          match acc with
          | Result.Error _ as e -> e
          | Result.Ok (sq, rev_stmts) -> begin
              match P.get_stmt_clearly env sq ch.clr with
              | Result.Error e ->
                  Result.error e
              | Result.Ok (sq, stmt) ->
                  Result.ok (sq, stmt :: rev_stmts)
            end)
        (Result.ok (sq, [])) chs
    in
    match res with
    | Result.Error _ as e -> e
    | Result.Ok (sq_cleared, rev_stmts) -> begin
        let stmts = List.rev rev_stmts in
        let raw_bs = Term.get_bind_state () in
        let branch_new_vars =
          List.filter
            (fun (name, _) -> not (List.mem_assoc name base.P.vars))
            sq_cleared.P.vars
        in
        let sq = P.add_hyps_with_hint sq_cleared alt stmts in
        match P.rename_new_vars sq ?alt ~base () with
        | Result.Error e -> Result.error e
        | Result.Ok (sq, renames) ->
            let origin =
              P.make_origin
                ~base:{ base with
                        P.hyps = sq_cleared.P.hyps ;
                        goal = sq_cleared.P.goal ;
                        count = sq_cleared.P.count }
                ~new_vars:branch_new_vars
                ~new_hyps:stmts
                ~raw_bind_state:raw_bs
                ?tactic_alt:alt ()
            in
            let bs = P.rename_bind_state renames raw_bs in
            Term.set_bind_state bs ;
            Result.ok [({ sq with origin }, bs)]
      end
  in
  let todo =
    let+ rev_todo =
      List.fold_left
        (fun acc h ->
          let* l = acc in
          let+ form =
            P.get_hyp_or_lemma env sq (Prover.stmt_name h)
          in
          ({ clr = h ; form } :: l))
        (Result.ok []) hs
    in
    List.rev rev_todo
  in
  try
    P.map_tactic_failure
      (fun () ->
        match todo with
        | Result.Error _ as e -> e
        | Result.Ok todo -> begin
            match compute_all sq ~chs:[] ~wait:[] ~todo with
            | Result.Error _ as e -> e
            | Result.Ok triples ->
                Result.ok (P.build_subgoals_full base triples)
          end)
  with Out_of_gas ->
    Result.error
      (Printf.sprintf
         "Compute ran out of gas (given %d) -- looping?" total_gas)

let compute_all env (sq : P.sequent) ?hint ?gas clr =
  let hs =
    List.map
      (fun (h : P.hyp) ->
        if clr = `CLEAR then Remove (h.P.id, [])
        else Keep (h.P.id, []))
      sq.P.hyps
  in
  compute env sq ?hint ?gas ~warn:false hs
