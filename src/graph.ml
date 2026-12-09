(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Extensions
open Unifyty
open Term

type t = (aty * aty) list

let empty = []

let aty_no_tyvar aty =
  let ty = (tybase aty) in
  (not (ty_contains_tyvar ty)) && (not (ty_contains_gentyvar ty))


let add_arc arcs a b =
  if List.mem ~cmp:(fun (a1,b1) (a2,b2) -> eq_aty a1 a2 && eq_aty b1 b2)
      (a, b) arcs
  then arcs else (a, b)::arcs

let arc_predecessor ((s, t):(aty * aty)) a =
  assert (aty_no_tyvar a);
  match t with
  | Tygenvar _ | Typtr _ -> None
  | _ -> begin
  let typarams = ty_gentyvars (tybase t) in
  let sub = List.map (fun v -> (v,fresh_tyvar ())) typarams in
  let a' = tybase a in
  let s' = apply_sub_ty sub (tybase s) in
  let t' = apply_sub_ty sub (tybase t) in
  try
    unify_constraints [(t', a', (ghost_pos, CArg))];
    if (ty_tyvars s' <> []) then
        failwithf "Subordination check failure: in '%s',\
                  \ the source type cannot be fully determined by\
                  \ the target type\n" (ty_to_string (tyarrow [s'] t'))
    else
      match observe_ty s' with
      | Ty([], aty) -> Some aty
      | _ -> failwithf "Subordination check failure: new non-atomic\
                        \ type %s arises during subordination check\n"
               (ty_to_string s')
  with
  | TypeInferenceFailure _ -> None
  | e -> raise e
  end

let direct_predecessors arcs a =
  assert (aty_no_tyvar a);
  let infer_pred preds (s,t) =
    match (arc_predecessor (s,t) a) with
    | Some aty -> (aty, (s,t)) :: preds
    | None -> preds
  in
  List.fold_left infer_pred [] arcs

let max_search_depth = 50

(* search the predecessors of a in the graph arcs.
   a must be a ground atomic type *)
let predecessors arcs a =
  (* aux accumulates pairs of nodes (atomic types) and paths from the
     root to the nodes by performing depth first search *)
  let rec aux acc (a,path) =
    if List.mem ~cmp:eq_aty a (List.map fst acc) then
      acc
    else
      let dpreds = (direct_predecessors arcs a) in
      (* abandon the search if the search depth exceeds the limit *)
      (if List.length path > max_search_depth then
        failwith "Subordination check failure: reached the search limit\n");
      let dpreds = List.map (fun (a,e) -> (a, e::path)) dpreds in
      List.fold_left aux ((a,path)::acc) dpreds
  in
  assert (aty_no_tyvar a);
  let acc = aux [] (a,[]) in
  List.map fst acc

let is_path arcs a b =
  assert (aty_no_tyvar a);
  assert (aty_no_tyvar b);
  List.mem ~cmp:eq_aty a (predecessors arcs b)
