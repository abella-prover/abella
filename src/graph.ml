(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Extensions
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

let rec match_ty env pat ground =
  let pat = observe_ty pat in
  let ground = observe_ty ground in
  match pat, ground with
  | Ty ([], Tygenvar v), _ ->
      begin match List.assoc_opt v env with
      | Some prev -> if eq_ty prev ground then Some env else None
      | None -> Some ((v, ground) :: env)
      end
  | Ty (ps, pa), Ty (gs, ga) ->
      if List.length ps <> List.length gs then None
      else
        begin match match_tys env ps gs with
        | None -> None
        | Some env -> match_aty env pa ga
        end

and match_tys env ps gs =
  match ps, gs with
  | [], [] -> Some env
  | p :: ps, g :: gs ->
      begin match match_ty env p g with
      | Some env -> match_tys env ps gs
      | None -> None
      end
  | _, _ -> None

and match_aty env pa ga =
  match pa, ga with
  | Tygenvar v, _ ->
      let g = tybase ga in
      begin match List.assoc_opt v env with
      | Some prev -> if eq_ty prev g then Some env else None
      | None -> Some ((v, g) :: env)
      end
  | Tycons (c1, args1), Tycons (c2, args2) ->
      if c1 <> c2 || List.length args1 <> List.length args2 then None
      else match_tys env args1 args2
  | Typtr _, _ | _, (Tygenvar _ | Typtr _) -> None

let arc_predecessor ((s, t):(aty * aty)) a =
  assert (aty_no_tyvar a);
  match t, a with
  | Tycons (ct, []), Tycons (ca, []) ->
      if ct = ca then Some s else None
  | (Tygenvar _ | Typtr _), _ -> None
  | Tycons (ct, args_t), Tycons (ca, args_a) ->
      if ct <> ca || List.length args_t <> List.length args_a then None
      else
        begin match match_tys [] args_t args_a with
        | None -> None
        | Some sub ->
            let s' = apply_sub_ty sub (tybase s) in
            match observe_ty s' with
            | Ty ([], aty) -> Some aty
            | _ ->
                failwithf "Subordination check failure: new non-atomic\
                          \ type %s arises during subordination check\n"
                  (ty_to_string s')
        end
  | _, (Tygenvar _ | Typtr _) -> None

let direct_predecessors arcs a =
  assert (aty_no_tyvar a);
  let infer_pred preds (s,t) =
    match (arc_predecessor (s,t) a) with
    | Some aty -> aty :: preds
    | None -> preds
  in
  List.fold_left infer_pred [] arcs

let max_search_depth = 50

(* search the predecessors of a in the graph arcs.
   a must be a ground atomic type *)
let predecessors arcs a =
  let rec aux acc depth a =
    if List.exists (eq_aty a) acc then
      acc
    else begin
      let dpreds = direct_predecessors arcs a in
      (* abandon the search if the search depth exceeds the limit *)
      if depth > max_search_depth then
        failwith "Subordination check failure: reached the search limit\n" ;
      List.fold_left (fun acc p -> aux acc (depth + 1) p) (a :: acc) dpreds
    end
  in
  assert (aty_no_tyvar a);
  aux [] 0 a

let is_path arcs a b =
  assert (aty_no_tyvar a);
  assert (aty_no_tyvar b);
  eq_aty a b || List.mem ~cmp:eq_aty a (predecessors arcs b)
