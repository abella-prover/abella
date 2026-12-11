(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Term
open Extensions

(* Each closed type is paired with its precomputed predecessors in [graph].
   Because closing forbids any future extension of a closed type's
   predecessors, this cached list remains valid across all later updates. *)
type sr = Graph.t * (aty * aty list) list

let empty = (Graph.empty, [])

let ty_no_tyvar ty =
  (not (ty_contains_tyvar ty)) && (not (ty_contains_gentyvar ty))

let check_non_poly a =
  if not (ty_no_tyvar (tybase a)) then
    failwithf "Subordination relation cannot be inferred for plymorphic types: %s"
      (aty_to_string a)

let check_no_tyvar ty =
  assert (not (ty_contains_tyvar (tybase ty)))

let head ty =
  match observe_ty ty with
  | (Ty(_, a)) -> a

let aty_is_var = function
  | Tygenvar _ | Typtr _ -> true
  | Tycons _ -> false

let find_closed closed aty =
  List.find_map
    (fun (c, preds) -> if eq_aty c aty then Some preds else None)
    closed

let close (graph, closed) atys =
  List.iter check_non_poly atys;
  let all_closed_atys = atys @ List.map fst closed in
  let new_entries =
    List.map begin fun aty ->
      let preds = Graph.predecessors graph aty in
      match List.minus ~cmp:eq_aty preds all_closed_atys with
      | [] -> (aty, preds)
      | xs -> failwith
          (Printf.sprintf "Cannot close %s without closing %s"
             (aty_to_string aty)
             (String.concat ", " (List.map aty_to_string xs)))
    end atys
  in
  (graph, new_entries @ closed)

let query (_graph, closed) a b =
  if closed = [] then true else
  let hb = head b in
  match find_closed closed hb with
  | None -> true
  | Some preds ->
      not (ty_no_tyvar b) || not (ty_no_tyvar a) ||
      List.exists (eq_aty (head a)) preds

(* check that the arc does not extend the existing subordination relation *)
let check_no_sr_extension_with graph' closed =
  List.iter begin fun (aty, before) ->
    let after = Graph.predecessors graph' aty in
    match List.minus ~cmp:eq_aty after before with
    | [] -> ()
    | xs ->
        failwithf "Type %s is closed and cannot be subordinated by %s"
          (aty_to_string aty)
          (String.concat ", " (List.map aty_to_string xs))
  end closed

let check_no_sr_extension graph closed a b =
  (* A variable target carries no subordination information; skip it.
     (A variable source is still meaningful, e.g. A -> list A.) *)
  if closed = [] || aty_is_var b || eq_aty a b then () else
  let graph' = Graph.add_arc graph a b in
  if graph' == graph then () else
    check_no_sr_extension_with graph' closed

let add (graph, closed) a b =
  check_no_tyvar a;
  check_no_tyvar b;
  (* Arcs with a variable target carry no subordination information
     and would only poison predecessor queries, so skip them. *)
  if aty_is_var b then (graph, closed) else
  let graph' = Graph.add_arc graph a b in
  if graph' == graph then (graph, closed) else begin
    if closed <> [] && not (eq_aty a b) then
      check_no_sr_extension_with graph' closed ;
    (graph', closed)
  end

let update sr ty =
  let rec aux sr ty =
    match observe_ty ty with
    | Ty(args, target) ->
        let sr = List.fold_left aux sr args in
        List.fold_left (fun sr ty -> add sr (head ty) target) sr args
  in
  aux sr ty

let ensure (graph, closed) ty =
  if closed = [] then () else
  let rec aux ty =
    match observe_ty ty with
    | Ty(args, target) ->
        List.iter aux args;
        List.iter begin fun arg ->
          check_no_sr_extension graph closed (head arg) target
        end args
  in
  aux ty

let subordinates (graph, closed) a =
  check_non_poly a;
  match find_closed closed a with
  | Some preds -> preds
  | None -> Graph.predecessors graph a
