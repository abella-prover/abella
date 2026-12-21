(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Term
open Metaterm
open Extensions
open Unifyty

(** Untyped terms *)

type uterm =
  | UCon of pos * string * ty option
  | ULam of pos * string * ty option * uterm
  | UApp of pos * uterm * uterm

let rec forget_term ?(cx=[]) t =
  match observe (hnorm t) with
  | Var v -> UCon (ghost_pos, v.name, Some v.ty)
  | Lam ([], t) -> forget_term ~cx t
  | Lam ((x, xty) :: cx, t) ->
      ULam (ghost_pos, x, Some xty, forget_term ~cx:((x, xty) :: cx) t)
  | App (f, ts) ->
      List.fold_left begin fun f t ->
        UApp (ghost_pos, f, forget_term ~cx t)
      end (forget_term ~cx f) ts
  | DB n -> begin
      try
        let (x, xty) = List.nth cx (n - 1) in
        UCon (ghost_pos, x, Some xty)
      with
      | Failure _ | Invalid_argument _ ->
          failwithf "Dangling variable index in term"
    end
  | _ ->
      [%bug] "forget_term called on: %s" (term_to_string t)

let get_pos t =
  match t with
  | UCon(p, _, _) -> p
  | ULam(p, _, _, _) -> p
  | UApp(p, _, _) -> p

let change_pos p t =
  match t with
  | UCon(_, id, ty) -> UCon(p, id, ty)
  | ULam(_, id, ty, body) -> ULam(p, id, ty, body)
  | UApp(_, t1, t2) -> UApp(p, t1, t2)


let predefined id pos =
  UCon(pos, id, None)

let binop id t1 t2 =
  let pos = (fst (get_pos t1), snd (get_pos t2)) in
  UApp(pos, UApp(pos, predefined id pos, t1), t2)


let uterm_head_name t =
  let rec aux = function
    | UCon(_, id, _) -> id
    | UApp(_, h, _) -> aux h
    | ULam _ -> [%bug] "uterm_head_name: unexpected lambda"
  in
  aux t

(** Untyped metaterm *)

type umetaterm =
  | UTrue
  | UFalse
  | UEq of uterm * uterm
  | UAsyncObj of uterm * uterm * restriction
  | USyncObj of uterm * uterm * uterm * restriction
  | UArrow of umetaterm * umetaterm
  | UBinding of binder * (id * ty option) list * umetaterm
  | UOr of umetaterm * umetaterm
  | UAnd of umetaterm * umetaterm
  | UPred of uterm * restriction


let ids_to_fresh_tyctx ids =
  List.map (fun id -> (id, fresh_tyvar ())) ids

let ids_to_fresh_nominal_tyctx ids =
  List.map (fun id -> (id, fresh_tyvar ~knd:KType ())) ids

let tyctx_to_ctx tyctx =
  List.map (fun (id, ty) -> (id, const id ty)) tyctx

let tyctx_to_nominal_ctx tyctx =
  List.map (fun (id, ty) -> (id, nominal_var id ty)) tyctx


(** Tables / Signatures *)

type pty = {
  vars : string list ;
  ty : ty ;
}

type ktable = knd Itab.t

type centry = {
  pty : pty ;
  (* `declared: introduced with Type/type
     `defined: introduced with Define/CoDefine *)
  how : [`declared | `defined] ;
}

type ctable = centry Itab.t
type sign = ktable * ctable

(** Kinds *)

let add_types (ktable, ctable) ids knd =
  List.iter begin fun id ->
    begin
      match Itab.find_opt id ktable with
      | Some knd' ->
          if knd <> knd' then
            failwithf "Type constructor %s has inconsistent kind declarations" id
      | None -> ()
    end ;

    if is_capital_name id then
      failwithf "Types may not begin with a capital letter: %s" id;
  end ids ;
  (List.fold_left (fun ktable id -> Itab.add id knd ktable) ktable ids,
   ctable)

let lookup_type (ktable, _) id =
  try Itab.find id ktable
  with Not_found -> failwithf "Unknown type constructor: %s" id

(** Constants *)

let check_no_mixed_tyvar_kinds tyvars =
  let seen = Hashtbl.create 13 in
  List.iter begin fun v ->
    let stem = tyvar_stem v in
    let knd = tyvar_base_knd v in
    match Hashtbl.find_opt seen stem with
    | None -> Hashtbl.add seen stem (v, knd)
    | Some (v', knd') when knd <> knd' ->
        failwithf
          "Type variable %s cannot be used as both %s (type) and %s (itype)"
          stem
          (if knd = KType then v else v')
          (if knd = KItype then v else v')
    | Some _ -> ()
  end (List.unique tyvars)

let kind_of_with lookup_type ty =
  let Ty (_, target) = observe_ty ty in
  match target with
  | Tycons (c, _) -> knd_result (lookup_type c)
  | Tygenvar v -> tyvar_base_knd v
  | Typtr {contents = TV (_, _, k, _)} -> k
  | Typtr {contents = TT _} ->
      [%bug] "kind_of_with: unexpected bound type pointer"

let kind_check_with lookup_type ty =
  let rec aux ty =
    match observe_ty ty with
    | Ty (tys, aty) ->
        List.iter aux tys ;
        match aty with
        | Tygenvar _
        | Typtr {contents = TV _} -> ()
        | Tycons (cty, args) ->
            let knd = lookup_type cty in
            let expected = knd_args knd in
            let arity = List.length expected in
            let nargs = List.length args in
            if not (nargs = arity) then
              failwithf "%s expects %i arguments but has %i" cty arity nargs ;
            List.iter aux args ;
            List.iter2 begin fun ek arg ->
              let ak = kind_of_with lookup_type arg in
              if not (subknd ak ek) then
                failwithf
                  "Type %s has kind %s, but %s expects kind %s"
                  (ty_to_string arg)
                  (String.lowercase_ascii (base_knd_to_string ak))
                  cty
                  (String.lowercase_ascii (base_knd_to_string ek))
            end expected args
        | Typtr {contents = TT _} ->
            [%bug] "kind_check: unexpected bound type pointer"
  in
  aux (observe_ty ty)

let kind_check sign ty =
  kind_check_with (lookup_type sign) ty

let kind_check_poly (ktable,ctable) {ty ; _} =
  kind_check (ktable,ctable) ty

module type ENV = sig
  type t
  val get_kind  : t -> id -> knd option
  val get_const : t -> id -> centry option
  val get_sr    : t -> Subordination.sr
end

let eq_pty pty1 pty2 =
  let ids1, ty1 = pty1.vars, pty1.ty in
  let ids2, ty2 = pty2.vars, pty2.ty in
  List.length ids1 = List.length ids2 &&
  List.for_all2 (fun v1 v2 -> tyvar_base_knd v1 = tyvar_base_knd v2) ids1 ids2 &&
  begin
    let tyvars =
      List.map (fun id -> Term.fresh_tyvar ~knd:(tyvar_base_knd id) ()) ids1
    in
    let sub1 = List.map2 (fun id ty -> (id,ty)) ids1 tyvars in
    let sub2 = List.map2 (fun id ty -> (id,ty)) ids2 tyvars in
    let ty1' = apply_sub_ty sub1 ty1 in
    let ty2' = apply_sub_ty sub2 ty2 in
    eq_ty ty1' ty2'
  end

let check_const (ktable, ctable) (id, pty) =
  begin match Itab.find_opt id ctable with
  | Some centry ->
      if not (eq_pty pty centry.pty) then
        failwithf "Constant %s has inconsistent type declarations" id
  | None -> ()
  end ;

  if is_capital_name id then
    failwithf "Constants may not begin with a capital letter: %s" id ;

  kind_check_poly (ktable, ctable) pty

let add_poly_consts ?(how=`declared) (ktable, ctable) idptys =
  List.iter (check_const (ktable, ctable)) idptys ;
  (ktable,
   List.fold_left
     (fun ctable (id, pty) -> Itab.add id {pty ; how} ctable)
     ctable idptys)

let get_typaram ty =
  let params = ref [] in
  iter_ty begin fun aty ->
    match aty with
    | Tygenvar v ->
       if is_tyvar_name v then
         params := v::(!params)
    | _ -> ()
    end ty;
  let params = List.unique (List.rev !params) in
  check_no_mixed_tyvar_kinds params ;
  params

let get_typarams tys =
  let params = List.flatten_map get_typaram tys in
  check_no_mixed_tyvar_kinds params ;
  params

let add_consts ?typarams ?(how=`declared) sign idtys =
  let typarams = match typarams with
    | Some typarams -> List.map (fun _ -> typarams) idtys
    | None -> idtys |> List.map snd |> List.map get_typaram
  in
  let idptys = List.map2
                 (fun (id, ty) pas -> (id, {vars = pas ; ty})) idtys typarams in
  add_poly_consts ~how sign idptys

let freshen_ty {vars = ids ; ty} =
  let sub =
    List.map
      (fun id -> (id, fresh_first_tyvar ~knd:(tyvar_base_knd id) ~source:id ()))
      ids
  in
  apply_sub_ty sub ty

let lookup_centry (_, ctable) id =
  try Itab.find id ctable
  with
  | Not_found -> failwithf "Unknown constant: %s" id

let lookup_const sign id =
  freshen_ty (lookup_centry sign id).pty

let lookup_pty sign id =
  (lookup_centry sign id).pty

(** Desugar types *)
let rec desugar_aty aty =
  match aty with
  | Tycons (v,tys) ->
     if v = "olist" && tys = [] then
       Tycons ("list",[oty])
     else
       let tys = List.map desugar_ty tys in
       Tycons (v,tys)
  | Typtr {contents=TT _t} ->
     [%bug] "desugar_aty: unexpected bound type pointer"
  | _ -> aty

and desugar_ty ty =
  match (observe_ty ty) with
    | Ty (tys, aty) ->
       let tys = List.map desugar_ty tys in
       let aty = desugar_aty aty in
       Ty (tys,aty)

(** Typing for terms *)

let contains_tyvar ty =
  let rec aux ty =
    match observe_ty ty with
    | Ty (tys,aty) ->
       let cv =
         match aty with
         | Tygenvar _ -> false
         | Typtr {contents=TV _} -> true
         | Tycons (_c,args) ->
            List.exists aux args
         | Typtr {contents=TT _} ->
             [%bug] "contains_tyvar: unexpected bound type pointer"
       in
       cv || List.exists aux tys
  in aux ty

let uterms_extract_if test ts =
  let rec aux t =
    match t with
    | UCon(_, id, _) -> if test id then [id] else []
    | ULam(_, id, _, t) -> List.remove id (aux t)
    | UApp(_, t1, t2) -> (aux t1) @ (aux t2)
  in
  List.unique (List.flatten_map aux ts)

let uterm_nominals_to_tyctx t =
  ids_to_fresh_nominal_tyctx (uterms_extract_if is_nominal_name [t])

let uterm_to_term t =
  let rec aux t =
    match t with
    | UCon(_, id, Some ty) -> const id ty
    | UCon(_, id, None) -> const id (fresh_tyvar ())
    | ULam(_, id, Some ty, t) -> abstract id ty (aux t)
    | ULam(_, id, None, t) -> abstract id (fresh_tyvar ()) (aux t)
    | UApp(_, t1, t2) -> app (aux t1) [aux t2]
  in
  aux t

let uterm_to_string t =
  term_to_string (uterm_to_term t)

let term_ensure_subordination sr t =
  let rec aux tyctx t =
    match observe (hnorm t) with
    | Var v -> Subordination.ensure sr v.ty
    | DB _i -> ()
    | App(h, ts) -> aux tyctx h ; List.iter (aux tyctx) ts
    | Lam(idtys, b) ->
        Subordination.ensure sr (tc tyctx t) ;
        aux (List.rev_app idtys tyctx) b
    | _ -> [%bug] "term_ensure_subordination: unexpected term form"
  in
  aux [] t

let check_spec_logic_type ty =
  iter_ty
    (fun bty ->
       if bty = propaty then
         failwith "Cannot mention type 'prop' in the specification logic" ;
       if eq_ty (tybase bty) olistty then
         failwith "Cannot mention type 'list o' in the specification logic")
    ty

let check_spec_logic_quantification_type ty =
  check_spec_logic_type ty ;
  iter_ty
    (fun bty  ->
       if bty = oaty then
         failwith "Cannot quantify over type o in the specification logic")
    ty

let check_pi_quantification ts =
  ignore
    (map_vars
       (fun v ->
          if v.name = Reserved.pi then
            match observe_ty v.ty with
            | Ty([Ty([tau], _)], _) ->
                check_spec_logic_quantification_type tau
            | _ -> [%bug] "check_pi_quantification: unexpected type for pi")
       ts)

let replace_underscores head body =
  let names = uterms_extract_if is_capital_name (head::body) in
  let used = ref (List.map (fun x -> (x, ())) names) in
  let rec aux t =
    match t with
    | UCon(p, id, ty) when id = "_" ->
        let id = fresh_name "X" !used in
        used := (id, ()) :: !used ;
        UCon(p, id, ty)
    | UCon _ -> t
    | ULam(p, id, ty, t) ->
        used := (id, ()) :: !used ;
        ULam(p, id, ty, aux t)
    | UApp(p, t1, t2) ->
        let t1 = aux t1 in
        let t2 = aux t2 in
        UApp(p, t1, t2)
  in
  match List.map aux (head::body) with
  | h::b -> (h, b)
  | [] -> [%bug] "replace_underscores: empty term list"


let generalize_tyvars t =
  let tyvars = term_collect_tyvars t in
  let names_and_subs =
    List.map begin fun (id, knd) ->
      let gen_name = if knd = KItype then "!" ^ id else id in
      (gen_name, (id, tybase (Tygenvar gen_name)))
    end tyvars
  in
  let (tyvars, tysub) = List.split names_and_subs in
  let t = term_map_on_tys (apply_sub_ty_tyvar tysub) t in
  (tyvars, t)

(** Typing for metaterms *)

let umetaterm_extract_if test t =
  let rec aux t =
    match t with
    | UTrue | UFalse -> []
    | UEq(a, b) ->
        uterms_extract_if test [a; b]
    | UPred(p, _) ->
        uterms_extract_if test [p]
    | UAsyncObj(l, g, _) ->
        uterms_extract_if test [l; g]
    | USyncObj(l, f, g, _) ->
        uterms_extract_if test [l;f;g]
    | UArrow(a, b) | UOr(a, b) | UAnd(a, b) ->
        (aux a) @ (aux b)
    | UBinding(_, tids, body) ->
        List.remove_all (fun id -> List.mem_assoc id tids) (aux body)
  in
  List.unique (aux t)

let umetaterm_nominals_to_tyctx t =
  ids_to_fresh_nominal_tyctx (umetaterm_extract_if is_nominal_name t)

let umetaterm_to_metaterm ?sign:_ t =
  let rec aux t =
    match t with
    | UTrue -> True
    | UFalse -> False
    | UEq(a, b) -> Eq(uterm_to_term a, uterm_to_term b)
    | UAsyncObj(l, g, r) ->
        let context = Context.normalize [uterm_to_term l] in
        let right = uterm_to_term g in
        Obj({context ; right ; mode = Async}, r)
    | USyncObj(l, f, g, r) ->
        let context = Context.normalize [uterm_to_term l] in
        let right = uterm_to_term g in
        let mode = Sync (uterm_to_term f) in
        Obj({context ; right ; mode}, r)
    | UArrow(a, b) -> Arrow(aux a, aux b)
    | UBinding(binder, tids, body) ->
        (* let () = match sign with *)
        (*   | Some sign -> List.iter (fun (_, ty) -> kind_check_poly sign [] ty) tids *)
        (*   | None -> () *)
        (* in *)
        let tids =
          List.map
            (fun (id, tyo) ->
              (id, match tyo with
                | Some ty -> ty
                | None -> fresh_tyvar ()))
            tids
        in
        Binding(binder, tids, aux body)
    | UOr(a, b) -> Or(aux a, aux b)
    | UAnd(a, b) -> And(aux a, aux b)
    | UPred(p, r) -> Pred(uterm_to_term p, r)
  in
  aux t

let umetaterm_to_string ?sign t =
  metaterm_to_string (umetaterm_to_metaterm ?sign t)

let umetaterm_to_formatted_string ?sign t =
  metaterm_to_formatted_string (umetaterm_to_metaterm ?sign t)

let check_meta_logic_quantification_type ty =
  iter_ty
    (fun bty ->
       if bty = propaty then
         failwith "Cannot quantify over type prop")
    ty

let check_nominal_ty ~is_itype ty =
  let Ty (_, target) = observe_ty ty in
  match target with
  | Tycons (c, _) when is_itype c ->
      failwithf
        "Type %s has kind itype and cannot be inhabited by nominal constants"
        (ty_to_string ty)
  | Tygenvar v when tyvar_base_knd v = KItype ->
      failwithf
        "Type variable %s has kind itype and cannot be inhabited by nominal constants"
        v
  | Typtr {contents = TV (_, _, KItype, _)} ->
      failwithf
        "Type %s has kind itype and cannot be inhabited by nominal constants"
        (ty_to_string ty)
  | Tycons _ | Tygenvar _ | Typtr {contents = TV (_, _, KType, _)} -> ()
  | Typtr {contents = TT _} ->
      [%bug] "check_nominal_ty: unexpected bound type pointer"

let check_pi_nominal ~is_itype ts =
  ignore
    (map_vars
       (fun v ->
          if v.name = Reserved.pi then
            match observe_ty v.ty with
            | Ty ([Ty ([tau], _)], _) ->
                check_nominal_ty ~is_itype tau
            | _ -> [%bug] "check_pi_nominal: unexpected type for pi")
       ts)

let constrain_pi_ktype ~is_itype ts =
  let eqns = ref [] in
  ignore
    (map_vars
       (fun v ->
          if v.name = Reserved.pi then
            match observe_ty v.ty with
            | Ty ([Ty ([tau], _)], _) ->
                eqns := (tau, fresh_tyvar ~knd:KType (), def_cinfo) :: !eqns
            | _ -> [%bug] "constrain_pi_ktype: unexpected type for pi")
       ts) ;
  if !eqns <> [] then unify_constraints ~is_itype !eqns

let check_meta_quantification ?(is_itype = fun _ -> false) t =
  let rec aux t =
    match t with
    | True | False | Eq _ | Obj _ | Pred _ -> ()
    | And(a, b) | Or(a, b) | Arrow(a, b) -> aux a; aux b
    | Binding(binder, tids, body) ->
        let tys = List.map snd tids in
        List.iter check_meta_logic_quantification_type tys ;
        if binder = Nabla then
          List.iter (check_nominal_ty ~is_itype) tys ;
        aux body
  in
  aux t

(* Equality may not compare terms whose types contain [prop].
   Schematic type variables are allowed here since they can never
   be instantiated with [prop] (first-order inference variables). *)
let check_eq_operand ty =
  if contains_prop ty then
    if eq_ty ty propty then
      failwith "Equality cannot be used to compare terms of type prop"
    else
      failwithf "Equality cannot be used to compare terms of type %s, \
                 which contains prop"
        (ty_to_string ty)

let ensure_no_prop_equality mt =
  let rec aux = function
    | True | False | Pred _ | Obj _ -> ()
    | And(a, b) | Or(a, b) | Arrow(a, b) -> aux a ; aux b
    | Binding(_, _, body) -> aux body
    | Eq(a, b) ->
        check_eq_operand (tc [] a) ; check_eq_operand (tc [] b)
  in
  aux mt

let make_async obj =
  match obj.mode with
  | Async -> obj
  | Sync focus ->
      { obj with
        mode = Async ;
        context = focus :: obj.context }

let metaterm_ensure_subordination sr t =
  let rec aux t =
    match t with
    | True | False -> ()
    | Eq(a, b) ->
        term_ensure_subordination sr a ;
        term_ensure_subordination sr b
    | Obj(obj, _) ->
        aux (async_to_member (make_async obj))
    | Arrow(a, b) | Or(a, b) | And(a, b) ->
        aux a ;
        aux b
    | Binding(_, tids, body) ->
        List.iter (Subordination.ensure sr) (List.map snd tids) ;
        aux body
    | Pred(p, _) ->
        term_ensure_subordination sr p
  in
  aux t

let reject_objseq t =
  let rec aux t =
    match t with
    | UAsyncObj _ | USyncObj _ ->
        failwith
          "Specification logic sequents are not allowed in a .thmod."
    | UTrue | UFalse -> ()
    | UEq _ -> ()
    | UArrow (a, b) | UOr (a, b) | UAnd (a, b) ->
        aux a ; aux b
    | UBinding (_, _, body) -> aux body
    | UPred _ -> ()
  in
  aux t

(** Utilities *)

let rec has_capital_head t =
  match t with
  | UCon(_, id, _) -> is_capital_name id
  | ULam _ -> false
  | UApp(_, t, _) -> has_capital_head t

(** globals *)

module Make (Env : ENV) = struct
  let lookup_type env id =
    match Env.get_kind env id with
    | Some k -> k
    | None -> failwithf "Unknown type constructor: %s" id

  let lookup_centry env id =
    match Env.get_const env id with
    | Some c -> c
    | None -> failwithf "Unknown constant: %s" id

  let lookup_const env id =
    freshen_ty (lookup_centry env id).pty

  let lookup_pty env id =
    (lookup_centry env id).pty

  let is_itype env c =
    match Env.get_kind env c with
    | Some k -> knd_result k = KItype
    | None -> false

  let kind_of env ty =
    kind_of_with (lookup_type env) ty

  let kind_check env ty =
    kind_check_with (lookup_type env) ty

  let kind_check_poly env {ty ; _} = kind_check env ty

  let infer_type_and_constraints env tyctx t =
    let eqns = ref [] in
    let add_constraint expected actual pos =
      eqns := (expected, actual, pos) :: !eqns
    in
    let rec aux tyctx t =
      match t with
      | UCon (p, id, tyo) ->
          let ty =
            match tyo with
            | Some ty -> ty
            | None -> fresh_tyvar ()
          in
          let ty' =
            try List.assoc id tyctx
            with Not_found -> lookup_const env id
          in
          add_constraint ty ty' (p, CArg) ;
          (UCon (p, id, Some ty), ty)
      | ULam (p, id, tyo, t) ->
          let ty =
            match tyo with
            | Some ty -> ty
            | None -> fresh_tyvar ()
          in
          let (t, body_ty) = aux ((id, ty) :: tyctx) t in
          (ULam (p, id, Some ty, t), tyarrow [ty] body_ty)
      | UApp (p, t1, t2) ->
          let (t1, ty1) = aux tyctx t1 in
          let (t2, ty2) = aux tyctx t2 in
          let (aty, rty) =
            match ty1 with
            | Ty ([], _) ->
                let aty = fresh_tyvar () in
                let rty = fresh_tyvar () in
                add_constraint (tyarrow [aty] rty) ty1 (get_pos t1, CFun) ;
                (aty, rty)
            | Ty (aty :: atys, bty) ->
                (aty, Ty (atys, bty))
          in
          add_constraint aty ty2 (get_pos t2, CArg) ;
          (UApp (p, t1, t2), rty)
    in
    let (t, ty) = aux tyctx t in
    (t, ty, List.rev !eqns)

  let tid_ensure_fully_inferred env (_id, ty) =
    if contains_tyvar ty then
      failwith "Types of variables are not fully determined" ;
    kind_check env ty

  let term_ensure_fully_inferred env t =
    let rec aux t =
      match observe (hnorm t) with
      | Var v -> tid_ensure_fully_inferred env (v.name, v.ty)
      | DB _i -> ()
      | App (h, args) -> aux h ; List.iter aux args
      | Lam (_tys, body) -> aux body
      | _ -> [%bug] "term_ensure_fully_inferred: unexpected term form"
    in
    aux t

  let metaterm_ensure_fully_inferred env t =
    let rec aux t =
      match t with
      | True | False -> ()
      | And (a, b) | Or (a, b) | Arrow (a, b) -> aux a ; aux b
      | Binding (_, tids, body) ->
          List.iter (tid_ensure_fully_inferred env) tids ;
          aux body
      | Eq (a, b) ->
          term_ensure_fully_inferred env a ;
          term_ensure_fully_inferred env b
      | Obj (obj, _) ->
          Context.iter (term_ensure_fully_inferred env) obj.context ;
          begin match obj.mode with
          | Async -> ()
          | Sync focus -> term_ensure_fully_inferred env focus
          end ;
          term_ensure_fully_inferred env obj.right
      | Pred (p, _) ->
          term_ensure_fully_inferred env p
    in
    aux t

  let type_uterm ?partial_infer ?expected_ty env ~ctx t =
    let nominal_tyctx = uterm_nominals_to_tyctx t in
    let tyctx =
      (List.map (fun (id, t) -> (id, tc [] t)) ctx)
      @ nominal_tyctx
    in
    let (t, ty, eqns) = infer_type_and_constraints env tyctx t in
    let eqns =
      match expected_ty with
      | None -> eqns
      | Some exp_ty -> (exp_ty, ty, (get_pos t, CArg)) :: eqns
    in
    unify_constraints ~is_itype:(is_itype env) eqns ;
    let ctx = ctx @ (tyctx_to_nominal_ctx nominal_tyctx) in
    let result = replace_term_vars ctx (uterm_to_term t) in
    (match partial_infer with
     | None ->
         term_ensure_fully_inferred env result ;
         check_pi_nominal ~is_itype:(is_itype env) [result]
     | Some _ -> ()) ;
    term_ensure_subordination (Env.get_sr env) result ;
    result

  let type_uclause ?(register_clause = fun _ _ -> ()) ?seen_clause env (cname, head, body) =
    if has_capital_head head then
      failwith "Clause has flexible (i.e., non-atomic) head" ;
    let head, body = replace_underscores head body in
    let cids = uterms_extract_if is_capital_name (head :: body) in
    let get_imp_form head body =
      let impfy imp f = binop Reserved.imp f imp in
      List.fold_left impfy head (List.rev body)
    in
    let imp_form = get_imp_form head body in
    let get_pi_form ids body =
      let pify id pi =
        let pos = get_pos pi in
        let abs = ULam (pos, id, None, pi) in
        UApp (pos, predefined Reserved.pi pos, abs)
      in
      List.fold_right pify ids body
    in
    let pi_form = get_pi_form cids imp_form in
    let result = type_uterm ~partial_infer:true env ~ctx:[] pi_form in
    let rec peel_pis n t =
      if n <= 0 then t
      else
        match observe (hnorm t) with
        | App (pi, [abs]) when is_pi pi ->
            begin match observe (hnorm abs) with
            | Lam ([_], body) -> peel_pis (n - 1) body
            | _ -> t
            end
        | _ -> t
    in
    let inner = peel_pis (List.length cids) result in
    constrain_pi_ktype ~is_itype:(is_itype env) [inner] ;
    let result = generalize_tyvars result in
    let _ = check_pi_quantification [snd result] in
    begin match cname with
    | None -> ()
    | Some cname ->
        begin match seen_clause with
        | Some seen when seen cname ->
            failwithf "Clause named %S already seeen" cname
        | _ -> ()
        end ;
        register_clause cname result
    end ;
    result

  let infer_constraints env ~tyctx t =
    let rec aux tyctx t =
      match t with
      | UTrue | UFalse -> (t, [])
      | UEq (a, b) ->
          let (a, aty, aeqns) = infer_type_and_constraints env tyctx a in
          let (b, bty, beqns) = infer_type_and_constraints env tyctx b in
          (UEq (a, b),
           aeqns @ beqns @ [(aty, bty, (get_pos b, CArg))])
      | UAsyncObj (l, g, r) ->
          let (l, lty, leqns) = infer_type_and_constraints env tyctx l in
          let (g, gty, geqns) = infer_type_and_constraints env tyctx g in
          (UAsyncObj (l, g, r),
           leqns @ geqns @ [(olistty, lty, (get_pos l, CArg));
                            (oty, gty, (get_pos g, CArg))])
      | USyncObj (l, f, g, r) ->
          let (l, lty, leqns) = infer_type_and_constraints env tyctx l in
          let (f, fty, feqns) = infer_type_and_constraints env tyctx f in
          let (g, gty, geqns) = infer_type_and_constraints env tyctx g in
          (USyncObj (l, f, g, r),
           leqns @ feqns @ geqns @
           [(olistty, lty, (get_pos l, CArg));
            (oty, fty, (get_pos f, CArg));
            (oty, gty, (get_pos g, CArg))])
      | UArrow (a, b) | UOr (a, b) | UAnd (a, b) ->
          let (a, aeqns) = aux tyctx a in
          let (b, beqns) = aux tyctx b in
          let t =
            match t with
            | UArrow _ -> UArrow (a, b)
            | UOr _ -> UOr (a, b)
            | _ -> UAnd (a, b)
          in
          (t, aeqns @ beqns)
      | UBinding (b, tids, body) ->
          let knd = if b = Nabla then KType else KItype in
          let tids_concrete =
            List.map
              (fun (id, tyo) ->
                (id, match tyo with
                  | Some ty -> ty
                  | None -> fresh_tyvar ~knd ()))
              tids
          in
          let tids = List.map (fun (id, ty) -> (id, Some ty)) tids_concrete in
          let (body, beqns) =
            aux (List.rev_app tids_concrete tyctx) body
          in
          (UBinding (b, tids, body), beqns)
      | UPred (p, r) ->
          let (p, pty, peqns) = infer_type_and_constraints env tyctx p in
          (UPred (p, r), peqns @ [(propty, pty, (get_pos p, CArg))])
    in
    aux tyctx t

  let type_umetaterm ?(allow_objseq = true) env ?(ctx=[]) t =
    if not allow_objseq then reject_objseq t ;
    let nominal_tyctx = umetaterm_nominals_to_tyctx t in
    let tyctx =
      (List.map (fun (id, t) -> (id, tc [] t)) ctx)
      @ nominal_tyctx
    in
    let (t, eqns) = infer_constraints env ~tyctx t in
    unify_constraints ~is_itype:(is_itype env) eqns ;
    let ctx = ctx @ (tyctx_to_nominal_ctx nominal_tyctx) in
    let result = replace_metaterm_vars ctx (umetaterm_to_metaterm t) in
    metaterm_ensure_fully_inferred env result ;
    metaterm_ensure_subordination (Env.get_sr env) result ;
    let is_it = is_itype env in
    check_meta_quantification ~is_itype:is_it result ;
    check_pi_nominal ~is_itype:is_it (collect_terms result) ;
    ensure_no_prop_equality result ;
    result

  let type_udef ?(allow_objseq = true) env (head, body) =
    if not allow_objseq then begin
      reject_objseq head ;
      reject_objseq body
    end ;
    let cids = umetaterm_extract_if is_capital_name head in
    let capital_tyctx = ids_to_fresh_tyctx cids in
    let head_nominal_tyctx =
      ids_to_fresh_nominal_tyctx (umetaterm_extract_if is_nominal_name head)
    in
    let body_nominal_tyctx =
      ids_to_fresh_nominal_tyctx (umetaterm_extract_if is_nominal_name body)
    in
    let head_tyctx = capital_tyctx @ head_nominal_tyctx in
    let body_tyctx = capital_tyctx @ body_nominal_tyctx in
    let (head, eqns1) = infer_constraints env ~tyctx:head_tyctx head in
    let (body, eqns2) = infer_constraints env ~tyctx:body_tyctx body in
    unify_constraints ~is_itype:(is_itype env) (eqns1 @ eqns2) ;
    let head_ctx =
      (tyctx_to_ctx capital_tyctx)
      @ (tyctx_to_nominal_ctx head_nominal_tyctx)
    in
    let body_ctx =
      (tyctx_to_ctx capital_tyctx)
      @ (tyctx_to_nominal_ctx body_nominal_tyctx)
    in
    let (rhead, rbody) =
      (replace_metaterm_vars head_ctx (umetaterm_to_metaterm head),
       replace_metaterm_vars body_ctx (umetaterm_to_metaterm body))
    in
    metaterm_ensure_fully_inferred env rhead ;
    metaterm_ensure_fully_inferred env rbody ;
    let sr = Env.get_sr env in
    metaterm_ensure_subordination sr rhead ;
    metaterm_ensure_subordination sr rbody ;
    let is_it = is_itype env in
    check_meta_quantification ~is_itype:is_it rhead ;
    check_meta_quantification ~is_itype:is_it rbody ;
    check_pi_nominal ~is_itype:is_it (collect_terms rhead @ collect_terms rbody) ;
    ensure_no_prop_equality rhead ;
    ensure_no_prop_equality rbody ;
    (rhead, rbody)

  let type_udefs ?allow_objseq env udefs =
    List.map (type_udef ?allow_objseq env) udefs
end
