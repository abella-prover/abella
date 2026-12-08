(****************************************************************************)
(* An implemention of Higher-Order Pattern Unification                      *)
(* Copyright (C) 2006-2009 Nadathur, Linnell, Baelde, Ziegler, Gacek        *)
(* Copyright (C) 2013-2022 Inria (Institut National de Recherche            *)
(*                                en Informatique et en Automatique)        *)
(*                                                                          *)
(* This file is part of Abella.                                             *)
(*                                                                          *)
(* Abella is free software: you can redistribute it and/or modify           *)
(* it under the terms of the GNU General Public License as published by     *)
(* the Free Software Foundation, either version 3 of the License, or        *)
(* (at your option) any later version.                                      *)
(*                                                                          *)
(* Abella is distributed in the hope that it will be useful,                *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of           *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the            *)
(* GNU General Public License for more details.                             *)
(*                                                                          *)
(* You should have received a copy of the GNU General Public License        *)
(* along with Abella.  If not, see <http://www.gnu.org/licenses/>.          *)
(****************************************************************************)

let show_tag = false
let show_ty  = false
let show_ts  = false

open Extensions

type id = string

type tyvar = id
type tycons = id

type knd = Knd of int
type ty = Ty of ty list * aty
and aty =
  | Tygenvar of tyvar
  | Typtr of typtr
  | Tycons of tycons * ty list
and typtr = in_typtr ref
and in_typtr = TV of tyvar * ty_order * ty_source | TT of ty
and ty_order = First | Any
and ty_source = id option

(* Utilities for constructing and deconstructing terms *)

let rec observe_ty ty =
  match ty with
  | Ty (args, aty) as ty0 ->
      (match aty with
       | Typtr ({contents=TT t} as r) ->
           (match observe_ty t with
            | Ty (targs, taty) as tob ->
                (* Path compression: shorten TT chains *)
                if t != tob then r := TT tob ;
                if args == [] then tob
                else if targs == [] then Ty (args, taty)
                else Ty (args @ targs, taty))
       | (Tycons _ | Tygenvar _ | Typtr _) -> ty0)

let rec eq_ty ty1 ty2 =
  match observe_ty ty1, observe_ty ty2 with
  | Ty (args1, aty1), Ty (args2, aty2) ->
      eq_aty aty1 aty2 && eq_tys args1 args2
and eq_aty aty1 aty2 =
  match aty1, aty2 with
  | Tygenvar v1, Tygenvar v2 -> v1 = v2
  | Typtr {contents=TV (v1, _, _)}, Typtr {contents=TV (v2, _, _)} -> v1 = v2
  | Tycons (c1, tys1), Tycons (c2, tys2) ->
      c1 = c2 && eq_tys tys1 tys2
  | _, _ -> false
and eq_tys tys1 tys2 =
  match tys1, tys2 with
  | [], [] -> true
  | ty1 :: tys1, ty2 :: tys2 -> eq_ty ty1 ty2 && eq_tys tys1 tys2
  | _, _ -> false

let eq_tid (id1,ty1) (id2,ty2) =
  id1 = id2 && eq_ty ty1 ty2

let iter_ty f ty =
  let rec aux ty =
    match observe_ty ty with
    | Ty(tys, bty) ->
       List.iter aux tys;
       f bty;
       match bty with
       | Tycons (_c,args) -> List.iter aux args
       | Typtr {contents=TT _} ->
           [%bug] "iter_ty: unexpected bound type pointer"
       | _ -> ()
  in
  aux ty

type tag = Eigen | Constant | Logic | Nominal

module Itab = Map.Make (String)
module Iset = struct
    include Set.Make (String)
    let of_list l =
      List.fold_left (fun s x -> add x s) empty l
  end

type var = {
  name : id ;
  tag  : tag ;
  ts   : int ;
  ty   : ty ;
}

let eq_var v1 v2 =
  v1.name = v2.name && v1.tag = v2.tag && v1.ts = v2.ts
  && eq_ty v1.ty v2.ty


type tyctx = (id * ty) list

type term =
  | Var  of var
  | DB   of int
  | Lam  of tyctx * term
  | App  of term * term list
  | Susp of term * int * int * env
  | Ptr  of ptr
and ptr = in_ptr ref
and in_ptr = V of var | T of term
and env = envitem list
and envitem = Dum of int | Binding of term * int

(* Utilities for constructing and deconstructing terms *)

(* bind_state for variables is a list of (var, old_value, new_value).
   It is defined early so that [deref] path compression can be trailed
   and thus undone on backtracking. *)
type bind_state_var = (ptr * in_ptr * term) list
let bind_state_var : bind_state_var ref = ref []

let rec deref = function
  | Ptr ({contents=T t} as r) ->
      let tob = deref t in
      if t != tob then begin
        bind_state_var := (r, !r, tob) :: !bind_state_var ;
        r := T tob
      end ;
      tob
  | t -> t

let observe_var_ty v =
  let ty = observe_ty v.ty in
  if ty == v.ty then v else {v with ty}

let rec observe = function
  | Ptr {contents=T d} -> observe d
  | Ptr {contents=V v} -> Var (observe_var_ty v)
  | t -> t


let rec deep_copy t =
  match t with
  | Ptr {contents = T t} -> deep_copy t
  | Lam (cx, t) -> Lam (cx, deep_copy t)
  | App (t, ts) -> App (deep_copy t, List.map deep_copy ts)
  | Susp (t, ol, nl, e) -> Susp (deep_copy t, ol, nl, deep_copy_env e)
  | Ptr _ | DB _ | Var _ -> t

and deep_copy_env e = List.map deep_copy_env_item e

and deep_copy_env_item item =
  match item with
  | Binding (t, n) -> Binding (deep_copy t, n)
  | Dum _ -> item

let db n = DB n

let get_ctx_tys tyctx = List.map snd tyctx

let rec lambda idtys t =
  if idtys = [] then t else
    match t with
      | Lam (idtys',t') -> lambda (idtys @ idtys') t'
      | _ -> Lam (idtys,t)

let app a b =
  if b = [] then
    a
  else
    match observe a with
      | App(a,c) -> App (a,c @ b)
      | _ -> App (a,b)

let susp t ol nl e = Susp (t,ol,nl,e)


(* Normalization and Equality *)

(* Raise the substitution *)
let rec add_dummies env n m =
  match n with
    | 0 -> env
    | _ -> let n'= n-1 in ((Dum (m+n'))::(add_dummies env n' m))

(** Make an environment appropriate to [n] lambda abstractions applied to
    the arguments in [args]. Return the environment together with any
    remaining lambda abstractions and arguments. (There can not be both
    abstractions and arguments left over). *)
let make_env n args =
  let rec aux n args e =
    if n = 0 || args = []
    then (e, n, args)
    else aux (n-1) (List.tl args) (Binding(List.hd args, 0)::e)
  in aux n args []

(** Head normalization function.*)
let rec hnorm term =
  match observe term with
    | Var _
    | DB _ -> term
    | Lam(idtys,t) -> lambda idtys (hnorm t)
    | App(t,args) ->
        let t = hnorm t in
          begin match observe t with
            | Lam(idtys,t) ->
                let n = List.length idtys in
                let e, n', args' = make_env n args in
                let ol = List.length e in
                  if n' > 0
                  then hnorm (susp (lambda (List.drop (n-n') idtys) t) ol 0 e)
                  else hnorm (app (susp t ol 0 e) args')
            | _ -> app t args
          end
    | Susp(t,ol,nl,e) ->
        let t = hnorm t in
          begin match observe t with
            | Var _ -> t
            | DB i ->
                if i > ol then
                  (* The index points to something outside the suspension *)
                  db (i-ol+nl)
                else
                  (* The index has to be substituted for [e]'s [i]th element *)
                  begin match List.nth e (i-1) with
                    | Dum l -> db (nl - l)
                    | Binding (t,l) -> hnorm (susp t 0 (nl-l) [])
                  end
            | Lam(idtys,t) ->
                let n = List.length idtys in
                  lambda idtys (hnorm (susp t (ol+n) (nl+n) (add_dummies e n nl)))
            | App(t,args) ->
                let wrap x = susp x ol nl e in
                  hnorm (app (wrap t) (List.map wrap args))
            | Susp _ -> [%bug] "hnorm: unexpected suspension"
            | Ptr _ -> [%bug] "hnorm: unexpected pointer"
          end
    | Ptr _ -> [%bug] "hnorm: unexpected pointer term"

let rec eq t1 t2 =
  match observe (hnorm t1), observe (hnorm t2) with
    | DB i1, DB i2 -> i1 = i2
    | Var v1, Var v2 -> eq_var v1 v2
    | App(h1,l1), App(h2,l2) ->
        List.length l1 = List.length l2 &&
        List.for_all2 eq (h1::l1) (h2::l2)
    | Lam(idtys1,t1), Lam(idtys2,t2) ->
        List.for_all2 eq_ty (get_ctx_tys idtys1) (get_ctx_tys idtys2)
        && eq t1 t2
    | _ -> false

let eq_idterm (id1,t1) (id2,t2) =
  id1 = id2 && eq t1 t2

(* Binding a variable to a term. The *contents* of the cell representing the
 * variable is a reference which must be updated. Also the variable must
 * not be made a reference to itself. *)

let getref = function
  | Ptr t -> t
  | _ -> [%bug] "getref: expected a pointer"

let bind v t =
  let dv = getref (deref v) in
  let dt = deref t in
    assert (match dt with Ptr r -> dv != r | _ -> true) ;
    bind_state_var := (dv, !dv, dt) :: !bind_state_var ;
    dv := T dt

(* Binding a type variable to a type, similar to binding of term variables *)

(* Trail for type bindings. [TBind] records a normal [TT] assignment;
   [TDown] records a first-order downgrade [Any -> First] (including
   provenance source), which must also be undone on backtracking. *)
type ty_trail =
  | TBind of (typtr * in_typtr * ty)
  | TDown of (typtr * in_typtr * in_typtr)
type bind_state_ty = ty_trail list
let bind_state_ty : bind_state_ty ref = ref []

let getref_ty = function
  | Typtr t -> t
  | _ -> [%bug] "getref_ty: expected a type pointer"

let raw_bind_trailed dv dt =
  bind_state_ty := TBind (dv, !dv, dt) :: !bind_state_ty ;
  dv := TT dt

let merge_source old_src constraining_src =
  match old_src with
  | Some _ -> old_src
  | None -> constraining_src

let raw_downgrade_trailed r old constraining_src =
  let new_val =
    begin match old with
    | TV (name, _, old_src) ->
        TV (name, First, merge_source old_src constraining_src)
    | TT _ -> [%bug] "raw_downgrade_trailed: expected TV"
    end
  in
  bind_state_ty := TDown (r, old, new_val) :: !bind_state_ty ;
  r := new_val

let raw_bind_untrailed dv dt =
  dv := TT dt

let raw_downgrade_untrailed ?(constraining_src=None) r =
  begin match !r with
  | TV (name, Any, old_src) ->
      r := TV (name, First, merge_source old_src constraining_src)
  | TV (_, First, _) -> ()
  | TT _ -> [%bug] "raw_downgrade_untrailed: expected TV"
  end

(* Bind state consists of these of terms and types *)
type bind_state = bind_state_var * bind_state_ty

(* Retrieve or reset the bind state *)
let get_bind_state () = (!bind_state_var, !bind_state_ty)

let clear_bind_state () =
  List.iter (fun (v, ov, _nv) -> v := ov) !bind_state_var ;
  List.iter begin function
    | TBind (tv, tov, _) -> tv := tov
    | TDown (tv, tov, _) -> tv := tov
  end !bind_state_ty ;
  bind_state_var := [] ;
  bind_state_ty := []

let set_bind_state (state_var, state_ty) =
  clear_bind_state () ;
  (* Replay only real bindings (old = V / TV); drop path-compression
     entries (old = T / TT) which are semantically redundant. *)
  List.iter (fun (v, ov, nv) ->
      match ov with
      | V _ -> bind (Ptr v) nv
      | T _ -> ()) (List.rev state_var) ;
  List.iter begin function
    | TBind (tv, tov, tnv) ->
        begin match tov with
        | TV _ ->
            let dv = tv in
            bind_state_ty := TBind (dv, !dv, tnv) :: !bind_state_ty ;
            dv := TT tnv
        | TT _ -> ()
        end
    | TDown (tv, tov, tnew) ->
        begin match tov with
        | TV _ ->
            bind_state_ty := TDown (tv, !tv, tnew) :: !bind_state_ty ;
            tv := tnew
        | TT _ -> ()
        end
  end (List.rev state_ty)

(* Rewrite the new values in a bind state. Used to keep stored bind
   states consistent after eigenvariables are renamed: renamed
   variables are always free, hence never occur as bound keys, so
   only new values need rewriting. *)
let map_bind_state_terms f (state_var, state_ty) =
  (List.map (fun (v, ov, nv) -> (v, ov, f nv)) state_var, state_ty)


(* make state undoable *)
let () = State.make () ~copy:get_bind_state ~assign:(fun () st -> set_bind_state st)

(* Scoped bind state is more efficient than regular bind state, but it
   must always be used in a lexically scoped fashion. The unwind_state
   wraps a function with a scoped get and set. *)

type scoped_bind_state = int * int

let get_bind_len () =
  (List.length (!bind_state_var), List.length (!bind_state_ty))
let get_scoped_bind_state () = get_bind_len ()

let set_scoped_bind_state_var state =
  while (List.length !bind_state_var) > state do
    match !bind_state_var with
      | (v, ov, _nv)::rest ->
          v := ov ;
          bind_state_var := rest ;
      | [] -> [%bug] "set_scoped_bind_state_var: bind state shrank"
  done

let set_scoped_bind_state_ty state =
  while (List.length !bind_state_ty) > state do
    match !bind_state_ty with
      | TBind (v, ov, _) :: rest ->
          v := ov ;
          bind_state_ty := rest ;
      | TDown (v, ov, _) :: rest ->
          v := ov ;
          bind_state_ty := rest ;
      | [] -> [%bug] "set_scoped_bind_state_ty: bind state shrank"
  done

let set_scoped_bind_state (sv, st) =
  set_scoped_bind_state_var sv;
  set_scoped_bind_state_ty st

let unwind_state f x =
  let state = get_scoped_bind_state () in
  let result = f x in
  set_scoped_bind_state state ;
  result

(* Recursively raise dB indices and abstract over variables
 * selected by [test]. Indices unprotected by abstractions
 * are incremented. *)
let abstract test =
  let rec aux n t = match t with
    | DB i -> DB (if i < n then i else i + 1)
    | App(h,ts) -> App(aux n h, List.map (aux n) ts)
    | Lam(idtys,s) -> Lam (idtys, aux (n + List.length idtys) s)
    | Ptr {contents=T t} -> Ptr (ref (T (aux n t)))
    | Ptr {contents=V v} -> if test t v.name then DB n else t
    | Var _ -> [%bug] "abstract: unexpected variable reference"
    | Susp _ -> [%bug] "abstract: unexpected suspension"
  in aux

(** Abstract [t] over constant or variable named [id]. *)
let abstract id ty t =
  lambda [(id,ty)] (abstract (fun _t id' -> id' = id) 1 t)

(** Utilities.
  * Easy creation of constants and variables, with sharing. *)

let nominal_var name ty =
  Ptr (ref (V {name=name; ts=max_int; tag=Nominal; ty=ty}))

let var tag name ts ty =
  if tag = Nominal then
    nominal_var name ty
  else
    Ptr (ref (V { name=name ; ts=ts ; tag=tag ; ty=ty }))

let const ?(ts=0) s ty =
  Ptr (ref (V { name=s ; ts=ts ; tag=Constant ; ty=ty}))

module Notations =
struct
  let (//) = lambda
  let (^^) = app
end


let prefix = function
  | Constant -> "c"
  | Logic -> "?"
  | Eigen -> "_"
  | Nominal -> "n"

let fresh =
  let varcount = ref 1 in
    fun () ->
      let i = !varcount in
        incr varcount ;
        i

let fresh ?(tag=Logic) ts ty =
  let i = fresh () in
  let name = (prefix tag) ^ (string_of_int i) in
    var tag name ts ty

let remove_trailing_numbers s =
  let rec scan i =
    if i < 0 then 0 else
    match s.[i] with
    | '0' .. '9' -> scan (i - 1)
    | _ -> i + 1
  in
  let len = scan (String.length s - 1) in
  String.sub s 0 len

let fresh_name name used =
  let basename = remove_trailing_numbers name in
  let rec aux i =
    let name = basename ^ (string_of_int i) in
      if List.mem_assoc name used then
        aux (i+1)
      else
        name
  in
    (* Try to avoid any renaming *)
    if List.mem_assoc name used then
      aux 1
    else
      name

let fresh_wrt ~ts tag name ty used =
  let name = fresh_name name used in
  let v = var tag name ts ty in
    (v, (name, v)::used)

let term_to_var t =
  match observe (hnorm t) with
    | Var v -> v
    | _ -> [%bug] "term_to_var: expected a variable"

(* Select all variable references which satisfy f *)
let select_var_refs f ts =
  let rec fv acc t =
    let t = hnorm t in
      match observe t with
        | Var v -> if f v then t::acc else acc
        | App (h, ts) -> List.fold_left fv (fv acc h) ts
        | Lam (_idtys, t') -> fv acc t'
        | DB _ -> acc
        | Susp _ -> [%bug] "select_var_refs: unexpected suspension"
        | Ptr _ -> [%bug] "select_var_refs: unexpected pointer"
  in
    List.fold_left fv [] ts

let find_var_refs tag ts =
  List.unique ~cmp:eq (select_var_refs (fun v -> v.tag = tag) ts)

let find_vars tag ts =
  List.map term_to_var (find_var_refs tag ts)

let map_vars f ts =
  select_var_refs (fun _v -> true) ts
  |> List.rev
  |> List.unique ~cmp:eq
  |> List.map term_to_var
  |> List.map f

let get_used ts =
  select_var_refs (fun _v -> true) ts
  |> List.rev
  |> List.unique ~cmp:eq
  |> List.map (fun t -> ((term_to_var t).name, t))

(* Pretty printing *)

let tag2str = function
  | Constant -> "c"
  | Eigen -> "e"
  | Logic -> "l"
  | Nominal -> "n"

let abs_name = "x"

let arrow_op = Pretty.FMT " ->@ "
let space_op = Pretty.FMT " "

let rec pretty_ty ty =
  match observe_ty ty with
  | Ty (args, targ) ->
  let open Pretty in
  let args = List.map pretty_ty args in
  (* Pretty print format for atomic types *)
  let targ = pretty_aty targ in
  List.fold_right begin fun arg targ ->
    Opapp (1, Infix (RIGHT, arg, arrow_op, targ))
  end args targ

and pretty_aty aty =
  let open Pretty in
  match aty with
  | Tygenvar v
  | Typtr {contents=TV (v, _, _)} ->
     Atom (STR v)
  | Typtr {contents=TT t} -> pretty_ty t
  | Tycons (c,args) ->
     let cty = Atom (STR c) in
     let cargs = List.map pretty_ty args in
     List.fold_left begin fun aty arg ->
       Opapp (1, Infix (LEFT, aty, space_op, arg))
       end cty cargs

let format_ty fmt ty =
  Format.pp_open_box fmt 2 ; begin
    Pretty.print fmt (pretty_ty ty)
  end ; Format.pp_close_box fmt ()

let ty_to_string ty =
  let ty = observe_ty ty in
  let buf = Buffer.create 19 in
  let fmt = Format.formatter_of_buffer buf in
  Format.pp_set_margin fmt max_int ;
  format_ty fmt ty ;
  Format.pp_print_flush fmt () ;
  Buffer.contents buf

let var_to_string v =
  let (bef, aft) = if show_tag || show_ts || show_ty then ("$(", ")") else ("", "") in
  bef ^ begin
    v.name
    ^ (if show_tag then "!" ^ tag2str v.tag else "")
    ^ (if show_ts then "/" ^ string_of_int v.ts else "")
    ^ (if show_ty then ":" ^ ty_to_string v.ty else "")
  end ^ aft

let rec knd_to_string = function
  | Knd 0 -> "Type"
  | Knd i -> "Type -> " ^ (knd_to_string (Knd (i-1)))

let atomic s = Pretty.(Atom (STR s))

let db_to_string cx0 i0 =
  let rec spin cx i =
    match cx, i with
    | [], _ -> abs_name ^ string_of_int (i0 - List.length cx0 + 1)
    | (x, _) :: _, 1 -> x
    | _ :: cx, _ -> spin cx (i - 1)
  in
  spin cx0 i0

let adjoin cx (x, ty) =
  let x' = fresh_name x cx in
  (x', ty) :: cx

let print_app f ts =
  let open Pretty in
  Bracket {
    left = STR "" ;
    right = STR "" ;
    trans = TRANSPARENT ;
    indent = 2 ;
    inner = List.fold_left begin fun f t ->
        Opapp (200, Infix (LEFT, f, FMT "@ ", t))
      end f ts }

let rec pretty_term (cx : tyctx) (t0 : term) =
    match observe (hnorm t0) with
    | Var v -> atomic (var_to_string v)
    | DB i -> atomic (db_to_string cx i)
    | Lam (vs, t) -> begin
        let tcx = map_vars (fun v -> (v.name, v.ty)) [t] in
        let rec spin cx vs =
          match vs with
          | [] -> pretty_term cx t
          | (x, ty) :: vs ->
              let x = fresh_name x tcx in
              let cx = adjoin cx (x, ty) in
              let x = fst (List.hd cx) in
              let tys = (if show_ty then ":" ^ ty_to_string ty else "") in
              Pretty.(Bracket { left = STR (x ^ tys ^ "\\") ;
                                right = STR "" ;
                                indent = 2 ;
                                inner = spin cx vs ;
                                trans = TRANSPARENT })
        in
        spin cx vs
      end
    | App (t, ts) -> begin
        match observe (hnorm t), ts with
        | Var {name; _}, [a; b] when name = Reserved.imp ->
            Pretty.(Opapp (100, Infix (RIGHT, pretty_term cx a,
                                     FMT " =>@ ", pretty_term cx b)))
        | Var {name; _}, [a; b] when name = Reserved.amp ->
            Pretty.(Opapp (120, Infix (LEFT, pretty_term cx a,
                                     FMT " &@ ", pretty_term cx b)))
        | Var {name; _}, [a; b] when name = Reserved.cons ->
            Pretty.(Opapp (130, Infix (RIGHT, pretty_term cx a,
                                       FMT " ::@ ", pretty_term cx b)))
        | Var {name = q; _}, [a] when q = Reserved.pi || q = Reserved.sigma -> begin
            match observe (hnorm a) with
            | Lam ([x, ty], t) ->
              let tys = (if show_ty then ":" ^ ty_to_string ty else "") in
                Pretty.(Opapp (50, Prefix (STR (q ^ " " ^ x ^ tys ^ "\\"),
                                           pretty_term (adjoin cx (x, ty)) t)))
            | a ->
                print_app Pretty.(Atom (STR Reserved.pi)) [pretty_term cx a]
          end
        | _, [u] -> begin
            let rec get_repeat n u =
              match observe (hnorm u) with
              | App (f, [u]) when eq t f ->
                  get_repeat (n + 1) u
              | u -> (n, u)
            in
            let (n, u) = get_repeat 1 u in
            let t = pretty_term cx t in
            let u = pretty_term cx u in
            let t = if n = 1 then t else
                Pretty.(Opapp (210, Postfix (t, STR ("^" ^ string_of_int n))))
            in
            print_app t [u]
          end
        | _ ->
            print_app (pretty_term cx t) (List.map (pretty_term cx) ts)
      end
    | _ -> [%bug] "pretty_term: unexpected term form"

let format_term ?(cx=[]) ff t =
  Format.pp_open_box ff 2 ; begin
    Pretty.print ff (pretty_term cx t) ;
  end ; Format.pp_close_box ff ()

let term_to_string ?(cx=[]) t =
  let buf = Buffer.create 19 in
  let ff = Format.formatter_of_buffer buf in
  format_term ~cx ff t ;
  Format.pp_print_flush ff () ;
  Buffer.contents buf

let term_to_name t =
  (term_to_var t).name

let term_to_pair t =
  (term_to_name t, t)

let is_free t =
  match t with
    | Ptr {contents=V _} -> true
    | Ptr {contents=T _} -> false
    | _ -> [%bug] "is_free: expected a pointer"

let is_nominal t =
  match observe (hnorm t) with
    | Var {tag=Nominal; _} -> true
    | _ -> false

let term_head t =
  let rec aux t args =
    match hnorm t with
    | Ptr {contents = T t; _} -> aux t args
    | (Var _ | Ptr {contents = V _; _}) as t -> Some (t, args)
    | App (t, targs) -> aux t (targs @ args)
    | _ -> None
  in
  aux t []

let term_head_ty t =
  match term_head t with
  | None -> [%bug] "term_head_ty: term has no head"
  | Some (h, _args) -> (term_to_var h).ty

let term_head_name t =
  match term_head t with
    | Some (t, _) -> term_to_name t
    | None -> [%bug] "term_head_name: term has no head"

let is_head_name name t =
  match term_head t with
    | Some (Ptr {contents=V v}, _) when v.name = name -> true
    | _ -> false

let extract_tids test terms =
  terms
  |> map_vars (fun v -> (v.name, v.ty))
  |> List.find_all (fun (id, _ty) -> test id)
  |> List.unique ~cmp:eq_tid

let is_capital_name str =
  String.length str > 0 &&
  not (String.contains str '.') &&
  match str.[0] with
    | 'A'..'Z' -> true
    | _ -> false

let capital_tids terms =
  extract_tids is_capital_name terms

let rec all_numbers s pos len =
  pos >= len ||
  (s.[pos] >= '0' && s.[pos] <= '9' && all_numbers s (pos + 1) len)

let is_nominal_name str =
  String.length str > 1 &&
  str.[0] == 'n' &&
  all_numbers str 1 (String.length str)

let nominal_tids terms =
  extract_tids is_nominal_name terms

let has_head test t =
  let rec aux t =
    match observe (hnorm t) with
      | Var v -> test v
      | App(h, _) -> aux h
      | _ -> false
  in
    aux t

let has_logic_head t =
  has_head (fun v -> v.tag = Logic) t

let has_eigen_head t =
  has_head (fun v -> v.tag = Eigen) t

(* Kinding *)
let kind i = Knd i
let kincr = function Knd i -> Knd (i+1)
let karity = function Knd i -> i

(* Typing *)
let atyvar ?(order=Any) ?source str = Typtr (ref (TV (str, order, source)))
let atybase tyc = Tycons (tyc,[])
let atyapp aty ty =
  match aty with
  | Tycons (c,tys) -> Tycons (c, tys@[ty])
  | _ -> [%bug] "atyapp: expected a type constructor"

let tyarrow tys ty =
  match observe_ty ty with
    | Ty(tys', bty) -> Ty(tys @ tys', bty)

let tybase bty =
  Ty([], bty)

let aty_to_string aty =
  ty_to_string (tybase aty)

let oaty = (atybase Reserved.o)
let oty = tybase oaty
let olistaty = (atyapp (atybase "list") oty)
let olistty = tybase olistaty
let propaty = (atybase Reserved.prop)
let propty = tybase propaty

exception Is_prop
let ensure_not_prop aty =
  if aty = propaty then raise Is_prop

let contains_prop ty =
  match iter_ty ensure_not_prop ty with
  | () -> false
  | exception Is_prop -> true


let rec tc (tyctx:tyctx) t =
  let ty =
    match observe (hnorm t) with
    | DB i -> snd (List.nth tyctx (i-1))
    | Var v -> v.ty
    | App(h,args) ->
       let arg_tys = List.map (tc tyctx) args in
       let Ty(tys, bty) = tc tyctx h in
       let n = List.length arg_tys in
       let rec prefix_eq tys arg_tys =
         match tys, arg_tys with
         | _, [] -> true
         | ty :: tys, arg_ty :: arg_tys ->
             eq_ty ty arg_ty && prefix_eq tys arg_tys
         | [], _ :: _ -> false
       in
       if not (prefix_eq tys arg_tys) then
         failwithf "Ill-typed application" ;
       Ty(List.drop n tys, bty)
    | Lam(idtys,t) ->
       tyarrow (get_ctx_tys idtys) (tc (List.rev_app idtys tyctx) t)
    | _ -> [%bug] "tc: unexpected term form"
  in observe_ty ty

let tyvar ?(order=Any) ?source str =
  Ty ([], atyvar ~order ?source ("?"^str))

let fresh_tyvar =
  let count = ref 0 in
  fun ?(order=Any) ?source () ->
    incr count ;
    tyvar ~order ?source (string_of_int !count)

let fresh_first_tyvar ?source () = fresh_tyvar ~order:First ?source ()


let is_imp t = is_head_name Reserved.imp t

let extract_imp t =
  match observe (hnorm t) with
    | App(_t, [a; b]) -> (a, b)
    | _ -> [%bug] "Check is_imp before calling extract_imp"

let is_amp t = is_head_name Reserved.amp t
let extract_amp t =
  match observe (hnorm t) with
    | App(_t, [a; b]) -> (a, b)
    | _ -> [%bug] "Check is_amp before calling extract_amp"

let is_pi t = is_head_name Reserved.pi t

let extract_pi t =
  match observe (hnorm t) with
    | App(_t, [abs]) -> abs
    | _ -> [%bug] "Check is_pi before calling extract_pi"


let term_map_on_tys f t =
  let rec taux t =
    match observe (hnorm t) with
    | Var v -> var v.tag v.name v.ts (f v.ty)
    | DB _ as t -> t
    | Lam (cx, t) ->
       lambda (List.map (fun (id,ty) -> (id, f ty)) cx) (taux t)
    | App (f, ts) -> app (taux f) (List.map taux ts)
    | Ptr _ | Susp _ ->
        [%bug] "term_map_on_tys: unexpected pointer or suspension"
  in
  taux t

let rec term_iter_tys f t =
  match observe (hnorm t) with
  | Var v -> f v.ty
  | DB _ -> ()
  | Lam (cx, t) ->
     List.iter (fun (_, ty) -> f ty) cx;
     term_iter_tys f t
  | App (h, args) ->
     term_iter_tys f h;
     List.iter (term_iter_tys f) args
  | Ptr _ | Susp _ ->
     [%bug] "term_iter_tys: unexpected pointer or suspension"

let ty_tyvars ty =
  let seen = ref Itab.empty in
  iter_ty begin fun aty ->
    match aty with
    | Typtr {contents=TV (v, _, _)} ->
       if not (Itab.mem v !seen) then
         seen := Itab.add v () !seen
    | _ -> ()
  end ty;
  List.map fst (Itab.bindings !seen)

let ty_contains_tyvar ty =
  let exception Found in
  try
    iter_ty begin fun aty ->
      match aty with
      | Typtr {contents=TV _} -> raise Found
      | _ -> ()
    end ty;
    false
  with Found -> true

let term_collect_tyvar_names t =
  let seen = ref Itab.empty in
  term_iter_tys begin fun ty ->
    iter_ty begin fun aty ->
      match aty with
      | Typtr {contents=TV (v, _, _)} ->
         if not (Itab.mem v !seen) then
           seen := Itab.add v () !seen
      | _ -> ()
    end ty
  end t;
  List.map fst (Itab.bindings !seen)

let terms_contain_tyvar l =
  let exception Found in
  let check_ty ty =
    iter_ty begin fun aty ->
      match aty with
      | Typtr {contents=TV _} -> raise Found
      | _ -> ()
    end ty
  in
  try
    List.iter (term_iter_tys check_ty) l;
    false
  with Found -> true

let ty_gentyvars ty =
  let seen = ref Itab.empty in
  iter_ty begin fun aty ->
    match aty with
    | Tygenvar v ->
       if not (Itab.mem v !seen) then
         seen := Itab.add v () !seen
    | _ -> ()
  end ty;
  List.map fst (Itab.bindings !seen)

let ty_contains_gentyvar ty =
  let exception Found in
  try
    iter_ty begin fun aty ->
      match aty with
      | Tygenvar _ -> raise Found
      | _ -> ()
    end ty;
    false
  with Found -> true

let terms_contain_gentyvar l =
  let exception Found in
  let check_ty ty =
    iter_ty begin fun aty ->
      match aty with
      | Tygenvar _ -> raise Found
      | _ -> ()
    end ty
  in
  try
    List.iter (term_iter_tys check_ty) l;
    false
  with Found -> true


(** Type substitutions *)

type tysub = (string * ty) list

let rec apply_bind_aty ~btyvar v ty aty =
  match aty with
  | Tygenvar v' ->
     if (not btyvar) && v' = v then ty
     else Ty ([], aty)
  | Typtr {contents=TV (v', _, _)} ->
     if btyvar && v' = v then ty
     else Ty ([],aty)
  | Tycons (c,args) ->
     let args' = (List.map (apply_bind_ty ~btyvar v ty) args) in
     Ty ([], Tycons(c,args'))
  | Typtr {contents=TT _} ->
      [%bug] "apply_bind_aty: unexpected bound type pointer"

and apply_bind_ty ~btyvar v ty t =
  match (observe_ty t) with
  | Ty(tys, aty) ->
     let tys' = (List.map (apply_bind_ty ~btyvar v ty) tys) in
     let aty' = apply_bind_aty ~btyvar v ty aty in
     tyarrow tys' aty'

let rec apply_sub_aty ~btyvar s aty =
  match aty with
  | Tygenvar v ->
     if btyvar then Ty ([], aty)
     else begin match List.assoc_opt v s with
       | Some ty -> ty
       | None -> Ty ([], aty)
     end
  | Typtr {contents=TV (v, _, _)} ->
     if not btyvar then Ty ([], aty)
     else begin match List.assoc_opt v s with
       | Some ty -> ty
       | None -> Ty ([], aty)
     end
  | Tycons (c,args) ->
     let args' = List.map (apply_sub_ty_gen ~btyvar s) args in
     Ty ([], Tycons(c,args'))
  | Typtr {contents=TT _} ->
      [%bug] "apply_sub_aty: unexpected bound type pointer"

and apply_sub_ty_gen ~btyvar s t =
  match observe_ty t with
  | Ty(tys, aty) ->
     let tys' = List.map (apply_sub_ty_gen ~btyvar s) tys in
     let aty' = apply_sub_aty ~btyvar s aty in
     tyarrow tys' aty'

let apply_sub_ty s ty =
  match s with
  | [] -> ty
  | [(v, vty)] -> apply_bind_ty ~btyvar:false v vty ty
  | _ -> apply_sub_ty_gen ~btyvar:false s ty

let apply_sub_ty_tyvar s ty =
  match s with
  | [] -> ty
  | [(v, vty)] -> apply_bind_ty ~btyvar:true v vty ty
  | _ -> apply_sub_ty_gen ~btyvar:true s ty

(* Schematic type variables range only over first-order types: they
   may never be instantiated with [prop]. Freshening a schematic
   ([Poly]) type creates [First]-order inference variables; ordinary
   inference variables are [Any]-order. The invariant is enforced
   eagerly in [bind_ty]/[bind_ty_untrailed]: binding a [First]
   variable fails on [prop], and downgrades any [Any] variables in
   the image to [First] (trailed when undoable). Unifying a [First]
   variable with an [Any] variable orients the binding as
   [Any := First] so no downgrade entry is needed. *)

let collect_any_tvs ty =
  let seen = ref [] in
  let acc = ref [] in
  iter_ty begin fun aty ->
    match aty with
    | Typtr (({contents=TV (_, Any, _)} as r)) ->
        if not (List.exists (fun s -> s == r) !seen) then begin
          seen := r :: !seen ;
          acc := r :: !acc
        end
    | _ -> ()
  end ty ;
  !acc

let downgrade_any_in_ty_trailed ~constraining_src ty =
  List.iter begin fun r ->
    match !r with
    | TV (name, Any, old_src) ->
        raw_downgrade_trailed r (TV (name, Any, old_src)) constraining_src
    | TV (_, First, _) -> ()
    | TT _ -> [%bug] "downgrade: unexpected bound type pointer"
  end (collect_any_tvs ty)

let downgrade_any_in_ty_untrailed ~constraining_src ty =
  List.iter
    (raw_downgrade_untrailed ~constraining_src)
    (collect_any_tvs ty)

let schematic_name vname src =
  match src with
  | Some s -> s
  | None -> vname

let fail_first_prop vname src dt =
  let name = schematic_name vname src in
  if eq_ty dt propty then
    failwithf "Schematic type variable %s cannot be instantiated with prop"
      name
  else
    failwithf "Schematic type variable %s cannot be instantiated with %s, \
               which contains prop"
      name (ty_to_string dt)

let bind_first_var_trailed dv dt =
  let dv_src =
    match !dv with
    | TV (_, First, src) -> src
    | TV (_, Any, _) -> [%bug] "bind_first_var: expected First"
    | TT _ -> [%bug] "bind_ty: already bound"
  in
  let dv_name =
    match !dv with
    | TV (vname, _, _) -> vname
    | TT _ -> [%bug] "bind_ty: already bound"
  in
  match dt with
  | Ty ([], Typtr r2) ->
      begin match !r2 with
      | TV (_, Any, _) ->
          assert (dv != r2) ;
          raw_bind_trailed r2 (Ty ([], Typtr dv))
      | TV (_, First, _) ->
          if r2 != dv then raw_bind_trailed dv dt
      | TT _ -> [%bug] "bind_ty: unexpected bound type pointer"
      end
  | _ ->
      if contains_prop dt then fail_first_prop dv_name dv_src dt ;
      downgrade_any_in_ty_trailed ~constraining_src:dv_src dt ;
      raw_bind_trailed dv dt

let bind_first_var_untrailed dv dt =
  let dv_src =
    match !dv with
    | TV (_, First, src) -> src
    | TV (_, Any, _) -> [%bug] "bind_first_var: expected First"
    | TT _ -> [%bug] "bind_ty_untrailed: already bound"
  in
  let dv_name =
    match !dv with
    | TV (vname, _, _) -> vname
    | TT _ -> [%bug] "bind_ty_untrailed: already bound"
  in
  match dt with
  | Ty ([], Typtr r2) ->
      begin match !r2 with
      | TV (_, Any, _) ->
          assert (dv != r2) ;
          raw_bind_untrailed r2 (Ty ([], Typtr dv))
      | TV (_, First, _) ->
          if r2 != dv then raw_bind_untrailed dv dt
      | TT _ -> [%bug] "bind_ty_untrailed: unexpected bound type pointer"
      end
  | _ ->
      if contains_prop dt then fail_first_prop dv_name dv_src dt ;
      downgrade_any_in_ty_untrailed ~constraining_src:dv_src dt ;
      raw_bind_untrailed dv dt

let bind_ty v t =
  let dv = getref_ty v in
  let dt = observe_ty t in
  assert (match dt with Ty ([], Typtr r) -> dv != r | _ -> true) ;
  begin match !dv with
  | TV (_, First, _) -> bind_first_var_trailed dv dt
  | TV (_, Any, _) -> raw_bind_trailed dv dt
  | TT _ -> [%bug] "bind_ty: already bound"
  end

let bind_ty_untrailed v t =
  let dv = getref_ty v in
  let dt = observe_ty t in
  assert (match dt with Ty ([], Typtr r) -> dv != r | _ -> true) ;
  begin match !dv with
  | TV (_, First, _) -> bind_first_var_untrailed dv dt
  | TV (_, Any, _) -> raw_bind_untrailed dv dt
  | TT _ -> [%bug] "bind_ty_untrailed: already bound"
  end
