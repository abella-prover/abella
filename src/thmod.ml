(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Reasoning-level modules, templates, instantiation, and .thmodc codec. *)

open Term
open Typing
open Metaterm
open Types
open Extensions

module Setup = Driver_setup

let read source =
  Source.read_compiled ~suffix:".thmod" ~compiled_suffix:".thmodc" source

(* .thmodc artifact codec *)

type artifact = Frame.template

module Spec : Artifact.SPEC with type t = artifact = struct
  type t = artifact

  let file_kind = `thmod
  let suffix = ".thmod"
  let compiled_suffix = ".thmodc"
  let compiling_key ~modname = modname ^ ".thmod"

  let encode tmpl = [Obj.repr tmpl]
  let decode read = (Obj.obj (read ()) : Frame.template)
end

module Codec = Artifact.Make (Spec)

let write_compilation stack =
  match !Setup.compiled, Frame.get_completed_thmod stack with
  | Some compiled, Some tmpl -> Codec.write_compiled compiled tmpl
  | _ -> ()

(* File structure *)

let basename () =
  let base = Filename.basename !Setup.input in
  if Filename.check_suffix base ".thmod" then
    Filename.chop_suffix base ".thmod"
  else base

let check_module_body cmd =
  match cmd with
  | Import _ ->
      failwith "A module may not use ordinary Import"
  | Specification _ ->
      failwith "Specification is not allowed in a module"
  | Close _ ->
      failwith "Close is not allowed in a module"
  | Suspend _ ->
      failwith "Suspend is not allowed in a module"
  | TopCommon Quit ->
      failwith "Quit is not allowed in a module"
  | _ -> ()

let check_thmod_structure stack cmd =
  let complete = Frame.get_completed_thmod stack <> None in
  let in_mod = Frame.in_module stack in
  match cmd with
  | Module _ ->
      if complete then
        failwith "Module after End is not allowed in a .thmod"
  | End _ ->
      if not in_mod then
        failwith "End without a matching Module"
  | Import _ ->
      failwith "A .thmod may not use ordinary Import"
  | Specification _ ->
      failwith "Specification is not allowed in a .thmod"
  | Close _ ->
      failwith "Close is not allowed in a .thmod"
  | Suspend _ ->
      failwith "Suspend is not allowed in a .thmod"
  | TopCommon Quit ->
      failwith "Quit is not allowed in a .thmod"
  | _ ->
      if complete then
        failwith "Commands after End are not allowed in a .thmod" ;
      if not in_mod then
        failwith "A .thmod must start with a Module command"

let check_structure stack cmd =
  match !Setup.file_kind with
  | `thm ->
      if Frame.in_module stack then check_module_body cmd
  | `thmod ->
      check_thmod_structure stack cmd

let check_complete stack =
  if Frame.in_module stack then
    let name = Option.get (Frame.current_name stack) in
    failwithf "Missing End for module %s" name
  else if Frame.get_completed_thmod stack = None then
    failwith "A .thmod must contain a top-level module"

let process_module stack name params =
  begin match !Setup.file_kind with
  | `thm -> ()
  | `thmod ->
      if not (Frame.in_module stack) then begin
        if Frame.get_completed_thmod stack <> None then
          failwith "Module after End is not allowed in a .thmod" ;
        let base = basename () in
        if name <> base then
          failwithf "Module %s does not match the file name %s.thmod"
            name base
      end
  end ;
  Frame.push_module stack name params

let process_end stack name =
  let (tmpl, stack) = Frame.pop_module stack name in
  if !Setup.file_kind = `thmod && not (Frame.in_module stack) then
    Frame.set_completed_thmod stack tmpl
  else
    stack

(* Pure renaming and type substitution for template instantiation *)

module Ren = struct
  type t = {
    const : string -> string ;
    tycons : string -> string ;
    lemma : string -> string ;
    tyvar : string -> string ;
  }

  let identity = {
    const = (fun name -> name) ;
    tycons = (fun name -> name) ;
    lemma = (fun name -> name) ;
    tyvar = (fun name -> name) ;
  }
end

let rec map_ty r (Ty (args, aty)) =
  Ty (List.map (map_ty r) args, map_aty r aty)

and map_aty r = function
  | Tygenvar v -> Tygenvar (r.Ren.tyvar v)
  | Typtr {contents=TT ty} -> Typtr (ref (TT (map_ty r ty)))
  | Typtr {contents=TV (v, o, k, s)} -> Typtr (ref (TV (r.tyvar v, o, k, s)))
  | Tycons (name, args) ->
      Tycons (r.tycons name, List.map (map_ty r) args)

let rec map_term r t =
  match observe (hnorm t) with
  | Var v ->
      let name =
        if v.tag = Constant then r.Ren.const v.name else v.name
      in
      var v.tag name v.ts (map_ty r v.ty)
  | DB i -> db i
  | Lam (bindings, body) ->
      lambda
        (List.map (fun (id, ty) -> (id, map_ty r ty)) bindings)
        (map_term r body)
  | App (head, args) ->
      app (map_term r head) (List.map (map_term r) args)
  | Ptr _ | Susp _ -> [%bug] "map_term: unexpected pointer or suspension"

let map_obj r obj =
  let context = Context.map (map_term r) obj.context in
  let right = map_term r obj.right in
  let mode = match obj.mode with
    | Async -> Async
    | Sync focus -> Sync (map_term r focus)
  in
  { context ; right ; mode }

let rec map_metaterm r mt =
  match mt with
  | True | False -> mt
  | Eq (a, b) -> Eq (map_term r a, map_term r b)
  | Obj (obj, restriction) -> Obj (map_obj r obj, restriction)
  | Arrow (a, b) -> Arrow (map_metaterm r a, map_metaterm r b)
  | Binding (binder, bindings, body) ->
      let bindings = List.map (fun (id, ty) -> (id, map_ty r ty)) bindings in
      Binding (binder, bindings, map_metaterm r body)
  | Or (a, b) -> Or (map_metaterm r a, map_metaterm r b)
  | And (a, b) -> And (map_metaterm r a, map_metaterm r b)
  | Pred (p, restriction) -> Pred (map_term r p, restriction)

let map_clause r cl =
  { head = map_metaterm r cl.head ;
    body = map_metaterm r cl.body }

let map_compiled r comp =
  match comp with
  | CTheorem (id, tys, stmt, fin) ->
      CTheorem
        (r.Ren.lemma id, List.map r.tyvar tys, map_metaterm r stmt, fin)
  | CDefine (flavor, typarams, idtys, clauses) ->
      let idtys =
        List.map (fun (id, ty) -> (r.const id, map_ty r ty)) idtys
      in
      CDefine
        (flavor, List.map r.tyvar typarams, idtys,
         List.map (map_clause r) clauses)
  | CType (ids, typarams, ty) ->
      CType
        (List.map r.const ids, List.map r.tyvar typarams, map_ty r ty)
  | CKind (ids, knd) ->
      CKind (List.map r.tycons ids, knd)
  | CInductiveType decl ->
      CInductiveType {
        tycons =
          List.map (fun (id, knd, ps) ->
            (r.Ren.tycons id, knd, List.map r.tyvar ps))
            decl.tycons ;
        ctors =
          List.map (fun (id, ty) -> (r.Ren.const id, map_ty r ty))
            decl.ctors ;
      }
  | CImport _ | CClose _ | CSuspend _ -> comp

let map_compiled_types f comp =
  let map_clause cl =
    { head = map_on_tys f cl.head ;
      body = map_on_tys f cl.body }
  in
  match comp with
  | CTheorem (id, tys, stmt, fin) ->
      CTheorem (id, tys, map_on_tys f stmt, fin)
  | CDefine (flavor, typarams, idtys, clauses) ->
      CDefine
        (flavor, typarams,
         List.map (fun (id, ty) -> (id, f ty)) idtys,
         List.map map_clause clauses)
  | CType (ids, typarams, ty) ->
      CType (ids, typarams, f ty)
  | CInductiveType decl ->
      CInductiveType
        { decl with
          ctors = List.map (fun (id, ty) -> (id, f ty)) decl.ctors }
  | CKind _ | CImport _ | CClose _ | CSuspend _ -> comp

let rec map_term_constants f t =
  match observe (hnorm t) with
  | Var v ->
      let name =
        if v.tag = Constant then f v.name else v.name
      in
      var v.tag name v.ts v.ty
  | DB i -> db i
  | Lam (bindings, body) ->
      lambda bindings (map_term_constants f body)
  | App (head, args) ->
      app (map_term_constants f head)
        (List.map (map_term_constants f) args)
  | Ptr _ | Susp _ ->
      [%bug] "map_term_constants: unexpected pointer or suspension"

let rec map_metaterm_constants f mt =
  match mt with
  | True | False -> mt
  | Eq (a, b) ->
      Eq (map_term_constants f a, map_term_constants f b)
  | Obj (obj, restriction) ->
      let context = Context.map (map_term_constants f) obj.context in
      let right = map_term_constants f obj.right in
      let mode = match obj.mode with
        | Async -> Async
        | Sync focus -> Sync (map_term_constants f focus)
      in
      Obj ({ context ; right ; mode }, restriction)
  | Arrow (a, b) ->
      Arrow (map_metaterm_constants f a, map_metaterm_constants f b)
  | Binding (binder, bindings, body) ->
      Binding (binder, bindings, map_metaterm_constants f body)
  | Or (a, b) ->
      Or (map_metaterm_constants f a, map_metaterm_constants f b)
  | And (a, b) ->
      And (map_metaterm_constants f a, map_metaterm_constants f b)
  | Pred (p, restriction) ->
      Pred (map_term_constants f p, restriction)

let is_predicate_ty ty =
  match observe_ty ty with
  | Ty (_, aty) -> aty = propaty

let ids_of_compiled = function
  | CTheorem (id, _, _, _) -> [id]
  | CDefine (_, _, idtys, _) -> List.map fst idtys
  | CType (ids, _, _) | CKind (ids, _) -> ids
  | CInductiveType decl ->
      List.map (fun (id, _, _) -> id) decl.tycons
      @ List.map fst decl.ctors
  | CImport _ | CClose _ | CSuspend _ -> []

let const_ids decls =
  List.unique (List.flatten_map (function
      | CType (ids, _, _) -> ids
      | CDefine (_, _, idtys, _) -> List.map fst idtys
      | CInductiveType decl -> List.map fst decl.ctors
      | CTheorem _ | CKind _ | CImport _ | CClose _ | CSuspend _ -> [])
    decls)

let kind_ids decls =
  List.unique (List.flatten_map (function
      | CKind (ids, _) -> ids
      | CInductiveType decl ->
          List.map (fun (id, _, _) -> id) decl.tycons
      | _ -> []) decls)

let lemma_ids decls =
  List.unique (List.flatten_map (function
      | CTheorem (id, _, _, _) -> [id]
      | _ -> []) decls)

let typarams_of_compiled = function
  | CTheorem (_, tys, _, _) -> tys
  | CDefine (_, typarams, _, _) -> typarams
  | CType (_, typarams, _) -> typarams
  | CInductiveType decl ->
      List.flatten_map (fun (_, _, ps) -> ps) decl.tycons
  | CKind _ | CImport _ | CClose _ | CSuspend _ -> []

let tyvars_of_compiled comp =
  let vars = ref [] in
  ignore begin
    map_compiled_types (fun ty ->
        vars := ty_gentyvars ty @ !vars ; ty)
      comp
  end ;
  List.unique !vars

let prefix_renamer ~alias ~const_ids ~kind_ids ~lemma_ids () =
  match alias with
  | None -> Ren.identity
  | Some p ->
      let rename ids name =
        if List.mem name ids then p ^ "." ^ name else name
      in
      Ren.{
        const = rename const_ids ;
        tycons = rename kind_ids ;
        lemma = rename lemma_ids ;
        tyvar = (fun name -> name) ;
      }

let fresh_tyvar_names typarams used =
  let used_stems = List.map tyvar_stem used in
  let next = ref 1 in
  let pick is_it =
    let rec spin i =
      let stem = "A" ^ string_of_int i in
      if List.mem stem used_stems then spin (i + 1)
      else begin
        next := i + 1 ;
        if is_it then "!" ^ stem else stem
      end
    in
    spin !next
  in
  List.map (fun p -> pick (is_itype_tyvar p)) typarams

let alpha_rename_decl ~avoid comp =
  match typarams_of_compiled comp with
  | [] -> comp
  | typarams ->
      let used = List.unique (avoid @ tyvars_of_compiled comp @ typarams) in
      let fresh = fresh_tyvar_names typarams used in
      let pairs = List.combine typarams fresh in
      let rename name =
        match List.assoc_opt name pairs with
        | Some name -> name
        | None -> name
      in
      map_compiled { Ren.identity with tyvar = rename } comp

let materialize_decl ~renamer ~avoid ~tysub comp =
  comp
  |> map_compiled renamer
  |> alpha_rename_decl ~avoid
  |> map_compiled_types (apply_sub_ty tysub)

let tyvar_subst params args =
  List.map2 (fun param arg -> (param, arg)) params args

let scheme_matches ~key_params ~key_ty ~value_params ~value_ty =
  List.length key_params = List.length value_params &&
  List.exists begin fun perm ->
    List.for_all2
      (fun p v -> tyvar_base_knd p = tyvar_base_knd v)
      key_params perm &&
    let subst =
      List.map2
        (fun param value -> (param, tybase (Tygenvar value)))
        key_params perm
    in
    eq_ty (apply_sub_ty subst key_ty) value_ty
  end (List.permute (List.length value_params) value_params)

let statements_match ~key_params ~key_stmt ~value_params ~value_stmt =
  List.length key_params = List.length value_params &&
  List.exists begin fun perm ->
    List.for_all2
      (fun p v -> tyvar_base_knd p = tyvar_base_knd v)
      key_params perm &&
    let subst =
      List.map2
        (fun param value -> (param, tybase (Tygenvar value)))
        key_params perm
    in
    let key_stmt = map_on_tys (apply_sub_ty subst) key_stmt |> normalize in
    let value_stmt = normalize value_stmt in
    let snap = State.snapshot () in
    try
      meta_right_unify key_stmt value_stmt ;
      State.reload snap ;
      true
    with _ ->
      State.reload snap ;
      false
  end (List.permute (List.length value_params) value_params)

let metaterm_names mt =
  let constants =
    metaterm_support ~tag:Constant mt
    |> List.map (fun t -> (term_to_var t).name)
  in
  let tycons = ref [] in
  let rec collect_ty ty =
    match observe_ty ty with
    | Ty (args, aty) ->
        List.iter collect_ty args ;
        collect_aty aty
  and collect_aty = function
    | Tycons (name, args) ->
        tycons := name :: !tycons ;
        List.iter collect_ty args
    | Typtr {contents=TT ty} -> collect_ty ty
    | Tygenvar _ | Typtr {contents=TV _} -> ()
  in
  ignore (map_on_tys (fun ty -> collect_ty ty ; ty) mt) ;
  List.unique (constants @ !tycons)

let tycons_of_ty ty =
  let names = ref [] in
  let rec collect_ty ty =
    match observe_ty ty with
    | Ty (args, aty) ->
        List.iter collect_ty args ;
        collect_aty aty
  and collect_aty = function
    | Tycons (name, args) ->
        names := name :: !names ;
        List.iter collect_ty args
    | Typtr {contents=TT ty} -> collect_ty ty
    | Tygenvar _ | Typtr {contents=TV _} -> ()
  in
  collect_ty ty ;
  List.unique !names

(* Summary formatting *)

let summary_to_string (tmpl : Frame.template) =
  let content = Frame.reconstruct_decls tmpl in
  let buf = Buffer.create 256 in
  let line fmt =
    Printf.ksprintf
      (fun text -> Buffer.add_string buf text ; Buffer.add_char buf '\n')
      fmt
  in
  let params =
    match tmpl.params with
    | [] -> ""
    | _ -> "[" ^ String.concat ", " tmpl.params ^ "]"
  in
  let clause_to_string cl =
    let head = metaterm_to_string cl.head in
    if cl.body = True then head
    else head ^ " := " ^ metaterm_to_string cl.body
  in
  line "Module %s%s." tmpl.name params ;
  List.iter begin function
    | CKind (ids, knd) ->
        line "  Kind %s %s." (String.concat ", " ids)
          (String.lowercase_ascii (knd_to_string knd))
    | CType (ids, _, ty) ->
        line "  Type %s %s." (String.concat ", " ids) (ty_to_string ty)
    | CDefine (flavor, _, idtys, clauses) ->
        let keyword =
          match flavor with
          | Inductive -> "Define"
          | CoInductive -> "CoDefine"
        in
        let idtys =
          String.concat ", "
            (List.map (fun (id, ty) -> id ^ " : " ^ ty_to_string ty) idtys)
        in
        line "  %s %s by" keyword idtys ;
        let last = List.length clauses - 1 in
        List.iteri
          (fun i cl ->
            if i = last then line "  ; %s." (clause_to_string cl)
            else line "  ; %s" (clause_to_string cl))
          clauses
    | CTheorem (id, tys, stmt, Axiomatic) ->
        line "  Axiom %s%s : %s." id (gen_to_string tys)
          (metaterm_to_string stmt)
    | CTheorem (id, tys, stmt, _) ->
        line "  Theorem %s%s : %s." id (gen_to_string tys)
          (metaterm_to_string stmt)
    | CInductiveType decl ->
        let tys =
          String.concat ", " (List.map (fun (id, knd, _) ->
            id ^ " : "
            ^ String.lowercase_ascii (knd_to_string knd)) decl.tycons)
        in
        begin match decl.ctors with
        | [] -> line "  Inductive Type %s by." tys
        | ctors ->
            line "  Inductive Type %s by" tys ;
            let last = List.length ctors - 1 in
            List.iteri (fun i (id, ty) ->
              if i = last then
                line "  ; %s : %s." id (ty_to_string ty)
              else
                line "  ; %s : %s" id (ty_to_string ty)) ctors
        end
    | CImport _ | CClose _ | CSuspend _ ->
        failwith "Unexpected declaration in module summary"
  end content ;
  line "End %s." tmpl.name ;
  Buffer.contents buf

(* Import Module & Show Module *)

module Values = struct
  type pred = {
    name : string ;
    typarams : string list ;
    ty : ty ;
  }

  type axiom = {
    name : string ;
    typarams : string list ;
    stmt : metaterm ;
    tag : fin ;
  }

  type import =
    | Pred of pred
    | Axiom of axiom
end

type with_key = {
  source : string ;
  prefixed : string ;
  predicate : bool ;
}

let resolve_import_target ~(load : modname:string -> artifact) stack
    (mi : module_import) =
  match mi.source with
  | QuoteSource (file, _) ->
      if Filename.check_suffix file ".thmod" then
        failwith "Do not include the .thmod extension in an import" ;
      let file = Filepath.normalize ~wrt:!Setup.input file in
      let tmpl = load ~modname:file in
      let base = Filename.basename file in
      if not (Filepath.name_eq tmpl.Frame.name base) then
        failwithf "Module %s does not match the file name %s.thmod"
          tmpl.name base ;
      (tmpl, tmpl.name)
  | NameSource name ->
      match Frame.get_template stack name with
      | Some tmpl -> (tmpl, name)
      | None ->
          if List.mem name (Frame.all_params stack) then
            failwithf "Module parameter %s is not a module" name ;
          failwithf "Unknown module %s" name

let resolve_type_args stack args =
  List.map begin fun ty ->
    Frame.Typing.kind_check stack ty ;
    if Checks.contains_prop ty then
      failwithf "Type argument %s may not contain prop"
        (ty_to_string ty) ;
    let free = get_typaram ty in
    let allowed = Frame.all_params stack in
    begin match List.minus free allowed with
    | [] -> ()
    | bad :: _ ->
        if Frame.in_module stack then
          failwithf "Type argument %s contains the free type variable %s"
            (ty_to_string ty) bad
        else
          failwithf "Type argument %s contains a free type variable"
            (ty_to_string ty)
    end ;
    ty
  end args

let find_decl_by_id id decls =
  List.find_some begin fun decl ->
    if List.mem id (ids_of_compiled decl) then Some decl else None
  end decls

let value_of_name stack ~predicate name =
  if predicate then
    match Frame.get_const stack name with
    | Some { pty = { vars = typarams ; ty } ; _ } when is_predicate_ty ty ->
        Values.Pred { name ; typarams ; ty }
    | _ -> failwithf "%s is not a declared or defined predicate" name
  else
    match Frame.get_lemma stack name with
    | Some (typarams, stmt, tag) ->
        Values.Axiom { name ; typarams ; stmt ; tag }
    | None -> failwithf "%s is not an axiom or theorem" name

let resolve_with_keys ~materialized ~decls ~renamer withs =
  let seen = ref [] in
  List.map begin fun (key, value) ->
    let key = qualid_to_string key in
    if List.mem key !seen then
      failwithf "Duplicate with key %s" key ;
    seen := key :: !seen ;
    match find_decl_by_id key decls with
    | None -> failwithf "Unknown with key %s" key
    | Some decl ->
        let predicate =
          match decl with
          | CType (_, _, ty) when is_predicate_ty ty -> true
          | CTheorem (_, _, _, Axiomatic) -> false
          | _ -> failwithf "%s is not a declared predicate or axiom" key
        in
        let prefixed =
          if predicate then renamer.Ren.const key else renamer.lemma key
        in
        if predicate then begin
          match find_decl_by_id prefixed materialized with
          | Some (CType (_, _, ty)) ->
              if Checks.contains_prop_argument ty then
                failwithf
                  "Declared predicate %s is higher-order and cannot be a key"
                  key
          | _ -> failwithf "Cannot classify with key %s" key
        end ;
        ({ source = key ; prefixed ; predicate }, value)
  end withs

let target_local_names ~renamer decls =
  let consts =
    const_ids decls |> List.map renamer.Ren.const |> List.unique
  in
  let kinds =
    kind_ids decls |> List.map renamer.tycons |> List.unique
  in
  (consts, kinds)

let can_merge_kind stack id knd =
  match Frame.get_kind stack id with
  | Some knd' -> knd = knd'
  | None -> false

let can_merge_const stack id pty =
  match Frame.get_const stack id with
  | Some centry -> centry.how = `declared && eq_pty pty centry.pty
  | None -> false

let rec metaterm_eq m1 m2 =
  match m1, m2 with
  | True, True | False, False -> true
  | Eq (a1, b1), Eq (a2, b2) -> Term.eq a1 a2 && Term.eq b1 b2
  | Obj (o1, r1), Obj (o2, r2) -> r1 = r2 && obj_eq o1 o2
  | Arrow (a1, b1), Arrow (a2, b2)
  | Or (a1, b1), Or (a2, b2)
  | And (a1, b1), And (a2, b2) ->
      metaterm_eq a1 a2 && metaterm_eq b1 b2
  | Pred (p1, r1), Pred (p2, r2) -> r1 = r2 && Term.eq p1 p2
  | Binding (b1, bs1, body1), Binding (b2, bs2, body2) ->
      b1 = b2 &&
      List.length bs1 = List.length bs2 &&
      List.for_all2
        (fun (id1, ty1) (id2, ty2) -> id1 = id2 && eq_ty ty1 ty2)
        bs1 bs2 &&
      metaterm_eq body1 body2
  | _ -> false

let can_merge_define stack flavor typarams idtys clauses =
  match idtys with
  | [] -> false
  | (first_id, _) :: _ ->
      match Frame.get_def stack first_id with
      | None -> false
      | Some def ->
          flavor = def.flavor &&
          List.length typarams = List.length def.typarams &&
          List.length clauses = List.length def.clauses &&
          Itab.cardinal def.mutual = List.length idtys &&
          List.for_all (fun (id, _) -> Itab.mem id def.mutual) idtys &&
          List.exists begin fun perm ->
            List.for_all2
              (fun p v -> tyvar_base_knd p = tyvar_base_knd v)
              typarams perm &&
            let subst =
              List.map2
                (fun param value -> (param, tybase (Tygenvar value)))
                typarams perm
            in
            List.for_all begin fun (id, ty) ->
              eq_ty (apply_sub_ty subst ty) (Itab.find id def.mutual)
            end idtys &&
            List.for_all2 begin fun cl1 cl2 ->
              let head1 = map_on_tys (apply_sub_ty subst) cl1.head in
              let body1 = map_on_tys (apply_sub_ty subst) cl1.body in
              metaterm_eq (normalize head1) (normalize cl2.head) &&
              metaterm_eq (normalize body1) (normalize cl2.body)
            end clauses def.clauses
          end (List.permute (List.length def.typarams) def.typarams)

let fin_le ~incoming ~existing =
  match existing, incoming with
  | Finished, _ -> true
  | Unfinished, Unfinished -> true
  | Axiomatic, Axiomatic -> true
  | _ -> false

let fin_label = function
  | Finished -> "theorem"
  | Unfinished -> "unfinished theorem"
  | Axiomatic -> "axiom"

let can_merge_theorem stack id tys stmt fin =
  match Frame.get_lemma stack id with
  | None -> false
  | Some (existing_tys, existing_stmt, existing_tag) ->
      if not (statements_match
                ~key_params:tys ~key_stmt:stmt
                ~value_params:existing_tys ~value_stmt:existing_stmt)
      then false
      else if fin_le ~incoming:fin ~existing:existing_tag then true
      else
        let where = if Frame.in_module stack then " in this module" else "" in
        failwithf "%s %s%s cannot be merged with existing %s %s"
          (String.capitalize_ascii (fin_label fin)) id where
          (fin_label existing_tag) id

let merge_current_frame_decls stack decls =
  let top = Frame.current_frame stack in
  List.filter_map begin function
    | CKind (ids, knd) ->
        let ids =
          List.filter (fun id -> not (can_merge_kind top id knd)) ids
        in
        if ids = [] then None else Some (CKind (ids, knd))
    | CType (ids, typarams, ty) ->
        let pty = { vars = typarams ; ty } in
        let ids =
          List.filter (fun id -> not (can_merge_const top id pty)) ids
        in
        if ids = [] then None else Some (CType (ids, typarams, ty))
    | CDefine (flavor, typarams, idtys, clauses) as decl ->
        if can_merge_define top flavor typarams idtys clauses then None
        else Some decl
    | CTheorem (id, tys, stmt, fin) as decl ->
        if can_merge_theorem top id tys stmt fin then None
        else Some decl
    | decl -> Some decl
  end decls

let check_import_collisions stack decls =
  let enclosing = match stack with _ :: rest -> rest | [] -> [] in
  let check_dup what lookup id =
    if lookup stack id <> None then begin
      if List.exists (fun fr -> lookup [fr] id <> None) enclosing then
        failwithf "%s %s shadows a declaration in an enclosing module" what id
      else
        failwithf "%s %s already exists in the current environment" what id
    end
  in
  let check_decl = function
    | CKind (ids, _) ->
        List.iter (check_dup "Type constructor" Frame.get_kind) ids
    | CType (ids, _, ty) ->
        let kind = if is_predicate_ty ty then "Predicate" else "Constant" in
        List.iter (check_dup kind Frame.get_const) ids
    | CDefine (_, _, idtys, _) ->
        List.iter (fun (id, _) -> check_dup "Predicate" Frame.get_const id) idtys
    | CTheorem (id, _, _, fin) ->
        let kind = if fin = Axiomatic then "Axiom" else "Theorem" in
        check_dup kind Frame.get_lemma id
    | CInductiveType decl ->
        List.iter (check_dup "Type constructor" Frame.get_kind)
          (List.map (fun (id, _, _) -> id) decl.tycons) ;
        List.iter (check_dup "Constant" Frame.get_const)
          (List.map fst decl.ctors)
    | CImport _ | CClose _ | CSuspend _ -> ()
  in
  List.iter check_decl decls

let install_imported_decls stack decls =
  let bound_tyvars = Frame.all_params stack in
  List.fold_left begin fun stack decl ->
    match decl with
    | CKind (ids, knd) ->
        Frame.add_kind stack ids knd
    | CType (ids, typarams, ty) ->
        Frame.add_type stack ids typarams ty
    | CDefine (flavor, typarams, idtys, clauses) ->
        Checks.ensure_no_schm_clauses (typarams @ bound_tyvars) clauses ;
        let mutual =
          List.fold_left (fun m (id, ty) -> Itab.add id ty m)
            Itab.empty idtys
        in
        let def = { flavor ; typarams ; mutual ; clauses } in
        Frame.Checks.check_def ~errors:true stack ~def () ;
        Frame.add_define stack def
    | CTheorem (id, tys, stmt, fin) ->
        if fin = Axiomatic then Setup.axioms := id :: !Setup.axioms ;
        Frame.add_lemma stack id tys stmt fin
    | CInductiveType decl ->
        let stack =
          List.fold_left
            (fun fr (id, knd, _) -> Frame.add_kind fr [id] knd)
            stack decl.tycons
        in
        let stack = Frame.add_inductive_types stack decl.ctors in
        let def = Prover.build_inductive_def stack decl in
        Frame.add_inductive ~log:false stack decl def
    | CImport _ | CClose _ | CSuspend _ ->
        failwith "Unexpected declaration in a reasoning module"
  end stack decls

let import_module ~(load : modname:string -> artifact) stack mi =
  let tmpl, default_name = resolve_import_target ~load stack mi in
  let name = Option.value ~default:default_name mi.alias in
  begin match mi.alias with
  | None -> ()
  | Some alias ->
      if List.mem alias (Frame.all_params stack) then
        failwithf "Module name %s is already used as a module parameter" alias ;
      if Frame.has_alias stack alias then
        failwithf "Module name %s is already imported" alias ;
      if Frame.get_template stack alias <> None then
        failwithf "Module name %s is already in use" alias
  end ;
  let args = resolve_type_args stack mi.tyargs in
  if List.length args <> List.length tmpl.params then
    failwithf "Module %s expects %d type arguments but got %d"
      tmpl.name (List.length tmpl.params) (List.length args) ;
  List.iter2 begin fun param arg ->
    Frame.Typing.kind_check stack arg ;
    let ak = Frame.kind_of stack arg in
    let pk = tyvar_base_knd param in
    if not (subknd ak pk) then
      failwithf
        "Type argument %s has kind %s, but parameter %s of module %s \
         has kind %s"
        (ty_to_string arg)
        (String.lowercase_ascii (base_knd_to_string ak))
        param tmpl.name
        (String.lowercase_ascii (base_knd_to_string pk))
  end tmpl.params args ;
  let source_decls = Frame.reconstruct_decls tmpl in
  let renamer =
    prefix_renamer ~alias:mi.alias
      ~const_ids:(const_ids source_decls)
      ~kind_ids:(kind_ids source_decls)
      ~lemma_ids:(lemma_ids source_decls) ()
  in
  let tysub = tyvar_subst tmpl.params args in
  let avoid =
    Frame.all_params stack @ List.flatten_map get_typaram args
  in
  let materialized =
    List.map (materialize_decl ~renamer ~avoid ~tysub) source_decls
  in
  let keys =
    resolve_with_keys ~materialized ~decls:source_decls ~renamer mi.withs
  in
  let resolved =
    List.map begin fun (key, value_name) ->
      let value_name = qualid_to_string value_name in
      let value = value_of_name stack ~predicate:key.predicate value_name in
      begin match key.predicate, value with
      | true, Values.Pred _ -> ()
      | false, Values.Axiom axiom when axiom.tag = Unfinished ->
          failwithf
            "Axiom key %s cannot use the unfinished theorem %s"
            key.source axiom.name
      | false, Values.Axiom _ -> ()
      | true, Values.Axiom _ ->
          failwithf "Predicate key %s requires a predicate value" key.source
      | false, Values.Pred _ ->
          failwithf "Axiom key %s requires an axiom or theorem value"
            key.source
      end ;
      (key, value)
    end keys
  in
  let pred_pairs =
    List.filter_map begin fun (key, value) ->
      match value with Values.Pred v -> Some (key, v) | _ -> None
    end resolved
  in
  let axiom_pairs =
    List.filter_map begin fun (key, value) ->
      match value with Values.Axiom v -> Some (key, v) | _ -> None
    end resolved
  in
  let pred_map =
    List.map (fun (key, (v : Values.pred)) -> (key.prefixed, v.name))
      pred_pairs
  in
  let substitute name =
    Option.value ~default:name (List.assoc_opt name pred_map)
  in
  let target_consts, target_kinds = target_local_names ~renamer source_decls in
  let target_consts =
    List.filter (fun id -> not (List.mem_assoc id pred_map)) target_consts
  in
  List.iter begin fun (key, _) ->
    match find_decl_by_id key.prefixed materialized with
    | Some (CType (_, _, ty)) ->
        begin match List.intersect (tycons_of_ty ty) target_kinds with
        | [] -> ()
        | bad :: _ ->
            failwithf "Predicate key %s mentions the target-local type %s"
              key.source bad
        end
    | _ -> failwithf "Cannot classify predicate key %s" key.source
  end pred_pairs ;
  List.iter begin fun (key, _) ->
    match find_decl_by_id key.prefixed materialized with
    | Some (CTheorem (_, _, stmt, _)) ->
        let stmt = map_metaterm_constants substitute stmt in
        begin match
            List.intersect (metaterm_names stmt) (target_consts @ target_kinds)
        with
        | [] -> ()
        | bad :: _ ->
            failwithf "Axiom key %s mentions the target-local name %s"
              key.source bad
        end
    | _ -> failwithf "Cannot classify axiom key %s" key.source
  end axiom_pairs ;
  List.iter begin fun (key, (value : Values.axiom)) ->
    match find_decl_by_id key.prefixed materialized with
    | Some (CTheorem (_, tys, stmt, _)) ->
        let stmt = map_metaterm_constants substitute stmt in
        if not (statements_match
                  ~key_params:tys ~key_stmt:stmt
                  ~value_params:value.typarams
                  ~value_stmt:value.stmt) then
          failwithf
            "Axiom value %s does not have the same statement as key %s"
            value.name key.source
    | _ -> failwithf "Cannot classify axiom key %s" key.source
  end axiom_pairs ;
  List.iter begin fun (key, (value : Values.pred)) ->
    match find_decl_by_id key.prefixed materialized with
    | Some (CType (_, tps, ty)) ->
        if not (scheme_matches
                  ~key_params:tps ~key_ty:ty
                  ~value_params:value.typarams
                  ~value_ty:value.ty) then
          failwithf
            "Predicate value %s does not have the same type as key %s"
            value.name key.source
    | _ -> failwithf "Cannot classify predicate key %s" key.source
  end pred_pairs ;
  let axiom_map =
    List.map (fun (key, (v : Values.axiom)) -> (key.prefixed, v)) axiom_pairs
  in
  let is_same_axiom id (value : Values.axiom) =
    mi.alias = None && id = value.name
  in
  let final =
    List.filter_map begin fun decl ->
      match decl with
      | CType (ids, typarams, ty) when is_predicate_ty ty ->
          let ids =
            List.filter (fun id -> not (List.mem_assoc id pred_map)) ids
          in
          if ids = [] then None else Some (CType (ids, typarams, ty))
      | CTheorem (id, tys, stmt, fin) ->
          let stmt = map_metaterm_constants substitute stmt in
          begin match List.assoc_opt id axiom_map with
          | Some value when is_same_axiom id value -> None
          | Some value -> Some (CTheorem (id, tys, stmt, value.tag))
          | None -> Some (CTheorem (id, tys, stmt, fin))
          end
      | CDefine (flavor, typarams, idtys, clauses) ->
          let clauses =
            List.map (fun cl ->
                { head = map_metaterm_constants substitute cl.head ;
                  body = map_metaterm_constants substitute cl.body })
              clauses
          in
          Some (CDefine (flavor, typarams, idtys, clauses))
      | CType _ | CKind _ | CInductiveType _ -> Some decl
      | CImport _ | CClose _ | CSuspend _ ->
          failwith "Unexpected declaration in a reasoning module"
    end materialized
  in
  let final =
    if mi.alias = None then merge_current_frame_decls stack final else final
  in
  check_import_collisions stack final ;
  let stack = install_imported_decls stack final in
  let stack =
    match mi.alias with
    | Some alias -> Frame.add_alias stack alias
    | None -> stack
  in
  if not !Setup.quiet then Output.msg_printf "Imported module %s." name ;
  stack

let show_module ~(load : modname:string -> artifact) stack src =
  let tmpl =
    match src with
    | QuoteSource (file, _) ->
        if Filename.check_suffix file ".thmod" then
          failwith "Do not include the .thmod extension in Show Module" ;
        let file = Filepath.normalize ~wrt:!Setup.input file in
        let tmpl = load ~modname:file in
        let base = Filename.basename file in
        if not (Filepath.name_eq tmpl.name base) then
          failwithf "Module %s does not match the file name %s.thmod"
            tmpl.name base ;
        tmpl
    | NameSource name ->
        begin match Frame.get_template stack name with
        | Some tmpl -> tmpl
        | None ->
            if List.mem name (Frame.all_params stack) then
              failwithf "Module parameter %s is not a module" name ;
            failwithf "Unknown module %s" name
        end
  in
  Output.msg_printf "%s" (summary_to_string tmpl)
