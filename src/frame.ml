(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Term
open Typing
open Metaterm
open Types
open Extensions

type decl_entry =
  | DKind    of id list
  | DType    of id list
  | DDefine  of id list
  | DInductiveType of id list
  | DTheorem of id
  | DSuspend of id * int
  | DClose   of (aty * aty list) list
  | DImport  of string * (id * id) list

type lemma_entry = {
  typarams : string list ;
  stmt     : metaterm ;
  fin      : fin ;
}

type spec_state = {
  can_read     : bool ;
  spec_sign    : Typing.sign ;
  spec_clauses : clause list ;
  clauses      : clause list ;
  clause_map   : (string list * term) Itab.t ;
  imported     : Iset.t ;
}

type template = {
  name   : string ;
  params : string list ;
  kinds  : knd Itab.t ;
  consts : centry Itab.t ;
  defs   : def Itab.t ;
  inductives : inductive_decl Itab.t ;
  lemmas : lemma_entry Itab.t ;
  guards : guard list Itab.t ;
  log    : decl_entry list ;
  nested : string list ;
}

type frame = {
  name      : string option ;
  params    : string list ;
  kinds     : knd Itab.t ;
  consts    : centry Itab.t ;
  defs      : def Itab.t ;
  inductives : inductive_decl Itab.t ;
  lemmas    : lemma_entry Itab.t ;
  guards    : guard list Itab.t ;
  templates : template Itab.t ;
  nested    : string list ;
  aliases   : string list ;
  imported_decls : Iset.t ;
  sr        : Subordination.sr ;
  spec      : spec_state option ;
  completed_thmod : template option ;
  log       : decl_entry list ;
}

type stack = frame list
type t = stack

let top_frame = function
  | f :: _ -> f
  | [] -> [%bug] "Frame: empty frame stack"

let current_frame = function
  | fr :: _ -> [fr]
  | [] -> []

let rec root_frame = function
  | [fr] -> fr
  | _ :: rest -> root_frame rest
  | [] -> [%bug] "Frame: empty frame stack"

let map_top fn = function
  | f :: rest -> fn f :: rest
  | [] -> [%bug] "Frame: empty frame stack"

let rec find_in_stack f = function
  | [] -> None
  | fr :: rest ->
      match f fr with
      | Some _ as res -> res
      | None -> find_in_stack f rest

let get_kind stack id =
  find_in_stack (fun fr -> Itab.find_opt id fr.kinds) stack

let get_const stack id =
  find_in_stack (fun fr -> Itab.find_opt id fr.consts) stack

let get_def stack id =
  find_in_stack (fun fr -> Itab.find_opt id fr.defs) stack

let get_inductive stack id =
  find_in_stack (fun fr -> Itab.find_opt id fr.inductives) stack

let get_lemma stack id =
  find_in_stack begin fun fr ->
    Option.map
      (fun le -> (le.typarams, le.stmt, le.fin))
      (Itab.find_opt id fr.lemmas)
  end stack

let get_guards stack id =
  List.flatten_map
    (fun fr -> Option.value ~default:[] (Itab.find_opt id fr.guards))
    stack

let get_template stack id =
  find_in_stack (fun fr -> Itab.find_opt id fr.templates) stack

let get_sr stack = (top_frame stack).sr

let get_spec stack =
  find_in_stack (fun fr -> fr.spec) stack

let get_clauses stack =
  match get_spec stack with
  | Some sp -> sp.clauses
  | None -> []

let get_clause stack id =
  match get_spec stack with
  | Some sp -> Itab.find_opt id sp.clause_map
  | None -> None

let is_defined stack id =
  get_def stack id <> None

module Env = struct
  type t = stack
  let get_kind = get_kind
  let get_const = get_const
  let get_sr = get_sr
  let is_defined = is_defined
end

module Checks = Checks.Make (Env)
module Typing = Typing.Make (Env)

let all_params stack =
  List.flatten_map (fun fr -> fr.params) (List.rev stack)

let all_template_names stack =
  List.flatten_map
    (fun fr -> Itab.bindings fr.templates |> List.map fst)
    stack
  |> List.unique

let has_alias stack id =
  List.mem id (top_frame stack).aliases

let add_alias stack id =
  map_top (fun fr -> { fr with aliases = id :: fr.aliases }) stack

let mark_imported_decls stack ids =
  map_top begin fun fr ->
    let imported_decls =
      List.fold_left (fun set id -> Iset.add id set) fr.imported_decls ids
    in
    { fr with imported_decls }
  end stack

let in_module = function
  | fr :: _ -> fr.name <> None
  | [] -> false

let current_name stack = (top_frame stack).name
let current_params stack = (top_frame stack).params
let depth stack = List.length stack

let sign_of_stack = function
  | [fr] -> (fr.kinds, fr.consts)
  | stack ->
      List.fold_right begin fun fr (ktable, ctable) ->
        let ktable = Itab.fold Itab.add fr.kinds ktable in
        let ctable = Itab.fold Itab.add fr.consts ctable in
        (ktable, ctable)
      end stack (Itab.empty, Itab.empty)

let all_lemmas stack =
  List.flatten_map (fun fr -> Itab.bindings fr.lemmas) stack

let check_no_shadowing stack what lookup id =
  match lookup stack id with
  | None -> ()
  | Some _ ->
      let enclosing = match stack with _ :: rest -> rest | [] -> [] in
      if List.exists (fun fr -> lookup [fr] id <> None) enclosing then
        failwithf "%s %s shadows a declaration in an enclosing module" what id
      else
        failwithf "%s %s already exists in this scope" what id

let check_no_param_shadowing stack params =
  if List.length params <> List.length (List.unique params) then
    failwith "Duplicate module parameter" ;
  let existing = all_params stack in
  List.iter begin fun p ->
    if List.mem p existing then
      failwithf "Module parameter %s shadows an enclosing parameter" p
  end params

let push_module stack name params =
  check_no_param_shadowing stack params ;
  if List.mem name (all_params stack) then
    failwithf "Module name %s is already used as a module parameter" name ;
  if get_template stack name <> None
     || List.exists (fun fr -> fr.name = Some name) stack then
    failwithf "Module %s is already declared" name ;
  if has_alias stack name then
    failwithf "Module name %s is already imported" name ;
  let sr = get_sr stack in
  let fr = {
    name = Some name ;
    params ;
    kinds = Itab.empty ;
    consts = Itab.empty ;
    defs = Itab.empty ;
    inductives = Itab.empty ;
    lemmas = Itab.empty ;
    guards = Itab.empty ;
    templates = Itab.empty ;
    nested = [] ;
    aliases = [] ;
    imported_decls = Iset.empty ;
    sr ;
    spec = None ;
    completed_thmod = None ;
    log = [] ;
  } in
  fr :: stack

let to_template fr =
  let name = match fr.name with
    | Some n -> n
    | None -> [%bug] "Frame.to_template called on unnamed root frame"
  in
  {
    name ;
    params = fr.params ;
    kinds = fr.kinds ;
    consts = fr.consts ;
    defs = fr.defs ;
    inductives = fr.inductives ;
    lemmas = fr.lemmas ;
    guards = fr.guards ;
    log = List.rev fr.log ;
    nested = List.rev fr.nested ;
  }

let pop_module stack name =
  match stack with
  | [] | [_] -> failwith "End without a matching Module"
  | fr :: parent :: rest ->
      begin match fr.name with
      | Some n when n = name -> ()
      | Some n -> failwithf "End %s does not match Module %s" name n
      | None -> failwith "End without a matching Module"
      end ;
      let tmpl = to_template fr in
      let parent = {
        parent with
        templates = Itab.add name tmpl parent.templates ;
        nested = name :: parent.nested ;
      } in
      (tmpl, parent :: rest)

let add_kind ?(log=true) stack ids knd =
  List.iter begin fun id ->
    if is_capital_name id then
      failwithf "Types may not begin with a capital letter: %s" id ;
    if in_module stack then
      check_no_shadowing stack "Type constructor" get_kind id
    else
      match get_kind stack id with
      | Some knd' when knd <> knd' ->
          failwithf "Type constructor %s has inconsistent kind declarations" id
      | _ -> ()
  end ids ;
  map_top begin fun fr ->
    let kinds =
      List.fold_left (fun ks id -> Itab.add id knd ks) fr.kinds ids
    in
    let log = if log then DKind ids :: fr.log else fr.log in
    { fr with kinds ; log }
  end stack

let result_tycon_name ty =
  match observe_ty ty with
  | Ty (_, Tycons (name, _)) -> Some name
  | _ -> None

let ctor_pty stack ty =
  { vars = List.minus (get_typaram ty) (all_params stack) ; ty }

let matches_decl_ctor stack decl id pty =
  List.exists begin fun (cid, cty) ->
    id = cid && eq_pty pty (ctor_pty stack cty)
  end decl.ctors

let check_sealed_pty stack id pty =
  match result_tycon_name pty.ty with
  | None -> ()
  | Some tname -> begin
      match get_inductive stack tname with
      | None -> ()
      | Some decl ->
          if not (matches_decl_ctor stack decl id pty) then
            failwithf
              "Target type %s for %s is inductive with fixed \
               constructors (%s)"
              tname id
              (String.concat ", " (List.map fst decl.ctors))
    end

let check_sealed stack typarams id ty =
  check_sealed_pty stack id { vars = typarams ; ty }

let add_type ?(log=true) stack ids typarams ty =
  Typing.kind_check stack ty ;
  List.iter (fun id -> check_sealed stack typarams id ty) ids ;
  let pty = { vars = typarams ; ty } in
  let what =
    match observe_ty ty with
    | Ty (_, aty) when aty = propaty -> "Predicate"
    | _ -> "Constant"
  in
  List.iter begin fun id ->
    if is_capital_name id then
      failwithf "Constants may not begin with a capital letter: %s" id ;
    if in_module stack then
      check_no_shadowing stack what get_const id
    else
      match get_const stack id with
      | Some centry when not (eq_pty pty centry.pty) ->
          failwithf "Constant %s has inconsistent type declarations" id
      | _ -> ()
  end ids ;
  let sr = Subordination.update (get_sr stack) ty in
  map_top begin fun fr ->
    let consts =
      List.fold_left
        (fun cs id -> Itab.add id { pty ; how = `declared } cs)
        fr.consts ids
    in
    let log = if log then DType ids :: fr.log else fr.log in
    { fr with consts ; sr ; log }
  end stack

let add_define ?(log=true) ?(override=false) stack def =
  let idtys = Itab.bindings def.mutual in
  let ids = List.map fst idtys in
  List.iter begin fun (id, ty) ->
    Typing.kind_check stack ty ;
    if not override then
      check_no_shadowing stack "Predicate" get_const id
    else
      let pty = { vars = def.typarams ; ty } in
      match get_const stack id with
      | Some centry when not (eq_pty pty centry.pty) ->
          failwithf "Constant %s has inconsistent type declarations" id
      | _ -> ()
  end idtys ;
  let sr =
    List.fold_left (fun sr (_, ty) -> Subordination.update sr ty)
      (get_sr stack) idtys
  in
  let sr =
    List.fold_left begin fun sr cl ->
      let sr = ref sr in
      ignore (map_on_tys (fun ty -> sr := Subordination.update !sr ty ; ty) cl.head) ;
      ignore (map_on_tys (fun ty -> sr := Subordination.update !sr ty ; ty) cl.body) ;
      !sr
    end sr def.clauses
  in
  let idptys =
    List.map (fun (id, ty) -> (id, { vars = def.typarams ; ty })) idtys
  in
  map_top begin fun fr ->
    let consts =
      List.fold_left
        (fun cs (id, pty) -> Itab.add id { pty ; how = `defined } cs)
        fr.consts idptys
    in
    let defs =
      List.fold_left (fun ds id -> Itab.add id def ds) fr.defs ids
    in
    let log = if log then DDefine ids :: fr.log else fr.log in
    { fr with consts ; defs ; sr ; log }
  end stack

let add_inductive_types ?log stack ctors =
  let _unused = log in
  List.fold_left begin fun stack (id, ty) ->
    let typarams = List.minus (get_typaram ty) (all_params stack) in
    add_type ~log:false stack [id] typarams ty
  end stack ctors

let check_no_preexisting stack decl =
  let group = List.map (fun (id, _, _) -> id) decl.tycons in
  List.iter begin fun fr ->
    Itab.iter begin fun id centry ->
      match result_tycon_name centry.pty.ty with
      | Some tname when List.mem tname group ->
          if not (matches_decl_ctor stack decl id centry.pty) then
            failwithf
              "Constant %s : %s already exists for inductive type %s"
              id (ty_to_string centry.pty.ty) tname
      | _ -> ()
    end fr.consts
  end stack

let add_inductive ?(log=true) stack decl def =
  List.iter begin fun (id, _, _) ->
    if get_inductive stack id <> None
       || List.mem id [Reserved.o; "list"; Reserved.prop] then
      failwithf "Type constructor %s already exists" id
  end decl.tycons ;
  check_no_preexisting stack decl ;
  let stack = add_define ~log:false stack def in
  let ids = List.map (fun (id, _, _) -> id) decl.tycons in
  map_top begin fun fr ->
    let inductives =
      List.fold_left (fun m id -> Itab.add id decl m) fr.inductives ids
    in
    let log = if log then DInductiveType ids :: fr.log else fr.log in
    { fr with inductives ; log }
  end stack

let collect_retroactive_inductive stack ids =
  let top = top_frame stack in
  let log = List.rev top.log in
  let direct_kinds =
    List.fold_left begin fun acc entry ->
      match entry with
      | DKind kids ->
          List.fold_left (fun acc id -> Iset.add id acc) acc kids
      | _ -> acc
    end Iset.empty log
  in
  List.iter begin fun id ->
    if not (Iset.mem id direct_kinds)
       || Iset.mem id top.imported_decls then
      failwithf
        "Type constructor %s is not declared directly in this frame" id
  end ids ;
  let headers =
    List.map begin fun id ->
      match Itab.find_opt id top.kinds with
      | Some knd -> (id, knd)
      | None ->
          failwithf
            "Type constructor %s is not declared directly in this frame" id
    end ids
  in
  List.iter begin fun (id, _) ->
    if get_inductive stack id <> None
       || List.mem id [Reserved.o; "list"; Reserved.prop] then
      failwithf "Type constructor %s already exists" id
  end headers ;
  let group = List.map fst headers in
  let seen = ref Iset.empty in
  let ctors = ref [] in
  List.iter begin function
    | DType cids ->
        List.iter begin fun id ->
          if not (Iset.mem id !seen)
             && not (Iset.mem id top.imported_decls) then begin
            seen := Iset.add id !seen ;
            match Itab.find_opt id top.consts with
            | Some centry ->
                begin match result_tycon_name centry.pty.ty with
                | Some tname when List.mem tname group ->
                    ctors := (id, centry.pty.ty) :: !ctors
                | _ -> ()
                end
            | None -> ()
          end
        end cids
    | _ -> ()
  end log ;
  (headers, List.rev !ctors)

let rec ty_uses_tycons tycons ty =
  match observe_ty ty with
  | Ty (prefixes, aty) ->
      List.exists (ty_uses_tycons tycons) prefixes
      || aty_uses_tycons tycons aty
and aty_uses_tycons tycons = function
  | Tygenvar _ -> false
  | Typtr {contents = TT ty} -> ty_uses_tycons tycons ty
  | Typtr {contents = TV _} -> false
  | Tycons (name, args) ->
      List.mem name tycons
      || List.exists (ty_uses_tycons tycons) args

let rec term_uses_names tycons consts t =
  match observe (hnorm t) with
  | Var v ->
      (v.tag = Constant && List.mem v.name consts)
      || ty_uses_tycons tycons v.ty
  | DB _ -> false
  | Lam (bindings, body) ->
      List.exists (fun (_, ty) -> ty_uses_tycons tycons ty) bindings
      || term_uses_names tycons consts body
  | App (head, args) ->
      term_uses_names tycons consts head
      || List.exists (term_uses_names tycons consts) args
  | Ptr _ | Susp _ ->
      [%bug] "term_uses_names: unexpected pointer or suspension"

let rec metaterm_uses_names tycons consts mt =
  match mt with
  | True | False -> false
  | Eq (a, b) ->
      term_uses_names tycons consts a
      || term_uses_names tycons consts b
  | Obj (obj, _) ->
      List.exists (term_uses_names tycons consts)
        (Context.context_to_list obj.context)
      || term_uses_names tycons consts obj.right
      || begin match obj.mode with
      | Async -> false
      | Sync focus -> term_uses_names tycons consts focus
      end
  | Arrow (a, b) | Or (a, b) | And (a, b) ->
      metaterm_uses_names tycons consts a
      || metaterm_uses_names tycons consts b
  | Binding (_, bindings, body) ->
      List.exists (fun (_, ty) -> ty_uses_tycons tycons ty) bindings
      || metaterm_uses_names tycons consts body
  | Pred (p, _) -> term_uses_names tycons consts p

let decl_entry_uses_names fr tycons consts = function
  | DKind _ | DImport _ -> false
  | DType ids ->
      begin match ids with
      | id :: _ ->
          begin match Itab.find_opt id fr.consts with
          | Some centry -> ty_uses_tycons tycons centry.pty.ty
          | None -> false
          end
      | [] -> false
      end
  | DDefine ids ->
      begin match ids with
      | id :: _ ->
          begin match Itab.find_opt id fr.defs with
          | Some def ->
              Itab.exists
                (fun _ ty -> ty_uses_tycons tycons ty) def.mutual
              || List.exists begin fun cl ->
                   metaterm_uses_names tycons consts cl.head
                   || metaterm_uses_names tycons consts cl.body
                 end def.clauses
          | None -> false
          end
      | [] -> false
      end
  | DTheorem id ->
      begin match Itab.find_opt id fr.lemmas with
      | Some le -> metaterm_uses_names tycons consts le.stmt
      | None -> false
      end
  | DSuspend (pred, idx) ->
      begin match Itab.find_opt pred fr.guards with
      | Some gs ->
          begin match List.nth_opt gs idx with
          | Some gd ->
              term_uses_names tycons consts gd.pattern
              || List.exists (term_uses_names tycons consts) gd.condition
          | None -> false
          end
      | None -> false
      end
  | DClose pairs ->
      List.exists begin fun (aty, atys) ->
        aty_uses_tycons tycons aty
        || List.exists (aty_uses_tycons tycons) atys
      end pairs
  | DInductiveType ids ->
      begin match ids with
      | id :: _ ->
          begin match Itab.find_opt id fr.inductives with
          | Some decl ->
              List.exists
                (fun (_, ty) -> ty_uses_tycons tycons ty) decl.ctors
          | None -> false
          end
      | [] -> false
      end

let tycon_names_of_ty ty =
  let rec aux acc ty =
    match observe_ty ty with
    | Ty (prefixes, aty) ->
        let acc = List.fold_left aux acc prefixes in
        begin match aty with
        | Tycons (name, args) ->
            let acc = if List.mem name acc then acc else name :: acc in
            List.fold_left aux acc args
        | Tygenvar _ -> acc
        | Typtr {contents = TT ty} -> aux acc ty
        | Typtr {contents = TV _} -> acc
        end
  in
  aux [] ty

let rewrite_retroactive_log stack decl =
  let top = top_frame stack in
  let entries =
    List.rev top.log |> List.mapi (fun idx entry -> (idx, entry))
  in
  let group = List.map (fun (id, _, _) -> id) decl.tycons in
  let ctors = List.map fst decl.ctors in
  let removed = function
    | DKind ids -> List.exists (fun id -> List.mem id group) ids
    | DType ids -> List.exists (fun id -> List.mem id ctors) ids
    | _ -> false
  in
  let earliest_removed =
    List.fold_left begin fun acc (idx, entry) ->
      if removed entry then
        match acc with
        | None -> Some idx
        | Some _ -> acc
      else acc
    end None entries
  in
  let anchor =
    match earliest_removed with
    | Some idx -> idx
    | None -> [%bug] "rewrite_retroactive_log: no removed declaration"
  in
  let direct_decl_pos name =
    List.fold_left begin fun acc (idx, entry) ->
      match entry with
      | DKind ids when List.mem name ids -> Some idx
      | DInductiveType ids when List.mem name ids -> Some idx
      | _ -> acc
    end None entries
  in
  let dtype_pos id =
    List.find_map begin fun (idx, entry) ->
      match entry with
      | DType ids when List.mem id ids -> Some idx
      | _ -> None
    end entries
  in
  let latest_import_before limit =
    List.fold_left begin fun acc (idx, entry) ->
      match entry with
      | DImport _ when idx < limit ->
          begin match acc with
          | None -> Some idx
          | Some old -> Some (max old idx)
          end
      | _ -> acc
    end None entries
  in
  let prereqs = ref [] in
  let add_prereq idx = prereqs := idx :: !prereqs in
  List.iter begin fun (ctor_id, ty) ->
    let ctor_idx = Option.value ~default:0 (dtype_pos ctor_id) in
    let deps =
      tycon_names_of_ty ty
      |> List.filter (fun name ->
           not (List.mem name group)
           && not (List.mem name [Reserved.o; "list"; Reserved.prop]))
      |> List.unique
    in
    List.iter begin fun dep ->
      match direct_decl_pos dep with
      | Some idx -> add_prereq idx
      | None ->
          begin match latest_import_before ctor_idx with
          | Some idx -> add_prereq idx
          | None -> ()
          end
    end deps
  end decl.ctors ;
  let anchor = List.fold_left max anchor !prereqs in
  let strip_entry = function
    | DKind ids ->
        let ids = List.filter (fun id -> not (List.mem id group)) ids in
        if ids = [] then None else Some (DKind ids)
    | DType ids ->
        let ids = List.filter (fun id -> not (List.mem id ctors)) ids in
        if ids = [] then None else Some (DType ids)
    | entry -> Some entry
  in
  let stripped =
    List.filter_map begin fun (idx, entry) ->
      Option.map (fun entry -> (idx, entry)) (strip_entry entry)
    end entries
  in
  let first_use =
    List.fold_left begin fun acc (idx, entry) ->
      if decl_entry_uses_names top group ctors entry then
        begin match acc with
        | None -> Some idx
        | Some old -> Some (min old idx)
        end
      else acc
    end None stripped
  in
  begin match first_use with
  | Some use when use <= anchor ->
      failwithf
        "Cannot retroactively declare %s: it is used before its type \
         dependencies are declared"
        (String.concat ", " group)
  | _ -> ()
  end ;
  let before, after =
    List.partition (fun (idx, _) -> idx <= anchor) stripped
  in
  let ids = List.map (fun (id, _, _) -> id) decl.tycons in
  List.rev
    (List.map snd before @ (DInductiveType ids :: List.map snd after))

let add_retroactive_inductive stack decl def =
  List.iter begin fun (id, _, _) ->
    if get_inductive stack id <> None
       || List.mem id [Reserved.o; "list"; Reserved.prop] then
      failwithf "Type constructor %s already exists" id
  end decl.tycons ;
  check_no_preexisting stack decl ;
  let log = rewrite_retroactive_log stack decl in
  let stack = add_define ~log:false stack def in
  let ids = List.map (fun (id, _, _) -> id) decl.tycons in
  map_top begin fun fr ->
    let inductives =
      List.fold_left (fun m id -> Itab.add id decl m) fr.inductives ids
    in
    { fr with inductives ; log }
  end stack

let split_ctor_type ctor_id ty =
  match observe_ty ty with
  | Ty (args, Tycons (rname, rargs)) ->
      (args, tybase (Tycons (rname, rargs)), rname, rargs)
  | _ ->
      failwithf "Constructor %s must return a type application" ctor_id

let build_inductive_def env decl =
  let bound = all_params env in
  let group = List.map (fun (id, _, _) -> id) decl.tycons in
  let params_of name =
    match List.assoc_opt name
            (List.map (fun (id, _, ps) -> (id, ps)) decl.tycons) with
    | Some ps -> ps
    | None -> [%bug] "build_inductive_def: unknown result type"
  in
  let tyapp_of name params =
    tybase
      (List.fold_left atyapp (atybase name)
         (List.map (fun p -> tybase (Tygenvar p)) params))
  in
  let clause_of (ctor_id, ty) =
    let (args, result_ty, rname, rargs) = split_ctor_type ctor_id ty in
    let canonicals = params_of rname in
    let tysub =
      List.filter_map begin fun (rarg, canonical) ->
        match observe_ty rarg with
        | Ty ([], Tygenvar v) when not (List.mem v bound) ->
            Some (v, tybase (Tygenvar canonical))
        | _ -> None
      end (List.combine rargs canonicals)
    in
    let args = List.map (apply_sub_ty tysub) args in
    let result_ty = apply_sub_ty tysub result_ty in
    let vars =
      List.mapi
        (fun i arg_ty -> const ("X" ^ string_of_int (i + 1)) arg_ty)
        args
    in
    let premises =
      List.filter_map begin fun (arg_ty, var) ->
        match observe_ty arg_ty with
        | Ty (_, Tycons (head, _)) when List.mem head group ->
            let pty = tyarrow [arg_ty] propty in
            Some (Pred (app (const (hidden_name_for_tycon head) pty)
                          [var], Irrelevant))
        | _ -> None
      end (List.combine args vars)
    in
    let ctor_app = app (const ctor_id (apply_sub_ty tysub ty)) vars in
    let pred =
      const (hidden_name_for_tycon rname) (tyarrow [result_ty] propty)
    in
    { head = Pred (app pred [ctor_app], Irrelevant) ;
      body = conjoin premises }
  in
  let clauses = List.map clause_of decl.ctors in
  let mutual =
    List.fold_left begin fun m (name, _, params) ->
      let pty = tyarrow [tyapp_of name params] propty in
      Itab.add (hidden_name_for_tycon name) pty m
    end Itab.empty decl.tycons
  in
  let typarams =
    List.unique (List.flatten_map (fun (_, _, ps) -> ps) decl.tycons)
  in
  let def = { flavor = Inductive ; typarams ; mutual ; clauses } in
  Checks.check_def env ~def () ;
  def

let check_lemma_name ?override stack what id =
  let override = Option.value ~default:(not (in_module stack)) override in
  if not override then check_no_shadowing stack what get_lemma id

let add_lemma ?(log=true) ?override stack id typarams stmt fin =
  check_lemma_name ?override stack
    (if fin = Axiomatic then "Axiom" else "Theorem") id ;
  let sr =
    let sr = ref (get_sr stack) in
    ignore (map_on_tys (fun ty -> sr := Subordination.update !sr ty ; ty) stmt) ;
    !sr
  in
  map_top begin fun fr ->
    let lemmas = Itab.add id { typarams ; stmt ; fin } fr.lemmas in
    let log = if log then DTheorem id :: fr.log else fr.log in
    { fr with lemmas ; sr ; log }
  end stack

let add_guard ?(log=true) stack gd =
  map_top begin fun fr ->
    let existing = Option.value ~default:[] (Itab.find_opt gd.predicate fr.guards) in
    let idx = List.length existing in
    let guards = Itab.add gd.predicate (existing @ [gd]) fr.guards in
    let log = if log then DSuspend (gd.predicate, idx) :: fr.log else fr.log in
    { fr with guards ; log }
  end stack

let add_close ?(log=true) stack closed_pairs sr =
  map_top begin fun fr ->
    let log = if log then DClose closed_pairs :: fr.log else fr.log in
    { fr with sr ; log }
  end stack

let add_import stack modname withs =
  map_top begin fun fr ->
    { fr with log = DImport (modname, withs) :: fr.log }
  end stack

let set_spec stack sr spec =
  let (ktable, ctable) = spec.spec_sign in
  Itab.iter (fun id centry -> check_sealed_pty stack id centry.pty) ctable ;
  map_top begin fun fr ->
    { fr with
      kinds = ktable ;
      consts = ctable ;
      sr ;
      spec = Some spec ;
    }
  end stack

let finalize_spec stack =
  match get_spec stack with
  | Some sp when sp.can_read ->
      let sp = { sp with can_read = false } in
      let rec update_root = function
        | [] -> []
        | [fr] -> [{ fr with spec = Some sp }]
        | fr :: rest -> fr :: update_root rest
      in
      update_root stack
  | _ -> stack

let is_imported stack name =
  match get_spec stack with
  | Some sp -> Iset.mem (Filepath.canonical_key name) sp.imported
  | None -> false

let mark_imported stack name =
  let key = Filepath.canonical_key name in
  let rec update_root = function
    | [] -> []
    | [fr] ->
        let spec = Option.map (fun sp ->
            { sp with imported = Iset.add key sp.imported }) fr.spec in
        [{ fr with spec }]
    | fr :: rest -> fr :: update_root rest
  in
  update_root stack

let set_completed_thmod stack tmpl =
  map_top (fun fr -> { fr with completed_thmod = Some tmpl }) stack

let get_completed_thmod stack =
  (top_frame stack).completed_thmod

let update_sr stack sr =
  map_top (fun fr -> { fr with sr }) stack

let reconstruct_from_maps ~kinds ~consts ~defs ~inductives ~lemmas ~guards log =
  List.map begin function
    | DKind ids ->
        let knd = Itab.find (List.hd ids) kinds in
        CKind (ids, knd)
    | DType ids ->
        let centry = Itab.find (List.hd ids) consts in
        CType (ids, centry.pty.vars, centry.pty.ty)
    | DDefine ids ->
        let def = Itab.find (List.hd ids) defs in
        let idtys =
          List.map (fun id -> (id, Itab.find id def.mutual)) ids
        in
        CDefine (def.flavor, def.typarams, idtys, def.clauses)
    | DInductiveType ids ->
        let decl = Itab.find (List.hd ids) inductives in
        CInductiveType decl
    | DTheorem id ->
        let le = Itab.find id lemmas in
        CTheorem (id, le.typarams, le.stmt, le.fin)
    | DSuspend (pred, idx) ->
        let gs = Itab.find pred guards in
        CSuspend (List.nth gs idx)
    | DClose pairs -> CClose pairs
    | DImport (fn, ws) -> CImport (fn, ws)
  end log

let reconstruct_decls (tmpl : template) =
  reconstruct_from_maps
    ~kinds:tmpl.kinds ~consts:tmpl.consts ~defs:tmpl.defs
    ~inductives:tmpl.inductives
    ~lemmas:tmpl.lemmas ~guards:tmpl.guards tmpl.log

let reconstruct_frame_decls (fr : frame) =
  reconstruct_from_maps
    ~kinds:fr.kinds ~consts:fr.consts ~defs:fr.defs
    ~inductives:fr.inductives
    ~lemmas:fr.lemmas ~guards:fr.guards (List.rev fr.log)

(** Pervasive signature *)

let pervasive_sign =
  let aty = tybase (Tygenvar "A") in
  let alistty = tybase (atyapp (atybase "list") aty) in
  let ktable =
    List.fold_left (fun ktable (id, knd) -> Itab.add id knd ktable)
      Itab.empty
      [(Reserved.o, Knd 0); ("list", Knd 1); (Reserved.prop, Knd 0)]
  in
  let ctable =
    List.fold_left (fun ctable (id, pty) -> Itab.add id {pty ; how=`declared} ctable)
      Itab.empty
      [(Reserved.pi,     {vars=["A"]; ty=tyarrow [tyarrow [aty] oty] oty}) ;
       (Reserved.imp,     {vars=[];    ty=tyarrow [oty; oty] oty}) ;
       (Reserved.amp,      {vars=[];    ty=tyarrow [oty; oty] oty}) ;
       (Reserved.cons,   {vars=["A"]; ty=tyarrow [aty; alistty] alistty}) ;
       (Reserved.nil,    {vars=["A"]; ty=alistty}) ]
  in
  (ktable, ctable)

let sign_to_tys sign =
  Itab.fold (fun _ centry acc -> centry.pty.ty :: acc) (snd sign) []

let pervasive_sr =
  List.fold_left Subordination.update Subordination.empty
    (sign_to_tys pervasive_sign)

(* Initial frames *)

let empty =
  let (ktable, ctable) = pervasive_sign in
  let spec = {
    can_read = true ;
    spec_sign = (Itab.empty, Itab.empty) ;
    spec_clauses = [] ;
    clauses = [] ;
    clause_map = Itab.empty ;
    imported = Iset.empty ;
  } in
  [{
    name = None ;
    params = [] ;
    kinds = ktable ;
    consts = ctable ;
    defs = Itab.empty ;
    inductives = Itab.empty ;
    lemmas = Itab.empty ;
    guards = Itab.empty ;
    templates = Itab.empty ;
    nested = [] ;
    aliases = [] ;
    imported_decls = Iset.empty ;
    sr = pervasive_sr ;
    spec = Some spec ;
    completed_thmod = None ;
    log = [] ;
  }]

let initial =
  let ty_a = tybase (Tygenvar "A") in
  let ty_list_a = tybase (Tycons ("list", [ty_a])) in
  let ty_member = tyarrow [ty_a ; ty_list_a] propty in
  let cons_c = const Reserved.cons (tyarrow [ty_a ; ty_list_a] ty_list_a) in
  let mem_c = const Reserved.member ty_member in
  let var_a = const "A" ty_a in
  let var_b = const "B" ty_a in
  let var_l = const "L" ty_list_a in
  let cons_term x l = app cons_c [x ; l] in
  let mem_pred x l = Pred (app mem_c [x ; l], Irrelevant) in
  let cl_nil = {
    head = mem_pred var_a (cons_term var_a var_l) ;
    body = True ;
  } in
  let cl_cons = {
    head = mem_pred var_a (cons_term var_b var_l) ;
    body = mem_pred var_a var_l ;
  } in
  let member_def = {
    flavor = Inductive ;
    typarams = ["A"] ;
    mutual = Itab.singleton Reserved.member ty_member ;
    clauses = [cl_nil ; cl_cons] ;
  } in
  let guard_a = Term.fresh ~tag:Eigen 0 (fresh_tyvar ()) in
  let guard_l = Term.fresh ~tag:Eigen 0 (fresh_tyvar ()) in
  let guard_mem_c = const Reserved.member (fresh_tyvar ()) in
  let member_guard = {
    predicate = Reserved.member ;
    pattern = app guard_mem_c [guard_a ; guard_l] ;
    condition = [guard_l] ;
  } in
  let list_decl = {
    tycons = [("list", Knd 1, ["list#0"])] ;
    ctors = [
      (Reserved.nil, ty_list_a) ;
      (Reserved.cons, tyarrow [ty_a ; ty_list_a] ty_list_a) ;
    ] ;
  } in
  let list_def = build_inductive_def empty list_decl in
  let st = add_define ~log:false empty list_def in
  let st =
    map_top
      (fun fr ->
         { fr with inductives = Itab.add "list" list_decl fr.inductives })
      st
  in
  let st = add_define ~log:false st member_def in
  add_guard ~log:false st member_guard
