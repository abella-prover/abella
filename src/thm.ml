(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(* .thm-specific operations: specifications, the .thc artifact, and
   ordinary source imports over immutable [Frame.stack]. *)

open Term
open Metaterm
open Types
open Typing
open Extensions
open Accumulate

module Setup = Driver_setup

let read source =
  Source.read_compiled ~suffix:".thm" ~compiled_suffix:".thc" source

(* Specifications *)

let teyjus_only_keywords =
  ["closed"; "exportdef"; "import"; "infix"; "infixl"; "infixr"; "local";
   "localkind"; "postfix"; "posfixl"; "prefix"; "prefixr"; "typeabbrev";
   "use_sig"; "useonly"; Reserved.sigma]

let warn_on_teyjus_only_keywords (ktable, ctable) =
  let tokens =
    List.unique
      (List.map fst (Itab.bindings ktable)
       @ List.map fst (Itab.bindings ctable))
  in
  let used_keywords = List.intersect tokens teyjus_only_keywords in
  if used_keywords <> [] then
    Output.msg_printf
      "Warning: The following tokens are keywords in Teyjus: %s."
      (String.concat ", " used_keywords)

let update_subordination_sign sr sign =
  List.fold_left Subordination.update sr (Frame.sign_to_tys sign)

let read_specification stack name =
  let spec = match Frame.get_spec stack with
    | Some sp -> sp
    | None -> failwith "Specification can only be read at top level"
  in
  if not spec.can_read || Frame.in_module stack then
    failwith "Specification can only be read at the begining of a development." ;
  clear_specification_cache () ;
  if !Setup.mode = `interactive then
    Output.msg_printf "Reading specification %S." name ;
  let read_sign = get_sign name in
  let () = warn_on_teyjus_only_keywords read_sign in
  let cur_sign = Frame.sign_of_stack stack in
  let sign' = merge_signs [cur_sign; read_sign] in
  let sr' = update_subordination_sign (Frame.get_sr stack) read_sign in
  let (clauses', clause_map) = get_clauses_with_map ~sr:sr' name in
  let sp = Frame.{
    can_read = false ;
    spec_sign = sign' ;
    spec_clauses = clauses' ;
    clauses = clauses' ;
    clause_map ;
    imported = spec.imported ;
  } in
  Frame.set_spec stack sr' sp

(* Replacement for ordinary .thm Import ... with *)

module Replacement = struct
  type target = {
    name : id ;
    term : term ;
    ty : ty ;
  }

  type t = {
    map : target Itab.t ;
    range : Iset.t ;
  }

  let make stack withs =
    let map = ref Itab.empty in
    let range = ref Iset.empty in
    List.iter begin fun (decl, defn) ->
      if Itab.mem decl !map then
        failwithf "Duplicate replacement for %s in \"with\"" decl ;
      let pred = UCon (ghost_pos, defn, None) in
      let pred = Frame.Typing.type_uterm stack ~ctx:[] pred in
      map := Itab.add decl { name = defn ; term = pred ; ty = tc [] pred } !map ;
      range := Iset.add defn !range
    end withs ;
    { map = !map ; range = !range }

  let find repl decl = Itab.find decl repl.map
  let mem repl decl = Itab.mem decl repl.map

  let metaterm repl body =
    let alist =
      Itab.fold (fun decl defn alist -> (decl, defn.term) :: alist)
        repl.map []
    in
    replace_metaterm_vars alist body

  let clause repl cl =
    { head = metaterm repl cl.head ;
      body = metaterm repl cl.body }

  open struct
    let rec check_no_existing ~what ~mem ids =
      match ids with
      | [] -> ()
      | id :: ids ->
          if mem id then
            failwithf "There is an existing %s named %s" what id ;
          check_no_existing ~what ~mem ids
  end

  let compiled repl comp =
    match comp with
    | CTheorem (nm, tyvars, body, fin) ->
        CTheorem (nm, tyvars, metaterm repl body, fin)
    | CDefine (flav, tyvars, preds, cls) ->
        check_no_existing (List.map fst preds)
          ~what:"defined atom"
          ~mem:(fun id -> Iset.mem id repl.range) ;
        CDefine (flav, tyvars, preds, List.map (clause repl) cls)
    | CImport (fn, ws) ->
        let ws = List.map begin fun (wfrom, wto) ->
            match Itab.find_opt wfrom repl.map with
            | Some defn -> (wfrom, defn.name)
            | _ -> (wfrom, wto)
          end ws in
        CImport (fn, ws)
    | CKind (ids, _) ->
        check_no_existing ids
          ~what:"declared type"
          ~mem:(fun id -> Itab.mem id repl.map) ;
        comp
    | CType (ids, _, _) ->
        check_no_existing ids
          ~what:"declared constant"
          ~mem:(fun id -> Itab.mem id repl.map) ;
        comp
    | CInductiveType decl ->
        check_no_existing
          (List.map (fun (id, _, _) -> id) decl.tycons)
          ~what:"declared type"
          ~mem:(fun id -> Itab.mem id repl.map) ;
        check_no_existing (List.map fst decl.ctors)
          ~what:"declared constant"
          ~mem:(fun id -> Itab.mem id repl.map) ;
        comp
    | CSuspend _
    | CClose _ -> comp
end

type artifact = {
  spec_sign : Typing.sign ;
  spec_clauses : clause list ;
  predicates : string list ;
  content : compiled list ;
}

let extract_artifact stack =
  let root = Frame.root_frame stack in
  let sp =
    match root.Frame.spec with
    | Some sp -> sp
    | None -> [%bug] "Thm.extract_artifact: missing specification state"
  in
  {
    spec_sign = sp.spec_sign ;
    spec_clauses = sp.spec_clauses ;
    predicates = Artifact.predicates (Frame.sign_of_stack stack) ;
    content = Frame.reconstruct_frame_decls root ;
  }

module Spec : Artifact.SPEC with type t = artifact = struct
  type t = artifact

  let file_kind = `thm
  let suffix = ".thm"
  let compiled_suffix = ".thc"
  let compiling_key ~modname = modname

  let encode art = [
    Obj.repr art.spec_sign ;
    Obj.repr art.spec_clauses ;
    Obj.repr art.predicates ;
    Obj.repr art.content ;
  ]

  let decode read =
    let spec_sign = (Obj.obj (read ()) : Typing.sign) in
    let spec_clauses = (Obj.obj (read ()) : clause list) in
    let predicates = (Obj.obj (read ()) : string list) in
    let content = (Obj.obj (read ()) : compiled list) in
    { spec_sign ; spec_clauses ; predicates ; content }
end

module Codec = Artifact.Make (Spec)

let write_compilation stack =
  match !Setup.compiled with
  | None -> ()
  | Some compiled -> Codec.write_compiled compiled (extract_artifact stack)

(* Importing .thm files *)

let clause_eq (_, c1) (_, c2) = eq c1 c2

let clauses_to_predicates clauses =
  let clauses = List.map snd clauses in
  clauses |>
  List.map clausify |>
  List.concat |>
  List.map (fun (_, h, _) -> term_head_name h) |>
  List.unique

let ensure_valid_import stack imp_spec_sign imp_spec_clauses imp_predicates =
  let (ktable, ctable) = Frame.sign_of_stack stack in
  let cur_clauses = Frame.get_clauses stack in
  let (imp_ktable, imp_ctable) = imp_spec_sign in
  let imp_ctable = Itab.filter begin fun _id centry ->
      match centry.pty.ty with
      | Ty (_, aty) when aty = propaty -> false
      | _ -> true
    end imp_ctable in

  let missing_types =
    Itab.fold begin fun id knd acc ->
      match Itab.find_opt id ktable with
      | Some knd' when knd = knd' -> acc
      | _ -> (id, knd) :: acc
    end imp_ktable []
  in
  if missing_types <> [] then
    failwithf "Imported file makes reference to unknown types: %s"
      (String.concat ", " (List.map fst missing_types)) ;

  let missing_consts =
    Itab.fold begin fun id imp_centry acc ->
      match Itab.find_opt id ctable with
      | Some centry when eq_pty imp_centry.pty centry.pty -> acc
      | _ -> (id, imp_centry.pty) :: acc
    end imp_ctable []
  in
  if missing_consts <> [] then
    failwithf "Imported file makes reference to unknown constants: %s"
      (String.concat ", " (List.map fst missing_consts)) ;

  let missing_clauses =
    List.minus ~cmp:clause_eq imp_spec_clauses cur_clauses
  in
  if missing_clauses <> [] then
    failwithf "Imported file makes reference to unknown clauses for: %s"
      (String.concat ", " (clauses_to_predicates missing_clauses)) ;

  let extended_clauses =
    List.minus ~cmp:clause_eq
      (List.find_all
         (fun (_, clause) ->
            clausify clause |>
            List.map (fun (_, h, _) -> term_head_name h) |>
            List.exists (fun h -> List.mem h imp_predicates))
         cur_clauses)
      imp_spec_clauses
  in
  if extended_clauses <> [] then
    failwithf "Cannot import file since clauses have been extended for: %s"
      (String.concat ", " (clauses_to_predicates extended_clauses))

let install_decl stack decl =
  match decl with
  | CTheorem (name, tys, stmt, fin) ->
      if fin = Axiomatic then Setup.axioms := name :: !Setup.axioms ;
      if Frame.get_lemma stack name <> None then
        Output.msg_printf "Warning: overriding existing lemma named %S." name ;
      Frame.add_lemma ~log:false ~override:true stack name tys stmt fin
  | CDefine (flavor, typarams, idtys, clauses) ->
      Frame.Checks.check_noredef stack (List.map fst idtys) ;
      Checks.ensure_no_schm_clauses typarams clauses ;
      let mutual =
        List.fold_left (fun m (id, ty) -> Itab.add id ty m)
          Itab.empty idtys
      in
      let def = { flavor ; typarams ; mutual ; clauses } in
      Frame.Checks.check_def stack ~def () ;
      Frame.add_define ~log:false stack def
  | CInductiveType decl ->
      let stack =
        List.fold_left
          (fun fr (id, knd, _) -> Frame.add_kind ~log:false fr [id] knd)
          stack decl.tycons
      in
      let stack = Frame.add_inductive_types stack decl.ctors in
      let def = Prover.build_inductive_def stack decl in
      Frame.add_inductive ~log:false stack decl def
  | CKind (ids, knd) ->
      Frame.add_kind ~log:false stack ids knd
  | CType (ids, typarams, ty) ->
      Frame.add_type ~log:false stack ids typarams ty
  | CImport _ | CClose _ | CSuspend _ ->
      failwith "Unexpected declaration in compiled content"

let rec process_decls ~import ~repl ~modname stack decls =
  match decls with
  | [] -> stack
  | decl :: decls -> begin
      match decl with
      | CImport (impname, withs) ->
          let stack =
            import stack (Filepath.normalize ~wrt:modname impname) withs
          in
          process_decls ~import ~repl ~modname stack decls
      | CType (ids, typarams, (Ty (_, aty) as ty)) when aty = propaty -> begin
          let check_types id =
            let pred = Replacement.find repl id in
            Frame.Typing.tid_ensure_fully_inferred stack (pred.name, pred.ty) ;
            if not (eq_ty ty pred.ty) then
              failwithf "Expected type %s:%s, got %s:%s"
                id (ty_to_string ty)
                pred.name (ty_to_string pred.ty)
          in
          let (replaced, unreplaced) =
            List.partition (Replacement.mem repl) ids
          in
          List.iter check_types replaced ;
          let stack =
            match unreplaced with
            | [] -> stack
            | _ ->
                CType (unreplaced, typarams, ty)
                |> Replacement.compiled repl
                |> install_decl stack
          in
          let decls = List.map (Replacement.compiled repl) decls in
          process_decls ~import ~repl ~modname stack decls
        end
      | CClose ty_subords ->
          let sr = Frame.get_sr stack in
          List.iter
            (fun (ty, prev) ->
               let curr = Subordination.subordinates sr ty in
               match List.minus ~cmp:eq_aty curr prev with
               | [] -> ()
               | xs ->
                   failwithf
                     "Cannot close %s since it is now subordinate to %s"
                     (aty_to_string ty)
                     (String.concat ", " (List.map aty_to_string xs)))
            ty_subords ;
          let sr' = Prover.close_types stack (List.map fst ty_subords) in
          let stack = Frame.add_close ~log:false stack ty_subords sr' in
          process_decls ~import ~repl ~modname stack decls
      | CSuspend g ->
          let stack = Frame.add_guard ~log:false stack g in
          process_decls ~import ~repl ~modname stack decls
      | decl ->
          let stack = install_decl stack decl in
          process_decls ~import ~repl ~modname stack decls
    end

let rec import ~load ~wrt pos impfile withs stack =
  let filename = Filepath.normalize ~wrt impfile in
  if Frame.is_imported stack filename then begin
    if not !Setup.quiet then
      Output.msg_printf "Ignoring repeated import: %S." filename ;
    stack
  end else begin
    if not !Setup.quiet then
      Output.msg_printf "Importing: %S." filename ;
    Output.link_message ~pos ~url:(filename ^ ".html") ;
    import_load ~load stack filename withs
  end

and import_load ~load stack modname withs =
  let repl = Replacement.make stack withs in
  if Frame.is_imported stack modname then stack
  else begin
    let stack = Frame.mark_imported stack modname in
    let art = load ~modname in
    ensure_valid_import stack
      art.spec_sign art.spec_clauses art.predicates ;
    process_decls ~import:(import_load ~load)
      ~repl ~modname stack art.content
  end
