(*
 * Author: Kaustuv Chaudhuri <kaustuv.chaudhuri@inria.fr>
 * Copyright (C) 2026  Inria (Institut National de Recherche
 *                            en Informatique et en Automatique)
 * See LICENSE for licensing details.
 *)

(* Artifact codecs, loading policy, and shared compiled-declaration
   installation for .thc and .thmodc files. *)

open Term
open Typing
open Types
open Extensions

module type SPEC = sig
  type t

  val file_kind : [`thm | `thmod]
  val suffix : string
  val compiled_suffix : string
  val compiling_key : modname:string -> string
  val extract : unit -> t
  val encode : t -> Obj.t list
  val decode : (unit -> Obj.t) -> t
end

module type CODEC = sig
  include SPEC

  val source_compile :
    process:('state -> ('state, 'err) Result.t) ->
    init:'state ->
    modname:string -> string

  val to_bytes : ?digest:string -> t -> string
  val write_compiled : (module Source.COMPILED) -> unit
  val read_header_and_body :
    what:string -> string -> string * string * t
  val load :
    process:('state -> ('state, 'err) Result.t) ->
    init:'state ->
    modname:string -> t
end

let marshal_bytes (values : Obj.t list) =
  let buf = Buffer.create 4096 in
  List.iter (fun v -> Buffer.add_string buf (Marshal.to_string v [])) values ;
  Buffer.contents buf

let marshal_reader (s : string) : unit -> 'a =
  let buf = Bytes.unsafe_of_string s in
  let pos = ref 0 in
  fun () ->
    let v = Marshal.from_string s !pos in
    pos := !pos + Marshal.total_size buf !pos ;
    v

let recompile ~path ~out_path ~thc_path =
  if not !Driver_setup.recurse then
    failwithf "Recursive invocation of Abella prevented (--non-recursive)" ;
  let cmd = Printf.sprintf " %S -o %S" path out_path in
  [%trace 1 "Running: abella%s" cmd] ;
  if Sys.command (Sys.executable_name ^ cmd) <> 0 then
    failwithf "Could not compile %S to %S (recursive Abella invocation \
               failed; see %S for output)" path thc_path out_path

module Make (Spec : SPEC) : CODEC with type t = Spec.t = struct
  include Spec

  let to_bytes ?digest art =
    let digest = Option.value digest ~default:Version.source_digest in
    marshal_bytes
      (Obj.repr digest :: Obj.repr Version.version :: Spec.encode art)

  let write_compiled (module Compiled : Source.COMPILED) =
    let art = Spec.extract () in
    Compiled.marshal Version.source_digest ;
    Compiled.marshal Version.version ;
    List.iter Compiled.marshal (Spec.encode art) ;
    Compiled.close ()

  let corrupt_artifact what e =
    let detail =
      match e with
      | Failure msg | Invalid_argument msg -> msg
      | _ -> Printexc.to_string e
    in
    failwithf "Corrupt compiled artifact %S: %s" what detail

  let read_header ~what bytes =
    try
      let read = marshal_reader bytes in
      let digest = (read () : string) in
      let version = (read () : string) in
      (digest, version, read)
    with
    | Failure _ | Invalid_argument _ as e -> corrupt_artifact what e

  let decode_body ~what read =
    try Spec.decode read
    with
    | Failure _ | Invalid_argument _ as e -> corrupt_artifact what e

  let read_header_and_body ~what bytes =
    let (digest, version, read) = read_header ~what bytes in
    let art = decode_body ~what read in
    (digest, version, art)

  let source_compile ~process ~init ~modname =
    let key = compiling_key ~modname in
    let path = modname ^ suffix in
    if List.mem key !Driver_setup.compiling then
      failwithf "Cyclic import of %S: %s"
        path (String.concat " -> "
                (List.rev (key :: !Driver_setup.compiling))) ;
    let saved_compiling = !Driver_setup.compiling in
    Driver_setup.with_saved begin fun () ->
      let outcome =
        try begin
          (match !Driver_setup.initial_snapshot with
           | Some snap -> State.reload snap
           | None -> State.reset ()) ;
          State.Undo.set_enabled false ;
          Driver_setup.mode := `batch ;
          Driver_setup.annotate := false ;
          Driver_setup.recurse := false ;
          Driver_setup.compiled := None ;
          Driver_setup.unfinished := [] ;
          Driver_setup.print_interactions := false ;
          Driver_setup.quiet := false ;
          Driver_setup.skip_to := None ;
          Driver_setup.stop_after_target := false ;
          Driver_setup.state_at := None ;
          Driver_setup.input := path ;
          Driver_setup.file_kind := file_kind ;
          let module Src = (val Source.read path) in
          Driver_setup.lexbuf := Src.lex true ;
          Driver_setup.compiling := key :: saved_compiling ;
          Output.collect_mode () ;
          ignore (Output.drain ()) ;
          Option.iter
            (fun f -> f (Source.canon key)) !Driver_setup.on_import ;
          let rec drive state : unit =
            match process state with
            | Ok state -> drive state
            | Error _ -> raise (Driver_setup.AbellaExit 1)
          in
          drive init ;
          Ok ()
        end with
        | Driver_setup.AbellaExit 0 -> Ok ()
        | Driver_setup.AbellaExit n ->
            Error (`Exit (n, Output.collected_messages ()))
        | e ->
            Error (`Exn (e, Output.collected_messages ()))
      in
      match outcome with
      | Ok () ->
          let art = extract () in
          let bytes = to_bytes art in
          ignore (Output.collected_messages ()) ;
          let artifact_path = modname ^ compiled_suffix in
          Source.add_virtual_thc artifact_path bytes ;
          if Source.virtual_exists artifact_path then
            Source.set_thc_trusted artifact_path true ;
          bytes
      | Error (`Exit (n, text)) ->
          failwithf "Could not compile imported module %S (exit %d)%s%s"
            modname n (if text = "" then "" else ": ") text
      | Error (`Exn (e, text)) ->
          let msg = match e with
            | Failure msg -> msg
            | _ -> sorry e
          in
          failwithf "Could not compile imported module %S: %s%s"
            modname msg (if text = "" then "" else "\n" ^ text)
    end

  let load ~process ~init ~modname =
    let compile_source ~modname = source_compile ~process ~init ~modname in
    let path = modname ^ Spec.suffix in
    let module Src = (val Source.read_compiled
        ~suffix:Spec.suffix ~compiled_suffix:Spec.compiled_suffix path) in
    let recursive_invoke () =
      recompile ~path:Src.path ~out_path:Src.out_path ~thc_path:Src.thc_path
    in
    let use_artifact = match !Driver_setup.import_mode with
      | `thc -> true
      | `source -> false
      | `auto -> Source.is_thc_trusted Src.thc_path
    in
    let what = modname ^ Spec.compiled_suffix in
    let decode bytes =
      let (_digest, _version, art) = read_header_and_body ~what bytes in
      art
    in
    if not use_artifact then
      decode (compile_source ~modname)
    else if !Driver_setup.import_mode = `auto
            && Src.is_stale
            && not (Source.virtual_exists Src.path)
            && not !Driver_setup.recurse then
      (* Local import with no usable .thc on disk and recursive
         subprocesses disabled (e.g., Emacs auto mode): compile the
         source in-process like batch mode does via a subprocess. *)
      decode (compile_source ~modname)
    else begin
      if Src.is_stale then begin
        if Source.virtual_exists Src.path then
          ignore (compile_source ~modname)
        else
          recursive_invoke ()
      end ;
      let bytes = Src.thc_contents () in
      let (digest, version, read) = read_header ~what bytes in
      let digest_ok =
        !Driver_setup.trust_compiled
        || digest = Version.source_digest
      in
      if version <> Version.version || not digest_ok then begin
        Output.msg_format
          ("@[<v2>Warning: The following %s file was compiled with a "
           ^^ "different version (%s) of Abella; recompiling@,%s@]")
          Spec.compiled_suffix version (modname ^ Spec.compiled_suffix) ;
        let bytes =
          if Source.virtual_exists Src.path then
            compile_source ~modname
          else if !Driver_setup.recurse
                  || !Driver_setup.import_mode <> `auto then begin
            recursive_invoke () ;
            Src.thc_contents ()
          end else
            compile_source ~modname
        in
        decode bytes
      end else
        decode_body ~what read
    end
end

let add_lemma ?(fin=Finished) name tys thm =
  match Prover.add_lemma ~fin name tys thm with
  | `replace ->
      Output.msg_printf "Warning: overriding existing lemma named %S." name
  | _ -> ()

let update_subordination_ty ty =
  sr := Subordination.update !sr ty

let update_subordination_metaterm mt =
  ignore @@
  Metaterm.map_on_tys (fun ty -> update_subordination_ty ty ; ty) mt

let install_compiled_decl
    ?strat_errors ?(subordinate=false) ?(bound_tyvars=[]) decl =
  match decl with
  | CTheorem (name, tys, stmt, fin) ->
      if subordinate then update_subordination_metaterm stmt ;
      if fin = Axiomatic then
        Driver_setup.axioms := name :: !Driver_setup.axioms ;
      add_lemma ~fin name tys stmt
  | CDefine (flavor, typarams, idtys, clauses) ->
      Checks.check_noredef (List.map fst idtys) ;
      if subordinate then begin
        List.iter (fun (_, ty) -> update_subordination_ty ty) idtys ;
        List.iter begin fun cl ->
          update_subordination_metaterm cl.head ;
          update_subordination_metaterm cl.body
        end clauses ;
        Checks.ensure_no_schm_clauses (typarams @ bound_tyvars) clauses
      end ;
      let idptys =
        List.map (fun (id, ty) -> (id, {vars = typarams ; ty})) idtys
      in
      sign := add_poly_consts ~how:`defined !sign idptys ;
      Prover.add_defs ?strat_errors typarams idtys flavor clauses
  | CKind (ids, knd) ->
      Prover.add_global_types ids knd
  | CType (ids, typarams, ty) ->
      Prover.add_global_consts ~typarams
        (List.map (fun id -> (id, ty)) ids)
  | CImport _
  | CClose _
  | CSuspend _ ->
      failwith "Unexpected declaration in compiled content"

(* Declared reasoning predicates: declared constants with target type prop.
   In particular, specification-level (o-valued) constants and defined
   constants (such as the pervasive [member]) are excluded. *)
let predicates (_ktable, ctable) =
  Itab.fold
    (fun id centry acc ->
       match centry with
       | {how = `declared ; pty = {ty = Ty (_, targty) ; _}}
         when targty = propaty ->
           id :: acc
       | _ -> acc)
    ctable []
