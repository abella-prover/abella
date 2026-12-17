(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Immutable context frame stack for top-level commands and modules. *)

open Term
open Typing
open Metaterm
open Types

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

(** {1 Initial frames} *)

val initial : stack
val pervasive_sign : Typing.sign
val sign_to_tys : Typing.sign -> ty list

(** {1 Lookups} *)

val get_kind : stack -> id -> knd option
val get_const : stack -> id -> centry option
val get_def : stack -> id -> def option
val get_inductive : stack -> id -> inductive_decl option
val get_lemma : stack -> id -> (string list * metaterm * fin) option
val get_guards : stack -> id -> guard list
val get_template : stack -> id -> template option
val get_sr : stack -> Subordination.sr
val get_clauses : stack -> clause list
val get_clause : stack -> id -> (string list * term) option
val is_defined : stack -> id -> bool

val all_params : stack -> string list
val all_template_names : stack -> string list
val has_alias : stack -> string -> bool
val add_alias : stack -> string -> stack
val mark_imported_decls : stack -> id list -> stack
val in_module : stack -> bool
val current_name : stack -> string option
val current_params : stack -> string list
val current_frame : stack -> stack
val root_frame : stack -> frame
val depth : stack -> int
val get_spec : stack -> spec_state option
val sign_of_stack : stack -> Typing.sign
val all_lemmas : stack -> (id * lemma_entry) list

(** {1 Frame stack operations} *)

val push_module : stack -> string -> string list -> stack
val pop_module : stack -> string -> template * stack

val add_kind : ?log:bool -> stack -> id list -> knd -> stack
val add_type : ?log:bool -> stack -> id list -> string list -> ty -> stack
val add_define : ?log:bool -> ?override:bool -> stack -> def -> stack
val add_inductive_types : ?log:bool -> stack -> (id * ty) list -> stack
val add_inductive : ?log:bool -> stack -> inductive_decl -> def -> stack
val collect_retroactive_inductive :
  stack -> id list -> (id * knd) list * (id * ty) list
val add_retroactive_inductive :
  stack -> inductive_decl -> def -> stack
val split_ctor_type : id -> ty -> ty list * ty * id * ty list
val build_inductive_def : stack -> inductive_decl -> def
val add_lemma :
  ?log:bool -> ?override:bool -> stack -> id -> string list -> metaterm -> fin -> stack
val check_lemma_name : ?override:bool -> stack -> string -> id -> unit
val add_guard : ?log:bool -> stack -> guard -> stack
val add_close : ?log:bool -> stack -> (aty * aty list) list -> Subordination.sr -> stack
val add_import : stack -> string -> (id * id) list -> stack
val set_spec : stack -> Subordination.sr -> spec_state -> stack
val finalize_spec : stack -> stack
val is_imported : stack -> string -> bool
val mark_imported : stack -> string -> stack
val set_completed_thmod : stack -> template -> stack
val get_completed_thmod : stack -> template option
val update_sr : stack -> Subordination.sr -> stack

(** {1 Template extraction & declaration reconstruction} *)

val to_template : frame -> template
val reconstruct_decls : template -> compiled list
val reconstruct_frame_decls : frame -> compiled list

(** {1 Shared functor instances over [stack]} *)

module Env : sig
  type t = stack
  val get_kind : t -> id -> knd option
  val get_const : t -> id -> centry option
  val get_sr : t -> Subordination.sr
  val is_defined : t -> id -> bool
end

module Typing : module type of Typing.Make (Env)
module Checks : module type of Checks.Make (Env)
