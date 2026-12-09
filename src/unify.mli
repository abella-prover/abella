(*
 * This file is part of Abella
 * Copyright (C) 2006-2009  Nadathur, Linnell, Baelde, Ziegler, Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Term

type unify_failure =
  | OccursCheck
  | ConstClash of (term * term)
  | Generic
  | FailTrail of int * unify_failure

val explain_failure : unify_failure -> string

exception UnifyFailure of unify_failure

type unify_error =
  | NotLLambda
  | InstGenericTyvar of string * ty

val explain_error : unify_error -> string

exception UnifyError of unify_error

val right_unify : ?used:(id * term) list -> term -> term -> unit
val left_unify : ?used:(id * term) list -> term -> term -> unit

val unifyty : ty -> ty -> bool

val unifyty_compat : ty -> ty -> bool
val unifyty_list_compat : ty list -> ty list -> bool

val try_with_state : fail:'a -> (unit -> 'a) -> 'a

val try_right_unify : ?used:(id * term) list -> term -> term -> bool
val try_left_unify : ?used:(id * term) list -> term -> term -> bool

val try_left_unify_cpairs :
  used:(id * term) list -> term -> term -> (term * term) list option
val try_right_unify_cpairs : term -> term -> (term * term) list option

val left_flexible_heads :
  used:(id * term) list ->
  sr:Subordination.sr ->
  ((id*ty) list * term * term list) ->
  ((id*ty) list * term * term list) ->
    term list
