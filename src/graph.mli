(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

(* Functional implementation of directed graphs with reflexive and
transitivie closure *)

open Term

type t

val empty : t
val add_arc : t -> aty -> aty -> t
val arc_predecessor : aty * aty -> aty -> aty option
val is_path : t -> aty -> aty -> bool
val predecessors : t -> aty -> aty list
