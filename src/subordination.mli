(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Term

type sr

val empty : sr
val query : sr -> ty -> ty -> bool
val close : sr -> aty list -> sr
val update : sr -> ty -> sr
val ensure : sr -> ty -> unit
val subordinates : sr -> aty -> aty list
