(*
 * This file is part of Abella
 * Copyright (C) 2023-2026  Inria
 * See LICENSE for licensing details.
 *)

open! Extensions

let load_path = State.rref ""

(* On Windows filesystems (Win32 and Cygwin) both separators are
   accepted and names compare case-insensitively. *)
let windows_fs = Sys.win32 || Sys.cygwin

(* Case folding is host-gated by default but can be forced on (for
   example by the browser worker, which serves Windows-authored
   projects on any host).  The virtual filesystem already falls back
   to a case-insensitive lookup on every host, so the prover caches
   must fold the same way or `Specification "mods/list"` resolving to
   `Mods/List.sig` would pass lookup yet fail the `sig` name check. *)
let case_insensitive = ref windows_fs

let set_case_insensitive b = case_insensitive := b

let is_case_insensitive () = !case_insensitive

let forward_slashes path =
  if windows_fs then
    String.map (fun c -> if c = '\\' then '/' else c) path
  else path

let normalize ~wrt fn =
  let fn =
    if Filename.is_relative fn then
      Filename.concat (Filename.dirname wrt) fn
    else if Filename.is_implicit fn then
      Filename.concat !load_path fn
    else fn
  in
  (* Keep derived paths in the native separator so that strings
     built from CLI arguments and from source-local imports
     compare equal downstream. *)
  if windows_fs then
    String.map (fun c -> if c = '/' then Filename.dir_sep.[0] else c) fn
  else fn

(* Identity key for filesystem paths: two spellings of the same
   file must produce the same key.  Separators are folded on
   Windows filesystems (where '\' is a separator); elsewhere '\'
   is an ordinary filename character and is preserved.  "." and
   empty components are dropped.  ".." is preserved lexically:
   collapsing it would merge symlink-distinct paths (`a/link/../b`
   vs `a/b` when `link` is a symlink).  Existing local files are
   first resolved with `Unix.realpath` so differently-spelled
   references to one file share a key; the lexical fallback (also
   used for virtual files, which have no symlinks) keeps ".."
   components.  Case is folded when case-insensitive mode is on;
   the folding is ASCII-only, so non-ASCII names differing only in
   case stay distinct, erring toward duplicate cache entries rather
   than wrongly aliasing two files. *)
let canonical_key path =
  let lexical_key path =
    let path = forward_slashes path in
    let sep = if windows_fs then '/' else Filename.dir_sep.[0] in
    let fold_case s =
      if !case_insensitive then String.lowercase_ascii s else s
    in
    let rec collapse acc = function
      | [] -> List.rev acc
      | "" :: rest | "." :: rest -> collapse acc rest
      | ".." :: rest -> collapse (".." :: acc) rest
      | x :: rest -> collapse (x :: acc) rest
    in
    let rooted =
      if windows_fs && String.starts_with ~prefix:"//" path then "//"
      else if String.starts_with ~prefix:(String.make 1 sep) path then "/"
      else ""
    in
    let parts = String.split_on_char sep path in
    let parts = collapse [] parts in
    fold_case (rooted ^ String.concat "/" parts)
  in
  match (try Some (Unix.realpath path) with _ -> None) with
  | None -> lexical_key path
  | Some real ->
      let key = forward_slashes real in
      let sep = if windows_fs then '/' else Filename.dir_sep.[0] in
      let parts = String.split_on_char sep key in
      let parts = List.filter (fun p -> p <> "" && p <> ".") parts in
      let rooted =
        if String.starts_with ~prefix:"/" key then "/"
        else if windows_fs && String.starts_with ~prefix:"//" key then "//"
        else ""
      in
      let key = rooted ^ String.concat "/" parts in
      if !case_insensitive then String.lowercase_ascii key else key

(* Compare a declared module/signature name with a file basename.
   Case-insensitive when case-insensitive mode is on, matching the
   unconditional virtual-filesystem fallback. *)
let name_eq a b =
  if !case_insensitive then
    String.equal (String.lowercase_ascii a) (String.lowercase_ascii b)
  else String.equal a b

let set_load_path ?wrt path =
  load_path :=
    match wrt with
    | None -> path
    | Some wrt -> normalize ~wrt path
