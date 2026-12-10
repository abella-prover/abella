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
   empty components are dropped and ".." is collapsed lexically --
   the same convention [Source.canon] uses for virtual files; like
   any lexical collapse this does not follow symlinks.  Case is
   folded only on Windows filesystems. *)
let canonical_key path =
  let path = forward_slashes path in
  let sep = if windows_fs then '/' else Filename.dir_sep.[0] in
  let fold_case s =
    if windows_fs then String.lowercase_ascii s else s
  in
  let rec collapse acc = function
    | [] -> List.rev acc
    | "" :: rest | "." :: rest -> collapse acc rest
    | ".." :: rest -> begin
        match acc with
        | [] -> collapse (".." :: acc) rest
        | ".." :: _ -> collapse (".." :: acc) rest
        | _ :: acc' -> collapse acc' rest
      end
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

(* Compare a declared module/signature name with a file basename.
   On Windows filesystems the two may differ only in case. *)
let name_eq a b =
  if windows_fs then
    String.equal (String.lowercase_ascii a) (String.lowercase_ascii b)
  else String.equal a b

let set_load_path ?wrt path =
  load_path :=
    match wrt with
    | None -> path
    | Some wrt -> normalize ~wrt path
