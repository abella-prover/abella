(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(* Dependency extraction tests for .thm and .thmod sources. *)

open Abella_lib
open Extensions
open Test_helper

let write_file path contents =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
      output_string ch contents)

let with_temp_dir f =
  let dir = Filename.temp_file "abella-depend-test" "" in
  Sys.remove dir ;
  Unix.mkdir dir 0o700 ;
  Fun.protect ~finally:(fun () ->
      Array.iter (fun name -> Sys.remove (Filename.concat dir name))
        (Sys.readdir dir) ;
      Unix.rmdir dir)
    (fun () -> f dir)

let slash = List.map Filepath.forward_slashes

let test_thm_dependencies () =
  with_temp_dir begin fun dir ->
    let base = Filename.concat dir "main" in
    write_file (base ^ ".thm") {|
Import "Lib".
Import Module "Box"[nat] with p := q.
Show Module "Shown".
|} ;
    let deps = Depend.file_dependencies `thm base in
    Alcotest.check (Alcotest.list Alcotest.string) "thm deps"
      (slash [Filename.concat dir "Lib"]) (slash deps.Depend.thms) ;
    Alcotest.check (Alcotest.list Alcotest.string) "thmod deps"
      (slash [Filename.concat dir "Box" ; Filename.concat dir "Shown"])
      (slash deps.Depend.thmods)
  end

let test_thmod_dependencies () =
  with_temp_dir begin fun dir ->
    let base = Filename.concat dir "Main" in
    write_file (base ^ ".thmod") {|
Module Main.
  Import Module "Box".
  Import Module Local.
End Main.
|} ;
    let deps = Depend.file_dependencies `thmod base in
    Alcotest.check (Alcotest.list Alcotest.string) "thm deps" []
      deps.Depend.thms ;
    Alcotest.check (Alcotest.list Alcotest.string) "thmod deps"
      (slash [Filename.concat dir "Box"]) (slash deps.Depend.thmods)
  end

let test_accumulated_spec_dependencies () =
  with_temp_dir begin fun dir ->
    let write name contents =
      write_file (Filename.concat dir name) contents
    in
    write "base.sig" {|
sig base.
kind tm type.
type c tm.
|} ;
    write "base.mod" "module base.\n" ;
    write "main.sig" {|
sig main.
accum_sig base.
type d tm -> o.
|} ;
    write "main.mod" {|
module main.
accumulate base.
d c.
|} ;
    write "main.thm" "Specification \"main\".\n" ;
    let deps =
      Depend.file_dependencies `thm (Filename.concat dir "main")
    in
    Alcotest.check (Alcotest.list Alcotest.string) "spec deps"
      (slash
         [ Filename.concat dir "main.sig" ;
           Filename.concat dir "base.sig" ;
           Filename.concat dir "main.mod" ;
           Filename.concat dir "base.mod" ])
      (slash deps.Depend.specs)
  end

let tests = suite "Depend" [
    test_case "thm dependencies" test_thm_dependencies ;
    test_case "thmod dependencies" test_thmod_dependencies ;
    test_case "accumulated spec dependencies"
      test_accumulated_spec_dependencies ;
  ]
