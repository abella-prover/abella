(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(* Cross-platform tests: these run on every OS (including Windows),
   unlike the main suite gated to Unix in test/dune.  Windows-only
   branches are exercised by setting `Filepath.set_case_insensitive`
   explicitly instead of relying on the host runtime. *)

open Abella_lib

let test_split () =
  let check = Alcotest.(check (list string)) in
  check "absolute path components" ["a" ; "b.thm"]
    (Extensions.Filename.split "/a/b.thm") ;
  check "parent components" [".." ; "a.thm"]
    (Extensions.Filename.split "../a.thm") ;
  check "root alone" ["."] (Extensions.Filename.split "/")

let test_canonical_key_case () =
  let saved = Filepath.is_case_insensitive () in
  Fun.protect ~finally:(fun () -> Filepath.set_case_insensitive saved)
  begin fun () ->
    Filepath.set_case_insensitive false ;
    Alcotest.(check string) "case-sensitive distinct"
      "a/Foo.thm" (Filepath.canonical_key "a/Foo.thm") ;
    Alcotest.(check bool) "case-sensitive name_eq false" false
      (Filepath.name_eq "List" "list") ;
    Filepath.set_case_insensitive true ;
    Alcotest.(check string) "case-insensitive folds"
      "a/foo.thm" (Filepath.canonical_key "a/Foo.thm") ;
    Alcotest.(check bool) "case-insensitive name_eq true" true
      (Filepath.name_eq "List" "list") ;
    (* `..` is preserved lexically so symlink-distinct paths do not
       alias; existing files resolve via realpath. *)
    Alcotest.(check string) "dotdot preserved"
      "a/x/../b.thm" (Filepath.canonical_key "a/x/../b.thm")
  end

let test_normalize_newlines () =
  let check = Alcotest.(check string) in
  check "crlf" "a\nb\n" (Extensions.normalize_newlines "a\r\nb\r\n") ;
  check "cr" "a\nb\n" (Extensions.normalize_newlines "a\rb\r") ;
  check "lf" "a\nb\n" (Extensions.normalize_newlines "a\nb\n")

let test_mcp_normalize () =
  let check = Alcotest.(check string) in
  check "mcp crlf" "a\nb\n"
    (Mcp_worker.normalize_newlines "a\r\nb\r\n")

let () =
  Alcotest.run "filepath" [
    "split", [Alcotest.test_case "components" `Quick test_split] ;
    "canonical_key",
    [Alcotest.test_case "case folding and dotdot" `Quick
       test_canonical_key_case] ;
    "newlines",
    [Alcotest.test_case "normalize_newlines" `Quick test_normalize_newlines ;
     Alcotest.test_case "mcp normalize" `Quick test_mcp_normalize] ;
  ]
