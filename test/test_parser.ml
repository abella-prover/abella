(*
 * This file is part of Abella
 * Copyright (C) 2007-2026  Inria
 * See LICENSE for licensing details.
 *)

open Test_helper
open Abella_lib
open Typing

let assert_uterm_pprint_equal s t =
  Alcotest.check Alcotest.string "strings differ" s (uterm_to_string t)

let assert_umetaterm_pprint_equal s t =
  Alcotest.check Alcotest.string "strings differ" s (umetaterm_to_string t)

let assert_pprint_equal_parse str =
  assert_umetaterm_pprint_equal str (parse_umetaterm str)

let parse_command str =
  Parser.command_start Lexer.token (Lexing.from_string str)

let assert_top_pprint expected str =
  Alcotest.check Alcotest.string "top command printing" expected
    (Types.top_command_to_string (parse_top_command str).el)

let assert_command_pprint expected str =
  Alcotest.check Alcotest.string "command printing" expected
    (Types.command_to_string (parse_command str).el)

let assert_rejected str =
  match parse_top_command str with
  | _ -> Alcotest.failf "%S unexpectedly parsed" str
  | exception _ -> ()

let assert_command_rejected str =
  match parse_command str with
  | _ -> Alcotest.failf "%S unexpectedly parsed" str
  | exception _ -> ()

let qid_string = Types.qualid_to_string

let source_string = function
  | Types.QuoteSource (filename, _) -> "file:" ^ filename
  | Types.NameSource name -> "name:" ^ name

let assert_module str name params =
  match (parse_top_command str).el with
  | Types.Module (actual_name, actual_params) ->
      Alcotest.check Alcotest.string "module name" name actual_name ;
      Alcotest.check (Alcotest.list Alcotest.string) "parameters"
        params actual_params
  | _ -> Alcotest.failf "%S is not a module" str

let assert_end str name =
  match (parse_top_command str).el with
  | Types.End actual_name ->
      Alcotest.check Alcotest.string "module name" name actual_name
  | _ -> Alcotest.failf "%S is not an end" str

let assert_import_module str alias source tyargs withs =
  match (parse_top_command str).el with
  | Types.ImportModule mi ->
      let actual_alias =
        match mi.alias with None -> "" | Some name -> name
      in
      Alcotest.check Alcotest.string "alias" alias actual_alias ;
      Alcotest.check Alcotest.string "source" source
        (source_string mi.source) ;
      Alcotest.check (Alcotest.list Alcotest.string) "type arguments"
        tyargs (List.map Term.ty_to_string mi.tyargs) ;
      Alcotest.check
        (Alcotest.list
           (Alcotest.pair Alcotest.string Alcotest.string))
        "with clauses" withs
        (List.map (fun (k, v) -> (qid_string k, qid_string v))
           mi.withs)
  | _ -> Alcotest.failf "%S is not an import module" str

let assert_inductive_type str tycon_names ctor_names =
  match (parse_top_command str).el with
  | Types.InductiveType (tys, ctors) ->
      Alcotest.check (Alcotest.list Alcotest.string) "tycons"
        tycon_names (List.map fst tys) ;
      Alcotest.check (Alcotest.list Alcotest.string) "ctors"
        ctor_names (List.map fst ctors)
  | _ -> Alcotest.failf "%S is not an inductive type declaration" str

let tests =
  suite "Parser" [
      test_case "Empty bodied clause"
        (fun () ->
           let str = "eval (abs R) (abs R)." in
             match parse_uclauses str with
               | [{ el = (None, t, []) ; _ }] ->
                   assert_uterm_pprint_equal "eval (abs R) (abs R)" t
               | _ -> Alcotest.fail "Pattern mismatch" ) ;

      test_case "Typical clause"
        (fun () ->
           let str = "eval (app M N) V :- eval M (abs R), eval (R N) V." in
             match parse_uclauses str with
               | [{ el = (None, head, [b1; b2]) ; _ }] ->
                   assert_uterm_pprint_equal "eval (app M N) V" head ;
                   assert_uterm_pprint_equal "eval M (abs R)" b1 ;
                   assert_uterm_pprint_equal "eval (R N) V" b2 ;
               | _ -> Alcotest.fail "Pattern mismatch" ) ;

      test_case "Infix cons"
        (fun () ->
           assert_pprint_equal_parse "{member A (A :: B :: L)}") ;

      test_case "Simple object statement"
        (fun () ->
           assert_pprint_equal_parse "{eval A B}") ;

      test_case "Compound object statement"
        (fun () ->
           assert_pprint_equal_parse "{eval (abs R) (abs R)}") ;

      test_case "Implication object statement"
        (fun () ->
           assert_pprint_equal_parse "{eval A B => typeof C D}") ;

      test_case "Lambda object statement"
        (fun () ->
           assert_pprint_equal_parse "{x1\\typeof x1 A}") ;

      test_case "Pi lambda object statement"
        (fun () ->
           assert_pprint_equal_parse "{pi x1\\typeof x1 A}") ;

      test_case "Pi lambda implies object statement"
        (fun () ->
           assert_pprint_equal_parse "{pi x1\\eval x1 A => typeof x1 B}") ;

      test_case "Lambda cons"
        (fun () ->
           assert_pprint_equal_parse "x1\\a :: b") ;

      test_case "Cons equality"
        (fun () ->
           assert_pprint_equal_parse "a :: b = a :: b") ;

      test_case "Smaller restriction"
        (fun () ->
           assert_pprint_equal_parse "{A}*") ;

      test_case "CoSmaller restriction"
        (fun () ->
           assert_pprint_equal_parse "foo +") ;

      test_case "CoEqual restriction"
        (fun () ->
           assert_pprint_equal_parse "foo #") ;

      test_case "Equal restriction"
        (fun () ->
           assert_pprint_equal_parse "{A}@") ;

      test_case "Second smaller restriction"
        (fun () ->
           assert_pprint_equal_parse "{A}**") ;

      test_case "Smaller restriction on predicate"
        (fun () ->
           assert_pprint_equal_parse "pred A B *") ;

      test_case "Implies statement"
        (fun () ->
           assert_pprint_equal_parse "{A} -> {B}") ;

      test_case "OR statement"
        (fun () ->
           assert_pprint_equal_parse "{A} \\/ {B}") ;

      test_case "AND statement"
        (fun () ->
           assert_pprint_equal_parse "{A} /\\ {B}") ;

      test_case "AND within OR"
        (fun () ->
           assert_pprint_equal_parse "{A} \\/ {B} /\\ {C}") ;

      test_case "OR statement on right side of arrow"
        (fun () ->
           assert_pprint_equal_parse "{A} -> {B} \\/ {C}") ;

      test_case "OR statement on left side of arrow"
        (fun () ->
           assert_pprint_equal_parse "{A} \\/ {B} -> {C}") ;

      test_case "Multiple OR statement"
        (fun () ->
           assert_pprint_equal_parse "{A} \\/ {B} \\/ {C}") ;

      test_case "Multiple OR statement (right assoc)"
        (fun () ->
           assert_pprint_equal_parse "{A} \\/ ({B} \\/ {C})") ;

      test_case "Arrow underneath OR"
        (fun () ->
           assert_pprint_equal_parse "{A} \\/ ({B} -> {C})") ;

      test_case "Forall"
        (fun () ->
           assert_pprint_equal_parse "forall A B, {C}") ;

      test_case "Exists"
        (fun () ->
           assert_pprint_equal_parse "exists A B, {C}") ;

      test_case "Exists on left of OR"
        (fun () ->
           assert_pprint_equal_parse "(exists A, {B}) \\/ {C}") ;

      test_case "OR underneath exists"
        (fun () ->
           assert_pprint_equal_parse "exists A, {B} \\/ {C}") ;

      test_case "Variable in context"
        (fun () ->
           assert_pprint_equal_parse "{L |- A}") ;

      test_case "Simple predicate"
        (fun () ->
           assert_pprint_equal_parse "head A B") ;

      test_case "Complex predicate"
        (fun () ->
           assert_pprint_equal_parse "head (hyp A) (conc B)") ;

      test_case "Module without parameters"
        (fun () ->
           assert_module "Module Foo." "Foo" []) ;

      test_case "Module with one parameter"
        (fun () ->
           assert_module "Module Box[T]." "Box" ["T"]) ;

      test_case "Module with several parameters"
        (fun () ->
           assert_module "Module Box[T, U]." "Box" ["T"; "U"]) ;

      test_case "End"
        (fun () ->
           assert_end "End Foo." "Foo") ;

      test_case "Empty module parameter list is rejected"
        (fun () ->
           assert_rejected "Module Foo[].") ;

      test_case "Lowercase module parameter is rejected"
        (fun () ->
           assert_rejected "Module Foo[a].") ;

      test_case "Duplicate module parameters are rejected"
        (fun () ->
           assert_rejected "Module Foo[T, T].") ;

      test_case "Import module quoted without arguments"
        (fun () ->
           assert_import_module "Import Module \"Foo\"."
             "" "file:Foo" [] []) ;

      test_case "Import module quoted with arguments"
        (fun () ->
           assert_import_module "Import Module \"Foo\"[nat]."
             "" "file:Foo" ["nat"] []) ;

      test_case "Import module quoted with several arguments"
        (fun () ->
           assert_import_module "Import Module \"lib/Foo\"[nat, list nat]."
             "" "file:lib/Foo" ["nat" ; "list nat"] []) ;

      test_case "Import module unquoted"
        (fun () ->
           assert_import_module "Import Module Foo."
             "" "name:Foo" [] []) ;

      test_case "Import module with quoted alias and arguments"
        (fun () ->
           assert_import_module "Import Module L = \"Foo\"[nat]."
             "L" "file:Foo" ["nat"] []) ;

      test_case "Import module with unquoted alias and arguments"
        (fun () ->
           assert_import_module "Import Module L = Foo[nat, bool]."
             "L" "name:Foo" ["nat" ; "bool"] []) ;

      test_case "Import module with simple with clause"
        (fun () ->
           assert_import_module "Import Module Foo with p := q."
             "" "name:Foo" [] [("p", "q")]) ;

      test_case "Import module with qualified with clause"
        (fun () ->
           assert_import_module
             "Import Module Baz = Foo[nat] with Bar.p := Baz.q, ax := thm."
             "Baz" "name:Foo" ["nat"]
             [("Bar.p", "Baz.q") ; ("ax", "thm")]) ;

      test_case "Empty import argument list is rejected"
        (fun () ->
           assert_rejected "Import Module \"Foo\"[].") ;

      test_case "Empty with clause is rejected"
        (fun () ->
           assert_rejected "Import Module Foo with.") ;

      test_case "Dotted import target is rejected"
        (fun () ->
           assert_rejected "Import Module Foo.Bar.") ;

      test_case "Alias brackets on the left are rejected"
        (fun () ->
           assert_rejected "Import Module Baz[nat] = Foo.") ;

      test_case "Module printing"
        (fun () ->
           assert_top_pprint "Module Box[T, U]" "Module Box[T, U].") ;

      test_case "End printing"
        (fun () ->
           assert_top_pprint "End Box" "End Box.") ;

      test_case "Import module printing"
        (fun () ->
           assert_top_pprint
             "Import Module Baz = \"lib/Foo\"[nat, list nat] with p := q"
             "Import Module Baz = \"lib/Foo\"[nat, list nat] with p := q.") ;

      test_case "Qualified term name"
        (fun () ->
           assert_uterm_pprint_equal "Foo.x" (parse_uterm "Foo.x")) ;

      test_case "Dotted qualified term name"
        (fun () ->
           assert_uterm_pprint_equal "Foo.Bar.x"
             (parse_uterm "Foo.Bar.x")) ;

      test_case "Annotated qualified term name"
        (fun () ->
           match parse_uterm "(Foo.x : i)" with
           | UCon (_, "Foo.x", Some ty) ->
               Alcotest.check Alcotest.string "annotated type"
                 "i" (Term.ty_to_string ty)
           | _ -> Alcotest.fail "Not an annotated constant") ;

      test_case "Qualified type name"
        (fun () ->
           match (parse_top_command "Type c Foo.u.").el with
           | Types.Type (ids, ty) ->
               Alcotest.check (Alcotest.list Alcotest.string)
                 "declared names" ["c"] ids ;
               Alcotest.check Alcotest.string "declared type"
                 "Foo.u" (Term.ty_to_string ty)
           | _ -> Alcotest.fail "Not a Type command") ;

      test_case "Qualified type constructor argument"
        (fun () ->
           match (parse_top_command "Type c list Foo.u.").el with
           | Types.Type (_, ty) ->
               Alcotest.check Alcotest.string "declared type"
                 "list Foo.u" (Term.ty_to_string ty)
           | _ -> Alcotest.fail "Not a Type command") ;

      test_case "Qualified name in unfold"
        (fun () ->
           assert_command_pprint "unfold Foo.thm"
             "unfold Foo.thm.") ;

      test_case "Qualified name in apply"
        (fun () ->
           assert_command_pprint "apply Foo.thm"
             "apply Foo.thm.") ;

      test_case "Qualified name in Show"
        (fun () ->
           assert_top_pprint "Show Foo.x" "Show Foo.x.") ;

      test_case "Show Module file"
        (fun () ->
           assert_top_pprint "Show Module \"List\""
             "Show Module \"List\".") ;

      test_case "Show Module name"
        (fun () ->
           assert_top_pprint "Show Module Foo"
             "Show Module Foo.") ;

      test_case "Show Module in proof"
        (fun () ->
           assert_command_pprint "Show Module Foo"
             "Show Module Foo.") ;

      test_case "Qualified name in Split"
        (fun () ->
           assert_top_pprint "Split Foo.thm" "Split Foo.thm.") ;

      test_case "Qualified names are single lexical tokens"
        (fun () ->
           let lexbuf = Lexing.from_string "Foo.Bar.x" in
           match Lexer.token lexbuf with
           | Parser.QUALID ["Foo" ; "Bar" ; "x"] -> ()
           | _ -> Alcotest.fail "Expected one qualified token") ;

      test_case "A dot before a keyword is part of a qualified name"
        (fun () ->
           let lexbuf = Lexing.from_string "P.Theorem" in
           match Lexer.token lexbuf with
           | Parser.QUALID ["P" ; "Theorem"] -> ()
           | _ -> Alcotest.fail "Expected one qualified token") ;

      test_case "A command terminator is not part of a qualified name"
        (fun () ->
           let lexbuf = Lexing.from_string "Foo . x" in
           let rec tokens acc =
             match Lexer.token lexbuf with
             | Parser.EOF -> List.rev acc
             | token -> tokens (token :: acc)
           in
           match tokens [] with
           | [Parser.STRINGID "Foo" ; Parser.DOT ;
              Parser.STRINGID "x"] -> ()
           | _ -> Alcotest.fail "Expected three tokens") ;

      test_case "Old single-name hint"
        (fun () ->
           assert_command_pprint "H : case H1" "H : case H1.") ;

      test_case "Single hspec alternative"
        (fun () ->
           assert_command_pprint "!U H : case H1" "!U H : case H1.";
           assert_command_pprint "H* : case H1" "H* : case H1.") ;

      test_case "Multiple hspec alternatives"
        (fun () ->
           assert_command_pprint
             "[!U !V H1 | !U H1 H2] : case H1"
             "[ !U !V H1 | !U H1 H2 ] : case H1.") ;

      test_case "Don't-care hspec hints"
        (fun () ->
           assert_command_pprint
             "!U !_ H _ : case H1"
             "[ !U !_ H _ ] : case H1.") ;

      test_case "Empty hint alt in brackets"
        (fun () ->
           assert_command_pprint "[ | H] : case H1"
             "[ | H ] : case H1.") ;

      test_case "Intros with no hints"
        (fun () ->
           assert_command_pprint "intros" "intros.") ;

      test_case "Intros with hypothesis hints"
        (fun () ->
           assert_command_pprint "intros H1 H2" "intros H1 H2.") ;

      test_case "Intros with repeating hypothesis hint"
        (fun () ->
           assert_command_pprint "intros H*" "intros H*.";
           assert_command_pprint "intros H1 H2*" "intros H1 H2*.";
           assert_command_pprint "intros H*" "intros H *.") ;

      test_case "Intros with variable hints"
        (fun () ->
           assert_command_pprint "intros !X H" "intros !X H.") ;

      test_case "Intros with don't-care hints"
        (fun () ->
           assert_command_pprint "intros !_ _ H" "intros !_ _ H.") ;

      test_case "Intros with a nominal variable hint"
        (fun () ->
           assert_command_pprint "intros !n34 H" "intros !n34 H.") ;

      test_case "Coinduction with a hint"
        (fun () ->
           assert_command_pprint "CH : coinduction" "CH : coinduction.") ;

      test_case "Subgoal bullets"
        (fun () ->
           assert_command_pprint "-" "-" ;
           assert_command_pprint "+" "+" ;
           assert_command_pprint "*" "*" ;
           assert_command_pprint "--" "--" ;
           assert_command_pprint "+++" "+++" ;
           assert_command_pprint "**" "**") ;

      test_case "Sequential commands with bullets"
        (fun () ->
           let lb = Lexing.from_string "- search. ++ split." in
           let next () =
             Types.command_to_string
               (Parser.command_start Lexer.token lb).el
           in
           let c1 = next () in
           let c2 = next () in
           let c3 = next () in
           let c4 = next () in
           Alcotest.check (Alcotest.list Alcotest.string) "command sequence"
             ["-" ; "search" ; "++" ; "split"]
             [c1 ; c2 ; c3 ; c4]) ;

      test_case "Multi-character size restrictions"
        (fun () ->
           assert_pprint_equal_parse "{foo X}** -> bar ++") ;

      test_case "Try tactical"
        (fun () ->
           assert_command_pprint "try search" "try search." ;
           assert_command_pprint
             "try !X H : case H10" "try [!X H] : case H10.") ;

      test_case "Semicolon tactical and grouping"
        (fun () ->
           assert_command_pprint "split ; search" "split ; search." ;
           assert_command_pprint
             "split ; intros ; search" "split ; intros ; search." ;
           assert_command_pprint
             "(split ; intros) ; search" "(split ; intros) ; search." ;
           assert_command_pprint
             "split ; try (intros ; search)"
             "(split ; try (intros ; search))." ;
           assert_command_pprint
             "try (split ; search) ; left"
             "try (split ; search) ; left.") ;

      test_case "Repeat tactical"
        (fun () ->
           assert_command_pprint "repeat split" "repeat split." ;
           assert_command_pprint "repeat 3 split" "repeat 3 split." ;
           assert_command_pprint
             "repeat (split ; try search)"
             "repeat (split ; try search)." ;
           assert_command_pprint
             "repeat 2 (split ; try search) ; left"
             "repeat 2 (split ; try search) ; left.") ;

      test_case "Or tactical"
        (fun () ->
           assert_command_pprint "search || skip" "search || skip." ;
           assert_command_pprint
             "search || skip || left" "search || skip || left." ;
           assert_command_pprint
             "(search ; skip) || left" "(search ; skip) || left." ;
           assert_command_pprint
             "(search || skip) || left" "(search || skip) || left." ;
           assert_command_pprint
             "split ; search || skip" "split ; search || skip." ;
           assert_command_pprint
             "try search || skip" "try search || skip." ;
           assert_command_pprint
             "try search || skip" "try (search || skip)." ;
           assert_command_pprint
             "(try search) || skip" "(try search) || skip." ;
           assert_command_pprint
             "repeat search || skip" "repeat (search || skip)." ;
           assert_command_pprint
             "(repeat search) || skip" "(repeat search) || skip." ;
           assert_command_pprint
             "repeat 2 search || skip ; left"
             "repeat 2 (search || skip) ; left.") ;

      test_case "Try and repeat remain valid identifiers"
        (fun () ->
           assert_pprint_equal_parse "try repeat -> repeat try" ;
           assert_top_pprint "Type try o" "Type try o." ;
           assert_top_pprint "Type repeat o -> o" "Type repeat o -> o." ;
           assert_command_pprint
             "apply H with try = repeat" "apply H with try = repeat.") ;

      test_case "Induction and coinduction rejected in tacticals"
        (fun () ->
           assert_command_rejected "try induction on 1." ;
           assert_command_rejected "try coinduction." ;
           assert_command_rejected "induction on 1 ; intros." ;
           assert_command_rejected "intros ; coinduction." ;
           assert_command_rejected "search || induction on 1." ;
           assert_command_rejected "coinduction || search." ;
           assert_command_rejected "search || intros || coinduction." ;
           assert_command_rejected "repeat induction on 1." ;
           assert_command_rejected "(coinduction).") ;

      test_case "Inductive type declarations"
        (fun () ->
           assert_inductive_type
             "Inductive Type nat : type by ; z : nat ; s : nat -> nat."
             ["nat"] ["z"; "s"] ;
           assert_inductive_type
             "Inductive Type lst : type -> type by ; lnil : lst A ; cons : A -> lst A -> lst A."
             ["lst"] ["lnil"; "cons"] ;
           assert_inductive_type
             "Inductive Type even : type, odd : type by ; z : even ; so : odd -> even ; se : even -> odd."
             ["even"; "odd"] ["z"; "so"; "se"] ;
           assert_inductive_type
             "Inductive Type void : type by."
             ["void"] []) ;

      test_case "Induction on ident"
        (fun () ->
           assert_command_pprint "induction on x" "induction on x." ;
           assert_command_pprint "IH : induction on x" "IH : induction on x." ;
           assert_command_pprint "induction on x x" "induction on x x." ;
           assert_command_pprint "induction on 1 x" "induction on 1 x." ;
           assert_command_rejected "induction on .") ;

      test_case "Subgoal naming hints (hspec =>)"
        (fun () ->
           assert_command_pprint "Hhyp1 =>" "Hhyp1 =>" ;
           assert_command_pprint "!X H1 H2 =>" "!X H1 H2 =>" ;
           assert_command_pprint "HhypAnd HseqAnd =>" "[ HhypAnd HseqAnd ] =>" ;
           assert_command_pprint "!X !_ H1 _ =>" "[ !X !_ H1 _ ] =>" ;
           assert_command_pprint "H* =>" "H* =>" ;
           assert_command_pprint "[] =>" "[ ] =>") ;

      test_case "Invalid subgoal naming hints rejected"
        (fun () ->
           assert_command_rejected "[ H1 | H2 ] =>" ;
           assert_command_rejected Reserved.imp ;
           assert_command_rejected "try (H => search)." ;
           let lb = Lexing.from_string "H => ; search." in
           ignore (Parser.command_start Lexer.token lb) ;
           match Parser.command_start Lexer.token lb with
           | _ -> Alcotest.fail "expected trailing '; search.' to be rejected"
           | exception _ -> ()) ;

      test_case "Rewrite command forms"
        (fun () ->
           assert_command_pprint "rewrite H1" "rewrite H1." ;
           assert_command_pprint "rewrite H1" "rewrite -> H1." ;
           assert_command_pprint "rewrite <- *H1" "rewrite <- *H1." ;
           assert_command_pprint "rewrite H1 @ 1 3" "rewrite H1 @ 1 3." ;
           assert_command_pprint "rewrite H1 @ 2" "rewrite H1 @2." ;
           assert_command_pprint "rewrite H1 (H2)" "rewrite H1 (H2)." ;
           assert_command_pprint "rewrite H1 (H2 H3)" "rewrite H1 (H2 H3)." ;
           assert_command_pprint "rewrite H1 (all)" "rewrite H1 (all)." ;
           assert_command_pprint "H3 : rewrite <- H1 @ 2 (H2)"
             "H3 : rewrite <- H1 @ 2 (H2)." ;
           assert_command_pprint "try rewrite H1" "try rewrite H1." ;
           assert_command_pprint "repeat rewrite H1" "repeat rewrite H1." ;
           assert_command_pprint "rewrite H1 (H2) ; search"
             "(rewrite H1 (H2) ; search)." ;
           assert_command_pprint "rewrite H1 ; search"
             "rewrite H1 ; search.") ;

      test_case "Rewrite remains valid id; in and at remain hyp names"
        (fun () ->
           assert_pprint_equal_parse "rewrite in at -> at in rewrite" ;
           assert_top_pprint "Type in o -> o -> o" "Type in o -> o -> o." ;
           assert_top_pprint "Type at o" "Type at o." ;
           assert_command_pprint "apply H with in = at"
             "apply H with in = at." ;
           assert_command_pprint "apply H with rewrite = in"
             "apply H with rewrite = in." ;
           assert_command_pprint "rewrite in (at)" "rewrite in (at).") ;

      test_case "Single theorem is a singleton TheoremBlock"
        (fun () ->
           match (parse_top_command "Theorem t : true.").el with
           | Types.TheoremBlock [("t", [], _)] -> ()
           | _ -> Alcotest.fail "Expected a singleton TheoremBlock") ;

      test_case "Theorem block parses multiple declarations"
        (fun () ->
           match
             (parse_top_command
                "Theorem first : true, second : false.").el
           with
           | Types.TheoremBlock [(n1, [], _); (n2, [], _)] ->
               Alcotest.check (Alcotest.list Alcotest.string)
                 "declaration names" ["first"; "second"] [n1; n2]
           | _ -> Alcotest.fail "Expected a TheoremBlock") ;

      test_case "Theorem block parses typarams and binder commas"
        (fun () ->
           let str =
             "Theorem\n\
              \  first[A] : forall X, p X -> q X,\n\
              \  second[A] : forall X, q X -> p X."
           in
           match (parse_top_command str).el with
           | Types.TheoremBlock
               [(n1, ty1, UBinding (Metaterm.Forall, _, _));
                (n2, ty2, UBinding (Metaterm.Forall, _, _))] ->
               Alcotest.check (Alcotest.list Alcotest.string)
                 "first name" ["first"] [n1] ;
               Alcotest.check (Alcotest.list Alcotest.string)
                 "second name" ["second"] [n2] ;
               Alcotest.check (Alcotest.list Alcotest.string)
                 "first typarams" ["A"] ty1 ;
               Alcotest.check (Alcotest.list Alcotest.string)
                 "second typarams" ["A"] ty2
           | _ -> Alcotest.fail "Expected a TheoremBlock with binders") ;

      test_case "Theorem block printing"
        (fun () ->
           assert_top_pprint
             "Theorem first [A] : \ntrue,\nsecond [A] : \nfalse"
             "Theorem first[A] : true, second[A] : false.") ;

      test_case "Theorem block rejects trailing separator"
        (fun () ->
           assert_rejected "Theorem first : true, second : false, .") ;

      test_case "itype kinds and !A type variables"
        (fun () ->
           assert_top_pprint "Kind foo IType" "Kind foo itype." ;
           assert_top_pprint "Kind pair IType -> Type -> IType"
             "Kind pair itype -> type -> itype." ;
           assert_inductive_type
             "Inductive Type nat : itype by ; z : nat ; s : nat -> nat."
             ["nat"] ["z"; "s"] ;
           assert_inductive_type
             "Inductive Type lst : itype -> itype by ; lnil : lst !A ; cons : !A -> lst !A -> lst !A."
             ["lst"] ["lnil"; "cons"] ;
           assert_top_pprint
             "Theorem t [!A,B] : \nforall x y, x = x"
             "Theorem t[!A, B] : forall (x : !A) (y : B), x = x." ;
           assert_top_pprint
             "Define d : (list !A) -> prop by \nd nil"
             "Define d : list !A -> prop by ; d nil." ;
           assert_module "Module M[!A, B]." "M" ["!A"; "B"] ;
           assert_command_pprint "apply t[!A,nat]" "apply t[!A, nat]." ;
           assert_rejected "Theorem t[!a] : true." ;
           assert_rejected "Type f !a -> !a." ;
           assert_rejected "Module M[A, !A].") ;

    ]
