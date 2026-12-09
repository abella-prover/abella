(*
 * This file is part of Abella
 * Copyright (C) 2007-2026  Inria
 * See LICENSE for licensing details.
 *)

let () =
  Alcotest.run "Abella"
    [
      Test_unify.tests ;
      Test_term.tests ;
      Test_context.tests ;
      Test_graph.tests ;
      Test_subordination.tests ;
      Test_metaterm.tests ;
      Test_checks.tests ;
      Test_replacement.tests ;
      Test_typing.tests ;
      Test_parser.tests ;
      Test_depend.tests ;
      Test_frame.tests ;
      Test_thmod.tests ;
      Test_thm.tests ;
      Test_tactics.tests ;
      Test_prover.tests ;
      Test_web.tests ;
    ]
