(*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

open Abella_lib
open Alcotest

module J = Yojson.Safe

let get_field key = function
  | `Assoc fields -> List.assoc_opt key fields
  | _ -> None

let get_string key json =
  match get_field key json with
  | Some (`String s) -> s
  | _ -> failf "Expected string field %s" key

let get_int key json =
  match get_field key json with
  | Some (`Int n) -> n
  | _ -> failf "Expected int field %s" key

let init_req ?(root = "test.thm") () =
  `Assoc [
    "op", `String "init" ;
    "root", `String root ;
    "strict", `Bool false ;
    "nameMode", `String "relaxed" ;
  ]

let check_to_req ?(no_skip = false) ?target cursor text =
  let fields = [
    "op", `String "check_to" ;
    "cursor", `Int cursor ;
    "text", `String text ;
    "noSkip", `Bool no_skip ;
  ] in
  let fields =
    match target with
    | Some t -> ("target", `String t) :: fields
    | None -> fields
  in
  `Assoc fields

let test_phase1_basic_flow () =
  let st = Emacs_session.create () in
  let r0 = Emacs_session.handle st (init_req ()) in
  check string "init ok" "ok" (get_string "status" r0) ;
  let text =
    "Theorem t1 : true -> true.\n\
     intros.\n\
     search.\n"
  in
  (* check_next step 1 *)
  let r1 = Emacs_session.handle st (`Assoc [ "op", `String "check_next" ; "text", `String text ]) in
  check string "step 1 ok" "ok" (get_string "status" r1) ;
  check bool "in proof after theorem" true (get_field "goal" r1 <> Some `Null) ;
  let tip1 = get_int "tip" r1 in
  (* check_next step 2 *)
  let r2 = Emacs_session.handle st (`Assoc [ "op", `String "check_next" ; "text", `String text ]) in
  check string "step 2 ok" "ok" (get_string "status" r2) ;
  let tip2 = get_int "tip" r2 in
  check bool "tip advanced" true (tip2 > tip1) ;
  (* undo_prev *)
  let r3 = Emacs_session.handle st (`Assoc [ "op", `String "undo_prev" ]) in
  check string "undo ok" "ok" (get_string "status" r3) ;
  check int "tip back to tip1" tip1 (get_int "tip" r3) ;
  (* check_all *)
  let r4 = Emacs_session.handle st (`Assoc [ "op", `String "check_all" ; "text", `String text ]) in
  check string "check_all ok" "ok" (get_string "status" r4) ;
  check int "tip at end" (String.length text - 1) (get_int "tip" r4) ;
  check string "completed outcome" "completed"
    (match get_field "outcome" r4 with
     | Some o -> get_string "status" o
     | None -> fail "expected outcome") ;
  (* rewind before tip1 *)
  let r5 = Emacs_session.handle st (`Assoc [ "op", `String "rewind" ; "offset", `Int 5 ]) in
  check string "rewind ok" "ok" (get_string "status" r5) ;
  check int "tip rewound to 0" 0 (get_int "tip" r5)

let test_error_and_forbidden () =
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ())) ;
  let bad_text = "Theorem t1 : true.\napply bad.\nsearch.\n" in
  let r1 = Emacs_session.handle st (check_to_req ~no_skip:true (String.length bad_text) bad_text) in
  check string "error status" "error" (get_string "status" r1) ;
  check int "tip at failing command from" 19 (get_int "tip" r1) ;
  (* Forbidden interactive command *)
  ignore (Emacs_session.handle st (init_req ())) ;
  let forb_text = "Theorem t1 : true.\nundo.\n" in
  let r2 = Emacs_session.handle st (check_to_req ~no_skip:true (String.length forb_text) forb_text) in
  check string "forbidden error" "error" (get_string "status" r2)

let test_unicode_offsets () =
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ())) ;
  let text = "% Héllo λ-tree\nTheorem t1 : true.\nsearch.\n" in
  let r = Emacs_session.handle st (check_to_req ~no_skip:true (String.length text) text) in
  check string "unicode ok" "ok" (get_string "status" r) ;
  check int "tip matches UTF-8 byte length" (String.length text - 1) (get_int "tip" r)

let test_phase2_skip_and_parity () =
  let text =
    "Kind nat type.\n\
     Type z nat.\n\
     Define is_nat : nat -> prop by is_nat z.\n\
     Theorem t1 : is_nat z.\n\
     search.\n\
     Theorem t2 : true -> true.\n\
     intros H.\n\
     search.\n"
  in
  let cursor_mid = String.length text - 8 in
  (* Full replay *)
  let st_full = Emacs_session.create () in
  ignore (Emacs_session.handle st_full (init_req ())) ;
  let r_full = Emacs_session.handle st_full (check_to_req ~no_skip:true cursor_mid text) in
  check string "full ok" "ok" (get_string "status" r_full) ;
  check int "full skip_boundary is 0" 0 (get_int "skip_boundary" r_full) ;
  let full_display = Session.current_display () in
  (* Skip to target *)
  let st_skip = Emacs_session.create () in
  ignore (Emacs_session.handle st_skip (init_req ())) ;
  let r_skip = Emacs_session.handle st_skip (check_to_req ~no_skip:false cursor_mid text) in
  check string "skip ok" "ok" (get_string "status" r_skip) ;
  let sb = get_int "skip_boundary" r_skip in
  check bool "skip_boundary > 0" true (sb > 0) ;
  check int "same tip" (get_int "tip" r_full) (get_int "tip" r_skip) ;
  check string "same display" full_display (Session.current_display ()) ;
  (* undo_prev stops at skip_boundary *)
  ignore (Emacs_session.handle st_skip (`Assoc [ "op", `String "undo_prev" ])) ;
  let r_undo2 = Emacs_session.handle st_skip (`Assoc [ "op", `String "undo_prev" ]) in
  let t_undo2 = get_int "tip" r_undo2 in
  check bool "cannot undo past skip_boundary" true (t_undo2 <= sb) ;
  let r_undo3 = Emacs_session.handle st_skip (`Assoc [ "op", `String "undo_prev" ]) in
  check int "undo_prev at boundary is a no-op" t_undo2 (get_int "tip" r_undo3) ;
  (* rewind in [skip_boundary, tip) preserves skip_boundary *)
  let r_rw_in = Emacs_session.handle st_skip (`Assoc [ "op", `String "rewind" ; "offset", `Int (sb + 2) ]) in
  check int "skip_boundary preserved" sb (get_int "skip_boundary" r_rw_in) ;
  (* rewind in [0, skip_boundary) retracts whole buffer *)
  let r_rw_out = Emacs_session.handle st_skip (`Assoc [ "op", `String "rewind" ; "offset", `Int 2 ]) in
  check int "full retract tip" 0 (get_int "tip" r_rw_out) ;
  check int "full retract skip_boundary" 0 (get_int "skip_boundary" r_rw_out)

let test_phase2_thmod_and_fallback () =
  let text =
    "Module Foo.\n\
     Theorem a : true.\n\
     search.\n\
     Theorem b : true -> true.\n\
     intros.\n\
     search.\n\
     End Foo.\n"
  in
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ~root:"Foo.thmod" ())) ;
  let r1 = Emacs_session.handle st (check_to_req ~target:"Foo.b" (String.length text - 10) text) in
  if get_string "status" r1 <> "ok" then
    failf "thmod error: %s" (J.to_string r1) ;
  check string "thmod target ok" "ok" (get_string "status" r1) ;
  if get_int "skip_boundary" r1 <= 0 then
    failf "expected skip_boundary > 0, got: %s" (J.to_string r1) ;
  check bool "thmod skip_boundary > 0" true (get_int "skip_boundary" r1 > 0) ;
  (* Target not found fallback *)
  ignore (Emacs_session.handle st (init_req ~root:"Foo.thmod" ())) ;
  let r2 = Emacs_session.handle st (check_to_req ~target:"NonExistent" (String.length text) text) in
  check string "fallback ok" "ok" (get_string "status" r2) ;
  check int "fallback skip_boundary 0" 0 (get_int "skip_boundary" r2)

let test_display_width_formatting () =
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ())) ;
  let text =
    "Theorem t_long : (true /\\ true /\\ true /\\ true) -> \
     (true /\\ true /\\ true /\\ true) -> \
     (true /\\ true /\\ true /\\ true).\n"
  in
  let r_narrow =
    Emacs_session.handle st
      (`Assoc [ "op", `String "check_to" ;
                "cursor", `Int (String.length text) ;
                "text", `String text ;
                "noSkip", `Bool true ;
                "width", `Int 40 ])
  in
  let disp_narrow = get_string "display" r_narrow in
  let lines_narrow = String.split_on_char '\n' disp_narrow in
  let r_wide =
    Emacs_session.handle st
      (`Assoc [ "op", `String "format_goal" ;
                "width", `Int 160 ])
  in
  let disp_wide = get_string "display" r_wide in
  let lines_wide = String.split_on_char '\n' disp_wide in
  check bool "narrow wraps into more lines than wide"
    true (List.length lines_narrow > List.length lines_wide)

let get_messages json =
  match get_field "messages" json with
  | Some (`List lst) ->
      List.filter_map
        (function
          | `Assoc fields -> begin
              match List.assoc_opt "message" fields with
              | Some (`String s) -> Some s
              | _ -> None
            end
          | _ -> None)
        lst
  | _ -> []

let contains_sub ~sub s =
  let slen = String.length sub in
  let len = String.length s in
  let rec loop i =
    if i > len - slen then false
    else if String.sub s i slen = sub then true
    else loop (i + 1)
  in
  loop 0

let test_import_messages_pruned_on_goal_change () =
  let dir = Filename.temp_dir "abella_emacs_import" "" in
  let write path content =
    let oc = open_out path in
    output_string oc content ;
    close_out oc
  in
  write (Filename.concat dir "imported.thm")
    "Theorem t0 : true.\nsearch.\n" ;
  let main = Filename.concat dir "main.thm" in
  let main_text =
    "Import \"imported\".\nTheorem t1 : true.\nsearch.\n"
  in
  write main main_text ;
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ~root:main ())) ;
  (* Import alone leaves the goal unchanged, so its output is shown. *)
  let r1 =
    Emacs_session.handle st (check_to_req ~no_skip:true 19 main_text)
  in
  check string "import ok" "ok" (get_string "status" r1) ;
  let msgs1 = get_messages r1 in
  check bool "import message shown when goal unchanged" true
    (List.exists (contains_sub ~sub:"Importing") msgs1) ;
  (* Full check ends with "Proof completed"; the earlier import output
     must not be appended to it. *)
  ignore (Emacs_session.handle st (init_req ~root:main ())) ;
  let r2 =
    Emacs_session.handle st
      (check_to_req (String.length main_text) main_text)
  in
  check string "full ok" "ok" (get_string "status" r2) ;
  check string "completed outcome" "completed"
    (match get_field "outcome" r2 with
     | Some o -> get_string "status" o
     | None -> fail "expected outcome") ;
  let msgs2 = get_messages r2 in
  check bool "stale import message pruned after goal changed" true
    (not (List.exists (contains_sub ~sub:"Importing") msgs2))

let test_import_then_silent_no_stale () =
  let dir = Filename.temp_dir "abella_emacs_import_silent" "" in
  let write path content =
    let oc = open_out path in
    output_string oc content ;
    close_out oc
  in
  write (Filename.concat dir "imported.thm")
    "Theorem t0 : true.\nsearch.\n" ;
  let main = Filename.concat dir "main.thm" in
  let main_text = "Import \"imported\".\nKind nat type.\n" in
  write main main_text ;
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ~root:main ())) ;
  (* Checking to the Import alone shows its output. *)
  let r1 = Emacs_session.handle st (check_to_req ~no_skip:true 18 main_text) in
  check string "import ok" "ok" (get_string "status" r1) ;
  check bool "import message shown at import tip" true
    (List.exists (contains_sub ~sub:"Importing") (get_messages r1)) ;
  (* Checking past a silent command in the same request must not carry
     the earlier Import output: cf. ListMerge.thmod showing
     "Imported module ListPerm." after the Define. *)
  ignore (Emacs_session.handle st (init_req ~root:main ())) ;
  let r2 =
    Emacs_session.handle st
      (check_to_req ~no_skip:true (String.length main_text) main_text)
  in
  check string "silent tip ok" "ok" (get_string "status" r2) ;
  check bool "stale import message dropped after silent command" true
    (not (List.exists (contains_sub ~sub:"Importing") (get_messages r2)))

let test_duplicate_thmod_theorem_completion () =
  (* A second theorem with the same name in a module is rejected at
     its statement. That must be reported as a normal error response,
     not crash the session while rendering the reply. *)
  let prefix = "Module Foo.\nTheorem t : true.\nsearch.\n" in
  let text = prefix ^ "Theorem t : true.\nsearch.\nEnd Foo.\n" in
  let stmt_from = String.length prefix in
  let cursor = String.length text - String.length "End Foo.\n" in
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ~root:"Foo.thmod" ())) ;
  let r1 =
    Emacs_session.handle st (check_to_req ~no_skip:true cursor text)
  in
  check string "duplicate completion is an error" "error"
    (get_string "status" r1) ;
  let err =
    match get_field "error" r1 with
    | Some e -> e
    | None -> fail "expected error field"
  in
  check bool "duplicate name reported" true
    (contains_sub ~sub:"already exists" (get_string "message" err)) ;
  check int "error at duplicate statement" stmt_from (get_int "from" err) ;
  check int "tip at duplicate statement" stmt_from (get_int "tip" r1) ;
  (* The failed statement is undone, leaving no proof in progress,
     and the session stays usable. *)
  let r2 =
    Emacs_session.handle st (`Assoc [ "op", `String "format_goal" ])
  in
  check string "session still usable" "ok" (get_string "status" r2) ;
  check bool "no proof in progress" true (get_field "goal" r2 = Some `Null)

let test_theorem_block_target () =
  let prefix = "Theorem before : true.\nsearch.\n" in
  let block =
    "Theorem first : true, second : true.\nsplit ; search.\n"
  in
  let text = prefix ^ block in
  let st = Emacs_session.create () in
  ignore (Emacs_session.handle st (init_req ())) ;
  let r =
    Emacs_session.handle st
      (check_to_req ~target:"second" (String.length text - 1) text)
  in
  check string "block target ok" "ok" (get_string "status" r) ;
  check int "skip boundary at block start" (String.length prefix)
    (get_int "skip_boundary" r) ;
  let st2 = Emacs_session.create () in
  ignore (Emacs_session.handle st2 (init_req ())) ;
  let block_only = "Theorem first : true, second : true.\n" in
  let r2 =
    Emacs_session.handle st2
      (`Assoc [ "op", `String "check_next" ;
                "text", `String block_only ])
  in
  check string "check_next block ok" "ok" (get_string "status" r2) ;
  let steps =
    match get_field "steps" r2 with
    | Some (`List xs) -> xs
    | _ -> fail "expected steps"
  in
  let step = List.hd (List.rev steps) in
  check bool "starts theorem" true
    (get_field "startsTheorem" step = Some (`Bool true)) ;
  check string "block theorem label" "first, second"
    (get_string "theorem" step)

let () =
  Alcotest.run "Abella_emacs" [
    "Emacs_session", [
      test_case "phase1_basic_flow" `Quick test_phase1_basic_flow ;
      test_case "error_and_forbidden" `Quick test_error_and_forbidden ;
      test_case "unicode_offsets" `Quick test_unicode_offsets ;
      test_case "phase2_skip_and_parity" `Quick test_phase2_skip_and_parity ;
      test_case "phase2_thmod_and_fallback" `Quick test_phase2_thmod_and_fallback ;
      test_case "display_width_formatting" `Quick test_display_width_formatting ;
      test_case "import_messages_pruned_on_goal_change" `Quick
        test_import_messages_pruned_on_goal_change ;
      test_case "import_then_silent_no_stale" `Quick
        test_import_then_silent_no_stale ;
      test_case "duplicate_thmod_theorem_completion" `Quick
        test_duplicate_thmod_theorem_completion ;
      test_case "theorem_block_target" `Quick
        test_theorem_block_target ;
    ]
  ]
