(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Term
open Typing
open Metaterm
open Checks
open Types
open Unifyty
open Extensions

open Result.Syntax

module Setup = Driver_setup

(* Owned proof cursor and top-level frame stack *)

type theorem_result = {
  result_name : id ;
  result_typarams : string list ;
  result_stmt : metaterm ;
}

type proof_context = {
  frames  : Frame.stack ;
  thm_id  : int ;
  thm     : string ;
  results : theorem_result list ;
  proof   : Prover.proof_state ;
  bind    : Term.bind_state ;
}

type processing_state =
  | Process_top   of Frame.stack
  | Process_proof of proof_context

let processing_state : processing_state ref =
  State.rref (Process_top Frame.initial)

let current_frames () =
  match !processing_state with
  | Process_top fs -> fs
  | Process_proof ctx -> ctx.frames

let current_proof () =
  match !processing_state with
  | Process_top _ -> None
  | Process_proof ctx -> Some ctx.proof

(* Suppress the next interactive proof-state display, after
   [Show]/[ShowModule] which print their own output. *)
let suppress_proof_state_display = State.rref false

let or_fail = function
  | Result.Ok x -> x
  | Result.Error msg -> failwith msg

(* Failures [Try]/[Alt]/[Repeat] recover from: the same exception
   set [Prover] catches, plus [Strict_name] (strict-mode name
   warnings abort tactics like the original's [Failure]). *)
let is_recoverable = function
  | Prover.Strict_name _ -> true
  | e -> Prover.tactic_failure_message e <> None

(* Processing errors *)

type type_error = {
  pos : Extensions.pos ;
  actual : Term.ty ;
  expected : Term.ty ;
  kind : Unifyty.constraint_type ;
}

type processing_error =
  | Parse_error of Extensions.pos
  | Syntax_error of Extensions.pos
  | Type_error of type_error
  | Module_parameter_error of {
      parameter : string ;
      ty : Term.ty ;
    }
  | Unification_error of string
  | User_interrupt
  | Runtime_error of string
let pp_type_error ppf { pos ; actual ; expected ; kind } =
  match kind with
  | CArg ->
      Format.fprintf ppf
        "Typing error at %s: expression has type %s but is used \
         here with type %s."
        (Extensions.string_of_position pos)
        (ty_to_string actual) (ty_to_string expected)
  | CFun ->
      Format.fprintf ppf
        "Typing error at %s: expression is applied to too many \
         arguments."
        (Extensions.string_of_position pos)

let pp_parse_error ppf kind pos =
  Format.fprintf ppf "%s at %s."
    kind (Extensions.string_of_position pos)

let pp_module_parameter_error ppf parameter ty =
  Format.fprintf ppf
    "Module parameter %s cannot be instantiated to %s."
    parameter (ty_to_string ty)

let pp_processing_error ppf = function
  | Parse_error pos -> pp_parse_error ppf "Parse error" pos
  | Syntax_error pos -> pp_parse_error ppf "Syntax error" pos
  | Type_error err -> pp_type_error ppf err
  | Module_parameter_error { parameter ; ty } ->
      pp_module_parameter_error ppf parameter ty
  | Unification_error msg -> Format.fprintf ppf "%s" msg
  | User_interrupt ->
      Format.fprintf ppf "Interrupted (use Ctrl-D to quit)"
  | Runtime_error msg -> Format.fprintf ppf "%s" msg

let processing_error_to_string error =
  Format.asprintf "%a" pp_processing_error error

(* Input *)

let interactive_or_exit () =
  if !Setup.mode = `interactive then ()
  else begin
    Output.flush () ;
    raise @@ Setup.AbellaExit 1
  end

let position_range (p1, p2) =
  let file = p1.Lexing.pos_fname in
  let line = p1.Lexing.pos_lnum in
  let char1 = p1.Lexing.pos_cnum - p1.Lexing.pos_bol in
  let char2 = p2.Lexing.pos_cnum - p1.Lexing.pos_bol in
  if file = "" then
    ""
  else
    Printf.sprintf ": file %s, line %d, characters %d-%d" file line char1 char2

let lexbuf_pos () =
  let lexbuf = !Setup.lexbuf in
  (lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p)

let last_pos : Extensions.pos ref = ref Extensions.ghost_pos

let is_interactive () = !Setup.mode = `interactive

let maybe_print_error_state () =
  if not (is_interactive ()) && not !Setup.annotate then
    match current_proof () with
    | None -> ()
    | Some st -> Output.non_annot "%s" (Prover.get_display st)
let type_inference_error (pos, ct) exp act =
  Output.msg_printf "Typing error%s." (position_range pos) ;
  match ct with
  | CArg ->
      Output.msg_printf ~severity:Error
        "Expression has type %s but is used here with type %s."
        (ty_to_string act) (ty_to_string exp)
  | CFun ->
      Output.msg_printf ~severity:Error
        "Expression is applied to too many arguments"

(* Removing a file that another process momentarily holds open
   fails on Windows (mandatory sharing) where it would succeed on
   Unix; retry briefly instead of silently leaving a stale
   artifact behind.  A missing file is not an error: return at once
   instead of sleeping through the retry loop. *)
let remove_with_retry path =
  if not (Sys.file_exists (Extensions.Filename.long_path path)) then () else
  let is_missing msg =
    let needle = "No such file" in
    let nl = String.length needle and hl = String.length msg in
    let rec spin i =
      i + nl <= hl &&
      (String.sub msg i nl = needle || spin (i + 1))
    in
    spin 0
  in
  let rec attempt n =
    try Sys.remove (Extensions.Filename.long_path path)
    with Sys_error msg ->
      if is_missing msg then () else
      if n <= 0 then () else begin
        (try Unix.sleepf 0.05 with Unix.Unix_error _ -> ()) ;
        attempt (n - 1)
      end
  in
  attempt 10

let write_compilation frames =
  if !Setup.skip_to <> None || !Setup.state_at <> None then begin
    match !Setup.compiled with
    | None -> ()
    | Some (module C) -> remove_with_retry C.thc_path
  end else
  match !Setup.file_kind with
  | `thmod -> Thmod.write_compilation frames
  | `thm -> Thm.write_compilation frames

let emit_state_at target =
  write_compilation (current_frames ()) ;
  let st = current_proof () in
  let display =
    match st with
    | None -> "@\nNo proof in progress.@\n@\n"
    | Some st -> Prover.get_display st
  in
  if !Setup.annotate then
    Output.message "state_at"
      ~fields:[
        "line", `Int target ;
        "state", (match st with
          | None -> `Null
          | Some st -> Prover.state_json st) ;
      ]
    |> Output.commit_message
  else
    Output.non_annot "%s" display ;
  Output.flush () ;
  raise @@ Setup.AbellaExit 0

let check_state_at_before pos =
  match !Setup.state_at with
  | Some target when not (is_interactive ()) ->
      let (p1, _) = pos in
      if p1 <> Lexing.dummy_pos && p1.Lexing.pos_lnum > target then
        emit_state_at target
  | _ -> ()

let check_state_at_after pos =
  match !Setup.state_at with
  | Some target when not (is_interactive ()) ->
      let (_, p2) = pos in
      if p2 <> Lexing.dummy_pos && p2.Lexing.pos_lnum >= target then
        emit_state_at target
  | _ -> ()

let bound_params () =
  let frames = current_frames () in
  if Frame.in_module frames then Frame.all_params frames else []

let check_thmod_complete frames =
  if !Setup.file_kind = `thmod then
    Thmod.check_complete frames

let handle_process_exception e =
  match e with
  | Types.Reported_parse_error ->
      let pos = lexbuf_pos () in
      State.Undo.undo () ;
      Lexing.flush_input !Setup.lexbuf ;
      interactive_or_exit () ;
      Parse_error pos
  | Parser.Error ->
      let pos = lexbuf_pos () in
      State.Undo.undo () ;
      Output.msg_printf ~severity:Error
        "Syntax error%s." (Accumulate.position !Setup.lexbuf) ;
      Lexing.flush_input !Setup.lexbuf ;
      interactive_or_exit () ;
      Syntax_error pos
  | TypeInferenceFailure(exp, act, ci) ->
      let (pos, kind) = ci in
      State.Undo.undo () ;
      type_inference_error ci exp act ;
      maybe_print_error_state () ;
      interactive_or_exit () ;
      Type_error { pos ; actual = act ; expected = exp ; kind }
  | End_of_file -> raise End_of_file
  | Setup.AbellaExit _ as e -> raise e
  | e ->
      State.Undo.undo () ;
      let error = match e with
        | Failure msg -> Runtime_error msg
        | Unify.UnifyFailure fl ->
            Unification_error (Unify.explain_failure fl)
        | Unify.UnifyError (Unify.InstGenericTyvar (v, ty))
          when List.mem v (bound_params ()) ->
            Module_parameter_error { parameter = v ; ty }
        | Unify.UnifyError err ->
            Unification_error (Unify.explain_error err)
        | Unifyty.InstGenericTyvar (v, ty)
          when List.mem v (bound_params ()) ->
            Module_parameter_error { parameter = v ; ty }
        | Unifyty.InstGenericTyvar (v, ty) ->
            Unification_error
              (Unify.explain_error (Unify.InstGenericTyvar (v, ty)))
        | Setup.UserInterrupt -> User_interrupt
        | _ -> Runtime_error (sorry e)
      in
      let pos = !last_pos in
      if not (is_interactive ())
         && pos <> Extensions.ghost_pos
         && fst pos <> Lexing.dummy_pos
      then
        Output.msg_printf ~severity:Error "%s:\nError: %s"
          (Extensions.string_of_position pos)
          (processing_error_to_string error)
      else
        Output.msg_printf ~severity:Error "Error: %s"
          (processing_error_to_string error) ;
      if e <> Setup.UserInterrupt then maybe_print_error_state () ;
      interactive_or_exit () ;
      error

(* Queries and flag settings *)

let query frames q =
  let fv = ids_to_fresh_tyctx (umetaterm_extract_if is_capital_name q) in
  let ctx = fresh_alist ~tag:Logic ~used:[] fv in
  let fv_opt = List.map (fun (id, ty) -> (id, Some ty)) fv in
  match Frame.Typing.type_umetaterm ~allow_objseq:(!Setup.file_kind <> `thmod)
          frames ~ctx (UBinding(Metaterm.Exists, fv_opt, q)) with
  | Binding(Metaterm.Exists, fv, q) ->
      let support = metaterm_support q in
      let sr = Frame.get_sr frames in
      let ctx = Tactics.fresh_nameless_alist ~sr ~support ~ts:0 ~tag:Logic fv in
      let q = replace_metaterm_vars ctx q in
      let _ = Tactics.search q
          ~depth:!Prover.search_depth
          ~hyps:[]
          ~clauses:(Frame.get_clauses frames)
          ~def_unfold:(Prover.def_unfold frames)
          ~retype:(fun t -> Frame.Typing.type_uterm frames ~ctx t)
          ~sr
          ~sc:(fun _w ->
              if not !Setup.quiet then begin
                Output.msg_printf "Found solution:" ;
                List.iter
                  (fun (n, v) ->
                     Output.msg_printf "%s = %s" n (term_to_string v))
                  ctx ;
                Output.blank_line ()
              end)
      in
      if not !Setup.quiet then
        Output.msg_printf "No more solutions."
  | _ -> [%bug] "query: expected an existential binding"
let on_or_off = {|"on" or "off"|}

let set_fail ~key ?(expected = on_or_off) v =
  failwithf "Unknown value %S for key %S; expected %s"
    (set_value_to_string v) key expected

let set_subgoal_max_spec spec =
  try
    let buf = Lexing.from_string spec in
    let spec = Parser.depth_spec Lexer.token buf in
    Prover.set_subgoal_max spec
  with
  | Types.Reported_parse_error
  | Parser.Error ->
      failwithf "Invalid subgoal depth specification: %S" spec

let set k v =
  match k, v with
  | "subgoals", Int d when d >= 0 ->
      Prover.reset_subgoal_max () ;
      Prover.set_subgoal_max [d, Some max_int]
  | "subgoals", Str "on" ->
      Prover.reset_subgoal_max () ;
      Prover.set_subgoal_max_default max_int
  | "subgoals", Str "off" ->
      Prover.reset_subgoal_max () ;
      Prover.set_subgoal_max_default 0
  | "subgoals", QStr spec ->
      set_subgoal_max_spec spec
  | "subgoals", _ -> set_fail v
                       ~key:"subgoals"
                       ~expected:{|"on", "off", non-negative integer, or depth specification|}

  | "instantiations", Str "on" -> Prover.show_instantiations := true
  | "instantiations", Str "off" -> Prover.show_instantiations := false
  | "instantiations", _ -> set_fail v
                             ~key:"instantiations"

  | "types", Str "on" -> Metaterm.show_types := true
  | "types", Str "off" -> Metaterm.show_types := false
  | "types", _ -> set_fail v
                    ~key:"types"

  | "search_depth", Int d when d >= 0 -> Prover.search_depth := d
  | "search_depth", _ -> set_fail v
                           ~key:"search_depth"

  | "witnesses", Str "on" -> Setup.witnesses := true
  | "witnesses", Str "off" -> Setup.witnesses := false
  | "witnesses", _ -> set_fail v
                        ~key:"witnesses"

  | "load_path", QStr s ->
      Filepath.set_load_path ~wrt:!Setup.input s
  | _, _ -> failwithf "Unknown key '%s'" k

(* Atomic tactics over the owned proof cursor *)

(* Atomic tactics *)

let term_witness (_t, w) =
  if !Setup.witnesses then
    Output.msg_printf "Witness: %s." (witness_to_string w)

let handle_search_witness w =
  if !Setup.witnesses then
    Output.msg_printf "Witness: %s." (witness_to_string w)

type outcome = {
  next : continuation ;
  progressed : bool ; (* did the tactic make progress? *)
  skip_seen : bool ;
}

and continuation =
  | Updated of Prover.sequent
  | Branched of Prover.sequent list

let continuation_list = function
  | Updated sq -> [sq]
  | Branched gs -> gs

let outcome_list o = continuation_list o.next

(* Called by [eval_tac] for non-tactical commands. *)
(* Runs one atomic tactic on an explicit sequent. *)
let run_atomic frames sq cmd
    : (outcome, string) result =
  match cmd with
  | Apply (depth, h, args, ws, hint) ->
      let+ gs =
        Prover.apply frames sq ?depth ~hint h args ws
          ~term_witness:term_witness
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | Backchain (depth, h, ws) ->
      let+ gs =
        Prover.backchain frames sq ?depth h ws
          ~term_witness:term_witness
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | Compute (hs, gas, hint) ->
      let+ gs =
        Compute.compute frames sq ~hint ?gas hs
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | ComputeAll (gas, hint, clr) ->
      let+ gs =
        Compute.compute_all frames sq ~hint ?gas clr
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | Cut (h, arg, hint) ->
      let+ sq =
        Prover.cut frames sq ~hint h arg
      in
      { next = Updated sq ; progressed = true ; skip_seen = false }
  | CutFrom (h, arg, t, hint) ->
      let+ sq =
        Prover.cut_from frames sq ~hint h arg t
      in
      { next = Updated sq ; progressed = true ; skip_seen = false }
  | SearchCut (h, hint) ->
      let+ sq =
        Prover.search_cut frames sq ~hint h
      in
      { next = Updated sq ; progressed = true ; skip_seen = false }
  | Inst (h, ws, hint) ->
      let+ sq =
        Prover.inst frames sq ~hint h ws
      in
      { next = Updated sq ; progressed = true ; skip_seen = false }
  | Case (str, hint) ->
      let+ gs =
        Prover.case frames sq ~hint str
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | Assert (t, dp, hint) ->
      untyped_ensure_no_restrictions t ;
      let+ delayed =
        Prover.assert_hyp frames sq ~hint ?depth:dp t
      in
      (match delayed with
       | Prover.Solved sq ->
           { next = Updated sq ; progressed = true ; skip_seen = false }
       | Prover.Delayed gs ->
           { next = Branched gs ; progressed = true ; skip_seen = false })
  | Monotone (h, t, hint) ->
      let+ delayed =
        Prover.monotone frames sq ~hint h t
      in
      (match delayed with
       | Prover.Solved sq ->
           { next = Updated sq ; progressed = true ; skip_seen = false }
       | Prover.Delayed gs ->
           { next = Branched gs ; progressed = true ; skip_seen = false })
  | Exists (_, ews) ->
      let+ sq =
        List.fold_left
          (fun acc ew ->
            let* sq = acc in
            Prover.exists_tac frames sq ew)
          (Result.ok sq) ews
      in
      { next = Updated sq ; progressed = (ews <> []) ; skip_seen = false }
  | Clear (cm, hs) ->
      let+ sq =
        Prover.clear sq cm hs
      in
      { next = Updated sq ; progressed = (hs <> []) ; skip_seen = false }
  | ClearDups ->
      let len = List.length sq.Prover.hyps in
      let sq = Prover.clear_duplicates sq in
      let progressed = List.length sq.Prover.hyps <> len in
      Result.ok { next = Updated sq ; progressed ; skip_seen = false }
  | Abbrev (hs, s) ->
      let ids = Iset.of_list hs in
      let progressed =
        List.exists
          (fun (h : Prover.hyp) ->
            Iset.mem h.Prover.id ids && h.Prover.abbrev <> Some s)
          sq.Prover.hyps
      in
      Result.ok
        { next = Updated (Prover.abbrev sq ids s) ; progressed ; skip_seen = false }
  | Unabbrev hs ->
      let ids = Iset.of_list hs in
      let progressed =
        List.exists
          (fun (h : Prover.hyp) ->
            Iset.mem h.Prover.id ids && h.Prover.abbrev <> None)
          sq.Prover.hyps
      in
      Result.ok
        { next = Updated (Prover.unabbrev sq ids) ; progressed ; skip_seen = false }
  | Rename (hfr, hto) ->
      let+ sq =
        Prover.rename frames sq hfr hto
      in
      { next = Updated sq ; progressed = (hfr <> hto) ; skip_seen = false }
  | Search bounds -> begin
      let depth =
        match bounds with
        | `depth n -> Some n
        | _ -> None
      in
      let witness =
        match bounds with
        | `witness w -> w
        | _ -> WMagic
      in
      let+ gs =
        Prover.search frames sq ?depth ~witness
          ~handle_witness:handle_search_witness ()
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
    end
  | Saturate sat ->
      let+ gs =
        Prover.saturate frames sq ~hint:sat.hint ?depth:sat.depth sat.lemmas
      in
      let progressed =
        List.exists
          (fun (g : Prover.sequent) ->
            List.length g.Prover.hyps > List.length sq.Prover.hyps)
          gs
      in
      { next = Branched gs ; progressed ; skip_seen = false }
  | Permute (ids, h) ->
      let+ sq =
        Prover.permute sq ids h
      in
      { next = Updated sq ; progressed = (ids <> [] || h <> None) ;
        skip_seen = false }
  | Rewrite (dir, eq, occs, tgt, hint) ->
      let+ sq = Prover.rewrite sq ~hint dir eq occs tgt in
      { next = Updated sq ; progressed = true ; skip_seen = false }
  | Split ->
      let+ gs =
        Prover.split sq false
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | SplitStar ->
      let+ gs =
        Prover.split sq true
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | Left ->
      let progressed =
        match sq.Prover.goal with
        | Or _ -> true
        | _ -> false
      in
      let+ sq =
        Prover.left sq
      in
      { next = Updated sq ; progressed ; skip_seen = false }
  | Right ->
      let progressed =
        match sq.Prover.goal with
        | Or _ -> true
        | _ -> false
      in
      let+ sq =
        Prover.right sq
      in
      { next = Updated sq ; progressed ; skip_seen = false }
  | Unfold (cs, ss) ->
      let+ gs =
        Prover.unfold frames sq cs ss
      in
      { next = Branched gs ; progressed = true ; skip_seen = false }
  | Intros hs ->
      let progressed =
        match sq.Prover.goal with
        | Arrow _ -> true
        | Binding (Forall, _, _) -> true
        | Binding (Nabla, _, _) -> true
        | _ -> false
      in
      let+ sq =
        Prover.intros frames sq hs
      in
      { next = Updated sq ; progressed ; skip_seen = false }
  | Skip ->
      Result.ok
        { next = Branched (Prover.skip sq) ; progressed = true ;
          skip_seen = true }
  | Induction _ | CoInduction _ | Bullet _ | SubgoalSpec _ | Abort | Undo
  | Common _ | Try _ | Then _ | Alt _ | Repeat _ ->
      [%bug] "run_atomic: non-atomic command"

(* Tacticals over explicit sequents *)

let rec eval_tac frames sq cmd
    : (outcome, string) result =
  let result = eval_tac_inner frames sq cmd in
  match result with
  | Result.Ok ({ next = Updated sq' ; _ } as outcome)
    when sq'.Prover.origin = None && sq.Prover.origin <> None ->
      Result.ok
        { outcome with
          next = Updated { sq' with Prover.origin = sq.Prover.origin } }
  | _ -> result

and eval_tac_inner frames sq cmd
    : (outcome, string) result =
  match cmd with
  | Then (t1, t2) -> begin
      match eval_tac frames sq t1 with
      | Result.Error _ as e -> e
      | Result.Ok { next = Updated sq ; progressed = p1 ; skip_seen = s1 } -> begin
          match eval_tac frames sq t2 with
          | Result.Error _ as e -> e
          | Result.Ok { next ; progressed = p2 ; skip_seen = s2 } ->
              Result.ok
                { next ; progressed = (p1 || p2) ; skip_seen = (s1 || s2) }
        end
      | Result.Ok { next = Branched gs ; progressed = p1 ; skip_seen = s1 } ->
          let rec loop acc prog skip_s = function
            | [] ->
                let p2 =
                  match gs with
                  | [] -> true
                  | _ -> prog
                in
                let all =
                  match List.concat (List.rev acc) with
                  | [] -> []
                  | first :: rest -> Prover.activate_sequent first :: rest
                in
                Result.ok
                  { next = Branched all
                  ; progressed = (p1 || p2)
                  ; skip_seen = (s1 || skip_s) }
            | g :: rest -> begin
                let g =
                  Prover.activate_sequent g |> Prover.normalize_sequent
                in
                match eval_tac frames g t2 with
                | Result.Error _ as e -> e
                | Result.Ok o ->
                    let subs =
                      List.map Prover.deactivate_sequent (outcome_list o)
                    in
                    loop (subs :: acc) (prog || o.progressed)
                      (skip_s || o.skip_seen) rest
              end
          in
          loop [] false false gs
    end
  | Try t ->
      let snap = State.snapshot () in
      begin match eval_tac frames sq t with
      | Result.Ok _ as ok -> ok
      | Result.Error _ ->
          State.reload snap ;
          Result.ok
            { next = Updated sq ; progressed = false ; skip_seen = false }
      | exception e when is_recoverable e ->
          State.reload snap ;
          Result.ok
            { next = Updated sq ; progressed = false ; skip_seen = false }
      end
  | Alt (t1, t2) ->
      let snap = State.snapshot () in
      begin match eval_tac frames sq t1 with
      | Result.Ok _ as ok -> ok
      | Result.Error _ ->
          State.reload snap ;
          eval_tac frames sq t2
      | exception e when is_recoverable e ->
          State.reload snap ;
          eval_tac frames sq t2
      end
  | Repeat (limit, t) -> repeat_tac frames sq limit t
  | _ -> run_atomic frames sq cmd

and repeat_tac frames ?(progressed = false) ?(skip_seen = false) sq limit t
    : (outcome, string) result =
  match limit with
  | Some n when n <= 0 ->
      Result.ok { next = Updated sq ; progressed ; skip_seen }
  | _ ->
      let next_limit = Option.map (fun n -> n - 1) limit in
      let snap = State.snapshot () in
      begin match eval_tac frames sq t with
      | Result.Error _ ->
          State.reload snap ;
          Result.ok { next = Updated sq ; progressed ; skip_seen }
      | exception e when is_recoverable e ->
          State.reload snap ;
          Result.ok { next = Updated sq ; progressed ; skip_seen }
      | Result.Ok o -> begin
          let skip_seen = skip_seen || o.skip_seen in
          if not o.progressed then
            Result.ok { next = o.next ; progressed ; skip_seen }
          else
            let progressed = true in
            match o.next with
            | Updated g ->
                repeat_tac frames ~progressed ~skip_seen g next_limit t
            | Branched [] ->
                Result.ok { next = Branched [] ; progressed ; skip_seen }
            | Branched [g] ->
                let g =
                  Prover.activate_sequent g |> Prover.normalize_sequent
                in
                repeat_tac frames ~progressed ~skip_seen g next_limit t
            | Branched gs ->
                begin match repeat_list frames gs next_limit t with
                | Result.Error _ as e -> e
                | Result.Ok { next ; progressed = p ; skip_seen = s } ->
                    Result.ok
                      { next ; progressed = (progressed || p) ;
                        skip_seen = (skip_seen || s) }
                end
        end
      end

and repeat_list frames gs limit t
    : (outcome, string) result =
  match limit with
  | Some n when n <= 0 ->
      Result.ok { next = Branched gs ; progressed = false ; skip_seen = false }
  | _ ->
      let rec loop acc prog skip_s = function
        | [] ->
            let all =
              match List.concat (List.rev acc) with
              | [] -> []
              | first :: rest -> Prover.activate_sequent first :: rest
            in
            Result.ok
              { next = Branched all ; progressed = prog ; skip_seen = skip_s }
        | g :: rest -> begin
            let g =
              Prover.activate_sequent g |> Prover.normalize_sequent
            in
            match repeat_tac frames g limit t with
            | Result.Error _ as e -> e
            | Result.Ok o ->
                let subs =
                  List.map Prover.deactivate_sequent (outcome_list o)
                in
                loop (subs :: acc) (prog || o.progressed)
                  (skip_s || o.skip_seen) rest
          end
      in
      loop [] false false gs

(* Install tactic results in the owned cursor *)

let normalize_focused st =
  match st.Prover.focused with
  | None -> st
  | Some sq ->
      let sq = Prover.activate_sequent sq in
      { st with Prover.focused = Some (Prover.normalize_sequent sq) }

let run_tactic ctx cmd : Prover.proof_state =
  let st = ctx.proof in
  match st.Prover.focused with
  | None -> begin
      match st.Prover.bullets with
      | [] ->
          [%bug] "unfocused proof with empty bullet stack"
      | f :: _ ->
          failwith
            (Printf.sprintf
               "No focused subgoal. Use bullet %s to focus the next subgoal"
               f.Prover.bullet)
    end
  | Some sq ->
      let sq = Prover.activate_sequent sq in
      let sq = { sq with Prover.origin = None } in
      let outcome =
        try or_fail (eval_tac ctx.frames sq cmd)
        with Prover.Strict_name msg -> failwith msg
      in
      let st =
        { st with Prover.skip_seen = st.Prover.skip_seen || outcome.skip_seen }
      in
      begin match outcome.next with
      | Updated sq ->
          { st with Prover.focused = Some sq }
      | Branched subs ->
          let st =
            Prover.push_subgoals { st with Prover.focused = Some sq } subs
          in
          let st =
            match st.Prover.focused with
            | Some _ -> st
            | None -> Prover.next_subgoal st
          in
          normalize_focused st
      end

let update_focused ctx f : Prover.proof_state =
  let st = ctx.proof in
  match st.Prover.focused with
  | None -> failwith "No focused subgoal"
  | Some sq ->
      let sq = or_fail (f (Prover.activate_sequent sq)) in
      { st with Prover.focused = Some sq }

(* Proof-state display *)

let get_display ?margin () =
  match current_proof () with
  | None -> "@\nNo proof in progress.@\n@\n"
  | Some st -> Prover.get_display ?margin st

let maybe_print_interactions () =
  if !Setup.print_interactions && !Setup.mode = `batch then
    Output.non_annot "%s" @@ get_display ()

let state_json () : Json.t =
  match current_proof () with
  | None -> [%bug] "state_json: no proof in progress"
  | Some st -> Prover.state_json st

(* Proof lifecycle and main loop *)

(* Proof lifecycle *)

let placeholder_goal () =
  termobj (const "placeholder" propty)

let theorem_names tc =
  match tc with
  | TheoremBlock decls -> List.map (fun (name, _, _) -> name) decls
  | _ -> []

let allow_objseq () = !Setup.file_kind <> `thmod

let prepare_theorem frames (name, typarams, umtm) =
  let stmt =
    Frame.Typing.type_umetaterm ~allow_objseq:(allow_objseq ()) frames umtm
  in
  check_theorem ~bound:(Frame.all_params frames) typarams stmt ;
  { result_name = name ; result_typarams = typarams ; result_stmt = stmt }

let prepare_theorems frames decls =
  match decls with
  | [] -> [%bug] "prepare_theorems: empty theorem block"
  | (_, typarams, _) :: rest ->
      if not (List.for_all (fun (_, tys, _) -> tys = typarams) rest) then
        failwith
          "All theorems in a theorem block must have the same type parameters" ;
      let rec check_names seen = function
        | [] -> ()
        | (name, _, _) :: rest ->
            if List.mem name seen then
              failwithf
                "Theorem %s is declared more than once in this block" name ;
            Frame.check_lemma_name frames "Theorem" name ;
            check_names (name :: seen) rest
      in
      check_names [] decls ;
      List.map (prepare_theorem frames) decls

let begin_proof ~frames ~thm_id ~thm ~results goal : processing_state =
  let bind = Term.get_bind_state () in
  let sq =
    Prover.(theorem (empty_sequent (placeholder_goal ())) goal)
  in
  let proof = Prover.start_proof sq in
  let proc =
    Process_proof { frames ; thm_id ; thm ; results ; proof ; bind }
  in
  processing_state := proc ;
  proc

let audit () =
  match current_proof () with
  | None -> ()
  | Some st ->
      let seqs =
        (match st.Prover.focused with
         | None -> []
         | Some sq -> [sq])
        @ st.Prover.pending
      in
      List.iter
        (fun (sq : Prover.sequent) ->
          ensure_no_prop_equality sq.Prover.goal ;
          List.iter
            (fun (h : Prover.hyp) ->
              ensure_no_prop_equality h.Prover.term)
            sq.Prover.hyps)
        seqs

(* Called by [process_proof1_body] for each proof command. *)
(* Dispatches built-ins or runs tactics; raises [End_proof]. *)
let rec process_proof_command ctx cmd =
  let proof =
    match cmd with
    | Induction (args, hint) ->
        update_focused ctx (fun sq ->
            Prover.induction ctx.frames sq ~hint args)
    | CoInduction hint ->
        update_focused ctx (fun sq ->
            Prover.coinduction ctx.frames sq ~hint ())
    | Bullet b ->
        normalize_focused
          (or_fail (Prover.bullet ctx.proof b))
    | SubgoalSpec alt ->
        update_focused ctx (fun sq ->
            Prover.subgoal_spec sq alt)
    | Abort -> raise (Prover.End_proof `aborted)
    | Undo | Common Back ->
        if !Setup.mode = `interactive then begin
          State.Undo.back 2 ;
          match !processing_state with
          | Process_proof c -> c.proof
          | Process_top _ -> ctx.proof
        end else
          failwith
            "Cannot use interactive commands in non-interactive mode"
    | Common Reset ->
        if !Setup.mode = `interactive then begin
          State.Undo.reset () ;
          match !processing_state with
          | Process_proof c -> c.proof
          | Process_top _ -> ctx.proof
        end else
          failwith
            "Cannot use interactive commands in non-interactive mode"
    | Common (Set (k, v)) -> set k v ; ctx.proof
    | Common (Show nm) ->
        Output.msg_format "%t" (Prover.show ctx.frames nm) ;
        if !Setup.mode = `interactive then Output.blank_line () ;
        suppress_proof_state_display := true ;
        ctx.proof
    | Common (ShowModule src) ->
        Thmod.show_module ~load:load_thmod_artifact ctx.frames src ;
        if !Setup.mode = `interactive then Output.blank_line () ;
        suppress_proof_state_display := true ;
        ctx.proof
    | Common Quit -> raise End_of_file
    | _ -> run_tactic ctx cmd
  in
  let ctx = { ctx with proof } in
  begin match cmd with
  | Undo | Common Back | Common Reset -> ()
  | _ -> processing_state := Process_proof ctx
  end ;
  audit () ;
  begin match !processing_state with
  | Process_proof { proof = st ; _ } when Prover.is_completed st ->
      let fin = if st.Prover.skip_seen then Unfinished else Finished in
      raise (Prover.End_proof (`completed fin))
  | _ -> ()
  end

(* Called by [process_proof1] for a single proof step. *)
(* Parses, echoes, and executes the next proof command. *)
and process_proof1_body ctx =
  last_pos := Extensions.ghost_pos ;
  if !Setup.mode = `interactive
     && not !suppress_proof_state_display
  then
    Output.non_annot "%s" @@ get_display () ;
  suppress_proof_state_display := false ;
  if !Setup.mode = `interactive then
    Output.non_annot "%s < " ctx.thm ;
  let any_input = Parser.any_command_start Lexer.token !Setup.lexbuf in
  last_pos := any_input.pos ;
  check_state_at_before any_input.pos ;
  let input =
    match any_input.el with
    | Types.ACommand cmd -> { any_input with el = cmd }
    | Types.ACommon cc -> { any_input with el = Types.Common cc }
    | Types.ATopCommand tc ->
        failwithf
          "Unexpected top-level command in proof mode \
           (unfinished proof of %s?): %s"
          ctx.thm (top_command_to_string tc)
  in
  let cmd_string = command_to_string input.el in
  if !Setup.mode <> `interactive && not !Setup.quiet then
    begin match input.el with
    | Bullet _ | SubgoalSpec _ -> Output.non_annot "%s\n" cmd_string
    | _ -> Output.non_annot "%s.\n" cmd_string
    end ;
  let annot =
    if not !Setup.annotate then None
    else
      (Output.message "proof_command"
         ~fields:
           begin
             [ "thm_id", `Int ctx.thm_id ;
               "theorem", `String ctx.thm ;
               "start_state", state_json () ;
               "command", `String cmd_string ;
             ]
             @ (if fst input.pos = Lexing.dummy_pos then []
                else ["range", json_of_position input.pos])
           end
       |> Option.some)
  in
  if not !Setup.annotate then begin
    process_proof_command ctx input.el ;
    maybe_print_interactions () ;
    check_state_at_after input.pos
  end else
    match process_proof_command ctx input.el with
    | () ->
        maybe_print_interactions () ;
        Option.iter
          begin fun annot ->
            Output.extend annot "end_state" @@ state_json ()
            |> Output.commit_message
          end
          annot ;
        check_state_at_after input.pos
    | exception e ->
        Option.iter Output.commit_message annot ;
        raise e

(* Called by [process1] while inside a proof. *)
(* Catches [End_proof]/errors and returns the next state. *)
and process_proof1 state =
  match state with
  | Process_top _ ->
      [%bug] "process_proof1 called in top-level state"
  | Process_proof ctx -> begin
      try
        process_proof1_body ctx ;
        Ok !processing_state
      with
      | Prover.End_proof reason -> begin
          (* Installing the completed lemma can fail, e.g. for a
             duplicate theorem name in a module. Report that like any
             other failed command: [handle_process_exception] undoes
             this chunk, restoring the proof state from before it,
             instead of escaping with the completed proof installed. *)
          try
            Term.set_bind_state ctx.bind ;
            let (msg, frames) =
              match reason with
              | `completed fin ->
                  let frames =
                    List.fold_left
                      (fun frames result ->
                         Frame.add_lemma frames
                           result.result_name result.result_typarams
                           result.result_stmt fin)
                      ctx.frames ctx.results
                  in
                  if fin = Unfinished then
                    Setup.unfinished :=
                      List.map (fun r -> r.result_name) ctx.results
                      @ !Setup.unfinished ;
                  let msg =
                    Printf.sprintf "completed%s"
                      (match fin with
                       | Finished | Axiomatic -> ""
                       | Unfinished -> " *** USING skip ***")
                  in
                  (msg, frames)
              | `aborted -> ("ABORTED", ctx.frames)
            in
            if not !Setup.quiet then Output.msg_printf "Proof %s" msg ;
            let next = Process_top frames in
            processing_state := next ;
            begin match !Setup.state_at with
            | Some target when not (is_interactive ()) ->
                let (_, p2) = !last_pos in
                if p2 <> Lexing.dummy_pos && p2.Lexing.pos_lnum >= target then
                  emit_state_at target
            | _ -> ()
            end ;
            if !Setup.stop_after_target && !Setup.skip_reached then begin
              write_compilation frames ;
              Output.flush () ;
              raise @@ Setup.AbellaExit 0
            end ;
            Ok next
          with e -> Error (handle_process_exception e)
        end
      | e -> Error (handle_process_exception e)
    end

(* Called by the main loop and by artifact loading. *)
(* Dispatches top/proof steps and handles [End_of_file]. *)
and process1 state =
  processing_state := state ;
  State.Undo.push () ;
  try
    let result =
      match state with
      | Process_top frames -> process_top1 frames
      | Process_proof _ -> process_proof1 state
    in
    begin match result with
    | Ok next -> processing_state := next
    | Error _ -> ()
    end ;
    result
  with
  | End_of_file ->
      let frames = current_frames () in
      check_thmod_complete frames ;
      let frames =
        if !Setup.file_kind = `thm then Frame.finalize_spec frames
        else frames
      in
      write_compilation frames ;
      begin match !Setup.skip_to with
      | Some (Setup.Skip_theorem name)
          when not !Setup.skip_reached && not (is_interactive ()) ->
          let flag = if !Setup.stop_after_target then "--only" else "--skip" in
          Output.msg_printf ~severity:Error
            "Error: theorem %S not found (%s target)" name flag ;
          Output.flush () ;
          raise @@ Setup.AbellaExit 1
      | _ -> ()
      end ;
      begin match state with
      | Process_top _ ->
          if not (is_interactive ())
             && !Setup.unfinished <> []
          then begin
            Output.msg_printf
              "There were skips in these theorem(s): %s"
              (String.concat ", " (List.unique !Setup.unfinished))
          end ;
          if not (is_interactive ())
             && !Setup.axioms <> []
          then begin
            Output.msg_printf "The following axioms were used: %s"
              (String.concat ", "
                 (List.unique (List.rev !Setup.axioms)))
          end ;
          Output.flush () ;
          raise @@ Setup.AbellaExit 0
      | _ ->
          Output.msg_printf ~severity:Error "Proof NOT Completed." ;
          Output.flush () ;
          raise @@ Setup.AbellaExit 1
      end

(* Called by [process1] in top-level state. *)
(* Runs [process_top1_body] and normalizes exceptions. *)
and process_top1 frames =
  try
    let next = process_top1_body frames in
    Ok next
  with
  | e -> Error (handle_process_exception e)

(* Called by [process_top1_body] when skipping is off. *)
(* Parses one top command and delegates to [run_top_command]. *)
and process_top1_body_normal frames =
  last_pos := Extensions.ghost_pos ;
  if !Setup.mode = `interactive then Output.non_annot "Abella < " ;
  let any_input = Parser.any_command_start Lexer.token !Setup.lexbuf in
  last_pos := any_input.pos ;
  check_state_at_before any_input.pos ;
  let tc =
    match any_input.el with
    | Types.ATopCommand tc -> tc
    | Types.ACommon cc -> Types.TopCommon cc
    | Types.ACommand cmd ->
        failwithf
          "Unexpected proof command outside proof \
           (no proof in progress?): %s"
          (command_to_string cmd)
  in
  let cmd_string = top_command_to_string tc in
  run_top_command frames tc any_input.pos cmd_string

(* Called by [run_top_command] once setup is done. *)
(* Executes the top-command match; pure over [frames]. *)
and exec_resolved_top frames input thm_id =
  let next_state =
    begin match input.el with
    | TheoremBlock decls -> begin
        let results = prepare_theorems frames decls in
        let label =
          String.concat ", " (List.map (fun r -> r.result_name) results)
        in
        let goal =
          Metaterm.conjoin (List.map (fun r -> r.result_stmt) results)
        in
        let next = begin_proof ~frames ~thm_id ~thm:label ~results goal in
        if !Setup.annotate then
          Output.message "theorem_state"
            ~fields:
              [ "thm_id", `Int thm_id ;
                "theorem", `String label ;
                "state", state_json () ]
          |> Output.commit_message ;
        next
      end
    | Axiom (name, tys, thm) ->
        let thm =
          Frame.Typing.type_umetaterm ~allow_objseq:(!Setup.file_kind <> `thmod) frames thm
        in
        check_theorem ~bound:(Frame.all_params frames) tys thm ;
        let frames = Frame.add_lemma frames name tys thm Axiomatic in
        Setup.axioms := name :: !Setup.axioms ;
        Process_top frames
    | SSplit (name, names) ->
        let (_, _, fin) =
          match Frame.get_lemma frames name with
          | Some l -> l
          | None -> failwithf "Could not find theorem named %S" name
        in
        let gen_thms = Prover.create_split_theorems frames name names in
        let frames =
          List.fold_left
            (fun frames (n, (tys, t)) ->
              if not !Setup.quiet then
                Output.msg_format "%t" (Prover.print_theorem n (tys, t)) ;
              Frame.add_lemma frames n tys t fin)
            frames gen_thms
        in
        if fin = Unfinished && List.mem name !Setup.unfinished then
          Setup.unfinished :=
            List.map fst gen_thms @ !Setup.unfinished ;
        if fin = Axiomatic && not (List.mem name !Setup.axioms) then
          Setup.axioms :=
            name :: List.map fst gen_thms @ !Setup.axioms ;
        Process_top frames
    | Define _ ->
        let strat_errors =
          Frame.in_module frames || !stratification_warnings_are_errors
        in
        let (def, _) =
          Prover.register_definition ~strat_errors
            ~allow_objseq:(!Setup.file_kind <> `thmod)
            ~bound_tyvars:(Frame.all_params frames) frames input.el
        in
        Process_top (Frame.add_define frames def)
    | Suspend (head, test) ->
        let g = Compute.make_guard frames ~head ~test in
        Process_top (Frame.add_guard frames g)
    | TopCommon Back ->
        (if !Setup.mode = `interactive then State.Undo.back 2
         else
           failwith
             "Cannot use interactive commands in non-interactive mode") ;
        !processing_state
    | TopCommon Reset ->
        (if !Setup.mode = `interactive then State.Undo.reset ()
         else
           failwith
             "Cannot use interactive commands in non-interactive mode") ;
        !processing_state
    | TopCommon (Set (k, v)) -> set k v ; Process_top frames
    | TopCommon (Show n) ->
        Output.msg_format "%t" (Prover.show frames n) ;
        Process_top frames
    | TopCommon (ShowModule src) ->
        Thmod.show_module ~load:load_thmod_artifact frames src ;
        Process_top frames
    | TopCommon Quit -> raise End_of_file
    | Import (filename, pos, withs) ->
        let frames = Frame.finalize_spec frames in
        let frames = Frame.add_import frames filename withs in
        let frames =
          Thm.import ~load:load_thm_artifact ~wrt:!Setup.input
            pos filename withs frames
        in
        Process_top frames
    | Module (name, params) ->
        Process_top (Thmod.process_module frames name params)
    | End name ->
        Process_top (Thmod.process_end frames name)
    | ImportModule mi -> begin
        let () = match mi.source with
          | QuoteSource (file, pos) ->
              if !Setup.annotate then
                let file = Filepath.normalize ~wrt:!Setup.input file in
                Output.link_message ~pos ~url:(file ^ ".html")
          | NameSource _ -> () in
        let frames = Thmod.import_module ~load:load_thmod_artifact frames mi in
        Process_top frames
      end
    | Specification (filename, pos) -> begin
        let filename = Filepath.normalize ~wrt:!Setup.input filename in
        let frames = Thm.read_specification frames filename in
        if !Setup.annotate then
          Output.link_message ~pos ~url:(filename ^ ".lp.html") ;
        Process_top frames
      end
    | Query q -> query frames q ; Process_top frames
    | Kind (ids, knd) ->
        Process_top (Frame.add_kind frames ids knd)
    | Type (ids, ty) ->
        let is_declared_predicate =
          match observe_ty ty with Ty (_, aty) -> aty = propaty
        in
        let typarams =
          if Frame.in_module frames && is_declared_predicate
             && contains_prop_argument ty
          then begin
            let name =
              match ids with
              | id :: _ -> id
              | [] -> "<unknown>"
            in
            failwithf
              "Declared predicate %s may not take an argument containing \
               prop"
              name
          end
          else List.minus (get_typaram ty) (Frame.all_params frames)
        in
        Process_top (Frame.add_type frames ids typarams ty)
    | InductiveType (headers, ctors) ->
        List.iter begin fun (id, _) ->
          if Frame.get_kind frames id <> None then
            failwithf "Type constructor %s already exists" id
        end headers ;
        let frames =
          List.fold_left
            (fun fr (id, knd) -> Frame.add_kind fr [id] knd)
            frames headers
        in
        let decl = Prover.validate_inductive_type frames headers ctors in
        let frames = Frame.add_inductive_types frames ctors in
        let def = Prover.build_inductive_def frames decl in
        Process_top (Frame.add_inductive frames decl def)
    | InductiveTypeRetro ids ->
        let (headers, ctors) =
          Frame.collect_retroactive_inductive frames ids
        in
        let decl =
          Prover.validate_inductive_type ~allow_existing:true
            frames headers ctors
        in
        let def = Prover.build_inductive_def frames decl in
        Process_top (Frame.add_retroactive_inductive frames decl def)
    | Close atys ->
        let sr' = Prover.close_types frames atys in
        let sr_before = Frame.get_sr frames in
        let pairs =
          List.map
            (fun aty -> (aty, Subordination.subordinates sr_before aty))
            atys
        in
        Process_top (Frame.add_close frames pairs sr')
    end
  in
  if not !Setup.annotate && not !Setup.quiet then Output.blank_line () ;
  next_state

(* Called by normal and skip paths with a parsed command. *)
(* Echoes, annotates, then calls [exec_resolved_top]. *)
and run_top_command frames tc pos cmd_string =
  last_pos := pos ;
  let input = { el = tc ; pos } in
  if !Setup.mode <> `interactive && not !Setup.quiet then
    Output.non_annot "%s.\n%!" cmd_string ;
  Thmod.check_structure frames input.el ;
  let thm_id =
    if not !Setup.annotate then -1
    else
      let annot =
        Output.message "top_command"
          ~fields:
            ((if fst input.pos = Lexing.dummy_pos then []
              else ["range", json_of_position input.pos])
             @ ["command", `String cmd_string])
      in
      Output.commit_message annot ;
      annot.id
  in
  let next_state = exec_resolved_top frames input thm_id in
  check_state_at_after pos ;
  next_state

and admit_theorem frames tc pos cmd_string =
  last_pos := pos ;
  let input = { el = tc ; pos } in
  if !Setup.mode <> `interactive && not !Setup.quiet then
    Output.non_annot "%s.\n%!" cmd_string ;
  Thmod.check_structure frames input.el ;
  let thm_id =
    if not !Setup.annotate then -1
    else
      let annot =
        Output.message "top_command"
          ~fields:
            ((if fst input.pos = Lexing.dummy_pos then []
              else ["range", json_of_position input.pos])
             @ ["command", `String cmd_string])
      in
      Output.commit_message annot ;
      annot.id
  in
  let frames =
    let decls =
      match input.el with
      | TheoremBlock decls -> decls
      | _ -> [%bug] "admit_theorem called on non-theorem"
    in
    let results = prepare_theorems frames decls in
    List.fold_left
      (fun frames result ->
         Frame.add_lemma frames result.result_name
           result.result_typarams result.result_stmt Finished)
      frames results
  in
  ignore thm_id ;
  if not !Setup.annotate && not !Setup.quiet then Output.blank_line () ;
  Process_top frames

(* Called by [process_top1_body] when [--skip] applies. *)
(* Admits/ignores pre-target commands, else resumes normally. *)
and process_top1_body_skip frames =
  last_pos := Extensions.ghost_pos ;
  let pre_lnum = (!Setup.lexbuf).Lexing.lex_curr_p.Lexing.pos_lnum in
  let any_input =
    Parser.any_command_start Lexer.token !Setup.lexbuf
  in
  last_pos := any_input.pos ;
  let start_line =
    let (p1, _) = any_input.pos in
    if p1 == Lexing.dummy_pos then pre_lnum
    else p1.Lexing.pos_lnum
  in
  let is_before =
    match !Setup.skip_to with
    | Some (Setup.Skip_line n) -> start_line < n
    | Some (Setup.Skip_theorem _) -> not !Setup.skip_reached
    | None -> false
  in
  let is_target tc =
    match !Setup.skip_to with
    | Some (Setup.Skip_theorem target) ->
        List.mem target (theorem_names tc)
    | _ -> false
  in
  begin match any_input.el with
  | Types.ATopCommand tc ->
      let cmd_string = top_command_to_string tc in
      if is_target tc then Setup.skip_reached := true ;
      if is_before && not (is_target tc) then
        begin match tc with
        | TheoremBlock _ ->
            admit_theorem frames tc any_input.pos cmd_string
        | _ -> run_top_command frames tc any_input.pos cmd_string
        end
      else begin
        check_state_at_before any_input.pos ;
        run_top_command frames tc any_input.pos cmd_string
      end
  | Types.ACommon cc ->
      let tc = Types.TopCommon cc in
      let cmd_string = top_command_to_string tc in
      if not is_before then check_state_at_before any_input.pos ;
      run_top_command frames tc any_input.pos cmd_string
  | Types.ACommand _ ->
      if is_before then Process_top frames
      else
        begin match !Setup.skip_to with
        | Some (Setup.Skip_line n) ->
            failwithf
              "Cannot skip to line %d: inside proof" n
        | _ -> failwith "Stray proof command outside proof"
        end
  end

(* Called by [process_top1] as the top-level step. *)
(* Dispatches to normal or skip handling via [Setup.skip_to]. *)
and process_top1_body frames =
  match !Setup.skip_to with
  | None -> process_top1_body_normal frames
  | Some _ -> process_top1_body_skip frames

(* Interactive skip step: admits theorems and ignores proof-body
   commands while keeping [Setup.mode = `interactive]. *)
and process1_skip state =
  processing_state := state ;
  State.Undo.push () ;
  match state with
  | Process_proof _ ->
      Error (Runtime_error "process1_skip called inside proof")
  | Process_top frames -> begin
      try
        last_pos := Extensions.ghost_pos ;
        let any_input =
          Parser.any_command_start Lexer.token !Setup.lexbuf
        in
        last_pos := any_input.pos ;
        let next =
          match any_input.el with
          | Types.ATopCommand ((TheoremBlock _) as tc) ->
              admit_theorem frames tc any_input.pos (top_command_to_string tc)
          | Types.ATopCommand tc ->
              run_top_command frames tc any_input.pos (top_command_to_string tc)
          | Types.ACommon cc ->
              let tc = Types.TopCommon cc in
              run_top_command frames tc any_input.pos (top_command_to_string tc)
          | Types.ACommand _ -> Process_top frames
        in
        processing_state := next ;
        Ok next
      with
      | e -> Error (handle_process_exception e)
    end

and load_thm_artifact ~modname =
  Thm.Codec.load
    ~process:process1
    ~extract:(function
      | Process_top fs -> Thm.extract_artifact (Frame.finalize_spec fs)
      | Process_proof ctx ->
          Thm.extract_artifact (Frame.finalize_spec ctx.frames))
    ~init:(Process_top Frame.initial)
    ~modname

and load_thmod_artifact ~modname =
  let extract = function
    | Process_top fs ->
        (match Frame.get_completed_thmod fs with
         | Some tmpl -> tmpl
         | None -> failwith "A .thmod must contain a top-level module")
    | Process_proof _ ->
        failwith "Incomplete proof in .thmod"
  in
  Thmod.Codec.load
    ~process:process1
    ~extract
    ~init:(Process_top Frame.initial)
    ~modname

(* Session snapshot and greeting *)

let initial_snapshot = State.snapshot ()

let () = Setup.initial_snapshot := Some initial_snapshot

let welcome_msg =
  Printf.sprintf "Welcome to Abella %s.\n" Version.version
