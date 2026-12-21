(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Term
open Typing
open Metaterm
open Tactics
open Checks
open Types
open Extensions
open Unifyty

open Result.Syntax

module H = Hashtbl

(* Global flags, tables and helpers shared by the tactics *)

let strict_names : [`relaxed | `warn | `strict] ref = ref `relaxed

let alt_for_subgoal ?hint i =
  match hint with
  | Some hint -> List.nth_or_last hint i
  | None -> None

let name_hint_at hints i =
  match List.nth_opt hints i with
  | Some (Hint.User name) -> Some name
  | Some (Hint.Repeat base) -> Some base
  | Some System -> None
  | None ->
      (match List.rev hints with
       | Hint.Repeat base :: _ -> Some base
       | _ -> None)

(* Only a trailing `H*` repeats (as `H`); otherwise extras get
   system-generated names, i.e. a missing hint behaves as `_`.
   A `*` on a non-final hint is ignored. Var hints never repeat. *)
let var_hint_at hints i =
  match List.nth_opt hints i with
  | Some (Hint.User name) -> Some name
  | Some (Hint.Repeat base) -> Some base
  | Some System | None -> None

let show_instantiations = State.rref false
let search_depth = State.rref 5

(* Subgoal display budgets *)

type subgoal_max = {
  default : int ;
  map : int IntMap.t ;
}
let subgoal_max_init = { default = max_int ;
                         map = IntMap.empty }
let subgoal_max : subgoal_max ref = State.rref subgoal_max_init
let reset_subgoal_max () =
  subgoal_max := subgoal_max_init
let set_subgoal_max_default default =
  let smax = !subgoal_max in
  subgoal_max := { smax with default }
let set_subgoal_max ndps =
  let smax = !subgoal_max in
  let map = List.fold_left begin
      fun map (dp, n) ->
        let n = Option.value ~default:max_int n in
        IntMap.add dp n map
    end smax.map ndps in
  subgoal_max := { smax with map }

(* Read access for the driver, which keeps its own
   pending subgoals but honors the same display budgets. *)
let subgoal_max_default () = !subgoal_max.default

let subgoal_max_at dp =
  try Some (IntMap.find dp !subgoal_max.map)
  with Not_found -> None

let user_name_message kind name =
  Printf.sprintf "%s name %s is system-generated" kind name
let stmt_name = function
  | Keep (h, _) | Remove (h, _) -> h
exception End_proof of [`completed of fin | `aborted]

(* Showing theorems *)

let print_theorem name (tys, thm) fmt =
  Format.fprintf fmt "@[<hv2>Theorem %s%s :@ %a@].@."
    name (gen_to_string tys) format_metaterm thm

(* Splitting theorems *)

let decompose_forall_nabla t =
  match t with
  | Binding(Forall, foralls, Binding(Nabla, nablas, body)) ->
      (foralls, nablas, body)
  | Binding(Forall, foralls, body) ->
      (foralls, [], body)
  | Binding(Nabla, nablas, body) ->
      ([], nablas, body)
  | _ ->
      ([], [], t)

let multiarrow arrows body =
  let rec aux = function
    | h::hs -> Arrow(h, aux hs)
    | [] -> body
  in
  aux arrows
let split_theorem ?(sr=Subordination.empty) (tys, thm) =
  let foralls, nablas, body = decompose_forall_nabla thm in
  let arrows, conj = decompose_arrow body in
  let nabla_consts = List.map (fun (x, ty) -> const x ty) nablas in
  let lift t =
    let iforalls, inablas, ibody = decompose_forall_nabla t in
    (* Raise iforalls over nablas *)
    let alist, iforall_vars =
      fresh_raised_alist ~used:[] ~sr ~tag:Constant
        ~support:nabla_consts iforalls
    in
    let iforalls = List.map (fun x -> (term_to_name x, tc [] x)) iforall_vars in
    let ibody = replace_metaterm_vars ~tag:Constant alist ibody in
    let thm = forall (foralls @ iforalls)
        (nabla (nablas @ inablas)
           (multiarrow arrows ibody)) in
    (tys, thm)
  in
  List.map lift (and_to_list conj)

(* Immutable sequents and tactics *)

(* Sequent *)

type hyp = {
  id : id ;
  term : metaterm ;
  abbrev : string option ;
  user_named : bool ;
}

type subgoal_origin = {
  base_vars : (id * term) list ;
  base_user_vars : Iset.t ;
  base_hyps : hyp list ;
  base_goal : metaterm ;
  base_count : int ;
  new_vars : (id * term) list ;
  new_hyps : metaterm list ;
  raw_bind_state : Term.bind_state ;
  raw_var_names : (string * string) list ;
  tactic_alt : Hint.alt option ;
  spec_applied : bool ;
}

(* [activate] restores the global [Term] bind state captured for
   this subgoal. The input to every tactic is assumed activated; of
   the returned subgoals the first is active ([activate] is a
   no-op) and the rest are inactive. The scheduler calls
   [activate_sequent] before focusing an inactive subgoal. *)
type sequent = {
  vars : (id * term) list ;
  user_vars : Iset.t ;
  hyps : hyp list ;
  goal : metaterm ;
  count : int ;
  name : string ;
  next_subgoal_id : int ;
  active : bool ;
  activate : unit -> unit ;
  origin : subgoal_origin option ;
}

let noop () = ()

let empty_sequent goal =
  { vars = [] ; user_vars = Iset.empty ; hyps = [] ; goal ;
    count = 0 ; name = "" ; next_subgoal_id = 1 ;
    active = true ; activate = noop ; origin = None }

let combine_outer_alt earlier later =
  match earlier, later with
  | None, alt | alt, None -> alt
  | Some earlier, Some later ->
      Some Hint.{
        vars = (if later.vars <> [] then later.vars else earlier.vars) ;
        hyps = (if later.hyps <> [] then later.hyps else earlier.hyps) ;
      }

let raw_var_names_of new_vars renames =
  let from_renames =
    List.flatten_map
      (fun (_, alist) ->
        List.map
          (fun (old_name, new_var) ->
            (Term.term_to_name new_var, old_name))
          alist)
      renames
  in
  let from_new_vars =
    List.map (fun (name, _) -> (name, name)) new_vars
  in
  from_renames @ from_new_vars

let make_origin ~base ?(base_goal = base.goal)
    ?(new_vars = []) ?(new_hyps = [])
    ~raw_bind_state ?(renames = []) ?tactic_alt () =
  let raw_var_names = raw_var_names_of new_vars renames in
  let previous =
    match base.origin with
    | Some orig when not orig.spec_applied -> Some orig
    | _ -> None
  in
  match previous with
  | None ->
      Some {
        base_vars = base.vars ;
        base_user_vars = base.user_vars ;
        base_hyps = base.hyps ;
        base_goal ;
        base_count = base.count ;
        new_vars ;
        new_hyps ;
        raw_bind_state ;
        raw_var_names ;
        tactic_alt ;
        spec_applied = false ;
      }
  | Some prev ->
      Some {
        base_vars = prev.base_vars ;
        base_user_vars = prev.base_user_vars ;
        base_hyps = prev.base_hyps ;
        base_goal = prev.base_goal ;
        base_count = prev.base_count ;
        new_vars = prev.new_vars @ new_vars ;
        new_hyps = prev.new_hyps @ new_hyps ;
        raw_bind_state ;
        raw_var_names = raw_var_names @ prev.raw_var_names ;
        tactic_alt = combine_outer_alt prev.tactic_alt tactic_alt ;
        spec_applied = false ;
      }

(* [keep_active sq sq'] preserves activation for tactics with
   a single outcome: the result stays focused, so the global
   bind state already corresponds to it. In-place tactics clear
   [origin]. *)
let keep_active sq sq' =
  { sq' with active = sq.active ; activate = sq.activate ; origin = None }

let activate_sequent sq =
  if sq.active then sq
  else begin
    sq.activate () ;
    { sq with active = true ; activate = noop }
  end

let deactivate_sequent sq =
  if not sq.active then sq
  else
    let bs = Term.get_bind_state () in
    { sq with
      active = false ;
      activate =
        (fun () ->
          Term.set_bind_state bs) }

(* Several subgoals are numbered from [next_subgoal_id];
   a single subgoal keeps its name. *)
let name_subgoals base subs =
  match subs with
  | [] | [_] -> subs
  | _ ->
      List.mapi
        (fun i sq ->
          let idx = base.next_subgoal_id + i in
          let name =
            if base.name = "" then string_of_int idx
            else base.name ^ "." ^ string_of_int idx
          in
          { sq with name ; next_subgoal_id = 1 })
        subs

let normalize_sequent sq =
  { sq with
    goal = normalize sq.goal ;
    hyps = List.map (fun h -> { h with term = normalize h.term })
        sq.hyps }

(* Pure sequent helpers *)

let fresh_hyp_name sq base =
  if base = "" then ({ sq with count = sq.count + 1 },
                     "H" ^ string_of_int (sq.count + 1))
  else (sq, fresh_name base
              (List.map (fun h -> (h.id, ())) sq.hyps))

let update_hyp_count sq name =
  if name = "" || name.[0] <> 'H' then sq
  else match int_of_string (String.sub name 1 (String.length name - 1)) with
  | n -> { sq with count = max sq.count n }
  | exception _ -> sq

let unsafe_add_hyp sq ?(user_named = false) name term =
  { sq with
    hyps = sq.hyps
           @ [{ id = name ; term ; abbrev = None ; user_named }] }

let add_auto_hyp sq ?(base = "") term =
  let sq, name = fresh_hyp_name sq base in
  unsafe_add_hyp (update_hyp_count sq name) name term

let add_hyp sq ?name term =
  match name with
  | None -> add_auto_hyp sq term
  | Some name ->
      let sq, name = fresh_hyp_name sq name in
      unsafe_add_hyp (update_hyp_count sq name)
        ~user_named:true name term

let add_named_hyp sq base term =
  let used =
    List.map (fun (x, _) -> (x, ())) sq.vars
    @ List.map (fun h -> (h.id, ())) sq.hyps
  in
  let name = fresh_name base used in
  unsafe_add_hyp (update_hyp_count sq name)
    ~user_named:true name term

let add_hyps_with_hint sq ?(auto_base = "") (alt : Hint.alt option) hyps =
  let _, sq =
    List.fold_left
      (fun (i, sq) hyp ->
        let hint =
          Option.bind alt (fun a -> name_hint_at a.hyps i)
        in
        let sq =
          match hint with
          | Some base -> add_named_hyp sq base hyp
          | None -> add_auto_hyp sq ~base:auto_base hyp
        in
        (i + 1, sq))
      (0, sq) hyps
  in
  sq

let add_hyp_with_hint sq alt term = add_hyps_with_hint sq alt [term]

let add_var sq ?(user = false) ((name, _) as v) =
  let sq = { sq with vars = sq.vars @ [v] } in
  if user then { sq with user_vars = Iset.add name sq.user_vars }
  else sq

let add_if_new_var sq ?(user = false) ((name, _) as v) =
  if List.mem_assoc name sq.vars then sq else add_var sq ~user v

let replace_hyp sq name t =
  { sq with
    hyps = List.map
        (fun h -> if h.id = name then { h with term = t } else h)
        sq.hyps }

let nominal_vars_of_sequent sq =
  let terms =
    collect_terms sq.goal
    @ List.flatten_map (fun h -> collect_terms h.term) sq.hyps
  in
  find_var_refs Nominal terms |> List.map term_to_var

let update_self_bound_vars sq =
  { sq with
    vars = List.map
        (fun (id, term) ->
          match term_head term with
          | Some (v, _) when term_to_name v = id -> (id, v)
          | _ -> (id, term))
        sq.vars }

(* Statement resolution (pure variant of [get_stmt_clearly]) *)

let get_hyp sq name =
  List.find_opt (fun h -> h.id = name) sq.hyps
  |> Option.map (fun h -> h.term)

let is_hyp sq name = Option.is_some (get_hyp sq name)

(* Renaming (pure) *)

let rename_described sq ~hints ~base vars
    : (sequent * (tag * (string * term) list) list, string) result =
  let used =
    ref (List.map (fun (name, _) -> (name, ())) base.vars
         @ List.map (fun h -> (h.id, ())) sq.hyps
         @ List.map (fun (v : var) -> (v.name, ()))
             (nominal_vars_of_sequent sq))
  in
  let rec collect i acc = function
    | [] -> Result.ok (List.rev acc)
    | ((old_var : var), in_sequent) :: rest -> begin
        match var_hint_at hints i with
        | None ->
            used := (old_var.name, ()) :: !used ;
            collect (i + 1) acc rest
        | Some base_name ->
            let new_name =
              if old_var.tag = Nominal then
                if not (is_nominal_name base_name) then
                  Result.error
                    (Printf.sprintf
                       "Hint %S is not a valid nominal constant name; \
                        use n<number>"
                       base_name)
                else
                  let used_for_hint =
                    List.remove_assoc old_var.name !used
                  in
                  if List.mem_assoc base_name used_for_hint then
                    Result.error
                      (Printf.sprintf
                         "Nominal hint %S is already free in the subgoal"
                         base_name)
                  else Result.ok base_name
              else if is_nominal_name base_name then
                Result.error
                  (Printf.sprintf
                     "Hint %S is reserved for nominal constants"
                     base_name)
              else Result.ok (fresh_name base_name !used)
            in
            begin match new_name with
            | Result.Error _ as e -> e
            | Result.Ok new_name ->
                used := (new_name, ()) :: !used ;
                let new_var =
                  var old_var.tag new_name old_var.ts old_var.ty
                in
                collect (i + 1)
                  ((old_var.tag, old_var.name, new_name, new_var,
                    in_sequent)
                   :: acc)
                  rest
            end
      end
  in
  match collect 0 [] vars with
  | Result.Error _ as e -> e
  | Result.Ok [] -> Result.ok (sq, [])
  | Result.Ok renames ->
      let tag_groups =
        List.fold_left
          (fun groups (tag, old_name, _, new_var, _) ->
            let old =
              try List.assoc tag groups with Not_found -> []
            in
            (tag, (old_name, new_var) :: old)
            :: List.remove_assoc tag groups)
          [] renames
      in
      let rename_in_metaterm mt =
        List.fold_left
          (fun mt (tag, alist) -> replace_metaterm_vars ~tag alist mt)
          mt tag_groups
      in
      Result.ok
        ({ sq with
          goal = rename_in_metaterm sq.goal ;
          hyps = List.map
              (fun h -> { h with term = rename_in_metaterm h.term })
              sq.hyps ;
          vars = List.map
              (fun (name, term) ->
                (* Keep non-renamed entries as their original [Ptr] cells;
                   bound pointers are updated via [rename_bind_state]. *)
                match List.find_opt
                    (fun (_, old_name, _, _, in_sequent) ->
                      in_sequent && old_name = name)
                    renames with
                | Some (_, _, new_name, new_var, _) -> (new_name, new_var)
                | None -> (name, term))
              sq.vars ;
          user_vars =
            let old_names =
              List.fold_left
                (fun acc (_, old_name, _, _, in_sequent) ->
                  if in_sequent then Iset.add old_name acc
                  else acc)
                Iset.empty renames
            in
            let new_names =
              List.fold_left
                (fun acc (_, _, new_name, _, in_sequent) ->
                  if in_sequent then Iset.add new_name acc
                  else acc)
                Iset.empty renames
            in
            Iset.union (Iset.diff sq.user_vars old_names) new_names },
         tag_groups)

let rename_described_spec sq ~hints ~base ~raw_names vars
    : (sequent * (tag * (string * term) list) list, string) result =
  let used =
    ref (List.map (fun (name, _) -> (name, ())) base.vars
         @ List.map (fun h -> (h.id, ())) sq.hyps
         @ List.map (fun (v : var) -> (v.name, ()))
             (nominal_vars_of_sequent sq))
  in
  let rec collect i acc = function
    | [] -> Result.ok (List.rev acc)
    | ((old_var : var), in_sequent) :: rest -> begin
        let raw_name =
          match List.assoc_opt old_var.name raw_names with
          | Some raw_name -> raw_name
          | None -> old_var.name
        in
        let hint = var_hint_at hints i in
        let choice =
          match hint with
          | Some base_name ->
              let new_name =
                if old_var.tag = Nominal then
                  if not (is_nominal_name base_name) then
                    Result.error
                      (Printf.sprintf
                         "Hint %S is not a valid nominal constant name; \
                          use n<number>"
                         base_name)
                  else
                    let used_for_hint =
                      List.remove_assoc old_var.name !used
                    in
                    if List.mem_assoc base_name used_for_hint then
                      Result.error
                        (Printf.sprintf
                           "Nominal hint %S is already free in the subgoal"
                           base_name)
                    else Result.ok base_name
                else if is_nominal_name base_name then
                  Result.error
                    (Printf.sprintf
                       "Hint %S is reserved for nominal constants"
                       base_name)
                else Result.ok (fresh_name base_name !used)
              in
              Result.map (fun new_name -> (new_name, true)) new_name
          | None ->
              if old_var.tag = Nominal then
                let new_name =
                  if raw_name = old_var.name then old_var.name
                  else if not (is_nominal_name raw_name) then old_var.name
                  else
                    let used_for_hint =
                      List.remove_assoc old_var.name !used
                    in
                    if List.mem_assoc raw_name used_for_hint then
                      fresh_name raw_name !used
                    else raw_name
                in
                Result.ok (new_name, false)
              else
                let new_name =
                  if raw_name = old_var.name then raw_name
                  else fresh_name raw_name !used
                in
                Result.ok (new_name, false)
        in
        match choice with
        | Result.Error _ as e -> e
        | Result.Ok (new_name, user) ->
            used := (new_name, ()) :: !used ;
            let new_var_term =
              if new_name = old_var.name then None
              else Some (var old_var.tag new_name old_var.ts old_var.ty)
            in
            collect (i + 1)
              ((old_var.tag, old_var.name, new_name, new_var_term,
                in_sequent, user) :: acc)
              rest
      end
  in
  match collect 0 [] vars with
  | Result.Error _ as e -> e
  | Result.Ok entries ->
      let effective =
        List.filter_map
          (fun (tag, old_name, new_name, new_var_term, in_sequent, _user) ->
            match new_var_term with
            | Some new_var ->
                Some (tag, old_name, new_name, new_var, in_sequent)
            | None -> None)
          entries
      in
      let tag_groups =
        List.fold_left
          (fun groups (tag, old_name, _, new_var, _) ->
            let old =
              try List.assoc tag groups with Not_found -> []
            in
            (tag, (old_name, new_var) :: old)
            :: List.remove_assoc tag groups)
          [] effective
      in
      let rename_in_metaterm mt =
        List.fold_left
          (fun mt (tag, alist) -> replace_metaterm_vars ~tag alist mt)
          mt tag_groups
      in
      let old_user_names =
        List.fold_left
          (fun acc (_, old_name, _, _, in_sequent, _) ->
            if in_sequent then Iset.add old_name acc else acc)
          Iset.empty entries
      in
      let new_user_names =
        List.fold_left
          (fun acc (_, _, new_name, _, in_sequent, user) ->
            if in_sequent && user then Iset.add new_name acc else acc)
          Iset.empty entries
      in
      Result.ok
        ({ sq with
          goal = rename_in_metaterm sq.goal ;
          hyps = List.map
              (fun h -> { h with term = rename_in_metaterm h.term })
              sq.hyps ;
          vars = List.map
              (fun (name, term) ->
                match List.find_opt
                    (fun (_, old_name, _, _, in_sequent) ->
                      in_sequent && old_name = name)
                    effective with
                | Some (_, _, new_name, new_var, _) ->
                    (new_name, new_var)
                | None -> (name, term))
              sq.vars ;
          user_vars =
            Iset.union
              (Iset.diff sq.user_vars old_user_names)
              new_user_names },
         tag_groups)

let rename_new_vars sq ?(alt : Hint.alt option) ~base ()
    : (sequent * (tag * (string * term) list) list, string) result =
  let hints =
    match alt with None -> [] | Some a -> a.vars
  in
  if hints = [] then Result.ok (sq, [])
  else
    let new_eigen =
      List.filter
        (fun (name, term) ->
          (not (List.mem_assoc name base.vars)) && is_free term)
        sq.vars
    in
    let new_eigen_names = List.map fst new_eigen in
    let base_nominals =
      List.map (fun (v : var) -> v.name)
        (nominal_vars_of_sequent base)
    in
    let new_nominals =
      nominal_vars_of_sequent sq
      |> List.filter (fun (v : var) ->
          (not (List.mem v.name base_nominals))
          && not (List.mem v.name new_eigen_names))
    in
    let described =
      List.map (fun (_, term) -> (term_to_var term, true)) new_eigen
      @ List.map (fun (v : var) -> (v, false)) new_nominals
    in
    rename_described sq ~hints ~base described

(* Rewrite the terms in a bind state according to renames produced
   by [rename_described]. This keeps stored bind states consistent
   with renamed sequents: without it, focusing such a subgoal
   restores bindings that mention pre-rename variables absent from
   the sequent's variable list. Only new values are rewritten;
   keys are untouched since renamed variables are always free
   (and hence never bound). *)
let rename_bind_state groups (bs : Term.bind_state) : Term.bind_state =
  let rename t =
    List.fold_left
      (fun t (tag, alist) -> Metaterm.replace_term_vars ~tag alist t)
      t groups
  in
  Term.map_bind_state_terms rename bs

(* Shared guards *)

(* Map the [is_tactic_failure] exception set to a string
   error at the tactic boundary; anything else (bugs,
   interrupts) keeps propagating. *)
let tactic_failure_message = function
  | Failure msg -> Some msg
  | Unify.UnifyFailure fl ->
      Some (Unify.explain_failure fl)
  | Unify.UnifyError err -> Some (Unify.explain_error err)
  | Unifyty.InstGenericTyvar (v, ty) ->
      Some
        (Unify.explain_error (Unify.InstGenericTyvar (v, ty)))
  | TypeInferenceFailure (exp, act, _) ->
      Some
        (Printf.sprintf "expected %s but got %s"
           (ty_to_string exp) (ty_to_string act))
  | _ -> None

let map_tactic_failure f =
  try f ()
  with e -> begin
    match tactic_failure_message e with
    | Some msg -> Result.error msg
    | None -> raise e
  end

let logic_variable_message =
  {|Found logic variable at toplevel.
This usually means that the `search` tactic could not fully solve a goal.
Note: the `search` tactic may have been invoked implicitly by `apply`,
`backchain`, etc. with unknown arguments.|}

(* Name warnings: silent unless
   [strict_names] is [`warn] (print) or [`strict]
   (abort). Raised as [Strict_name] rather than [Failure] so
   [map_tactic_failure] lets them through: like the original,
   they abort the whole tactic rather than becoming tactic
   errors. The driver converts them back to [Failure]. *)
exception Strict_name of string

let report_user_name kind name =
  match !strict_names with
  | `relaxed -> ()
  | `warn ->
      Output.msg_printf "Warning: %s"
        (user_name_message kind name)
  | `strict ->
      raise (Strict_name (user_name_message kind name))

let warn_hyp_name sq name =
  match !strict_names with
  | `relaxed -> ()
  | `warn | `strict -> begin
      match List.find_opt (fun (h : hyp) -> h.id = name) sq.hyps with
      | Some h when not h.user_named ->
          report_user_name "hypothesis" name
      | _ -> ()
    end

let warn_var_name sq name =
  match !strict_names with
  | `relaxed -> ()
  | `warn | `strict ->
      if not (is_nominal_name name)
         && List.mem_assoc name sq.vars
         && not (Iset.mem name sq.user_vars)
      then report_user_name "variable" name

let warn_label_name sq name =
  if is_hyp sq name then warn_hyp_name sq name
  else if List.mem_assoc name sq.vars then warn_var_name sq name

let warn_term_vars sq term =
  let names =
    List.map fst (term_vars_alist Eigen [term])
    @ List.map fst (term_vars_alist Nominal [term])
    @ List.map fst (term_vars_alist Logic [term])
  in
  List.iter (warn_var_name sq) (List.unique names)

let warn_metaterm_vars sq term =
  let names =
    List.map fst (metaterm_vars_alist Eigen term)
    @ List.map fst (metaterm_vars_alist Nominal term)
    @ List.map fst (metaterm_vars_alist Logic term)
  in
  List.iter (warn_var_name sq) (List.unique names)

let warn_clearable sq = function
  | Keep (h, _) -> warn_hyp_name sq h
  | Remove (h, []) -> warn_hyp_name sq h
  | Remove (_, _ :: _) -> ()

let rec warn_witness sq = function
  | WHyp h -> warn_hyp_name sq h
  | WLeft w | WRight w -> warn_witness sq w
  | WSplit (w1, w2) -> warn_witness sq w1 ; warn_witness sq w2
  | WForall (_, w) | WIntros (_, w) -> warn_witness sq w
  | WExists (bs, w) ->
      List.iter (fun (_, ut) -> warn_term_vars sq (uterm_to_term ut)) bs ;
      warn_witness sq w
  | WUnfold (_, _, ws) -> List.iter (warn_witness sq) ws
  | WTrue | WReflexive | WMagic -> ()

let next_restriction sq =
  1
  + (sq.hyps |> List.map (fun h -> h.term)
     |> List.map get_max_restriction |> List.max)

let rec nth_product n term =
  match term with
  | Binding (Forall, _, body) -> nth_product n body
  | Binding (Nabla, _, body) -> nth_product n body
  | Arrow (left, right) ->
      if n = 1 then Result.ok left else nth_product (n - 1) right
  | _ -> Result.error "Can only induct on predicates and judgments"

(* Pure tactics (independent of Frame) *)

let has_inductive_hyps hyp =
  let rec aux term =
    match term with
    | Binding (Forall, _, body) -> aux body
    | Binding (Nabla, _, body) -> aux body
    | Arrow (Obj (_, Smaller _), _) -> true
    | Arrow (Pred (_, Smaller _), _) -> true
    | Arrow (_left, right) -> aux right
    | _ -> false
  in
  aux hyp.term

let remove_inductive_hypotheses hyps =
  List.remove_all has_inductive_hyps hyps

let has_coinductive_result hyp =
  let rec aux term nested =
    match term with
    | Binding (Forall, _, body) -> aux body true
    | Binding (Nabla, _, body) -> aux body true
    | Arrow (_left, right) -> aux right true
    | Pred (_, CoSmaller _) -> nested
    | Pred (_, CoEqual _) -> nested
    | _ -> false
  in
  aux hyp.term false

let remove_coinductive_hypotheses hyps =
  List.remove_all has_coinductive_result hyps

let split sq propagate_result : (sequent list, string) result =
  let conjs = and_to_list sq.goal in
  if List.length conjs = 1 then Result.error "Needless use of split"
  else
    let bs = Term.get_bind_state () in
    let rec build prev acc = function
      | [] -> List.rev acc
      | g :: rest ->
          let intro_hyps =
            if propagate_result then List.rev prev else []
          in
          let core =
            if propagate_result then
              List.fold_left
                (fun sq h -> add_auto_hyp sq h)
                { sq with goal = g } intro_hyps
            else { sq with goal = g }
          in
          let core =
            { core with
              origin = make_origin ~base:sq ~base_goal:g
                  ~new_hyps:intro_hyps ~raw_bind_state:bs () }
          in
          build (g :: prev) (core :: acc) rest
    in
    build [] [] conjs |> name_subgoals sq
    |> List.mapi (fun i core ->
        if i = 0 then { core with active = true ; activate = noop }
        else
          { core with
            active = false ;
            activate =
              (fun () ->
                Term.set_bind_state bs) })
    |> Result.ok

let left sq : (sequent, string) result =
  match sq.goal with
  | Or (l, _) -> Result.ok (keep_active sq { sq with goal = l })
  | _ -> Result.ok (keep_active sq sq)

let right sq : (sequent, string) result =
  match sq.goal with
  | Or (_, r) -> Result.ok (keep_active sq { sq with goal = r })
  | _ -> Result.ok (keep_active sq sq)

let rec resolve_ewitness ew tids =
  match ew, tids with
  | ETerm t, (id, ty) :: tids -> Result.ok (id, ty, t, tids)
  | ESub (x, t), (id, ty) :: tids ->
      if x = id then Result.ok (x, ty, t, tids)
      else
        let+ _, xty, _, rest = resolve_ewitness ew tids in
        (x, xty, t, (id, ty) :: rest)
  | _, [] ->
      Result.error
        (Printf.sprintf "Could not resolve existential witness %s"
           (ewitness_to_string ew))

let is_used sq v =
  List.exists
    (fun h ->
      get_metaterm_used h.term
      |> List.exists (fun xv -> fst xv = v))
    sq.hyps

let check_removable sq h =
  if is_hyp sq h then Result.ok ()
  else begin
    match List.assoc_opt h sq.vars with
    | None ->
        Result.error
          (Printf.sprintf "Unknown hypothesis or variable %s" h)
    | Some v ->
        if is_uninstantiated (h, v) && is_used sq h then
          Result.error
            (Printf.sprintf
               "Cannot clear strict uninstantiated variable %s" h)
        else Result.ok ()
  end

let remove_hyp sq cm name : (sequent, string) result =
  let removed = List.find_opt (fun h -> h.id = name) sq.hyps in
  let sq =
    { sq with hyps = List.filter (fun h -> h.id <> name) sq.hyps }
  in
  match cm, removed with
  | Clear_extro, Some h ->
      Result.ok { sq with goal = Arrow (h.term, sq.goal) }
  | Clear_extro, None ->
      Result.error
        (Printf.sprintf "Cannot extrude unknown hypothesis %s" name)
  | _ -> Result.ok sq

let remove_var sq cm h : (sequent, string) result =
  match List.assoc_opt h sq.vars with
  | None ->
      Result.error
        (Printf.sprintf "Unknown hypothesis or variable %s" h)
  | Some tm ->
      let v = term_to_var tm in
      let sq =
        { sq with
          vars = List.filter (fun xv -> fst xv <> h) sq.vars ;
          user_vars = Iset.remove h sq.user_vars }
      in
      begin match cm with
      | Clear_extro ->
          let goal =
            replace_metaterm_vars ~tag:Eigen
              [h, var Constant v.Term.name v.ts v.ty]
              sq.goal
          in
          Result.ok
            { sq with goal = forall [v.Term.name, v.ty] goal }
      | _ -> Result.ok (keep_active sq sq)
      end

let remove_thing sq cm h =
  if is_hyp sq h then remove_hyp sq cm h else remove_var sq cm h

let clear sq cm hs : (sequent, string) result =
  List.iter (warn_label_name sq) hs ;
  let+ cleared =
    List.fold_left
      (fun acc h ->
        match acc with
        | Result.Error _ as e -> e
        | Result.Ok sq -> begin
            match check_removable sq h with
            | Result.Error _ as e -> e
            | Result.Ok () -> remove_thing sq cm h
          end)
      (Result.ok sq) hs
  in
  keep_active sq cleared

let abbrev sq ids str =
  Iset.iter (warn_hyp_name sq) ids ;
  keep_active sq
    { sq with
      hyps = List.map
          (fun h ->
            if Iset.mem h.id ids then { h with abbrev = Some str }
            else h)
          sq.hyps }

let unabbrev sq ids =
  Iset.iter (warn_hyp_name sq) ids ;
  keep_active sq
    { sq with
      hyps = List.map
          (fun h ->
            if Iset.mem h.id ids then { h with abbrev = None }
            else h)
          sq.hyps }

let clear_duplicates sq =
  let rec scan seen_preds acc = function
    | [] -> List.rev acc
    | (h : hyp) :: rest -> begin
        match h.term with
        | Pred (a, res) ->
            if List.exists
                (fun (oa, ores) -> res = ores && Term.eq a oa)
                seen_preds
            then scan seen_preds acc rest
            else scan ((a, res) :: seen_preds) (h :: acc) rest
        | _ -> scan seen_preds (h :: acc) rest
      end
  in
  keep_active sq { sq with hyps = scan [] [] sq.hyps }

let rename_hyp sq hfr hto =
  { sq with
    hyps = List.map
        (fun h ->
          if h.id = hfr then { h with id = hto ; user_named = true }
          else h)
        sq.hyps }

let rename_var sq vfr xto : (sequent, string) result =
  match List.assoc_opt vfr sq.vars with
  | None ->
      Result.error
        (Printf.sprintf "Unknown variable or hypothesis label %S" vfr)
  | Some tm ->
      let ty = tc [] tm in
      let vto = var Eigen xto 0 ty in
      let repl = [vfr, vto] in
      let rewrite mt = replace_metaterm_vars ~tag:Eigen repl mt in
      Result.ok
        { sq with
          hyps = List.map
              (fun h -> { h with term = rewrite h.term })
              sq.hyps ;
          vars = List.filter_map
              (fun ((x, _) as v) ->
                if x = vfr then Some (xto, vto)
                else if x = xto then None
                else Some v)
              sq.vars ;
          user_vars = Iset.add xto (Iset.remove vfr sq.user_vars) ;
          goal = rewrite sq.goal }

let permute sq ids form : (sequent, string) result =
  Option.iter (warn_hyp_name sq) form ;
  List.iter (warn_var_name sq) ids ;
  if not (List.is_unique ids) then
    Result.error "Not a permutation"
  else
    let term =
      match form with
      | None -> Result.ok sq.goal
      | Some h -> begin
          match get_hyp sq h with
          | Some t -> Result.ok t
          | None -> Result.error (Printf.sprintf "Unknown hypothesis %s" h)
        end
    in
    match term with
    | Result.Error _ as e -> e
    | Result.Ok term ->
        map_tactic_failure
          (fun () ->
            let support_alist =
              List.map
                (fun t -> (term_to_name t, t))
                (metaterm_support term)
            in
            let perm =
              List.map
                (fun id ->
                  try List.assoc id support_alist
                  with Not_found ->
                    nominal_var id (tybase (atybase "")))
                ids
            in
            let result = Tactics.permute_nominals perm term in
            Result.ok
              (keep_active sq
                 (match form with
                  | None -> { sq with goal = result }
                  | Some hyp -> replace_hyp sq hyp result)))

let rewrite sq ?hint dir eq_clr occs target : (sequent, string) result =
  warn_clearable sq eq_clr ;
  (match target with
   | Rewrite_hyps hs -> List.iter (warn_hyp_name sq) hs
   | Rewrite_goal | Rewrite_all -> ()) ;
  let eq_res = match eq_clr with
    | Keep (h, []) -> Result.ok (h, false)
    | Remove (h, []) -> Result.ok (h, true)
    | Keep (_, _ :: _) | Remove (_, _ :: _) ->
        Result.error "Type instantiations are not supported in rewrite"
  in
  let* eq_name, remove_eq = eq_res in
  let* eq_mt = match get_hyp sq eq_name with
    | Some mt -> Result.ok mt
    | None -> Result.error (Printf.sprintf "Unknown hypothesis %s" eq_name)
  in
  let* () =
    if List.exists (fun n -> n < 1) occs then
      Result.error "Occurrence numbers must be positive"
    else
      Result.ok ()
  in
  let* () = match occs, target with
    | _ :: _, (Rewrite_all | Rewrite_hyps (_ :: _ :: _)) ->
        Result.error "Occurrence selection (@) requires a single target"
    | _ -> Result.ok ()
  in
  let has_hint = match hint with
    | None | Some [] -> false
    | Some _ -> true
  in
  let* () = match has_hint, target with
    | true, Rewrite_hyps [_] | false, _ -> Result.ok ()
    | true, _ ->
        Result.error
          "Naming hint is only supported when rewriting a single hypothesis"
  in
  let* () = match target with
    | Rewrite_hyps hs ->
        if not (List.is_unique hs) then
          Result.error "Duplicate target hypothesis in rewrite"
        else if List.mem eq_name hs then
          Result.error
            (Printf.sprintf "Cannot rewrite hypothesis %s using itself"
               eq_name)
        else
          (match List.find_opt (fun h -> not (is_hyp sq h)) hs with
           | Some h -> Result.error (Printf.sprintf "Unknown hypothesis %s" h)
           | None -> Result.ok ())
    | Rewrite_goal | Rewrite_all -> Result.ok ()
  in
  let* lhs, rhs = match Tactics.extract_rewrite_eq dir eq_mt with
    | None ->
        Result.error
          (Printf.sprintf "Hypothesis %s is not an equality" eq_name)
    | Some (lhs, rhs) when Term.eq_eta lhs rhs ->
        Result.error "Cannot rewrite with reflexive equality"
    | Some pair -> Result.ok pair
  in
  let no_occ_msg where =
    let src = Printf.sprintf "%s (from %s)" (term_to_string lhs) eq_name in
    match where with
    | None -> Printf.sprintf "No occurrences of %s found" src
    | Some w -> Printf.sprintf "No occurrences of %s found in %s" src w
  in
  let rewrite_hyps_in_place ~occs pred hyps =
    let rec loop total acc = function
      | [] -> Result.ok (List.rev acc, total)
      | h :: rest ->
          if not (pred h.id) then
            loop total (h :: acc) rest
          else
            let* mt', n = Tactics.rewrite_metaterm ~occs lhs rhs h.term in
            let h =
              if n > 0 then { h with term = mt' ; abbrev = None } else h
            in
            loop (total + n) (h :: acc) rest
    in
    loop 0 [] hyps
  in
  let* sq' = match target with
    | Rewrite_goal ->
        let* goal', n = Tactics.rewrite_metaterm ~occs lhs rhs sq.goal in
        if n = 0 then Result.error (no_occ_msg (Some "goal"))
        else Result.ok { sq with goal = goal' }
    | Rewrite_hyps [h] when has_hint ->
        let* mt = match get_hyp sq h with
          | Some mt -> Result.ok mt
          | None -> Result.error (Printf.sprintf "Unknown hypothesis %s" h)
        in
        let* mt', n = Tactics.rewrite_metaterm ~occs lhs rhs mt in
        if n = 0 then Result.error (no_occ_msg (Some h))
        else Result.ok (add_hyp_with_hint sq (alt_for_subgoal ?hint 0) mt')
    | Rewrite_hyps hs ->
        let* hyps', total =
          rewrite_hyps_in_place ~occs (fun id -> List.mem id hs) sq.hyps
        in
        if total = 0 then
          let where = match hs with
            | [h] -> Some h
            | _ -> Some "target hypotheses"
          in
          Result.error (no_occ_msg where)
        else
          Result.ok { sq with hyps = hyps' }
    | Rewrite_all ->
        let* hyps', htotal =
          rewrite_hyps_in_place ~occs:[] (fun id -> id <> eq_name) sq.hyps
        in
        let* goal', gtotal =
          Tactics.rewrite_metaterm ~occs:[] lhs rhs sq.goal
        in
        if htotal + gtotal = 0 then Result.error (no_occ_msg None)
        else
          let goal = if gtotal > 0 then goal' else sq.goal in
          Result.ok { sq with hyps = hyps' ; goal }
  in
  let sq' =
    if remove_eq then
      { sq' with hyps = List.filter (fun h -> h.id <> eq_name) sq'.hyps }
    else
      sq'
  in
  Result.ok (keep_active sq sq')

let build_subgoals_full ?(mainline = 0) sq subs =
  let n_ob = List.length subs - mainline in
  let named =
    List.mapi
      (fun i (core, _) ->
        if mainline = 0 && n_ob <= 1 then core
        else if i < n_ob then
          let idx = sq.next_subgoal_id + i in
          let name =
            if sq.name = "" then string_of_int idx
            else sq.name ^ "." ^ string_of_int idx
          in
          { core with name ; next_subgoal_id = 1 }
        else
          { core with
            next_subgoal_id = sq.next_subgoal_id + n_ob })
      subs
  in
  let states =
    List.map (fun (_, bs) -> bs) subs
  in
  let result =
    List.mapi
      (fun i core ->
        if i = 0 then
          { core with active = true ; activate = noop }
        else
          let bs = List.nth states i in
          { core with
            active = false ;
            activate =
              (fun () ->
                Term.set_bind_state bs) })
      named
  in
  begin match states with
  | [] -> result
  | bs :: _ ->
      Term.set_bind_state bs ;
      result
  end

let build_subgoals sq bs cores =
  let named = name_subgoals sq cores in
  List.mapi
    (fun i core ->
      if i = 0 then { core with active = true ; activate = noop }
      else
        { core with
          active = false ;
          activate =
            (fun () ->
              Term.set_bind_state bs) })
    named

let toplevel_bindings stmt =
  let rec aux = function
    | Binding (Forall, tids, t) -> tids @ aux t
    | Binding (Nabla, tids, t) -> tids @ aux t
    | _ -> []
  in
  aux stmt

let check_no_restrictions term =
  let rec aux t nested =
    match t with
    | Binding (Forall, _, body) -> aux body true
    | Binding (Nabla, _, body) -> aux body true
    | Arrow (left, right) ->
        begin match aux left true with
        | Result.Error _ as e -> e
        | Result.Ok () -> aux right true
        end
    | Obj (_, Smaller _)
    | Obj (_, Equal _)
    | Pred (_, Smaller _)
    | Pred (_, Equal _) ->
        if nested then
          Result.error
            (Printf.sprintf
               "Inductive restrictions must not occur \
                in strict subterms:\n%s"
               (metaterm_to_string term))
        else Result.ok ()
    | Pred (_, CoSmaller _)
    | Pred (_, CoEqual _) ->
        Result.error
          "Co-Inductive restrictions must not be present"
    | _ -> Result.ok ()
  in
  aux term false

let has_logic_variable term =
  metaterm_vars_alist Logic term <> []

type delayed =
  | Solved of sequent
  | Delayed of sequent list

let skip _sq = []
let theorem sq thm = keep_active sq { sq with goal = thm }

exception SaturateSuccess
let is_ground f = metaterm_vars_alist Logic f = []

let rec conclusion term =
  match term with
  | Binding (Forall, _, body) -> conclusion body
  | Binding (Nabla, _, body) -> conclusion body
  | Arrow (_left, right) -> conclusion right
  | Pred (p, _) -> Result.ok p
  | _ -> Result.error "Cannot coinduct on a goal of this form"

module OverlayEnv = struct
  type t = Frame.t * centry Itab.t
  let get_kind (env, _) id = Frame.get_kind env id
  let get_const (env, extra) id =
    match Itab.find_opt id extra with
    | Some c -> Some c
    | None -> Frame.get_const env id
  let get_sr (env, _) = Frame.get_sr env
  let is_defined (env, extra) id =
    Itab.mem id extra || Frame.is_defined env id
end
module OT = Typing.Make (OverlayEnv)
module OC = Checks.Make (OverlayEnv)

let close_types env atys =
  List.iter (fun aty -> Frame.Typing.kind_check env (tybase aty)) atys ;
  let tys = List.map tybase atys in
  begin match List.intersect ~cmp:eq_ty [oty; olistty; propty] tys with
  | [] -> ()
  | xs -> failwithf "Cannot close %s"
            (String.concat ", " (List.map ty_to_string xs))
  end ;
  let sr = Subordination.close (Frame.get_sr env) atys in
  List.iter (Typing.term_ensure_subordination sr)
    (List.map snd (Frame.get_clauses env)) ;
  sr

let register_definition
    ?(strat_errors = !stratification_warnings_are_errors)
    ?(allow_objseq = true)
    ?(bound_tyvars=[]) env = function
  | Define (flav, idtys, udefs) ->
      let local_typarams ty =
        List.minus (get_typaram ty) bound_tyvars
      in
      let typarams =
        List.unique
          (List.flatten_map (fun (_, ty) -> local_typarams ty) idtys)
      in
      check_typarams ~bound:bound_tyvars typarams (List.map snd idtys) ;
      let ids = List.map fst idtys in
      Frame.Checks.check_noredef env ids ;
      let extra =
        List.fold_left
          (fun m (id, ty) ->
            Itab.add id { pty = { vars = [] ; ty } ; how = `defined } m)
          Itab.empty idtys
      in
      let clauses =
        OT.type_udefs ~allow_objseq (env, extra) udefs
        |> List.map (fun (head, body) -> { head ; body })
      in
      ensure_no_schm_clauses (typarams @ bound_tyvars) clauses ;
      let mutual =
        List.fold_left (fun m (id, ty) -> Itab.add id ty m) Itab.empty idtys
      in
      let def = { flavor = flav ; typarams ; mutual ; clauses } in
      OC.check_def ~errors:strat_errors (env, extra) ~def () ;
      (def, CDefine (flav, typarams, idtys, clauses))
  | _ -> [%bug] "Not a definition!"

let tycon_heads ty =
  let rec aux ty =
    match observe_ty ty with
    | Ty (prefixes, aty) ->
        let sub = List.flatten_map aux prefixes in
        begin match aty with
        | Tycons (name, targs) ->
            sub @ name :: List.flatten_map aux targs
        | Tygenvar _ | Typtr {contents = TV _} -> sub
        | Typtr {contents = TT _} ->
            [%bug] "tycon_heads: bound type pointer"
        end
  in
  aux ty

let check_first_order_arg group arg =
  let rec walk ty =
    match observe_ty ty with
    | Ty (prefixes, aty) ->
        if prefixes <> [] || aty = propaty || aty = oaty then
          failwithf
            "Inductive Type constructor arguments must be first-order \
             (no arrow, prop, or o types); found in %s"
            (ty_to_string ty) ;
        begin match aty with
        | Tycons (_, targs) -> List.iter walk targs
        | Tygenvar _ | Typtr {contents = TV _} -> ()
        | Typtr {contents = TT _} ->
            [%bug] "check_first_order_arg: bound type pointer"
        end
  in
  walk arg ;
  let heads = tycon_heads arg in
  let group_heads = List.filter (fun h -> List.mem h group) heads in
  match heads, group_heads with
  | head :: _, [g] when head = g -> ()
  | _, [] -> ()
  | _ ->
      failwith
        "Inductive Type constructor arguments may not contain a \
         nested occurrence of a declared type"

let validate_inductive_type env headers ctors =
  let bound = Frame.all_params env in
  let check_distinct what ids =
    let rec loop seen = function
      | [] -> ()
      | id :: rest ->
          if List.mem id seen then
            failwithf "Duplicate %s %s in Inductive Type declaration"
              what id ;
          loop (id :: seen) rest
    in
    loop [] ids
  in
  check_distinct "type" (List.map fst headers) ;
  check_distinct "constructor" (List.map fst ctors) ;
  let (_, pervasive_consts) = Frame.pervasive_sign in
  List.iter begin fun (id, ty) ->
    let typarams = List.minus (get_typaram ty) bound in
    match Itab.find_opt id pervasive_consts with
    | Some centry when eq_pty { vars = typarams ; ty } centry.pty -> ()
    | _ ->
        if Frame.get_const env id <> None then
          failwithf "Constructor %s already exists" id
  end ctors ;
  let group = List.map fst headers in
  List.iter begin fun (name, knd) ->
    if knd_result knd <> KItype then
      failwithf "Inductive type %s must have result kind itype" name
  end headers ;
  let tycons =
    List.map begin fun (name, knd) ->
      let params =
        List.mapi
          (fun i pk ->
            let base = name ^ "#" ^ string_of_int i in
            if pk = KItype then "!" ^ base else base)
          (knd_args knd)
      in
      (name, knd, params)
    end headers
  in
  List.iter begin fun (ctor_id, ty) ->
    let (args, _, rname, rargs) = Frame.split_ctor_type ctor_id ty in
    if not (List.mem rname group) then
      failwithf
        "Constructor %s does not return a type declared in this \
         Inductive Type (%s)"
        ctor_id rname ;
    let result_vars =
      List.map begin fun rarg ->
        match observe_ty rarg with
        | Ty ([], Tygenvar v) -> (v, tyvar_base_knd v)
        | Ty ([], Typtr {contents = TV (v, _, k, _)}) -> (v, k)
        | _ ->
            failwithf
              "Constructor %s has an indexed result type; indexed \
               inductive types are not supported"
              ctor_id
      end rargs
    in
    let result_var_names = List.map fst result_vars in
    let free_result_vars =
      List.filter (fun v -> not (List.mem v bound)) result_var_names
    in
    if List.length (List.unique free_result_vars)
       <> List.length free_result_vars then
      failwithf
        "Constructor %s result type arguments must be distinct"
        ctor_id ;
    Frame.Typing.kind_check env ty ;
    let expected_knds = knd_args (List.assoc rname headers) in
    List.iter2 begin fun (v, vk) pk ->
      if vk <> pk then
        failwithf
          "Constructor %s result type parameter %s has kind %s, \
           but %s expects kind %s"
          ctor_id v
          (String.lowercase_ascii (base_knd_to_string vk))
          rname
          (String.lowercase_ascii (base_knd_to_string pk))
    end result_vars expected_knds ;
    let typarams = get_typaram ty in
    Checks.check_no_mixed_tyvar_kinds (typarams @ bound) ;
    List.iter begin fun v ->
      if not (List.mem v bound || List.mem v result_var_names) then
        failwithf
          "Type variable %s in constructor %s is not a parameter \
           of its result type %s"
          v ctor_id rname
    end typarams ;
    List.iter (check_first_order_arg group) args
  end ctors ;
  { tycons ; ctors }

let build_inductive_def env decl = Frame.build_inductive_def env decl

let instantiate_pred_types tysub (tbl: ty Itab.t) : ty Itab.t =
  Itab.fold
    (fun id ty res -> Itab.add id (apply_sub_ty tysub ty) res)
    tbl Itab.empty

let instantiate_clause tysub cl =
  { head = map_on_tys (apply_sub_ty tysub) cl.head ;
    body = map_on_tys (apply_sub_ty tysub) cl.body }

let instantiate_clauses ~is_itype p def =
  let pn = term_head_name p in
  let pty = term_head_ty p in
  let tysub =
    List.map
      (fun id ->
        (id, Term.fresh_first_tyvar ~knd:(tyvar_base_knd id) ~source:id ()))
      def.typarams
  in
  let mutual = instantiate_pred_types tysub def.mutual in
  let dpty = Itab.find pn mutual in
  unify_constraints ~is_itype [(pty, dpty, def_cinfo)] ;
  assert (ty_tyvars dpty = []) ;
  let clauses = List.map (instantiate_clause tysub) def.clauses in
  (mutual, clauses)

let def_unfold env term =
  match term with
  | Pred (p, _) ->
      let pn = term_head_name p in
      begin match Frame.get_def env pn with
      | Some def ->
          let is_itype = Frame.is_itype env in
          let (mutual, clauses) = instantiate_clauses ~is_itype p def in
          let sr = Frame.get_sr env in
          List.iter begin fun cl ->
            metaterm_ensure_subordination sr cl.head ;
            metaterm_ensure_subordination sr cl.body
          end clauses ;
          (mutual, clauses)
      | None ->
          failwith "Cannot perform case-analysis on undefined atom"
      end
  | _ -> (Itab.empty, [])

let show env name fmt =
  match Frame.get_lemma env name with
  | Some (tys, thm, _) -> print_theorem name (tys, thm) fmt
  | None -> failwithf "Could not find theorem named %S" name

let split_theorem env (tys, thm) =
  split_theorem ~sr:(Frame.get_sr env) (tys, thm)

let create_split_theorems env name names =
  let (tys, thm, _) =
    match Frame.get_lemma env name with
    | Some l -> l
    | None -> failwithf "Could not find theorem named %S" name
  in
  let thms = split_theorem env (tys, thm) in
  let local_stem =
    match List.rev (String.split_on_char '.' name) with
    | stem :: _ -> stem
    | [] -> name
  in
  let rec loop = function
    | n :: ns, t :: ts, count ->
        (n, t) :: loop (ns, ts, count + 1)
    | [], t :: ts, count ->
        (local_stem ^ string_of_int count, t) :: loop ([], ts, count + 1)
    | _ -> []
  in
  if List.length thms = 1 then
    failwith "Cannot split this type of theorem" ;
  loop (names, thms, 1)

let get_lemma env ?(tys : ty option list = []) name
    : (metaterm, string) result =
  match Frame.get_lemma env name with
  | None ->
      Result.error
        (Printf.sprintf "Could not find hypothesis or lemma %s" name)
  | Some (argtys, bod, _) ->
      let tys =
        if List.length argtys > 0 && List.length tys = 0 then
          List.map
            (fun id ->
              fresh_first_tyvar ~knd:(tyvar_base_knd id) ~source:id ())
            argtys
        else
          List.mapi
            (fun i -> function
              | Some ty -> ty
              | None ->
                  let src =
                    (try Some (List.nth argtys i) with _ -> None)
                  in
                  let knd =
                    match src with
                    | Some id -> tyvar_base_knd id
                    | None -> KItype
                  in
                  fresh_first_tyvar ~knd ?source:src ())
            tys
      in
      if List.length tys <> List.length argtys then
        Result.error
          (Printf.sprintf
             "Lemma %s needs mappings for %d types but got %d"
             name (List.length argtys) (List.length tys))
      else if List.exists contains_prop tys then
        Result.error
          (Printf.sprintf "Type argument %s may not contain prop" name)
      else
        let check_kind param ty =
          try
            Frame.Typing.kind_check env ty ;
            let ak = Frame.kind_of env ty in
            let pk = tyvar_base_knd param in
            if not (subknd ak pk) then
              Result.error
                (Printf.sprintf
                   "Type argument %s has kind %s, but parameter %s of \
                    lemma %s has kind %s"
                   (ty_to_string ty)
                   (String.lowercase_ascii (base_knd_to_string ak))
                   param name
                   (String.lowercase_ascii (base_knd_to_string pk)))
            else Result.ok ()
          with Failure msg -> Result.error msg
        in
        let rec check_all ps ts =
          match ps, ts with
          | [], [] -> Result.ok ()
          | p :: ps, t :: ts ->
              begin match check_kind p t with
              | Result.Error _ as e -> e
              | Result.Ok () -> check_all ps ts
              end
          | _ -> Result.ok ()
        in
        match check_all argtys tys with
        | Result.Error _ as e -> e
        | Result.Ok () ->
            let tysub = List.map2 (fun id ty -> (id, ty)) argtys tys in
            Result.ok (map_on_tys (apply_sub_ty tysub) bod)

let get_hyp_or_lemma env sq ?(tys : ty option list = []) name =
  match get_hyp sq name with
  | Some t -> Result.ok t
  | None -> get_lemma env ~tys name

let get_stmt_clearly env sq h : ((sequent * metaterm), string) result =
  match h with
  | Keep (h, tys) ->
      let+ t = get_hyp_or_lemma env sq ~tys h in
      (sq, t)
  | Remove (h, []) when is_hyp sq h ->
      let stmt = Option.get (get_hyp sq h) in
      let sq =
        { sq with hyps = List.filter (fun hh -> hh.id <> h) sq.hyps }
      in
      Result.ok (sq, stmt)
  | Remove (h, tys) ->
      let+ t = get_lemma env ~tys h in
      (sq, t)

let get_arg_clearly env sq = function
  | Keep ("_", _) -> Result.ok (sq, None)
  | arg ->
      let+ sq, t = get_stmt_clearly env sq arg in
      (sq, Some t)

let ensure_is_inductive env term =
  match term with
  | Obj _ -> Result.ok ()
  | Pred (p, _) ->
      let pname = term_head_name p in
      begin match Frame.get_def env pname with
      | Some { flavor = Inductive ; _ } -> Result.ok ()
      | Some { flavor = CoInductive ; _ } ->
          Result.error ("Cannot induct on " ^ pname
                           ^ " since it has been coinductively defined")
      | None ->
          Result.error ("Cannot induct on " ^ pname
                           ^ " since it has not been defined")
      end
  | _ -> Result.error "Can only induct on predicates and judgments"

let induction_pos env sq ?hint ind_args
    : (sequent, string) result =
  if has_coinductive_restriction sq.goal then
    Result.error "Induction within coinduction is not allowed"
  else
    let stmts = and_to_list sq.goal in
    if List.length ind_args <> List.length stmts then
      Result.error
        (Printf.sprintf "Expecting %d induction arguments but got %d"
           (List.length stmts) (List.length ind_args))
    else
      let check =
        List.combine ind_args stmts
        |> List.fold_left
          (fun acc (arg, goal) ->
            match acc with
            | Result.Error _ as e -> e
            | Result.Ok () -> begin
                match nth_product arg goal with
                | Result.Error msg ->
                    Result.error msg
                | Result.Ok t -> ensure_is_inductive env t
              end)
          (Result.ok ())
      in
      begin match check with
      | Result.Error _ as e -> e
      | Result.Ok () ->
          map_tactic_failure
            (fun () ->
              let res_num = next_restriction sq in
              let ihs, new_goal =
                Tactics.induction ind_args res_num sq.goal
              in
              let sq =
                add_hyps_with_hint sq ~auto_base:"IH"
                  (alt_for_subgoal ?hint 0) ihs
              in
              Result.ok (keep_active sq { sq with goal = new_goal }))
      end

let spine_binders stmt =
  let rec aux stmt =
    match stmt with
    | Binding (binder, tids, body) -> (binder, tids) :: aux body
    | Arrow (_, right) -> aux right
    | _ -> []
  in
  aux stmt

let starts_with_hidden stmt x =
  let rec aux stmt =
    match stmt with
    | Binding (_, _, body) -> aux body
    | Arrow (Pred (p, _), _) ->
        is_hidden_pred_app p
        && begin match term_head p with
           | Some (_, [arg]) -> begin
               match observe (hnorm arg) with
               | Var v -> v.name = x
               | _ -> false
             end
           | _ -> false
           end
    | _ -> false
  in
  aux stmt

let enlarge_for_induction env stmt x =
  let binders = spine_binders stmt in
  let named binder =
    List.filter
      (fun (b, tids) -> b = binder && List.mem_assoc x tids)
      binders
  in
  let forall_named = named Forall in
  let nabla_named = named Nabla in
  if nabla_named <> [] then
    Result.error
      (Printf.sprintf "Cannot induct on nabla-bound variable %s" x)
  else if forall_named = [] then
    Result.error
      (Printf.sprintf "No forall-bound variable named %s in goal" x)
  else if List.length forall_named <> 1 then
    Result.error
      (Printf.sprintf "Ambiguous induction variable %s" x)
  else
    let (_, tids) = List.hd forall_named in
    let binder_ty = List.assoc x tids in
    match observe_ty binder_ty with
    | Ty (_, Tycons (tname, _)) when Frame.get_inductive env tname <> None ->
        let pred_atom =
          let pred_const =
            const (hidden_name_for_tycon tname)
              (tyarrow [binder_ty] propty)
          in
          Pred (app pred_const [const x binder_ty], Irrelevant)
        in
        let rec insert arrows_passed stmt =
          match stmt with
          | Binding (Forall, tids, body) when List.mem_assoc x tids ->
              if starts_with_hidden body x then
                (Binding (Forall, tids, body), arrows_passed + 1)
              else
                ( Binding (Forall, tids, Arrow (pred_atom, body)),
                  arrows_passed + 1 )
          | Binding (binder, tids, body) ->
              let (body, pos) = insert arrows_passed body in
              (Binding (binder, tids, body), pos)
          | Arrow (left, right) ->
              let (right, pos) = insert (arrows_passed + 1) right in
              (Arrow (left, right), pos)
          | stmt -> (stmt, arrows_passed + 1)
        in
        Result.ok (insert 0 stmt)
    | _ ->
        Result.error
          (Printf.sprintf
             "%s is not an inductive type declared with Inductive Type"
             (ty_to_string binder_ty))

let induction env sq ?hint ind_args =
  let poss = List.filter_map begin function
    | Pos n -> Some n
    | Var _ -> None
  end ind_args in
  if List.length poss = List.length ind_args then
    induction_pos env sq ?hint poss
  else if has_coinductive_restriction sq.goal then
    Result.error "Induction within coinduction is not allowed"
  else
    let stmts = and_to_list sq.goal in
    if List.length ind_args <> List.length stmts then
      Result.error
        (Printf.sprintf "Expecting %d induction arguments but got %d"
           (List.length stmts) (List.length ind_args))
    else
      let resolved =
        List.fold_left begin fun acc (arg, stmt) ->
          match acc with
          | Result.Error _ as err -> err
          | Result.Ok pairs -> begin
              match arg with
              | Pos n -> Result.ok (pairs @ [(stmt, n)])
              | Var x -> begin
                  match enlarge_for_induction env stmt x with
                  | Result.Error msg -> Result.error msg
                  | Result.Ok (stmt, pos) ->
                      Result.ok (pairs @ [(stmt, pos)])
                end
            end
        end (Result.ok []) (List.combine ind_args stmts)
      in
      match resolved with
      | Result.Error msg -> Result.error msg
      | Result.Ok pairs ->
          let goal = list_to_and (List.map fst pairs) in
          induction_pos env ?hint { sq with goal } (List.map snd pairs)

let ensure_is_coinductive env p =
  let pname = term_head_name p in
  match Frame.get_def env pname with
  | Some { flavor = CoInductive ; _ } -> Result.ok ()
  | Some { flavor = Inductive ; _ } ->
      Result.error ("Cannot coinduct on " ^ pname
                       ^ " since it has been inductively defined")
  | None ->
      Result.error ("Cannot coinduct on " ^ pname
                       ^ " since it has not been defined")

let coinduction env sq ?hint ()
    : (sequent, string) result =
  match conclusion sq.goal with
  | Result.Error msg -> Result.error msg
  | Result.Ok p -> begin
      match ensure_is_coinductive env p with
      | Result.Error _ as e -> e
      | Result.Ok () ->
          if has_inductive_restriction sq.goal then
            Result.error "Coinduction within induction is not allowed"
          else
            map_tactic_failure
              (fun () ->
                let res_num = next_restriction sq in
                let ch, new_goal =
                  Tactics.coinduction res_num sq.goal
                in
                let sq =
                  add_hyps_with_hint sq ~auto_base:"CH"
                    (alt_for_subgoal ?hint 0) [ch]
                in
                Result.ok (keep_active sq { sq with goal = new_goal }))
    end

let intros env sq (alt : Hint.alt) : (sequent, string) result =
  let base = sq in
  let sr = Frame.get_sr env in
  let rec aux (sq : sequent) intro_vars hyp_index term =
    match term with
    | Binding (Forall, bindings, body) ->
        let support = metaterm_support body in
        let alist, vars =
          fresh_raised_alist ~sr ~tag:Eigen ~used:sq.vars
            ~support bindings
        in
        let intro_vars =
          intro_vars
          @ List.map (fun v -> (term_to_var v, true)) vars
        in
        let sq =
          List.fold_left
            (fun sq v -> add_var sq ~user:true (term_to_pair v))
            sq vars
        in
        aux sq intro_vars hyp_index
          (replace_metaterm_vars ~tag:Constant alist body)
    | Binding (Nabla, bindings, body) ->
        let ids, tys = List.split bindings in
        let nominals = fresh_nominals tys body in
        let intro_vars =
          intro_vars
          @ List.map (fun t -> (term_to_var t, false)) nominals
        in
        aux sq intro_vars hyp_index
          (replace_metaterm_vars ~tag:Constant
             (List.combine ids nominals) body)
    | Arrow (left, right) ->
        let hint = name_hint_at alt.hyps hyp_index in
        let sq =
          match hint with
          | Some b -> add_named_hyp sq b (normalize left)
          | None -> add_auto_hyp sq (normalize left)
        in
        aux sq intro_vars (hyp_index + 1) right
    | _ -> (sq, intro_vars, term)
  in
  let sq, intro_vars, goal = aux sq [] 0 sq.goal in
  let sq = keep_active sq { sq with goal } in
  rename_described sq ~hints:alt.vars ~base intro_vars
  |> Result.map
       (fun (sq, renames) ->
         Term.set_bind_state
           (rename_bind_state renames (Term.get_bind_state ())) ;
         sq)

let retype env sq t = Frame.Typing.type_uterm env ~ctx:sq.vars t

let search_goal_witness env sq ?depth goal witness =
  let hyps =
    sq.hyps |> remove_inductive_hypotheses
    |> remove_coinductive_hypotheses
    |> List.map (fun h -> (h.id, h.term))
  in
  let depth = Option.value ~default:!search_depth depth in
  Tactics.search ~depth ~hyps ~clauses:(Frame.get_clauses env)
    ~def_unfold:(def_unfold env) ~sr:(Frame.get_sr env)
    ~is_itype:(Frame.is_itype env)
    ~retype:(retype env sq) ~witness goal

let search_goal env sq ?depth goal =
  search_goal_witness env sq ?depth goal WMagic <> None

let exists_tac env sq ew : (sequent, string) result =
  match sq.goal with
  | Binding (Metaterm.Exists, tids, body) -> begin
      match resolve_ewitness ew tids with
      | Result.Error _ as e -> e
      | Result.Ok (id, ty, t, tids) ->
          let ntids = metaterm_nominal_tids body in
          let ctx =
            sq.vars
            @ List.map
                (fun (id, ty) -> (id, nominal_var id ty))
                ntids
          in
          let tres =
            try Result.ok (Frame.Typing.type_uterm ~expected_ty:ty env ~ctx t)
            with
            | TypeInferenceFailure (exp, act, _) ->
                Result.error
                  (Printf.sprintf "expected %s but got %s"
                     (ty_to_string exp) (ty_to_string act))
            | Failure msg -> Result.error msg
          in
          begin match tres with
          | Result.Error _ as e -> e
          | Result.Ok t ->
              warn_term_vars sq t ;
              let goal =
                replace_metaterm_vars ~tag:Constant [(id, t)]
                  (Metaterm.exists tids body)
              in
              Result.ok
                (normalize_sequent
                   (keep_active sq { sq with goal }))
          end
    end
  | _ -> Result.ok sq

let rename env sq xfr xto : (sequent, string) result =
  warn_label_name sq xfr ;
  if Frame.get_lemma env xto <> None then
    Result.error (Printf.sprintf "%S already refers to a lemma" xto)
  else if List.exists (fun h -> h.id = xto) sq.hyps then
    Result.error
      (Printf.sprintf "%S already refers to an existing hypothesis" xto)
  else if
    match List.assoc_opt xto sq.vars with
    | Some t -> is_uninstantiated (xto, t)
    | None -> false
  then
    Result.error
      (Printf.sprintf "%S already refers to an existing variable" xto)
  else if List.exists (fun h -> h.id = xfr) sq.hyps then
    Result.ok (keep_active sq (rename_hyp sq xfr xto))
  else if List.mem_assoc xfr sq.vars then
    let+ renamed = rename_var sq xfr xto in
    keep_active sq renamed
  else
    Result.error
      (Printf.sprintf "Unknown variable or hypothesis label %S" xfr)

let inst env sq ?hint h ws : (sequent, string) result =
  warn_clearable sq h ;
  match get_stmt_clearly env sq h with
  | Result.Error e -> Result.error e
  | Result.Ok (sq, ht) -> begin
      match ht with
      | Obj _ ->
          let rec aux sq ht = function
            | [] ->
                Result.ok
                  (add_hyp_with_hint sq
                     (alt_for_subgoal ?hint 0) ht)
            | (n, t) :: ws ->
                let ntids = metaterm_nominal_tids ht in
                begin match List.assoc_opt n ntids with
                | None ->
                    Result.error
                      (Printf.sprintf "Nominal constant %s not in support" n)
                | Some nty ->
                    let ctx =
                      sq.vars
                      @ List.map
                          (fun (id, ty) -> (id, nominal_var id ty))
                          ntids
                    in
                    let tres =
                      try Result.ok
                        (Frame.Typing.type_uterm ~expected_ty:nty env ~ctx t)
                      with
                      | TypeInferenceFailure (exp, act, _) ->
                          Result.error
                            (Printf.sprintf
                               "expected %s but got %s"
                               (ty_to_string exp)
                               (ty_to_string act))
                      | Failure msg ->
                          Result.error msg
                    in
                    begin match tres with
                    | Result.Error _ as e -> e
                    | Result.Ok t ->
                        warn_term_vars sq t ;
                        aux sq (object_inst ht n t) ws
                    end
                end
          in
          map_tactic_failure
            (fun () ->
              let+ instd = aux sq ht ws in
              keep_active sq instd)
      | _ -> Result.error
          "Cannot instantiate this hypothesis\n\
      \ Instantiation can only be used on hypotheses of the form {...}"
    end

let cut env sq ?hint h arg : (sequent, string) result =
  warn_clearable sq h ;
  warn_clearable sq arg ;
  match get_stmt_clearly env sq h with
  | Result.Error e -> Result.error e
  | Result.Ok (sq, hstmt) -> begin
      match get_stmt_clearly env sq arg with
      | Result.Error e -> Result.error e
      | Result.Ok (sq, argstmt) -> begin
          match hstmt, argstmt with
          | Obj (obj_h, _), Obj (obj_arg, _) ->
              map_tactic_failure
                (fun () ->
                  Result.ok
                    (keep_active sq
                       (add_hyp_with_hint sq
                          (alt_for_subgoal ?hint 0)
                          (object_cut obj_h obj_arg))))
          | _ -> Result.error
                "Cut can only be used on hypotheses of the form {...}"
        end
    end

let cut_from env sq ?hint h arg term : (sequent, string) result =
  warn_clearable sq h ;
  warn_clearable sq arg ;
  let term =
    try Result.ok (Frame.Typing.type_uterm env ~ctx:sq.vars term)
    with
    | TypeInferenceFailure (exp, act, _) ->
        Result.error
          (Printf.sprintf "expected %s but got %s"
             (ty_to_string exp) (ty_to_string act))
    | Failure msg -> Result.error msg
  in
  match term with
  | Result.Error _ as e -> e
  | Result.Ok term -> begin
      warn_term_vars sq term ;
      match get_stmt_clearly env sq h with
      | Result.Error e -> Result.error e
      | Result.Ok (sq, hstmt) -> begin
          match get_stmt_clearly env sq arg with
          | Result.Error e -> Result.error e
          | Result.Ok (sq, argstmt) -> begin
              match hstmt, argstmt with
              | Obj (obj_h1, _), Obj (obj_h2, _) ->
                  map_tactic_failure
                    (fun () ->
                      Result.ok
                        (keep_active sq
                           (add_hyp_with_hint sq
                              (alt_for_subgoal ?hint 0)
                              (object_cut_from obj_h1 obj_h2
                                 term))))
              | _, _ -> Result.error
                "The cut command can only be used on \
       hypotheses of the form {...}"
            end
        end
    end

let search_cut env sq ?hint h : (sequent, string) result =
  warn_clearable sq h ;
  match get_stmt_clearly env sq h with
  | Result.Error e -> Result.error e
  | Result.Ok (sq, ht) -> begin
      match ht with
      | Obj (obj, _) ->
          map_tactic_failure
            (fun () ->
              Result.ok
                (keep_active sq
                   (add_hyp_with_hint sq
                      (alt_for_subgoal ?hint 0)
                      (Obj
                         (Tactics.search_cut
                            ~search_goal:(search_goal env sq) obj,
                          Irrelevant)))))
      | _ -> Result.error
          "Cut can only be used on hypotheses of the form {... |- ...}"
    end

let search env sq ?depth ~witness ~handle_witness ()
    : (sequent list, string) result =
  warn_witness sq witness ;
  match
    (try Result.ok (search_goal_witness env sq ?depth sq.goal witness)
     with Failure msg ->
       Result.error msg)
  with
  | Result.Error _ as e -> e
  | Result.Ok None -> Result.error "Search failed"
  | Result.Ok (Some w) ->
      handle_witness w ;
      Result.ok []

let type_apply_withs env sq stmt ws =
  List.fold_left
    (fun acc (id, t) ->
      match acc with
      | Result.Error _ as e -> e
      | Result.Ok typed -> begin
          match List.assoc_opt id (toplevel_bindings stmt) with
          | None -> Result.error (Printf.sprintf "Unknown variable %s" id)
          | Some ty -> begin
              try
                let t = Frame.Typing.type_uterm ~expected_ty:ty env ~ctx:sq.vars t in
                warn_term_vars sq t ;
                Result.ok (typed @ [(id, t)])
              with
              | TypeInferenceFailure (exp, act, _) ->
                  Result.error
                    (Printf.sprintf "expected %s but got %s"
                       (ty_to_string exp) (ty_to_string act))
              | Failure msg ->
                  Result.error msg
            end
        end)
    (Result.ok []) ws

let partition_obligations env sq ?depth obligations =
  List.fold_left
    (fun (left, right) g ->
      match search_goal_witness env sq ?depth g WMagic with
      | Some w -> (left, (g, w) :: right)
      | None -> (g :: left, right))
    ([], []) obligations
  |> fun (left, right) -> (List.rev left, List.rev right)

let apply env sq ?depth ?hint ?(term_witness = ignore) h args ws
    : (sequent list, string) result =
  warn_clearable sq h ;
  List.iter (warn_clearable sq) args ;
  match get_stmt_clearly env sq h with
  | Result.Error e -> Result.error e
  | Result.Ok (sq, stmt) ->
      let rec resolve_args sq acc = function
        | [] -> Result.ok (sq, List.rev acc)
        | arg :: rest -> begin
            match get_arg_clearly env sq arg with
            | Result.Error e -> Result.error e
            | Result.Ok (sq, a) -> resolve_args sq (a :: acc) rest
          end
      in
      begin match resolve_args sq [] args with
      | Result.Error _ as e -> e
      | Result.Ok (sq, args) ->
          let restriction =
            List.fold_left
              (fun acc arg ->
                match acc with
                | Result.Error _ as e -> e
                | Result.Ok () -> begin
                    match arg with
                    | None -> Result.ok ()
                    | Some t -> begin
                        match check_no_restrictions t with
                        | Result.Error msg ->
                            Result.error msg
                        | Result.Ok () -> Result.ok ()
                      end
                  end)
              (Result.ok ()) args
          in
          begin match restriction with
          | Result.Error _ as e -> e
          | Result.Ok () -> begin
              match type_apply_withs env sq stmt ws with
              | Result.Error _ as e -> e
              | Result.Ok ws ->
                  map_tactic_failure
                    (fun () ->
                      let sr = Frame.get_sr env in
                      let result, obligations =
                        Tactics.apply_with ~sr ~is_itype:(Frame.is_itype env)
                          stmt args ws
                      in
                      let remaining, witnessed =
                        partition_obligations env sq ?depth obligations
                      in
                      if List.exists has_logic_variable obligations
                      then Result.error logic_variable_message
                      else if has_logic_variable result then
                        Result.error logic_variable_message
                      else begin
                        List.iter term_witness witnessed ;
                        let bs_ob = Term.get_bind_state () in
                        let subgoal_of_goal g =
                          { sq with
                            goal = g ;
                            origin = make_origin ~base:sq ~base_goal:g
                                ~raw_bind_state:bs_ob () }
                        in
                        let ob_cores = List.map subgoal_of_goal remaining in
                        let mainline =
                          match
                            recursive_metaterm_case
                              ~used:sq.vars ~sr result
                          with
                          | None -> Result.ok []
                          | Some c ->
                              let raw_bs = Term.get_bind_state () in
                              let tactic_alt =
                                alt_for_subgoal ?hint
                                  (List.length remaining)
                              in
                              let core = { sq with goal = sq.goal } in
                              let core =
                                List.fold_left
                                  (fun sq v -> add_if_new_var sq v)
                                  core c.stateless_new_vars
                              in
                              let core =
                                add_hyps_with_hint core tactic_alt
                                  c.stateless_new_hyps
                              in
                              begin match
                                rename_new_vars core ?alt:tactic_alt
                                  ~base:sq ()
                              with
                              | Result.Error e ->
                                  Result.error e
                              | Result.Ok (core, renames) ->
                                  Term.set_bind_state
                                    (rename_bind_state renames raw_bs) ;
                                  let origin =
                                    make_origin ~base:sq
                                      ~new_vars:c.stateless_new_vars
                                      ~new_hyps:c.stateless_new_hyps
                                      ~raw_bind_state:raw_bs
                                      ~renames
                                      ?tactic_alt ()
                                  in
                                  Result.ok [{ core with origin }]
                              end
                        in
                        begin match mainline with
                        | Result.Error _ as e -> e
                        | Result.Ok mainline ->
                            let bs_main = Term.get_bind_state () in
                            build_subgoals_full
                              ~mainline:(List.length mainline)
                              sq
                              ((List.map
                                  (fun core -> (core, bs_ob))
                                  ob_cores)
                               @ (List.map
                                    (fun core ->
                                      (core, bs_main))
                                    mainline))
                            |> Result.ok
                        end
                      end)
            end
          end
      end

let type_backchain_withs env sq stmt ws =
  let bindings = toplevel_bindings stmt in
  let nctx = List.map term_to_pair (metaterm_support sq.goal) in
  List.fold_left
    (fun acc (id, t) ->
      match acc with
      | Result.Error _ as e -> e
      | Result.Ok typed -> begin
          match List.assoc_opt id bindings with
          | None -> Result.error (Printf.sprintf "Unknown variable %s" id)
          | Some ty -> begin
              try
                let t =
                  Frame.Typing.type_uterm ~expected_ty:ty env ~ctx:(nctx @ sq.vars) t
                in
                warn_term_vars sq t ;
                Result.ok (typed @ [(id, t)])
              with
              | TypeInferenceFailure (exp, act, _) ->
                  Result.error
                    (Printf.sprintf "expected %s but got %s"
                       (ty_to_string exp) (ty_to_string act))
              | Failure msg ->
                  Result.error msg
            end
        end)
    (Result.ok []) ws

let backchain env sq ?depth ?(term_witness = ignore) h ws
    : (sequent list, string) result =
  warn_clearable sq h ;
  match get_stmt_clearly env sq h with
  | Result.Error e -> Result.error e
  | Result.Ok (sq, stmt) -> begin
      match type_backchain_withs env sq stmt ws with
      | Result.Error _ as e -> e
      | Result.Ok ws ->
          map_tactic_failure
            (fun () ->
              let obligations =
                Tactics.backchain_with ~sr:(Frame.get_sr env)
                  ~is_itype:(Frame.is_itype env) stmt ws sq.goal
              in
              let remaining, witnessed =
                partition_obligations env sq ?depth obligations
              in
              if List.exists has_logic_variable obligations then
                Result.error logic_variable_message
              else begin
                List.iter term_witness witnessed ;
                let bs = Term.get_bind_state () in
                build_subgoals sq bs
                  (List.map
                     (fun g ->
                       { sq with
                         goal = g ;
                         origin = make_origin ~base:sq ~base_goal:g
                             ~raw_bind_state:bs () })
                     remaining)
                |> Result.ok
              end)
    end

let case_hyp_for_var env sq h =
  let (name, tys, keep) =
    match h with
    | Keep (n, tys) -> (n, tys, true)
    | Remove (n, tys) -> (n, tys, false)
  in
  if tys <> [] || is_hyp sq name then `None
  else
    match List.assoc_opt name sq.vars with
    | None -> `None
    | Some var_term -> begin
        match (term_to_var var_term).tag with
        | Nominal ->
            `Error
              (Printf.sprintf
                 "Cannot perform case analysis on nominal variable %s"
                 name)
        | Eigen -> begin
            let binder_ty = tc [] var_term in
            match observe_ty binder_ty with
            | Ty (_, Tycons (tname, _))
              when Frame.get_inductive env tname <> None ->
                let pred_const =
                  const (hidden_name_for_tycon tname)
                    (tyarrow [binder_ty] propty)
                in
                let stmt =
                  Pred (app pred_const [var_term], Irrelevant)
                in
                let (sq, hyp_name) = fresh_hyp_name sq "" in
                let sq =
                  unsafe_add_hyp (update_hyp_count sq hyp_name)
                    hyp_name stmt
                in
                let h =
                  if keep then Keep (hyp_name, [])
                  else Remove (hyp_name, [])
                in
                `Ok (sq, h)
            | _ ->
                `Error
                  (Printf.sprintf
                     "Cannot case on variable %s: %s is not an \
                      inductive type declared with Inductive Type"
                     name (ty_to_string binder_ty))
          end
        | Constant | Logic -> `None
      end

let rec case_raw env sq h
    : ((sequent * Tactics.case list), string) result =
  let global_support =
    List.flatten_map metaterm_support
      (List.map (fun h -> h.term) sq.hyps)
    @ metaterm_support sq.goal
  in
  match get_stmt_clearly env sq h with
  | Result.Error e -> begin
      match case_hyp_for_var env sq h with
      | `None -> Result.error e
      | `Error msg -> Result.error msg
      | `Ok (sq, h) -> case_raw env sq h
    end
  | Result.Ok (sq, term) ->
      let defs =
        try Result.ok (def_unfold env term)
        with Failure msg ->
          if msg = "Cannot perform case-analysis on undefined atom"
          then Result.error "Cannot perform case-analysis on undefined atom"
          else Result.error msg
      in
      begin match defs with
      | Result.Error _ as e -> e
      | Result.Ok (mutual, defs) ->
          let state = Term.get_scoped_bind_state () in
          try
            Result.ok
              ( sq,
                Tactics.case ~used:sq.vars ~sr:(Frame.get_sr env)
                  ~is_itype:(Frame.is_itype env)
                  ~clauses:(Frame.get_clauses env) ~mutual ~defs
                  ~global_support term )
          with e -> begin
            Term.set_scoped_bind_state state ;
            match tactic_failure_message e with
            | Some msg -> Result.error msg
            | None -> raise e
          end
      end

let case env sq ?hint h : (sequent list, string) result =
  warn_clearable sq h ;
  match case_raw env sq h with
  | Result.Error _ as e -> e
  | Result.Ok (sq, cases) -> begin
      let rec build i acc = function
        | [] -> Result.ok (List.rev acc)
        | (c : Tactics.case) :: rest ->
            let core =
              List.fold_left
                (fun sq v -> add_if_new_var sq v)
                sq c.new_vars
            in
            let core =
              add_hyps_with_hint core
                (alt_for_subgoal ?hint i)
                c.new_hyps
            in
            begin match
              Term.set_bind_state c.bind_state ;
              rename_new_vars core
                ?alt:(alt_for_subgoal ?hint i)
                ~base:sq ()
            with
            | Result.Error e ->
                Result.error e
            | Result.Ok (core, renames) ->
                let binds = rename_bind_state renames c.bind_state in
                Term.set_bind_state binds ;
                let core = update_self_bound_vars core in
                let origin =
                  make_origin ~base:sq
                    ~new_vars:c.new_vars ~new_hyps:c.new_hyps
                    ~raw_bind_state:c.bind_state
                    ~renames
                    ?tactic_alt:(alt_for_subgoal ?hint i) ()
                in
                build (i + 1) (({ core with origin }, binds) :: acc)
                  rest
            end
      in
      begin match build 0 [] cases with
      | Result.Error _ as e -> e
      | Result.Ok cores ->
          let named = name_subgoals sq (List.map fst cores) in
          let bss = List.map snd cores in
          List.mapi
            (fun i core ->
              if i = 0 then
                { core with active = true ; activate = noop }
              else
                let bs = List.nth bss i in
                { core with
                  active = false ;
                  activate =
                    (fun () ->
                      Term.set_bind_state bs) })
            named
          |> Result.ok
          |> fun r ->
          begin match cores with
          | [] -> r
          | (_, first_bs) :: _ ->
              Term.set_bind_state first_bs ;
              r
          end
      end
    end

let delay_mainline env sq ?hint ?depth new_hyp detour_goal
    : (delayed, string) result =
  if depth <> Some 0 && search_goal env sq ?depth detour_goal then
    Result.ok
      (Solved
         (keep_active sq
            (add_hyp_with_hint sq
               (alt_for_subgoal ?hint 0) new_hyp)))
  else
    let raw_bs = Term.get_bind_state () in
    let tactic_alt = alt_for_subgoal ?hint 1 in
    let mainline_core =
      add_hyps_with_hint sq tactic_alt [new_hyp]
    in
    begin match
      rename_new_vars mainline_core
        ?alt:tactic_alt ~base:sq ()
    with
    | Result.Error _ as e -> e
    | Result.Ok (mainline_core, renames) ->
        let idx = sq.next_subgoal_id in
        let detour_name =
          if sq.name = "" then string_of_int idx
          else sq.name ^ "." ^ string_of_int idx
        in
        let detour =
          { { sq with goal = detour_goal } with
            name = detour_name ; next_subgoal_id = 1 ;
            origin = make_origin ~base:sq ~base_goal:detour_goal
                ~raw_bind_state:raw_bs () }
        in
        let mainline =
          { mainline_core with
            next_subgoal_id = idx + 1 ;
            origin = make_origin ~base:sq ~new_hyps:[new_hyp]
                ~raw_bind_state:raw_bs ~renames ?tactic_alt () }
        in
        let bs = rename_bind_state renames raw_bs in
        Result.ok
          (Delayed
             [{ detour with active = true ; activate = noop } ;
              { mainline with
                active = false ;
                activate =
                  (fun () ->
                    Term.set_bind_state bs) }])
    end

let assert_hyp env sq ?hint ?depth term : (delayed, string) result =
  let typed =
    try Result.ok (Frame.Typing.type_umetaterm env ~ctx:sq.vars term)
    with
    | TypeInferenceFailure (exp, act, _) ->
        Result.error
          (Printf.sprintf "expected %s but got %s"
             (ty_to_string exp) (ty_to_string act))
    | Failure msg -> Result.error msg
  in
  match typed with
  | Result.Error _ as e -> e
  | Result.Ok t ->
      warn_metaterm_vars sq t ;
      delay_mainline env sq ?hint ?depth t t

let monotone env sq ?hint h t : (delayed, string) result =
  warn_clearable sq h ;
  match get_stmt_clearly env sq h with
  | Result.Error e -> Result.error e
  | Result.Ok (sq, ht) -> begin
      match ht with
      | Obj (obj, r) ->
          let ntids = metaterm_nominal_tids ht in
          let ctx =
            sq.vars
            @ List.map
                (fun (id, ty) -> (id, nominal_var id ty))
                ntids
          in
          let typed =
            try Result.ok (Frame.Typing.type_uterm ~expected_ty:olistty env ~ctx t)
            with
            | TypeInferenceFailure (exp, act, _) ->
                Result.error
                  (Printf.sprintf "expected %s but got %s"
                     (ty_to_string exp) (ty_to_string act))
            | Failure msg ->
                Result.error msg
          in
          begin match typed with
          | Result.Error _ as e -> e
          | Result.Ok t ->
              warn_term_vars sq t ;
              map_tactic_failure
                (fun () ->
                  let new_obj =
                    { obj with context = Context.normalize [t] }
                  in
                  delay_mainline env sq ?hint
                    (Obj (new_obj, r))
                    (Binding
                       ( Forall,
                         [("X", oty)],
                         Arrow
                           ( member (Term.const "X" oty)
                               (Context.context_to_term
                                  obj.context),
                             member (Term.const "X" oty) t ) )))
        end
      | _ -> Result.error
          "The monotone command can only be used on hypotheses \
       of the form {...}"
    end

let unfold env sq clause_sel sol_sel : (sequent list, string) result =
  map_tactic_failure
    (fun () ->
      let mdefs = def_unfold env sq.goal in
      let goals =
        Tactics.unfold ~get_clause:(Frame.get_clause env)
          ~sr:(Frame.get_sr env) ~is_itype:(Frame.is_itype env)
          ~used:sq.vars ~mdefs clause_sel
          sol_sel sq.goal
        |> List.flatten_map and_to_list
      in
      let bs = Term.get_bind_state () in
      build_subgoals sq bs
        (List.map
           (fun g ->
             { sq with
               goal = g ;
               origin = make_origin ~base:sq ~base_goal:g
                   ~raw_bind_state:bs () })
           goals)
      |> Result.ok)

type saturate_case = {
  binds : Term.bind_state ;
  vars : (id * term) list ;
  hyps : metaterm list ;
  ts : int ;
  index : int ;
}

type focus_outcome =
  | NoRelease
  | Released of saturate_case list

let saturate env sq ?hint ?depth lemmas
    : (sequent list, string) result =
  List.iter (warn_hyp_name sq) lemmas ;
  let sr = Frame.get_sr env in
  let focus_lemmas =
    List.fold_left
      (fun acc name ->
        match acc with
        | Result.Error _ as e -> e
        | Result.Ok l -> begin
            match get_hyp_or_lemma env sq name with
            | Result.Error _ ->
                Result.error
                  (Printf.sprintf "Could not find hypothesis or lemma %s" name)
            | Result.Ok form -> Result.ok (l @ [form])
          end)
      (Result.ok []) lemmas
  in
  match focus_lemmas with
  | Result.Error _ as e -> e
  | Result.Ok focus_lemmas ->
      map_tactic_failure
        (fun () ->
          let depth0 =
            match depth with
            | None -> 1
            | Some depth -> depth
          in
          let global_support =
            (List.flatten_map
               (fun (h : hyp) -> metaterm_support h.term)
               sq.hyps @
             metaterm_support sq.goal)
            |> List.unique ~cmp:eq
          in
          let next_index =
            let index = ref 0 in
            fun () ->
              let i = !index in
              incr index ;
              i
          in
          let leaf_with_origin sq bs =
            let sq =
              match sq.origin with
              | Some _ -> sq
              | None ->
                  { sq with
                    origin = make_origin ~base:sq ~raw_bind_state:bs () }
            in
            Ok [(sq, bs)]
          in
          let rec loop sq depth ts =
            let orig = sq.origin in
            let sq = { (clear_duplicates sq) with origin = orig } in
            if depth <= 0 then
              let bs = Term.get_bind_state () in
              leaf_with_origin sq bs
            else
              let foci = List.map normalize focus_lemmas in
              try_foci sq foci depth ts
          and try_foci sq foci depth ts =
            match foci with
            | [] ->
                let bs = Term.get_bind_state () in
                leaf_with_origin sq bs
            | focus :: rest ->
                let state = Term.get_scoped_bind_state () in
                begin match multifocus sq ~ts [] [focus] with
                | NoRelease ->
                    Term.set_scoped_bind_state state ;
                    try_foci sq rest depth ts
                | Released cases ->
                    (* Only the rightmost lemma spends depth. *)
                    let child_depth =
                      if rest = [] then depth - 1 else depth in
                    expand_cases sq cases child_depth
                end
          and expand_cases sq cases child_depth =
            match cases with
            | [] -> Ok []
            | c :: rest ->
                Term.set_bind_state c.binds ;
                let alt = alt_for_subgoal ?hint c.index in
                let core =
                  List.fold_left
                    (fun sq v -> add_if_new_var sq v)
                    sq c.vars
                in
                let core = add_hyps_with_hint core alt c.hyps in
                begin match rename_new_vars core ?alt ~base:sq () with
                | Result.Error e ->
                    Result.error e
                | Result.Ok (core, renames) ->
                    Term.set_bind_state
                      (rename_bind_state renames
                         (Term.get_bind_state ())) ;
                    let core = update_self_bound_vars core in
                    let origin =
                      make_origin ~base:sq ~new_vars:c.vars ~new_hyps:c.hyps
                        ~raw_bind_state:c.binds ~renames ?tactic_alt:alt ()
                    in
                    begin match loop { core with origin } child_depth c.ts with
                    | Result.Error _ as e -> e
                    | Result.Ok done1 ->
                        begin match expand_cases sq rest child_depth with
                        | Result.Error _ as e -> e
                        | Result.Ok donerest ->
                            Result.ok (done1 @ donerest)
                        end
                    end
                end
          and multifocus sq ~ts:ts dead live =
            match live with
            | [] ->
                let to_release =
                  List.rev_filter_map begin fun form ->
                    if not @@ is_ground form then None else
                    match
                      purepos sq ~ts
                        ~succ:(fun _ts -> raise SaturateSuccess)
                        form
                    with
                    | _ -> Some form
                    | exception SaturateSuccess -> None
                  end dead in
                let num_released = List.length to_release in
                if num_released = 0 then NoRelease
                else
                  Released
                    (release sq ~ts ~nvs:[] ~nhs:[] to_release)
            | form :: live -> begin
                match form with
                | Arrow (f1, f2) ->
                    let cases = ref [] in
                    let add_proof _ts =
                      let f1 = normalize f1 in
                      let f2 = normalize f2 in
                      let f1 = Metaterm.map_terms Term.deep_copy f1 in
                      let f2 = Metaterm.map_terms Term.deep_copy f2 in
                      if is_ground f1 then
                        cases := (f1, f2) :: !cases
                    in
                    purepos sq ~ts ~succ:add_proof f1 ;
                    let live =
                      List.rev_map (fun (_, f2) -> f2) !cases @ live
                    in
                    multifocus sq ~ts:ts dead live
                | Binding (Forall, vs, form) ->
                    let ts = ts + 1 in
                    let alist =
                      fresh_nameless_alist ~sr
                        ~support:global_support ~tag:Logic ~ts vs
                    in
                    let form =
                      replace_metaterm_vars ~tag:Constant alist form
                    in
                    multifocus sq ~ts:ts dead (form :: live)
                | (False | Eq _ | Binding (Exists, _, _)
                  | And _ | Or _ | Pred _) ->
                    multifocus sq ~ts:ts (form :: dead) live
                | _ ->
                    multifocus sq ~ts:ts dead live
              end
          and purepos sq ~ts ~succ form =
            match form with
            | True -> succ ts
            | False -> ()
            | Or (f1, f2) ->
                purepos sq ~ts ~succ f1 ;
                purepos sq ~ts ~succ f2
            | And (f1, f2) ->
                purepos sq ~ts f1
                  ~succ:(fun ts -> purepos sq ~ts ~succ f2)
            | Binding (Exists, vs, form) ->
                let alist =
                  fresh_nameless_alist ~sr
                    ~support:global_support ~tag:Logic ~ts vs
                in
                let form =
                  replace_metaterm_vars ~tag:Constant alist form
                in
                purepos sq ~ts ~succ form
            | Eq (t1, t2) ->
                unwind_state begin fun () ->
                  if Unify.try_right_unify t1 t2 then succ ts
                end ()
            | Pred (_, cr) ->
                List.iter ~guard:unwind_state begin fun h ->
                  match (h : hyp).term with
                  | Pred (_, hr) ->
                      if satisfies hr cr then
                        all_meta_right_permute_unify
                          ~sc:(fun _ -> succ ts) form h.term
                  | _ -> ()
                end
                  (List.unique
                     ~cmp:(fun (h1 : hyp) (h2 : hyp) -> h1.term = h2.term)
                     sq.hyps)
            | Arrow _ | Binding _ | Obj _ -> ()
          and release sq ~ts ~nvs ~nhs forms =
            match forms with
            | [] ->
                let nvs = List.rev nvs in
                let nhs = List.rev nhs in
                [{ binds = Term.get_bind_state () ;
                   vars = nvs ;
                   hyps = nhs ;
                   ts = ts ;
                   index = next_index () }]
            | form :: forms -> begin
                match form with
                | True -> release sq ~ts ~nvs ~nhs forms
                | False -> []
                | Or (f1, f2) ->
                    let state = Term.get_scoped_bind_state () in
                    let cs1 = release sq ~ts ~nvs ~nhs (f1 :: forms) in
                    Term.set_scoped_bind_state state ;
                    let cs2 = release sq ~ts ~nvs ~nhs (f2 :: forms) in
                    cs1 @ cs2
                | And (f1, f2) ->
                    release sq ~ts ~nvs ~nhs (f1 :: f2 :: forms)
                | Binding (Exists, vs, form) ->
                    let (alist, vars) =
                      fresh_raised_alist ~sr
                        ~support:global_support
                        ~used:(nvs @ sq.vars) ~tag:Eigen vs
                    in
                    let nvs = List.rev_map term_to_pair vars @ nvs in
                    let form =
                      replace_metaterm_vars ~tag:Constant alist form
                    in
                    release sq ~ts ~nvs ~nhs (form :: forms)
                | Eq (t1, t2) -> begin
                    match
                      Unify.try_left_unify_cpairs
                        ~used:(nvs @ sq.vars) t1 t2
                    with
                    | Some cpairs ->
                        let nhs =
                          List.map (fun (t1, t2) -> Eq (t1, t2)) cpairs @ nhs
                        in
                        release sq ~ts ~nvs ~nhs forms
                    | None -> []
                  end
                | _ ->
                    let form = normalize form in
                    let nhs =
                      if List.mem form nhs then nhs else form :: nhs
                    in
                    release sq ~ts ~nvs ~nhs forms
              end
          in
          begin match loop sq depth0 0 with
          | Result.Error _ as e -> e
          | Result.Ok triples ->
              Result.ok (build_subgoals_full sq triples)
          end)

(* Proof state: explicit version of [subgoals],
   [bullet_stack] and [subgoal_focused].
   Branching tactics above produce subgoal lists; the
   scheduler installs them here. *)

type bullet_frame = {
  bullet : string ;
  siblings : sequent list ;
}

type proof_state = {
  focused : sequent option ;
  pending : sequent list ;
  bullets : bullet_frame list ;
  skip_seen : bool ;
}

let start_proof sq =
  { focused = Some sq ; pending = [] ; bullets = [] ;
    skip_seen = false }

(* Subgoal naming hints (hspec =>) *)

let merge_alt ~(tactic_alt : Hint.alt option) (subgoal_alt : Hint.alt) =
  match tactic_alt with
  | None -> subgoal_alt
  | Some t ->
      Hint.{
        vars =
          (if subgoal_alt.vars <> [] then subgoal_alt.vars else t.vars) ;
        hyps =
          (if subgoal_alt.hyps <> [] then subgoal_alt.hyps else t.hyps) ;
      }

let subgoal_spec sq (subgoal_alt : Hint.alt)
    : (sequent, string) result =
  match sq.origin with
  | None ->
      Result.error
        "Subgoal naming hint (=>) can only be used at the start of a subgoal"
  | Some { spec_applied = true ; _ } ->
      Result.error
        "Subgoal naming hint (=>) has already been given for this subgoal"
  | Some orig ->
      let alt = merge_alt ~tactic_alt:orig.tactic_alt subgoal_alt in
      let saved_bs = Term.get_bind_state () in
      let base_sq =
        { sq with
          vars = orig.base_vars ;
          user_vars = orig.base_user_vars ;
          hyps = orig.base_hyps ;
          goal = orig.base_goal ;
          count = orig.base_count ;
          origin = None }
      in
      let base_hyp_ids = List.map (fun h -> h.id) orig.base_hyps in
      let kept_hyps, added_hyps =
        List.partition (fun h -> List.mem h.id base_hyp_ids) sq.hyps
      in
      let named_sq =
        add_hyps_with_hint
          { sq with hyps = kept_hyps ; count = orig.base_count }
          (Some alt) (List.map (fun h -> h.term) added_hyps)
      in
      let rec drop n xs =
        if n <= 0 then xs
        else match xs with [] -> [] | _ :: xs -> drop (n - 1) xs
      in
      let named_added = drop (List.length kept_hyps) named_sq.hyps in
      let rec restore_hyps hyps names =
        match hyps with
        | [] -> []
        | h :: rest ->
            if List.mem h.id base_hyp_ids then
              h :: restore_hyps rest names
            else
              match names with
              | named :: names -> named :: restore_hyps rest names
              | [] -> h :: restore_hyps rest []
      in
      let sq =
        { named_sq with hyps = restore_hyps sq.hyps named_added }
      in
      let rename_result =
        if alt.vars = [] then Result.ok (sq, [])
        else
          let new_eigen =
            List.filter
              (fun (name, term) ->
                (not (List.mem_assoc name orig.base_vars))
                && is_free term)
              sq.vars
          in
          let new_eigen_names = List.map fst new_eigen in
          let base_nominals =
            List.map (fun (v : var) -> v.name)
              (nominal_vars_of_sequent base_sq)
          in
          let new_nominals =
            nominal_vars_of_sequent sq
            |> List.filter (fun (v : var) ->
                (not (List.mem v.name base_nominals))
                && not (List.mem v.name new_eigen_names))
          in
          let described =
            List.map (fun (_, term) -> (term_to_var term, true)) new_eigen
            @ List.map (fun (v : var) -> (v, false)) new_nominals
          in
          rename_described_spec sq ~hints:alt.vars ~base:base_sq
            ~raw_names:orig.raw_var_names described
      in
      begin match rename_result with
      | Result.Error e ->
          Term.set_bind_state saved_bs ;
          Result.error e
      | Result.Ok (core, renames) ->
          Term.set_bind_state
            (rename_bind_state renames (Term.get_bind_state ())) ;
          let core = update_self_bound_vars core |> normalize_sequent in
          Result.ok
            { core with
              active = true ;
              activate = noop ;
              origin = Some { orig with spec_applied = true } }
      end

(* Install tactic results: the first subgoal stays focused,
   the rest wait behind it (driver order preserved). *)
let push_subgoals st subs =
  match subs with
  | [] -> { st with focused = None }
  | first :: rest ->
      { st with
        focused = Some (activate_sequent first) ;
        pending = rest @ st.pending }

let rec next_subgoal st =
  match st.pending with
  | [] -> begin
      match st.bullets with
      | { siblings = [] ; _ } :: rest ->
          next_subgoal { st with bullets = rest }
      | _ :: _ -> { st with focused = None }
      | [] -> { st with focused = None }
    end
  | sq :: rest ->
      { st with
        focused = Some (activate_sequent sq) ;
        pending = rest }

let is_completed st =
  Option.is_none st.focused
  && st.pending = []
  && st.bullets = []

let bullet st b : (proof_state, string) result =
  match st.focused with
  | Some _ ->
      if List.exists (fun f -> f.bullet = b) st.bullets then
        Result.error
          (Printf.sprintf
             "Bullet %s is already active in an enclosing subgoal" b)
      else
        Result.ok
          { st with
            bullets = { bullet = b ; siblings = st.pending } :: st.bullets ;
            pending = [] }
  | None -> begin
      match st.bullets with
      | [] -> [%bug] "unfocused subgoal with empty bullet stack"
      | { bullet = expected ; siblings = next :: rest }
        :: stack_rest ->
          if b <> expected then
            Result.error
              (Printf.sprintf "Wrong bullet %s: expected %s" b expected)
          else
            Result.ok
              { st with
                focused = Some (activate_sequent next) ;
                pending = [] ;
                bullets =
                  { bullet = expected ; siblings = rest }
                  :: stack_rest }
      | { siblings = [] ; _ } :: _ ->
          [%bug] "unfocused subgoal with empty bullet stack"
    end

(* Display and annotations over explicit proof states *)

let separate_strings xs =
  let __max_len = 30 in
  let result = ref [] in
  let emit xs =
    result := String.concat "," (List.rev xs) :: !result
  in
  let rec spin nxs pos = function
    | [] -> emit nxs
    | x :: xs ->
        if pos + String.length x + 1 < __max_len then
          spin (x :: nxs) (pos + String.length x + 1) xs
        else begin
          emit nxs ;
          spin [x] (String.length x) xs
        end
  in
  spin [] 0 xs ;
  List.rev !result

let format_typed_vars ff (ty, xs) =
  let open Format in
  List.iter
    begin fun xs ->
      pp_print_string ff "  " ;
      pp_print_string ff xs ;
      pp_print_string ff " : " ;
      pp_open_box ff 0 ;
      Term.format_ty ff ty ;
      pp_close_box ff () ;
      pp_print_newline ff ()
    end
    (separate_strings xs)

let format_vars fmt (sq : sequent) =
  let open Format in
  let eigen_vars, inst_vars =
    List.partition Tactics.is_uninstantiated sq.vars
  in
  if eigen_vars <> [] then begin
    pp_print_string fmt "Variables: " ;
    if !Metaterm.show_types then begin
      pp_print_newline fmt () ;
      eigen_vars
      |> List.map (fun (x, xtm) -> (Term.tc [] xtm, x))
      |> List.sort (fun (ty1, _) (ty2, _) -> compare ty1 ty2)
      |> List.collate_assoc
      |> List.iter (format_typed_vars fmt)
    end else begin
      pp_open_hovbox fmt 0 ;
      pp_print_string fmt (fst (List.hd eigen_vars)) ;
      List.iter
        (fun v ->
          pp_print_space fmt () ;
          pp_print_string fmt (fst v))
        (List.tl eigen_vars) ;
      pp_close_box fmt () ;
      pp_print_newline fmt ()
    end
  end ;
  if inst_vars <> [] && !show_instantiations then
    List.iter
      begin fun (v, vtm) ->
        pp_print_string fmt v ;
        pp_print_string fmt " <-- " ;
        Term.format_term fmt vtm ;
        pp_print_newline fmt ()
      end
      inst_vars

let format_hyp fmt (h : hyp) =
  Format.fprintf fmt "%s : " h.id ;
  begin match h.abbrev with
  | None -> format_metaterm fmt h.term
  | Some s -> Format.fprintf fmt "%s" s
  end ;
  Format.pp_force_newline fmt ()

let format_hyps fmt (sq : sequent) =
  let am, hyps =
    List.fold_left
      begin fun (am, hs) (h : hyp) ->
        match h.abbrev with
        | None -> (am, h :: hs)
        | Some ab ->
            let am =
              match Itab.find ab am with
              | hs -> Itab.add ab (h.id :: hs) am
              | exception Not_found -> Itab.add ab [h.id] am
            in
            (am, hs)
      end
      (Itab.empty, []) sq.hyps
  in
  Itab.iter
    begin fun ab hs ->
      Format.fprintf fmt "%s : %s@\n"
        (String.concat "," (List.rev hs)) ab
    end
    am ;
  List.iter (format_hyp fmt) (List.rev hyps)

let format_sequent fmt (sq : sequent) =
  Format.pp_open_vbox fmt 0 ;
  format_vars fmt sq ;
  format_hyps fmt sq ;
  Format.fprintf fmt "============================@\n " ;
  format_metaterm fmt sq.goal ;
  Format.pp_close_box fmt ()

let format_count_other_subgoals fmt n =
  match n with
  | 0 -> ()
  | 1 -> Format.fprintf fmt "1 other subgoal.@\n@\n"
  | n -> Format.fprintf fmt "%d other subgoals.@\n@\n" n

let format_other_subgoals fmt st =
  let pristine = State.snapshot () in
  let budgets = Hashtbl.create 7 in
  let count = ref 0 in
  List.iter
    begin fun (sq : sequent) ->
      sq.activate () ;
      let depth = String.count sq.name '.' in
      let max_goals =
        match Hashtbl.find_opt budgets depth with
        | Some n -> n
        | None ->
            let n =
              match subgoal_max_at depth with
              | Some n -> n
              | None -> subgoal_max_default ()
            in
            Hashtbl.add budgets depth n ;
            n
      in
      if max_goals > 0 then begin
        Hashtbl.replace budgets depth (max_goals - 1) ;
        Format.fprintf fmt "@[<1>Subgoal %s%sis:@\n%a@]@\n@\n"
          sq.name
          (if sq.name = "" then "" else " ")
          format_metaterm (Metaterm.normalize sq.goal)
      end else incr count
    end
    st.pending ;
  format_count_other_subgoals fmt !count ;
  State.reload pristine

let remaining st =
  List.fold_left
    (fun acc f -> acc + List.length f.siblings)
    0 st.bullets

let next_bullet st =
  match st.focused, st.bullets with
  | None, { bullet ; siblings = _ :: _ } :: _ -> Some bullet
  | _ -> None

let format_unfocused st =
  match st.bullets with
  | [] -> "Proof completed."
  | f :: _ ->
      let n = remaining st in
      Printf.sprintf
        "Subgoal completed. Focus next subgoal with bullet %s (%d subgoal%s \
         remaining)."
        f.bullet n
        (if n = 1 then "" else "s")

let get_display ?margin st =
  let buf = Buffer.create 100 in
  let fmt = Format.formatter_of_buffer buf in
  begin match margin with
  | Some m ->
      let m = max 20 m in
      Format.pp_set_margin fmt m ;
      Format.pp_set_max_indent fmt (max 10 (m - 10))
  | None -> ()
  end ;
  begin
    Format.pp_open_box fmt 0 ;
    begin match st.focused with
    | None ->
        Format.fprintf fmt "@\n%s@\n@\n" (format_unfocused st)
    | Some sq ->
        if sq.name = "" then Format.fprintf fmt "@\n"
        else
          Format.fprintf fmt "Subgoal %s:@\n@\n" sq.name ;
        format_sequent fmt sq ;
        Format.fprintf fmt "@\n@\n" ;
        format_other_subgoals fmt st
    end ;
    Format.pp_close_box fmt () ;
    Format.pp_print_flush fmt ()
  end ;
  Buffer.contents buf

let sequent_json (sq : sequent) : Json.t =
  let vars =
    List.map
      begin fun (((v, t) as vt) : id * term) ->
        `List
          [ `String v ;
            (if Tactics.is_uninstantiated vt then `Null
             else `String (term_to_string t)) ]
      end
      sq.vars
  in
  let hyps =
    List.map
      begin fun (h : hyp) ->
        `List
          [ `String h.id ;
            `String (metaterm_to_string h.term) ]
      end
      sq.hyps
  in
  let goal = metaterm_to_string sq.goal in
  `Assoc
    [ "name", `String sq.name ;
      "vars", `List vars ;
      "hyps", `List hyps ;
      "goal", `String goal ]

let all_subgoals_json st : Json.t list =
  let pristine = State.snapshot () in
  Fun.protect
    ~finally:(fun () -> State.reload pristine)
    (fun () ->
      let serialize ?bullet (sq : sequent) =
        sq.activate () ;
        match sequent_json sq, bullet with
        | `Assoc fields, Some b -> `Assoc (("bullet", `String b) :: fields)
        | json, _ -> json
      in
      let focused =
        match st.focused with
        | None -> []
        | Some sq -> [serialize sq]
      in
      let pending = List.map (fun sq -> serialize sq) st.pending in
      let from_bullets =
        List.concat_map
          (fun (f : bullet_frame) ->
            List.map (fun sq -> serialize ~bullet:f.bullet sq) f.siblings)
          st.bullets
      in
      focused @ pending @ from_bullets)

let state_json st : Json.t =
  begin
    match st.focused with
    | None ->
        `Assoc
          [ "more", `Int (remaining st) ;
            "goal", `String "" ;
            "hyps", `List [] ;
            "vars", `List [] ;
            "name", `String "" ;
            "unfocused", `String (format_unfocused st) ]
    | Some sq ->
        let vars =
          List.map
            begin fun (((v, t) as vt) : id * term) ->
              `List
                [ `String v ;
                  (if Tactics.is_uninstantiated vt then `Null
                   else `String (term_to_string t)) ]
            end
            sq.vars
        in
        let hyps =
          List.map
            begin fun (h : hyp) ->
              `List
                [ `String h.id ;
                  `String (metaterm_to_string h.term) ]
            end
            sq.hyps
        in
        let goal = metaterm_to_string sq.goal in
        `Assoc
          [ "more", `Int (List.length st.pending) ;
            "goal", `String goal ;
            "hyps", `List hyps ;
            "vars", `List vars ;
            "name", `String sq.name ]
  end
