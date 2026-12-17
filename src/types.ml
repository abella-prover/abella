(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

open Metaterm
open Term
open Typing
open Printf
open Extensions

type uclause = string option * uterm * uterm list
type clause = string list * term

type flavor = Inductive | CoInductive

type udef_clause = umetaterm * umetaterm
type def_clause = {
  head : metaterm ;
  body : metaterm ;
}
type def = {
  flavor   : flavor ;
  typarams : string list ;
  mutual   : ty Itab.t ;
  clauses  : def_clause list ;
}
type defs_table = (string, def) Hashtbl.t

type id = string

type qualid = string list

type module_source =
  | QuoteSource of string * pos
  | NameSource of id

type module_import = {
  alias  : id option ;
  source : module_source ;
  tyargs : ty list ;
  withs  : (qualid * qualid) list ;
}

exception Reported_parse_error

type set_value =
  | Str           of string
  | Int           of int
  | QStr          of string

(** The type of appeals to usable things (e.g., hypotheses, lemmas) *)
type clearable =
  | Keep          of id * ty option list
  | Remove        of id * ty option list

type suspension = {
  predicate : id wpos ;
  arity : int ;
  flex : int list ;             (* sorted, unique, all < arity *)
}

type common_command =
  | Back | Reset
  | Set           of string * set_value
  | Show          of string
  | ShowModule    of module_source
  | Quit

type top_command =
  | TheoremBlock  of (id * string list * umetaterm) list
  | Axiom         of id * string list * umetaterm
  | Define        of flavor * tyctx * udef_clause list
  | Import        of string * pos * (string * string) list
  | ImportModule  of module_import
  | Module        of id * id list
  | End           of id
  | Specification of string * pos
  | Query         of umetaterm
  | Kind          of id list * knd
  | Type          of id list * ty
  | InductiveType of (id * knd) list * (id * ty) list
  | InductiveTypeRetro of id list
  | Close         of aty list
  | SSplit        of id * id list
  | Suspend       of uterm * id list option
  | TopCommon     of common_command

type fin = Finished | Unfinished | Axiomatic

type guard = {
  predicate : id ;
  pattern : term ;
  condition : term list ;
}

type inductive_decl = {
  tycons : (id * knd * string list) list ;
  ctors : (id * ty) list ;
}

type compiled =
  | CTheorem      of id * string list * metaterm * fin
  | CDefine       of flavor * string list * tyctx * def_clause list
  | CImport       of string * (string * string) list
  | CKind         of id list * knd
  | CType         of id list * string list * ty
  | CClose        of (aty * aty list) list
  | CSuspend      of guard
  | CInductiveType of inductive_decl

type witness =
  | WTrue
  | WHyp          of id
  | WLeft         of witness
  | WRight        of witness
  | WSplit        of witness * witness
  | WForall       of id list * witness
  | WIntros       of id list * witness
  | WExists       of (id * uterm) list * witness
  | WReflexive
  | WUnfold       of id * int * witness list
  | WMagic

let witness_to_string =
  let bind_to_string (id, t) =
    id ^ " = " ^ uterm_to_string t
  in

  let rec aux = function
    | WTrue -> "true"
    | WHyp id -> "apply " ^ id
    | WLeft w -> "left " ^ aux w
    | WRight w -> "right " ^ aux w
    | WSplit(w1,w2) -> "split(" ^ aux w1 ^ ", " ^ aux w2 ^ ")"
    | WForall(ids,w) ->
        "forall[" ^ (String.concat ", " ids) ^ "] " ^ aux w
    | WIntros(ids,w) ->
        "intros[" ^ (String.concat ", " ids) ^ "] " ^ aux w
    | WExists(binds,w) ->
        "exists[" ^ (String.concat ", " (List.map bind_to_string binds)) ^
        "] " ^ aux w
    | WReflexive -> "="
    | WUnfold(id,n,[]) ->
        Printf.sprintf "unfold(%s, %d)" id n
    | WUnfold(id,n,ws) ->
        let ws = List.map aux ws |> String.concat ", " in
        Printf.sprintf "unfold(%s, %d, %s)" id n ws
    | WMagic -> "*"
  in
  aux

type depth_bound = int

type ewitness =
  | ETerm of uterm
  | ESub  of id * uterm

type clear_mode =
  | Clear_delete
  | Clear_extro

module Hint = struct
  type name =
    | User of id
    | Repeat of id
    | System

  type alt = {
    vars : name list ;
    hyps : name list ;
  }

  type t = alt list
end

type rewrite_dir =
  | Left_to_right
  | Right_to_left

type rewrite_target =
  | Rewrite_goal
  | Rewrite_hyps of id list
  | Rewrite_all

type ind_arg =
  | Pos of int
  | Var of id

type command =
  | Induction    of ind_arg list * Hint.t
  | CoInduction  of Hint.t
  | Apply        of depth_bound option * clearable
                    * clearable list * (id * uterm) list * Hint.t
  | Backchain    of depth_bound option * clearable * (id * uterm) list
  | Compute      of clearable list * int option * Hint.t
  | ComputeAll   of int option * Hint.t * [`CLEAR | `KEEP]
  | CutFrom      of clearable * clearable * uterm * Hint.t
  | Cut          of clearable * clearable * Hint.t
  | SearchCut    of clearable * Hint.t
  | Inst         of clearable * (id * uterm) list * Hint.t
  | Case         of clearable * Hint.t
  | Assert       of umetaterm * int option * Hint.t
  | Monotone     of clearable * uterm * Hint.t
  | Exists       of [`EXISTS | `WITNESS] * ewitness list
  | Clear        of clear_mode * id list
  | ClearDups
  | Abbrev       of id list * string
  | Unabbrev     of id list
  | Rename       of id * id
  | Permute      of id list * id option
  | Rewrite      of rewrite_dir * clearable * int list * rewrite_target * Hint.t
  | Search       of [`nobounds | `depth of depth_bound | `witness of witness]
  | Split
  | SplitStar
  | Left
  | Right
  | Intros       of Hint.alt
  | Unfold       of clause_selector * solution_selector
  | Saturate     of { depth : int option ; lemmas : id list ; hint : Hint.t }
  | Skip
  | Try          of command
  | Then         of command * command
  | Alt          of command * command
  | Repeat       of int option * command
  | Bullet       of string
  | SubgoalSpec  of Hint.alt
  | Abort
  | Undo
  | Common       of common_command

and clause_selector =
  | Select_any
  | Select_num   of int
  | Select_named of string

and solution_selector =
  | Solution_first
  | Solution_all

type any_command =
  | ATopCommand  of top_command
  | ACommand     of command
  | ACommon      of common_command

type sig_decl =
  | SKind        of id wpos list * knd wpos
  | SType        of id wpos list * ty wpos

type lpsig =
  | Sig of {
      name : string wpos ;
      accum_sig : string wpos list ;
      decls : sig_decl wpos list ;
    }

type lpmod =
  | Mod of {
      name : string wpos ;
      accum : string wpos list ;
      clauses : uclause wpos list ;
    }

let udef_to_string (head, body) =
  if body = UTrue then
    umetaterm_to_string head
  else
    sprintf "%s := %s" (umetaterm_to_string head)
      (umetaterm_to_formatted_string body)

let udef_clauses_to_string cls =
  String.concat ";\n" (List.map udef_to_string cls)

let set_value_to_string v =
  match v with
    | Str s -> s
    | Int d -> string_of_int d
    | QStr s -> sprintf "%S" s

let id_list_to_string ids =
  String.concat ", " ids

let idtys_to_string idtys =
  String.concat ",\t\n"
    (List.map (fun (id, ty) -> id ^ " : " ^ (ty_to_string ty)) idtys)

let inst_to_string tys =
  let tyo_to_string = function
    | Some ty -> ty_to_string ty
    | None -> "_"
  in
  match tys with
  | [] -> ""
  | _ -> "[" ^ (List.map tyo_to_string tys |> String.concat ",") ^ "]"

let clearable_to_string cl =
  match cl with
  | Keep (h, tys) -> h ^ inst_to_string tys
  | Remove (h, tys) -> "*" ^ h ^ inst_to_string tys

let common_command_to_string cc =
  match cc with
  | Back ->
      sprintf "#<back>"
  | Reset ->
      sprintf "#<reset>"
  | Set(k, v) ->
      sprintf "Set %s %s" k (set_value_to_string v)
  | Show nm ->
      sprintf "Show %s" nm
  | ShowModule (QuoteSource (filename, _)) ->
      sprintf "Show Module %S" filename
  | ShowModule (NameSource name) ->
      sprintf "Show Module %s" name
  | Quit ->
      sprintf "Quit"

let gen_to_string tys =
  match tys with
  | [] -> ""
  | _ -> " [" ^ String.concat "," tys ^ "]"

let aty_list_to_string atys =
  String.concat "," (List.map aty_to_string atys)

let qualid_to_string (q : qualid) =
  String.concat "." q

let module_source_to_string = function
  | QuoteSource (filename, _) -> sprintf "%S" filename
  | NameSource name -> name

let module_import_to_string mi =
  let alias = match mi.alias with
    | None -> ""
    | Some name -> name ^ " = "
  in
  let tyargs = match mi.tyargs with
    | [] -> ""
    | tys ->
        sprintf "[%s]" (String.concat ", " (List.map ty_to_string tys))
  in
  let withs = match mi.withs with
    | [] -> ""
    | ws ->
        let one (key, value) =
          sprintf "%s := %s"
            (qualid_to_string key) (qualid_to_string value)
        in
        sprintf " with %s" (String.concat ", " (List.map one ws))
  in
  sprintf "Import Module %s%s%s%s"
    alias (module_source_to_string mi.source) tyargs withs

let module_to_string name params =
  match params with
  | [] -> sprintf "Module %s" name
  | _ -> sprintf "Module %s[%s]" name (String.concat ", " params)

let top_command_to_string tc =
  match tc with
    | TheoremBlock decls ->
        let decl (name, tys, body) =
          sprintf "%s%s : \n%s" name (gen_to_string tys)
            (umetaterm_to_formatted_string body)
        in
        sprintf "Theorem %s" (String.concat ",\n" (List.map decl decls))
    | Axiom(name, tys, body) ->
        sprintf "Axiom %s%s : \n%s" name (gen_to_string tys)
          (umetaterm_to_formatted_string body)
    | Define(flavor, idtys, cls) ->
        sprintf "%s %s by \n%s"
          (match flavor with Inductive -> "Define" | _ -> "CoDefine")
          (idtys_to_string idtys) (udef_clauses_to_string cls) ;
    | Import (filename, _, withs) ->
        sprintf "Import \"%s\"%s%s" filename
          (if withs = [] then "" else " with ")
          (withs |>
           List.map (fun (a, b) -> a ^ " := " ^ b) |>
           String.concat ", ")
    | ImportModule mi ->
        module_import_to_string mi
    | Module (name, params) ->
        module_to_string name params
    | End name ->
        sprintf "End %s" name
    | Specification (filename, _) ->
        sprintf "Specification \"%s\"" filename
    | Query q ->
        sprintf "Query %s" (umetaterm_to_formatted_string q)
    | Kind (ids, knd) ->
        sprintf "Kind %s %s" (id_list_to_string ids) (knd_to_string knd)
    | Type(ids, ty) ->
        sprintf "Type %s %s" (id_list_to_string ids) (ty_to_string ty)
    | InductiveType(tys, ctors) ->
        sprintf "Inductive Type %s by %s"
          (String.concat ", "
             (List.map (fun (id, ki) -> id ^ " : " ^ knd_to_string ki) tys))
          (String.concat "; "
             (List.map (fun (id, ty) -> id ^ " : " ^ ty_to_string ty) ctors))
    | InductiveTypeRetro ids ->
        sprintf "Inductive Type %s" (String.concat ", " ids)
    | Close atys ->
        sprintf "Close %s" (aty_list_to_string atys)
    | SSplit(id, ids) ->
        if ids <> [] then
          sprintf "Split %s as %s" id (id_list_to_string ids)
        else
          sprintf "Split %s" id
    | Suspend (head, None) ->
        sprintf "Suspend %s" (uterm_to_string head)
    | Suspend (head, Some test) ->
        sprintf "Suspend %s := %s"
          (uterm_to_string head)
          (String.concat ", " test)
    | TopCommon(cc) ->
        common_command_to_string cc

let withs_to_string ws =
  String.concat ", "
    (List.map (fun (x,t) -> x ^ " = " ^ (uterm_to_string t)) ws)

let name_hint_to_string = function
  | Hint.User name -> name
  | Hint.Repeat name -> name ^ "*"
  | System -> "_"

let alt_to_string Hint.{vars ; hyps} =
  let vars = List.map (fun hint -> "!" ^ name_hint_to_string hint) vars in
  let hyps = List.map name_hint_to_string hyps in
  String.concat " " (vars @ hyps)

let hint_to_string = function
  | [] -> ""
  | [alt] -> sprintf "%s : " (alt_to_string alt)
  | alts ->
      List.map alt_to_string alts
      |> String.concat " | "
      |> sprintf "[%s] : "

let clearables_to_string cls =
  List.map clearable_to_string cls |> String.concat " "

let dbound_to_string = function
  | None -> ""
  | Some n -> " " ^ string_of_int n

let ewitness_to_string = function
  | ETerm t -> uterm_to_string t
  | ESub (x, t) -> x ^ " = " ^ uterm_to_string t

let rec command_to_string c =
  match c with
    | Induction(is, hn) ->
        let arg_to_string = function
          | Pos n -> string_of_int n
          | Var x -> x
        in
        sprintf "%sinduction on %s" (hint_to_string hn)
          (String.concat " " (List.map arg_to_string is))
    | CoInduction hn ->
        sprintf "%scoinduction" (hint_to_string hn)
    | Apply(dbound, h, hs, ws, hn) -> begin
        let open Buffer in
        let buf = create 10 in
        add_string buf (hint_to_string hn) ;
        add_string buf "apply" ;
        add_string buf (dbound_to_string dbound) ;
        add_string buf (" " ^ clearable_to_string h) ;
        if hs <> [] then
          (add_string buf " to " ;
           add_string buf (clearables_to_string hs)) ;
        if ws <> [] then
          (add_string buf " with " ;
           add_string buf (withs_to_string ws)) ;
        contents buf
      end
    | Backchain(dbound, h, []) ->
        sprintf "backchain%s %s"
          (dbound_to_string dbound)
          (clearable_to_string h)
    | Backchain(dbound, h, ws) ->
        sprintf "backchain%s %s with %s"
          (dbound_to_string dbound)
          (clearable_to_string h)
          (withs_to_string ws)
    | Compute (hs, dp, hn) ->
        sprintf "%scompute%s %s"
          (hint_to_string hn)
          (match dp with Some dp -> " " ^ string_of_int dp | None -> "")
          (clearables_to_string hs)
    | ComputeAll (dp, hn, clr) ->
        sprintf "%scompute%s (%sall)"
          (hint_to_string hn)
          (match dp with Some dp -> " " ^ string_of_int dp | None -> "")
          (if clr = `CLEAR then "*" else "")
    | Cut(h1, h2, hn) ->
        sprintf "%scut %s with %s"
          (hint_to_string hn)
          (clearable_to_string h1)
          (clearable_to_string h2)
    | CutFrom(h, arg, t, hn) ->
        sprintf "%scut %s from %s with %s"
          (hint_to_string hn) (uterm_to_string t)
          (clearable_to_string h)
          (clearable_to_string arg)
    | SearchCut(h, hn) ->
        sprintf "%s cut %s" (hint_to_string hn)
          (clearable_to_string h)
    | Inst(h, ws, hn) ->
        sprintf "%s inst %s with %s" (hint_to_string hn)
          (clearable_to_string h)
          (withs_to_string ws)
    | Case(Keep (h, _), hn) ->
        sprintf "%scase %s (keep)" (hint_to_string hn) h
    | Case(Remove (h, _), hn) ->
        sprintf "%scase %s" (hint_to_string hn) h
    | Assert(t, dp, hn) ->
        sprintf "%sassert %s%s"
          (hint_to_string hn)
          (match dp with
           | Some dp -> string_of_int dp ^ " "
           | None -> "")
          (umetaterm_to_formatted_string t)
    | Monotone(h, t, hn) ->
        sprintf "%smonotone %s with %s"
          (hint_to_string hn)
          (clearable_to_string h)
          (uterm_to_string t)
    | Exists (how, ews) ->
        let hows = match how with
          | `EXISTS -> "exists"
          | `WITNESS -> "witness"
        in
        sprintf "%s %s" hows
          (List.map ewitness_to_string ews |> String.concat ", ")
    | Clear (cm, hs) ->
        sprintf "clear %s%s"
          (match cm with
           | Clear_delete -> ""
           | Clear_extro -> " -> ")
          (String.concat " " hs)
    | ClearDups -> sprintf "clear"
    | Abbrev(hs, s) ->
        sprintf "abbrev %s \"%s\"" (String.concat " " hs) s
    | Unabbrev hs ->
        sprintf "unabbrev %s" (String.concat " " hs)
    | Rename(hfrom, hto) ->
        sprintf "rename %s to %s" hfrom hto
    | Permute(ids, t) ->
        sprintf "permute (%s)%s"
          (String.concat " " ids)
          (match t with None -> "" | Some h -> " " ^ h)
    | Rewrite (dir, eq, occs, tgt, hn) ->
        let dirs = match dir with
          | Left_to_right -> ""
          | Right_to_left -> "<- "
        in
        let occss = match occs with
          | [] -> ""
          | ns -> " @ " ^ String.concat " " (List.map string_of_int ns)
        in
        let tgts = match tgt with
          | Rewrite_goal -> ""
          | Rewrite_hyps hs -> " (" ^ String.concat " " hs ^ ")"
          | Rewrite_all -> " (all)"
        in
        sprintf "%srewrite %s%s%s%s"
          (hint_to_string hn) dirs (clearable_to_string eq) occss tgts
    | Search(`nobounds) -> "search"
    | Search(`depth d) -> sprintf "search %d" d
    | Search(`witness w) -> sprintf "search with %s" (witness_to_string w)
    | Split -> "split"
    | SplitStar -> "split*"
    | Left -> "left"
    | Right -> "right"
    | Unfold (clause_sel, sol_sel) ->
        sprintf "unfold%s%s"
          (match clause_sel with
           | Select_any -> ""
           | Select_num n -> " " ^ string_of_int n
           | Select_named n -> " " ^ n)
          (match sol_sel with
           | Solution_first -> ""
           | Solution_all -> " (all)")
    | Saturate { hint = hn ; depth ; lemmas } -> begin
        let dp = match depth with
          | None -> ""
          | Some n -> " " ^ string_of_int n
        in
        sprintf "%sfchain%s %s" (hint_to_string hn) dp
          (String.concat " " lemmas)
      end
    | Intros alt ->
        let hint = alt_to_string alt in
        if hint = "" then "intros" else "intros " ^ hint
    | Skip -> "skip"
    | Try c ->
        sprintf "try %s" (alt_command_to_string c)
    | Repeat (None, c) ->
        sprintf "repeat %s" (alt_command_to_string c)
    | Repeat (Some n, c) ->
        sprintf "repeat %d %s" n (alt_command_to_string c)
    | Then (c1, c2) ->
        sprintf "%s ; %s"
          (alt_command_to_string c1)
          (command_to_string c2)
    | Alt (c1, c2) ->
        sprintf "%s || %s"
          (prefix_command_to_string c1)
          (alt_command_to_string c2)
    | Bullet b -> b
    | SubgoalSpec alt ->
        let s = alt_to_string alt in
        if s = "" then "[] =>" else sprintf "%s =>" s
    | Abort -> "abort"
    | Undo -> "undo"
    | Common(cc) -> common_command_to_string cc

and alt_command_to_string c =
  match c with
  | Then _ -> "(" ^ command_to_string c ^ ")"
  | Alt (c1, c2) ->
      sprintf "%s || %s"
        (prefix_command_to_string c1)
        (alt_command_to_string c2)
  | _ -> command_to_string c

and prefix_command_to_string c =
  match c with
  | Then _ | Alt _ | Try _ | Repeat _ ->
      "(" ^ command_to_string c ^ ")"
  | _ -> command_to_string c
