(****************************************************************************)
(* Copyright (C) 2007-2009 Gacek                                            *)
(* Copyright (C) 2013-2022 Inria (Institut National de Recherche            *)
(*                                en Informatique et en Automatique)        *)
(*                                                                          *)
(* This file is part of Abella.                                             *)
(*                                                                          *)
(* Abella is free software: you can redistribute it and/or modify           *)
(* it under the terms of the GNU General Public License as published by     *)
(* the Free Software Foundation, either version 3 of the License, or        *)
(* (at your option) any later version.                                      *)
(*                                                                          *)
(* Abella is distributed in the hope that it will be useful,                *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of           *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the            *)
(* GNU General Public License for more details.                             *)
(*                                                                          *)
(* You should have received a copy of the GNU General Public License        *)
(* along with Abella.  If not, see <http://www.gnu.org/licenses/>.          *)
(****************************************************************************)

open Types
open Typing
open Extensions
open Format

module H = Hashtbl

let sig_cache = H.create 10

let clear_specification_cache () =
  H.clear sig_cache

let position lexbuf =
  let curr = lexbuf.Lexing.lex_curr_p in
  let file = curr.Lexing.pos_fname in
  let line = curr.Lexing.pos_lnum in
  let char = curr.Lexing.pos_cnum - curr.Lexing.pos_bol in
    if file = "" then
      "" (* lexbuf information is rarely accurate at the toplevel *)
    else
      sprintf ": file %s, line %d, character %d" file line char

let read_lp ext parser name =
  let module Src = (val Source.read (name ^ ext)) in
  let lexbuf = Src.lex true in
  try parser Lexer.token lexbuf with
  | Parsing.Parse_error | Reported_parse_error ->
      Output.msg_printf ~severity:Error
        "Syntax error%s." (position lexbuf) ;
      failwith "Failed while reading specification"
  | End_of_file ->
      failwithf "Unexpected end of file in %s" (name ^ ext)

let read_lpsig = read_lp ".sig" Parser.lpsig
let read_lpmod = read_lp ".mod" Parser.lpmod

let merge_signs signs =
  let (ktables, ctables) = List.split signs in
  let ktable =
    List.fold_left
      (fun acc ktable ->
         Term.Itab.fold
           (fun id knd acc ->
              match Term.Itab.find_opt id acc with
              | Some knd' ->
                  if knd <> knd' then
                    failwithf "Type constructor %s has inconsistent kind declarations" id
                  else acc
              | None -> Term.Itab.add id knd acc)
           ktable acc)
      Term.Itab.empty ktables
  in
  let ctable =
    List.fold_left
      (fun acc ctable ->
         Term.Itab.fold (fun id centry acc -> Term.Itab.add id centry acc) ctable acc)
      Term.Itab.empty ctables
  in
  (* Re-check consistency of merged constants against merged kinds *)
  let sign = (ktable, ctable) in
  Term.Itab.iter (fun id centry -> check_const sign (id, centry.pty)) ctable ;
  sign

let add_decl sign decl =
  match decl.el with
  | SKind(tynames, knd) ->
      add_types sign (List.map get_el tynames) knd.el
  | SType(ids, ty) ->
      check_spec_logic_type ty.el ;
      add_consts sign (List.map (fun id -> (id.el, ty.el)) ids)

let rec get_sign_accum_sigs filename =
  try match H.find sig_cache filename with
    | None -> failwith ("Cyclic dependency in signature " ^ filename)
    | Some (sign, accum_sigs) -> (sign, accum_sigs)
  with
    | Not_found ->
        H.add sig_cache filename None ;
        let Sig {name ; accum_sig ; decls } = read_lpsig filename in
          if name.el <> Filename.basename filename then
            failwithf "Expected 'sig %s.' but found 'sig %s.'"
              (Filename.basename filename) name.el ;
          let accum_signs = List.map get_sign_ accum_sig in
          let sign = merge_signs (Frame.pervasive_sign :: accum_signs) in
          let sign = List.fold_left add_decl sign decls in
            H.replace sig_cache filename (Some(sign, accum_sig)) ;
            (sign, accum_sig)

and get_sign filename = fst (get_sign_accum_sigs filename)

and get_sign_ wpos = get_sign wpos.el

let merge_named_clauses ncs =
  let cmp (x, _) (y, _) = (x=y) in
    List.unique ~cmp ncs

let ensure_no_redefine_keywords name uclauses =
  List.iter begin fun { el = (_, head, _) ; _ } ->
    let id = uterm_head_name head in
    if id = Reserved.pi || id = Reserved.imp || id = Reserved.amp then
      failwithf "Module %s attempts to re-define keyword %s"
        name id
  end uclauses

module T = Typing.Make (struct
  type t = Typing.sign * Subordination.sr
  let get_kind ((kt, _), _) id = Term.Itab.find_opt id kt
  let get_const ((_, ct), _) id = Term.Itab.find_opt id ct
  let get_sr (_, sr) = sr
end)

let get_clauses_with_map ~sr filename =
  let cmap = ref Term.Itab.empty in
  let rec collect_mod fname =
    let Mod { name ; accum ; clauses } = read_lpmod fname in
    if name.el <> Filename.basename fname then
      failwithf "Expected 'module %s.' but found 'module %s.'"
        (Filename.basename fname) name.el ;
    ensure_no_redefine_keywords name.el clauses ;
    let (sign, accum_sigs) = get_sign_accum_sigs fname in
    let non_accum =
      List.minus (List.map get_el accum) (List.map get_el accum_sigs)
    in
    if non_accum <> [] then
      failwithf "Signature %s must accum_sig %s."
        fname (String.concat ", " non_accum) ;
    let accum_clauses =
      List.flatten_map collect_mod (List.map get_el accum)
    in
    let seen_clause cname = Term.Itab.mem cname !cmap in
    let register_clause cname res = cmap := Term.Itab.add cname res !cmap in
    let typed =
      List.map
        (fun cl ->
           T.type_uclause ~seen_clause ~register_clause (sign, sr) cl.el)
        clauses
    in
    (merge_named_clauses accum_clauses) @ [fname, typed]
  in
  let cls = List.flatten_map snd (collect_mod filename) in
  (cls, !cmap)
