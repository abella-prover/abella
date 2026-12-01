(*
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 *)

(** Reformat .thm and .thmod files.

    Line-based port of the bullet-driven indentation in
    emacs/abella.el, with configurable indentation width and tab
    output. Tactic commands in bulleted proofs are re-indented and
    wrapped to the column width; multi-line declarations keep their
    relative indentation and are only shifted as a block. *)

let top_commands = [
  "Theorem" ; "Axiom" ; "Define" ; "CoDefine" ; "Kind" ; "Type" ;
  "Import" ; "Specification" ; "Split" ; "Close" ; "Query" ; "Set" ;
  "Show" ; "Suspend" ; "Module" ; "End" ;
]

let is_space c = c = ' ' || c = '\t' || c = '\r'
let is_id_char c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') || c = '_' || c = '\''

let strip_trailing s =
  let n = String.length s in
  let i = ref n in
  while !i > 0 &&
        (s.[!i - 1] = ' ' || s.[!i - 1] = '\t' || s.[!i - 1] = '\r')
  do decr i done ;
  String.sub s 0 !i

let count_leading_ws line =
  let n = String.length line in
  let i = ref 0 in
  while !i < n && (line.[!i] = ' ' || line.[!i] = '\t') do incr i done ;
  !i

let trim_leading_ws line =
  let k = count_leading_ws line in
  String.sub line k (String.length line - k)

let is_blank_line s =
  let n = String.length s in
  let i = ref 0 in
  while !i < n && is_space s.[!i] do incr i done ;
  !i = n

(* Match a top-level command at line start. Returns the keyword. *)
let match_top line =
  let n = String.length line in
  let i = ref 0 in
  while !i < n && (line.[!i] = ' ' || line.[!i] = '\t') do incr i done ;
  let start = !i in
  let rec try_each = function
    | [] -> None
    | kw :: rest ->
        let m = String.length kw in
        if start + m <= n && String.sub line start m = kw then
          let after = start + m in
          if after < n && is_id_char line.[after] then try_each rest
          else Some (kw, start)
        else try_each rest
  in
  try_each top_commands

(* Match an indentation bullet at line start.
   Returns (token, token_start_col_in_bytes). *)
let match_bullet line =
  let n = String.length line in
  let i = ref 0 in
  while !i < n && (line.[!i] = ' ' || line.[!i] = '\t') do incr i done ;
  let start = !i in
  if start >= n then None
  else begin
    let c = line.[start] in
    if c <> '-' && c <> '+' && c <> '*' then None
    else begin
      let j = ref start in
      while !j < n && line.[!j] = c do incr j done ;
      let tok = String.sub line start (!j - start) in
      if !j >= n || line.[!j] = ' ' || line.[!j] = '\t' then
        Some (tok, start)
      else None
    end
  end

(* A line that only closes the command: a "." terminator,
   optionally followed by a "%" comment. *)
let is_lone_dot trimmed =
  String.length trimmed > 0 && trimmed.[0] = '.' &&
  (let rest =
     trim_leading_ws
       (String.sub trimmed 1 (String.length trimmed - 1))
   in
   rest = "" || (String.length rest > 0 && rest.[0] = '%'))

(* Byte-offset scanner: which positions are code (not in
   % line comments, /* */ block comments, or "..." strings)? *)
let compute_is_code text =
  let n = String.length text in
  let is_code = Array.make n true in
  let depth = ref 0 in
  let in_str = ref false in
  let in_line = ref false in
  let i = ref 0 in
  while !i < n do
    let c = text.[!i] in
    if !in_line then begin
      is_code.(!i) <- false ;
      if c = '\n' then in_line := false ;
      incr i
    end else if !in_str then begin
      is_code.(!i) <- false ;
      if c = '"' then in_str := false ;
      incr i
    end else if !depth > 0 then begin
      is_code.(!i) <- false ;
      if c = '/' && !i + 1 < n && text.[!i + 1] = '*' then begin
        is_code.(!i + 1) <- false ;
        incr depth ; i := !i + 2
      end else if c = '*' && !i + 1 < n && text.[!i + 1] = '/' then begin
        is_code.(!i + 1) <- false ;
        decr depth ; i := !i + 2
      end else incr i
    end else begin
      (* code state; is_code stays true for this byte *)
      if c = '"' then begin in_str := true ; incr i end
      else if c = '/' && !i + 1 < n && text.[!i + 1] = '*' then begin
        is_code.(!i + 1) <- false ;
        depth := 1 ; i := !i + 2
      end
      else if c = '%' then begin in_line := true ; incr i end
      else incr i
    end
  done ;
  is_code

let split_lines text =
  (* Split on '\n'; strip a trailing '\r' per line. *)
  let raw = String.split_on_char '\n' text in
  List.map
    (fun s ->
      let m = String.length s in
      if m > 0 && s.[m - 1] = '\r' then String.sub s 0 (m - 1) else s)
    raw

let line_offsets lines =
  (* Start byte offset of each line in the '\n'-joined text. *)
  let offs = Array.make (List.length lines) 0 in
  let off = ref 0 in
  List.iteri
    (fun i line ->
      offs.(i) <- !off ;
      off := !off + String.length line + 1)
    lines ;
  offs

let is_dot_terminator text is_code dot =
  (* '.' at [dot] ends a command when it is code and followed
     by whitespace, '%', '/*', or end of text. *)
  if dot < 0 || dot >= String.length text then false
  else if text.[dot] <> '.' || not is_code.(dot) then false
  else begin
    let n = String.length text in
    if dot + 1 >= n then true
    else begin
      let c = text.[dot + 1] in
      c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '%' ||
      (c = '/' && dot + 2 < n && text.[dot + 2] = '*')
    end
  end

let find_header_end text is_code from_limit limit =
  let i = ref from_limit in
  let found = ref None in
  while !i < limit && !found = None do
    if is_dot_terminator text is_code !i then found := Some (!i + 1) ;
    incr i
  done ;
  !found

let visual_width ~tabstop s =
  let w = ref 0 in
  String.iter
    (fun c ->
      if c = '\t' then w := !w + tabstop - (!w mod tabstop)
      else if c = '\n' || c = '\r' then ()
      else w := !w + 1)
    s ;
  !w

let input_indent_col ~tabstop line =
  let n = String.length line in
  let i = ref 0 in
  while !i < n && (line.[!i] = ' ' || line.[!i] = '\t') do incr i done ;
  visual_width ~tabstop (String.sub line 0 !i)


let indent_string ~indent ~use_tabs col =
  if col <= 0 then ""
  else if not use_tabs then String.make col ' '
  else begin
    let tabs = col / indent in
    let spaces = col mod indent in
    String.make tabs '\t' ^ String.make spaces ' '
  end

let has_percent_outside_string s =
  let in_str = ref false in
  let found = ref false in
  String.iter
    (fun c ->
      if !in_str then (if c = '"' then in_str := false)
      else if c = '"' then in_str := true
      else if c = '%' then found := true)
    s ;
  !found

let has_block_mark_outside_string s =
  let in_str = ref false in
  let n = String.length s in
  let found = ref false in
  let i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if !in_str then begin
      if c = '"' then in_str := false ; incr i
    end else if c = '"' then begin in_str := true ; incr i end
    else if c = '/' && !i + 1 < n && s.[!i + 1] = '*' then begin
      found := true ; i := !i + 2
    end else if c = '*' && !i + 1 < n && s.[!i + 1] = '/' then begin
      found := true ; i := !i + 2
    end else incr i
  done ;
  !found

(* Breakable spaces: ' ' or '\t' outside "..." strings. *)
let ends_complete trimmed =
  if trimmed = "" then true
  else if has_percent_outside_string trimmed then true
  else if has_block_mark_outside_string trimmed then true
  else if String.contains trimmed '"' then true
  else begin
    let m = String.length trimmed in
    if m >= 2 && String.sub trimmed (m - 2) 2 = "=>" then true
    else trimmed.[m - 1] = '.'
  end

let breakable s =
  let n = String.length s in
  let ok = Array.make n false in
  let in_str = ref false in
  for i = 0 to n - 1 do
    let c = s.[i] in
    if !in_str then (if c = '"' then in_str := false)
    else if c = '"' then in_str := true
    else if c = ' ' || c = '\t' then ok.(i) <- true
  done ;
  ok

(* Preferred break points: after a command terminator first, then
   after an operator or opening bracket, then anywhere. A '.' right
   before an outside-string space always ends a command (qualified
   dots are never followed by a space). *)
let is_op_break_char c =
  match c with
  | '>' | '/' | '\\' | ',' | ';' | '=' | '|' | ':' | '(' | '[' ->
      true
  | _ -> false

(* Split a tactic line into pieces fitting [width]. The first piece
   goes at [first_col]; each following piece goes at [normal_col]
   when the previous piece ends a command, else one level deeper.
   Returns the (indent, text) pieces in order. *)
let wrap_tactic ~tabstop ~indent ~width ~normal_col ~first_col content =
  let width_of indent_s s = visual_width ~tabstop (indent_s ^ s) in
  let indent_s col =
    indent_string ~indent:tabstop ~use_tabs:false col
  in
  let rec loop cur_col rest acc =
    let cur_s = indent_s cur_col in
    if width_of cur_s rest <= width then
      List.rev ((cur_col, rest) :: acc)
    else begin
      let ok = breakable rest in
      let m = String.length rest in
      let best_dot = ref (-1) in
      let best_op = ref (-1) in
      let best_any = ref (-1) in
      for i = 0 to m - 1 do
        if ok.(i) then begin
          let prefix = String.sub rest 0 i in
          if width_of cur_s prefix <= width then begin
            best_any := i ;
            if i > 0 && rest.[i - 1] = '.' then best_dot := i
            else if i > 0 && is_op_break_char rest.[i - 1] then
              best_op := i
          end
        end
      done ;
      let pick =
        if !best_dot >= 0 then !best_dot
        else if !best_op >= 0 then !best_op
        else !best_any
      in
      if pick < 0 then begin
        (* No fitting break: break at the first space to make
           progress, or give up when there is no space. *)
        let first_sp = ref (-1) in
        let i = ref 0 in
        while !i < m && !first_sp = -1 do
          if ok.(!i) then first_sp := !i ; incr i
        done ;
        if !first_sp = -1 then List.rev ((cur_col, rest) :: acc)
        else begin
          let prefix = String.sub rest 0 !first_sp in
          let next = ref (!first_sp + 1) in
          while !next < m &&
                (rest.[!next] = ' ' || rest.[!next] = '\t') do
            incr next
          done ;
          let suffix = String.sub rest !next (m - !next) in
          if suffix = "" then List.rev ((cur_col, prefix) :: acc)
          else begin
            let next_col =
              if ends_complete prefix then normal_col
              else normal_col + indent
            in
            loop next_col suffix ((cur_col, prefix) :: acc)
          end
        end
      end else begin
        let prefix = String.sub rest 0 pick in
        let next = ref (pick + 1) in
        while !next < m &&
              (rest.[!next] = ' ' || rest.[!next] = '\t') do
          incr next
        done ;
        let suffix = String.sub rest !next (m - !next) in
        if suffix = "" then List.rev ((cur_col, prefix) :: acc)
        else begin
          let next_col =
            if ends_complete prefix then normal_col
            else normal_col + indent
          in
          loop next_col suffix ((cur_col, prefix) :: acc)
        end
      end
    end
  in
  if content = "" then [ (first_col, "") ]
  else loop first_col content []


let format_text ~indent ~width ~use_tabs text =
  if text = "" then ""
  else begin
    let raw_lines = split_lines text in
    (* Drop the artificial trailing element from a final newline. *)
    let ends_nl =
      String.length text > 0 && text.[String.length text - 1] = '\n'
    in
    let lines =
      if ends_nl then begin
        match List.rev raw_lines with
        | "" :: rest_rev -> List.rev rest_rev
        | _ -> raw_lines
      end else raw_lines
    in
    let nlines = List.length lines in
  let arr = Array.of_list lines in
  let offs = line_offsets lines in
  let total = String.length text in
  let is_code =
    if total = 0 then [||] else compute_is_code text
  in
  let code_at off =
    off >= 0 && off < Array.length is_code && is_code.(off)
  in
  (* Code-level ":=" and ";" on one physical line: whether ":="
     occurs, whether ";" occurs, and whether the last ":=" comes
     after the last ";". Only code positions count, so strings
     and comments never match. *)
  let assign_semi_scan line base =
    let n = String.length line in
    let last_assign = ref (-1) in
    let last_semi = ref (-1) in
    let i = ref 0 in
    while !i < n do
      let o = base + !i in
      if line.[!i] = ':' && !i + 1 < n && line.[!i + 1] = '='
         && code_at o && code_at (o + 1) then begin
        last_assign := !i ; i := !i + 2
      end else begin
        if line.[!i] = ';' && code_at o then last_semi := !i ;
        incr i
      end
    done ;
    (!last_assign >= 0, !last_semi >= 0,
     !last_assign > !last_semi)
  in
  (* Per-line: top command, and whether BOL is inside block/string. *)
  let top_at = Array.make nlines None in
  let bol_inside = Array.make nlines false in
  (* Recompute block/string state at each BOL by scanning. *)
  let depth = ref 0 in
  let in_str = ref false in
  let in_line = ref false in
  let off = ref 0 in
  for i = 0 to nlines - 1 do
    bol_inside.(i) <- (!depth > 0 || !in_str) ;
    let line = arr.(i) in
    let m = String.length line in
    let j = ref 0 in
    while !j < m do
      let o = !off + !j in
      let c = line.[!j] in
      let next =
        if !j + 1 < m then Some line.[!j + 1]
        else if i + 1 < nlines then Some '\n'
        else None
      in
      if !in_line then begin j := m end
      else if !in_str then begin
        if c = '"' then in_str := false ; incr j
      end else if !depth > 0 then begin
        if c = '/' && next = Some '*' then begin
          incr depth ; j := !j + 2
        end else if c = '*' && next = Some '/' then begin
          decr depth ; j := !j + 2
        end else incr j
      end else begin
        if c = '"' then begin in_str := true ; incr j end
        else if c = '/' && next = Some '*' then begin
          depth := 1 ; j := !j + 2
        end else if c = '%' then begin in_line := true ; j := m end
        else incr j
      end ;
      ignore o
    done ;
    (* End of line closes a % comment; block/strings persist. *)
    in_line := false ;
    off := !off + m + 1 ;
    (* Top command only when BOL is code. *)
    if not bol_inside.(i) then begin
      match match_top line with
      | Some (kw, start) ->
          if code_at (offs.(i) + start) then top_at.(i) <- Some kw
      | None -> ()
    end
  done ;
  (* Module depth before each line. *)
  let mod_depth = Array.make nlines 0 in
  let d = ref 0 in
  for i = 0 to nlines - 1 do
    mod_depth.(i) <- !d ;
    (match top_at.(i) with
    | Some "Module" -> incr d
    | Some "End" -> d := max 0 (!d - 1)
    | _ -> ())
  done ;
  let base_of i = mod_depth.(i) * indent in
  (* Last top command before each line, with header end. *)
  let last_top_kind = Array.make nlines None in
  let last_top_col = Array.make nlines 0 in
  let last_top_head_end = Array.make nlines None in
  let last_idx = ref (-1) in
  for i = 0 to nlines - 1 do
    (match !last_idx with
    | -1 -> ()
    | j ->
        let kind = match top_at.(j) with Some k -> k | None -> "" in
        let top_off = offs.(j) in
        let kstart =
          match match_top arr.(j) with
          | Some (_, s) -> top_off + s
          | None -> top_off
        in
        let head_end = find_header_end text is_code kstart offs.(i) in
        last_top_kind.(i) <- Some kind ;
        last_top_col.(i) <- base_of j ;
        last_top_head_end.(i) <- head_end) ;
    (match top_at.(i) with
    | Some _ -> last_idx := i
    | None -> ())
  done ;
  (* For each Theorem/Axiom header, does its proof use bullets? *)
  let proof_has_bullets = Hashtbl.create 17 in
  let next_top_from i =
    let j = ref (i + 1) in
    while !j < nlines && top_at.(!j) = None do incr j done ;
    !j
  in
  for i = 0 to nlines - 1 do
    match top_at.(i) with
    | Some (("Theorem" | "Axiom") as _kind) ->
        let top_off = offs.(i) in
        let kstart =
          match match_top arr.(i) with
          | Some (_, s) -> top_off + s
          | None -> top_off
        in
        let file_end =
          if total = 0 then 0
          else total
        in
        let head_end =
          find_header_end text is_code kstart file_end
        in
        let has =
          ref false
        in
        if head_end <> None then begin
          let stop = next_top_from i in
          let k = ref (i + 1) in
          while !k < stop && not !has do
            if not bol_inside.(!k) then begin
              match match_bullet arr.(!k) with
              | Some (_, bstart) ->
                  if code_at (offs.(!k) + bstart) then has := true
              | None -> ()
            end ;
            incr k
          done
        end ;
        Hashtbl.replace proof_has_bullets i !has
    | _ -> ()
  done ;
  (* Which theorem does each proof line belong to? *)
  let owner_theorem = Array.make nlines (-1) in
  let cur_owner = ref (-1) in
  let cur_is_thm = ref false in
  for i = 0 to nlines - 1 do
    (match top_at.(i) with
    | Some ("Theorem" | "Axiom") ->
        cur_owner := i ; cur_is_thm := true
    | Some _ -> cur_owner := (-1) ; cur_is_thm := false
    | None -> ()) ;
    if !cur_is_thm then begin
      match last_top_kind.(i) with
      | Some ("Theorem" | "Axiom") ->
          (match last_top_head_end.(i) with
          | Some _ -> owner_theorem.(i) <- !cur_owner
          | None -> ())
      | _ -> ()
    end
  done ;
  let bullet_of owner =
    if owner < 0 then false
    else
      match Hashtbl.find_opt proof_has_bullets owner with
      | Some b -> b
      | None -> false
  in
  (* Forward formatting with an output-based bullet stack. *)
  let out = Buffer.create (max 16 total) in
  let stack : (string * int * int) list ref = ref [] in
  let stack_owner = ref (-1) in
  (* Clause tracking inside Define/CoDefine headers: whether the
     current clause is open (its body may follow), the input
     indent of its head line, and the extra shift aligning the
     first body line one level deeper than the head. *)
  let clause_open = ref false in
  let clause_head_col = ref 0 in
  let clause_body_dx : int option ref = ref None in
  let prev_complete = ref true in
  let reset_stack_for owner =
    if owner <> !stack_owner then begin
      stack := [] ; stack_owner := owner ; prev_complete := true
    end
  in
  let emit_line col content =
    let pre = indent_string ~indent ~use_tabs col in
    Buffer.add_string out pre ;
    Buffer.add_string out content ;
    Buffer.add_char out '\n'
  in
  for i = 0 to nlines - 1 do
    let line = arr.(i) in
    let stripped_ws = strip_trailing line in
    let is_blank = is_blank_line stripped_ws in
    if is_blank then Buffer.add_char out '\n'
    else if bol_inside.(i) then begin
      (* Inside /* */ or a multi-line string: keep, no reflow. *)
      Buffer.add_string out stripped_ws ;
      Buffer.add_char out '\n'
    end else begin
      let trimmed = trim_leading_ws stripped_ws in
      let is_pct = trimmed <> "" && trimmed.[0] = '%' in
      if is_pct then begin
        Buffer.add_string out stripped_ws ;
        Buffer.add_char out '\n'
      end else begin
        match top_at.(i) with
        | Some kw ->
            let base = base_of i in
            let col =
              if kw = "End" then max 0 ((mod_depth.(i) - 1) * indent)
              else base
            in
            reset_stack_for (-1) ;
            clause_open := false ;
            clause_body_dx := None ;
            emit_line col trimmed
        | None -> begin
            match last_top_kind.(i) with
            | None -> emit_line (base_of i) trimmed
            | Some kind ->
                let base = base_of i in
                let top_col = last_top_col.(i) in
                (match last_top_head_end.(i) with
                | None ->
                    (* Inside a declaration header: shift the
                       continuation block as a whole, preserving
                       relative indentation. The shift aligns the
                       block's first code line; every other line
                       moves by the same amount. *)
                    if is_lone_dot trimmed then begin
                      (* A lone "." closes the command: align it
                         with the enclosing command, like ";". *)
                      emit_line top_col trimmed ;
                      clause_open := false ;
                      clause_body_dx := None
                    end else begin
                    let top_idx =
                      let j = ref (i - 1) in
                      while !j >= 0 && top_at.(!j) = None do
                        decr j
                      done ;
                      !j
                    in
                    let ref_col =
                      (* Pinned lines (";" clauses and lone "."
                         terminators, emitted at top_col whatever
                         the shift) do not set the shift. *)
                      let j = ref (top_idx + 1) in
                      let col = ref None in
                      while !j < nlines && !col = None do
                        let l = arr.(!j) in
                        let t =
                          trim_leading_ws (strip_trailing l)
                        in
                        if (not (is_blank_line l)) &&
                           not bol_inside.(!j) &&
                           t <> "" && t.[0] <> '%' &&
                           t.[0] <> ';' && not (is_lone_dot t)
                        then
                          col :=
                            Some
                              (input_indent_col ~tabstop:indent l) ;
                        incr j
                      done ;
                      !col
                    in
                    let delta =
                      match ref_col with
                      | None -> 0
                      | Some rc ->
                          let target =
                            if rc > top_col then rc
                            else top_col + indent
                          in
                          target - rc
                    in
                    let in_col =
                      input_indent_col ~tabstop:indent line
                    in
                    if kind = "Define" || kind = "CoDefine" then begin
                      let (has_assign, has_semi, assign_last) =
                        assign_semi_scan line offs.(i)
                      in
                      let semi_led =
                        trimmed <> "" && trimmed.[0] = ';'
                      in
                      if semi_led then begin
                        (* A ";" starts a new clause aligned with the
                           enclosing command, as in the house style
                           (`; clause` under `Define` at column 0). *)
                        emit_line top_col trimmed ;
                        if has_assign then begin
                          clause_head_col := in_col ;
                          clause_body_dx := None ;
                          clause_open := assign_last
                        end else begin
                          clause_open := false ;
                          clause_body_dx := None
                        end
                      end else if has_assign then begin
                        (* Clause head: plain block shift; the body
                           that may follow sits one level deeper. *)
                        emit_line (max 0 (in_col + delta)) trimmed ;
                        clause_head_col := in_col ;
                        clause_body_dx := None ;
                        clause_open := assign_last
                      end else if !clause_open then begin
                        let dx =
                          match !clause_body_dx with
                          | Some d -> d
                          | None ->
                              let e =
                                (!clause_head_col + indent) - in_col
                              in
                              clause_body_dx := Some e ; e
                        in
                        emit_line
                          (max 0 (in_col + delta + dx)) trimmed
                      end else
                        emit_line (max 0 (in_col + delta)) trimmed ;
                      (* A ";" with no later ":=" closes the clause;
                         anything else inherits the open state. *)
                      if not assign_last then begin
                        if has_semi then begin
                          clause_open := false ;
                          clause_body_dx := None
                        end
                      end
                    end else
                      emit_line (max 0 (in_col + delta)) trimmed
                    end
                | Some _head_end ->
                    if kind = "Theorem" || kind = "Axiom" then begin
                      let owner =
                        if owner_theorem.(i) >= 0 then owner_theorem.(i)
                        else begin
                          (* Fall back: nearest preceding Theorem/Axiom. *)
                          let j = ref (i - 1) in
                          while !j >= 0 &&
                                (match top_at.(!j) with
                                | Some ("Theorem" | "Axiom") -> false
                                | Some _ -> true
                                | None -> true)
                          do decr j done ;
                          !j
                        end
                      in
                      if not (bullet_of owner) then begin
                        (* Bulletless proof: keep input spacing. *)
                        reset_stack_for owner ;
                        Buffer.add_string out stripped_ws ;
                        Buffer.add_char out '\n'
                      end else begin
                        reset_stack_for owner ;
                        (match match_bullet line with
                        | Some (tok, bstart)
                          when code_at (offs.(i) + bstart) ->
                            let existing =
                              List.find_opt
                                (fun (t, _, _) -> t = tok) !stack
                            in
                            let col =
                              match existing with
                              | Some (_, bcol, _) ->
                                  while !stack <> [] &&
                                        (let (t, _, _) =
                                           List.hd !stack
                                         in
                                         t <> tok)
                                  do stack := List.tl !stack done ;
                                  bcol
                              | None ->
                                  (match !stack with
                                  | [] -> base
                                  | (_, _, ccol) :: _ -> ccol)
                            in
                            let ccol =
                              col + String.length tok + 1
                            in
                            (match existing with
                            | Some _ -> ()
                            | None ->
                                stack := (tok, col, ccol) :: !stack) ;
                            let pieces =
                              if has_percent_outside_string trimmed ||
                                 has_block_mark_outside_string trimmed
                              then [ (col, trimmed) ]
                              else
                                wrap_tactic ~tabstop:indent
                                  ~indent ~width ~normal_col:ccol
                                  ~first_col:col trimmed
                            in
                            List.iter
                              (fun (c, t) -> emit_line c t) pieces ;
                            let last =
                              match List.rev pieces with
                              | (_, t) :: _ -> t
                              | [] -> trimmed
                            in
                            prev_complete :=
                              trimmed = tok || ends_complete last
                        | _ ->
                            let normal =
                              match !stack with
                              | [] -> base
                              | (_, _, ccol) :: _ -> ccol
                            in
                            let col =
                              if !prev_complete then normal
                              else normal + indent
                            in
                            let pieces =
                              if has_percent_outside_string trimmed ||
                                 has_block_mark_outside_string trimmed
                              then [ (col, trimmed) ]
                              else
                                wrap_tactic ~tabstop:indent
                                  ~indent ~width ~normal_col:normal
                                  ~first_col:col trimmed
                            in
                            List.iter
                              (fun (c, t) -> emit_line c t) pieces ;
                            let last =
                              match List.rev pieces with
                              | (_, t) :: _ -> t
                              | [] -> trimmed
                            in
                            prev_complete := ends_complete last)
                      end
                    end else emit_line base trimmed)
          end
      end
    end
  done ;
  Buffer.contents out
  end

let split_diff_flags s =
  let n = String.length s in
  let acc = ref [] in
  let i = ref 0 in
  while !i < n do
    while !i < n && (s.[!i] = ' ' || s.[!i] = '\t') do incr i done ;
    let j = ref !i in
    while !j < n && s.[!j] <> ' ' && s.[!j] <> '\t' do incr j done ;
    if !j > !i then acc := String.sub s !i (!j - !i) :: !acc ;
    i := !j
  done ;
  List.rev !acc

let flags_have_label flags =
  List.exists
    (fun f ->
      let needle = "label" in
      let m = String.length f and k = String.length needle in
      let found = ref false in
      let i = ref 0 in
      while !i + k <= m do
        if String.sub f !i k = needle then found := true ;
        incr i
      done ;
      !found)
    flags

let run_diff ~flags ~label_a ~label_b ~content_a ~content_b =
  let tmp_a = Filename.temp_file "abella_fmt" ".orig" in
  let tmp_b = Filename.temp_file "abella_fmt" ".formatted" in
  Fun.protect
    ~finally:(fun () ->
      (try Sys.remove tmp_a with _ -> ()) ;
      (try Sys.remove tmp_b with _ -> ()))
    begin fun () ->
      let oc = open_out_bin tmp_a in
      Fun.protect ~finally:(fun () -> close_out oc) begin fun () ->
        output_string oc content_a
      end ;
      let oc = open_out_bin tmp_b in
      Fun.protect ~finally:(fun () -> close_out oc) begin fun () ->
        output_string oc content_b
      end ;
      let args =
        (if flags_have_label flags then []
         else [ "--label=" ^ label_a ; "--label=" ^ label_b ]) @
        [ tmp_a ; tmp_b ]
      in
      let argv = Array.of_list ("diff" :: flags @ args) in
      let pid =
        Unix.create_process "diff" argv Unix.stdin Unix.stdout
          Unix.stderr
      in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED n -> n
      | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 2
    end

let read_file path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch) begin fun () ->
    really_input_string ch (in_channel_length ch)
  end

let read_stdin () =
  let buf = Buffer.create 4096 in
  (try
    while true do
      let chunk = Bytes.create 4096 in
      let n = Unix.read Unix.stdin chunk 0 4096 in
      if n = 0 then raise Exit ;
      Buffer.add_subbytes buf chunk 0 n
    done
  with Exit -> ()) ;
  Buffer.contents buf

let write_file path content =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) begin fun () ->
    output_string ch content
  end

let format_one ~indent ~width ~use_tabs content =
  format_text ~indent ~width ~use_tabs content

let main indent width use_tabs write check diff files =
  if indent <= 0 then begin
    Printf.eprintf "abella_fmt: --indentation must be positive\n%!" ;
    exit 2
  end ;
  if width <= 0 then begin
    Printf.eprintf "abella_fmt: --column-width must be positive\n%!" ;
    exit 2
  end ;
  let modes =
    (if write then 1 else 0) + (if check then 1 else 0) +
    (if diff <> None then 1 else 0)
  in
  if modes > 1 then begin
    Printf.eprintf
      "abella_fmt: --write, --check and --diff are exclusive\n%!" ;
    exit 2
  end ;
  (* Cmdliner takes a space-separated token as the optional value, so
     `--diff file` arrives as diff=Some "file" with no files.  Diff
     flags always start with '-', so anything else must be a file. *)
  let diff, files =
    match diff with
    | Some s when s <> "" && s.[0] <> '-' -> (Some "", s :: files)
    | _ -> (diff, files)
  in
  if files = [] then begin
    if write then begin
      Printf.eprintf "abella_fmt: --write needs a file argument\n%!" ;
      exit 2
    end ;
    let input = read_stdin () in
    let output = format_one ~indent ~width ~use_tabs input in
    (match diff with
    | Some flags_str ->
        if output = input then exit 0
        else begin
          let flags = split_diff_flags flags_str in
          let code =
            try
              run_diff ~flags ~label_a:"stdin"
                ~label_b:"stdin (formatted)" ~content_a:input
                ~content_b:output
            with
            | Unix.Unix_error (e, fn, arg) ->
                Printf.eprintf "abella_fmt: %s(%s): %s\n%!" fn arg
                  (Unix.error_message e) ;
                2
            | e ->
                Printf.eprintf "abella_fmt: %s\n%!"
                  (Printexc.to_string e) ;
                2
          in
          exit (if code = 0 then 0 else if code = 1 then 1 else 2)
        end
    | None ->
        if check then begin
          if output <> input then exit 1 else exit 0
        end else begin
          output_string stdout output ;
          flush stdout ;
          exit 0
        end)
  end else begin
    let differ = ref [] in
    let failed = ref false in
    List.iter
      (fun path ->
        (try
          let input = read_file path in
          let output = format_one ~indent ~width ~use_tabs input in
          (match diff with
          | Some flags_str ->
              if output <> input then begin
                let flags = split_diff_flags flags_str in
                let code =
                  try
                    run_diff ~flags ~label_a:path
                      ~label_b:(path ^ " (formatted)")
                      ~content_a:input ~content_b:output
                  with
                  | Unix.Unix_error (e, fn, arg) ->
                      Printf.eprintf "abella_fmt: %s(%s): %s\n%!" fn
                        arg (Unix.error_message e) ;
                      2
                  | e ->
                      Printf.eprintf "abella_fmt: %s: %s\n%!" path
                        (Printexc.to_string e) ;
                      2
                in
                if code = 1 then differ := path :: !differ
                else if code <> 0 then failed := true
              end
          | None ->
              if check then begin
                if output <> input then differ := path :: !differ
              end else if write then begin
                if output <> input then write_file path output
              end else output_string stdout output)
        with
        | Sys_error msg ->
            Printf.eprintf "abella_fmt: %s\n%!" msg ;
            failed := true
        | e ->
            Printf.eprintf "abella_fmt: %s: %s\n%!" path
              (Printexc.to_string e) ;
            failed := true))
      files ;
    if !failed then exit 2 ;
    (match diff with
    | Some _ -> if !differ <> [] then exit 1 else exit 0
    | None ->
        if check then begin
          if !differ <> [] then begin
            List.iter
              (fun p ->
                Printf.eprintf "abella_fmt: %s would differ\n%!" p)
              (List.rev !differ) ;
            exit 1
          end else exit 0
        end else exit 0)
  end

let () =
  let open Cmdliner in
  let indent =
    let doc = "Indentation width in columns." in
    Arg.(value @@ opt int 2 @@ info ["indentation"] ~doc ~docv:"NUM")
  in
  let width =
    let doc = "Target line width for wrapping tactic commands." in
    Arg.(value @@ opt int 80 @@
         info ["column-width"] ~doc ~docv:"NUM")
  in
  let use_tabs =
    let doc = "Indent with tabs instead of spaces." in
    Arg.(value @@ flag @@ info ["tabs"] ~doc)
  in
  let write =
    let doc = "Rewrite input files in place." in
    Arg.(value @@ flag @@ info ["w" ; "write"] ~doc)
  in
  let check =
    let doc = "Check formatting without writing; \
               exit 1 when a file would differ." in
    Arg.(value @@ flag @@ info ["check"] ~doc)
  in
  let diff =
    let doc = "Show a diff of the original and formatted output \
               instead of printing formatted output. Optional $(docv) \
               are extra flags passed to diff (use $(b,--diff=FLAGS)); \
               e.g. $(b,--diff=-u)." in
    Arg.(value @@ opt (some string) None ~vopt:(Some "") @@
         info ["diff"] ~doc ~docv:"FLAGS")
  in
  let files =
    let doc = "Abella .thm or .thmod files. With no files, \
               read standard input." in
    Arg.(value @@ pos_all string [] @@ info [] ~docv:"FILE" ~doc)
  in
  let cmd =
    let doc = "Reformat Abella proof files." in
    let man = [
      `S Manpage.s_description ;
      `P "Reindent Abella $(b,.thm) and $(b,.thmod) files with the \
          bullet-driven rules from $(b,abella.el). Tactic commands \
          in bulleted proofs are re-indented and wrapped to fit the \
          column width; multi-line declarations keep their relative \
          indentation and are only shifted as a block. Proofs without \
          bullets keep their input indentation; comments are never \
          reflowed." ;
      `S Manpage.s_examples ;
      `Blocks [
        `P "Format standard input to standard output" ;
        `Pre "  \\$ $(tname) < foo.thm" ;
        `P "Rewrite files in place" ;
        `Pre "  \\$ $(tname) --write foo.thm bar.thmod" ;
        `P "Check formatting" ;
        `Pre "  \\$ $(tname) --check foo.thm" ;
        `P "Show a unified diff" ;
        `Pre "  \\$ $(tname) --diff=-u foo.thm" ;
      ] ;
      `S Manpage.s_see_also ;
      `P "$(b,abella)(1)" ;
      `S Manpage.s_bugs ;
      `P "File bug reports at \
          <$(b,https://github.com/abella-prover/abella/issues)>" ;
    ] in
    let info = Cmd.info "abella_fmt" ~doc ~man in
    Cmd.v info Term.(const main $ indent $ width $ use_tabs $ write $
                     check $ diff $ files)
  in
  exit (Cmd.eval cmd)
