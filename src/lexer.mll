(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

{
  open Parser

  (* The single source of truth for the reserved words.  The generated
     syntax-highlighting tables for abella_doc and Abella Web are derived
     from this list. *)
  let keywords = [
    "Axiom",         AXIOM ;
    "Close",         CLOSE ;
    "CoDefine",      CODEFINE ;
    "Define",        DEFINE ;
    "End",           REND ;
    "Import",        IMPORT ;
    "Inductive",     INDUCTIVE ;
    "Kind",          KKIND ;
    "Module",        RMODULE ;
    "Query",         QUERY ;
    "Quit",          QUIT ;
    "Set",           SET ;
    "Show",          SHOW ;
    "Specification", SPECIFICATION ;
    "Split",         SSPLIT ;
    "Suspend",       SUSPEND ;
    "Theorem",       THEOREM ;
    "Type",          TTYPE ;
    "abbrev",        ABBREV ;
    "abort",         ABORT ;
    "accum_sig",     ACCUMSIG ;
    "accumulate",    ACCUM ;
    "all",           ALL ;
    "apply",         APPLY ;
    "as",            AS ;
    "assert",        ASSERT ;
    "backchain",     BACKCHAIN ;
    "by",            BY ;
    "case",          CASE ;
    "clear",         CLEAR ;
    "coinduction",   COIND ;
    "compute",       COMPUTE ;
    "cut",           CUT ;
    "end",           END ;
    "exists",        EXISTS ;
    "false",         FALSE ;
    "forall",        FORALL ;
    "from",          FROM ;
    "induction",     IND ;
    "inst",          INST ;
    "intros",        INTROS ;
    "itype",         ITYPE ;
    "keep",          KEEP ;
    "kind",          KIND ;
    "left",          LEFT ;
    "module",        MODULE ;
    "monotone",      MONOTONE ;
    "nabla",         NABLA ;
    "on",            ON ;
    "permute",       PERMUTE ;
    "rename",        RENAME ;
    "repeat",        REPEAT ;
    "rewrite",       REWRITE ;
    "right",         RIGHT ;
    "fchain",        SATURATE ;
    "search",        SEARCH ;
    "sig",           SIG ;
    "skip",          SKIP ;
    "split",         SPLIT ;
    "split*",        SPLITSTAR ;
    "to",            TO ;
    "true",          TRUE ;
    "try",           TRY ;
    "type",          TYPE ;
    "unabbrev",      UNABBREV ;
    "undo",          UNDO ;
    "unfold",        UNFOLD ;
    "with",          WITH ;
    "witness",       WITNESS ;
  ] ;;

  let keyword_table : (string, token) Hashtbl.t = Hashtbl.create 89 ;;
  let () =
    List.iter (fun (k, t) -> Hashtbl.add keyword_table k t) keywords ;;

  let comment_level = ref 0
  let comment_start_pos = ref Lexing.dummy_pos
}

let number = ['0'-'9'] +

(* Initial characters for variables *)
let ichar = ['A'-'Z' 'a'-'z' '=' '`' '\'' '?' '$']

(* Characters allowed only in the body of variables. *)
let bchar = ['0'-'9' '_' '-' '/' '*' '@' '+' '#' '!' '~']

let name = ichar (ichar|bchar)*
let qualid = name ('.' name)+
let blank = ' ' | '\t' | '\r'

rule token = parse
| "/*"               { if !comment_level = 0 then
                         comment_start_pos := lexbuf.Lexing.lex_start_p ;
                       incr comment_level;
                       comment lexbuf }
| "%:" (name as s) ":" [^'\n']* '\n'
                     { Lexing.new_line lexbuf; CLAUSENAME s }
| '%' [^'\n']* '\n'? { Lexing.new_line lexbuf; token lexbuf }

| blank              { token lexbuf }
| '\n'               { Lexing.new_line lexbuf; token lexbuf }

| '"' ([^ '"']* as s) '"'
                     { QSTRING s }

| "#back"            { BACK }
| "#reset"           { RESET }

| "=>"               { IMP }
| "<="               { IF }
| "||"               { OROR }
| "&"                { AMP }
| ":-"               { CLAUSEEQ }
| ":="               { DEFEQ }
| ","                { COMMA }
| "."                { DOT }
| ";"                { SEMICOLON }
| "\\"               { BSLASH }
| "("                { LPAREN }
| ")"                { RPAREN }
| "|-"               { TURN }
| "::"               { CONS }
| "="                { EQ }

| "^"                { CARET }

| ":"                { COLON }
| "->"               { RARROW }
| "<-"               { LARROW }
| '-' + as b         { BULLET b }
| "**" '*' * as b    { STARS b }
| "*"                { STAR }
| "@"                { AT }
| "#"                { HASH }
| "++" '+' * as b    { PLUSES b }
| "+"                { PLUS }
| "\\/"              { OR }
| "/\\"              { AND }
| "{"                { LBRACE }
| "}"                { RBRACE }
| "["                { LBRACK }
| "]"                { RBRACK }
| "!"                { BANG }
| "|"                { BAR }

| "_"                { UNDERSCORE }
| number as n        { NUM begin
                         try int_of_string n with Failure _ ->
                           Extensions.failwithf
                             "Integer literal out of range: %s" n
                       end }
| qualid as q        { QUALID (String.split_on_char '.' q) }
| name as id         { try Hashtbl.find keyword_table id
                       with Not_found -> STRINGID id }

| eof                { EOF }

| '\x04'             { EOF }   (* ctrl-D *)

| _                  {
    let open Lexing in
    let pos = lexeme_start_p lexbuf in
    let char = String.escaped (lexeme lexbuf) in
    match pos.pos_fname with
    | "" -> Extensions.failwithf "Illegal character '%s' in input" char
    | fname ->
        Extensions.failwithf "File %S, line %d, character %d: \
          illegal character '%s'"
          fname pos.pos_lnum (pos.pos_cnum - pos.pos_bol) char
  }

and comment = parse
| [^ '*' '/' '\n']+  { comment lexbuf }
| "/*"               { incr comment_level; comment lexbuf }
| "*/"               { decr comment_level ;
                       if !comment_level = 0 then
                         token lexbuf
                       else
                         comment lexbuf }
| "*"                { comment lexbuf }
| "/"                { comment lexbuf }
| "\n"               { Lexing.new_line lexbuf; comment lexbuf }
| eof                { print_endline
                         "Warning: comment not closed at end of file" ;
                       token lexbuf }
