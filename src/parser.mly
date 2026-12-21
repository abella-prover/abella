(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

%{

  open Extensions
  open Typing

  let error_report ?(pos=Parsing.symbol_start_pos ()) fmt =
    let open Lexing in
    let parse_fmt = "@.%s:@\nError: @[" ^^ fmt ^^ "@]@." in
    let pos_string =
      if pos == Lexing.dummy_pos then
        "Unknown position"
      else
        Printf.sprintf "File %S, line %d, character %d"
          pos.pos_fname pos.pos_lnum
          (pos.pos_cnum - pos.pos_bol + 1)
    in
    Output.msg_formatk
      (fun _ -> raise Types.Reported_parse_error)
      ~severity:Error parse_fmt pos_string

  let predefined ~pos id =
    UCon(pos, id, None)

  let binop ~pos id t1 t2 =
    UApp(pos, UApp(pos, predefined ~pos id, t1), t2)

  let nested_app head args =
    List.fold_left
      (fun h a -> UApp((fst (get_pos h), snd (get_pos a)), h, a))
      head args

  let rec iterated_app n f x =
    if n <= 0 then x else
      let bod = iterated_app (n - 1) f x in
      UApp((fst (get_pos f), snd (get_pos bod)), f, bod)

  let is_illegal_constant k = Term.is_nominal_name k

  let binding_cons (x, ty) tids =
    if List.mem_assoc x tids then
      error_report "Repeated bound variable %s" x
    else
      (x, ty) :: tids

  let check_legal_var vid pos =
    if is_illegal_constant vid then
      error_report ~pos
        "Invalid bound variable %S.@\nIdentifiers matching n[0-9]+ are reserved for nominal constants." vid

  (* A trailing `*` on a hypothesis hint marks it for repetition
     (`H*` repeats `H`); a separate `*` token (`H *`) means the same.
     Only the final hint's `*` repeats; others are ignored. *)
  let make_hyp_hint vid star pos =
    let n = String.length vid in
    if n > 0 && vid.[n - 1] = '*' then
      let base = String.sub vid 0 (n - 1) in
      if base = "" then
        error_report ~pos "Invalid hypothesis name %S." vid
      else begin
        check_legal_var base pos ;
        Types.Hint.Repeat base
      end
    else if star then begin
      check_legal_var vid pos ;
      Types.Hint.Repeat vid
    end else begin
      check_legal_var vid pos ;
      Types.Hint.User vid
    end

  let deloc_id { el = id ; pos = (pos, _) } =
    if is_illegal_constant id then
      error_report ~pos
        "Invalid bound variable %S.@\n\
         Identifiers matching n[0-9]+ are reserved for nominal constants."
        id ;
    id

  let deloc_id_ty (lid, ty) = (deloc_id lid, ty)

  let make_sig (sigid : string wpos) (sigpre : string wpos list) sigdecls =
    let badconsts = ref [] in
    let collect_bad_decl decl =
      match decl.el with
      | Types.SKind _ -> ()
      | Types.SType (ids, _) ->
         List.iter begin fun k ->
           if is_illegal_constant k.el then
             badconsts := k.el :: !badconsts
           end ids
    in
    List.iter collect_bad_decl sigdecls ;
    match List.rev !badconsts with
    | [] -> Types.Sig { name = sigid ;
                               accum_sig = sigpre ;
                               decls = sigdecls }
    | (_k :: _) as ks ->
      let ks = String.concat ", " ks in
      error_report "Invalid signature constants: %s@\n\
                    Identifiers matching n[0-9]+ are reserved for nominal constants." ks

  let id_to_aty id =
    if Term.is_capital_name id then
      Term.Tygenvar id
    else
      Term.atybase id

  let make_itype_tyvar pos id =
    if Term.is_capital_name id then
      "!" ^ id
    else
      error_report ~pos
        "Type variable after '!' must begin with a capital letter: %s" id

  let cmdline_arg_one a =
    match String.split_on_char '=' a with
    | [a ; b] -> begin
        match int_of_string_opt b with
        | Some n -> (a, Types.Int n)
        | None -> (a, Types.Str b)
      end
    | _ -> raise Types.Reported_parse_error

  let cmdline_arg_two a b =
    match String.split_on_char '=' a with
    | [a ; ""] -> (a, b)
    | _ -> raise Types.Reported_parse_error

  let qualid_to_string (q : Types.qualid) =
    String.concat "." q

  let is_module_name id =
    String.length id > 0 &&
    (match id.[0] with 'A'..'Z' -> true | _ -> false) &&
    String.for_all (function
        | 'A'..'Z' | 'a'..'z' | '0'..'9' | '_' -> true
        | _ -> false) id

  let check_module_name ~pos id =
    if not (is_module_name id) then
      error_report ~pos
        "Invalid module name %S.@\n\
         Module names must match [A-Z][A-Za-z0-9_]*." id

  let check_module_param ~pos id =
    if not (Term.is_tyvar_name id) then
      error_report ~pos
        "Invalid module parameter %S.@\n\
         Module parameters must be type variables." id

  let check_module_params params =
    match List.find_duplicate (List.map Term.tyvar_stem params) with
    | None -> ()
    | Some id -> error_report "Duplicate module parameter %s" id

  let make_module_import alias source tyargs withs =
    Types.{ alias = alias ;
            source = source ;
            tyargs = tyargs ;
            withs = withs }

%}

/* Logical keywords: connectives, quantifiers, truth values */
%token EXISTS FALSE FORALL NABLA TRUE

/* Proof tactics */
%token ABBREV ABORT APPLY ASSERT BACKCHAIN CASE CLEAR COIND COMPUTE CUT
%token IND INST INTROS LEFT MONOTONE PERMUTE RENAME REPEAT REWRITE RIGHT
%token SATURATE SEARCH SKIP SPLIT SPLITSTAR TRY UNABBREV UNDO UNFOLD WITNESS

/* Tactic arguments and connectors */
%token ALL AS BY FROM KEEP ON TO WITH

/* Top-level and interactive commands */
%token AXIOM BACK CLOSE CODEFINE DEFINE IMPORT INDUCTIVE QUERY QUIT RESET SET SHOW
%token SPECIFICATION SSPLIT SUSPEND THEOREM

/* Signature and module structure */
%token ACCUM ACCUMSIG END ITYPE KIND KKIND MODULE REND RMODULE SIG TTYPE TYPE

/* Symbols, operators, and punctuation */
%token AMP AND AT BANG BAR BSLASH CARET CLAUSEEQ COLON COMMA CONS DEFEQ
%token DOT EQ HASH IF IMP LARROW LBRACE LBRACK LPAREN OR OROR PLUS RARROW
%token RBRACE RBRACK RPAREN SEMICOLON STAR TURN UNDERSCORE

%token <int> NUM
%token <string> STRINGID QSTRING CLAUSENAME BULLET PLUSES STARS
%token <string list> QUALID
%token EOF

/* Lower */

%nonassoc COMMA
%right RARROW
%left OR
%left AND

%nonassoc BSLASH
%left IF
%right IMP
%left AMP

%right CONS

/* RPAREN level exists only to silence the benign overlap between
   term-level `( t )` and metaterm-level `( m )`: every term is also
   a metaterm via `term restriction` with empty restriction, so
   `( t )` shifts RPAREN (term parens) instead of reducing the empty
   restriction first; both parses build the same AST. */
%right RPAREN

/* Higher */


%start lpmod lpsig
%start top_command_start command_start any_command_start
%start sig_decl mod_clause search_witness depth_spec
%start one_term one_metaterm one_defs one_sig_body one_mod_body
%start cmdline_flags

%type <Typing.uterm> term
%type <Typing.umetaterm> metaterm
%type <Types.lpsig> lpsig
%type <Types.lpmod> lpmod
%type <Types.sig_decl> sig_decl
%type <Types.uclause Extensions.wpos> mod_clause
%type <Types.udef_clause list> defs
%type <Types.command Extensions.wpos> command_start
%type <Types.top_command Extensions.wpos> top_command_start
%type <Types.any_command Extensions.wpos> any_command_start
%type <Types.witness> search_witness
%type <(int * int option) list> depth_spec

%type <Typing.uterm> one_term
%type <Typing.umetaterm> one_metaterm
%type <Types.sig_decl list> one_sig_body
%type <Types.uclause Extensions.wpos list> one_mod_body
%type <Types.udef_clause list> one_defs
%type <(string * Types.set_value) list> cmdline_flags
%type <Types.qualid> qualid
%type <Types.ind_arg list> induction_args
%type <Types.ind_arg> induction_arg
%type <string> item_name
%type <Types.qualid Extensions.wpos> loc_qualid
%type <string Extensions.wpos> loc_item
%type <Types.module_source> module_source
%type <string list> module_params
%type <Term.ty list> module_tyargs
%type <(Types.qualid * Types.qualid) list> module_withs
%type <Types.qualid * Types.qualid> module_with

%%

any_command_start: com=located(any_command) { com }
command_start: com=located(command) { com }
top_command_start: com=located(top_command) { com }

hyp:
  | x=STRINGID
    { check_legal_var x $startpos ; x }
  | q=QUALID
    { qualid_to_string q }
  | UNDERSCORE
    { "_" }

loc_id:
  | x=located(id)
    { x }

qualid:
  | x=id
    { [x] }
  | q=QUALID
    { q }

item_name:
  | x=id
    { x }
  | q=QUALID
    { qualid_to_string q }

loc_qualid:
  | x=located(QUALID)
    { x }

loc_item:
  | x=located(item_name)
    { x }

id:
  | x=STRINGID    { x }
  | ABBREV        { "abbrev" }
  | ABORT         { "abort" }
  | ALL           { "all" }
  | APPLY         { "apply" }
  | AS            { "as" }
  | ASSERT        { "assert" }
  | BACKCHAIN     { "backchain" }
  | CASE          { "case" }
  | CLEAR         { "clear" }
  | COIND         { "coinduction" }
  | COMPUTE       { "compute" }
  | CUT           { "cut" }
  | FROM          { "from" }
  | IND           { "induction" }
  | INST          { "inst" }
  | INTROS        { "intros" }
  | KEEP          { "keep" }
  | KKIND         { "Kind" }
  | LEFT          { "left" }
  | MONOTONE      { "monotone" }
  | ON            { "on" }
  | PERMUTE       { "permute" }
  | RENAME        { "rename" }
  | REPEAT        { "repeat" }
  | REWRITE       { "rewrite" }
  | RIGHT         { "right" }
  | SATURATE      { "saturate" }
  | SEARCH        { "search" }
  | SKIP          { "skip" }
  | SPLIT         { "split" }
  | TO            { "to" }
  | TRY           { "try" }
  | UNABBREV      { "unabbrev" }
  | UNDO          { "undo" }
  | UNFOLD        { "unfold" }
  | WITH          { "with" }
  | WITNESS       { "witness" }

/* Kind */
base_knd:
  | TYPE
    { Term.KType }
  | ITYPE
    { Term.KItype }

knd:
  | b=base_knd
    { Term.Knd ([], b) }
  | b=base_knd; RARROW; k=knd
    { Term.knd_arrow b k }

/* Annotated ID */
aid:
  | x=loc_id
    { (x, None) }
  | x=loc_id; COLON; ty=ty
    { (x, Some ty) }

/* Parenthesized annotated ID */
paid:
  | x=loc_id
    { (x, None) }
  | LPAREN; x=loc_id; COLON; ty=ty; RPAREN
    { (x, Some ty) }
  | LPAREN; q=QUALID; COLON; ty=ty; RPAREN
    { ({ el = qualid_to_string q ; pos = $loc(q) }, Some ty) }
  | UNDERSCORE
    { ({ el = "_" ; pos = $loc($1) }, None) }
  | LPAREN; UNDERSCORE; COLON; ty=ty; RPAREN
    { ({ el = "_" ; pos = $loc($2) }, Some ty) }

contexted_term:
  | cx=context; TURN; gl=term
    { (cx, gl) }
  | gl=term
    { (predefined ~pos:$loc Reserved.nil, gl) }

focused_term:
  | cx=context; COMMA; LBRACK; foc=term; RBRACK; TURN; goal=term
    { (cx, foc, goal) }
  | LBRACK; foc=term; RBRACK; TURN; goal=term
    { (predefined ~pos:$loc Reserved.nil, foc, goal) }

context:
  | cx=context; COMMA; f=term
    { binop ~pos:$loc Reserved.cons f cx }
  | f=term
    { if has_capital_head f then f
      else binop ~pos:$loc Reserved.cons f (predefined ~pos:$loc Reserved.nil) }

term:
  | f=term; IMP; g=term
    { binop ~pos:$loc($2) Reserved.imp f g }
  | g=term; IF; f=term
    { binop ~pos:$loc($2) Reserved.imp f g }
  | f=term; AMP; g=term
    { binop ~pos:$loc($2) Reserved.amp f g }
  | x=term; CONS; l=term
    { binop ~pos:$loc($2) Reserved.cons x l }
  | v=aid; BSLASH; bod=term
    { let (id, ty) = v in
      let id = deloc_id id in
      ULam($loc(v), id, ty, bod) }
  | e=exp; es=exp_list
    { nested_app e es }
  | f=exp; CARET; n=NUM; x=exp
    { iterated_app n f x }
  | e=exp
    { e }

exp:
  | LPAREN; t=term; RPAREN
    { change_pos $loc t }
  | vty=paid
    { let (id, ty) = vty in
      UCon($loc, id.el, ty) }
  | q=QUALID
    { UCon($loc, qualid_to_string q, None) }

exp_list:
  | e=exp; es=exp_list
    { e :: es }
  | e=exp
    { [e] }
  | vty=aid; BSLASH; bod=term
    { let (id, ty) = vty in
      let id = deloc_id id in
      [ULam($loc, id, ty, bod)] }

lpsig:
  | SIG; head=loc_id; DOT;
    pre=flatten(list(ACCUMSIG; ms=id_list; DOT {ms}));
    body=list(located(sig_decl)); lpend
    { make_sig head pre body }

sig_decl:
  | KIND; tys=id_list; ki=located(knd); DOT
    { Types.SKind(tys, ki) }
  | TYPE; cs=id_list; ty=located(ty); DOT
    { Types.SType(cs, ty) }

lpmod:
  | MODULE; head=loc_id; DOT;
    pre=flatten(list(ACCUM; ms=id_list; DOT {ms}));
    cls=list(mod_clause); lpend
    { Types.Mod { name = head ;
                  accum = pre ;
                  clauses = cls } }

mod_clause:
  | cn=clause_name; cl=located(clause)
    { let (h, b) = cl.el in { el = (cn, h, b) ; pos = cl.pos } }

%inline lpend:
  | END | EOF { }

%inline
id_list:
   | xs=separated_nonempty_list(COMMA, loc_id)
     { xs }

pty:
  | a=id
    { Term.tybase (id_to_aty a) }
  | BANG; a=id
    { Term.tybase (Term.Tygenvar (make_itype_tyvar $startpos(a) a)) }
  | q=QUALID
    { Term.tybase (Term.atybase (qualid_to_string q)) }
  | LPAREN; a=ty; RPAREN
    {a}

aty:
  | a=id
    { id_to_aty a }
  | BANG; a=id
    { Term.Tygenvar (make_itype_tyvar $startpos(a) a) }
  | q=QUALID
    { Term.atybase (qualid_to_string q) }
  | a=aty; b=pty
    {
      let open Term in
      match a with
      | Tycons _ -> atyapp a b
      | Tygenvar _ ->
         error_report ~pos:$startpos
           "Type variable cannot be applied to arguments"
      | _ -> assert false
    }

ty:
  | a=aty
    { Typing.desugar_ty (Term.tybase a) }
  | a=ty; RARROW; b=ty
    { Term.tyarrow [a] b }
  | LPAREN; a=ty; RPAREN
    { a }

clause_name:
  | cn=CLAUSENAME
    { check_legal_var cn $startpos ;
      Some cn }
  |
    { None }

clause:
  | head=clause_head; DOT
    { (head, []) }
  | head=clause_head; CLAUSEEQ; body=clause_body; DOT
    { (head, body) }
  | head=clause_head; IF; body=clause_body; DOT
    { (head, body) }

clause_head:
  | LPAREN; head=clause_head; RPAREN
    { head }
  | f=paid; args=loption(exp_list)
    { let (id, ty) = f in
      nested_app (UCon($loc(f), id.el, ty)) args }

clause_body:
  | t=term; COMMA; bod=clause_body
    { t :: bod }
  | LPAREN; t=term; COMMA; bod=clause_body; RPAREN
    { t :: bod }
  | t=term
    { [t] }

defs:
  | ds=separated_nonempty_list(SEMICOLON, def)
    { ds }

def:
  | head=metaterm;
    { (head, UTrue) }
  | head=metaterm; DEFEQ; body=metaterm
    { (head, body) }

%inline
perm:
  | LPAREN; vs=nonempty_list(id); RPAREN
    { vs }

any_command:
  | cmd=pure_top_command
    { Types.ATopCommand(cmd) }
  | cmd=pure_command
    { Types.ACommand(cmd) }
  | cmd=common_command
    { Types.ACommon(cmd) }

command:
  | cmd=pure_command
    { cmd }
  | cmd=common_command
    { Types.Common(cmd) }

clearable:
  | clr=boption(STAR); h=hyp; ins=maybe_inst
    { if clr then Types.Remove(h, ins) else Types.Keep(h, ins) }

%inline
maybe_inst:
  | vs=loption(LBRACK; vs=separated_nonempty_list(COMMA, uty); RBRACK {vs})
    { vs }

uty:
  | a=ty
    { Some a }
  | UNDERSCORE
    { None }

%inline
aty_list:
  | tys=separated_nonempty_list(COMMA, aty)
    { List.map Typing.desugar_aty tys }

%inline
apply_args:
  | ts=nonempty_list(apply_arg)
    { ts }

apply_arg:
  | h=hyp; ins=maybe_inst
    { Types.Keep (h, ins) }
  | STAR; h=STRINGID; ins=maybe_inst
    { check_legal_var h $startpos(h) ;
      Types.Remove (h, ins) }

maybe_depth:
  | n=option(NUM) { n }

pure_command:
  | ht=hhint; IND; ON; args=induction_args; DOT
    { Types.Induction(args, ht) }
  | ht=hhint; COIND; DOT
    { Types.CoInduction(ht) }
  | hs=hspec; IMP
    { match hs with
      | [alt] -> Types.SubgoalSpec alt
      | _ ->
          error_report ~pos:$startpos(hs)
            "Subgoal naming hint (=>) cannot have multiple alternatives" }
  | t=tactic; DOT
    { t }
  | b=bullet
    { Types.Bullet b }
  | ABORT; DOT
    { Types.Abort }
  | UNDO; DOT
    { Types.Undo }

tactic:
  | t1=stage_tactic; SEMICOLON; t2=tactic
    { Types.Then(t1, t2) }
  | t=stage_tactic
    { t }

stage_tactic:
  | TRY; t=stage_tactic
    { Types.Try(t) }
  | REPEAT; n=option(NUM); t=stage_tactic
    { Types.Repeat(n, t) }
  | t=or_tactic
    { t }

or_tactic:
  | t1=prefix_tactic; OROR; t2=or_tactic
    { Types.Alt(t1, t2) }
  | t=prefix_tactic
    { t }

prefix_tactic:
  | LPAREN; t=tactic; RPAREN
    { t }
  | t=atomic_tactic
    { t }

atomic_tactic:
  | ht=hhint; APPLY; dep=maybe_depth; clr=clearable;
    args=loption(TO; args=apply_args {args});
    ws=loption(WITH; ws=withs {ws})
    { Types.Apply(dep, clr, args, ws, ht) }
  | ht=hhint; COMPUTE; dp=option(NUM); hs=nonempty_list(clearable)
    { Types.Compute (hs, dp, ht) }
  | ht=hhint; COMPUTE; dp=option(NUM); LPAREN; clr=boption(STAR); ALL; RPAREN
    { Types.ComputeAll (dp, ht, if clr then `CLEAR else `KEEP) }
  | BACKCHAIN; dep=maybe_depth; clr=clearable;
    ws=loption(WITH; ws=withs {ws})
    { Types.Backchain(dep, clr, ws) }
  | ht=hhint; CUT; LPAREN; f=term; RPAREN; FROM;
    fa=clearable; WITH; fb=clearable
    { Types.CutFrom(fa, fb, f, ht) }
  | ht=hhint; CUT; fa=clearable; WITH; fb=clearable
    { Types.Cut(fa, fb, ht) }
  | ht=hhint; CUT; f=clearable
    { Types.SearchCut(f, ht) }
  | ht=hhint; INST; clr=clearable; WITH; ws=withs
    { Types.Inst(clr, ws, ht) }
  | ht=hhint; CASE; h=hyp;
    kp=boption(LPAREN; KEEP; RPAREN {()})
    { let ca = if kp then Types.Keep(h, []) else Types.Remove(h, []) in
      Types.Case(ca, ht) }
  | ht=hhint; ASSERT; dep=maybe_depth; f=metaterm
    { Types.Assert(f, dep, ht) }
  | ht=hhint; MONOTONE; clr=clearable; WITH; t=term
    { Types.Monotone(clr, t, ht) }
  | EXISTS; ew=ewitnesses
    { Types.Exists(`EXISTS, ew) }
  | WITNESS; ew=ewitnesses
    { Types.Exists(`WITNESS, ew) }
  | SEARCH
    { Types.Search(`nobounds) }
  | SEARCH; dep=NUM
    { Types.Search(`depth dep) }
  | SEARCH; WITH; wit=search_witness
    { Types.Search(`witness wit) }
  | ht=hhint; SATURATE; depth=maybe_depth; lemmas=hyp_list
    { Types.Saturate { depth ; lemmas ; hint = ht } }
  | SPLIT
    { Types.Split }
  | SPLITSTAR
    { Types.SplitStar }
  | LEFT
    { Types.Left }
  | RIGHT
    { Types.Right }
  | INTROS; alt=hspec_alt
    { Types.Intros alt }
  | SKIP
    { Types.Skip }
  | UNFOLD; csel=clause_sel; ssel=sol_sel
    { Types.Unfold (csel, ssel) }
  | CLEAR; hs=hyp_list
    { Types.Clear(Types.Clear_delete, hs) }
  | CLEAR
    { Types.ClearDups }
  | CLEAR; RARROW; hs=hyp_list
    { Types.Clear(Types.Clear_extro, hs) }
  | ABBREV; hs=hyp_list; ab=QSTRING
    { Types.Abbrev(hs, ab) }
  | UNABBREV; hs=hyp_list
    { Types.Unabbrev(hs) }
  | RENAME; f=STRINGID; TO; t=STRINGID
    { check_legal_var f $startpos(f) ;
      check_legal_var t $startpos(t) ;
      Types.Rename(f, t) }
  | PERMUTE; p=perm; h=option(hyp)
    { Types.Permute(p, h) }
  | ht=hhint; REWRITE; dir=rewrite_dir; eq=clearable;
    occs=loption(AT; ns=num_list { ns });
    tgt=rewrite_target
    { Types.Rewrite (dir, eq, occs, tgt, ht) }

rewrite_dir:
  | RARROW { Types.Left_to_right }
  | LARROW { Types.Right_to_left }
  |        { Types.Left_to_right }

rewrite_target:
  |                             { Types.Rewrite_goal }
  | LPAREN; ALL; RPAREN         { Types.Rewrite_all }
  | LPAREN; hs=hyp_list; RPAREN { Types.Rewrite_hyps hs }

%inline
hhint:
  | hs=hspec; COLON
    { hs }
  |
    { [] }

hspec:
  | LBRACK; alts=separated_nonempty_list(BAR, hspec_alt); RBRACK
    { alts }
  | alt=nonempty_hspec_alt
    { [alt] }

nonempty_hspec_alt:
  | BANG; h=var_name_hint; hs=banged_names; ps=plain_names
    { Types.Hint.{ vars = h :: hs ; hyps = ps } }
  | h=hyp_name_hint; hs=plain_names
    { Types.Hint.{ vars = [] ; hyps = h :: hs } }

hspec_alt:
  | vs=banged_names; hs=plain_names
    { Types.Hint.{ vars = vs ; hyps = hs } }

banged_names:
  | { [] }
  | BANG; h=var_name_hint; hs=banged_names
    { h :: hs }

plain_names:
  | { [] }
  | h=hyp_name_hint; hs=plain_names
    { h :: hs }

%inline
var_name_hint:
  | x=STRINGID
    { Types.Hint.User x }
  | UNDERSCORE
    { Types.Hint.System }

%inline
hyp_name_hint:
  | x=STRINGID star=boption(STAR)
    { make_hyp_hint x star $startpos(x) }
  | UNDERSCORE _star=boption(STAR)
    { Types.Hint.System }

%inline
hyp_list:
  | hs=nonempty_list(hyp) { hs }

%inline
num_list:
  | ns=nonempty_list(NUM) { ns }

%inline
induction_args:
  | args=nonempty_list(induction_arg) { args }

%inline
induction_arg:
  | n=NUM { Types.Pos n }
  | x=loc_id { Types.Var (deloc_id x) }

%inline
ewitnesses:
  | ews=separated_nonempty_list(COMMA, ewitness) { ews }

ewitness:
  | x=id; EQ; t=term
    { Types.ESub (x, t) }
  | t=term
    { Types.ETerm t }

%inline
withs:
  | ws=separated_nonempty_list(COMMA, x=id; EQ; t=term {(x, t)})
    { ws }

clause_sel:
  | { Types.Select_any }
  | n=NUM
    { Types.Select_num n }
  | x=STRINGID
    { check_legal_var x $startpos ;
      Types.Select_named x }
  | q=QUALID
    { Types.Select_named (qualid_to_string q) }

sol_sel:
  | { Types.Solution_first }
  | LPAREN ALL RPAREN
    { Types.Solution_all }

metaterm:
  | TRUE
    { UTrue }
  | FALSE
    { UFalse }
  | t1=term; EQ; t2=term
    { UEq(t1, t2) }
  | q=binder; vs=binding_list; COMMA; bod=metaterm
    { UBinding(q, vs, bod) }
  | f=metaterm; RARROW; g=metaterm
    { UArrow(f, g) }
  | f=metaterm; OR; g=metaterm
    { UOr(f, g) }
  | f=metaterm; AND; g=metaterm
    { UAnd(f, g) }
  | LPAREN; f=metaterm; RPAREN
    { f }
  | f=objseq
    { f }
  | p=term; res=restriction
    { UPred(p, res) }

objseq:
  | LBRACE; cxg=contexted_term; RBRACE; res=restriction
    { let l, g = cxg in
      UAsyncObj(l, g, res) }
  | LBRACE; cxg=focused_term; RBRACE; res=restriction
    { let l, f, g = cxg in
      USyncObj(l, f, g, res) }

binder:
  | FORALL
    { Metaterm.Forall }
  | EXISTS
    { Metaterm.Exists }
  | NABLA
    { Metaterm.Nabla }

binding_list:
  | bs=flatten(nonempty_list(binding_one))
    { bs }

binding_one:
  | x=id
    { check_legal_var x $startpos(x) ; [x, None] }
  | LPAREN; vs=binding_vars; COLON; ty=ty; RPAREN
    { List.fold_right (fun x tids -> binding_cons (x, Some ty) tids) vs [] }

binding_vars:
  | bs=nonempty_list(x=id { check_legal_var x $startpos(x) ; x })
    { bs }

%inline bullet:
  | b=BULLET { b }
  | PLUS { "+" }
  | b=PLUSES { b }
  | STAR { "*" }
  | b=STARS { b }

star_count:
  | STAR { 1 }
  | b=STARS { String.length b }

plus_count:
  | PLUS { 1 }
  | b=PLUSES { String.length b }

restriction:
  | { Metaterm.Irrelevant } %prec RPAREN
  | ns=nonempty_list(star_count)
    { Metaterm.Smaller (List.fold_left (+) 0 ns) }
  | rs=nonempty_list(AT {()})
    { Metaterm.Equal (List.length rs) }
  | ns=nonempty_list(plus_count)
    { Metaterm.CoSmaller (List.fold_left (+) 0 ns) }
  | rs=nonempty_list(HASH {()})
    { Metaterm.CoEqual (List.length rs) }

id_tys:
  | xts=separated_nonempty_list(COMMA, x=loc_id; COLON; ty=ty {deloc_id_ty (x, ty)})
    { xts }

top_command:
  | com=pure_top_command
    { com }
  | com=common_command
    { Types.TopCommon(com) }

loc_tyvar_id:
  | x=loc_id
    { x }
  | BANG; x=loc_id
    { { el = make_itype_tyvar (fst x.pos) x.el ; pos = ($startpos, snd x.pos) } }

theorem_typarams:
  | { [ ] }
  | LBRACK; vs=separated_nonempty_list(COMMA, loc_tyvar_id); RBRACK
    { List.map deloc_id vs }

theorem_decl:
  | x=loc_id; thm=theorem_typarams; COLON; bod=metaterm
    { (deloc_id x, thm, bod) }

pure_top_command:
  | THEOREM; decls=separated_nonempty_list(COMMA, theorem_decl); DOT
    { Types.TheoremBlock(decls) }
  | AXIOM; x=loc_id; thm=theorem_typarams; COLON; bod=metaterm; DOT
    { Types.Axiom(deloc_id x, thm, bod) }
  | DEFINE; xs=id_tys; BY; option(SEMICOLON); ds=defs; DOT
    { Types.Define(Types.Inductive, xs, ds) }
  | CODEFINE; xs=id_tys; BY; option(SEMICOLON); ds=defs; DOT
    { Types.Define(Types.CoInductive, xs, ds) }
  | QUERY; f=metaterm; DOT
    { Types.Query(f) }
  | IMPORT; im=located(QSTRING);
    ws=loption(WITH; ws=import_withs {ws}); DOT
    { Types.Import(im.el, im.pos, ws) }
  | IMPORT; RMODULE;
    alias=loc_id; EQ; src=module_source;
    tys=module_tyargs; ws=loption(WITH; ws=module_withs {ws}); DOT
    { check_module_name ~pos:$startpos(alias) alias.el ;
      Types.ImportModule
        (make_module_import (Some (deloc_id alias)) src tys ws) }
  | IMPORT; RMODULE;
    src=module_source;
    tys=module_tyargs; ws=loption(WITH; ws=module_withs {ws}); DOT
    { Types.ImportModule (make_module_import None src tys ws) }
  | RMODULE; x=loc_id; ps=module_params; DOT
    { check_module_name ~pos:$startpos(x) x.el ;
      check_module_params ps ;
      Types.Module(deloc_id x, ps) }
  | REND; x=loc_id; DOT
    { check_module_name ~pos:$startpos(x) x.el ;
      Types.End(deloc_id x) }
  | SPECIFICATION; spec=located(QSTRING); DOT
    { Types.Specification(spec.el, spec.pos) }
  | KKIND; tys=id_list; ki=knd; DOT
    { Types.Kind(List.map deloc_id tys, ki) }
  | TTYPE; cs=id_list; ty=ty; DOT
    { Types.Type(List.map deloc_id cs, ty) }
  | INDUCTIVE; TTYPE;
    tys=separated_nonempty_list(COMMA, x=loc_id; COLON; ki=knd {(deloc_id x, ki)});
    BY; option(SEMICOLON);
    cs=loption(separated_nonempty_list(SEMICOLON, c=loc_id; COLON; t=ty {(deloc_id c, t)}));
    DOT
    { Types.InductiveType(tys, cs) }
  | CLOSE; tys=aty_list; DOT
    { Types.Close(tys) }
  | SSPLIT; thm=loc_item;
    cs=loption(AS; cs=id_list {cs}); DOT
    { Types.SSplit(deloc_id thm, List.map deloc_id cs) }
  | SUSPEND; head=term; DOT
    { Types.Suspend (head, None) }
  | SUSPEND; head=term; DEFEQ; test=separated_nonempty_list(COMMA, id); DOT
    { Types.Suspend (head, Some test) }

%inline
import_withs:
  | ws=separated_nonempty_list(COMMA, x=id; DEFEQ; t=id {(x, t)})
    { ws }

module_source:
  | s=QSTRING
    { Types.QuoteSource (s, $loc) }
  | x=loc_id
    { check_module_name ~pos:$startpos(x) x.el ;
      Types.NameSource (deloc_id x) }
  | x=loc_qualid
    { error_report ~pos:$startpos(x)
        "Invalid import target %S.@\n\
         A dotted name is an item prefix, not a module name."
        (qualid_to_string x.el) }

module_params:
  | { [ ] }
  | LBRACK; ps=separated_nonempty_list(COMMA, loc_tyvar_id); RBRACK
    { List.map (fun p ->
          check_module_param ~pos:(fst p.pos) p.el ;
          deloc_id p) ps }

module_tyargs:
  | { [ ] }
  | LBRACK; tys=separated_nonempty_list(COMMA, ty); RBRACK
    { tys }

module_withs:
  | ws=separated_nonempty_list(COMMA, module_with)
    { ws }

module_with:
  | k=qualid; DEFEQ; v=qualid
    { (k, v) }

common_command:
  | SET; a=id; b=id; DOT
    { Types.Set(a, Types.Str b) }
  | SET; a=id; n=NUM; DOT
    { Types.Set(a, Types.Int n) }
  | SET; a=id; s=QSTRING; DOT
    { Types.Set(a, Types.QStr s) }
  | SHOW; RMODULE; src=module_source; DOT
    { Types.ShowModule src }
  | SHOW; l=loc_item; DOT
    { Types.Show(deloc_id l) }
  | QUIT; DOT
    { Types.Quit }
  | BACK; DOT
    { Types.Back }
  | RESET; DOT
    { Types.Reset }
  | EOF
    { raise End_of_file }

search_witness:
  | TRUE
    { Types.WTrue }
  | APPLY; x=id
    { Types.WHyp x }
  | LEFT; w=search_witness
    { Types.WLeft w }
  | RIGHT; w=search_witness
    { Types.WRight w }
  | SPLIT; LPAREN; w1=search_witness; COMMA; w2=search_witness; RPAREN
    { Types.WSplit (w1, w2) }
  | INTROS; LBRACK; xs=id_list; RBRACK; w=search_witness
    { Types.WIntros (List.map deloc_id xs, w) }
  | FORALL; LBRACK; xs=id_list; RBRACK; w=search_witness
    { Types.WForall (List.map deloc_id xs, w) }
  | EXISTS; LBRACK; ex=exists_binds; RBRACK; w=search_witness
    { Types.WExists (ex, w) }
  | UNFOLD; LPAREN; x=id; COMMA; n=NUM;
    ws=loption(COMMA; ws=separated_nonempty_list(COMMA, search_witness) {ws});
    RPAREN
    { Types.WUnfold (x, n, ws) }
  | STAR
    { Types.WMagic }
  | EQ
    { Types.WReflexive }
  | LPAREN; w=search_witness; RPAREN
    { w }

exists_binds:
  | { [] }
  | withs
    { $1 }

depth_spec:
  | ds=separated_nonempty_list(SEMICOLON, depth_spec_one) EOF
    { ds }

depth_spec_one:
  | n1=NUM; LBRACK; n2=NUM; RBRACK
    { (n1, Some n2) }
  | n=NUM
    { (n, None) }

one_term:
  | t=term EOF { t }
one_metaterm:
  | mt=metaterm EOF { mt }
one_sig_body:
  | bod=list(sig_decl) EOF { bod }
one_mod_body:
  | bod=list(mod_clause) EOF { bod }
one_defs:
  | ds=defs DOT EOF { ds }

cmdline_flags:
  | fls=separated_list(COMMA,cmdline_flag); EOF
    { fls }

cmdline_flag:
  | a=id            { cmdline_arg_one a }
  | a=id; q=QSTRING { cmdline_arg_two a @@ Types.QStr q }

%inline
located(X):
  | x=X { { el = x ; pos = $loc } }
