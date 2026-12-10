(*
 * This file is part of Abella
 * Copyright (C) 2022-2026  Inria
 * See LICENSE for licensing details.
 *)

(* Generate documentation for Abella .thm and .thmod files *)

open Abella_lib
open Extensions

module Dist = Abella_doc_dist
module Manifest = Abella_doc_manifest

(******************************************************************************)

let html_escape str =
  let buf = Buffer.create (String.length str) in
  String.iter begin function
  | '<' -> Buffer.add_string buf "&lt;"
  | '>' -> Buffer.add_string buf "&gt;"
  | '&' -> Buffer.add_string buf "&amp;"
  | c -> Buffer.add_char buf c
  end str ;
  Buffer.contents buf

let file_contents fn =
  let ch = open_in_bin fn in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
      really_input_string ch (in_channel_length ch))

let write_file path contents =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
      output_string ch contents)

let theme_init = {|
  <script>
    (() => {
      const key = "abella-doc-theme";
      let saved = null;
      try {
        saved = localStorage.getItem(key);
      } catch (_) {
        // Storage can be unavailable in private browsing.
      }
      const systemDark = window.matchMedia &&
        window.matchMedia("(prefers-color-scheme: dark)").matches;
      document.documentElement.dataset.theme =
        saved === "light" || saved === "dark"
          ? saved : systemDark ? "dark" : "light";
    })();
  </script>
|}

let source_template ~suffix ~edit base =
  let root = Filename.basename base in
  let source = file_contents (base ^ suffix) in
  let annotations = Json.from_file (base ^ ".json") in
  {|<!DOCTYPE html>
<html lang="en"><head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <meta name="color-scheme" content="light dark">
|} ^ theme_init ^ {|
  <title>|} ^ root ^ suffix ^ {| [Abella trace]</title>
  <style>|} ^ Dist.css ^ {|</style>
</head><body>
  <div id="logobox">
    <a href="https://abella-prover.org/index.html"><img src="https://abella-prover.org/images/logo-small.png" alt="Abella logo (small)"></a>
    <h1 id="thmname">|} ^ root ^ suffix ^ {|</h1>
|} ^ edit ^ {|  </div>
  <div id="outer-container">
    <div id="container">
      <div id="thmbox"><div class="default-contents">|} ^ html_escape source ^ {|</div></div>
    </div>
  </div>
  <script type="module">
|} ^ Dist.js ^ {|
    const thmContent = |} ^ Json.to_string (`String source) ^ {|;
    const thmJson = |} ^ Json.to_string annotations ^ {|;
    await loadModule("thmbox", thmContent, thmJson);
  </script>
</body></html>|} ;;

let thm_template edit base =
  source_template ~suffix:".thm" ~edit base

let thmod_template base =
  source_template ~suffix:".thmod" ~edit:"" base

let lp_template root =
  let base = Filename.basename root in
  let sig_contents = file_contents (root ^ ".sig") in
  let sig_json = Json.from_file (root ^ ".sig.json") in
  let mod_contents = file_contents (root ^ ".mod") in
  let mod_json = Json.from_file (root ^ ".mod.json") in
  {|<!DOCTYPE html>
<html lang="en"><head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <meta name="color-scheme" content="light dark">
|} ^ theme_init ^ {|
  <title>|} ^ base ^ {| [&lambda;Prolog]</title>
  <style>|} ^ Dist.css ^ {|</style>
</head><body>
  <div id="logobox">
    <a href="https://abella-prover.org/index.html"><img src="https://abella-prover.org/images/logo-small.png" alt="Abella logo (small)"></a>
    <h1 id="thmname">&lambda;Prolog module <strong>|} ^ base ^ {|</strong></h1>
  </div>
  <div class="outer-container">
    <h2><strong><tt>|} ^ base ^ {|.sig</tt></strong></h2>
    <div class="container">
      <div id="sigbox"><div class="default-contents">|} ^ html_escape sig_contents ^ {|</div></div>
    </div>
  </div>
  <div class="outer-container">
    <h2><strong><tt>|} ^ base ^ {|.mod</tt></strong></h2>
    <div class="container">
      <div id="modbox"><div class="default-contents">|} ^ html_escape mod_contents ^ {|</div></div>
    </div>
  </div>
  <script type="module">
|} ^ Dist.js ^ {|
    const sigContents = |} ^ Json.to_string (`String sig_contents) ^ {|;
    const sigJson = |} ^ Json.to_string sig_json ^ {|;
    const modContents = |} ^ Json.to_string (`String mod_contents) ^ {|;
    const modJson = |} ^ Json.to_string mod_json ^ {|;
    await loadLP("sigbox", sigContents, sigJson,
                 "modbox", modContents, modJson);
  </script>
</body></html>|} ;;

(******************************************************************************)

open Extensions

type conf = {
  abella : string ;
  recursive : bool ;
  strict_stratification : bool ;
  strict_names : bool ;
  web : string ;
  share : string ;
}

let mk_conf abella recursive verbosity verbose
    strict_stratification strict_names strict web share =
  let verbosity = if verbose then max verbosity 2 else verbosity in
  Ppx_abella_lib.verbosity := verbosity ;
  { abella ; recursive ;
    strict_stratification = strict_stratification || strict ;
    strict_names = strict_names || strict ;
    web ; share }

let strict_flags conf =
  (if conf.strict_stratification then ["--strict-stratification"] else []) @
  (if conf.strict_names then ["--strict-names"] else [])

let vprintf _conf =
  if !Ppx_abella_lib.verbosity >= 1
  then (fun fmt -> Printf.printf (fmt ^^ "\n%!"))
  else Printf.ifprintf stdout

(* Run the prover through the host shell with proper quoting
   ([Filename.quote_command] knows cmd.exe rules on Windows),
   so source and install paths containing spaces survive. *)
let run_abella conf base suffix =
  let args =
    ["--non-recursive"] @ strict_flags conf @
    ["--annotate" ;
     "--output=" ^ base ^ ".json" ;
     "--verbosity=" ^ string_of_int !Ppx_abella_lib.verbosity ;
     base ^ suffix]
  in
  let cmd = Filename.quote_command conf.abella args in
  vprintf conf "RUN: %s" cmd ;
  if Sys.command cmd != 0 then
    failwithf "ERROR running: %s" cmd

let script_safe_json json =
  let text = Json.to_string json in
  let buf = Buffer.create (String.length text) in
  String.iter begin fun c ->
    if c = '<' then Buffer.add_string buf "\\u003c"
    else Buffer.add_char buf c
  end text ;
  Buffer.contents buf

let share_data conf ~entry ~files =
  `Assoc [
    "entry", `String entry ;
    "files", `List (List.map (fun file -> `String file) files) ;
    "web", `String conf.web ;
    "share", `String conf.share ;
  ]
  |> script_safe_json

let edit_button conf data =
  if conf.web = "" || conf.share = "" then "" else
  Printf.sprintf
    {|  <script type="application/json" id="abella-project">%s</script>
    <button type="button" class="edit-this" data-abella-share aria-label="Edit this in Abella Web" title="Edit this in Abella Web (uploads a 10-minute copy)"><svg viewBox="0 0 24 24" aria-hidden="true" focusable="false"><path d="M12 20h9"/><path d="M16.5 3.5a2.121 2.121 0 0 1 3 3L7 19l-4 1 1-4Z"/></svg></button>
|}
    data

let json_of_position (lft, rgt) =
  let open Lexing in
  if ( lft = Lexing.dummy_pos
       || lft.pos_fname = ""
       || lft.pos_fname <> rgt.pos_fname )
  then `Null else
    `List [
      `Int lft.pos_cnum ;
      `Int rgt.pos_cnum ;
    ]

(* Dependency tables are keyed by canonical path (separator- and,
   on Windows, case-folded) so the same file reached through
   different spellings is one entry; the first spelling seen is
   kept for display and for opening files. *)
let dep_tab : (string, string list) Hashtbl.t = Hashtbl.create 19
let dep_tab_original : (string, string) Hashtbl.t = Hashtbl.create 19

let dep_key path = Filepath.canonical_key path

let dep_replace file deps =
  Hashtbl.replace dep_tab (dep_key file) deps ;
  if not (Hashtbl.mem dep_tab_original (dep_key file)) then
    Hashtbl.replace dep_tab_original (dep_key file) file

let dependency_closure file =
  let seen : (string, string) Hashtbl.t = Hashtbl.create 19 in
  let rec visit path =
    let key = dep_key path in
    if not (Hashtbl.mem seen key) then begin
      Hashtbl.add seen key path ;
      match Hashtbl.find_opt dep_tab key with
      | Some deps -> List.iter visit deps
      | None -> ()
    end
  in
  visit file ;
  Hashtbl.fold (fun _ path acc -> path :: acc) seen []

let project_files root =
  let dir = Filename.dirname root in
  let files =
    dependency_closure (root ^ ".thm")
    |> List.map (fun path -> Manifest.relative_path ~from:dir ~target:path)
    |> List.sort_uniq String.compare in
  let entry =
    Manifest.relative_path ~from:dir ~target:(root ^ ".thm") in
  (entry, files)

let ignore_list = [ "node_modules" ; "build" ; "dist" ; "css" ; "js" ]

let rec process conf file =
  let file_bn = Filename.basename file in
  if List.mem file_bn ignore_list then () else
  let open Unix in
  let stats = stat file in
  match stats.st_kind with
  | S_DIR when conf.recursive ->
      process_directory conf file
  | S_REG ->
      if Hashtbl.mem dep_tab (dep_key file) then () else begin
        dep_replace file [] ;
        if Filename.check_suffix file ".sig" then
          process_sig conf file
        else if Filename.check_suffix file ".mod" then begin
          let base = Filename.chop_suffix file ".mod" in
          if not @@ Sys.file_exists (base ^ ".sig") then
            failwithf "Cannot find %s.sig" base
        end else if Filename.check_suffix file ".thm" then
          process_thm conf file
        else if Filename.check_suffix file ".thmod" then
          process_thmod conf file
        else
          vprintf conf "IGNORE: %s" file
      end
  | _ ->
      (* ignore all other files *)
      vprintf conf "IGNORE: %s" file

and process_sig conf file =
  if not @@ Filename.is_relative file then
    failwithf "cannot handle absolute paths: %s" file ;
  let base = Filename.chop_suffix file ".sig" in
  let Sig lpsig = Accumulate.read_lpsig base in
  let annots = ref [] in
  let emit annot = annots := annot :: !annots in
  emit @@ `Assoc [ "kind", `String "name" ;
                   "range", json_of_position lpsig.name.pos ] ;
  List.iter begin fun (acc : _ wpos) ->
    emit @@ `Assoc [ "kind", `String "accum_sig" ;
                     "range", json_of_position acc.pos ]
  end lpsig.accum_sig ;
  List.iter begin fun (decl : _ wpos) ->
    emit @@ `Assoc [ "kind", `String "decl" ;
                     "range", json_of_position decl.pos ]
  end lpsig.decls ;
  let json = `List (List.rev !annots) in
  write_file (file ^ ".json") (Json.to_string json) ;
  vprintf conf "LPSIG: %s -> %s.json" file file ;
  process_mod conf (base ^ ".mod")

and process_mod conf file =
  let base = Filename.chop_suffix file ".mod" in
  let Mod lpmod = Accumulate.read_lpmod base in
  let annots =
    `Assoc [ "kind", `String "name" ;
             "range", json_of_position lpmod.name.pos ] ::
    List.map begin fun (acc : _ wpos) ->
      `Assoc [ "kind", `String "accum" ;
               "range", json_of_position acc.pos ]
    end lpmod.accum @
    List.map begin fun (cl : _ wpos) ->
      `Assoc [ "kind", `String "clause" ;
               "range", json_of_position cl.pos ]
    end lpmod.clauses in
  let json = `List annots in
  write_file (file ^ ".json") (Json.to_string json) ;
  vprintf conf "LPMOD: %s -> %s.json" file file ;
  let html_file = base ^ ".lp.html" in
  write_file html_file (lp_template base) ;
  vprintf conf "CREATE: %s" html_file

and process_thm conf file =
  let base = Filename.chop_suffix file ".thm" in
  let deps = Depend.file_dependencies `thm base in
  let deps =
    deps.Depend.specs @
    List.rev_map (fun f -> f ^ ".thm") deps.Depend.thms @
    List.rev_map (fun f -> f ^ ".thmod") deps.Depend.thmods
  in
  dep_replace file deps ;
  List.iter (process conf) deps

and process_thmod conf file =
  let base = Filename.chop_suffix file ".thmod" in
  let deps = Depend.file_dependencies `thmod base in
  let deps =
    deps.Depend.specs @
    List.rev_map (fun f -> f ^ ".thm") deps.Depend.thms @
    List.rev_map (fun f -> f ^ ".thmod") deps.Depend.thmods
  in
  dep_replace file deps ;
  List.iter (process conf) deps ;
  run_abella conf base ".thmod" ;
  let htmlfile = base ^ ".html" in
  write_file htmlfile (thmod_template base) ;
  vprintf conf "CREATE: %s" htmlfile

and process_directory conf dir =
  let fs = Sys.readdir dir in
  Array.fast_sort String.compare fs ;
  Array.iter (fun file -> process conf (Filename.concat dir file)) fs

let main conf files =
  (* Arg.parse options add_input_file usage_message ; *)
  List.iter (process conf) files ;
  let seen = Hashtbl.create (Hashtbl.length dep_tab) in
  let topo = ref [] in
  let rec toproc file =
    let key = dep_key file in
    if Hashtbl.mem seen key then () else begin
      Hashtbl.replace seen key () ;
      List.iter toproc (Hashtbl.find dep_tab key) ;
      topo := file :: !topo ;
    end in
  Hashtbl.iter (fun key _ ->
      match Hashtbl.find_opt dep_tab_original key with
      | Some f -> toproc f
      | None -> ()) dep_tab ;
  List.iter begin fun file ->
    if not @@ Filename.check_suffix file ".thm" then () else
    let root = Filename.chop_suffix file ".thm" in
    run_abella conf root ".thm" ;
    let (entry, files) = project_files root in
    let edit = edit_button conf (share_data conf ~entry ~files) in
    let htmlfile = root ^ ".html" in
    write_file htmlfile (thm_template edit root) ;
    vprintf conf "CREATE: %s" htmlfile
  end (List.rev !topo)

(******************************************************************************)
(* Command line parsing *)

let () =
  let open Cmdliner in
  let conf =
    let abella =
      let default =
        let dir = Filename.dirname Sys.executable_name in
        let candidates =
          if Sys.win32 then ["abella.exe" ; "abella" ; "abella.bc"]
          else ["abella" ; "abella.exe" ; "abella.bc"]
        in
        let paths = List.map (Filename.concat dir) candidates in
        match List.find_opt Sys.file_exists paths with
        | Some p -> p
        | None -> List.hd paths in
      let env = Cmd.Env.info "ABELLA"
          ~doc:"Abella command to run (overriden by $(b,--abella))" in
      let doc = "Set the Abella command to $(docv)" in
      Arg.(value @@ opt string default @@
           info ["a" ; "abella"] ~doc ~env
             ~docv:"CMD"
             ~absent:"$(b,abella[.exe])")
    in
    let verbosity =
      let doc = "Set verbosity to $(docv)." in
      Arg.(value @@ opt int 0 @@
           info ["verbosity"] ~doc ~docv:"NUM")
    in
    let verbose =
      let doc = "Set verbosity to at least 2." in
      Arg.(value @@ flag @@ info ["verbose"] ~doc)
    in
    let recursive =
      let doc = "Process directories recursively" in
      Arg.(value @@ flag @@ info ["r"] ~doc)
    in
    let strict_stratification =
      let doc = "Stratification failures are errors." in
      Arg.(value @@ flag @@ info ["strict-stratification"] ~doc)
    in
    let strict_names =
      let doc = "Treat references to system-generated names as errors." in
      Arg.(value @@ flag @@ info ["strict-names"] ~doc)
    in
    let strict =
      let doc = "Synonym for --strict-names --strict-stratification." in
      Arg.(value @@ flag @@ info ["strict"] ~doc)
    in
    let web =
      let doc =
        "Link theorem pages to the Abella Web app at $(docv). \
         The default is the public site; pass an empty value to omit \
         the link." in
      Arg.(value @@ opt string "https://web.abella-prover.org/" @@
           info ["web"] ~doc ~docv:"URL")
    in
    let share =
      let doc =
        "Upload the project to the ZIP Worker at $(docv) when the \
         Edit this button is clicked. The default is the public \
         Worker; pass an empty value to omit the button." in
      Arg.(value @@ opt string "https://zips.abella-prover.org/" @@
           info ["share"] ~doc ~docv:"URL")
    in
    Term.(const mk_conf $ abella $ recursive $ verbosity $ verbose $
          strict_stratification $ strict_names $ strict $ web $ share)
  in
  let files =
    let doc = "An Abella $(b,.thm) or $(b,.thmod) file or a directory" in
    Arg.(value @@ pos_all string [] @@ info [] ~docv:"SOURCE" ~doc)
  in
  let cmd =
    let doc = "Generate HTML documentation from Abella source" in
    let man = [
      `S Manpage.s_examples ;
      `Blocks [
        `P "To create HTML documents from a.thm, d/b.thm, and c/*.thm" ;
        `Pre "  \\$ $(tname) a.thm d/b.thm c/*.thm" ;
        `P "To create HTML documentation recursively from all Abella sources in d/" ;
        `Pre "  \\$ $(tname) -r d" ;
      ] ;
      `S Manpage.s_see_also ;
      `P "$(b,abella)(1)" ;
      `S Manpage.s_bugs ;
      `P "File bug reports at <$(b,https://github.com/abella-prover/abella/issues)>" ;
    ] in
    let info = Cmd.info "abella_doc" ~doc ~man ~exits:[] in
    Cmd.v info @@ Term.(const main $ conf $ files)
  in
  exit (Cmd.eval cmd)
