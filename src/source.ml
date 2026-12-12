(*
 * This file is part of Abella
 * Copyright (C) 2023-2026  Inria
 * See LICENSE for licensing details.
 *)

open Extensions

module type SOURCE = sig
  (** the full name *)
  val path : string

  (** the "directory" where the file is *)
  val dir  : string option

  (** the last modification time *)
  val mtime : float

  (** lexically analyze the file *)
  val lex  : bool -> Lexing.lexbuf
end

module type COMPILED = sig
  include SOURCE

  val out_path : string

  val thc_path : string
  val is_stale : bool
  val marshal : 'a -> unit
  val close : unit -> unit

  (** the bytes of the (possibly generated) compiled artifact *)
  val thc_contents : unit -> string
end

(* Project-relative virtual file system. Keys are canonicalized so that
   [Filepath.normalize] results ("./name.thm") and bundle keys
   ("name.thm") agree. *)

let canon path =
  let normalize_sep c = if c = '\\' then '/' else c in
  let rec collapse acc = function
    | [] -> List.rev acc
    | "" :: rest
    | "." :: rest -> collapse acc rest
    | ".." :: rest -> begin
        match acc with
        | [] -> collapse (".." :: acc) rest
        | _ :: acc -> collapse acc rest
      end
    | x :: rest -> collapse (x :: acc) rest
  in
  let parts =
    String.split_on_char '/'
      (String.map normalize_sep path)
  in
  match collapse [] parts with
  | [] -> "."
  | parts -> String.concat "/" parts

let virtual_files : (string, string) Hashtbl.t = Hashtbl.create 19

(* Exact hit first.  On a miss, fall back to a unique
   case-insensitive match: a project authored on a case-insensitive
   filesystem (Windows by default) may spell an import with a
   different case than the file on disk, which native Windows
   accepts but a case-sensitive lookup would reject.  Ambiguous
   folded matches (two stored keys differing only by case) are not
   guessed at. *)
let find_key_folded table path =
  let key = canon path in
  if Hashtbl.mem table key then Some key
  else begin
    let folded = String.lowercase_ascii key in
    let matches =
      Hashtbl.fold begin fun k _ acc ->
        if String.lowercase_ascii k = folded then k :: acc else acc
      end table []
    in
    match matches with
    | [k] -> Some k
    | _ -> None
  end

let add_virtual path contents =
  Hashtbl.replace virtual_files (canon path) contents

let virtual_exists path =
  Option.is_some (find_key_folded virtual_files path)

let virtual_contents path =
  match find_key_folded virtual_files path with
  | Some key -> Hashtbl.find virtual_files key
  | None -> failwithf "Unknown virtual file %S" path

(* Cache bookkeeping lives beside the virtual files so clearing the virtual
   filesystem also releases the generated compiled artifacts. *)
let thc_cache_limit = ref 0
let thc_cache_bytes = ref 0
let thc_cache_sizes : (string, int) Hashtbl.t = Hashtbl.create 19
let thc_cache_order : string list ref = ref []

let clear_virtual () =
  Hashtbl.clear virtual_files ;
  Hashtbl.clear thc_cache_sizes ;
  thc_cache_order := [] ;
  thc_cache_bytes := 0

(* Set when a browser-generated compiled artifact is ready. *)
let thc_trusted : (string, bool) Hashtbl.t = Hashtbl.create 19

let set_thc_trusted path trusted =
  Hashtbl.replace thc_trusted (canon path) trusted

let is_thc_trusted path =
  match find_key_folded thc_trusted path with
  | Some key ->
      Hashtbl.find_opt thc_trusted key |> Option.value ~default:false
  | None -> false

let clear_thc_trust () =
  Hashtbl.clear thc_trusted

(* Generated compiled artifacts are kept for the session so repeated
   imports do not recompile.  Bound their total size so an import-heavy
   project cannot grow the worker heap without limit.  A limit of 0
   disables eviction. *)
let thc_cache_size () = !thc_cache_bytes

let set_thc_cache_limit limit =
  thc_cache_limit := max 0 limit ;
  let rec trim () =
    if !thc_cache_limit > 0 && !thc_cache_bytes > !thc_cache_limit then
      match List.rev !thc_cache_order with
      | [] -> ()
      | oldest :: _ ->
          thc_cache_order :=
            List.filter (fun path -> path <> oldest) !thc_cache_order ;
          begin
            match Hashtbl.find_opt thc_cache_sizes oldest with
            | None -> ()
            | Some size ->
                Hashtbl.remove thc_cache_sizes oldest ;
                Hashtbl.remove virtual_files oldest ;
                Hashtbl.remove thc_trusted oldest ;
                thc_cache_bytes := !thc_cache_bytes - size
          end ;
          trim ()
  in
  trim ()

let add_virtual_thc path contents =
  let path = canon path in
  begin
    match Hashtbl.find_opt thc_cache_sizes path with
    | None -> ()
    | Some size -> thc_cache_bytes := !thc_cache_bytes - size
  end ;
  let size = String.length contents in
  Hashtbl.replace virtual_files path contents ;
  Hashtbl.replace thc_cache_sizes path size ;
  thc_cache_bytes := !thc_cache_bytes + size ;
  thc_cache_order := path :: List.filter (fun p -> p <> path) !thc_cache_order ;
  set_thc_cache_limit !thc_cache_limit

(* Atomically write already-marshaled artifact bytes to [thc_path] on
   disk, for local (non-virtual) sources compiled in-process in `auto'
   mode (e.g., Emacs).  Mirrors the temp-file + rename discipline of
   [Source.COMPILED] so concurrent compilations do not truncate each
   other.  Failures are reported as [Failure]; callers compiling
   interactively should catch them and fall back to the virtual
   cache. *)
let write_thc_bytes ~thc_path bytes =
  let dir = Filename.dirname thc_path in
  let temp, ch =
    try Filename.open_temp_file ~mode:[Open_binary]
          ~perms:0o666 ~temp_dir:dir "abella-" ".part"
    with Sys_error msg ->
      failwithf "Cannot write compiled artifact %S: %s" thc_path msg
  in
  let remove_temp () =
    try Sys.remove (Filename.long_path temp) with Sys_error _ -> ()
  in
  begin
    try output_string ch bytes ; Stdlib.close_out ch
    with Sys_error msg ->
      (try Stdlib.close_out ch with Sys_error _ -> ()) ;
      remove_temp () ;
      failwithf "Cannot write compiled artifact %S: %s" thc_path msg
  end ;
  let rec rename attempt =
    try Sys.rename (Filename.long_path temp)
          (Filename.long_path thc_path)
    with Sys_error msg ->
      if attempt <= 0 then begin
        remove_temp () ;
        failwithf "Cannot write compiled artifact %S: %s" thc_path msg
      end else begin
        (try Unix.sleepf 0.05 with Unix.Unix_error _ -> ()) ;
        rename (attempt - 1)
      end
  in
  rename 40

let read_file_bytes path =
  try
    let ch = Stdlib.open_in_bin (Filename.long_path path) in
    Fun.protect ~finally:(fun () -> Stdlib.close_in ch) begin fun () ->
      let len = in_channel_length ch in
      really_input_string ch len
    end
  with
  | Sys_error msg -> failwithf "Cannot read file %S: %s" path msg
  | End_of_file -> failwithf "Truncated file %S" path

open struct
  [@@@warning "-32-38"]

  exception Fail

  let lex_channel source path with_positions =
    let contents = read_file_bytes path in
    let lb = Lexing.from_string ~with_positions contents in
    Lexing.set_filename lb source;
    lb

  let open_local_file =
    Result.wrap begin fun source ->
      let module Source = struct
        let path = source
        let mtime = Unix.((stat (Filename.long_path source)).st_mtime)
        let dir = Some (Filename.dirname path)
        let lex with_positions = lex_channel source path with_positions
      end in
      (module Source : SOURCE)
    end

  let open_virtual_file =
    Result.wrap begin fun source ->
      let path = Option.get (find_key_folded virtual_files source) in
      let contents = Hashtbl.find virtual_files path in
      let module Source = struct
        let path = path
        let mtime = 0.
        let dir = Some (Filename.dirname path)
        let lex with_positions =
          let lb = Lexing.from_string ~with_positions contents in
          Lexing.set_filename lb path ;
          lb
      end in
      (module Source : SOURCE)
    end

  let openers = [
    "virtual", open_virtual_file ;
    "local", open_local_file ;
  ]
end

let read source =
  let rec spin ops =
    match ops with
    | [] ->
        failwithf "Opening: %s" source
    | (_op_name, op_fn) :: ops ->
        match op_fn source with
        | Ok s -> s
        | Error _exn -> (spin[@tailrec]) ops
  in
  spin openers

let read_compiled ?(suffix = ".thm") ?(compiled_suffix = ".thc") source =
  let is_virtual = virtual_exists source in
  let module Compiled = struct
    include (val read source : SOURCE)

    let base =
      if is_virtual then
        if Filename.check_suffix path suffix then
          Filename.chop_suffix path suffix
        else path
      else if not @@ Filename.check_suffix path suffix then
        (* URL-safe alphabet: '+' and '/' (the latter possible for
           non-ASCII path bytes) must not leak into a file name, on
           Windows any more than on Unix. *)
        Base64.encode path
        |> Result.get_ok
        |> String.map (fun c ->
            match c with '+' -> '-' | '/' -> '_' | c -> c)
        |> Filename.concat (Lazy.force Xdg.cache_dir)
      else
        Filename.chop_suffix path suffix

    let out_path = base ^ ".out"
    let thc_path = base ^ compiled_suffix

    let thc_mtime =
      if not is_virtual && Sys.file_exists (Filename.long_path thc_path) then
        try Unix.((stat (Filename.long_path thc_path)).st_mtime)
        with Unix.Unix_error _ | Sys_error _ -> 0.
      else 0.

    let is_stale =
      if is_virtual then not (is_thc_trusted thc_path)
      else thc_mtime < mtime

    (* The sink writes to a fresh temporary file in the same
       directory as the artifact (so the final rename stays on one
       filesystem), then closes it and renames it over [thc_path].
       A fixed "<thc>.part" name made concurrent compilations of
       the same artifact truncate each other; the unique name from
       [open_temp_file] removes that race entirely. *)
    let channel : (string * out_channel) option ref = ref None

    let remove_temp temp =
      try Sys.remove (Filename.long_path temp) with Sys_error _ -> ()

    let abort_temp () =
      match !channel with
      | None -> ()
      | Some (temp, ch) ->
          channel := None ;
          (try Stdlib.close_out ch with Sys_error _ -> ()) ;
          remove_temp temp

    let rename_with_retry temp =
      let rec attempt n =
        try Sys.rename (Filename.long_path temp)
              (Filename.long_path thc_path)
        with Sys_error msg ->
          if n <= 0 then begin
            remove_temp temp ;
            failwithf "Cannot write compiled artifact %S: %s"
              thc_path msg
          end else begin
            (try Unix.sleepf 0.05 with Unix.Unix_error _ -> ()) ;
            attempt (n - 1)
          end
      in
      attempt 40

    let marshal thing =
      let (_temp, ch) = match !channel with
        | Some pair -> pair
        | None ->
            let dir = Filename.dirname thc_path in
            let pair =
              try Filename.open_temp_file ~mode:[Open_binary]
                    ~perms:0o666 ~temp_dir:dir "abella-" ".part"
              with Sys_error msg ->
                failwithf "Cannot write compiled artifact %S: %s"
                  thc_path msg
            in
            channel := Some pair ;
            pair
      in
      begin
        try Marshal.to_channel ch thing []
        with Sys_error msg ->
          abort_temp () ;
          failwithf "Cannot write compiled artifact %S: %s"
            thc_path msg
        | exn ->
          abort_temp () ;
          raise exn
      end

    let close () =
      match !channel with
      | Some (temp, ch) ->
          channel := None ;
          begin
            try Stdlib.close_out ch
            with Sys_error msg ->
              remove_temp temp ;
              failwithf "Cannot write compiled artifact %S: %s"
                thc_path msg
          end ;
          rename_with_retry temp
      | None ->
          [%bug] "Repeated close() of sink for: %s" path

    let thc_contents () =
      if is_virtual then virtual_contents thc_path
      else read_file_bytes thc_path

  end in
  (module Compiled : COMPILED)
