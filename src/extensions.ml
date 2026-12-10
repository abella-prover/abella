(*
 * This file is part of Abella
 * Copyright (C) 2007-2009  Gacek
 * Copyright (C) 2013-2026  Inria
 * See LICENSE for licensing details.
 *)

let[@inline] curry f (x,y) = f x y
let[@inline] uncurry f x y = f (x,y)

let sorry exn =
  String.concat "\n"
    [ Printexc.to_string exn ; "" ;
      Printexc.get_backtrace () ; "" ;
      "Sorry for displaying a naked OCaml exception. An informative error" ;
      "message has not been designed for this situation." ;
      "To help improve Abella's error messages, please file a bug report at" ;
      "<https://github.com/abella-prover/abella/issues>" ]

let failwithf fmt = Printf.ksprintf failwith fmt

let[@inline] maybe_guard ?guard f =
  match guard with
  | None -> f
  | Some g -> g f

module Format = struct
  include Stdlib.Format

  let pp_print_commaspace ppf () =
    pp_print_string ppf "," ;
    pp_print_space ppf ()
end

module Option = struct
  include Stdlib.Option
  let wrap fn x =
    try Some (fn x) with _ -> None
  let return = some
  let fail = none
  let ( let* ) = bind
  let ( and* ) o1 o2 =
    match o1, o2 with
    | Some x, Some y -> Some (x, y)
    | None, _ | _, None -> None
end

module Result = struct
  include Stdlib.Result
  let wrap fn x =
    try Ok (fn x) with exn -> Error exn
  let wrap2 fn x y =
    try Ok (fn x y) with exn -> Error exn
  let wrap3 fn x y z =
    try Ok (fn x y z) with exn -> Error exn
  let wrap4 fn x y z w =
    try Ok (fn x y z w) with exn -> Error exn
  module Syntax = struct
    (* This module is already present in OCaml 5.4.0+, so
     * remove this shim when the ocaml minimum changes for Abella. *)
    let ( let* ) x f = bind x f
    let ( let+ ) x f = map f x
    let ( and* ) r1 r2 =
      match r1, r2 with
      | Ok x, Ok y -> Ok (x, y)
      | Error e, _
      | _, Error e -> Error e
    let ( and+ ) = ( and* )
  end
end

module String = struct
  include Stdlib.String

  let count str char =
    let count = ref 0 in
      String.iter (fun c -> if c = char then incr count) str ;
      !count
end

module List = struct
  include Stdlib.List

  let mem ?(cmp=(=)) elt list =
    let rec aux list =
      match list with
      | [] -> false
      | head::tail -> cmp elt head || aux tail
    in
    aux list

  let remove ?(cmp=(=)) elt list =
    let[@tail_mod_cons] rec aux list =
      match list with
      | [] -> []
      | head::tail when cmp elt head -> aux tail
      | head::tail -> head::(aux tail)
    in
    aux list

  let unique ?(cmp=(=)) list =
    let[@tail_mod_cons] rec aux list =
      match list with
      | [] -> []
      | head::tail -> head::(aux (remove ~cmp:cmp head tail))
    in
    aux list

  let is_unique ?(cmp=(=)) list =
    let rec aux list =
      match list with
      | [] -> true
      | head::tail -> not (mem ~cmp head tail) && aux tail
    in
    aux list

  let find_duplicate list =
    let rec aux list =
      match list with
      | [] -> None
      | head::tail when mem head tail -> Some head
      | _::tail -> aux tail
    in
    aux list

  let map ?guard f list = map (maybe_guard ?guard f) list

  let iter ?guard f list = iter (maybe_guard ?guard f) list

  let iteri ?guard f list =
    let f = maybe_guard ?guard f in
    let rec spin n = function
      | [] -> ()
      | x :: xs -> f n x ; spin (n + 1) xs
    in
    spin 0 list

  let iter_sep ~sep f list =
    let rec spin0 = function
      | [] -> ()
      | [x] -> f x
      | x :: xs -> f x ; spin1 xs
    and spin1 = function
      | [] -> ()
      | x :: xs -> sep () ; f x ; spin1 xs
    in
    spin0 list

  let find_all ?guard f list =
    filter (maybe_guard ?guard f) list

  let find_some ?guard f list =
    let f = maybe_guard ?guard f in
    let rec aux list =
      match list with
      | [] -> None
      | head::tail ->
          match f head with
          | Some v -> Some v
          | None -> aux tail
    in
    aux list

  let filter_map ?guard f list =
    let f = maybe_guard ?guard f in
    map Option.get (find_all Option.is_some (map f list))

  let rev_filter_map ?guard f list =
    let f = maybe_guard ?guard f in
    let rec spin u l =
      match l with
      | [] -> u
      | x :: l -> begin
          match f x with
          | None -> spin u l
          | Some x -> spin (x :: u) l
        end
    in
    spin [] list

  let flatten_map ?guard f list =
    let f = maybe_guard ?guard f in
    flatten (map f list)

  let remove_all ?guard f list =
    let f = maybe_guard ?guard f in
    find_all (fun x -> not (f x)) list

  let rec nth_or_last l i =
    match l with
    | [] -> None
    | [x] -> Some x
    | x :: rest ->
        if i = 0 then Some x else
        nth_or_last rest (i - 1)

  let minus ?(cmp=(=)) list1 list2 =
    remove_all (fun e -> mem ~cmp e list2) list1

  let intersect ?(cmp=(=)) list1 list2 =
    find_all (fun e -> mem ~cmp e list2) list1

  let[@tail_mod_cons] rec take n list =
    match list, n with
    | [], _ -> []
    | _, n when n <= 0 -> []
    | x::xs, n -> x::(take (n-1) xs)

  let remove_assocs to_remove alist =
    let[@tail_mod_cons] rec aux alist =
      match alist with
      | (a, b)::rest ->
          if mem a to_remove
          then aux rest
          else (a, b)::(aux rest)
      | [] -> []
    in
    aux alist

  let assoc_all ?(cmp=(=)) x list =
    let[@tail_mod_cons] rec aux list =
      match list with
      | [] -> []
      | (a, b)::tail when cmp x a -> b::(aux tail)
      | _::tail -> aux tail
    in
    aux list

  let remove_all_assoc ?(cmp=(=)) x list =
    let[@tail_mod_cons] rec aux list =
      match list with
      | [] -> []
      | (a, _b)::tail when cmp x a -> aux tail
      | head::tail -> head::(aux tail)
    in
    aux list

  let collate_assoc ?(cmp=(=)) alist =
    let rec spin finished ck cv = function
      | [] -> List.rev ((ck, List.rev cv) :: finished)
      | (nk, nv) :: rest ->
          if cmp ck nk
          then spin finished ck (nv :: cv) rest
          else spin ((ck, List.rev cv) :: finished) nk [nv] rest
    in
    match alist with
    | [] -> []
    | (nk, nv) :: rest -> spin [] nk [nv] rest

  let max list =
    let rec aux list m =
      match list with
      | [] -> m
      | head::tail -> aux tail (max head m)
    in
    aux list 0

  let rec distribute elt list =
    match list with
    | [] -> [[elt]]
    | head::tail -> (elt::list) ::
                    (map (fun x -> head::x) (distribute elt tail))

  (* Generate all permutations of all n element subsets of list *)
  let rec permute n list =
    if n = 0 then
      [[]]
    else
    match list with
    | [] -> []
    | head::tail ->
        (flatten_map (distribute head) (permute (n-1) tail))
        @ (permute n tail)

  (* Generate all n element subsets of list *)
  let rec choose n list =
    if n = 0 then
      [[]]
    else
    match list with
    | [] -> []
    | head::tail ->
        (map (fun t -> head::t) (choose (n-1) tail))
        @ (choose n tail)

  let[@tail_mod_cons] rec range a b =
    if a > b then
      []
    else
      a :: range (a+1) b

  let number list =
    let[@tail_mod_cons] rec aux i list =
      match list with
      | [] -> []
      | head::tail -> (i, head) :: (aux (i+1) tail)
    in
    aux 1 list

  let fold_left1 f list =
    match list with
    | x::xs -> fold_left f x xs
    | _ -> invalid_arg "Empty list"

  let rec drop n list =
    match list with
    | _x::xs when n > 0 -> drop (n-1) xs
    | _ -> list

  let drop_last n list = rev (drop n (rev list))
  let take_last n list = rev (take n (rev list))

  let rec last = function
    | [] -> invalid_arg "List.last"
    | [x] -> x
    | _ :: l -> last l

  let rev_map f list =
    let rec aux list acc =
      match list with
      | [] -> acc
      | x::xs -> aux xs (f x :: acc)
    in
    aux list []

  let rec rev_app xs ys =
    match xs with
    | [] -> ys
    | x::xs -> rev_app xs (x::ys)

  let replicate n x =
    let[@tail_mod_cons] rec aux = function
      | 0 -> []
      | i -> x :: aux (i-1)
    in
    aux n

  let map_fst f list =
    map (fun (x,y) -> (f x, y)) list

  let map_snd f list =
    map (fun (x,y) -> (x, f y)) list

  let[@tail_mod_cons] rec combine3 l1 l2 l3 =
    match l1, l2, l3 with
    | [], [], [] -> []
    | x::xs, y::ys, z::zs -> (x, y, z) :: (combine3 xs ys zs)
    | _ -> raise (Invalid_argument "List.combine3")

end

module Hashtbl = struct
  include Stdlib.Hashtbl

  let assign dest src =
    clear dest ;
    iter (fun a b -> add dest a b) src

end

(* let memoize fn = *)
(*   let memo = Hashtbl.create 3 in *)
(*   fun x -> *)
(*     try Hashtbl.find memo x *)
(*     with Not_found -> *)
(*       let res = fn x in *)
(*       Hashtbl.add memo x res ; *)
(*       res *)

module IntMap = Stdlib.Map.Make(Stdlib.Int)

module Json = Yojson.Safe

type pos = Lexing.position * Lexing.position
let ghost_pos : pos = (Lexing.dummy_pos, Lexing.dummy_pos)
type 'a wpos = { el : 'a ; pos : pos }
let get_el (wp : _ wpos) = wp.el

let string_of_position ((start, stop) : pos) =
  if start == Lexing.dummy_pos then "Unknown position"
  else if start.pos_lnum = stop.pos_lnum then
    Printf.sprintf "File %S, line %d, characters %d-%d"
      start.pos_fname start.pos_lnum
      (start.pos_cnum - start.pos_bol + 1)
      (stop.pos_cnum - stop.pos_bol + 1)
  else
    Printf.sprintf "File %S, line %d, character %d to line %d, character %d"
      start.pos_fname
      start.pos_lnum (start.pos_cnum - start.pos_bol + 1)
      stop.pos_lnum (stop.pos_cnum - stop.pos_bol + 1)

let failwithf_at ~pos fmt =
  if pos == ghost_pos || fst pos == Lexing.dummy_pos then
    failwithf fmt
  else
    failwithf ("%s\n" ^^ fmt) (string_of_position pos)

let json_of_position (lft, rgt : pos) : Json.t =
  let open Lexing in
  if ( lft = Lexing.dummy_pos
       || lft.pos_fname = ""
       || lft.pos_fname <> rgt.pos_fname )
  then `Null else
    `List [
      `Int lft.pos_cnum ;
      `Int lft.pos_bol ;
      `Int lft.pos_lnum ;
      `Int rgt.pos_cnum ;
      `Int rgt.pos_bol ;
      `Int rgt.pos_lnum ;
    ]

module Filename = struct
  include Stdlib.Filename

  let split =
    let rec elems bases fn =
      match fn with
      | "" -> bases
      | _ -> begin
          (* Stop at a fixed point of [dirname]: "/", "\\" and drive
             roots such as "C:\\" are their own dirname.  Comparing
             only against [dir_sep] misses the drive-root forms on
             Windows and loops forever.  The root itself contributes
             no component, matching the Unix behavior for "/". *)
          let parent = dirname fn in
          if parent = fn then bases
          else begin
            let bases = basename fn :: bases in
            if parent = "." then bases
            else (elems[@tailcall]) bases parent
          end
        end
    in
    let[@tail_mod_cons] rec collapse stack elems =
      match elems with
      | [] -> List.rev stack
      | x :: elems -> begin
          match x with
          | "." -> collapse stack elems
          | ".." -> begin
              match stack with
              | [] -> ".." :: collapse [] elems
              | _ :: stack -> collapse stack elems
            end
          | _ -> collapse (x :: stack) elems
        end
    in
    let at_least_dot = function
      | [] -> ["."]
      | l -> l
    in
    fun fn -> fn |> elems [] |> collapse [] |> at_least_dot

  let clean ?(sep=Filename.dir_sep) fn =
    String.concat sep (split fn)

  (* On Win32 without a long-path-aware manifest, paths over 260
     characters are rejected.  Rewriting a long path in extended
     form ("\\\\?\\C:\\...") lifts the limit.  This is only applied
     at actual open/stat call sites, never to stored path strings,
     so error messages keep the path the user wrote.  Cygwin goes
     through its own runtime layer and needs no rewriting. *)
  let long_path path =
    if not Sys.win32 || String.length path <= 240 then path
    else if String.starts_with ~prefix:"\\\\?\\" path then path
    else begin
      try
        let abs =
          if is_relative path then concat (Sys.getcwd ()) path
          else path
        in
        let path =
          String.map (fun c -> if c = '/' then '\\' else c) abs
        in
        if String.starts_with ~prefix:"\\\\" path then
          "\\\\?\\UNC\\" ^ String.sub path 2 (String.length path - 2)
        else if String.length path >= 3 && path.[1] = ':'
                && path.[2] = '\\'
        then "\\\\?\\" ^ path
        else path
      with Sys_error _ -> path
    end
  (* Default `abella` command: the prover beside the running binary.
     Shared by `abella_dep` and `abella_doc` so the candidate order
     stays in one place. *)
  let default_abella_command () =
    let dir = dirname Sys.executable_name in
    let candidates =
      if Sys.win32 then ["abella.exe" ; "abella" ; "abella.bc"]
      else ["abella" ; "abella.exe" ; "abella.bc"]
    in
    let paths = List.map (concat dir) candidates in
    match List.find_opt Sys.file_exists paths with
    | Some p -> p
    | None -> List.hd paths
end

(* Normalize CRLF/CR line endings to LF. *)
let normalize_newlines text =
  let buf = Buffer.create (String.length text) in
  let len = String.length text in
  let rec loop i =
    if i < len then begin
      if text.[i] = '\r' then begin
        Buffer.add_char buf '\n' ;
        loop (if i + 1 < len && text.[i + 1] = '\n' then i + 2 else i + 1)
      end else begin
        Buffer.add_char buf text.[i] ;
        loop (i + 1)
      end
    end
  in
  loop 0 ;
  Buffer.contents buf

let lexbuf_from_file filename =
  let contents =
    try
      let ch = open_in_bin (Filename.long_path filename) in
      Fun.protect ~finally:(fun () -> close_in ch) begin fun () ->
        let len = in_channel_length ch in
        really_input_string ch len
      end
    with
    | Sys_error msg ->
        failwithf "Cannot read file %S: %s" filename msg
    | End_of_file ->
        failwithf "Truncated file %S" filename
  in
  match Lexing.from_string contents with
  | lexbuf ->
      lexbuf.Lexing.lex_curr_p <- {
        lexbuf.Lexing.lex_curr_p with
        Lexing.pos_fname = filename } ;
      lexbuf
  | exception Sys_error msg ->
      failwithf "Cannot read file %S: %s" filename msg

module Xdg = struct
  open struct
    (* Create [dir] and any missing ancestors.  A single-level mkdir
       fails when an XDG variable points at a deep path whose parents
       do not exist yet, and the exists-check/mkdir pair races with
       other processes creating the same directory. *)
    let rec ensure_dir dir =
      if dir = "" then ()
      else if Sys.file_exists dir then
        if Sys.is_directory dir then ()
        else [%bug] "Not a directory: %s" dir
      else begin
        let parent = Filename.dirname dir in
        if parent <> dir && parent <> "" then ensure_dir parent ;
        try Sys.mkdir dir 0o755
        with Sys_error msg ->
          if Sys.file_exists dir && Sys.is_directory dir then ()
          else raise (Sys_error (msg ^ ": " ^ dir))
      end

    let ( / ) parent child =
      ensure_dir parent ;
      let child = Filename.concat parent child in
      ensure_dir child ;
      child

    let abella = "abella"

    let home =
      Sys.getenv_opt (if Sys.win32 then "USERPROFILE" else "HOME") |>
      Option.value ~default:""

    let win_default var fallback =
      (* [fallback] is a thunk: `home / ".cache"` creates directories,
         so it must not run when `%LOCALAPPDATA%` (or the XDG variable
         above) is set, nor when `USERPROFILE` is unset. *)
      if Sys.win32 then
        match Sys.getenv_opt var with
        | Some v -> v
        | None -> fallback ()
      else fallback ()

    let or_env var fallback =
      match Sys.getenv_opt var with
      | Some v -> v
      | None -> fallback ()

    (* These must stay lazy: both the defaults and the [ / ] operator
       create directories, which is not safe at module initialization
       time in a browser.  Each level is a thunk so an outer variable
       (e.g. `XDG_CACHE_HOME`) suppresses every directory-creating
       fallback beneath it. *)
    let xdg_cache_dir = lazy begin
      or_env "XDG_CACHE_HOME" (fun () ->
          win_default "LOCALAPPDATA" (fun () -> home / ".cache"))
    end
    let xdg_config_dir = lazy begin
      or_env "XDG_CONFIG_HOME" (fun () ->
          win_default "APPDATA" (fun () -> home / ".config"))
    end
    let xdg_state_dir = lazy begin
      or_env "XDG_STATE_HOME" (fun () ->
          win_default "LOCALAPPDATA" (fun () ->
              home / ".local" / "state"))
    end
  end

  let cache_dir   = lazy (Lazy.force xdg_cache_dir  / abella / "run")
  let config_dir  = lazy (Lazy.force xdg_config_dir / abella)
  let state_dir   = lazy (Lazy.force xdg_state_dir  / abella)
end
