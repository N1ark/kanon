(** Formatter for Kanon ([.knl] and [.kn]) files: parses into Ppxlib's AST while
    recording regular comments, prints with an 80-column margin matching the
    style of [modules/bool.kn] and [examples/], and verifies that re-parsing the
    output yields the exact same AST modulo locations. *)

open Ppxlib

let pf = Format.fprintf

type comment = Kanon_lexer.comment

(** {1 Infix word pre-scan}

    A [.kn] file may use word operators ([rem], [smod], [frem], ...) declared by
    [infix "word" = ...] in its sibling [.knl] file or the modules it uses. We
    scan those [.knl] files for [infix "word"] declarations before lexing. *)

let scan_infix_words_in_string s =
  let len = String.length s in
  let is_word w =
    w <> ""
    && (match w.[0] with 'a' .. 'z' -> true | _ -> false)
    && String.for_all
         (function
           | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
           | _ -> false)
         w
  in
  let rec skip_ws i =
    if i < len && match s.[i] with ' ' | '\t' | '\r' | '\n' -> true | _ -> false
    then skip_ws (i + 1)
    else i
  in
  let rec skip_comment depth i =
    if i + 1 >= len then len
    else if s.[i] = '(' && s.[i + 1] = '*' then skip_comment (depth + 1) (i + 2)
    else if s.[i] = '*' && s.[i + 1] = ')' then
      if depth = 1 then i + 2 else skip_comment (depth - 1) (i + 2)
    else skip_comment depth (i + 1)
  in
  let read_string i =
    if i < len && s.[i] = '"' then
      let j = ref (i + 1) in
      while !j < len && s.[!j] <> '"' && s.[!j] <> '\n' do
        incr j
      done;
      if !j < len && s.[!j] = '"' then
        Some (String.sub s (i + 1) (!j - i - 1), !j + 1)
      else None
    else None
  in
  let matches_kw i kw =
    let k = String.length kw in
    i + k <= len
    && String.sub s i k = kw
    && (i = 0
       ||
       match s.[i - 1] with
       | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> false
       | _ -> true)
    && (i + k = len
       ||
       match s.[i + k] with
       | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> false
       | _ -> true)
  in
  let uses = ref [] in
  let words = ref [] in
  let rec go i =
    if i >= len then ()
    else if i + 1 < len && s.[i] = '(' && s.[i + 1] = '*' then
      go (skip_comment 1 (i + 2))
    else if s.[i] = '"' then
      match read_string i with Some (_, j) -> go j | None -> go (i + 1)
    else if matches_kw i "infix" then (
      let j = skip_ws (i + 5) in
      match read_string j with
      | Some (op, k) ->
          if is_word op then words := op :: !words;
          go k
      | None -> go (i + 5))
    else if matches_kw i "use" then (
      let j = skip_ws (i + 3) in
      let j = if matches_kw j "builtin" then skip_ws (j + 7) else j in
      match read_string j with
      | Some (m, k) ->
          uses := m :: !uses;
          go k
      | None -> go (i + 3))
    else go (i + 1)
  in
  go 0;
  (List.rev !words, List.rev !uses)

let collect_infix_words_for_file file =
  let seen = Hashtbl.create 16 in
  let words = ref [] in
  let rec visit_knl f =
    let cf = Loader.canonical f in
    if not (Hashtbl.mem seen cf) then (
      Hashtbl.add seen cf ();
      if Sys.file_exists f then (
        let s = In_channel.with_open_bin f In_channel.input_all in
        let ws, us = scan_infix_words_in_string s in
        words := ws @ !words;
        let dir = Filename.dirname f in
        List.iter
          (fun m ->
            let knl =
              if Filename.is_relative m then Filename.concat dir (m ^ ".knl")
              else m ^ ".knl"
            in
            visit_knl knl)
          us))
  in
  if Filename.check_suffix file ".kn" then (
    let knl = Filename.chop_suffix file ".kn" ^ ".knl" in
    visit_knl knl;
    (* Also scan sibling .knl files in parent/same dirs for [analyses/*.kn] *)
    let dir = Filename.dirname file in
    let parent_lang = Filename.concat (Filename.dirname dir) "language.knl" in
    if Sys.file_exists parent_lang then visit_knl parent_lang)
  else if Filename.check_suffix file ".knl" then (
    if Sys.file_exists file then (
      let s = In_channel.with_open_bin file In_channel.input_all in
      let _, us = scan_infix_words_in_string s in
      let dir = Filename.dirname file in
      List.iter
        (fun m ->
          let knl =
            if Filename.is_relative m then Filename.concat dir (m ^ ".knl")
            else m ^ ".knl"
          in
          visit_knl knl)
        us));
  List.sort_uniq compare !words

let with_infix_words words f =
  let saved = Hashtbl.copy Syntax.infix_words in
  Hashtbl.clear Syntax.infix_words;
  List.iter (fun w -> Hashtbl.replace Syntax.infix_words w ()) words;
  Fun.protect
    ~finally:(fun () ->
      Hashtbl.clear Syntax.infix_words;
      Hashtbl.iter (Hashtbl.replace Syntax.infix_words) saved)
    f

let parse_with_comments ~file ~words s =
  with_infix_words words (fun () ->
      let acc = ref [] in
      Kanon_lexer.comments := Some acc;
      Fun.protect
        ~finally:(fun () -> Kanon_lexer.comments := None)
        (fun () ->
          let ast = Check.parse_string ~file s in
          (ast, List.rev !acc)))

(** {1 AST comparison modulo locations} *)

let strip_locs =
  object
    inherit Ast_traverse.map
    method! location _ = Location.none
  end

let ast_equal a b = strip_locs#structure a = strip_locs#structure b

(** {1 Helpers on Ppxlib AST produced by [Kanon_parser]} *)

let lid_name (l : Longident.t) =
  match l with
  | Lident s -> s
  | Ldot (Lident m, s) -> m ^ "." ^ s
  | _ -> String.concat "." (Longident.flatten_exn l)

let find_attr name (attrs : attributes) =
  List.find_opt (fun (a : attribute) -> a.attr_name.txt = name) attrs

let has_attr name attrs = Option.is_some (find_attr name attrs)

let drop_attrs names (attrs : attributes) =
  List.filter (fun (a : attribute) -> not (List.mem a.attr_name.txt names)) attrs

let attr_expr (a : attribute) =
  match a.attr_payload with
  | PStr [ { pstr_desc = Pstr_eval (e, _); _ } ] -> Some e
  | _ -> None

let attr_strings (a : attribute) =
  match attr_expr a with
  | None -> []
  | Some { pexp_desc = Pexp_constant (Pconst_string (s, _, _)); _ } -> [ s ]
  | Some { pexp_desc = Pexp_tuple es; _ } ->
      List.filter_map
        (function
          | { pexp_desc = Pexp_constant (Pconst_string (s, _, _)); _ } -> Some s
          | _ -> None)
        es
  | Some _ -> []

let attr_int (a : attribute) =
  match attr_expr a with
  | Some { pexp_desc = Pexp_constant (Pconst_integer (s, _)); _ } ->
      Some (int_of_string s)
  | _ -> None

let attr_ident (a : attribute) =
  match attr_expr a with
  | Some { pexp_desc = Pexp_ident { txt; _ }; _ } -> Some (lid_name txt)
  | _ -> None

let attr_doc attrs =
  match find_attr "ocaml.doc" attrs with
  | Some a -> ( match attr_strings a with [ s ] -> Some s | _ -> None)
  | None -> None

let needs_quotes_for_attr name s =
  match name with
  | "unit" | "zero" | "absorb" | "fold" | "get" | "lean_heartbeats" ->
      s = ""
      || not
           (String.for_all
              (function
                | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '.' | '\'' ->
                    true
                | _ -> false)
              s)
  | _ -> true

let pp_attr_arg name ft s =
  if needs_quotes_for_attr name s then pf ft "\"%s\"" s else pf ft "%s" s

let pp_decl_attr ft (a : attribute) =
  match attr_strings a with
  | [] -> pf ft "[@@%s]" a.attr_name.txt
  | ss ->
      pf ft "@[<hov 2>[@@%s@ %a]@]" a.attr_name.txt
        (Format.pp_print_list ~pp_sep:(fun ft () -> pf ft "@ ")
           (pp_attr_arg a.attr_name.txt))
        ss

let pp_decl_attrs ft attrs =
  List.iter (fun a -> pf ft "@ %a" pp_decl_attr a) attrs

let pp_mod_attr ft (a : attribute) =
  match attr_strings a with
  | [] -> pf ft "[@@@@@@%s]" a.attr_name.txt
  | ss ->
      pf ft "[@@@@@@%s %s]" a.attr_name.txt
        (String.concat " " (List.map (fun s -> "\"" ^ s ^ "\"") ss))

let pp_doc ft doc =
  let lines = String.split_on_char '\n' doc in
  match lines with
  | [ l ] -> pf ft "(** %s *)@." l
  | _ ->
      pf ft "(** %s *)@."
        (String.concat "\n"
           (List.mapi
              (fun i l ->
                if i = 0 then l
                else if String.trim l = "" then ""
                else "    " ^ String.trim l)
              lines))

(** {1 Comment cursor} *)

type comment_state = {
  mutable rest : comment list;
  mutable last_line : int;
}

let make_comments cs = { rest = cs; last_line = 0 }

let emit_comment_text ft (c : comment) =
  let lines = String.split_on_char '\n' c.text in
  match lines with
  | [ single ] -> pf ft "%s" single
  | first :: tail ->
      (* Preserve internal relative indentation of multi-line comments *)
      let col = c.start_pos.pos_cnum - c.start_pos.pos_bol in
      pf ft "%s" first;
      List.iter
        (fun l ->
          let trimmed_prefix =
            let n = min col (String.length l) in
            let rec spaces i =
              if i < n && l.[i] = ' ' then spaces (i + 1) else i
            in
            let k = spaces 0 in
            String.sub l k (String.length l - k)
          in
          if String.trim l = "" then pf ft "@."
          else pf ft "@\n%s" trimmed_prefix)
        tail
  | [] -> ()

let emit_comments_before ?(top = false) cs ft pos =
  let rec go emitted_any =
    match cs.rest with
    | c :: tl when c.start_pos.pos_cnum < pos.Lexing.pos_cnum ->
        cs.rest <- tl;
        if top && cs.last_line > 0 && c.start_pos.pos_lnum - cs.last_line > 1
        then pf ft "@.";
        emit_comment_text ft c;
        pf ft "@.";
        cs.last_line <- c.end_pos.pos_lnum;
        go true
    | _ -> emitted_any
  in
  go false

let emit_inner_comments_before cs ft pos =
  let rec go () =
    match cs.rest with
    | c :: tl when c.start_pos.pos_cnum < pos.Lexing.pos_cnum ->
        cs.rest <- tl;
        emit_comment_text ft c;
        pf ft "@ ";
        cs.last_line <- c.end_pos.pos_lnum;
        go ()
    | _ -> ()
  in
  go ()

let emit_trailing_comments cs ft =
  List.iter
    (fun (c : comment) ->
      if cs.last_line > 0 && c.start_pos.pos_lnum - cs.last_line > 1 then
        pf ft "@.";
      emit_comment_text ft c;
      pf ft "@.";
      cs.last_line <- c.end_pos.pos_lnum)
    cs.rest;
  cs.rest <- []

(** {1 Operator classification & precedence} *)

let is_infix_op words sym =
  if Hashtbl.mem words sym then true
  else
    match sym with
    | "||" | "&&" | "=" | "<>" | "+" | "-" | "*" -> true
    | s when s <> "" -> (
        match s.[0] with
        | '=' | '<' | '>' | '|' | '&' | '$' | '!' | '@' | '^' | '+' | '-'
        | '*' | '/' | '%' | '\128' .. '\255' ->
            true
        | _ -> false)
    | _ -> false

let is_prefix_op sym =
  sym <> ""
  &&
  match sym.[0] with
  | '!' | '~' | '?' -> sym <> "!=" && sym <> "~-"
  | _ -> false

(* Precedence and associativity matching [kanon_parser.mly]:
   (prec, `Left | `Right) *)
let infix_prec words sym =
  if Hashtbl.mem words sym then (9, `Left)
  else
    match sym with
    | "||" -> (3, `Right)
    | "&&" -> (4, `Right)
    | "=" | "<>" -> (5, `Left)
    | "+" | "-" -> (8, `Left)
    | "*" -> (9, `Left)
    | s when s <> "" -> (
        match s.[0] with
        | '=' | '<' | '>' | '|' | '&' | '$' | '!' | '\128' .. '\255' ->
            (5, `Left)
        | '@' | '^' -> (6, `Right)
        | '+' | '-' -> (8, `Left)
        | '*' when String.length s > 1 && s.[1] = '*' -> (10, `Right)
        | '*' | '/' | '%' -> (9, `Left)
        | _ -> (9, `Left))
    | _ -> (9, `Left)

(** {1 Types and sort annotations} *)

let rec pp_typ ?(prec = 0) ft (t : core_type) =
  match find_attr "kanon.sort" t.ptyp_attributes with
  | Some a -> (
      match attr_expr a with
      | Some e -> pp_expr_no_comments ft e
      | None -> pf ft "t")
  | None -> (
      match t.ptyp_desc with
      | Ptyp_constr ({ txt; _ }, []) -> pf ft "%s" (lid_name txt)
      | Ptyp_constr ({ txt; _ }, [ arg ]) ->
          pf ft "%a %s" (pp_typ ~prec:2) arg (lid_name txt)
      | Ptyp_tuple ts ->
          let p ft =
            Format.pp_print_list
              ~pp_sep:(fun ft () -> pf ft " *@ ")
              (pp_typ ~prec:2) ft ts
          in
          if prec >= 2 then pf ft "(%t)" p else pf ft "@[<hov 2>%t@]" p
      | Ptyp_arrow (Nolabel, a, b) ->
          let p ft =
            pf ft "%a ->@ %a" (pp_typ ~prec:1) a (pp_typ ~prec:0) b
          in
          if prec >= 1 then pf ft "(%t)" p else pf ft "@[<hov 2>%t@]" p
      | _ -> Pprintast.core_type ft t)

(** {1 Expressions} *)

and expr_prec words (e : expression) =
  match e.pexp_desc with
  | Pexp_let _ | Pexp_match _ | Pexp_ifthenelse _ -> 0
  | Pexp_sequence _ -> 1
  | Pexp_tuple _ -> 2
  | Pexp_constant (Pconst_integer (s, None)) when s <> "" && s.[0] = '-' -> 11
  | Pexp_apply ({ pexp_desc = Pexp_ident { txt = Lident op; _ }; _ }, args) -> (
      let k =
        Option.value ~default:0
          (Option.bind (find_attr "op_params" e.pexp_attributes) attr_int)
      in
      let n = List.length args - k in
      if n = 2 && is_infix_op words op then fst (infix_prec words op)
      else if n = 1 && (op = "~-" || op = "not") then 11
      else if n = 1 && is_prefix_op op then 13
      else 12)
  | Pexp_apply _ | Pexp_construct (_, Some _) | Pexp_assert _ -> (
      match e.pexp_desc with
      | Pexp_construct ({ txt = Lident "::"; _ }, Some _) ->
          if Option.is_some (is_list_expr e) then 13 else 7
      | _ -> 12)
  | _ -> 13

and is_open_expr (e : expression) =
  match e.pexp_desc with
  | Pexp_let _ | Pexp_match _ | Pexp_ifthenelse _ -> true
  | _ -> false

and is_list_expr (e : expression) =
  match e.pexp_desc with
  | Pexp_construct ({ txt = Lident "[]"; _ }, None) -> Some []
  | Pexp_construct
      ( { txt = Lident "::"; _ },
        Some { pexp_desc = Pexp_tuple [ h; tl ]; _ } ) ->
      Option.map (fun l -> h :: l) (is_list_expr tl)
  | _ -> None

and extract_params_and_body (e : expression) =
  match e.pexp_desc with
  | Pexp_function (ps, ret, Pfunction_body body) ->
      let ps =
        List.map
          (fun (p : function_param) ->
            match p.pparam_desc with
            | Pparam_val
                ( Nolabel,
                  None,
                  {
                    ppat_desc =
                      Ppat_constraint
                        ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, t);
                    _;
                  } ) ->
                (x, t)
            | _ -> ("_", { ptyp_desc = Ptyp_any; ptyp_loc = Location.none; ptyp_loc_stack = []; ptyp_attributes = [] }))
          ps
      in
      let ret =
        match ret with Some (Pconstraint t) -> Some t | _ -> None
      in
      (ps, ret, body)
  | _ -> ([], None, e)

and group_params ps =
  let same_ty (t1 : core_type) (t2 : core_type) =
    strip_locs#core_type t1 = strip_locs#core_type t2
  in
  let rec go acc = function
    | [] -> List.rev acc
    | (x, t) :: rest -> (
        match acc with
        | (xs, t') :: acc_tl when same_ty t t' -> go ((xs @ [ x ], t') :: acc_tl) rest
        | _ -> go (([ x ], t) :: acc) rest)
  in
  go [] ps

and pp_param_groups ft ps =
  List.iter
    (fun (xs, t) ->
      pf ft "@ @[<hov 2>(%s :@ %a)@]" (String.concat " " xs) (pp_typ ~prec:0) t)
    (group_params ps)

and pp_expr_no_comments ft e =
  pp_expr ~words:(Hashtbl.create 1) ~cs:(make_comments []) ~prec:0 ft e

and pp_expr ~words ~cs ~prec ft (e : expression) =
  pp_expr' ~words ~cs ~in_match_arm:false ~trail:"" ~prec ft e

and pp_expr_arm ~words ~cs ~prec ft (e : expression) =
  pp_expr' ~words ~cs ~in_match_arm:true ~trail:"" ~prec ft e

and pp_expr_guard ~words ~cs ft (e : expression) =
  pp_expr' ~words ~cs ~in_match_arm:false ~trail:" ->" ~prec:0 ft e

and pp_expr' ~words ~cs ~in_match_arm ~trail ~prec ft (e : expression) =
  let ep = expr_prec words e in
  let need_parens =
    ep < prec
    || (in_match_arm
       &&
       match e.pexp_desc with
       | Pexp_match _ -> true
       | _ -> false)
  in
  let trail_handled = ref false in
  let wrap cond f =
    if cond then (
      trail_handled := true;
      pf ft "@[<hv 1>(%t)%s@]" f trail)
    else (
      f ft;
      if not !trail_handled && trail <> "" then pf ft "%s" trail)
  in
  wrap need_parens (fun ft ->
      match e.pexp_desc with
      | Pexp_ident { txt; _ } -> pf ft "%s" (lid_name txt)
      | Pexp_constant (Pconst_integer (s, None)) -> pf ft "%s" s
      | Pexp_constant (Pconst_string (s, _, _)) -> pf ft "\"%s\"" s
      | Pexp_construct ({ txt = Lident "()"; _ }, None) -> pf ft "()"
      | Pexp_construct ({ txt = Lident ("true" | "false" as b); _ }, None) ->
          pf ft "%s" b
      | Pexp_construct ({ txt = Lident "[]"; _ }, None) -> pf ft "[]"
      | Pexp_construct ({ txt = Lident "::"; _ }, Some _)
        when Option.is_some (is_list_expr e) ->
          let es = Option.get (is_list_expr e) in
          pf ft "@[<hov 2>[ %a ]@]"
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft ";@ ")
               (pp_expr ~words ~cs ~prec:3))
            es
      | Pexp_construct
          ( { txt = Lident "::"; _ },
            Some { pexp_desc = Pexp_tuple [ h; tl ]; _ } ) ->
          pf ft "@[<hov 2>%a ::@ %a@]"
            (pp_expr ~words ~cs ~prec:8) h
            (pp_expr ~words ~cs ~prec:7) tl
      | Pexp_construct ({ txt; _ }, None) -> pf ft "%s" (lid_name txt)
      | Pexp_construct ({ txt; _ }, Some arg) ->
          pf ft "@[<hov 2>%s@ %a@]" (lid_name txt)
            (pp_expr ~words ~cs ~prec:13) arg
      | Pexp_tuple es ->
          pf ft "@[<hov 2>%a@]"
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft ",@ ")
               (pp_expr ~words ~cs ~prec:3))
            es
      | Pexp_array [] -> pf ft "[||]"
      | Pexp_array es ->
          pf ft "@[<hov 2>[| %a |]@]"
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft ";@ ")
               (pp_expr ~words ~cs ~prec:3))
            es
      | Pexp_record (fs, None) ->
          pf ft "@[<hov 2>{ %a }@]"
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft ";@ ")
               (fun ft ({ txt; _ }, v) ->
                 pf ft "@[<hov 2>%s =@ %a@]" (lid_name txt)
                   (pp_expr ~words ~cs ~prec:2) v))
            fs
      | Pexp_field (a, { txt; _ }) ->
          pf ft "%a.%s" (pp_expr ~words ~cs ~prec:13) a (lid_name txt)
      | Pexp_assert a ->
          pf ft "@[<hov 2>assert@ %a@]" (pp_expr ~words ~cs ~prec:13) a
      | Pexp_constraint (a, t) -> (
          match find_attr "kanon.sortexpr" e.pexp_attributes with
          | Some sa -> (
              match attr_expr sa with
              | Some se ->
                  pf ft "@[<hov 2>(%a :@ %a)@]"
                    (pp_expr ~words ~cs ~prec:0) a
                    (pp_expr ~words ~cs ~prec:3) se
              | None ->
                  pf ft "@[<hov 2>(%a :@ %a)@]"
                    (pp_expr ~words ~cs ~prec:0) a
                    (pp_typ ~prec:0) t)
          | None ->
              pf ft "@[<hov 2>(%a :@ %a)@]"
                (pp_expr ~words ~cs ~prec:0) a
                (pp_typ ~prec:0) t)
      | Pexp_extension
          ( { txt = "kanon.sort"; _ },
            PStr
              [
                { pstr_desc = Pstr_eval (a, _); _ };
                { pstr_desc = Pstr_eval (s, _); _ };
              ] ) ->
          pf ft "@[<hov 2>(%a :@ %a)@]"
            (pp_expr ~words ~cs ~prec:0) a
            (pp_expr ~words ~cs ~prec:3) s
      | Pexp_sequence (a, b) ->
          pf ft "@[<v>%a;@ %a@]"
            (pp_expr ~words ~cs ~prec:2) a
            (pp_expr' ~words ~cs ~in_match_arm ~trail:"" ~prec:1) b
      | Pexp_apply ({ pexp_desc = Pexp_ident { txt = Lident op; _ }; _ }, args)
        -> (
          let is_assoc_op = function
            | "||" | "&&" | "+" | "*" | "++" | "&" | "|||" | "^" | "+." | "*." ->
                true
            | _ -> false
          in
          let infix_parts (x : expression) =
            match x.pexp_desc with
            | Pexp_apply
                ({ pexp_desc = Pexp_ident { txt = Lident o; _ }; _ }, rargs) -> (
                let r = List.map snd rargs in
                let k =
                  Option.value ~default:0
                    (Option.bind
                       (find_attr "op_params" x.pexp_attributes)
                       attr_int)
                in
                let ps = List.filteri (fun i _ -> i < k) r in
                let ops = List.filteri (fun i _ -> i >= k) r in
                match ops with
                | [ l; r ] when is_infix_op words o -> Some (o, ps, l, r)
                | _ -> None)
            | _ -> None
          in
          let raw_args = List.map snd args in
          let k =
            Option.value ~default:0
              (Option.bind (find_attr "op_params" e.pexp_attributes) attr_int)
          in
          let ps = List.filteri (fun i _ -> i < k) raw_args in
          let ops = List.filteri (fun i _ -> i >= k) raw_args in
          match ops with
          | [ a; b ] when is_infix_op words op ->
              let p, assoc = infix_prec words op in
              if ps = [] && is_assoc_op op then
                (* Flatten consecutive chains of the same associative operator
                   so [a && b && c] aligns cleanly without a staircase. *)
                let rec collect (x : expression) =
                  match infix_parts x with
                  | Some (o, [], l, r) when o = op ->
                      if assoc = `Left then collect l @ [ r ]
                      else l :: collect r
                  | _ -> [ x ]
                in
                let items =
                  if assoc = `Left then collect a @ [ b ] else a :: collect b
                in
                let last_idx = List.length items - 1 in
                trail_handled := true;
                pf ft "@[<hov 0>%a%s@]"
                  (fun ft items ->
                    List.iteri
                      (fun i item ->
                        if i > 0 then pf ft "@ %s " op;
                        let item_prec =
                          if
                            i = last_idx
                            && (op = "||" || op = "&&")
                            && is_open_expr item
                            && not in_match_arm
                          then 0
                          else p + 1
                        in
                        if i = last_idx then
                          pp_expr' ~words ~cs ~in_match_arm ~trail:""
                            ~prec:item_prec ft item
                        else pp_expr ~words ~cs ~prec:item_prec ft item)
                      items)
                  items trail
              else
                let lp, rp =
                  match assoc with
                  | `Left -> (p, p + 1)
                  | `Right -> (p + 1, p)
                in
                (* Keep explicit parens around mixed or non-associative same-prec
                   left operands like [(l + r) - l], [(l - r) - l], [(x +[c] a) + b]. *)
                let lp =
                  match infix_parts a with
                  | Some (lo, lps, _, _)
                    when fst (infix_prec words lo) = p
                         && (lo <> op || (not (is_assoc_op op)) || ps <> [] || lps <> [])
                    ->
                      p + 1
                  | _ -> lp
                in
                let rp =
                  if (op = "||" || op = "&&") && is_open_expr b && not in_match_arm
                  then 0
                  else rp
                in
                let pp_op ft =
                  match ps with
                  | [] -> pf ft "%s" op
                  | _ ->
                      pf ft "%s[%a]" op
                        (Format.pp_print_list
                           ~pp_sep:(fun ft () -> pf ft ",@ ")
                           (pp_expr ~words ~cs ~prec:3))
                        ps
                in
                pf ft "@[<hov 2>%a@ %t %a@]"
                  (pp_expr ~words ~cs ~prec:lp) a
                  pp_op
                  (pp_expr' ~words ~cs ~in_match_arm ~trail:"" ~prec:rp) b
          | [ a ] when k = 0 && op = "~-" ->
              pf ft "-%a" (pp_expr ~words ~cs ~prec:11) a
          | [ a ] when k = 0 && op = "not" ->
              pf ft "@[<hov 2>not@ %a@]" (pp_expr ~words ~cs ~prec:13) a
          | [ a ] when k = 0 && is_prefix_op op ->
              pf ft "%s%a" op (pp_expr ~words ~cs ~prec:13) a
          | _ ->
              pf ft "@[<hov 2>%s@ %a@]" op
                (Format.pp_print_list
                   ~pp_sep:(fun ft () -> pf ft "@ ")
                   (pp_expr ~words ~cs ~prec:13))
                raw_args)
      | Pexp_apply (fn_e, args) ->
          pf ft "@[<hov 2>%a@ %a@]"
            (pp_expr ~words ~cs ~prec:13) fn_e
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft "@ ")
               (fun ft (_, a) -> pp_expr ~words ~cs ~prec:13 ft a))
            args
      | Pexp_let (Nonrecursive, [ vb ], body) ->
          emit_inner_comments_before cs ft e.pexp_loc.loc_start;
          let ps, ret, rhs = extract_params_and_body vb.pvb_expr in
          let ret =
            match (ret, vb.pvb_constraint) with
            | Some t, _ -> Some t
            | None, Some (Pvc_constraint { typ; _ }) -> Some typ
            | _ -> None
          in
          let pp_lhs ft =
            match (ps, ret) with
            | [], None -> pp_pat ~words ~cs ~prec:0 ft vb.pvb_pat
            | [], Some t ->
                pf ft "%a : %a" (pp_pat ~words ~cs ~prec:0) vb.pvb_pat
                  (pp_typ ~prec:0) t
            | _, None ->
                pf ft "%a%a" (pp_pat ~words ~cs ~prec:0) vb.pvb_pat
                  pp_param_groups ps
            | _, Some t ->
                pf ft "%a%a : %a" (pp_pat ~words ~cs ~prec:0) vb.pvb_pat
                  pp_param_groups ps (pp_typ ~prec:0) t
          in
          let rhs_needs_parens =
            match rhs.pexp_desc with Pexp_match _ -> true | _ -> false
          in
          pf ft "@[<v>@[<hv>@[<hv 2>@[<hov 2>let %t =@]@ %t@]@ in@]@ %a@]" pp_lhs
            (fun ft ->
              if rhs_needs_parens then
                pf ft "@[<hv 1>(%a)@]" (pp_expr ~words ~cs ~prec:0) rhs
              else pp_expr ~words ~cs ~prec:0 ft rhs)
            (pp_expr' ~words ~cs ~in_match_arm ~trail:"" ~prec:0) body
      | Pexp_ifthenelse (c, t, Some f) ->
          emit_inner_comments_before cs ft e.pexp_loc.loc_start;
          let rec collect_if (c, t, f) =
            match f.pexp_desc with
            | Pexp_ifthenelse (c2, t2, Some f2) ->
                let branches, final = collect_if (c2, t2, f2) in
                ((c, t) :: branches, final)
            | _ -> ([ (c, t) ], f)
          in
          let branches, final = collect_if (c, t, f) in
          let pp_branch ~is_else ft b =
            let needs_parens =
              match b.pexp_desc with
              | Pexp_match _ -> (not is_else) || in_match_arm
              | _ -> false
            in
            if needs_parens then
              pf ft "@[<hv 1>(%a)@]" (pp_expr ~words ~cs ~prec:0) b
            else pp_expr' ~words ~cs ~in_match_arm ~trail:"" ~prec:0 ft b
          in
          (match branches with
          | [ (c1, t1) ] ->
              pf ft "@[<hv>@[<hv 2>if %a then@ %a@]@ @[<hv 2>else@ %a@]@]"
                (pp_expr ~words ~cs ~prec:0) c1
                (pp_branch ~is_else:false) t1
                (pp_branch ~is_else:true) final
          | _ ->
              pf ft "@[<v>%a@ @[<hv 2>else@ %a@]@]"
                (fun ft bs ->
                  List.iteri
                    (fun i (ci, ti) ->
                      if i > 0 then pf ft "@ ";
                      pf ft "@[<hv 2>%s %a then@ %a@]"
                        (if i = 0 then "if" else "else if")
                        (pp_expr ~words ~cs ~prec:0) ci
                        (pp_branch ~is_else:false) ti)
                    bs)
                branches
                (pp_branch ~is_else:true) final)
      | Pexp_match (scrut, cases) ->
          emit_inner_comments_before cs ft e.pexp_loc.loc_start;
          pf ft "@[<v>match %a with@ %a@]"
            (pp_expr ~words ~cs ~prec:0) scrut
            (pp_cases ~words ~cs) cases
      | _ -> Pprintast.expression ft e)

(** {1 Patterns} *)

and is_list_pat (p : pattern) =
  match p.ppat_desc with
  | Ppat_construct ({ txt = Lident "[]"; _ }, None) -> Some []
  | Ppat_construct
      ( { txt = Lident "::"; _ },
        Some (_, { ppat_desc = Ppat_tuple [ h; tl ]; _ }) ) ->
      Option.map (fun l -> h :: l) (is_list_pat tl)
  | _ -> None

and pat_prec words (p : pattern) =
  match p.ppat_desc with
  | Ppat_alias _ -> 0
  | Ppat_or _ -> 1
  | Ppat_tuple _ -> 2
  | Ppat_constant (Pconst_integer (s, None)) when s <> "" && s.[0] = '-' -> 11
  | Ppat_construct ({ txt = Lident "::"; _ }, Some _) ->
      if Option.is_some (is_list_pat p) then 13 else 7
  | Ppat_construct ({ txt = Lident "#"; _ }, Some _) -> 13
  | Ppat_construct ({ txt = Lident op; _ }, Some (_, arg)) -> (
      let k =
        Option.value ~default:0
          (Option.bind (find_attr "op_params" p.ppat_attributes) attr_int)
      in
      let args =
        match arg.ppat_desc with Ppat_tuple l -> l | _ -> [ arg ]
      in
      let n = List.length args - k in
      if n = 2 && is_infix_op words op then fst (infix_prec words op)
      else if n = 1 && (op = "~-" || op = "not") then 11
      else if n = 1 && is_prefix_op op then 13
      else 12)
  | _ -> 13

and pp_pat ~words ~cs ~prec ft (p : pattern) =
  pp_pat' ~words ~cs ~top_tuple:false ~prec ft p

and pp_pat_top ~words ~cs ft (p : pattern) =
  pp_pat' ~words ~cs ~top_tuple:true ~prec:0 ft p

and pp_pat' ~words ~cs ~top_tuple ~prec ft (p : pattern) =
  let pp = pat_prec words p in
  let need_parens =
    if top_tuple && (pp = 1 || pp = 2) then false else pp < prec
  in
  let wrap cond f =
    if cond then pf ft "@[<hov 1>(%t)@]" f else f ft
  in
  let extra_attrs = drop_attrs [ "r"; "op_params" ] p.ppat_attributes in
  let inner ft =
    match p.ppat_desc with
    | Ppat_any -> pf ft "_"
    | Ppat_var { txt; _ } -> pf ft "%s" txt
    | Ppat_constant (Pconst_integer (s, None)) -> pf ft "%s" s
    | Ppat_alias (q, { txt; _ }) ->
        pf ft "@[<hov 2>%a@ as %s@]" (pp_pat ~words ~cs ~prec:1) q txt
    | Ppat_or (a, b) ->
        pf ft "@[<hov 2>%a@ | %a@]"
          (pp_pat ~words ~cs ~prec:1) a
          (pp_pat ~words ~cs ~prec:2) b
    | Ppat_tuple ps ->
        pf ft "@[<hov 2>%a@]"
          (Format.pp_print_list
             ~pp_sep:(fun ft () -> pf ft ",@ ")
             (pp_pat ~words ~cs ~prec:3))
          ps
    | Ppat_constraint (q, t) ->
        pf ft "@[<hov 2>(%a :@ %a)@]"
          (pp_pat ~words ~cs ~prec:0) q
          (pp_typ ~prec:0) t
    | Ppat_record (fs, closed) ->
        pf ft "@[<hov 2>{ %a%s }@]"
          (Format.pp_print_list
             ~pp_sep:(fun ft () -> pf ft ";@ ")
             (fun ft ({ txt; _ }, q) ->
               pf ft "@[<hov 2>%s =@ %a@]" (lid_name txt)
                 (pp_pat ~words ~cs ~prec:0) q))
          fs
          (match closed with Open -> "; _" | Closed -> "")
    | Ppat_construct ({ txt = Lident "()"; _ }, None) -> pf ft "()"
    | Ppat_construct ({ txt = Lident ("true" | "false" as b); _ }, None) ->
        pf ft "%s" b
    | Ppat_construct ({ txt = Lident "[]"; _ }, None) -> pf ft "[]"
    | Ppat_construct ({ txt = Lident "::"; _ }, Some _)
      when Option.is_some (is_list_pat p) ->
        let ps = Option.get (is_list_pat p) in
        pf ft "@[<hov 2>[ %a ]@]"
          (Format.pp_print_list
             ~pp_sep:(fun ft () -> pf ft ";@ ")
             (pp_pat ~words ~cs ~prec:0))
          ps
    | Ppat_construct
        ( { txt = Lident "::"; _ },
          Some (_, { ppat_desc = Ppat_tuple [ h; tl ]; _ }) ) ->
        pf ft "@[<hov 2>%a ::@ %a@]"
          (pp_pat ~words ~cs ~prec:8) h
          (pp_pat ~words ~cs ~prec:7) tl
    | Ppat_construct ({ txt = Lident "#"; _ }, Some (_, arg)) -> (
        match arg.ppat_desc with
        | Ppat_var { txt; _ } -> pf ft "#%s" txt
        | Ppat_any -> pf ft "#_"
        | _ -> pf ft "#%a" (pp_pat ~words ~cs ~prec:13) arg)
    | Ppat_construct ({ txt = Lident op; _ }, Some (_, arg)) -> (
        let is_assoc_op = function
          | "||" | "&&" | "+" | "*" | "++" | "&" | "|||" | "^" | "+." | "*." ->
              true
          | _ -> false
        in
        let pat_infix_parts (q : pattern) =
          match q.ppat_desc with
          | Ppat_construct ({ txt = Lident o; _ }, Some (_, qarg)) -> (
              let k =
                Option.value ~default:0
                  (Option.bind
                     (find_attr "op_params" q.ppat_attributes)
                     attr_int)
              in
              let qargs =
                match qarg.ppat_desc with Ppat_tuple l -> l | _ -> [ qarg ]
              in
              let qps = List.filteri (fun i _ -> i < k) qargs in
              let qops = List.filteri (fun i _ -> i >= k) qargs in
              match qops with
              | [ l; r ] when is_infix_op words o -> Some (o, qps, l, r)
              | _ -> None)
          | _ -> None
        in
        let k =
          Option.value ~default:0
            (Option.bind (find_attr "op_params" p.ppat_attributes) attr_int)
        in
        let args =
          match arg.ppat_desc with Ppat_tuple l -> l | _ -> [ arg ]
        in
        let ps = List.filteri (fun i _ -> i < k) args in
        let ops = List.filteri (fun i _ -> i >= k) args in
        match ops with
        | [ a; b ] when is_infix_op words op ->
            let pr, assoc = infix_prec words op in
            let lp, rp =
              match assoc with
              | `Left -> (pr, pr + 1)
              | `Right -> (pr + 1, pr)
            in
            (* Keep explicit parens around mixed, non-associative, or
               parameterised same-precedence left operands like [(l + r) - l],
               [(l - r) - l], [(x +[c] #a) + #b]. *)
            let lp =
              match pat_infix_parts a with
              | Some (lo, lps, _, _)
                when fst (infix_prec words lo) = pr
                     && (lo <> op || (not (is_assoc_op op)) || ps <> [] || lps <> [])
                ->
                  pr + 1
              | _ -> lp
            in
            let pp_op ft =
              match ps with
              | [] -> pf ft "%s" op
              | _ ->
                  pf ft "%s[%a]" op
                    (Format.pp_print_list
                       ~pp_sep:(fun ft () -> pf ft ",@ ")
                       (pp_pat ~words ~cs ~prec:2))
                    ps
            in
            pf ft "@[<hov 2>%a@ %t %a@]"
              (pp_pat ~words ~cs ~prec:lp) a
              pp_op
              (pp_pat ~words ~cs ~prec:rp) b
        | [ a ] when k = 0 && op = "~-" ->
            pf ft "-%a" (pp_pat ~words ~cs ~prec:11) a
        | [ a ] when k = 0 && op = "not" ->
            pf ft "@[<hov 2>not@ %a@]" (pp_pat ~words ~cs ~prec:11) a
        | [ a ] when k = 0 && is_prefix_op op ->
            pf ft "%s%a" op (pp_pat ~words ~cs ~prec:13) a
        | _ ->
            pf ft "@[<hov 2>%s@ %a@]" op (pp_pat ~words ~cs ~prec:13) arg)
    | Ppat_construct ({ txt; _ }, None) -> pf ft "%s" (lid_name txt)
    | Ppat_construct ({ txt; _ }, Some (_, arg)) ->
        pf ft "@[<hov 2>%s@ %a@]" (lid_name txt) (pp_pat ~words ~cs ~prec:13) arg
    | _ -> Pprintast.pattern ft p
  in
  let with_attrs ft =
    inner ft;
    List.iter (fun (a : attribute) -> pf ft " [@@%s]" a.attr_name.txt) extra_attrs
  in
  wrap need_parens with_attrs

and flatten_or_pat (p : pattern) =
  match p.ppat_desc with
  | Ppat_or (a, b) -> flatten_or_pat a @ flatten_or_pat b
  | _ -> [ p ]

and has_comment_in_range cs start_cnum end_cnum =
  List.exists
    (fun (c : comment) ->
      c.start_pos.pos_cnum >= start_cnum && c.start_pos.pos_cnum < end_cnum)
    cs.rest

and pp_case ~words ~cs ft (c : case) =
  emit_inner_comments_before cs ft c.pc_lhs.ppat_loc.loc_start;
  let rname =
    Option.bind (find_attr "r" c.pc_lhs.ppat_attributes) attr_ident
  in
  let lhs =
    { c.pc_lhs with ppat_attributes = drop_attrs [ "r" ] c.pc_lhs.ppat_attributes }
  in
  let pp_body ft =
    let needs_parens =
      match c.pc_rhs.pexp_desc with Pexp_match _ -> true | _ -> false
    in
    if needs_parens then
      pf ft "@[<hv 1>(%a)@]" (pp_expr ~words ~cs ~prec:0) c.pc_rhs
    else pp_expr_arm ~words ~cs ~prec:0 ft c.pc_rhs
  in
  let or_alts =
    match (rname, lhs.ppat_desc) with
    | None, Ppat_or _ -> flatten_or_pat lhs
    | _ -> [ lhs ]
  in
  let multiline_or =
    match or_alts with
    | _ :: _ :: _ :: _ -> true
    | [ _; _ ] ->
        has_comment_in_range cs lhs.ppat_loc.loc_start.pos_cnum
          lhs.ppat_loc.loc_end.pos_cnum
    | _ -> false
  in
  if multiline_or then
    let rec split_last = function
      | [ x ] -> ([], x)
      | x :: xs ->
          let init, last = split_last xs in
          (x :: init, last)
      | [] -> assert false
    in
    let init, last = split_last or_alts in
    pf ft "@[<v>";
    List.iter
      (fun alt ->
        emit_inner_comments_before cs ft alt.ppat_loc.loc_start;
        pf ft "| @[<hov 2>%a@]@ " (pp_pat_top ~words ~cs) alt)
      init;
    emit_inner_comments_before cs ft last.ppat_loc.loc_start;
    (match c.pc_guard with
    | None ->
        pf ft "@[<hv 4>| @[<hov 2>%a ->@]@ %t@]"
          (pp_pat_top ~words ~cs) last pp_body
    | Some g ->
        pf ft "@[<hv 4>| @[<hv 2>@[<hov 2>%a@]@ @[<hov 2>when %a@]@]@ %t@]"
          (pp_pat_top ~words ~cs) last
          (pp_expr_guard ~words ~cs) g
          pp_body);
    pf ft "@]"
  else
    let pp_head ft =
      (match rname with Some r -> pf ft "%s: " r | None -> ());
      pp_pat_top ~words ~cs ft lhs
    in
    match c.pc_guard with
    | None ->
        pf ft "@[<hv 4>| @[<hov 2>%t ->@]@ %t@]" pp_head pp_body
    | Some g ->
        pf ft "@[<hv 4>| @[<hv 2>@[<hov 2>%t@]@ @[<hov 2>when %a@]@]@ %t@]"
          pp_head
          (pp_expr_guard ~words ~cs) g
          pp_body

and pp_cases ~words ~cs ft cases =
  Format.pp_print_list
    ~pp_sep:(fun ft () -> pf ft "@ ")
    (pp_case ~words ~cs) ft cases

(** {1 Top-level items} *)

let pp_constr_decl ~words ~cs ft (cd : constructor_declaration) =
  let params = Option.bind (find_attr "params" cd.pcd_attributes) attr_expr in
  let sorts = Option.bind (find_attr "sorts" cd.pcd_attributes) attr_expr in
  let guard = Option.bind (find_attr "when" cd.pcd_attributes) attr_expr in
  let attrs =
    drop_attrs [ "params"; "sorts"; "when"; "ocaml.doc" ] cd.pcd_attributes
  in
  let args =
    match cd.pcd_args with Pcstr_tuple ts -> ts | Pcstr_record _ -> []
  in
  let pp_typing_sort ft (e : expression) =
    match e.pexp_desc with
    | Pexp_apply (fn_e, [ (Nolabel, { pexp_desc = Pexp_ident { txt = Lident s; _ }; _ }) ])
      when (match fn_e.pexp_desc with Pexp_construct (_, Some _) -> true | _ -> false) ->
        pf ft "(%a) %s" (pp_expr ~words ~cs ~prec:0) fn_e s
    | _ -> pp_expr ~words ~cs ~prec:0 ft e
  in
  pf ft "@[<hv 2>%s" cd.pcd_name.txt;
  (match args with
  | [] -> ()
  | ts ->
      pf ft " of@ @[<hov 2>%a@]"
        (Format.pp_print_list
           ~pp_sep:(fun ft () -> pf ft " *@ ")
           (pp_typ ~prec:2))
        ts);
  (match params with
  | None -> ()
  | Some { pexp_desc = Pexp_tuple es; _ } ->
      pf ft " (%a)"
        (Format.pp_print_list
           ~pp_sep:(fun ft () -> pf ft ", ")
           (pp_expr ~words ~cs ~prec:0))
        es
  | Some e -> pf ft " (%a)" (pp_expr ~words ~cs ~prec:0) e);
  (match sorts with
  | None -> ()
  | Some { pexp_desc = Pexp_tuple es; _ } ->
      pf ft " :@ @[<hov 2>%a@]"
        (Format.pp_print_list
           ~pp_sep:(fun ft () -> pf ft " ->@ ")
           pp_typing_sort)
        es
  | Some e -> pf ft " :@ %a" pp_typing_sort e);
  (match guard with
  | None -> ()
  | Some g -> pf ft "@ @[<hov 2>when@ %a@]" (pp_expr ~words ~cs ~prec:0) g);
  pp_decl_attrs ft attrs;
  pf ft "@]"

let item_doc (si : structure_item) =
  match si.pstr_desc with
  | Pstr_value (_, [ vb ]) -> attr_doc vb.pvb_attributes
  | Pstr_primitive vd -> attr_doc vd.pval_attributes
  | Pstr_type (_, [ ({ ptype_kind = Ptype_variant [ cd ]; _ } as td) ])
    when has_attr "node" td.ptype_attributes ->
      attr_doc cd.pcd_attributes
  | Pstr_type (_, [ td ]) -> attr_doc td.ptype_attributes
  | Pstr_eval (_, attrs) -> attr_doc attrs
  | _ -> None

let pp_item ~words ~cs ft (si : structure_item) =
  Option.iter (pp_doc ft) (item_doc si);
  match si.pstr_desc with
  | Pstr_extension
      ( ( { txt = "kanon.use"; _ },
          PStr
            [
              {
                pstr_desc =
                  Pstr_eval
                    ({ pexp_desc = Pexp_constant (Pconst_string (m, _, _)); _ }, _);
                _;
              };
            ] ),
        _ ) ->
      if String.starts_with ~prefix:"+" m then
        pf ft "use builtin \"%s\"" (String.sub m 1 (String.length m - 1))
      else pf ft "use \"%s\"" m
  | Pstr_attribute a -> pp_mod_attr ft a
  | Pstr_primitive vd ->
      let kw =
        match vd.pval_prim with [ "oracle" ] -> "oracle" | _ -> "prim"
      in
      let attrs = drop_attrs [ "ocaml.doc" ] vd.pval_attributes in
      pf ft "@[<hv 2>%s %s :@ %a%a@]" kw vd.pval_name.txt (pp_typ ~prec:0)
        vd.pval_type pp_decl_attrs attrs
  | Pstr_type (_, [ td ]) when has_attr "node" td.ptype_attributes ->
      let kw =
        if has_attr "sort" td.ptype_attributes then "sort"
        else if has_attr "subsort" td.ptype_attributes then "subsort"
        else "node"
      in
      let cd =
        match td.ptype_kind with Ptype_variant [ cd ] -> cd | _ -> assert false
      in
      pf ft "@[<hv 2>%s %a@]" kw (pp_constr_decl ~words ~cs) cd
  | Pstr_type (_, [ td ]) -> (
      let attrs = drop_attrs [ "ocaml.doc" ] td.ptype_attributes in
      match (td.ptype_kind, td.ptype_manifest) with
      | Ptype_abstract, None ->
          pf ft "@[<hv 2>type %s%a@]" td.ptype_name.txt pp_decl_attrs attrs
      | Ptype_abstract, Some t ->
          pf ft "@[<hv 2>type %s%a =@ %a@]" td.ptype_name.txt pp_decl_attrs
            attrs (pp_typ ~prec:0) t
      | Ptype_variant cds, _ ->
          pf ft "@[<v 2>type %s%a =@ %a@]" td.ptype_name.txt pp_decl_attrs attrs
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft "@ ")
               (fun ft cd -> pf ft "| %a" (pp_constr_decl ~words ~cs) cd))
            cds
      | Ptype_record lds, _ ->
          pf ft "@[<hv 2>type %s%a = {@ %a@;<1 -2>}@]" td.ptype_name.txt
            pp_decl_attrs attrs
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft ";@ ")
               (fun ft (ld : label_declaration) ->
                 pf ft "%s : %a" ld.pld_name.txt (pp_typ ~prec:0) ld.pld_type))
            lds
      | Ptype_open, _ -> assert false)
  | Pstr_eval (e, attrs) when has_attr "notation" attrs ->
      pf ft "notation %a" (pp_expr ~words ~cs ~prec:0) e
  | Pstr_eval (e, attrs) when has_attr "infix" attrs ->
      let op = List.hd (attr_strings (Option.get (find_attr "infix" attrs))) in
      pf ft "@[<hv 2>infix \"%s\" =@ %a@]" op (pp_expr ~words ~cs ~prec:0) e
  | Pstr_eval (e, attrs) when has_attr "prefix" attrs ->
      let op = List.hd (attr_strings (Option.get (find_attr "prefix" attrs))) in
      pf ft "@[<hv 2>prefix \"%s\" =@ %a@]" op (pp_expr ~words ~cs ~prec:0) e
  | Pstr_eval (e, attrs) when has_attr "constant" attrs -> (
      let c =
        List.hd (attr_strings (Option.get (find_attr "constant" attrs)))
      in
      let pp_cname ft =
        if
          c <> ""
          && String.for_all
               (function
                 | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
                 | _ -> false)
               c
        then pf ft "%s" c
        else pf ft "\"%s\"" c
      in
      match e.pexp_desc with
      | Pexp_function
          ( [
              {
                pparam_desc =
                  Pparam_val
                    (Nolabel, None, { ppat_desc = Ppat_var { txt = v; _ }; _ });
                _;
              };
            ],
            None,
            Pfunction_body body ) ->
          pf ft "@[<hv 2>constant %t (%s) =@ %a@]" pp_cname v
            (pp_expr ~words ~cs ~prec:0) body
      | _ ->
          pf ft "@[<hv 2>constant %t =@ %a@]" pp_cname
            (pp_expr ~words ~cs ~prec:0) e)
  | Pstr_eval (e, attrs) when has_attr "extend" attrs ->
      let target =
        List.hd (attr_strings (Option.get (find_attr "extend" attrs)))
      in
      let kw = if has_attr "fn" attrs then "extend fn" else "extend rule" in
      let before =
        Option.map
          (fun a -> List.hd (attr_strings a))
          (find_attr "before" attrs)
      in
      let rest =
        drop_attrs [ "extend"; "fn"; "before"; "ocaml.doc" ] attrs
      in
      let cases =
        match e.pexp_desc with
        | Pexp_function ([], None, Pfunction_cases (cs, _, _)) -> cs
        | _ -> assert false
      in
      pf ft "@[<v 2>@[<hov 2>%s %s%s%a@] =@ %a@]" kw target
        (match before with None -> "" | Some r -> " before " ^ r)
        pp_decl_attrs rest
        (pp_cases ~words ~cs) cases
  | Pstr_value (_, [ vb ]) when has_attr "spec" vb.pvb_attributes -> (
      let name =
        match vb.pvb_pat.ppat_desc with
        | Ppat_var { txt; _ } -> txt
        | _ -> assert false
      in
      let spec =
        Option.get (attr_expr (Option.get (find_attr "spec" vb.pvb_attributes)))
      in
      let attrs =
        drop_attrs [ "spec"; "cases"; "ocaml.doc" ] vb.pvb_attributes
      in
      let ps, _, body = extract_params_and_body vb.pvb_expr in
      let pp_head ft =
        pf ft "@[<hov 2>rule %s%a :@ %a%a@]" name pp_param_groups ps
          (pp_expr ~words ~cs ~prec:0) spec pp_decl_attrs attrs
      in
      match body.pexp_desc with
      | Pexp_match
          ({ pexp_desc = Pexp_extension ({ txt = "kanon.operands"; _ }, _); _ }, [])
        ->
          pp_head ft
      | Pexp_match
          ({ pexp_desc = Pexp_extension ({ txt = "kanon.operands"; _ }, _); _ }, cases)
        ->
          pf ft "@[<v 2>%t =@ %a@]" pp_head (pp_cases ~words ~cs) cases
      | _ ->
          pf ft "@[<hv 2>%t =@ %a@]" pp_head (pp_expr ~words ~cs ~prec:0) body)
  | Pstr_value (_, [ vb ]) ->
      let name =
        match vb.pvb_pat.ppat_desc with
        | Ppat_var { txt; _ } -> txt
        | _ -> assert false
      in
      let attrs = drop_attrs [ "ocaml.doc" ] vb.pvb_attributes in
      let ps, ret, body = extract_params_and_body vb.pvb_expr in
      let ret =
        match (ret, vb.pvb_constraint) with
        | Some t, _ -> Some t
        | None, Some (Pvc_constraint { typ; _ }) -> Some typ
        | _ -> None
      in
      let pp_ret ft =
        match ret with None -> () | Some t -> pf ft " :@ %a" (pp_typ ~prec:0) t
      in
      pf ft "@[<hv 2>@[<hov 2>fn %s%a%t%a =@]@ %a@]" name pp_param_groups ps
        pp_ret pp_decl_attrs attrs
        (pp_expr ~words ~cs ~prec:0) body
  | _ -> Pprintast.structure ft [ si ]

(** {1 Entry point} *)

let item_start_pos (si : structure_item) =
  let loc = si.pstr_loc in
  match find_attr "ocaml.doc"
          (match si.pstr_desc with
          | Pstr_value (_, [ vb ]) -> vb.pvb_attributes
          | Pstr_primitive vd -> vd.pval_attributes
          | Pstr_type (_, [ ({ ptype_kind = Ptype_variant [ cd ]; _ } as td) ])
            when has_attr "node" td.ptype_attributes ->
              cd.pcd_attributes
          | Pstr_type (_, [ td ]) -> td.ptype_attributes
          | Pstr_eval (_, attrs) -> attrs
          | _ -> [])
  with
  | Some d ->
      if d.attr_loc.loc_start.pos_cnum < loc.loc_start.pos_cnum then
        d.attr_loc.loc_start
      else loc.loc_start
  | None -> loc.loc_start

let format_string ~file ?(extra_words = []) s =
  let words_list =
    if extra_words <> [] then extra_words
    else collect_infix_words_for_file file
  in
  let ast, comments = parse_with_comments ~file ~words:words_list s in
  let words = Hashtbl.create 16 in
  List.iter (fun w -> Hashtbl.replace words w ()) words_list;
  (* Also include any infix words declared in this file itself *)
  let file_ws, _ = scan_infix_words_in_string s in
  List.iter (fun w -> Hashtbl.replace words w ()) file_ws;
  let cs = make_comments comments in
  let b = Buffer.create (String.length s) in
  let ft = Format.formatter_of_buffer b in
  Format.pp_set_margin ft 80;
  Format.pp_set_max_indent ft 68;
  List.iter
    (fun (si : structure_item) ->
      let start = item_start_pos si in
      let had_comments = emit_comments_before ~top:true cs ft start in
      if cs.last_line > 0 then (
        let gap = start.pos_lnum - cs.last_line in
        if gap > 1 then pf ft "@."
        else if (not had_comments) && Option.is_some (item_doc si) then
          pf ft "@.");
      pp_item ~words ~cs ft si;
      pf ft "@.";
      cs.last_line <- si.pstr_loc.loc_end.pos_lnum)
    ast;
  emit_trailing_comments cs ft;
  Format.pp_print_flush ft ();
  let out = Buffer.contents b in
  (* Safety check: re-parse formatted output and verify identical AST *)
  let ast', _ = parse_with_comments ~file ~words:words_list out in
  if not (ast_equal ast ast') then
    raise
      (Check.Error
         ( Location.none,
           Printf.sprintf
             "kanon fmt internal error on %s: formatted AST differs from input"
             file ));
  out
