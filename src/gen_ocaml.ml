(** OCaml backends. {!types} defines the types of the language, standalone (with
    Zarith): terms are hash-consed records [{ kind; ty; tag }]. {!program}
    defines every Kanon function, where these types are in scope, and calls the
    primitives in the module of [[@@@ocaml_prims]]. The output is not meant to
    be read. *)

open Syntax

let pf = Format.fprintf

(** The keywords of OCaml, which a name of the language may be (those of Kanon
    are not names). *)
let keywords =
  [
    "and";
    "as";
    "assert";
    "asr";
    "begin";
    "class";
    "constraint";
    "do";
    "done";
    "downto";
    "else";
    "end";
    "exception";
    "external";
    "false";
    "for";
    "fun";
    "function";
    "functor";
    "if";
    "in";
    "include";
    "inherit";
    "initializer";
    "land";
    "lazy";
    "let";
    "lor";
    "lsl";
    "lsr";
    "lxor";
    "match";
    "method";
    "mod";
    "module";
    "mutable";
    "new";
    "nonrec";
    "object";
    "of";
    "open";
    "or";
    "private";
    "rec";
    "sig";
    "struct";
    "then";
    "to";
    "true";
    "try";
    "type";
    "val";
    "virtual";
    "when";
    "while";
    "with";
  ]

(** The OCaml identifier of the name [x]: a keyword is a raw identifier. *)
let id x = if List.mem x keywords then "\\#" ^ x else x

(** The OCaml type of [t], where the types of {!types} are in scope: a declared
    type has its Kanon name, and the kinds of terms (the constructors of [t])
    are [kind]. *)
let rec ocaml_ty ft = function
  | TInt -> pf ft "Z.t"
  | TBool -> pf ft "bool"
  | TUnit -> pf ft "unit"
  | TTerm -> pf ft "t"
  | (TKind | TSty | TData _) as t -> pf ft "%s" (id (decl_of_ty t).d_name)
  | TTuple l ->
      pf ft "(%a)"
        (Format.pp_print_list ~pp_sep:(fun ft () -> pf ft " * ") ocaml_ty)
        l
  | TOption t -> pf ft "(%a option)" ocaml_ty t
  | TList t -> pf ft "(%a list)" ocaml_ty t
  | TArray t -> pf ft "(%a Iarray.t)" ocaml_ty t
  | TArrow (a, b) ->
      let rec codomain ft = function
        | TArrow (a, b) -> pf ft "%a -> %a" ocaml_ty a codomain b
        | t -> ocaml_ty ft t
      in
      pf ft "(%a -> %a)" ocaml_ty a codomain b

(** The OCaml type of the argument of a constructor: a [nat] is an [int]. *)
let ocaml_arg ft = function Small -> pf ft "int" | Arg t -> ocaml_ty ft t

let list ?(sep = ", ") pp ft l =
  Format.pp_print_list ~pp_sep:(fun ft () -> pf ft "%s" sep) pp ft l

(** The lines of [text], as a documentation comment: [(** ... *)] in OCaml,
    [/-- ... -/] in Lean ([opening] and [closing]), where [escape] makes the
    text safe to put in a comment. The lines are aligned in a box. *)
let doc_comment ~opening ~closing ~escape ft text =
  pf ft "@[<v>%s %a %s@]" opening
    (Format.pp_print_list
       ~pp_sep:(fun ft () -> pf ft "@ ")
       Format.pp_print_string)
    (String.split_on_char '\n' (escape text))
    closing

(** [text] without what would end or open a comment, or start a string, in an
    OCaml comment, which OCaml reads token by token: the closing and opening
    delimiters get a space inside, an unbalanced double quote becomes a string,
    and a quoted string opening (a brace, an extension, an identifier, a bar)
    gets a space after the brace. Character literals and identifiers are kept
    whole. *)
let escape_ocaml_comment text =
  let n = String.length text in
  let b = Buffer.create n in
  let at i = if i < n then text.[i] else '\000' in
  let is_ident_char c =
    match c with
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
    | _ -> false
  in
  let lone_quote () = Buffer.add_string b "\"\\\"\"" in
  let rec close j =
    if j >= n then None
    else if text.[j] = '\\' then close (j + 2)
    else if text.[j] = '"' then Some j
    else close (j + 1)
  in
  (* the length of the character literal at [i], if there is one *)
  let char_literal i =
    let digit c = '0' <= c && c <= '9' in
    let hex c = digit c || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F') in
    match (at (i + 1), at (i + 2)) with
    | '\'', _ -> Some 2
    | '\\', ('\\' | '"' | '\'' | 'n' | 't' | 'b' | 'r' | ' ')
      when at (i + 3) = '\'' ->
        Some 4
    | '\\', c
      when digit c
           && digit (at (i + 3))
           && digit (at (i + 4))
           && at (i + 5) = '\'' ->
        Some 6
    | '\\', 'x' when hex (at (i + 3)) && hex (at (i + 4)) && at (i + 5) = '\''
      ->
        Some 6
    | '\\', 'o'
      when at (i + 3) >= '0'
           && at (i + 3) <= '3'
           && at (i + 4) >= '0'
           && at (i + 4) <= '7'
           && at (i + 5) >= '0'
           && at (i + 5) <= '7'
           && at (i + 6) = '\'' ->
        Some 7
    | c, '\'' when c <> '\\' && n > i + 2 -> Some 3
    | _ -> None
  in
  (* whether a quoted string opens at the brace at [i]: after it, an extension
     (a percent sign and a name) and an identifier, either of them empty, then a
     bar *)
  let quoted_string i =
    let rec lower j =
      if j < n && (('a' <= text.[j] && text.[j] <= 'z') || text.[j] = '_') then
        lower (j + 1)
      else j
    in
    let rec blanks j =
      if j < n && (text.[j] = ' ' || text.[j] = '\t') then blanks (j + 1) else j
    in
    let rec ext j =
      if j < n && (is_ident_char text.[j] || text.[j] = '.') then ext (j + 1)
      else j
    in
    let j =
      if at (i + 1) = '%' then
        blanks (ext (if at (i + 2) = '%' then i + 3 else i + 2))
      else i + 1
    in
    at (lower j) = '|'
  in
  let rec go instr i stop =
    if i < stop then
      match text.[i] with
      | '*' when at (i + 1) = ')' ->
          Buffer.add_string b "* )";
          go instr (i + 2) stop
      | '(' when at (i + 1) = '*' ->
          Buffer.add_string b (if at (i + 2) = ')' then "( * " else "( *");
          go instr (i + 2) stop
      | '\'' when (not instr) && char_literal i <> None ->
          let len = Option.get (char_literal i) in
          Buffer.add_string b (String.sub text i len);
          go instr (i + len) stop
      | ('a' .. 'z' | 'A' .. 'Z' | '_') when not instr ->
          let rec ident j =
            if j < stop && is_ident_char text.[j] then ident (j + 1) else j
          in
          let j = ident i in
          Buffer.add_string b (String.sub text i (j - i));
          go instr j stop
      | '\\' when instr && (at (i + 1) = '"' || at (i + 1) = '\\') ->
          Buffer.add_char b '\\';
          Buffer.add_char b (at (i + 1));
          go instr (i + 2) stop
      | '"' -> (
          match close (i + 1) with
          | Some j when j < stop ->
              Buffer.add_char b '"';
              go true (i + 1) j;
              Buffer.add_char b '"';
              go instr (j + 1) stop
          | _ ->
              lone_quote ();
              go instr (i + 1) stop)
      | '{' ->
          Buffer.add_char b '{';
          if (not instr) && quoted_string i then Buffer.add_char b ' ';
          go instr (i + 1) stop
      | c ->
          Buffer.add_char b c;
          go instr (i + 1) stop
  in
  go false 0 n;
  Buffer.contents b

let ocaml_doc ft text =
  doc_comment ~opening:"(**" ~closing:"*)" ~escape:escape_ocaml_comment ft text

(** The documentation comment before an item, if it has one, and a line break.
*)
let doc ft = function None -> () | Some text -> pf ft "%a@ " ocaml_doc text

(** The documentation comment after an item, if it has one: OCaml attaches the
    comments of constructors and of signature items that way. *)
let doc_after ft = function
  | None -> ()
  | Some text -> pf ft " %a" ocaml_doc text

(** The equality at type [t], as an OCaml function: on terms, of their tags; on
    the declared types, the generated [equal_d] (see {!types}). *)
let rec equal_fn ft = function
  | TInt -> pf ft "Z.equal"
  | TBool -> pf ft "Stdlib.Bool.equal"
  | TUnit -> pf ft "Stdlib.Unit.equal"
  | TTerm -> pf ft "equal_t"
  | (TKind | TSty | TData _) as t -> pf ft "equal_%s" (decl_of_ty t).d_name
  | TTuple l ->
      let xs p = List.mapi (fun i _ -> Printf.sprintf "%s%d" p (i + 1)) l in
      pf ft "(fun (%s) (%s) -> %a)"
        (String.concat ", " (xs "a"))
        (String.concat ", " (xs "b"))
        (list ~sep:" && " (fun ft (t, (a, b)) ->
             pf ft "%a %s %s" equal_fn t a b))
        (List.combine l (List.combine (xs "a") (xs "b")))
  | TOption t -> pf ft "(Stdlib.Option.equal %a)" equal_fn t
  | TList t -> pf ft "(Stdlib.List.equal %a)" equal_fn t
  | TArray t -> pf ft "(Stdlib.Iarray.equal %a)" equal_fn t
  | TArrow _ -> invalid_arg "Gen_ocaml.equal_fn: a function type"

(** [hash_combine (... (hash_combine h1 h2) ...) hn], for the hashes [l],
    printed by [pp]. *)
let combine pp ft l =
  (* the last hash first *)
  let rec go ft = function
    | [] -> pf ft "0"
    | [ x ] -> pp ft x
    | x :: l -> pf ft "@[<hov 2>hash_combine@ (%a)@ (%a)@]" go l pp x
  in
  go ft (List.rev l)

(** The hash at type [t], as an OCaml function, compatible with [equal_fn]:
    terms are hashed by their tags, and the hashes of the components of a value
    combined with [hash_combine] (see {!types}). *)
let rec hash_fn ft = function
  | TInt -> pf ft "Z.hash"
  | TBool -> pf ft "Stdlib.Bool.to_int"
  | TUnit -> pf ft "(fun () -> 0)"
  | TTerm -> pf ft "hash_t"
  | (TKind | TSty | TData _) as t -> pf ft "hash_%s" (decl_of_ty t).d_name
  | TTuple l ->
      let xs = List.mapi (fun i _ -> Printf.sprintf "x%d" (i + 1)) l in
      pf ft "(fun (%s) -> %a)" (String.concat ", " xs)
        (combine (fun ft (t, x) -> pf ft "%a %s" hash_fn t x))
        (List.combine l xs)
  | TOption t ->
      pf ft "(function None -> 0 | Some x -> hash_combine 1 (%a x))" hash_fn t
  | TList t ->
      pf ft "(Stdlib.List.fold_left (fun acc x -> hash_combine acc (%a x)) 0)"
        hash_fn t
  | TArray t ->
      pf ft "(Stdlib.Iarray.fold_left (fun acc x -> hash_combine acc (%a x)) 0)"
        hash_fn t
  | TArrow _ -> invalid_arg "Gen_ocaml.hash_fn: a function type"

(* ---------------------------------------------------------------- *)
(* Patterns *)

(** Machine-integer variables bound by a pattern, which the body sees as [Z.t]s.
*)
let small_binders p =
  Check.binders p
  |> List.filter_map (fun (x, (_, small)) -> if small then Some x else None)

let rec pat ft (p : pat) =
  match p.p with
  | PAny -> pf ft "_"
  | PVar x -> pf ft "%s" (id x)
  | PAs (p', x) -> pf ft "(%a as %s)" pat p' (id x)
  | POr (a, b) | PComm (a, b) -> pf ft "(%a | %a)" pat a pat b
  | PInt z -> pf ft "%s" (Z.to_string z)
  | PBool b -> pf ft "%b" b
  | PUnit -> pf ft "()"
  | PTuple l -> pf ft "(%a)" (list pat) l
  | PSome p -> pf ft "(Some %a)" pat p
  | PNone -> pf ft "None"
  | PNil -> pf ft "[]"
  | PCons (h, t) -> pf ft "(%a :: %a)" pat h pat t
  | PRecord fields ->
      pf ft "{ %a; _ }"
        (list ~sep:"; " (fun ft (f, q) -> pf ft "%s = %a" (id f) pat q))
        fields
  | PConstr (c, args) ->
      let inner ft () =
        match args with
        | [] -> pf ft "%s" c.c_name
        | _ -> pf ft "%s (%a)" c.c_name (list pat) args
      in
      if p.pty = TTerm then pf ft "{ kind = %a; _ }" inner ()
      else pf ft "(%a)" inner ()

(* ---------------------------------------------------------------- *)
(* Expressions *)

(** Whether [x] occurs in [e], ignoring shadowing. *)
let rec mentions x (e : expr) =
  let go = mentions x in
  match e.e with
  | EVar y -> x = y
  | EInt _ | EBool _ | EUnit | ENone | ENil | EUnreachable | EGlobal _ -> false
  | ECall (_, l) | EConstr (_, l) | ELocalCall (_, l) | ETuple l | EArray l ->
      List.exists go l
  | EApply (a, l) -> go a || List.exists go l
  | ENode (a, b) | EBinop (_, a, b) | ECons (a, b) | EAssert (a, b) ->
      go a || go b
  | ELet (_, a, b) | ELetFun (_, _, a, b) -> go a || go b
  | EUnop (_, a) | ESome a | EField (a, _) -> go a
  | EIf (a, b, c) -> go a || go b || go c
  | ERecord l -> List.exists (fun (_, e) -> go e) l
  | EMatch (scruts, cases) ->
      List.exists go scruts
      || List.exists
           (fun (c : case) ->
             Option.fold ~none:false ~some:go c.guard || go c.body)
           cases

let int_lit ft z =
  if Z.equal z Z.zero then pf ft "Z.zero"
  else if Z.equal z Z.one then pf ft "Z.one"
  else if Z.equal z Z.minus_one then pf ft "Z.minus_one"
  else if Z.fits_int z then pf ft "(Z.of_int (%s))" (Z.to_string z)
  else pf ft "(Z.of_string %S)" (Z.to_string z)

(** The module of the primitives ([[@@@ocaml_prims]]). *)
let prims_module () =
  match !lang.ocaml_prims with
  | Some m -> m
  | None -> invalid_arg "Gen_ocaml: the language has no [@@@ocaml_prims]"

(** Whether [c] is a sort with a [nat] argument: a width, which the generated
    code builds only positive (see {!sort_makers}). *)
let is_checked_sort (c : constr) = c.c_res = TSty && List.mem Small c.c_args

(** The name, in [Kanon_flat], of the function that builds the sort [c] and
    checks its [nat] arguments. *)
let sort_maker (c : constr) = "kanon__sort_" ^ c.c_name

type ctx = {
  prims : string list;  (** in the module of [[@@@ocaml_prims]] *)
  consts : string list;
  public : bool;
      (** the functions are called by their path in the rules module, [Int.add],
          instead of by their name in [Kanon_flat], [int_add] *)
  prof : (string * string, int) Hashtbl.t option;
      (** rule-firing counter indices when [--instrument-rules] is active *)
}

(** The OCaml name of the function [f], as [ctx] calls it. The traversals are
    those of the rules module. *)
let fn_name ctx f =
  if List.mem_assoc f traversal_builtins then f
  else if not ctx.public then flat_name f
  else
    match split_name f with
    | Some (m, x) -> m ^ "." ^ id x
    | None -> "Kanon_flat." ^ f

let rec expr ctx ft (e : expr) =
  let expr = expr ctx in
  match e.e with
  | EVar x -> pf ft "%s" (id x)
  | EInt z -> int_lit ft z
  | EBool b -> pf ft "%b" b
  | EUnit -> pf ft "()"
  | EUnreachable -> pf ft "(assert false)"
  | EConstr (c, []) -> pf ft "%s" c.c_name
  | EConstr (c, args) ->
      let arg ft (a, e) =
        match a with
        | Small -> pf ft "(Z.to_int %a)" expr e
        | Arg _ -> expr ft e
      in
      let args = List.combine c.c_args args in
      if is_checked_sort c then
        pf ft "(%s%s %a)"
          (if ctx.public then "Kanon_flat." else "")
          (sort_maker c) (list ~sep:" " arg) args
      else pf ft "(%s (%a))" c.c_name (list arg) args
  | ENode (k, t) -> pf ft "(node %a %a)" expr k expr t
  | ECall ("type_of", [ a ]) -> pf ft "%a.ty" expr a
  | EArray l -> pf ft "([|%a|] : _ Iarray.t)" (list ~sep:"; " expr) l
  | ECall ("array_length", [ a ]) ->
      pf ft "(Z.of_int (Stdlib.Iarray.length %a))" expr a
  | ECall ("array_get", [ a; i ]) ->
      pf ft "(Stdlib.Iarray.get %a (Z.to_int %a))" expr a expr i
  | ECall ("array_set", [ a; i; v ]) ->
      pf ft
        "@[<v>(let a = %a and i = Z.to_int %a and v = %a in@ let c = \
         Stdlib.Iarray.to_array a in@ c.(i) <- v;@ Stdlib.Iarray.of_array c)@]"
        expr a expr i expr v
  | ECall ("array_of_list", [ l ]) -> pf ft "(Stdlib.Iarray.of_list %a)" expr l
  | ECall ("array_to_list", [ a ]) -> pf ft "(Stdlib.Iarray.to_list %a)" expr a
  | ECall ("tag_le", [ a; b ]) ->
      if !lang.hashcons = `Off then pf ft "(compare_t %a %a <= 0)" expr a expr b
      else pf ft "(Stdlib.Int.compare %a.tag %a.tag <= 0)" expr a expr b
  | ECall (f, []) ->
      if List.mem f ctx.prims then
        pf ft "%s.%s" (prims_module ()) (id (plain_name f))
      else if List.mem f ctx.consts then pf ft "%s" (fn_name ctx f)
      else pf ft "(%s ())" (fn_name ctx f)
  | ECall (f, args) ->
      let f =
        if List.mem f ctx.prims then prims_module () ^ "." ^ id (plain_name f)
        else fn_name ctx f
      in
      pf ft "(%s %a)" f (list ~sep:" " expr) args
  | EGlobal f ->
      if List.mem f ctx.prims then
        pf ft "%s.%s" (prims_module ()) (id (plain_name f))
      else pf ft "%s" (fn_name ctx f)
  | ELocalCall (f, args) -> pf ft "(%s %a)" (id f) (list ~sep:" " expr) args
  | EApply (f, args) -> pf ft "(%a %a)" expr f (list ~sep:" " expr) args
  | EUnop (Neg, a) -> pf ft "(Z.neg %a)" expr a
  | EUnop (Not, a) -> pf ft "(not %a)" expr a
  | EBinop (op, a, b) -> (
      let z name = pf ft "(Z.%s %a %a)" name expr a expr b in
      match op with
      | Add -> z "add"
      | Sub -> z "sub"
      | Mul -> z "mul"
      | Lt -> z "lt"
      | Le -> z "leq"
      | Gt -> z "gt"
      | Ge -> z "geq"
      | Eq | Ne ->
          let neg = if op = Ne then "not " else "" in
          if a.ety = TTerm then
            if !lang.hashcons = `Off then
              if op = Ne then pf ft "(not (equal_t %a %a))" expr a expr b
              else pf ft "(equal_t %a %a)" expr a expr b
            else if op = Ne then
              pf ft "(not (Stdlib.Int.equal %a.tag %a.tag))" expr a expr b
            else pf ft "(Stdlib.Int.equal %a.tag %a.tag)" expr a expr b
          else pf ft "(%s(%a %a %a))" neg equal_fn a.ety expr a expr b
      | And -> pf ft "(%a && %a)" expr a expr b
      | Or -> pf ft "(%a || %a)" expr a expr b)
  | EIf (c, a, b) ->
      pf ft "@[<hv>(if %a@ then %a@ else %a)@]" expr c expr a expr b
  | ELet (p, rhs, body) ->
      pf ft "@[<v>(let %a = %a in@ %a%a)@]" pat p expr rhs (small_lets body) p
        expr body
  | ELetFun (f, params, fbody, body) ->
      pf ft "@[<v>(let %s %a =@;<1 2>%a in@ %a)@]" (id f)
        (list ~sep:" " (fun ft (x, t) -> pf ft "(%s : %a)" (id x) ocaml_ty t))
        params expr fbody expr body
  | EMatch (scruts, cases) ->
      pf ft "@[<v>(match %a with@ %a)@]" (list expr) scruts
        (list ~sep:"" (case ctx))
        cases
  | ETuple l -> pf ft "(%a)" (list expr) l
  | ESome e -> pf ft "(Some %a)" expr e
  | ENone -> pf ft "None"
  | ENil -> pf ft "[]"
  | ECons (h, t) -> pf ft "(%a :: %a)" expr h expr t
  | ERecord fields ->
      pf ft "{ %a }"
        (list ~sep:"; " (fun ft (f, e) -> pf ft "%s = %a" (id f) expr e))
        fields
  | EField (r, f) -> pf ft "%a.%s" expr r (id f)
  | EAssert (c, body) ->
      (* the check of the sorts of a spec has a last case [_], which is unused
         when [ty] has only the sorts that it matches *)
      pf ft "@[<v>(assert (%a [@@warning \"-11\"]);@ %a)@]" expr c expr body

(** Converts the binders of [p] that [e] uses. *)
and small_lets e ft p =
  List.iter
    (fun x -> pf ft "let %s = Z.of_int %s in@ " (id x) (id x))
    (List.filter (fun x -> mentions x e) (small_binders p))

and case ctx ft (c : case) =
  let guard ft = function
    | None -> ()
    | Some g -> pf ft "@ when (%a%a)" (small_lets g) c.pat (expr ctx) g
  in
  pf ft "@[<hv 2>| %a%a ->@ %a%a@]@ " pat c.pat guard c.guard
    (small_lets c.body) c.pat (expr ctx) c.body

(* ---------------------------------------------------------------- *)
(* Call graph *)

let calls acc e = fold_calls (fun acc g _ -> g :: acc) acc e

(** Strongly connected components of the call graph, callees first (Tarjan). *)
let sccs (fns : fn list) : fn list list =
  let names = List.map (fun f -> f.name) fns in
  let succs =
    List.map
      (fun f ->
        ( f.name,
          List.sort_uniq compare
            (List.filter (fun g -> List.mem g names) (calls [] f.body)) ))
      fns
  in
  let index = Hashtbl.create 97 and low = Hashtbl.create 97 in
  let on_stack = Hashtbl.create 97 in
  let stack = ref [] and counter = ref 0 and result = ref [] in
  let rec visit v =
    Hashtbl.replace index v !counter;
    Hashtbl.replace low v !counter;
    incr counter;
    stack := v :: !stack;
    Hashtbl.replace on_stack v ();
    List.iter
      (fun w ->
        if not (Hashtbl.mem index w) then (
          visit w;
          Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find low w)))
        else if Hashtbl.mem on_stack w then
          Hashtbl.replace low v
            (min (Hashtbl.find low v) (Hashtbl.find index w)))
      (List.assoc v succs);
    if Hashtbl.find low v = Hashtbl.find index v then
      let rec pop acc =
        match !stack with
        | w :: rest ->
            stack := rest;
            Hashtbl.remove on_stack w;
            if w = v then w :: acc else pop (w :: acc)
        | [] -> assert false
      in
      result := pop [] :: !result
  in
  List.iter (fun v -> if not (Hashtbl.mem index v) then visit v) names;
  (* [result] has callers first *)
  List.rev_map
    (fun scc ->
      (* keep source order within a component *)
      List.filter (fun f -> List.mem f.name scc) fns)
    !result

(** The number of nodes of [e]. *)
let rec weight (e : expr) =
  match e.e with
  | EVar _ | EInt _ | EBool _ | EUnit | ENone | ENil | EUnreachable
  | EConstr (_, [])
  | EGlobal _ ->
      1
  | ECall (_, l) | EConstr (_, l) | ELocalCall (_, l) | ETuple l | EArray l ->
      List.fold_left (fun n e -> n + weight e) 1 l
  | EApply (a, l) -> List.fold_left (fun n e -> n + weight e) 1 (a :: l)
  | ENode (a, b)
  | EBinop (_, a, b)
  | ECons (a, b)
  | EAssert (a, b)
  | ELet (_, a, b)
  | ELetFun (_, _, a, b) ->
      1 + weight a + weight b
  | EUnop (_, a) | ESome a | EField (a, _) -> 1 + weight a
  | EIf (a, b, c) -> 1 + weight a + weight b + weight c
  | ERecord l -> List.fold_left (fun n (_, e) -> n + weight e) 1 l
  | EMatch (scruts, cases) ->
      List.fold_left
        (fun n (c : case) ->
          n + weight c.body + Option.fold ~none:0 ~some:weight c.guard)
        (List.fold_left (fun n e -> n + weight e) 1 scruts)
        cases

let is_recursive (fns : fn list) =
  match fns with [ f ] -> List.mem f.name (calls [] f.body) | _ -> true

(* ---------------------------------------------------------------- *)
(* Top-level *)

let rec expr_rule_body ctx prof fn_name ft (e : expr) =
  match e.e with
  | EAssert (c, body) ->
      pf ft "@[<v>(assert (%a [@@warning \"-11\"]);@ %a)@]" (expr ctx) c
        (expr_rule_body ctx prof fn_name)
        body
  | ELet (p, rhs, body) ->
      pf ft "@[<v>(let %a = %a in@ %a%a)@]" pat p (expr ctx) rhs
        (small_lets body) p
        (expr_rule_body ctx prof fn_name)
        body
  | EMatch (scruts, cases) ->
      let case ft (c : case) =
        let arm = Option.value ~default:"default" c.rule in
        let idx = Hashtbl.find prof (fn_name, arm) in
        let guard ft = function
          | None -> ()
          | Some g -> pf ft "@ when (%a%a)" (small_lets g) c.pat (expr ctx) g
        in
        pf ft
          "@[<hv 2>| %a%a ->@ (Stdlib.Array.unsafe_set Kanon_profile.counts %d \
           (Stdlib.Array.unsafe_get Kanon_profile.counts %d + 1);@ %a%a)@]@ "
          pat c.pat guard c.guard idx idx (small_lets c.body) c.pat (expr ctx)
          c.body
      in
      pf ft "@[<v>(match %a with@ %a)@]"
        (list (expr ctx))
        scruts (list ~sep:"" case) cases
  | _ ->
      let idx = Hashtbl.find prof (fn_name, "default") in
      pf ft
        "@[(Stdlib.Array.unsafe_set Kanon_profile.counts %d \
         (Stdlib.Array.unsafe_get Kanon_profile.counts %d + 1);@ %a)@]"
        idx idx (expr ctx) e

let fn ctx ft (f : fn) =
  let params ft = function
    | [] when List.mem f.name ctx.consts -> ()
    | [] -> pf ft " ()"
    | ps -> List.iter (fun (x, t) -> pf ft " (%s : %a)" (id x) ocaml_ty t) ps
  in
  let body ft e =
    match (ctx.prof, f.spec) with
    | Some prof, Some _ -> expr_rule_body ctx prof f.name ft e
    | _ ->
        if f.extensible then pf ft "(%a [@@warning \"-11\"])" (expr ctx) e
        else expr ctx ft e
  in
  pf ft "%s%a : %a =@;<1 2>%a" (flat_name f.name) params f.params ocaml_ty f.ret
    body f.body

(** The primitives that [expr] compiles inline. *)
let inline_prims = [ "type_of"; "tag_le" ]

(** The primitives that the rules implement, with their OCaml expression
    ([[@ocaml "e"]]): [expr] calls them in [Kanon_flat], like functions. *)
let impl_prims (p : program) = List.filter (fun q -> q.pocaml <> None) p.prims

(** The context of [expr] for the functions and primitives of [p]: the functions
    without parameters that are not recursive, and the implemented primitives
    without arguments, are constants. *)
let ctx_of ?(prof = None) ~public (p : program) =
  let consts =
    List.concat_map
      (function
        | [ f ] when f.params = [] && not (is_recursive [ f ]) -> [ f.name ]
        | _ -> [])
      (sccs p.fns)
    @ List.filter_map
        (fun q -> if q.pargs = [] then Some q.pname else None)
        (impl_prims p)
  in
  {
    prims =
      List.filter_map
        (fun q -> if q.pocaml = None then Some q.pname else None)
        p.prims;
    consts;
    public;
    prof;
  }

(** The primitives that [expr] calls in the module of the primitives, with their
    types and docs. *)
let prim_fns (p : program) =
  let ty t = Fmt.str "%a" ocaml_ty t in
  List.filter_map
    (fun q ->
      if List.mem q.pname inline_prims || q.pocaml <> None then None
      else
        Some
          ( plain_name q.pname,
            String.concat " -> " (List.map ty (q.pargs @ [ q.pret ])),
            q.pdoc ))
    p.prims

(** Checks that the language names the module of its primitives, if it has any.
*)
let check_prims (p : program) =
  match (prim_fns p, !lang.ocaml_prims) with
  | (f, _, _) :: _, None ->
      let loc =
        match List.find_opt (fun q -> plain_name q.pname = f) p.prims with
        | Some q -> q.ploc
        | None -> Location.none
      in
      raise
        (Check.Error
           ( loc,
             Fmt.str
               "%s is a primitive: [@@@@@@ocaml_prims \"M\"], in the \
                declaration of the language, names the OCaml module that \
                implements the primitives"
               f ))
  | _ -> ()

(** The nodes and the sorts of the language, whose destructors [as_foo] and
    [is_foo] the backend generates: the leaves and operators that the user
    declared, and the sorts (and not the kinds built by Kanon, nor the
    constructors of the other types). *)
let destructed () =
  List.filter
    (fun (c : constr) ->
      c.c_res = TSty
      || (c.c_res = TKind && not (List.mem c.c_name !lang.node_kinds))
      || Option.is_some (Check.node_of_op c))
    !lang.constrs

(** The suffix of the destructors of the node or sort [c]: its name in
    lowercase. *)
let destructor_suffix (c : constr) = String.lowercase_ascii c.c_name

(** Checks that two functions do not have the same OCaml name ([Bitvec.add_x]
    and [Bitvec_add.x] are both [bitvec_add_x]), nor two primitives (the module
    of the primitives implements them by their name without their module: rename
    one of [Int.size] and [Bitvec.size]). *)
let check_names (p : program) =
  let dup what loc name = function
    | Some other when other <> name ->
        raise
          (Check.Error
             ( loc,
               Fmt.str "%s and %s are both the %s %s" other name what
                 (if what = "function" then flat_name name else plain_name name)
             ))
    | _ -> ()
  in
  let seen = Hashtbl.create 16 in
  let check what key loc name =
    dup what loc name (Hashtbl.find_opt seen (what, key));
    Hashtbl.replace seen (what, key) name
  in
  List.iter
    (fun (f : fn) -> check "function" (flat_name f.name) f.floc f.name)
    p.fns;
  List.iter
    (fun (q : prim) -> check "primitive" (plain_name q.pname) q.ploc q.pname)
    p.prims

(** The destructors of [c]: [as_foo], which is the arguments of [c] (its
    parameters, then its operands, as in a pattern) in an option, and [is_foo].
*)
let destructors (c : constr) =
  let suffix = destructor_suffix c in
  let vars k x = List.init k (fun i -> Fmt.str "%s%d" x (i + 1)) in
  let tuple = function
    | [] -> "()"
    | [ x ] -> x
    | l -> "(" ^ String.concat ", " l ^ ")"
  in
  let params = vars (List.length c.c_args) "p" in
  (* the operands of an operator, and the type of the scrutinee *)
  let operands, ty =
    match (c.c_res, Check.node_of_op c) with
    | TSty, _ -> ([], "ty")
    | _, Some (kc, operands) ->
        ( (match kc.c_args with
          | [ _; Arg (TList _) ] -> [ "xs" ]
          | _ -> vars (List.length operands) "x"),
          "t" )
    | _, None -> ([], "t")
  in
  (* the pattern of [c], whose variables are [names] or blanks *)
  let pat ~blank =
    let name x = if blank then "_" else x in
    let ctor =
      match params with
      | [] -> c.c_name
      | l -> Fmt.str "%s (%s)" c.c_name (String.concat ", " (List.map name l))
    in
    match (c.c_res, Check.node_of_op c) with
    | TSty, _ -> ctor
    | _, Some (kc, _) ->
        Fmt.str "{ kind = %s (%s); _ }" kc.c_name
          (String.concat ", " (ctor :: List.map name operands))
    | _, None -> Fmt.str "{ kind = %s; _ }" ctor
  in
  [
    ( "as_" ^ suffix,
      fun ft ->
        pf ft
          "@[<hv 2>let as_%s (t : %s) =@ match[@@warning \"-11\"] t with %s -> \
           Some %s | _ -> None@]"
          suffix ty (pat ~blank:false)
          (tuple (params @ operands)) );
    ( "is_" ^ suffix,
      fun ft ->
        pf ft
          "@[<hv 2>let is_%s (t : %s) =@ match[@@warning \"-11\"] t with %s -> \
           true | _ -> false@]"
          suffix ty (pat ~blank:true) );
  ]

(** The name of the function that makes the sort [c] in its module: [t_] and the
    name of [c] in lowercase, without its [T] when it has one ([TBitVector] is
    [t_bitvector]). *)
let sort_val_name (c : constr) =
  let n = c.c_name in
  let n =
    if
      String.length n > 1
      && n.[0] = 'T'
      && Char.equal n.[1] (Char.uppercase_ascii n.[1])
      && n.[1] <> '_'
    then String.sub n 1 (String.length n - 1)
    else n
  in
  "t_" ^ String.lowercase_ascii n

(** The function of the sort [c]: its arguments are those of its constructor. A
    [nat] argument must be positive: it is {!sort_maker} that checks it. *)
let sort_ctor ft (c : constr) =
  let vars = List.mapi (fun i a -> (Fmt.str "a%d" (i + 1), a)) c.c_args in
  let param ft (x, a) = pf ft " (%s : %a)" x ocaml_arg a in
  pf ft "let %s%a : ty = %s" (sort_val_name c) (list ~sep:"" param) vars
    (match vars with
    | [] -> c.c_name
    | l when is_checked_sort c ->
        Fmt.str "Kanon_flat.%s %s" (sort_maker c)
          (String.concat " " (List.map fst l))
    | l -> Fmt.str "%s (%s)" c.c_name (String.concat ", " (List.map fst l)))

(** The functions that build the sorts that have a [nat] argument, at the start
    of [Kanon_flat]: a [nat] is a width, so the sort of a non-positive one is an
    [Invalid_argument], which the sorts of the rules and the functions of the
    sorts ({!sort_ctor}) share. Patterns, traversals and equalities do not build
    a sort from an argument that they did not already hold. *)
let sort_makers ft =
  let sorts = List.filter is_checked_sort !lang.constrs in
  if sorts <> [] then (
    pf ft
      "@ @[<v 2>let[@inline never] kanon__bad_nat (sort : string) (i : int) (n \
       : int) : 'a =@ Stdlib.invalid_arg (Stdlib.Printf.sprintf \"%%s: nat \
       argument %%d must be positive, got %%d\" sort i n)@]@ ";
    List.iter
      (fun (c : constr) ->
        let vars = List.mapi (fun i a -> (Fmt.str "a%d" (i + 1), a)) c.c_args in
        pf ft "@ @[<v 2>let[@inline] %s %a : ty =@ " (sort_maker c)
          (list ~sep:" " (fun ft (x, a) -> pf ft "(%s : %a)" x ocaml_arg a))
          vars;
        List.iteri
          (fun i (x, a) ->
            if a = Small then
              pf ft "if %s <= 0 then kanon__bad_nat %S %d %s@ else " x c.c_name
                (i + 1) x)
          vars;
        pf ft "%s (%a)@]@ " c.c_name (list (fun ft (x, _) -> pf ft "%s" x)) vars)
      sorts)

(** The module of the generated OCaml where the declaration at [loc] is: the
    Kanon module of its file (see {!Check.module_of_loc}), which may not be the
    name of a module that the output defines, [reserved], [Kanon_flat],
    [Kanon_flat_base] or Zarith's [Z], which it calls. *)
let module_of ?(reserved = []) (loc : Location.t) =
  let m = Option.value (Check.module_of_loc loc) ~default:"Kanon" in
  if
    List.mem m
      ("Kanon_flat" :: "Kanon_flat_base" :: "Kanon_profile" :: "Z" :: reserved)
  then
    raise
      (Check.Error
         ( loc,
           Fmt.str
             "the module %s has the name of a module that the generated code \
              uses"
             m ));
  m

(** The module of the primitives, which the tests call by its name once they
    open the rules: no module of the rules may have it. *)
let prims_reserved () =
  match !lang.ocaml_prims with
  | Some m -> [ List.hd (String.split_on_char '.' m) ]
  | None -> []

(** The name of the constructor of the leaf [c] in its module: [mk_] and the
    suffix of its destructors ([Int] gives [mk_int]). *)
let leaf_ctor_name (c : constr) = "mk_" ^ destructor_suffix c

(** The constructor of the leaf [c]: its arguments are those of [c] (a [nat] is
    an [int]), then its sort if {!Check.leaf_takes_sort}. *)
let leaf_ctor ft (c : constr) =
  let vars = List.mapi (fun i a -> (Fmt.str "p%d" (i + 1), a)) c.c_args in
  let vars =
    if Check.leaf_takes_sort c then vars @ [ ("s", Arg TSty) ] else vars
  in
  let param ft (x, a) = pf ft " (%s : %a)" x ocaml_arg a in
  let arg ft (x, a) =
    if a = Small then pf ft " (Z.of_int %s)" x else pf ft " %s" x
  in
  pf ft "let %s%a : t = Kanon_flat.kanon__leaf_%s%a" (leaf_ctor_name c)
    (list ~sep:"" param) vars c.c_name (list ~sep:"" arg) vars

(** An item of a module of the rules: [let name = ...], which [print] prints,
    declared at [loc]; a [block] has several lines. *)
type entry = {
  name : string;
  loc : Location.t;
  doc : string option;
  block : bool;
  is_fn : bool;
  print : Format.formatter -> unit;
}

(** The items of the modules of the rules, by Kanon module, in order of
    declaration: the functions of the sorts, the constructors of the leaves, the
    primitives (in the module of the primitives, or in [Kanon_flat] if they have
    an OCaml expression), the functions of the language (in [Kanon_flat], which
    the module aliases), and the destructors of the nodes and sorts. A name is
    that of one item of its module: if two have the same, one would hide the
    other. *)
let module_entries ?reserved (p : program) =
  let mods : (string * entry list ref) list ref = ref [] in
  let add m (e : entry) =
    match List.assoc_opt m !mods with
    | Some l ->
        (match List.find_opt (fun (o : entry) -> o.name = e.name) !l with
        | Some o ->
            raise
              (Check.Error
                 ( (if o.is_fn then o.loc else e.loc),
                   Fmt.str
                     "%s.%s: the module has two items of this name (a \
                      function, a destructor, the function of a sort or the \
                      constructor of a leaf): rename one of them"
                     m e.name ))
        | None -> ());
        l := !l @ [ e ]
    | None -> mods := !mods @ [ (m, ref [ e ]) ]
  in
  List.iter
    (fun (c : constr) ->
      if c.c_res = TSty then
        add
          (module_of ?reserved c.c_loc)
          {
            name = sort_val_name c;
            loc = c.c_loc;
            doc = c.c_doc;
            block = false;
            is_fn = false;
            print = (fun ft -> sort_ctor ft c);
          })
    !lang.constrs;
  List.iter
    (fun (c : constr) ->
      add
        (module_of ?reserved c.c_loc)
        {
          name = leaf_ctor_name c;
          loc = c.c_loc;
          doc = c.c_doc;
          block = false;
          is_fn = false;
          print = (fun ft -> leaf_ctor ft c);
        })
    (Check.leaves ());
  List.iter
    (fun (q : prim) ->
      match split_name q.pname with
      | Some (m, x) ->
          add m
            {
              name = x;
              loc = q.ploc;
              doc = q.pdoc;
              block = false;
              is_fn = true;
              print =
                (fun ft ->
                  match q.pocaml with
                  | Some _ ->
                      pf ft "let %s = Kanon_flat.%s" (id x) (flat_name q.pname)
                  | None ->
                      pf ft "let %s = %s.%s" (id x) (prims_module ()) (id x));
            }
      | None -> ())
    p.prims;
  List.iter
    (fun (f : fn) ->
      match split_name f.name with
      | Some (m, x) ->
          ignore (module_of ?reserved f.floc);
          add m
            {
              name = x;
              loc = f.floc;
              doc = f.fdoc;
              block = false;
              is_fn = true;
              print =
                (fun ft ->
                  pf ft "let %s = Kanon_flat.%s" (id x) (flat_name f.name));
            }
      | None -> ())
    p.fns;
  List.iter
    (fun (c : constr) ->
      List.iter
        (fun (name, print) ->
          add
            (module_of ?reserved c.c_loc)
            {
              name;
              loc = c.c_loc;
              doc = None;
              block = true;
              is_fn = false;
              print;
            })
        (destructors c))
    (destructed ());
  List.map (fun (m, l) -> (m, !l)) !mods

(** The header of the generated files of rules: the warnings, and the types of
    the language, opened from their module if they are not in scope. *)
let header ~sources ft =
  pf ft "@[<v>(* Generated by kanon from %a. Do not edit. *)@ @ "
    (list Format.pp_print_string)
    sources;
  (* every warning but unused match cases, which Kanon prunes *)
  pf ft "[@@@@@@warning \"-a+11\"]@ @ ";
  List.iter (pf ft "open %s@ @ ") !lang.ocaml_open;
  Option.iter (pf ft "open %s@ @ ") !lang.ocaml_types

(** Checks that the module of the primitives defines them, with their types. *)
let prim_sigs ft (p : program) =
  match prim_fns p with
  | [] -> ()
  | fns ->
      pf ft "@[<v 2>module _ : sig";
      (* a comment between two items would be ambiguous: documented items are
         set apart by blank lines *)
      ignore
        (List.fold_left
           (fun prev (f, t, d) ->
             if prev || d <> None then pf ft "@ ";
             pf ft "@ %aval %s : %s" doc d (id f) t;
             d <> None)
           false fns);
      pf ft "@]@ end = %s@ @ " (prims_module ())

(* ---------------------------------------------------------------- *)
(* Traversals *)

(** What a traversal does with the children, which [f] is applied to: [Map]
    rebuilds, [Iter] calls [f] for its effect, [Exists] is [true] when [f] is
    for one of them (the others are not looked at). *)
type act = Map | Iter | Exists

let act_name = function Map -> "map" | Iter -> "iter" | Exists -> "exists"

(** The name of the function that traverses the declared type [d], looking for
    values of the type [target] ([TTerm] or [TSty]). *)
let trav_name act target d =
  Printf.sprintf "kanon__%s%s_%s"
    (if target = TSty then "ty_" else "")
    (act_name act) d

(** The OCaml function, as text, of one argument, that applies [act] to the
    children of a value of the type [ty], those of the type [target], or none if
    [ty] has none. [f] is the function of the user, applied to each child, in
    the order of the arguments (the elements of a list or an array from the
    first, the components of a tuple from the left, the fields of a record in
    their order). *)
let rec mapper act target ty : string option =
  if not (Syntax.mentions target ty) then None
  else
    match ty with
    | t when t = target -> Some "f"
    | TList t ->
        Option.map
          (fun m ->
            match act with
            | Map -> Printf.sprintf "(kanon__list_map %s)" m
            | Iter -> Printf.sprintf "(List.iter %s)" m
            | Exists -> Printf.sprintf "(List.exists %s)" m)
          (mapper act target t)
    | TArray t ->
        Option.map
          (fun m ->
            match act with
            | Map -> Printf.sprintf "(kanon__iarray_map %s)" m
            | Iter -> Printf.sprintf "(Iarray.iter %s)" m
            | Exists -> Printf.sprintf "(Iarray.exists %s)" m)
          (mapper act target t)
    | TOption t ->
        Option.map
          (fun m ->
            match act with
            | Map ->
                Printf.sprintf
                  "(function Some x as o -> let y = %s x in if y == x then o \
                   else Some y | None -> None)"
                  m
            | Iter -> Printf.sprintf "(Option.iter %s)" m
            | Exists ->
                Printf.sprintf "(function Some x -> %s x | None -> false)" m)
          (mapper act target t)
    | TTuple l ->
        let ms = List.map (mapper act target) l in
        let a i = Printf.sprintf "a%d" (i + 1)
        and b i = Printf.sprintf "b%d" (i + 1) in
        let pat = String.concat ", " (List.mapi (fun i _ -> a i) l) in
        Some
          (match act with
          | Map ->
              let some f =
                List.concat (List.mapi (fun i m -> Option.to_list (f i m)) ms)
              in
              Printf.sprintf "(fun ((%s) as p) -> %sif %s then p else (%s))" pat
                (String.concat ""
                   (some (fun i ->
                        Option.map (fun m ->
                            Printf.sprintf "let %s = %s %s in " (b i) m (a i)))))
                (String.concat " && "
                   (some (fun i ->
                        Option.map (fun _ ->
                            Printf.sprintf "%s == %s" (b i) (a i)))))
                (String.concat ", "
                   (List.mapi (fun i m -> if m = None then a i else b i) ms))
          | Iter ->
              Printf.sprintf "(fun (%s) -> %s)" pat
                (String.concat "; "
                   (List.concat
                      (List.mapi
                         (fun i m ->
                           match m with
                           | Some m -> [ Printf.sprintf "%s %s" m (a i) ]
                           | None -> [])
                         ms)))
          | Exists ->
              Printf.sprintf "(fun (%s) -> %s)" pat
                (String.concat " || "
                   (List.concat
                      (List.mapi
                         (fun i m ->
                           match m with
                           | Some m -> [ Printf.sprintf "%s %s" m (a i) ]
                           | None -> [])
                         ms))))
    | TData d -> Some (Printf.sprintf "(%s f)" (trav_name act target d))
    | _ -> None

(** The body of [act] on the constructor [name] with the arguments [args], named
    [vars] ([(variable, type, kind of the argument)]), which [rebuild] makes the
    result of for [Map], from the names of the arguments: the children are done
    in order, whatever the evaluation order of OCaml. If [f] returns every child
    unchanged ([==]), [Map] returns [orig] and rebuilds nothing. *)
let trav_body ?(indent = "      ") act target ~orig ~rebuild
    (args : (string * ty * [ `Small | `Arg ]) list) =
  let ms = List.map (fun (x, t, _) -> (x, mapper act target t)) args in
  let var x =
    "y_"
    ^ String.concat ""
        (List.filter_map
           (function
             | '.' -> Some "_"
             | '\\' | '#' -> None
             | c -> Some (String.make 1 c))
           (List.of_seq (String.to_seq x)))
  in
  match act with
  | Map ->
      let mapped =
        List.filter_map (fun (x, m) -> Option.map (fun m -> (x, m)) m) ms
      in
      if mapped = [] then orig
      else
        String.concat ""
          (List.map
             (fun (x, m) ->
               Printf.sprintf "let %s = %s %s in\n%s" (var x) m x indent)
             mapped)
        ^ Printf.sprintf "if %s then %s else "
            (String.concat " && "
               (List.map
                  (fun (x, _) -> Printf.sprintf "%s == %s" (var x) x)
                  mapped))
            orig
        ^ rebuild
            (List.map2
               (fun (x, m) (_, _, k) ->
                 let v = if m = None then x else var x in
                 (v, k))
               ms args)
  | Iter ->
      String.concat "; "
        (List.concat_map
           (function
             | x, Some m -> [ Printf.sprintf "%s %s" m x ] | _, None -> [])
           ms)
  | Exists ->
      String.concat " || "
        (List.concat_map
           (function
             | x, Some m -> [ Printf.sprintf "%s %s" m x ] | _, None -> [])
           ms)

(** The functions that traverse the types of the language that contain values of
    the type [target], in one recursive group for each [act]. *)
let decl_traversals ft target =
  let decls =
    List.filter
      (fun (d : decl) ->
        (not (Check.generated_type d.d_name))
        && Syntax.mentions target (TData d.d_name))
      !lang.decls
  in
  List.iter
    (fun act ->
      List.iteri
        (fun i (d : decl) ->
          let name = trav_name act target d.d_name in
          let res =
            match act with
            | Map -> id d.d_name
            | Iter -> "unit"
            | Exists -> "bool"
          in
          let body =
            if d.d_fields <> [] then
              let args =
                List.map (fun (f, t) -> ("x." ^ id f, t, `Arg)) d.d_fields
              in
              trav_body ~indent:"  " act target ~orig:"x"
                ~rebuild:(fun vs ->
                  Printf.sprintf "{ x with %s }"
                    (String.concat "; "
                       (List.concat
                          (List.map2
                             (fun (f, _) (v, _) ->
                               if v = "x." ^ id f then []
                               else [ Printf.sprintf "%s = %s" (id f) v ])
                             d.d_fields vs))))
                args
            else
              let cases =
                List.filter_map
                  (fun (c : constr) ->
                    if c.c_res <> TData d.d_name then None
                    else
                      let args =
                        List.mapi
                          (fun i a ->
                            ( Printf.sprintf "a%d" (i + 1),
                              arg_ty a,
                              match a with Small -> `Small | Arg _ -> `Arg ))
                          c.c_args
                      in
                      let pat =
                        match args with
                        | [] -> c.c_name
                        | l ->
                            Printf.sprintf "%s (%s)" c.c_name
                              (String.concat ", "
                                 (List.map (fun (x, _, _) -> x) l))
                      in
                      let body =
                        trav_body act target ~orig:"x"
                          ~rebuild:(fun vs ->
                            match vs with
                            | [] -> c.c_name
                            | l ->
                                Printf.sprintf "%s (%s)" c.c_name
                                  (String.concat ", " (List.map fst l)))
                          args
                      in
                      let body =
                        if body = "" then
                          match act with
                          | Map -> "x"
                          | Iter -> "()"
                          | Exists -> "false"
                        else body
                      in
                      Some (Printf.sprintf "  | %s ->\n      %s" pat body))
                  !lang.constrs
              in
              "match x with\n" ^ String.concat "\n" cases
          in
          let body =
            if body = "" then
              match act with Map -> "x" | Iter -> "()" | Exists -> "false"
            else body
          in
          pf ft "%s"
            (Printf.sprintf "%s %s f (x : %s) : %s =\n  %s\n\n"
               (if i = 0 then "let rec" else "and")
               name (id d.d_name) res body))
        decls)
    [ Map; Iter; Exists ]

(** The nodes, with the types of their parameters and of their operands. *)
let trav_nodes () =
  List.filter_map
    (fun (c : constr) ->
      if
        (c.c_res = TKind && not (List.mem c.c_name !lang.node_kinds))
        || Option.is_some (Check.node_of_op c)
      then
        Some
          (c, match Check.node_of_op c with Some (_, ops) -> ops | None -> [])
      else None)
    !lang.constrs

let trav_node_args (c, operands) =
  let params = List.map (fun a -> arg_ty a) c.c_args in
  let kinds =
    List.map (function Small -> `Small | Arg _ -> `Arg) c.c_args
  in
  let ps = List.mapi (fun i t -> (Printf.sprintf "p%d" (i + 1), t)) params in
  let xs =
    List.mapi (fun i t -> (Printf.sprintf "x%d" (i + 1), t)) operands
  in
  let args =
    List.map2 (fun (x, t) k -> (x, t, k)) ps kinds
    @ List.map (fun (x, t) -> (x, t, `Arg)) xs
  in
  let ctor =
    match ps with
    | [] -> c.c_name
    | l ->
        Printf.sprintf "%s (%s)" c.c_name
          (String.concat ", " (List.map fst l))
  in
  let pat =
    match Check.node_of_op c with
    | Some (kc, _) ->
        Printf.sprintf "{ kind = %s (%s); _ }" kc.c_name
          (String.concat ", " (ctor :: List.map fst xs))
    | None -> Printf.sprintf "{ kind = %s; _ }" ctor
  in
  (args, pat)

let trav_rebuild (c : constr) vs =
  let typed = List.mem_assoc c.c_name !Check.node_typings in
  Printf.sprintf "kanon__rebuild_%s%s%s" c.c_name
    (if typed then "" else " v.ty")
    (String.concat ""
       (List.map
          (fun (v, k) ->
            if k = `Small then Printf.sprintf " (Z.of_int %s)" v else " " ^ v)
          vs))

let trav_node_case act (c, operands) =
  let args, pat = trav_node_args (c, operands) in
  if List.for_all (fun (_, t, _) -> mapper act TTerm t = None) args then None
  else
    let body = trav_body act TTerm ~orig:"v" ~rebuild:(trav_rebuild c) args in
    Some (Printf.sprintf "  | %s ->\n      %s\n" pat body)

let trav_fn_terms ft nodes doc act name ty_f res default =
  pf ft "%s"
    (Printf.sprintf
       "(** %s *)\n\
        let %s (f : %s) (v : t) : %s =\n\
       \  match v with\n\
        %s  | _ -> %s\n\n"
       doc name ty_f res
       (String.concat "" (List.filter_map (trav_node_case act) nodes))
       default)

let trav_map_doc =
  "One level: [f] on each direct child, in order; does not recurse. [v] \
   itself if [f] returns every child unchanged ([==]), else [v] rebuilt."
and trav_iter_doc =
  "One level: [f] on each direct child, in order; does not recurse."
and trav_exists_doc =
  "One level: whether [f] holds for a direct child, from the left; does not \
   recurse."
and trav_for_all_doc =
  "One level: whether [f] holds for every direct child, from the left; does \
   not recurse."

(** Read-only traversals emitted before [Kanon_flat_base] so primitives can use
    [iter_children], [exists_child] and [for_all_child]. *)
let traversals_pre ft =
  let nodes = trav_nodes () in
  pf ft "%s"
    "let rec kanon__list_map f l =\n\
    \  match l with\n\
    \  | [] -> l\n\
    \  | x :: r ->\n\
    \      let y = f x in\n\
    \      let s = kanon__list_map f r in\n\
    \      if y == x && s == r then l else y :: s\n\n";
  let rec has_array = function
    | TArray _ -> true
    | TList t | TOption t -> has_array t
    | TTuple l -> List.exists has_array l
    | _ -> false
  in
  if
    List.exists
      (fun (c : constr) -> List.exists (fun a -> has_array (arg_ty a)) c.c_args)
      !lang.constrs
    || List.exists
         (fun (d : decl) -> List.exists (fun (_, t) -> has_array t) d.d_fields)
         !lang.decls
    || List.exists (fun (_, ops) -> List.exists has_array ops) nodes
  then
    pf ft "%s"
      "let rec kanon__iarray_map_from f a i =\n\
      \  if i = Stdlib.Iarray.length a then a\n\
      \  else\n\
      \    let x = Stdlib.Iarray.get a i in\n\
      \    let y = f x in\n\
      \    if y == x then kanon__iarray_map_from f a (i + 1)\n\
      \    else\n\
      \      Stdlib.Iarray.init (Stdlib.Iarray.length a) (fun j ->\n\
      \          if j < i then Stdlib.Iarray.get a j\n\
      \          else if j = i then y\n\
      \          else f (Stdlib.Iarray.get a j))\n\n\
       let kanon__iarray_map f a = kanon__iarray_map_from f a 0\n\n";
  decl_traversals ft TTerm;
  decl_traversals ft TSty;
  trav_fn_terms ft nodes trav_iter_doc Iter "iter_children" "t -> unit" "unit" "()";
  trav_fn_terms ft nodes trav_exists_doc Exists "exists_child" "t -> bool" "bool"
    "false";
  pf ft "%s"
  @@ Printf.sprintf "(** %s *)\n%s" trav_for_all_doc
       "let for_all_child (f : t -> bool) (v : t) : bool =\n\
       \  not (exists_child (fun c -> not (f c)) v)\n\n"

(** The rebuilding traversals of the terms and of the sorts, emitted after
    [Kanon_flat_base] so they can call its smart constructors. *)
let traversals ft =
  let nodes = trav_nodes () in
  let map_doc = trav_map_doc
  and iter_doc = trav_iter_doc
  and exists_doc = trav_exists_doc
  and for_all_doc = trav_for_all_doc in
  trav_fn_terms ft nodes map_doc Map "map_children" "t -> t" "t" "v";
  pf ft "%s"
  @@ Printf.sprintf "(** %s *)\n%s"
       "One level: [f] on each direct child, in order, threading [acc] through \
        them; does not recurse. [v] itself if [f] returns every child \
        unchanged ([==]), else [v] rebuilt, as by [map_children]."
       "let fold_map_children (f : 'a -> t -> t * 'a) (acc : 'a) (v : t) : t * \
        'a =\n\
       \  let acc = ref acc in\n\
       \  let v =\n\
       \    map_children\n\
       \      (fun c ->\n\
       \        let c, a = f !acc c in\n\
       \        acc := a;\n\
       \        c)\n\
       \      v\n\
       \  in\n\
       \  (v, !acc)\n\n";
  let resimplify_case (c, operands) =
    if not (List.mem c.c_name !Check.smart_nodes) then None
    else
      let args, pat = trav_node_args (c, operands) in
      Some
        (Printf.sprintf "  | %s ->\n      %s\n" pat
           (trav_rebuild c (List.map (fun (x, _, k) -> (x, k)) args)))
  in
  pf ft "%s"
    (Printf.sprintf
       "(** %s *)\n\
        let resimplify (v : t) : t =\n\
       \  match v with\n\
        %s  | _ -> v\n\n"
       "[v] rebuilt from its direct children by the smart constructor of its \
        node, if it has one, else [v]; does not recurse."
       (String.concat "" (List.filter_map resimplify_case nodes)));
  (* the sorts *)
  let sorts = List.filter (fun (c : constr) -> c.c_res = TSty) !lang.constrs in
  let sort_case act (c : constr) =
    let args =
      List.mapi
        (fun i a ->
          ( Printf.sprintf "p%d" (i + 1),
            arg_ty a,
            match a with Small -> `Small | Arg _ -> `Arg ))
        c.c_args
    in
    if List.for_all (fun (_, t, _) -> mapper act TSty t = None) args then None
    else
      let pat =
        match args with
        | [] -> c.c_name
        | l ->
            Printf.sprintf "%s (%s)" c.c_name
              (String.concat ", " (List.map (fun (x, _, _) -> x) l))
      in
      let body =
        trav_body act TSty ~orig:"v"
          ~rebuild:(fun vs ->
            Printf.sprintf "%s (%s)" c.c_name
              (String.concat ", " (List.map fst vs)))
          args
      in
      Some (Printf.sprintf "  | %s ->\n      %s\n" pat body)
  in
  let fn_sorts doc act name ty_f res default =
    pf ft "%s"
      (Printf.sprintf
         "(** %s *)\n\
          let %s (f : %s) (v : ty) : %s =\n\
         \  match v with\n\
          %s  | _ -> %s\n\n"
         doc name ty_f res
         (String.concat "" (List.filter_map (sort_case act) sorts))
         default)
  in
  fn_sorts map_doc Map "map_ty_children" "ty -> ty" "ty" "v";
  fn_sorts iter_doc Iter "iter_ty_children" "ty -> unit" "unit" "()";
  fn_sorts exists_doc Exists "exists_ty_child" "ty -> bool" "bool" "false";
  pf ft "%s"
  @@ Printf.sprintf "(** %s *)\n%s" for_all_doc
       "let for_all_ty_child (f : ty -> bool) (v : ty) : bool =\n\
       \  not (exists_ty_child (fun c -> not (f c)) v)\n\n"

let emit_profile ft (names : (string * string * string) array) =
  pf ft "@[<v 2>module Kanon_profile = struct@ ";
  pf ft "@[<v 2>let names : (string * string * string) array = [|";
  Array.iter
    (fun (fn_name, arm_name, group_name) ->
      pf ft "@ (%S, %S, %S);" fn_name arm_name group_name)
    names;
  pf ft "@]@ |]@ @ ";
  pf ft
    "let counts : int array = Stdlib.Array.make (Stdlib.Array.length names) 0@ \
     @ ";
  pf ft
    "let reset () = Stdlib.Array.fill counts 0 (Stdlib.Array.length counts) 0@ \
     @ ";
  pf ft "@[<v 2>let dump_json (oc : Stdlib.out_channel) : unit =@ ";
  pf ft "Stdlib.output_string oc \"{\\n  \\\"rules\\\": [\\n\";@ ";
  pf ft "@[<v 2>Stdlib.Array.iteri@ (fun i (fn_name, arm_name, group_name) ->@ ";
  pf ft "let c = Stdlib.Array.unsafe_get counts i in@ ";
  pf ft "if i > 0 then Stdlib.output_string oc \",\\n\";@ ";
  pf ft
    "Stdlib.Printf.fprintf oc \"    {\\\"fn\\\": %%S, \\\"arm\\\": %%S, \
     \\\"group\\\": %%S, \\\"count\\\": %%d}\" fn_name arm_name group_name c)@ \
     names;@]@ ";
  pf ft "Stdlib.output_string oc \"\\n  ]\\n}\\n\"@]@ @ ";
  pf ft "@[<v 2>let () =@ ";
  pf ft "match Stdlib.Sys.getenv_opt \"KANON_RULE_PROFILE\" with@ ";
  pf ft "| None | Some \"\" -> ()@ ";
  pf ft "@[<v 2>| Some path ->@ ";
  pf ft "Stdlib.at_exit (fun () ->@ ";
  pf ft "Stdlib.Out_channel.with_open_text path dump_json)@]@]@]@ ";
  pf ft "end@ @ "

let program ?(ablation = Ablation.default) ~sources ft (p : program) =
  check_prims p;
  let groups = sccs p.fns in
  (* the groups that call the traversals, directly or not, which come after
     them, in [Kanon_flat], which includes the module of the others,
     [Kanon_flat_base]: none of the functions that the traversals call, which
     are not [@no_lean], calls them (see [Check.program]) *)
  let after =
    List.fold_left
      (fun after group ->
        let callees = List.concat_map (fun (f : fn) -> calls [] f.body) group in
        if
          List.exists
            (fun g ->
              List.mem_assoc g traversal_builtins
              || List.exists (List.exists (fun (f : fn) -> f.name = g)) after)
            callees
        then after @ [ group ]
        else after)
      [] groups
  in
  let groups = List.filter (fun g -> not (List.memq g after)) groups in
  let prof_info =
    if ablation.instrument_rules then Some (Ablation.assign_counters ablation p)
    else None
  in
  let ctx = ctx_of ~prof:(Option.map snd prof_info) ~public:false p in
  let mods = module_entries ~reserved:(prims_reserved ()) p in
  check_names p;
  let print_groups groups =
    List.iteri
      (fun n group ->
        let kw =
          match group with
          | _ when is_recursive group -> "let rec"
          | [ f ] when f.params <> [] && weight f.body <= 12 -> "let[@inline]"
          | _ -> "let"
        in
        List.iteri
          (fun i f ->
            if n > 0 && i = 0 then pf ft "@ ";
            pf ft "@ @[<hv 2>%s %a@]" (if i = 0 then kw else "and") (fn ctx) f)
          group)
      groups
  in
  header ~sources ft;
  prim_sigs ft p;
  Option.iter (fun (names, _) -> emit_profile ft names) prof_info;
  pf ft "%a@ " ocaml_doc
    "The functions of the language, in one recursive group, by their flat \
     name: the module in lowercase, an underscore, and the name. The modules \
     below are their names. Not meant to be used.";
  let first = if after = [] then "Kanon_flat" else "Kanon_flat_base" in
  if !lang.traversals then traversals_pre ft;
  pf ft "@[<v 2>module %s = struct" first;
  List.iter
    (fun q ->
      pf ft "@ @[<hv 2>let %s : %s =@ (%s)@]@ " (flat_name q.pname)
        (String.concat " -> "
           (List.map (Fmt.str "%a" ocaml_ty) (q.pargs @ [ q.pret ])))
        (Option.get q.pocaml))
    (impl_prims p);
  sort_makers ft;
  print_groups groups;
  pf ft "@]@ end@ @ ";
  if !lang.traversals then (
    pf ft "%a@ open %s@ @ " ocaml_doc
      "The traversals of the terms and sorts, which are not in a module." first;
    traversals ft);
  if after <> [] then (
    pf ft "%a@ " ocaml_doc
      "The functions of the language that call the traversals, after them.";
    pf ft "@[<v 2>module Kanon_flat = struct@ include Kanon_flat_base";
    print_groups after;
    pf ft "@]@ end@ @ ");
  List.iter
    (fun (m, entries) ->
      pf ft "%a@ " ocaml_doc
        (Fmt.str "The Kanon module %s." (String.uncapitalize_ascii m));
      pf ft "@[<v 2>module %s = struct" m;
      let prev = ref false in
      List.iteri
        (fun i (e : entry) ->
          pf ft "@ ";
          if i > 0 && (e.block || e.doc <> None || !prev) then pf ft "@ ";
          prev := e.block || e.doc <> None;
          doc ft e.doc;
          e.print ft)
        entries;
      pf ft "@]@ end@ @ ")
    mods;
  pf ft "@]@."

(* ---------------------------------------------------------------- *)
(* The types *)

(** The constructors of the declared type [d]. *)
let constrs_of (d : decl) =
  List.filter (fun c -> decl_name c.c_res = Some d.d_name) !lang.constrs

(** Checks that the abstract types have OCaml types ([[@ocaml]]); [t] and [ty]
    may be empty instead. *)
let check_abstract (d : decl) =
  if
    constrs_of d = []
    && d.d_fields = []
    && d.d_ocaml = None
    && not (d.d_name = "kind" || d.d_name = "ty")
  then
    raise
      (Check.Error
         ( d.d_loc,
           Fmt.str "type %s is abstract: [@ocaml \"M.t\"] gives its OCaml type"
             d.d_name ))

(** The OCaml definition of the declared type [d], after [type] or [and]: an
    abstract type is its [[@ocaml]] type, and a record or a variant with an
    [[@ocaml]] type re-exports it, so that OCaml checks that they agree. *)
let type_def ft (d : decl) =
  let reexport ft = Option.iter (pf ft " %s =") in
  let arg ft = function Small -> pf ft "int" | Arg t -> ocaml_ty ft t in
  match (constrs_of d, d.d_fields, d.d_ocaml) with
  | [], [], Some o -> pf ft "%s = %s" (id d.d_name) o
  | [], [], None -> pf ft "%s = |" (id d.d_name)
  | [], fields, o ->
      pf ft "%s =%a {" (id d.d_name) reexport o;
      List.iter (fun (f, t) -> pf ft "@ %s : %a;" (id f) ocaml_ty t) fields;
      pf ft "@;<1 -2>}"
  | cs, _, o ->
      pf ft "%s =%a" (id d.d_name) reexport o;
      List.iter
        (fun c ->
          match c.c_args with
          | [] -> pf ft "@ | %s%a" c.c_name doc_after c.c_doc
          | args ->
              pf ft "@ | %s of %a%a" c.c_name (list ~sep:" * " arg) args
                doc_after c.c_doc)
        cs

(** The equality [equal_d] and the hash [hash_d] of the type [d], in a recursive
    definition: structural, but of the tags of terms, and on abstract types,
    [[@equal]] (or [Stdlib.( = )]) and [[@hash]] (or [Hashtbl.hash]). A
    constructor is hashed by its index, combined with its arguments. *)
let eq_hash_def ft (d : decl) =
  let n = d.d_name in
  let ty = id n in
  (* the arguments of the constructor [c], as variables [x1], [x2], ... *)
  let args x (c : constr) =
    List.mapi (fun i a -> (a, Printf.sprintf "%s%d" x (i + 1))) c.c_args
  in
  let pat x (c : constr) =
    match args x c with
    | [] -> c.c_name
    | [ (_, a) ] -> Printf.sprintf "%s %s" c.c_name a
    | l ->
        Printf.sprintf "%s (%s)" c.c_name (String.concat ", " (List.map snd l))
  in
  let equal ft = function
    | Small, a, b -> pf ft "Stdlib.Int.equal %s %s" a b
    | Arg t, a, b -> pf ft "%a %s %s" equal_fn t a b
  in
  let hash ft = function
    | `Index i -> pf ft "%d" i
    | `Arg (Small, x) -> pf ft "%s" x
    | `Arg (Arg t, x) -> pf ft "%a %s" hash_fn t x
  in
  let conj ft =
    pf ft "@[<hov>%a@]"
      (Format.pp_print_list ~pp_sep:(fun ft () -> pf ft " &&@ ") equal)
  in
  match (constrs_of d, d.d_fields) with
  | [], [] when d.d_ocaml = None ->
      (* an empty type *)
      pf ft "and equal_%s (_ : %s) (_ : %s) = true@ @ and hash_%s (_ : %s) = 0"
        n ty ty n ty
  | [], [] ->
      pf ft
        "and equal_%s (a : %s) (b : %s) = %s a b@ @ and hash_%s (a : %s) = %s a"
        n ty ty
        (Option.value d.d_equal ~default:"Stdlib.( = )")
        n ty
        (Option.value d.d_hash ~default:"Stdlib.Hashtbl.hash")
  | [], fields ->
      let fs x = List.map (fun (f, t) -> (Arg t, x ^ "." ^ id f)) fields in
      pf ft "@[<hv 2>and equal_%s (a : %s) (b : %s) =@ %a@]@ @ " n ty ty conj
        (List.map2 (fun (t, a) (_, b) -> (t, a, b)) (fs "a") (fs "b"));
      pf ft "@[<hv 2>and hash_%s (a : %s) =@ %a@]" n ty (combine hash)
        (List.map (fun a -> `Arg a) (fs "a"))
  | cs, _ ->
      pf ft "@[<v 2>and equal_%s (a : %s) (b : %s) =@ match (a, b) with" n ty ty;
      List.iter
        (fun c ->
          pf ft "@ @[<hv 4>| %s, %s ->@ %a@]" (pat "a" c) (pat "b" c)
            (fun ft -> function [] -> pf ft "true" | l -> conj ft l)
            (List.map2
               (fun (t, a) (_, b) -> (t, a, b))
               (args "a" c) (args "b" c)))
        cs;
      if List.length cs > 1 then pf ft "@ | _ -> false";
      pf ft "@]@ @ @[<v 2>and hash_%s (a : %s) =@ match a with" n ty;
      List.iteri
        (fun i c ->
          match args "a" c with
          | [] -> pf ft "@ | %s -> %d" (pat "a" c) i
          | l ->
              pf ft "@ @[<hv 4>| %s ->@ %a@]" (pat "a" c) (combine hash)
                (`Index i :: List.map (fun a -> `Arg a) l))
        cs;
      pf ft "@]"

(** The structural comparison at type [t], emitted when [--hashcons=off]. *)
let rec compare_fn ft = function
  | TInt -> pf ft "Z.compare"
  | TBool -> pf ft "Stdlib.Bool.compare"
  | TUnit -> pf ft "Stdlib.Unit.compare"
  | TTerm -> pf ft "compare_t"
  | (TKind | TSty | TData _) as t -> pf ft "compare_%s" (decl_of_ty t).d_name
  | TTuple l ->
      let xs p = List.mapi (fun i _ -> Printf.sprintf "%s%d" p (i + 1)) l in
      let items =
        List.map2
          (fun t (a, b) -> (Arg t, a, b))
          l
          (List.combine (xs "a") (xs "b"))
      in
      pf ft "(fun (%s) (%s) -> %a)"
        (String.concat ", " (xs "a"))
        (String.concat ", " (xs "b"))
        chain_compare items
  | TOption t -> pf ft "(Stdlib.Option.compare %a)" compare_fn t
  | TList t -> pf ft "(Stdlib.List.compare %a)" compare_fn t
  | TArray t -> pf ft "(Stdlib.Iarray.compare %a)" compare_fn t
  | TArrow _ -> invalid_arg "Gen_ocaml.compare_fn: a function type"

and cmp_item ft = function
  | Small, a, b -> pf ft "Stdlib.Int.compare %s %s" a b
  | Arg t, a, b -> pf ft "%a %s %s" compare_fn t a b

and chain_compare ft = function
  | [] -> pf ft "0"
  | [ item ] -> cmp_item ft item
  | item :: rest ->
      pf ft "@[<hv>(let c = %a in@ if c <> 0 then c else %a)@]" cmp_item item
        chain_compare rest

(** Structural [compare_d] for the type [d], emitted when [--hashcons=off]. *)
let compare_def ft (d : decl) =
  let n = d.d_name in
  let ty = id n in
  let args x (c : constr) =
    List.mapi (fun i a -> (a, Printf.sprintf "%s%d" x (i + 1))) c.c_args
  in
  let pat x (c : constr) =
    match args x c with
    | [] -> c.c_name
    | [ (_, a) ] -> Printf.sprintf "%s %s" c.c_name a
    | l ->
        Printf.sprintf "%s (%s)" c.c_name (String.concat ", " (List.map snd l))
  in
  match (constrs_of d, d.d_fields) with
  | [], [] when d.d_ocaml = None ->
      pf ft "and compare_%s (_ : %s) (_ : %s) = 0" n ty ty
  | [], [] ->
      pf ft "and compare_%s (a : %s) (b : %s) = Stdlib.compare a b" n ty ty
  | [], fields ->
      let fs x = List.map (fun (f, t) -> (Arg t, x ^ "." ^ id f)) fields in
      pf ft "@[<hv 2>and compare_%s (a : %s) (b : %s) =@ %a@]" n ty ty
        chain_compare
        (List.map2 (fun (t, a) (_, b) -> (t, a, b)) (fs "a") (fs "b"))
  | cs, _ ->
      pf ft "@[<v 2>and compare_%s (a : %s) (b : %s) =@ match (a, b) with" n ty
        ty;
      List.iter
        (fun c ->
          pf ft "@ @[<hv 4>| %s, %s ->@ %a@]" (pat "a" c) (pat "b" c)
            chain_compare
            (List.map2
               (fun (t, a) (_, b) -> (t, a, b))
               (args "a" c) (args "b" c)))
        cs;
      if List.length cs > 1 then (
        pf ft "@ @[<v 4>| _ ->@ let idx = function";
        List.iteri
          (fun i c ->
            if c.c_args = [] then pf ft " | %s -> %d" c.c_name i
            else pf ft " | %s _ -> %d" c.c_name i)
          cs;
        pf ft "@ in@ Stdlib.Int.compare (idx a) (idx b)@]");
      pf ft "@]"

(** The printer of the values of the type [ty], as an OCaml expression: the
    natural printer of a base type, [pp] for terms, [pp_ty] for sorts, [pp_foo]
    for a declared type [foo], and the helpers of {!printers} for the lists,
    arrays and options. *)
let rec printer = function
  | TInt -> "Z.pp_print"
  | TBool -> "Stdlib.Format.pp_print_bool"
  | TUnit -> "(fun ft () -> Stdlib.Format.pp_print_string ft \"()\")"
  | TTerm -> "pp"
  | TSty -> "pp_ty"
  | TKind -> invalid_arg "Gen_ocaml.printer: kind"
  | TData d -> "pp_" ^ d
  | TList t -> Printf.sprintf "(kanon__pp_seq \"[\" \"]\" %s)" (printer t)
  | TArray t ->
      Printf.sprintf
        "(fun ft a -> kanon__pp_seq \"[|\" \"|]\" %s ft (Stdlib.Iarray.to_list \
         a))"
        (printer t)
  | TOption t -> Printf.sprintf "(kanon__pp_option %s)" (printer t)
  | TArrow _ -> invalid_arg "Gen_ocaml.printer: a function type"
  | TTuple l ->
      let xs = List.mapi (fun i _ -> Printf.sprintf "a%d" (i + 1)) l in
      Printf.sprintf
        "(fun ft (%s) -> Stdlib.Format.fprintf ft \"@[<hov 1>(%s)@]\" %s)"
        (String.concat ", " xs)
        (String.concat ",@ " (List.map (fun _ -> "%a") l))
        (String.concat " "
           (List.map2 (fun t x -> Printf.sprintf "%s %s" (printer t) x) l xs))

let arg_printer = function
  | Small -> "Stdlib.Format.pp_print_int"
  | Arg t -> printer t

(** The printing of the constructor [name] applied to the values [args] (with
    their printers): [Name(a, b)], or [Name] without arguments. *)
let print_app ft name (args : (string * string) list) =
  match args with
  | [] -> pf ft "Stdlib.Format.pp_print_string ft %S" name
  | l ->
      pf ft "Stdlib.Format.fprintf ft \"@@[<hov 2>%s(%s)@@]\" %s" name
        (String.concat ",@ " (List.map (fun _ -> "%a") l))
        (String.concat " "
           (List.map (fun (p, x) -> Printf.sprintf "%s %s" p x) l))

(** The printers of the terms, [pp], of the sorts, [pp_ty], and of the declared
    types, [pp_foo], in one recursive group. A node with a [[@pp "F"]] is
    printed by [F], applied to [pp] if the node has children, then to its
    parameters and operands. A node of a notation is its literal, a node without
    parameters that has an infix or a prefix operator is in its notation, in
    parentheses, and any other node, sort or constructor is its name, applied to
    its arguments. A record is in OCaml syntax, and a value of an abstract type
    is printed by its [[@pp]], or else is [<foo>]. *)
let printers ft =
  pf ft "@[<v 2>let kanon__pp_seq (o : string) (c : string) pp ft l =@ ";
  pf ft "%s@]@ @ "
    "Stdlib.Format.fprintf ft \"@[<hov 1>%s%a%s@]\" o \
     (Stdlib.Format.pp_print_list ~pp_sep:(fun ft () -> Stdlib.Format.fprintf \
     ft \";@ \") pp) l c";
  pf ft "@[<v 2>let kanon__pp_option pp ft = function@ ";
  pf ft "| None -> Stdlib.Format.pp_print_string ft \"None\"@ ";
  pf ft
    "| Some x -> Stdlib.Format.fprintf ft \"@@[<hov 2>Some(%%a)@@]\" pp x@]@ @ ";
  let vars x l =
    List.mapi (fun i a -> (a, Printf.sprintf "%s%d" x (i + 1))) l
  in
  let operators =
    List.filter
      (fun (o : operator) ->
        o.params = []
        &&
        match find_constr o.node with
        | Some c -> c.c_args = []
        | None -> false)
      !lang.operators
  in
  let node_case ft (c : constr) =
    let ps = vars "p" c.c_args in
    let ctor =
      match ps with
      | [] -> c.c_name
      | l -> Fmt.str "%s (%s)" c.c_name (String.concat ", " (List.map snd l))
    in
    let ops =
      match Check.node_of_op c with Some (_, ops) -> vars "x" ops | None -> []
    in
    let pat =
      match Check.node_of_op c with
      | Some (kc, _) ->
          Fmt.str "%s (%s)" kc.c_name
            (String.concat ", " (ctor :: List.map snd ops))
      | None -> ctor
    in
    let operator arity =
      List.find_opt
        (fun (o : operator) -> o.node = c.c_name && o.arity = arity)
        operators
    in
    pf ft "@ @[<hv 4>| %s ->@ " pat;
    (match (ps, List.map fst ops) with
    | _ when List.mem_assoc c.c_name !lang.node_pps ->
        let children =
          List.exists (Syntax.mentions TTerm)
            (List.map (fun (a, _) -> arg_ty a) ps @ List.map fst ops)
        in
        pf ft "%s%s ft%s"
          (List.assoc c.c_name !lang.node_pps)
          (if children then " pp" else "")
          (String.concat ""
             (List.map (fun x -> " " ^ x) (List.map snd ps @ List.map snd ops)))
    | [ (a, x) ], [] when List.mem c.c_name !lang.notations ->
        pf ft "%s ft %s" (arg_printer a) x
    | [], [ TTerm; TTerm ] when operator 2 <> None ->
        pf ft
          "Stdlib.Format.fprintf ft \"@@[<hov 1>(%%a %%s@@ %%a)@@]\" pp x1 %S \
           pp x2"
          (Option.get (operator 2)).sym
    | [], [ TTerm ] when operator 1 <> None ->
        let sym =
          match (Option.get (operator 1)).sym with "~-" -> "-" | s -> s
        in
        let word = match sym.[0] with 'a' .. 'z' -> " " | _ -> "" in
        pf ft "Stdlib.Format.fprintf ft \"@@[<hov 1>(%%s%%a)@@]\" %S pp x1"
          (sym ^ word)
    | _ ->
        print_app ft c.c_name
          (List.map (fun (a, x) -> (arg_printer a, x)) ps
          @ List.map (fun (t, x) -> (printer t, x)) ops));
    pf ft "@]"
  in
  let ctor_case ft (c : constr) =
    let xs = vars "x" c.c_args in
    let pat =
      match xs with
      | [] -> c.c_name
      | l -> Fmt.str "%s (%s)" c.c_name (String.concat ", " (List.map snd l))
    in
    pf ft "@ @[<hv 4>| %s ->@ %a@]" pat
      (fun ft () ->
        print_app ft c.c_name (List.map (fun (a, x) -> (arg_printer a, x)) xs))
      ()
  in
  let nodes = List.map fst (trav_nodes ()) in
  pf ft "@[<v 2>let rec pp (ft : Stdlib.Format.formatter) (a : t) : unit =@ ";
  pf ft "@[<v>match a.kind with";
  if nodes = [] then pf ft " _ -> ." else List.iter (node_case ft) nodes;
  pf ft "@]@]";
  let decl_case (d : decl) =
    let cs = constrs_of d in
    pf ft
      "@ @ @[<v 2>and pp_%s (ft : Stdlib.Format.formatter) (a : %s) : unit =@ "
      d.d_name (id d.d_name);
    (match (cs, d.d_fields) with
    | [], [] when d.d_name = "ty" -> pf ft "match a with _ -> ."
    | [], [] -> (
        match d.d_pp with
        | Some f -> pf ft "%s ft a" f
        | None when d.d_ocaml = None -> pf ft "match a with _ -> ."
        | None ->
            pf ft "Stdlib.Format.pp_print_string ft %S" ("<" ^ d.d_name ^ ">"))
    | [], fields ->
        pf ft "Stdlib.Format.fprintf ft \"@@[<hv 2>{ %s }@@]\" %s"
          (String.concat ";@ "
             (List.map (fun (f, _) -> Fmt.str "%s = %%a" f) fields))
          (String.concat " "
             (List.map
                (fun (f, t) -> Fmt.str "%s a.%s" (printer t) (id f))
                fields))
    | cs, _ ->
        pf ft "@[<v>match a with";
        List.iter (ctor_case ft) cs;
        pf ft "@]");
    pf ft "@]"
  in
  List.iter
    (fun (d : decl) ->
      if d.d_name = "ty" || not (Check.generated_type d.d_name) then decl_case d)
    !lang.decls

(** The types of the language, standalone: one recursive group, with terms
    hash-consed records [{ kind; ty; tag }], where [kind] are the leaf nodes and
    the operators of each arity; their equalities and hashes; [compare_t], the
    order of the tags of terms; and [node], the hash-consed term of a kind and a
    type, in a table of ephemerons keyed on the terms (which equalities and
    hashes ignore their tags). The tags of terms are unique, and increase with
    their creation. The table is not safe across domains (TODO). *)
let types ~sources ft =
  List.iter check_abstract !lang.decls;
  pf ft "@[<v>(* Generated by kanon from %a. Do not edit. *)@ @ "
    (list Format.pp_print_string)
    sources;
  pf ft "[@@@@@@warning \"-a\"]@ @ ";
  List.iter (pf ft "open %s@ @ ") !lang.ocaml_open;
  List.iteri
    (fun i d ->
      pf ft "%a@[<v 2>%s %a@]@ @ " doc d.d_doc
        (if i = 0 then "type" else "and")
        type_def d)
    !lang.decls;
  pf ft "@[<v 2>and t = {@ kind : kind;@ ty : ty;@ tag : int;@;<1 -2>}@]@ @ ";
  pf ft "let hash_combine x y = (x * 65599) + y@ @ ";
  if !lang.hashcons = `Off then (
    pf ft
      "@[<v 2>let rec equal_t (a : t) (b : t) =@ a == b@ || (Stdlib.Int.equal \
       a.tag b.tag && equal_kind a.kind b.kind@ && equal_ty a.ty b.ty)@]@ @ ";
    pf ft "and hash_t (a : t) = a.tag@ @ ";
    pf ft
      "@[<v 2>and compare_t (a : t) (b : t) =@ if a == b then 0@ else@ let c = \
       Stdlib.Int.compare a.tag b.tag in@ if c <> 0 then c@ else@ let c = \
       compare_kind a.kind b.kind in@ if c <> 0 then c else compare_ty a.ty \
       b.ty@]@ @ ";
    List.iter
      (fun d -> pf ft "%a@ @ %a@ @ " eq_hash_def d compare_def d)
      !lang.decls)
  else (
    pf ft "let rec equal_t (a : t) (b : t) = Stdlib.Int.equal a.tag b.tag@ @ ";
    pf ft "and hash_t (a : t) = a.tag@ @ ";
    pf ft "and compare_t (a : t) (b : t) = Stdlib.Int.compare a.tag b.tag@ @ ";
    List.iter (fun d -> pf ft "%a@ @ " eq_hash_def d) !lang.decls);
  pf ft "(* Not safe across domains (TODO). *)@ ";
  pf ft "@[<v 2>let node : kind -> ty -> t =@ ";
  (match !lang.hashcons with
  | `Off ->
      pf ft
        "fun kind ty ->@ { kind; ty; tag = hash_combine (hash_kind kind) \
         (hash_ty ty) }@]@ @ "
  | `Weak ->
      pf ft
        "@[<v 2>let module H = Stdlib.Weak.Make (struct@ type nonrec t = t@ ";
      pf ft
        "let equal (a : t) (b : t) = equal_kind a.kind b.kind && equal_ty a.ty \
         b.ty@ ";
      pf ft "let hash (a : t) = hash_combine (hash_kind a.kind) (hash_ty a.ty)@]@ ";
      pf ft "end) in@ let table = H.create 1024 and tags = ref 0 in@ ";
      pf ft "@[<v 2>fun kind ty ->@ let v : t = { kind; ty; tag = !tags } in@ ";
      pf ft "let t = H.merge table v in@ ";
      pf ft "if t == v then incr tags;@ t@]@]@ @ "
  | (`Ephemeron | `Strong) as k ->
      let tbl_mod =
        match k with
        | `Ephemeron -> "Stdlib.Ephemeron.K1.Make"
        | `Strong -> "Stdlib.Hashtbl.Make"
      in
      pf ft
        "@[<v 2>let module H = %s (struct@ type nonrec t = t@ " tbl_mod;
      pf ft
        "let equal (a : t) (b : t) = equal_kind a.kind b.kind && equal_ty a.ty \
         b.ty@ ";
      pf ft "let hash (a : t) = hash_combine (hash_kind a.kind) (hash_ty a.ty)@]@ ";
      pf ft "end) in@ let table = H.create 1024 and tags = ref 0 in@ ";
      pf ft "@[<v 2>fun kind ty ->@ let v : t = { kind; ty; tag = -1 } in@ ";
      pf ft "@[<v>match H.find table v with@ | t -> t@ ";
      pf ft "@[<v 2>| exception Not_found ->@ ";
      pf ft "let t = { v with tag = !tags } in@ incr tags;@ H.add table t t;@ ";
      pf ft "t@]@]@]@]@ @ ");
  printers ft;
  pf ft "@]@."
