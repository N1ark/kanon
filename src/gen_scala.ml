(** Scala 2.13 backend. Emits a single self-contained Scala file for a Kanon
    language and its rules:
    - In standalone mode (no [[@@@scala_term]]), defines [Term], [Kind], [Ty],
      operator enums, declared types, hash-consed [node], and all functions and
      rules inside [object GeneratedRules] (or [[@@@scala_object]]).
    - In host-term mode ([[@@@scala_term "Term"]]), emits smart-constructor rule
      methods directly against an existing host Scala term hierarchy, passing a
      [raw] fallback constructor callback into each rule method. *)

open Syntax

let pf = Format.fprintf

let keywords =
  [
    "abstract";
    "case";
    "catch";
    "class";
    "def";
    "do";
    "else";
    "extends";
    "false";
    "final";
    "finally";
    "for";
    "forSome";
    "if";
    "implicit";
    "import";
    "lazy";
    "match";
    "new";
    "null";
    "object";
    "override";
    "package";
    "private";
    "protected";
    "return";
    "sealed";
    "super";
    "this";
    "throw";
    "trait";
    "true";
    "try";
    "type";
    "val";
    "var";
    "while";
    "with";
    "yield";
  ]

(** Escapes a Kanon identifier for Scala 2.13: primes become [$prime] (which
    Kanon identifiers cannot contain), and Scala keywords are backtick-quoted.
*)
let id x =
  let x =
    if String.contains x '\'' then
      String.concat "$prime" (String.split_on_char '\'' x)
    else x
  in
  if List.mem x keywords then "`" ^ x ^ "`" else x

let list ?(sep = ", ") pp ft l =
  Format.pp_print_list ~pp_sep:(fun ft () -> pf ft "%s" sep) pp ft l

let is_host_mode () = Option.is_some !lang.scala_term
let term_ty_name () = Option.value ~default:"Term" !lang.scala_term
let sort_ty_name () = Option.value ~default:"Ty" !lang.scala_ty
let object_name () = Option.value ~default:"GeneratedRules" !lang.scala_object

let validate_object_name name =
  if
    name = ""
    || (not (name.[0] >= 'A' && name.[0] <= 'Z'))
    || not
         (String.for_all
            (function
              | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false)
            name)
  then
    raise
      (Check.Error
         ( Location.none,
           Fmt.str "the Scala object %S is not a valid Scala identifier" name ))

let file_name () =
  let obj = object_name () in
  validate_object_name obj;
  obj ^ ".scala"

let scala_type_name d_name =
  match d_name with
  | "kind" -> "Kind"
  | "ty" -> sort_ty_name ()
  | s when Check.generated_type s -> String.capitalize_ascii s ^ "Op"
  | s -> String.capitalize_ascii s

let scala_constr_name (c : constr) =
  match List.assoc_opt c.c_name !lang.scala_constrs with
  | Some s -> s
  | None -> Option.value ~default:(id c.c_name) c.c_scala

let scala_constr_bool (c : constr) =
  match List.assoc_opt c.c_name !lang.scala_bools with
  | Some b -> Some b
  | None -> c.c_scala_bool

let prim_scala_impl (q : prim) =
  match List.assoc_opt q.pname !lang.scala_prim_impls with
  | Some s -> Some s
  | None -> (
      match List.assoc_opt (plain_name q.pname) !lang.scala_prim_impls with
      | Some s -> Some s
      | None -> q.pscala)

let is_shadowed name =
  List.exists (fun (c : constr) -> scala_constr_name c = name) !lang.constrs
  || List.exists (fun (d : decl) -> scala_type_name d.d_name = name) !lang.decls

let builtin_ty name = if is_shadowed name then "scala." ^ name else name

let rec scala_ty ft = function
  | TInt -> pf ft "%s" (builtin_ty "BigInt")
  | TBool -> pf ft "%s" (builtin_ty "Boolean")
  | TUnit -> pf ft "%s" (builtin_ty "Unit")
  | TTerm -> pf ft "%s" (term_ty_name ())
  | TKind -> pf ft "Kind"
  | TSty -> pf ft "%s" (sort_ty_name ())
  | TData s -> (
      let d = decl_of_ty (TData s) in
      match d.d_scala with
      | Some sc -> pf ft "%s" sc
      | None -> pf ft "%s" (scala_type_name d.d_name))
  | TTuple [] -> pf ft "%s" (builtin_ty "Unit")
  | TTuple [ t ] -> scala_ty ft t
  | TTuple l -> pf ft "(%a)" (list scala_ty) l
  | TOption t -> pf ft "%s[%a]" (builtin_ty "Option") scala_ty t
  | TList t -> pf ft "%s[%a]" (builtin_ty "List") scala_ty t
  | TArray t -> pf ft "%s[%a]" (builtin_ty "IndexedSeq") scala_ty t
  | TArrow (a, b) -> pf ft "(%a => %a)" scala_ty a scala_ty b

let scala_arg ft = function
  | Small -> pf ft "%s" (builtin_ty "Int")
  | Arg t -> scala_ty ft t

let pp_typed_id ft (x, t) =
  let x = id x in
  if String.ends_with ~suffix:"_" x then pf ft "%s : %a" x scala_ty t
  else pf ft "%s: %a" x scala_ty t

let pp_param_list ft ps =
  let ps =
    List.mapi
      (fun i (x, t) ->
        ((if x = "_" then Printf.sprintf "kanon__u%d" i else x), t))
      ps
  in
  list pp_typed_id ft ps

let pp_typed_arg ft (x, a) =
  let x = id x in
  if String.ends_with ~suffix:"_" x then pf ft "%s : %a" x scala_arg a
  else pf ft "%s: %a" x scala_arg a

let is_checked_sort (c : constr) = c.c_res = TSty && List.mem Small c.c_args
let sort_maker (c : constr) = "kanon__sort_" ^ c.c_name
let small_var x = id x ^ "__i"

let small_binders p =
  Check.binders p
  |> List.filter_map (fun (x, (_, small)) -> if small then Some x else None)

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

(* ---------------------------------------------------------------- *)
(* Patterns *)

let rec pat ?(top = false) ?(small = false) ft (p : pat) =
  let sub = pat ~top:false ~small:false in
  let top_p = pat ~top:true ~small:false in
  match p.p with
  | PAny -> pf ft "_"
  | PVar x -> pf ft "%s" (if small then small_var x else id x)
  | PAs (p', x) ->
      let v = if small then small_var x else id x in
      if top then pf ft "%s @@ %a" v (pat ~top:false ~small) p'
      else pf ft "(%s @@ %a)" v (pat ~top:false ~small) p'
  | POr (a, b) | PComm (a, b) ->
      if top then pf ft "%a | %a" top_p a top_p b
      else pf ft "(%a | %a)" sub a sub b
  | PInt z ->
      if small then pf ft "%s" (Z.to_string z) else pf ft "%s" (Z.to_string z)
  | PBool b -> pf ft "%b" b
  | PUnit -> pf ft "()"
  | PTuple l -> pf ft "(%a)" (list sub) l
  | PSome p -> pf ft "Some(%a)" sub p
  | PNone -> pf ft "None"
  | PNil -> pf ft "Nil"
  | PCons (h, t) -> pf ft "::(%a, %a)" sub h sub t
  | PRecord fields ->
      let d = decl_of_ty p.pty in
      let pp_field ft (f, _) =
        match List.assoc_opt f fields with
        | Some q -> sub ft q
        | None -> pf ft "_"
      in
      pf ft "%s(%a)" (scala_type_name d.d_name) (list pp_field) d.d_fields
  | PConstr (c, args) -> pat_constr ft p.pty c args

and pat_constr ft pty (c : constr) (args : pat list) =
  let pp_arg ft (a, q) = pat ~top:false ~small:(a = Small) ft q in
  if is_host_mode () then
    if pty = TTerm && List.mem c.c_name !lang.node_kinds then
      match args with
      | { p = PConstr (op, op_params); _ } :: operands -> (
          let all =
            List.map2 (fun a q -> (a, q)) op.c_args op_params
            @ List.map (fun q -> (Arg q.pty, q)) operands
          in
          match all with
          | [] -> pf ft "%s" (scala_constr_name op)
          | _ -> pf ft "%s(%a)" (scala_constr_name op) (list pp_arg) all)
      | _ ->
          pf ft "%s(%a)" (scala_constr_name c) (list pp_arg)
            (List.combine c.c_args args)
    else
      match (scala_constr_bool c, args) with
      | Some (t_name, f_name), [ { p = PBool b; _ } ] ->
          pf ft "%s" (if b then t_name else f_name)
      | _ -> (
          match args with
          | [] -> pf ft "%s" (scala_constr_name c)
          | _ ->
              pf ft "%s(%a)" (scala_constr_name c) (list pp_arg)
                (List.combine c.c_args args))
  else
    let inner ft () =
      match args with
      | [] -> pf ft "%s" (scala_constr_name c)
      | _ ->
          pf ft "%s(%a)" (scala_constr_name c) (list pp_arg)
            (List.combine c.c_args args)
    in
    if pty = TTerm then pf ft "Term(%a, _, _)" inner () else inner ft ()

(* ---------------------------------------------------------------- *)
(* Expressions *)

let int_lit ft z =
  if Z.equal z Z.zero then pf ft "BigInt(0)"
  else if Z.equal z Z.one then pf ft "BigInt(1)"
  else if Z.equal z Z.minus_one then pf ft "BigInt(-1)"
  else if Z.fits_int32 z then pf ft "BigInt(%s)" (Z.to_string z)
  else pf ft "BigInt(%S)" (Z.to_string z)

let prims_object () =
  match !lang.scala_prims with
  | Some m -> m
  | None -> invalid_arg "Gen_scala: the language has no [@@@scala_prims]"

type ctx = {
  prims_ext : (string * prim) list;
      (** external primitives in [@@@scala_prims] *)
  prims_impl : (string * prim) list;
      (** primitives/oracles with [@scala "..."] *)
  consts : string list;  (** 0-arg non-recursive functions / 0-arg prims *)
  fn_names : (string * string) list;  (** canonical fn name -> Scala def name *)
  rule_nodes : (string * constr) list;
      (** in host mode, canonical rule fn name -> head node constructor *)
  cur_raw : (constr * string) option;
      (** in host mode, current rule's head node and raw callback parameter name
      *)
  prof : (string * string, int) Hashtbl.t option;
}

let inline_prims = [ "type_of"; "tag_le" ]

let scala_fn_name ctx f =
  match List.assoc_opt f ctx.fn_names with
  | Some n -> n
  | None -> id (flat_name f)

let is_unit_prim (q : prim) = q.pargs = [ TUnit ]

let rec expr ctx ft (e : expr) =
  let expr = expr ctx in
  match e.e with
  | EVar x -> pf ft "%s" (id x)
  | EInt z -> int_lit ft z
  | EBool b -> pf ft "%b" b
  | EUnit -> pf ft "()"
  | EUnreachable -> pf ft "throw new AssertionError(\"unreachable\")"
  | EConstr (c, args) -> expr_constr ctx ft c args
  | ENode (k, s) -> expr_node ctx ft k s
  | ECall ("type_of", [ a ]) -> (
      match !lang.scala_type_of with
      | Some f -> pf ft "(%s)(%a)" f expr a
      | None -> pf ft "(%a).ty" expr a)
  | ECall ("tag_le", [ a; b ]) -> pf ft "kanon__tag_le(%a, %a)" expr a expr b
  | EArray l -> pf ft "IndexedSeq(%a)" (list expr) l
  | ECall ("array_length", [ a ]) -> pf ft "BigInt((%a).length)" expr a
  | ECall ("array_get", [ a; i ]) -> pf ft "(%a)((%a).toInt)" expr a expr i
  | ECall ("array_set", [ a; i; v ]) ->
      pf ft "(%a).updated((%a).toInt, %a)" expr a expr i expr v
  | ECall ("array_of_list", [ l ]) -> pf ft "(%a).toIndexedSeq" expr l
  | ECall ("array_to_list", [ a ]) -> pf ft "(%a).toList" expr a
  | ECall (f, args) -> expr_call ctx ft f args
  | EGlobal f -> (
      match List.assoc_opt f ctx.prims_ext with
      | Some _ -> pf ft "%s.%s" (prims_object ()) (id (plain_name f))
      | None -> (
          match List.assoc_opt f ctx.prims_impl with
          | Some _ -> pf ft "%s" (id (flat_name f))
          | None -> pf ft "(%s _)" (scala_fn_name ctx f)))
  | ELocalCall (f, args) -> pf ft "%s(%a)" (id f) (list expr) args
  | EApply (f, args) -> pf ft "(%a)(%a)" expr f (list expr) args
  | EUnop (Neg, a) -> pf ft "(-(%a))" expr a
  | EUnop (Not, a) -> pf ft "(!(%a))" expr a
  | EBinop (op, a, b) -> (
      match op with
      | Add -> pf ft "(%a + %a)" expr a expr b
      | Sub -> pf ft "(%a - %a)" expr a expr b
      | Mul -> pf ft "(%a * %a)" expr a expr b
      | Lt -> pf ft "(%a < %a)" expr a expr b
      | Le -> pf ft "(%a <= %a)" expr a expr b
      | Gt -> pf ft "(%a > %a)" expr a expr b
      | Ge -> pf ft "(%a >= %a)" expr a expr b
      | Eq ->
          if (not (is_host_mode ())) && !lang.hashcons <> `Off && a.ety = TTerm
          then pf ft "((%a).tag == (%a).tag)" expr a expr b
          else pf ft "(%a == %a)" expr a expr b
      | Ne ->
          if (not (is_host_mode ())) && !lang.hashcons <> `Off && a.ety = TTerm
          then pf ft "((%a).tag != (%a).tag)" expr a expr b
          else pf ft "(%a != %a)" expr a expr b
      | And -> pf ft "(%a && %a)" expr a expr b
      | Or -> pf ft "(%a || %a)" expr a expr b)
  | EIf (c, a, b) -> pf ft "@[<hv>(if (%a)@ %a@ else %a)@]" expr c expr a expr b
  | ELet (p, rhs, body) ->
      pf ft "@[<v>{@ val %a = %a@ %a%a@]@ }"
        (pat ~top:false ~small:false)
        p expr rhs (small_vals body) p expr body
  | ELetFun (f, params, fbody, body) ->
      pf ft "@[<v>{@ @[<hv 2>def %s(%a): %a =@ %a@]@ %a@]@ }" (id f)
        pp_param_list params scala_ty fbody.ety expr fbody expr body
  | EMatch (scruts, cases) ->
      let pp_scrut ft = function
        | [ s ] -> expr ft s
        | l -> pf ft "(%a)" (list expr) l
      in
      pf ft "@[<v>(%a match {@ %a@]@ })" pp_scrut scruts
        (list ~sep:"" (case ctx))
        cases
  | ETuple [] -> pf ft "()"
  | ETuple [ a ] -> expr ft a
  | ETuple l -> pf ft "(%a)" (list expr) l
  | ESome e -> pf ft "Some(%a)" expr e
  | ENone -> pf ft "None"
  | ENil -> pf ft "Nil"
  | ECons (h, t) -> pf ft "(%a :: %a)" expr h expr t
  | ERecord fields ->
      let d = decl_of_ty e.ety in
      let ordered = List.map (fun (f, _) -> List.assoc f fields) d.d_fields in
      pf ft "%s(%a)" (scala_type_name d.d_name) (list expr) ordered
  | EField (r, f) -> pf ft "(%a).%s" expr r (id f)
  | EAssert (c, body) ->
      if is_host_mode () then expr ft body
      else pf ft "@[<v>{@ assert(%a)@ %a@]@ }" expr c expr body

and expr_constr ctx ft (c : constr) (args : expr list) =
  let pp_arg ft (a, e) =
    match a with
    | Small -> pf ft "(%a).toInt" (expr ctx) e
    | Arg _ -> expr ctx ft e
  in
  match (scala_constr_bool c, args) with
  | Some (t_name, f_name), [ { e = EBool b; _ } ] ->
      pf ft "%s" (if b then t_name else f_name)
  | _ -> (
      match args with
      | [] -> pf ft "%s" (scala_constr_name c)
      | _ ->
          let pairs = List.combine c.c_args args in
          if (not (is_host_mode ())) && is_checked_sort c then
            pf ft "%s(%a)" (sort_maker c) (list pp_arg) pairs
          else pf ft "%s(%a)" (scala_constr_name c) (list pp_arg) pairs)

and expr_node ctx ft (k : expr) (s : expr) =
  if not (is_host_mode ()) then pf ft "node(%a, %a)" (expr ctx) k (expr ctx) s
  else
    let emit_op (op : constr) (op_args : expr list) (operands : expr list) =
      let pp_arg ft (a, e) =
        match a with
        | Small -> pf ft "(%a).toInt" (expr ctx) e
        | Arg _ -> expr ctx ft e
      in
      let all =
        List.map2 (fun a e -> (a, e)) op.c_args op_args
        @ List.map (fun e -> (Arg e.ety, e)) operands
      in
      match ctx.cur_raw with
      | Some (cur_c, raw_name) when cur_c.c_name = op.c_name ->
          pf ft "%s(%a)" raw_name (list pp_arg) all
      | _ -> (
          match all with
          | [] -> pf ft "%s" (scala_constr_name op)
          | _ -> pf ft "%s(%a)" (scala_constr_name op) (list pp_arg) all)
    in
    match k.e with
    | ECall ("mk_commut_binop", [ { e = EConstr (op, op_args); _ }; l; r ]) ->
        pf ft "@[<hv>(if (kanon__tag_le(%a, %a))@ %a@ else %a)@]" (expr ctx) l
          (expr ctx) r
          (fun ft () -> emit_op op op_args [ l; r ])
          ()
          (fun ft () -> emit_op op op_args [ r; l ])
          ()
    | EConstr (kc, { e = EConstr (op, op_args); _ } :: operands)
      when List.mem kc.c_name !lang.node_kinds ->
        emit_op op op_args operands
    | EConstr (c, args) -> expr_constr ctx ft c args
    | _ -> expr ctx ft k

and expr_call ctx ft f (args : expr list) =
  let pp_args = list (expr ctx) in
  match (is_host_mode (), List.assoc_opt f ctx.rule_nodes) with
  | true, Some c -> (
      match args with
      | [] -> pf ft "%s" (scala_constr_name c)
      | _ -> pf ft "%s(%a)" (scala_constr_name c) pp_args args)
  | _ -> (
      match List.assoc_opt f ctx.prims_ext with
      | Some q -> (
          let target = prims_object () ^ "." ^ id (plain_name f) in
          match (args, is_unit_prim q) with
          | [], _ -> pf ft "%s" target
          | [ { e = EUnit; _ } ], true -> pf ft "%s()" target
          | [ e ], true -> pf ft "{ %a; %s() }" (expr ctx) e target
          | _ -> pf ft "%s(%a)" target pp_args args)
      | None -> (
          match List.assoc_opt f ctx.prims_impl with
          | Some q -> (
              let target = id (flat_name f) in
              match (args, is_unit_prim q) with
              | [], _ -> pf ft "%s" target
              | [ { e = EUnit; _ } ], true -> pf ft "%s()" target
              | [ e ], true -> pf ft "{ %a; %s() }" (expr ctx) e target
              | _ -> pf ft "%s(%a)" target pp_args args)
          | None -> (
              let target = scala_fn_name ctx f in
              match args with
              | [] when List.mem f ctx.consts -> pf ft "%s" target
              | [] -> pf ft "%s()" target
              | _ -> pf ft "%s(%a)" target pp_args args)))

and small_vals e ft p =
  List.iter
    (fun x ->
      let xid = id x in
      let sep = if String.ends_with ~suffix:"_" xid then " :" else ":" in
      pf ft "val %s%s BigInt = BigInt(%s)@ " xid sep (small_var x))
    (List.filter (fun x -> mentions x e) (small_binders p))

and wrapped_small_expr ctx p ft e =
  let sb = List.filter (fun x -> mentions x e) (small_binders p) in
  if sb = [] then expr ctx ft e
  else pf ft "@[<v>{@ %a%a@]@ }" (small_vals e) p (expr ctx) e

and case ctx ft (c : case) =
  let guard ft = function
    | None -> ()
    | Some g -> pf ft " if %a" (wrapped_small_expr ctx c.pat) g
  in
  let rule_comment ft = function None -> () | Some r -> pf ft "/* %s */ " r in
  pf ft "@[<hv 2>case %a%a =>@ %a%a@]@ "
    (pat ~top:true ~small:false)
    c.pat guard c.guard rule_comment c.rule
    (wrapped_small_expr ctx c.pat)
    c.body

(* ---------------------------------------------------------------- *)
(* Instrumented rule bodies *)

let rec expr_rule_body ctx prof fn_name ft (e : expr) =
  match e.e with
  | EAssert (c, body) ->
      if is_host_mode () then expr_rule_body ctx prof fn_name ft body
      else
        pf ft "@[<v>{@ assert(%a)@ %a@]@ }" (expr ctx) c
          (expr_rule_body ctx prof fn_name)
          body
  | ELet (p, rhs, body) ->
      pf ft "@[<v>{@ val %a = %a@ %a%a@]@ }"
        (pat ~top:false ~small:false)
        p (expr ctx) rhs (small_vals body) p
        (expr_rule_body ctx prof fn_name)
        body
  | EMatch (scruts, cases) ->
      let pp_scrut ft = function
        | [ s ] -> expr ctx ft s
        | l -> pf ft "(%a)" (list (expr ctx)) l
      in
      let pp_case ft (c : case) =
        let arm = Option.value ~default:"default" c.rule in
        let idx = Hashtbl.find prof (fn_name, arm) in
        let guard ft = function
          | None -> ()
          | Some g -> pf ft " if %a" (wrapped_small_expr ctx c.pat) g
        in
        let rule_comment ft = function
          | None -> ()
          | Some r -> pf ft "/* %s */ " r
        in
        pf ft
          "@[<hv 2>case %a%a =>@ %a{ KanonProfile.counts(%d) += 1L; %a }@]@ "
          (pat ~top:true ~small:false)
          c.pat guard c.guard rule_comment c.rule idx
          (wrapped_small_expr ctx c.pat)
          c.body
      in
      pf ft "@[<v>(%a match {@ %a@]@ })" pp_scrut scruts (list ~sep:"" pp_case)
        cases
  | _ ->
      let idx = Hashtbl.find prof (fn_name, "default") in
      pf ft "{ KanonProfile.counts(%d) += 1L; %a }" idx (expr ctx) e

(* ---------------------------------------------------------------- *)
(* Primitives, names, and types *)

let prim_fns (p : program) =
  List.filter
    (fun (q : prim) ->
      (not (List.mem q.pname inline_prims)) && prim_scala_impl q = None)
    p.prims

let impl_prims (p : program) =
  List.filter
    (fun (q : prim) ->
      (not (List.mem q.pname inline_prims)) && prim_scala_impl q <> None)
    p.prims

let check_prims (p : program) =
  match (prim_fns p, !lang.scala_prims) with
  | q :: _, None ->
      raise
        (Check.Error
           ( q.ploc,
             Fmt.str
               "%s is a primitive/oracle: add [@scala \"...\"] or \
                [@@@@@@scala_prims \"M\"] in the language declaration"
               (plain_name q.pname) ))
  | _ -> ()

let is_synthetic_fn (f : fn) = f.floc.loc_start.pos_fname = Check.kanon_file

let constrs_of (d : decl) =
  List.filter (fun c -> decl_name c.c_res = Some d.d_name) !lang.constrs

let emit_standalone_types ft =
  let has_comm = !lang.commutative <> [] in
  List.iter
    (fun (d : decl) ->
      let tname = scala_type_name d.d_name in
      match (constrs_of d, d.d_fields, d.d_scala) with
      | [], [], Some sc -> pf ft "type %s = %s@ @ " tname sc
      | [], [], None when d.d_name = "kind" || d.d_name = "ty" ->
          pf ft "sealed trait %s@ @ " tname
      | [], [], None ->
          raise
            (Check.Error
               ( d.d_loc,
                 Fmt.str
                   "type %s is abstract: [@scala \"T\"] gives its Scala type"
                   d.d_name ))
      | [], fields, _ ->
          pf ft "final case class %s(%a)@ @ " tname (list pp_typed_id) fields
      | cs, _, _ ->
          pf ft "sealed trait %s@ " tname;
          List.iter
            (fun (c : constr) ->
              match c.c_args with
              | [] ->
                  pf ft "case object %s extends %s@ " (scala_constr_name c)
                    tname
              | args ->
                  let ps =
                    List.mapi
                      (fun i a -> (Printf.sprintf "p%d" (i + 1), a))
                      args
                  in
                  pf ft "final case class %s(%a) extends %s@ "
                    (scala_constr_name c) (list pp_typed_arg) ps tname)
            cs;
          pf ft "@ ")
    !lang.decls;
  let int_t = builtin_ty "Int" in
  pf ft "final case class %s(kind: Kind, ty: %s, tag: %s)@ @ " (term_ty_name ())
    (sort_ty_name ()) int_t;
  if !lang.hashcons = `Off then
    pf ft
      "def node(kind: Kind, ty: %s): %s = %s(kind, ty, (kind, ty).hashCode())@ \
       @ "
      (sort_ty_name ()) (term_ty_name ()) (term_ty_name ())
  else (
    pf ft
      "private val kanon__intern = new scala.collection.mutable.HashMap[(Kind, \
       %s), %s]()@ "
      (sort_ty_name ()) (term_ty_name ());
    pf ft "private var kanon__nextTag: %s = 0@ " int_t;
    pf ft
      "@[<v 2>def node(kind: Kind, ty: %s): %s = {@ val key = (kind, ty)@ \
       kanon__intern.getOrElseUpdate(key, {@   val t = %s(kind, ty, \
       kanon__nextTag)@   kanon__nextTag += 1@   t@ })@]@ }@ @ "
      (sort_ty_name ()) (term_ty_name ()) (term_ty_name ()));
  let checked_sorts = List.filter is_checked_sort !lang.constrs in
  if checked_sorts <> [] then (
    pf ft
      "@[<v 2>private def kanon__bad_nat(sort: java.lang.String, i: %s, n: \
       %s): scala.Nothing =@ throw new IllegalArgumentException(s\"$sort: nat \
       argument $i must be positive, got $n\")@]@ @ "
      int_t int_t;
    List.iter
      (fun (c : constr) ->
        let vars =
          List.mapi (fun i a -> (Printf.sprintf "a%d" (i + 1), a)) c.c_args
        in
        pf ft "@[<v 2>private def %s(%a): %s = {@ " (sort_maker c)
          (list (fun ft (x, a) -> pf ft "%s: %a" x scala_arg a))
          vars (sort_ty_name ());
        List.iteri
          (fun i (x, a) ->
            if a = Small then
              pf ft "if (%s <= 0) kanon__bad_nat(%S, %d, %s)@ " x c.c_name
                (i + 1) x)
          vars;
        pf ft "%s(%a)@]@ }@ @ " (scala_constr_name c)
          (list (fun ft (x, _) -> pf ft "%s" x))
          vars)
      checked_sorts);
  if has_comm then
    let bool_t = builtin_ty "Boolean" in
    match !lang.scala_tag_le with
    | Some e ->
        pf ft "private val kanon__tag_le: (%s, %s) => %s = (%s)@ @ "
          (term_ty_name ()) (term_ty_name ()) bool_t e
    | None ->
        pf ft "private def kanon__tag_le(a: %s, b: %s): %s = a.tag <= b.tag@ @ "
          (term_ty_name ()) (term_ty_name ()) bool_t

let emit_host_types ft =
  (* Only emit user-declared non-generated types that are not purely external *)
  List.iter
    (fun (d : decl) ->
      if not (Check.generated_type d.d_name) then
        let tname = scala_type_name d.d_name in
        match (constrs_of d, d.d_fields, d.d_scala) with
        | [], [], _ -> ()
        | [], fields, _ ->
            pf ft "final case class %s(%a)@ @ " tname (list pp_typed_id) fields
        | cs, _, _ ->
            pf ft "sealed trait %s@ " tname;
            List.iter
              (fun (c : constr) ->
                match c.c_args with
                | [] ->
                    pf ft "case object %s extends %s@ " (scala_constr_name c)
                      tname
                | args ->
                    let ps =
                      List.mapi
                        (fun i a -> (Printf.sprintf "p%d" (i + 1), a))
                        args
                    in
                    pf ft "final case class %s(%a) extends %s@ "
                      (scala_constr_name c) (list pp_typed_arg) ps tname)
              cs;
            pf ft "@ ")
    !lang.decls;
  if !lang.commutative <> [] then
    match !lang.scala_tag_le with
    | Some e ->
        pf ft "private val kanon__tag_le: (%s, %s) => Boolean = (%s)@ @ "
          (term_ty_name ()) (term_ty_name ()) e
    | None ->
        pf ft
          "private def kanon__tag_le(a: %s, b: %s): Boolean = a.hashCode() <= \
           b.hashCode()@ @ "
          (term_ty_name ()) (term_ty_name ())

let emit_profile ft (names : (string * string * string) array) =
  pf ft "@[<v 2>object KanonProfile {@ ";
  pf ft "@[<v 2>val names: Array[(String, String, String)] = Array(";
  Array.iteri
    (fun i (fn_name, arm_name, group_name) ->
      if i > 0 then pf ft ",";
      pf ft "@ (%S, %S, %S)" fn_name arm_name group_name)
    names;
  pf ft "@]@ )@ ";
  pf ft "val counts: Array[Long] = new Array[Long](names.length)@ ";
  pf ft "def reset(): Unit = java.util.Arrays.fill(counts, 0L)@]@ }@ @ "

let raw_param_name (f : fn) =
  let used = List.map fst f.params in
  if not (List.mem "raw" used) then "raw" else "kanon__raw"

let raw_callback_ty ft (c : constr) (operands : expr list) =
  let tys =
    List.map (function Small -> Arg TInt | Arg t -> Arg t) c.c_args
    @ List.map (fun (e : expr) -> Arg e.ety) operands
  in
  pf ft "(%a) => %s" (list scala_arg) tys (term_ty_name ())

let rec body_builds_node (c : constr) (e : expr) =
  let go = body_builds_node c in
  match e.e with
  | ENode (k, _) -> (
      match k.e with
      | ECall ("mk_commut_binop", { e = EConstr (op, _); _ } :: _) ->
          op.c_name = c.c_name
      | EConstr (kc, { e = EConstr (op, _); _ } :: _)
        when List.mem kc.c_name !lang.node_kinds ->
          op.c_name = c.c_name
      | EConstr (k_c, _) -> k_c.c_name = c.c_name
      | _ -> false)
  | EVar _ | EInt _ | EBool _ | EUnit | ENone | ENil | EUnreachable | EGlobal _
    ->
      false
  | ECall (_, l) | EConstr (_, l) | ELocalCall (_, l) | ETuple l | EArray l ->
      List.exists go l
  | EApply (a, l) -> go a || List.exists go l
  | EBinop (_, a, b) | ECons (a, b) | EAssert (a, b) -> go a || go b
  | ELet (_, a, b) | ELetFun (_, _, a, b) -> go a || go b
  | EUnop (_, a) | ESome a | EField (a, _) -> go a
  | EIf (a, b, c') -> go a || go b || go c'
  | ERecord l -> List.exists (fun (_, e) -> go e) l
  | EMatch (scruts, cases) ->
      List.exists go scruts
      || List.exists
           (fun (cs : case) ->
             Option.fold ~none:false ~some:go cs.guard || go cs.body)
           cases

let raw_info_of (f : fn) =
  if is_host_mode () then
    match Check.spec_head f with
    | Some (c, _pargs, operands) when body_builds_node c f.body ->
        Some (c, operands, raw_param_name f)
    | _ -> None
  else None

let emit_fn ctx ft (f : fn) =
  let raw_info = raw_info_of f in
  let fn_ctx =
    match raw_info with
    | Some (c, _, rn) -> { ctx with cur_raw = Some (c, rn) }
    | None -> { ctx with cur_raw = None }
  in
  let name = scala_fn_name ctx f.name in
  let pp_body ft e =
    match (ctx.prof, f.spec) with
    | Some prof, Some _ -> expr_rule_body fn_ctx prof f.name ft e
    | _ -> expr fn_ctx ft e
  in
  let sep_name = if String.ends_with ~suffix:"_" name then " :" else ":" in
  match (f.params, raw_info) with
  | [], None when List.mem f.name ctx.consts ->
      pf ft "@[<hv 2>lazy val %s%s %a =@ %a@]@ @ " name sep_name scala_ty f.ret
        pp_body f.body
  | ps, None ->
      pf ft "@[<hv 2>def %s(%a): %a =@ %a@]@ @ " name pp_param_list ps scala_ty
        f.ret pp_body f.body
  | ps, Some (c, operands, rn) ->
      let pp_params ft () =
        pp_param_list ft ps;
        if ps <> [] then pf ft ", ";
        pf ft "%s: %a" rn (fun ft () -> raw_callback_ty ft c operands) ()
      in
      pf ft "@[<hv 2>def %s(%a): %a =@ %a@]@ @ " name pp_params () scala_ty
        f.ret pp_body f.body

let program ?(ablation = Ablation.default) ~sources ft (p : program) =
  check_prims p;
  Gen_ocaml.check_names p;
  let obj = object_name () in
  validate_object_name obj;
  let fns =
    if is_host_mode () then
      List.filter (fun (f : fn) -> not (is_synthetic_fn f)) p.fns
    else p.fns
  in
  let prof_info =
    if ablation.instrument_rules then Some (Ablation.assign_counters ablation p)
    else None
  in
  (* Determine clean Scala names: use [plain_name] when unique across all
     emitted functions and not colliding with reserved/prim/type names;
     otherwise fall back to [flat_name] and emit per-module sub-objects. *)
  let reserved =
    [
      "node"; "KanonProfile"; "kanon__tag_le"; "kanon__intern"; "kanon__nextTag";
    ]
    @ List.map (fun (q : prim) -> id (flat_name q.pname)) (impl_prims p)
    @ List.map (fun (d : decl) -> scala_type_name d.d_name) !lang.decls
    @ List.map (fun (c : constr) -> scala_constr_name c) !lang.constrs
  in
  let plain_counts = Hashtbl.create 32 in
  List.iter
    (fun (f : fn) ->
      let k = id (plain_name f.name) in
      Hashtbl.replace plain_counts k
        (1 + Option.value ~default:0 (Hashtbl.find_opt plain_counts k)))
    fns;
  let use_plain =
    List.for_all
      (fun (f : fn) ->
        if is_synthetic_fn f then true
        else
          let k = id (plain_name f.name) in
          Hashtbl.find plain_counts k = 1 && not (List.mem k reserved))
      fns
  in
  let fn_names =
    List.map
      (fun (f : fn) ->
        let n =
          if is_synthetic_fn f || not use_plain then id (flat_name f.name)
          else id (plain_name f.name)
        in
        (f.name, n))
      fns
  in
  let consts =
    List.filter_map
      (fun (f : fn) ->
        if f.params = [] && not (Gen_ocaml.is_recursive [ f ]) then Some f.name
        else None)
      fns
    @ List.filter_map
        (fun (q : prim) -> if q.pargs = [] then Some q.pname else None)
        (impl_prims p)
  in
  let rule_nodes =
    if is_host_mode () then
      List.filter_map
        (fun (f : fn) ->
          match raw_info_of f with
          | Some (c, _, _) -> Some (f.name, c)
          | None -> None)
        fns
    else []
  in
  let ctx =
    {
      prims_ext = List.map (fun q -> (q.pname, q)) (prim_fns p);
      prims_impl = List.map (fun q -> (q.pname, q)) (impl_prims p);
      consts;
      fn_names;
      rule_nodes;
      cur_raw = None;
      prof = Option.map snd prof_info;
    }
  in
  pf ft "@[<v>// Generated by kanon from %a. Do not edit.@ "
    (list Format.pp_print_string)
    sources;
  Option.iter (pf ft "package %s@ ") !lang.scala_package;
  if !lang.scala_imports <> [] then (
    pf ft "@ ";
    List.iter (pf ft "import %s@ ") !lang.scala_imports);
  pf ft "@ @[<v 2>object %s {@ " obj;
  if is_host_mode () then emit_host_types ft else emit_standalone_types ft;
  Option.iter (fun (names, _) -> emit_profile ft names) prof_info;
  (* Emit implemented primitives/oracles *)
  List.iter
    (fun (q : prim) ->
      let sc = Option.get (prim_scala_impl q) in
      let n = id (flat_name q.pname) in
      let sep = if String.ends_with ~suffix:"_" n then " :" else ":" in
      match q.pargs with
      | [] -> pf ft "private val %s%s %a = (%s)@ " n sep scala_ty q.pret sc
      | [ TUnit ] ->
          pf ft "private val %s%s () => %a = (%s)@ " n sep scala_ty q.pret sc
      | ts ->
          pf ft "private val %s%s (%a) => %a = (%s)@ " n sep (list scala_ty) ts
            scala_ty q.pret sc)
    (impl_prims p);
  if impl_prims p <> [] then pf ft "@ ";
  List.iter (emit_fn ctx ft) fns;
  (* In multi-module specs where flat names were needed, emit per-module
     sub-objects exposing clean [Mod.fn] names. *)
  if not use_plain then (
    let mods : (string * fn list ref) list ref = ref [] in
    List.iter
      (fun (f : fn) ->
        match split_name f.name with
        | Some (m, _) when not (is_synthetic_fn f) -> (
            match List.assoc_opt m !mods with
            | Some r -> r := !r @ [ f ]
            | None -> mods := !mods @ [ (m, ref [ f ]) ])
        | _ -> ())
      fns;
    List.iter
      (fun (m, r) ->
        pf ft "@[<v 2>object %s {@ " m;
        List.iter
          (fun (f : fn) ->
            let plain = id (plain_name f.name) in
            let flat = scala_fn_name ctx f.name in
            let raw_info = raw_info_of f in
            let param_names ps =
              List.mapi
                (fun i (x, _) ->
                  if x = "_" then Printf.sprintf "kanon__u%d" i else id x)
                ps
            in
            let sep =
              if String.ends_with ~suffix:"_" plain then " :" else ":"
            in
            match (f.params, raw_info) with
            | [], None when List.mem f.name ctx.consts ->
                pf ft "def %s%s %a = %s@ " plain sep scala_ty f.ret flat
            | ps, None ->
                pf ft "def %s(%a): %a = %s(%a)@ " plain pp_param_list ps
                  scala_ty f.ret flat
                  (list Format.pp_print_string)
                  (param_names ps)
            | ps, Some (c, ops, rn) ->
                pf ft "def %s(%a%s%s: %a): %a = %s(%a%s%s)@ " plain
                  pp_param_list ps
                  (if ps <> [] then ", " else "")
                  rn
                  (fun ft () -> raw_callback_ty ft c ops)
                  () scala_ty f.ret flat
                  (list Format.pp_print_string)
                  (param_names ps)
                  (if ps <> [] then ", " else "")
                  rn)
          !r;
        pf ft "@]@ }@ @ ")
      !mods);
  pf ft "@]@ }@]@."
