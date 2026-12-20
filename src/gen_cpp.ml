(** C++20 backend. Emits a single self-contained header-only C++20 file for a
    Kanon language and its rules:
    - In standalone mode (no [[@@@cpp_term]]), defines [Term], [Kind], [Ty],
      operator variants, declared types, hash-consed [node], arbitrary-precision
      or [int64_t] [Z] arithmetic helpers, and all functions and rules inside
      [namespace kanon] (or [[@@@cpp_namespace]]).
    - In host-term mode ([[@@@cpp_term "HostType"]]), emits a C++20
      traits/template adapter [template <typename Host> struct Rules] where the
      host supplies [is_<ctor>], [unpack_<ctor>], [mk_<ctor>], [tag], and [ty],
      emitting all pattern-matching rule arms and optional [KANON_RULE_PROFILE]
      instrumentation directly over the host's term type. *)

open Syntax

let pf = Format.fprintf

let keywords =
  [
    "alignas";
    "alignof";
    "and";
    "and_eq";
    "asm";
    "auto";
    "bitand";
    "bitor";
    "bool";
    "break";
    "case";
    "catch";
    "char";
    "char8_t";
    "char16_t";
    "char32_t";
    "class";
    "compl";
    "concept";
    "const";
    "consteval";
    "constexpr";
    "constinit";
    "const_cast";
    "continue";
    "co_await";
    "co_return";
    "co_yield";
    "decltype";
    "default";
    "delete";
    "do";
    "double";
    "dynamic_cast";
    "else";
    "enum";
    "explicit";
    "export";
    "extern";
    "false";
    "float";
    "for";
    "friend";
    "goto";
    "if";
    "inline";
    "int";
    "long";
    "mutable";
    "namespace";
    "new";
    "noexcept";
    "not";
    "not_eq";
    "nullptr";
    "operator";
    "or";
    "or_eq";
    "private";
    "protected";
    "public";
    "register";
    "reinterpret_cast";
    "requires";
    "return";
    "short";
    "signed";
    "sizeof";
    "static";
    "static_assert";
    "static_cast";
    "struct";
    "switch";
    "template";
    "this";
    "thread_local";
    "throw";
    "true";
    "try";
    "typedef";
    "typeid";
    "typename";
    "union";
    "unsigned";
    "using";
    "virtual";
    "void";
    "volatile";
    "wchar_t";
    "while";
    "xor";
    "xor_eq";
  ]

(** Escapes a Kanon identifier for C++20: primes become [_prime], and C++20
    keywords get a [kw_] prefix (avoiding collisions with existing [_]-suffixed
    names like [not_]). *)
let id x =
  let x =
    if String.contains x '\'' then
      String.concat "_prime" (String.split_on_char '\'' x)
    else x
  in
  if List.mem x keywords then "kw_" ^ x else x

let list ?(sep = ", ") pp ft l =
  Format.pp_print_list ~pp_sep:(fun ft () -> pf ft "%s" sep) pp ft l

let is_host_mode () = Option.is_some !lang.cpp_term
let term_ty_name () = Option.value ~default:"Term" !lang.cpp_term
let header_name () = Option.value ~default:"GeneratedRules" !lang.cpp_header
let namespace_name () = Option.value ~default:"kanon" !lang.cpp_namespace

let validate_header_name name =
  if
    name = ""
    || (not
          ((name.[0] >= 'A' && name.[0] <= 'Z')
          || (name.[0] >= 'a' && name.[0] <= 'z')
          || name.[0] = '_'))
    || not
         (String.for_all
            (function
              | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false)
            name)
  then
    raise
      (Check.Error
         ( Location.none,
           Fmt.str "the C++ header %S is not a valid C++ identifier" name ))

let file_name () =
  let h = header_name () in
  validate_header_name h;
  h ^ ".hpp"

let cpp_constr_name (c : constr) =
  match List.assoc_opt c.c_name !lang.cpp_constrs with
  | Some s -> s
  | None -> Option.value ~default:(id c.c_name) c.c_cpp

let cpp_constr_bool (c : constr) =
  match List.assoc_opt c.c_name !lang.cpp_bools with
  | Some b -> Some b
  | None -> c.c_cpp_bool

let cpp_abstract_type (d : decl) =
  match List.assoc_opt d.d_name !lang.cpp_types with
  | Some s -> Some s
  | None -> d.d_cpp

let constrs_of (d : decl) =
  List.filter (fun c -> decl_name c.c_res = Some d.d_name) !lang.constrs

let all_constr_names () = List.map cpp_constr_name !lang.constrs

let cpp_type_name d_name =
  match d_name with
  | "kind" -> "Kind"
  | "ty" -> Option.value ~default:"Ty" !lang.cpp_ty
  | s when Check.generated_type s -> String.capitalize_ascii s ^ "Op"
  | s ->
      let base = id (String.capitalize_ascii s) in
      if List.mem base (all_constr_names ()) || base = "Term" || base = "Ty"
      then base ^ "Ty"
      else base

let prim_cpp_impl (q : prim) =
  match List.assoc_opt q.pname !lang.cpp_prim_impls with
  | Some s -> Some s
  | None -> (
      match List.assoc_opt (plain_name q.pname) !lang.cpp_prim_impls with
      | Some s -> Some s
      | None -> q.pcpp)

let rec arrow_parts = function
  | TArrow (a, b) ->
      let args, ret = arrow_parts b in
      (a :: args, ret)
  | r -> ([], r)

let rec cpp_ty ft = function
  | TInt -> pf ft "Z"
  | TBool -> pf ft "bool"
  | TUnit -> pf ft "Unit"
  | TTerm -> pf ft "Term"
  | TKind -> pf ft "Kind"
  | TSty -> pf ft "Ty"
  | TData s -> (
      let d = decl_of_ty (TData s) in
      match cpp_abstract_type d with
      | Some ct when constrs_of d = [] && d.d_fields = [] -> pf ft "%s" ct
      | _ -> pf ft "%s" (cpp_type_name d.d_name))
  | TTuple [] -> pf ft "Unit"
  | TTuple [ t ] -> cpp_ty ft t
  | TTuple l -> pf ft "std::tuple<%a>" (list cpp_ty) l
  | TOption t -> pf ft "std::optional<%a>" cpp_ty t
  | TList t -> pf ft "List<%a>" cpp_ty t
  | TArray t -> pf ft "std::vector<%a>" cpp_ty t
  | TArrow _ as t ->
      let args, ret = arrow_parts t in
      pf ft "std::function<%a(%a)>" cpp_ty ret (list cpp_ty) args

let cpp_arg ft = function Small -> pf ft "int64_t" | Arg t -> cpp_ty ft t
let is_cheap_by_val = function TBool | TUnit -> true | _ -> false

let pp_param_ty ft t =
  if is_cheap_by_val t then cpp_ty ft t else pf ft "const %a&" cpp_ty t

let is_checked_sort (c : constr) = c.c_res = TSty && List.mem Small c.c_args
let sort_maker (c : constr) = "kanon_sort_" ^ c.c_name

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

let mentions_opt x = function None -> false | Some e -> mentions x e

let rec needs_gmp_expr (e : expr) =
  let go = needs_gmp_expr in
  match e.e with
  | EInt z -> not (Z.fits_int64 z)
  | EVar _ | EBool _ | EUnit | ENone | ENil | EUnreachable | EGlobal _ -> false
  | ECall (_, l) | EConstr (_, l) | ELocalCall (_, l) | ETuple l | EArray l ->
      List.exists go l
  | EApply (a, l) -> go a || List.exists go l
  | ENode (a, b) | EBinop (_, a, b) | ECons (a, b) | EAssert (a, b) ->
      go a || go b
  | ELet (p, a, b) -> needs_gmp_pat p || go a || go b
  | ELetFun (_, _, a, b) -> go a || go b
  | EUnop (_, a) | ESome a | EField (a, _) -> go a
  | EIf (a, b, c) -> go a || go b || go c
  | ERecord l -> List.exists (fun (_, e) -> go e) l
  | EMatch (scruts, cases) ->
      List.exists go scruts
      || List.exists
           (fun (c : case) ->
             needs_gmp_pat c.pat
             || Option.fold ~none:false ~some:go c.guard
             || go c.body)
           cases

and needs_gmp_pat (p : pat) =
  match p.p with
  | PInt z -> not (Z.fits_int64 z)
  | PAny | PVar _ | PBool _ | PUnit | PNone | PNil -> false
  | PAs (q, _) | PSome q -> needs_gmp_pat q
  | POr (a, b) | PComm (a, b) | PCons (a, b) ->
      needs_gmp_pat a || needs_gmp_pat b
  | PTuple l | PConstr (_, l) -> List.exists needs_gmp_pat l
  | PRecord fs -> List.exists (fun (_, q) -> needs_gmp_pat q) fs

let default_use_gmp (p : program) =
  match !lang.cpp_int with
  | `Gmp -> true
  | `Int64 -> false
  | `Auto -> List.exists (fun (f : fn) -> needs_gmp_expr f.body) p.fns

(* ---------------------------------------------------------------- *)
(* Context & Naming *)

type ctx = {
  prims_ext : (string * prim) list;
  prims_impl : (string * prim) list;
  fn_names : (string * string) list;
  fn_arities : (string * (ty list * ty)) list;
  prof : (string * string, int) Hashtbl.t option;
  tmp_counter : int ref;
}

let inline_prims = [ "type_of"; "tag_le" ]
let is_unit_prim (q : prim) = q.pargs = [ TUnit ]
let is_synthetic_fn (f : fn) = f.floc.loc_start.pos_fname = Check.kanon_file

let fresh ctx prefix =
  incr ctx.tmp_counter;
  Printf.sprintf "kanon_%s_%d" prefix !(ctx.tmp_counter)

let cpp_fn_name ctx f =
  match List.assoc_opt f ctx.fn_names with
  | Some n -> n
  | None -> id (flat_name f)

let prims_prefix () =
  match !lang.cpp_prims with
  | Some m -> m ^ "::"
  | None ->
      if is_host_mode () then "Host::"
      else invalid_arg "Gen_cpp: the language has no [@@@cpp_prims]"

(* ---------------------------------------------------------------- *)
(* Pattern expansion & compilation *)

let rec expand_pat (p : pat) : pat list =
  let wrap d = { p with p = d } in
  match p.p with
  | POr (a, b) | PComm (a, b) -> expand_pat a @ expand_pat b
  | PAs (q, x) -> List.map (fun q' -> wrap (PAs (q', x))) (expand_pat q)
  | PSome q -> List.map (fun q' -> wrap (PSome q')) (expand_pat q)
  | PCons (h, t) ->
      List.concat_map
        (fun h' -> List.map (fun t' -> wrap (PCons (h', t'))) (expand_pat t))
        (expand_pat h)
  | PTuple l -> List.map (fun l' -> wrap (PTuple l')) (expand_pat_list l)
  | PConstr (c, l) ->
      List.map (fun l' -> wrap (PConstr (c, l'))) (expand_pat_list l)
  | PRecord fs ->
      let ks = List.map fst fs in
      let vs = expand_pat_list (List.map snd fs) in
      List.map (fun vs' -> wrap (PRecord (List.combine ks vs'))) vs
  | PAny | PVar _ | PInt _ | PBool _ | PUnit | PNone | PNil -> [ p ]

and expand_pat_list = function
  | [] -> [ [] ]
  | p :: rest ->
      let ps = expand_pat p in
      let rs = expand_pat_list rest in
      List.concat_map (fun p' -> List.map (fun r' -> p' :: r') rs) ps

let int64_lit ft z =
  if Z.equal z (Z.of_int64 Int64.min_int) then
    pf ft "(-9223372036854775807LL - 1)"
  else pf ft "%sLL" (Z.to_string z)

let z_lit ft z =
  if Z.equal z Z.zero then pf ft "Z(0)"
  else if Z.fits_int64 z then pf ft "kanon_z::of_int(%a)" int64_lit z
  else pf ft "kanon_z::of_string(%S)" (Z.to_string z)

let is_user_variant_ty = function
  | TData s ->
      let d = decl_of_ty (TData s) in
      (not (Check.generated_type d.d_name)) && constrs_of d <> []
  | _ -> false

let is_pat_ignored ~used (p : pat) =
  match p.p with PAny | PUnit -> true | PVar x -> not (used x) | _ -> false

let rec emit_pat_match ctx ~used ft ~small (scrut : string) (p : pat)
    (on_match : Format.formatter -> unit -> unit) =
  match p.p with
  | PAny | PUnit -> on_match ft ()
  | PVar x ->
      if used x then
        if small then pf ft "const Z %s = kanon_z::of_int(%s);@ " (id x) scrut
        else pf ft "const auto& %s = %s;@ " (id x) scrut;
      on_match ft ()
  | PAs (p', x) ->
      if used x then
        if small then pf ft "const Z %s = kanon_z::of_int(%s);@ " (id x) scrut
        else pf ft "const auto& %s = %s;@ " (id x) scrut;
      emit_pat_match ctx ~used ft ~small scrut p' on_match
  | PInt z ->
      if small then
        pf ft "@[<v 2>if (static_cast<int64_t>(%s) == %a) {@ %a@]@ }" scrut
          int64_lit z on_match ()
      else pf ft "@[<v 2>if (%s == %a) {@ %a@]@ }" scrut z_lit z on_match ()
  | PBool b ->
      if b then pf ft "@[<v 2>if (%s) {@ %a@]@ }" scrut on_match ()
      else pf ft "@[<v 2>if (!(%s)) {@ %a@]@ }" scrut on_match ()
  | PNone -> pf ft "@[<v 2>if (!(%s).has_value()) {@ %a@]@ }" scrut on_match ()
  | PSome q ->
      if is_pat_ignored ~used q then
        pf ft "@[<v 2>if ((%s).has_value()) {@ %a@]@ }" scrut on_match ()
      else
        let tmp = fresh ctx "opt" in
        pf ft "@[<v 2>if ((%s).has_value()) {@ const auto& %s = *(%s);@ %a@]@ }"
          scrut tmp scrut
          (fun ft () -> emit_pat_match ctx ~used ft ~small:false tmp q on_match)
          ()
  | PNil -> pf ft "@[<v 2>if ((%s).empty()) {@ %a@]@ }" scrut on_match ()
  | PCons (h, tl) ->
      let th = fresh ctx "hd" in
      let tt = fresh ctx "tl" in
      pf ft "@[<v 2>if (!(%s).empty()) {@ " scrut;
      if not (is_pat_ignored ~used h) then
        pf ft "const auto& %s = (%s).head();@ " th scrut;
      if not (is_pat_ignored ~used tl) then
        pf ft "const auto %s = (%s).tail();@ " tt scrut;
      emit_pat_match ctx ~used ft ~small:false th h (fun ft () ->
          emit_pat_match ctx ~used ft ~small:false tt tl on_match);
      pf ft "@]@ }"
  | PTuple ps ->
      let rec chain i = function
        | [] -> on_match ft ()
        | q :: rest ->
            if is_pat_ignored ~used q then chain (i + 1) rest
            else
              let tmp = fresh ctx "tup" in
              pf ft "const auto& %s = std::get<%d>(%s);@ " tmp i scrut;
              emit_pat_match ctx ~used ft ~small:false tmp q (fun ft () ->
                  chain (i + 1) rest)
      in
      chain 0 ps
  | PRecord fields ->
      let rec chain = function
        | [] -> on_match ft ()
        | (f, q) :: rest ->
            if is_pat_ignored ~used q then chain rest
            else
              let tmp = fresh ctx "fld" in
              pf ft "const auto& %s = (%s).%s;@ " tmp scrut (id f);
              emit_pat_match ctx ~used ft ~small:false tmp q (fun ft () ->
                  chain rest)
      in
      chain fields
  | PConstr (c, args) ->
      emit_pat_constr ctx ~used ft scrut p.pty c args on_match
  | POr _ | PComm _ -> assert false

and emit_pat_constr ctx ~used ft scrut pty (c : constr) (args : pat list)
    on_match =
  if is_host_mode () && not (is_user_variant_ty pty) then
    let match_host_ctor cname (arg_specs : (arg * pat) list) =
      let need_unpack =
        List.exists (fun (_, q) -> not (is_pat_ignored ~used q)) arg_specs
      in
      pf ft "@[<v 2>if (Host::is_%s(%s)) {@ " cname scrut;
      (if not need_unpack then on_match ft ()
       else
         let u = fresh ctx "u" in
         pf ft "const auto %s = Host::unpack_%s(%s);@ " u cname scrut;
         match arg_specs with
         | [ (a, q) ] ->
             emit_pat_match ctx ~used ft ~small:(a = Small) u q on_match
         | _ ->
             let rec chain i = function
               | [] -> on_match ft ()
               | (a, q) :: rest ->
                   if is_pat_ignored ~used q then chain (i + 1) rest
                   else
                     let tmp = fresh ctx "f" in
                     pf ft "const auto& %s = std::get<%d>(%s);@ " tmp i u;
                     emit_pat_match ctx ~used ft ~small:(a = Small) tmp q
                       (fun ft () -> chain (i + 1) rest)
             in
             chain 0 arg_specs);
      pf ft "@]@ }"
    in
    if pty = TTerm && List.mem c.c_name !lang.node_kinds then
      match args with
      | { p = PConstr (op, op_params); _ } :: operands ->
          let all =
            List.map2 (fun a q -> (a, q)) op.c_args op_params
            @ List.map (fun q -> (Arg q.pty, q)) operands
          in
          match_host_ctor (cpp_constr_name op) all
      | _ -> match_host_ctor (cpp_constr_name c) (List.combine c.c_args args)
    else
      match (cpp_constr_bool c, args) with
      | Some (t_name, f_name), [ { p = PBool b; _ } ] ->
          let nm = if b then t_name else f_name in
          pf ft "@[<v 2>if (Host::is_%s(%s)) {@ %a@]@ }" nm scrut on_match ()
      | _ -> match_host_ctor (cpp_constr_name c) (List.combine c.c_args args)
  else
    (* Standalone mode, or user-declared variant in host mode *)
    let variant_expr =
      match pty with
      | TTerm -> Printf.sprintf "(%s).kind().v" scrut
      | TKind -> Printf.sprintf "(%s).v" scrut
      | TSty -> Printf.sprintf "(%s).data().v" scrut
      | TData _ when is_user_variant_ty pty ->
          Printf.sprintf "(%s).data().v" scrut
      | _ -> scrut
    in
    let cname = cpp_constr_name c in
    let pairs = List.combine c.c_args args in
    let need_fields =
      List.exists (fun (_, q) -> not (is_pat_ignored ~used q)) pairs
    in
    if not need_fields then
      pf ft "@[<v 2>if (std::holds_alternative<%s>(%s)) {@ %a@]@ }" cname
        variant_expr on_match ()
    else
      let ptr = fresh ctx "p" in
      pf ft "@[<v 2>if (const auto* %s = std::get_if<%s>(&(%s))) {@ " ptr cname
        variant_expr;
      let rec chain i = function
        | [] -> on_match ft ()
        | (a, q) :: rest ->
            if is_pat_ignored ~used q then chain (i + 1) rest
            else
              let field = Printf.sprintf "%s->p%d" ptr (i + 1) in
              emit_pat_match ctx ~used ft ~small:(a = Small) field q
                (fun ft () -> chain (i + 1) rest)
      in
      chain 0 pairs;
      pf ft "@]@ }"

and emit_multi_pat_match ctx ~used ft (scruts : string list) (p : pat) on_match
    =
  match (scruts, p.p) with
  | [ s ], _ -> emit_pat_match ctx ~used ft ~small:false s p on_match
  | _, PTuple ps when List.length ps = List.length scruts ->
      let rec chain = function
        | [] -> on_match ft ()
        | (s, q) :: rest ->
            emit_pat_match ctx ~used ft ~small:false s q (fun ft () ->
                chain rest)
      in
      chain (List.combine scruts ps)
  | _, PAny -> on_match ft ()
  | _ ->
      let tup = fresh ctx "scrut" in
      pf ft "const auto %s = std::make_tuple(%s);@ " tup
        (String.concat ", " scruts);
      emit_pat_match ctx ~used ft ~small:false tup p on_match

(* ---------------------------------------------------------------- *)
(* Expressions & Statements *)

let rec expr ctx ft (e : expr) =
  let go = expr ctx in
  match e.e with
  | EVar x -> pf ft "%s" (id x)
  | EInt z -> z_lit ft z
  | EBool b -> pf ft "%b" b
  | EUnit -> pf ft "Unit{}"
  | EUnreachable ->
      pf ft "([&]() -> %a { throw std::logic_error(\"unreachable\"); }())"
        cpp_ty e.ety
  | EConstr (c, args) -> expr_constr ctx ft c args
  | ENode (k, s) -> expr_node ctx ft k s
  | ECall ("type_of", [ a ]) -> (
      if is_host_mode () then pf ft "kanon_type_of(%a)" go a
      else
        match !lang.cpp_type_of with
        | Some f -> pf ft "(%s)(%a)" f go a
        | None -> pf ft "(%a).ty()" go a)
  | ECall ("tag_le", [ a; b ]) -> pf ft "kanon_tag_le(%a, %a)" go a go b
  | EArray l ->
      let elem_ty = match e.ety with TArray t -> t | _ -> assert false in
      pf ft "std::vector<%a>{%a}" cpp_ty elem_ty (list go) l
  | ECall ("array_length", [ a ]) ->
      pf ft "kanon_z::of_int(static_cast<int64_t>((%a).size()))" go a
  | ECall ("array_get", [ a; i ]) ->
      pf ft "(%a).at(static_cast<size_t>(kanon_z::to_int(%a)))" go a go i
  | ECall ("array_set", [ a; i; v ]) ->
      pf ft
        "([&]() { auto kanon_a = %a; \
         kanon_a.at(static_cast<size_t>(kanon_z::to_int(%a))) = %a; return \
         kanon_a; }())"
        go a go i go v
  | ECall ("array_of_list", [ l ]) -> pf ft "(%a).to_vector()" go l
  | ECall ("array_to_list", [ a ]) ->
      let elem_ty = match e.ety with TList t -> t | _ -> assert false in
      pf ft "List<%a>::from_vector(%a)" cpp_ty elem_ty go a
  | ECall (f, args) -> expr_call ctx ft e.ety f args
  | EGlobal f -> expr_global ctx ft e.ety f
  | ELocalCall (f, args) -> pf ft "%s(%a)" (id f) (list go) args
  | EApply (f, args) -> expr_apply ctx ft e.ety f args
  | EUnop (Neg, a) -> pf ft "(-(%a))" go a
  | EUnop (Not, a) -> pf ft "(!(%a))" go a
  | EBinop (op, a, b) -> (
      match op with
      | Add -> pf ft "(%a + %a)" go a go b
      | Sub -> pf ft "(%a - %a)" go a go b
      | Mul -> pf ft "(%a * %a)" go a go b
      | Lt -> pf ft "(%a < %a)" go a go b
      | Le -> pf ft "(%a <= %a)" go a go b
      | Gt -> pf ft "(%a > %a)" go a go b
      | Ge -> pf ft "(%a >= %a)" go a go b
      | Eq ->
          if is_host_mode () && a.ety = TTerm then
            pf ft "kanon_term_eq(%a, %a)" go a go b
          else pf ft "(%a == %a)" go a go b
      | Ne ->
          if is_host_mode () && a.ety = TTerm then
            pf ft "(!kanon_term_eq(%a, %a))" go a go b
          else pf ft "(%a != %a)" go a go b
      | And -> pf ft "(%a && %a)" go a go b
      | Or -> pf ft "(%a || %a)" go a go b)
  | EIf (c, a, b) ->
      pf ft "((%a) ? static_cast<%a>(%a) : static_cast<%a>(%a))" go c cpp_ty
        e.ety go a cpp_ty e.ety go b
  | ELet _ | ELetFun _ | EMatch _ | EAssert _ ->
      pf ft "@[<v 2>([&]() -> %a {@ %a@]@ }())" cpp_ty e.ety
        (emit_stmt ctx None) e
  | ETuple [] -> pf ft "Unit{}"
  | ETuple [ a ] -> go ft a
  | ETuple l -> pf ft "std::make_tuple(%a)" (list go) l
  | ESome a ->
      let inner = match e.ety with TOption t -> t | _ -> a.ety in
      pf ft "std::optional<%a>{%a}" cpp_ty inner go a
  | ENone ->
      let inner = match e.ety with TOption t -> t | _ -> assert false in
      pf ft "std::optional<%a>{}" cpp_ty inner
  | ENil ->
      let inner = match e.ety with TList t -> t | _ -> assert false in
      pf ft "List<%a>{}" cpp_ty inner
  | ECons (h, t) ->
      let inner = match e.ety with TList ty -> ty | _ -> h.ety in
      pf ft "List<%a>::cons(%a, %a)" cpp_ty inner go h go t
  | ERecord fields ->
      let d = decl_of_ty e.ety in
      let ordered = List.map (fun (f, _) -> List.assoc f fields) d.d_fields in
      pf ft "%s{%a}" (cpp_type_name d.d_name) (list go) ordered
  | EField (r, f) -> pf ft "(%a).%s" go r (id f)

and emit_stmt ctx
    (prof_ctx : ((string * string, int) Hashtbl.t * string) option) ft
    (e : expr) =
  let emit_with_prof ft body_e =
    match prof_ctx with
    | Some (prof, fn_name) ->
        let idx = Hashtbl.find prof (fn_name, "default") in
        pf ft "++KanonProfile::counts[%d];@ return %a;" idx (expr ctx) body_e
    | None -> pf ft "return %a;" (expr ctx) body_e
  in
  match e.e with
  | EAssert (c, body) ->
      if is_host_mode () then emit_stmt ctx prof_ctx ft body
      else (
        pf ft "assert(%a);@ " (expr ctx) c;
        emit_stmt ctx prof_ctx ft body)
  | EUnreachable -> pf ft "throw std::logic_error(\"unreachable\");"
  | EIf (c, a, b) when Option.is_none prof_ctx ->
      pf ft "@[<v 2>if (%a) {@ %a@]@ @[<v 2>} else {@ %a@]@ }" (expr ctx) c
        (emit_stmt ctx None) a (emit_stmt ctx None) b
  | ELet ({ p = PVar x; _ }, rhs, body) ->
      if mentions x body then
        pf ft "const auto %s = %a;@ " (id x) (expr ctx) rhs
      else pf ft "(void)(%a);@ " (expr ctx) rhs;
      emit_stmt ctx prof_ctx ft body
  | ELet (p, rhs, body) ->
      let tmp = fresh ctx "let" in
      pf ft "const auto %s = %a;@ " tmp (expr ctx) rhs;
      let used x = mentions x body in
      let alts = expand_pat p in
      List.iter
        (fun alt ->
          emit_pat_match ctx ~used ft ~small:false tmp alt (fun ft () ->
              emit_stmt ctx prof_ctx ft body);
          pf ft "@ ")
        alts;
      if not (List.exists is_catch_all alts) then
        pf ft "throw std::logic_error(\"let pattern match failure\");"
  | ELetFun (f, params, fbody, body) ->
      let ret_ty = fbody.ety in
      let p_tys = List.map snd params in
      pf ft "@[<v 2>std::function<%a(%a)> %s = [&](%a) -> %a {@ %a@]@ };@ "
        cpp_ty ret_ty (list cpp_ty) p_tys (id f)
        (list (fun ft (x, t) ->
             if x = "_" || not (mentions x fbody) then
               pf ft "[[maybe_unused]] %a %s" pp_param_ty t
                 (if x = "_" then fresh ctx "u" else id x)
             else pf ft "%a %s" pp_param_ty t (id x)))
        params cpp_ty ret_ty (emit_stmt ctx None) fbody;
      emit_stmt ctx prof_ctx ft body
  | EMatch (scruts, cases) ->
      let scrut_vars =
        List.map
          (fun s ->
            match s.e with
            | EVar x -> id x
            | _ ->
                let tmp = fresh ctx "s" in
                pf ft "const auto %s = %a;@ " tmp (expr ctx) s;
                tmp)
          scruts
      in
      let emit_case (c : case) =
        let alts = expand_pat c.pat in
        let used x = mentions_opt x c.guard || mentions x c.body in
        let emit_body ft () =
          (match c.rule with None -> () | Some r -> pf ft "/* %s */@ " r);
          (match prof_ctx with
          | Some (prof, fn_name) ->
              let arm = Option.value ~default:"default" c.rule in
              let idx = Hashtbl.find prof (fn_name, arm) in
              pf ft "++KanonProfile::counts[%d];@ " idx
          | None -> ());
          emit_stmt ctx None ft c.body
        in
        let emit_guarded ft () =
          match c.guard with
          | None -> emit_body ft ()
          | Some g ->
              pf ft "@[<v 2>if (%a) {@ %a@]@ }" (expr ctx) g emit_body ()
        in
        List.iter
          (fun alt ->
            if is_catch_all alt && Option.is_none c.guard then (
              emit_body ft ();
              pf ft "@ ")
            else (
              pf ft "@[<v 2>{@ ";
              emit_multi_pat_match ctx ~used ft scrut_vars alt emit_guarded;
              pf ft "@]@ }@ "))
          alts
      in
      List.iter emit_case cases;
      let ends_with_total =
        match List.rev cases with
        | { pat; guard = None; _ } :: _ -> is_catch_all pat
        | _ -> false
      in
      if not ends_with_total then
        pf ft "throw std::logic_error(\"non-exhaustive match\");"
  | _ -> emit_with_prof ft e

and expr_constr ctx ft (c : constr) (args : expr list) =
  let pp_arg ft (a, e) =
    match a with
    | Small -> pf ft "kanon_z::to_int(%a)" (expr ctx) e
    | Arg _ -> expr ctx ft e
  in
  let pairs = List.combine c.c_args args in
  if is_host_mode () && not (is_user_variant_ty c.c_res) then
    match (cpp_constr_bool c, args) with
    | Some (t_name, f_name), [ { e = EBool b; _ } ] ->
        pf ft "Host::mk_%s()" (if b then t_name else f_name)
    | _ -> pf ft "Host::mk_%s(%a)" (cpp_constr_name c) (list pp_arg) pairs
  else if is_checked_sort c then
    pf ft "%s(%a)" (sort_maker c) (list pp_arg) pairs
  else pf ft "%a{%s{%a}}" cpp_ty c.c_res (cpp_constr_name c) (list pp_arg) pairs

and expr_node ctx ft (k : expr) (s : expr) =
  if not (is_host_mode ()) then pf ft "node(%a, %a)" (expr ctx) k (expr ctx) s
  else
    let emit_op (op : constr) (op_args : expr list) (operands : expr list) =
      let pp_arg ft (a, e) =
        match a with
        | Small -> pf ft "kanon_z::to_int(%a)" (expr ctx) e
        | Arg _ -> expr ctx ft e
      in
      let all =
        List.map2 (fun a e -> (a, e)) op.c_args op_args
        @ List.map (fun e -> (Arg e.ety, e)) operands
      in
      pf ft "Host::mk_%s(%a)" (cpp_constr_name op) (list pp_arg) all
    in
    match k.e with
    | ECall ("mk_commut_binop", [ { e = EConstr (op, op_args); _ }; l; r ]) ->
        let kl = fresh ctx "cl" in
        let kr = fresh ctx "cr" in
        let ev_l = { l with e = EVar kl } in
        let ev_r = { r with e = EVar kr } in
        pf ft
          "([&]() { const auto %s = %a; const auto %s = %a; return \
           kanon_tag_le(%s, %s) ? %a : %a; }())"
          kl (expr ctx) l kr (expr ctx) r kl kr
          (fun ft () -> emit_op op op_args [ ev_l; ev_r ])
          ()
          (fun ft () -> emit_op op op_args [ ev_r; ev_l ])
          ()
    | EConstr (kc, { e = EConstr (op, op_args); _ } :: operands)
      when List.mem kc.c_name !lang.node_kinds ->
        emit_op op op_args operands
    | EConstr (c, args) -> expr_constr ctx ft c args
    | _ -> expr ctx ft k

and expr_call ctx ft ret_ty f (args : expr list) =
  let pp_args = list (expr ctx) in
  let emit_target target param_tys =
    let n_given = List.length args in
    let n_params = List.length param_tys in
    if n_given < n_params then
      let remain =
        List.filteri (fun i _ -> i >= n_given) param_tys
        |> List.mapi (fun i t -> (Printf.sprintf "kanon_pa_%d" i, t))
      in
      let cap =
        List.mapi (fun i a -> (Printf.sprintf "kanon_ca_%d" i, a)) args
      in
      let _, inner_ret = arrow_parts ret_ty in
      pf ft "([%a](%a) -> %a { return %s(%a%s%a); })"
        (list (fun ft (v, a) -> pf ft "%s = %a" v (expr ctx) a))
        cap
        (list (fun ft (v, t) -> pf ft "%a %s" pp_param_ty t v))
        remain cpp_ty inner_ret target
        (list (fun ft (v, _) -> pf ft "%s" v))
        cap
        (if cap <> [] && remain <> [] then ", " else "")
        (list (fun ft (v, _) -> pf ft "%s" v))
        remain
    else pf ft "%s(%a)" target pp_args args
  in
  match List.assoc_opt f ctx.prims_ext with
  | Some q -> (
      let target = prims_prefix () ^ id (plain_name f) in
      match (args, is_unit_prim q) with
      | [], _ -> pf ft "%s()" target
      | [ { e = EUnit; _ } ], true -> pf ft "%s()" target
      | [ e ], true -> pf ft "((void)(%a), %s())" (expr ctx) e target
      | _ -> emit_target target q.pargs)
  | None -> (
      match List.assoc_opt f ctx.prims_impl with
      | Some q -> (
          let target = id (flat_name f) in
          match (args, is_unit_prim q) with
          | [], _ -> pf ft "%s()" target
          | [ { e = EUnit; _ } ], true -> pf ft "%s()" target
          | [ e ], true -> pf ft "((void)(%a), %s())" (expr ctx) e target
          | _ -> emit_target target q.pargs)
      | None ->
          let target = cpp_fn_name ctx f in
          let param_tys =
            match List.assoc_opt f ctx.fn_arities with
            | Some (pts, _) -> pts
            | None -> List.map (fun a -> a.ety) args
          in
          emit_target target param_tys)

and expr_global ctx ft ty f =
  let target =
    match List.assoc_opt f ctx.prims_ext with
    | Some _ -> prims_prefix () ^ id (plain_name f)
    | None -> (
        match List.assoc_opt f ctx.prims_impl with
        | Some _ -> id (flat_name f)
        | None -> cpp_fn_name ctx f)
  in
  let p_tys, r_ty = arrow_parts ty in
  let ps = List.mapi (fun i t -> (Printf.sprintf "kanon_g_%d" i, t)) p_tys in
  pf ft "([](%a) -> %a { return %s(%a); })"
    (list (fun ft (v, t) -> pf ft "%a %s" pp_param_ty t v))
    ps cpp_ty r_ty target
    (list (fun ft (v, _) -> pf ft "%s" v))
    ps

and expr_apply ctx ft ret_ty f (args : expr list) =
  let p_tys, _ = arrow_parts f.ety in
  let n_given = List.length args in
  let n_params = List.length p_tys in
  if n_given = n_params then
    pf ft "(%a)(%a)" (expr ctx) f (list (expr ctx)) args
  else if n_given < n_params then
    let remain =
      List.filteri (fun i _ -> i >= n_given) p_tys
      |> List.mapi (fun i t -> (Printf.sprintf "kanon_aa_%d" i, t))
    in
    let cap = List.mapi (fun i a -> (Printf.sprintf "kanon_ca_%d" i, a)) args in
    let _, inner_ret = arrow_parts ret_ty in
    pf ft "([kanon_fn = %a%s%a](%a) -> %a { return kanon_fn(%a%s%a); })"
      (expr ctx) f
      (if cap <> [] then ", " else "")
      (list (fun ft (v, a) -> pf ft "%s = %a" v (expr ctx) a))
      cap
      (list (fun ft (v, t) -> pf ft "%a %s" pp_param_ty t v))
      remain cpp_ty inner_ret
      (list (fun ft (v, _) -> pf ft "%s" v))
      cap
      (if cap <> [] && remain <> [] then ", " else "")
      (list (fun ft (v, _) -> pf ft "%s" v))
      remain
  else
    (* Curried call returning a function that is immediately applied *)
    let rec split k l =
      if k <= 0 then ([], l)
      else
        match l with
        | [] -> ([], [])
        | x :: xs ->
            let a, b = split (k - 1) xs in
            (x :: a, b)
    in
    let first, rest = split n_params args in
    pf ft "((%a)(%a))(%a)" (expr ctx) f
      (list (expr ctx))
      first
      (list (expr ctx))
      rest

(* ---------------------------------------------------------------- *)
(* Runtime Prelude (Unit, List, Hasher, Z helpers) *)

let emit_runtime_prelude ~use_gmp ft =
  pf ft "#ifndef KANON_USE_GMP@ ";
  pf ft "#define KANON_USE_GMP %d@ " (if use_gmp then 1 else 0);
  pf ft "#endif@ @ ";
  pf ft "#include <algorithm>@ ";
  pf ft "#include <bit>@ ";
  pf ft "#include <cassert>@ ";
  pf ft "#include <climits>@ ";
  pf ft "#include <concepts>@ ";
  pf ft "#include <cstddef>@ ";
  pf ft "#include <cstdint>@ ";
  pf ft "#include <functional>@ ";
  pf ft "#include <memory>@ ";
  pf ft "#include <optional>@ ";
  pf ft "#include <stdexcept>@ ";
  pf ft "#include <string>@ ";
  pf ft "#include <tuple>@ ";
  pf ft "#include <type_traits>@ ";
  pf ft "#include <unordered_map>@ ";
  pf ft "#include <utility>@ ";
  pf ft "#include <variant>@ ";
  pf ft "#include <vector>@ ";
  pf ft "#if KANON_USE_GMP@ ";
  pf ft "#include <gmpxx.h>@ ";
  pf ft "#endif@ ";
  List.iter
    (fun inc ->
      if String.length inc > 0 && (inc.[0] = '<' || inc.[0] = '"') then
        pf ft "#include %s@ " inc
      else pf ft "#include \"%s\"@ " inc)
    !lang.cpp_includes;
  pf ft "@ "

let emit_core_helpers ft =
  pf ft "%s@ @ "
    {|using Unit = std::monostate;

template <typename T>
struct List {
  struct Node {
    T head;
    std::shared_ptr<const Node> tail;
  };
  std::shared_ptr<const Node> ptr;

  bool empty() const { return !ptr; }
  const T& head() const { return ptr->head; }
  List tail() const { return List{ptr->tail}; }

  static List nil() { return List{}; }
  static List cons(T h, List t) {
    return List{std::make_shared<const Node>(Node{std::move(h), std::move(t.ptr)})};
  }
  static List from_vector(const std::vector<T>& v) {
    List acc;
    for (auto it = v.rbegin(); it != v.rend(); ++it) {
      acc = cons(*it, std::move(acc));
    }
    return acc;
  }
  std::vector<T> to_vector() const {
    std::vector<T> out;
    for (auto p = ptr; p; p = p->tail) out.push_back(p->head);
    return out;
  }
  bool operator==(const List& o) const {
    auto a = ptr;
    auto b = o.ptr;
    while (a && b) {
      if (a == b) return true;
      if (!(a->head == b->head)) return false;
      a = a->tail;
      b = b->tail;
    }
    return !a && !b;
  }
};

namespace detail {
inline size_t hash_combine(size_t seed, size_t v) {
  return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}

template <typename T>
struct Hasher {
  static size_t apply(const T& x) {
    if constexpr (requires { x.hash(); }) {
      return x.hash();
    } else if constexpr (requires { std::hash<T>{}(x); }) {
      return std::hash<T>{}(x);
    } else {
      return 0;
    }
  }
};

template <typename T>
size_t hash_of(const T& x) {
  return Hasher<std::remove_cvref_t<T>>::apply(x);
}

#if KANON_USE_GMP
template <>
struct Hasher<mpz_class> {
  static size_t apply(const mpz_class& x) {
    mpz_srcptr m = x.get_mpz_t();
    size_t h = static_cast<size_t>(mpz_sgn(m) + 1);
    size_t n = mpz_size(m);
    h = hash_combine(h, n);
    for (size_t i = 0; i < n; ++i) {
      h = hash_combine(h, static_cast<size_t>(mpz_getlimbn(m, static_cast<mp_size_t>(i))));
    }
    return h;
  }
};
#endif

template <typename T>
struct Hasher<std::optional<T>> {
  static size_t apply(const std::optional<T>& o) {
    return o ? hash_combine(1, hash_of(*o)) : 0;
  }
};

template <typename T>
struct Hasher<std::vector<T>> {
  static size_t apply(const std::vector<T>& v) {
    size_t h = v.size();
    for (const auto& x : v) h = hash_combine(h, hash_of(x));
    return h;
  }
};

template <typename T>
struct Hasher<List<T>> {
  static size_t apply(const List<T>& l) {
    size_t h = 0;
    for (auto p = l.ptr; p; p = p->tail) h = hash_combine(h, hash_of(p->head));
    return h;
  }
};

template <typename... Ts>
struct Hasher<std::tuple<Ts...>> {
  static size_t apply(const std::tuple<Ts...>& t) {
    size_t h = 0;
    std::apply([&](const auto&... xs) { ((h = hash_combine(h, hash_of(xs))), ...); }, t);
    return h;
  }
};

template <typename... Ts>
struct Hasher<std::variant<Ts...>> {
  static size_t apply(const std::variant<Ts...>& v) {
    size_t h = v.index();
    std::visit([&](const auto& alt) { h = hash_combine(h, hash_of(alt)); }, v);
    return h;
  }
};
}  // namespace detail

#if KANON_USE_GMP
using Z = mpz_class;
#else
using Z = int64_t;
#endif

namespace kanon_z {
template <typename T>
inline Z of_int(const T& x) {
#if KANON_USE_GMP
  if constexpr (std::is_same_v<std::remove_cvref_t<T>, Z>) {
    return x;
  } else {
    return Z(static_cast<long>(x));
  }
#else
  return static_cast<int64_t>(x);
#endif
}

inline Z of_string(const char* s) {
#if KANON_USE_GMP
  return Z(s);
#else
  return std::stoll(s);
#endif
}

inline int64_t to_int(const Z& x) {
#if KANON_USE_GMP
  return static_cast<int64_t>(x.get_si());
#else
  return x;
#endif
}

inline Z z_pow2(const Z& n) {
  if (n < 0) return Z(1);
#if KANON_USE_GMP
  Z one(1);
  Z r;
  mpz_mul_2exp(r.get_mpz_t(), one.get_mpz_t(), static_cast<mp_bitcnt_t>(n.get_ui()));
  return r;
#else
  if (n >= 63) return 0;
  return static_cast<int64_t>(1ULL << static_cast<unsigned>(n));
#endif
}

inline Z bv_mask(const Z& n, const Z& z) {
  if (n <= 0) return Z(0);
#if KANON_USE_GMP
  Z r;
  mpz_fdiv_r_2exp(r.get_mpz_t(), z.get_mpz_t(), static_cast<mp_bitcnt_t>(n.get_ui()));
  return r;
#else
  if (n >= 64) return z;
  uint64_t mask = (1ULL << static_cast<unsigned>(n)) - 1ULL;
  return static_cast<int64_t>(static_cast<uint64_t>(z) & mask);
#endif
}

inline Z bv_to_z(bool is_signed, const Z& bits, const Z& z) {
  if (!is_signed || bits <= 0) return z;
#if KANON_USE_GMP
  Z u = bv_mask(bits, z);
  Z sign_bit = z_pow2(bits - 1);
  if (u >= sign_bit) return u - z_pow2(bits);
  return u;
#else
  if (bits >= 64) return z;
  uint64_t u = static_cast<uint64_t>(bv_mask(bits, z));
  uint64_t sign_bit = 1ULL << static_cast<unsigned>(bits - 1);
  if (u & sign_bit) {
    uint64_t ext = ~((1ULL << static_cast<unsigned>(bits)) - 1ULL);
    return static_cast<int64_t>(u | ext);
  }
  return static_cast<int64_t>(u);
#endif
}

inline Z z_land(const Z& a, const Z& b) { return a & b; }
inline Z z_lor(const Z& a, const Z& b) { return a | b; }
inline Z z_lxor(const Z& a, const Z& b) { return a ^ b; }

inline Z z_lnot(const Z& a) {
#if KANON_USE_GMP
  Z r;
  mpz_com(r.get_mpz_t(), a.get_mpz_t());
  return r;
#else
  return ~a;
#endif
}

inline Z z_lsl(const Z& x, const Z& s) {
  if (s < 0) return Z(0);
#if KANON_USE_GMP
  Z r;
  mpz_mul_2exp(r.get_mpz_t(), x.get_mpz_t(), static_cast<mp_bitcnt_t>(s.get_ui()));
  return r;
#else
  if (s >= 64) return 0;
  return static_cast<int64_t>(static_cast<uint64_t>(x) << static_cast<unsigned>(s));
#endif
}

inline Z z_asr(const Z& x, const Z& s) {
  if (s < 0) return x;
#if KANON_USE_GMP
  Z r;
  mpz_fdiv_q_2exp(r.get_mpz_t(), x.get_mpz_t(), static_cast<mp_bitcnt_t>(s.get_ui()));
  return r;
#else
  if (s >= 64) return x < 0 ? -1 : 0;
  return x >> static_cast<unsigned>(s);
#endif
}

inline Z z_lsr(const Z& x, const Z& s) {
  if (s < 0 || x < 0) return Z(0);
#if KANON_USE_GMP
  Z r;
  mpz_fdiv_q_2exp(r.get_mpz_t(), x.get_mpz_t(), static_cast<mp_bitcnt_t>(s.get_ui()));
  return r;
#else
  if (s >= 64) return 0;
  return static_cast<int64_t>(static_cast<uint64_t>(x) >> static_cast<unsigned>(s));
#endif
}

inline Z z_popcount(const Z& z) {
  if (z < 0) return Z(0);
#if KANON_USE_GMP
  return Z(static_cast<unsigned long>(mpz_popcount(z.get_mpz_t())));
#else
  return static_cast<int64_t>(std::popcount(static_cast<uint64_t>(z)));
#endif
}

inline Z z_log2(const Z& z) {
  if (z <= 0) return Z(0);
#if KANON_USE_GMP
  return Z(static_cast<unsigned long>(mpz_sizeinbase(z.get_mpz_t(), 2) - 1));
#else
  return static_cast<int64_t>(63 - std::countl_zero(static_cast<uint64_t>(z)));
#endif
}

inline Z z_tdiv(const Z& x, const Z& y) {
  if (y == 0) return Z(0);
#if !KANON_USE_GMP
  if (x == INT64_MIN && y == -1) return INT64_MIN;
#endif
  return x / y;
}

inline Z z_trem(const Z& x, const Z& y) {
  if (y == 0) return x;
#if !KANON_USE_GMP
  if (x == INT64_MIN && y == -1) return 0;
#endif
  return x % y;
}

inline Z z_smod(const Z& x, const Z& y) {
  if (y == 0) return x;
  Z r = z_trem(x, y);
  if ((r < 0 && y > 0) || (r > 0 && y < 0)) return r + y;
  return r;
}

inline Z z_ediv(const Z& x, const Z& y) {
  if (y == 0) return Z(0);
  Z q = z_tdiv(x, y);
  Z r = z_trem(x, y);
  if (r < 0) q += (y > 0 ? Z(-1) : Z(1));
  return q;
}

inline Z z_emod(const Z& x, const Z& y) {
  if (y == 0) return x;
  Z r = z_trem(x, y);
  if (r < 0) r += (y > 0 ? y : -y);
  return r;
}

inline bool z_divisible(const Z& x, const Z& y) {
  if (y == 0) return x == 0;
#if KANON_USE_GMP
  return mpz_divisible_p(x.get_mpz_t(), y.get_mpz_t()) != 0;
#else
  if (x == INT64_MIN && y == -1) return true;
  return (x % y) == 0;
#endif
}

inline bool z_is_odd(const Z& x) {
#if KANON_USE_GMP
  return mpz_odd_p(x.get_mpz_t()) != 0;
#else
  return (x & 1) != 0;
#endif
}
}  // namespace kanon_z|}

(* ---------------------------------------------------------------- *)
(* Type Declarations *)

let emit_struct_hash ft (fields : string list) =
  pf ft "size_t hash() const { size_t h = 0; ";
  List.iter
    (fun f -> pf ft "h = detail::hash_combine(h, detail::hash_of(%s)); " f)
    fields;
  pf ft "return h; }"

let emit_constr_struct ft (c : constr) =
  let cname = cpp_constr_name c in
  match c.c_args with
  | [] ->
      pf ft
        "struct %s { bool operator==(const %s&) const = default; size_t hash() \
         const { return 0; } };@ "
        cname cname
  | args ->
      let ps = List.mapi (fun i a -> (Printf.sprintf "p%d" (i + 1), a)) args in
      pf ft "@[<v 2>struct %s {@ " cname;
      List.iter (fun (f, a) -> pf ft "%a %s;@ " cpp_arg a f) ps;
      pf ft "bool operator==(const %s&) const = default;@ " cname;
      emit_struct_hash ft (List.map fst ps);
      pf ft "@]@ };@ "

let emit_record_struct ft (d : decl) =
  let tname = cpp_type_name d.d_name in
  pf ft "@[<v 2>struct %s {@ " tname;
  List.iter (fun (f, t) -> pf ft "%a %s;@ " cpp_ty t (id f)) d.d_fields;
  pf ft "bool operator==(const %s&) const = default;@ " tname;
  emit_struct_hash ft (List.map (fun (f, _) -> id f) d.d_fields);
  pf ft "@]@ };@ @ "

let emit_boxed_variant_fwd ft tname =
  let dname = tname ^ "Data" in
  pf ft "struct %s;@ " dname;
  pf ft "@[<v 2>struct %s {@ " tname;
  pf ft "std::shared_ptr<const %s> ptr;@ " dname;
  pf ft "%s() = default;@ " tname;
  pf ft "template <typename T>@ ";
  pf ft "requires (!std::same_as<std::remove_cvref_t<T>, %s>)@ " tname;
  pf ft "%s(T&& x);@ " tname;
  pf ft "const %s& data() const;@ " dname;
  pf ft "bool operator==(const %s& o) const;@ " tname;
  pf ft "size_t hash() const;@]@ };@ @ "

let emit_boxed_variant_def ft tname (cs : constr list) =
  let dname = tname ^ "Data" in
  List.iter (emit_constr_struct ft) cs;
  pf ft "@[<v 2>struct %s {@ " dname;
  (match cs with
  | [] -> pf ft "std::variant<std::monostate> v;@ "
  | _ ->
      pf ft "std::variant<%a> v;@ "
        (list (fun ft c -> pf ft "%s" (cpp_constr_name c)))
        cs);
  pf ft "bool operator==(const %s&) const = default;@ " dname;
  pf ft "size_t hash() const { return detail::hash_of(v); }@]@ };@ ";
  pf ft "template <typename T>@ ";
  pf ft "requires (!std::same_as<std::remove_cvref_t<T>, %s>)@ " tname;
  pf ft
    "inline %s::%s(T&& x) : ptr(std::make_shared<const \
     %s>(%s{std::forward<T>(x)})) {}@ "
    tname tname dname dname;
  pf ft "inline const %s& %s::data() const { return *ptr; }@ " dname tname;
  pf ft
    "inline bool %s::operator==(const %s& o) const { return ptr == o.ptr || \
     (ptr && o.ptr && *ptr == *o.ptr); }@ "
    tname tname;
  pf ft "inline size_t %s::hash() const { return ptr ? ptr->hash() : 0; }@ @ "
    tname

let topo_sort_records (recs : decl list) =
  let names = List.map (fun d -> d.d_name) recs in
  let rec deps_of_ty acc = function
    | TData s when List.mem s names -> s :: acc
    | TTuple l -> List.fold_left deps_of_ty acc l
    | TOption t | TList t | TArray t -> deps_of_ty acc t
    | TArrow (a, b) -> deps_of_ty (deps_of_ty acc a) b
    | _ -> acc
  in
  let visited = Hashtbl.create 16 in
  let out = ref [] in
  let rec visit (d : decl) =
    if not (Hashtbl.mem visited d.d_name) then (
      Hashtbl.add visited d.d_name ();
      List.iter
        (fun (_, t) ->
          List.iter
            (fun dep ->
              match List.find_opt (fun r -> r.d_name = dep) recs with
              | Some r -> visit r
              | None -> ())
            (deps_of_ty [] t))
        d.d_fields;
      out := d :: !out)
  in
  List.iter visit recs;
  List.rev !out

let emit_standalone_types ft =
  let has_comm = !lang.commutative <> [] in
  let abstract_decls = ref [] in
  let record_decls = ref [] in
  let user_variant_decls = ref [] in
  let op_decls = ref [] in
  let ty_decl = ref None in
  let kind_decl = ref None in
  List.iter
    (fun (d : decl) ->
      if d.d_name = "kind" then kind_decl := Some d
      else if d.d_name = "ty" then ty_decl := Some d
      else if Check.generated_type d.d_name then op_decls := !op_decls @ [ d ]
      else
        match (constrs_of d, d.d_fields, cpp_abstract_type d) with
        | [], [], Some _ -> abstract_decls := !abstract_decls @ [ d ]
        | [], [], None ->
            raise
              (Check.Error
                 ( d.d_loc,
                   Fmt.str
                     "type %s is abstract: [@cpp \"T\"] or [@@@@@@cpp_type %S \
                      \"T\"] gives its C++ type"
                     d.d_name d.d_name ))
        | [], _, _ -> record_decls := !record_decls @ [ d ]
        | _, _, _ -> user_variant_decls := !user_variant_decls @ [ d ])
    !lang.decls;
  (* 1. Forward declare Kind, Ty, TermNode and struct Term *)
  pf ft "struct Kind;@ ";
  pf ft "struct Ty;@ ";
  pf ft "struct TermNode;@ ";
  pf ft "@[<v 2>struct Term {@ ";
  pf ft "std::shared_ptr<const TermNode> ptr;@ ";
  pf ft "Term() = default;@ ";
  pf ft
    "explicit Term(std::shared_ptr<const TermNode> p) : ptr(std::move(p)) {}@ ";
  pf ft "const Kind& kind() const;@ ";
  pf ft "const Ty& ty() const;@ ";
  pf ft "uint64_t tag() const;@ ";
  pf ft "bool operator==(const Term& o) const;@ ";
  pf ft "size_t hash() const;@]@ };@ @ ";
  (* 2. Forward declare Ty *)
  emit_boxed_variant_fwd ft "Ty";
  (* 3. Abstract type aliases *)
  List.iter
    (fun (d : decl) ->
      pf ft "using %s = %s;@ " (cpp_type_name d.d_name)
        (Option.get (cpp_abstract_type d)))
    !abstract_decls;
  if !abstract_decls <> [] then pf ft "@ ";
  (* 4. Forward declare user variants *)
  List.iter
    (fun (d : decl) -> emit_boxed_variant_fwd ft (cpp_type_name d.d_name))
    !user_variant_decls;
  (* 5. User records (topologically sorted) *)
  List.iter (emit_record_struct ft) (topo_sort_records !record_decls);
  (* 6. User variant definitions *)
  List.iter
    (fun (d : decl) ->
      emit_boxed_variant_def ft (cpp_type_name d.d_name) (constrs_of d))
    !user_variant_decls;
  (* 7. Ty definition *)
  let ty_constrs = match !ty_decl with Some d -> constrs_of d | None -> [] in
  emit_boxed_variant_def ft "Ty" ty_constrs;
  (* 8. Op*Op definitions *)
  List.iter
    (fun (d : decl) ->
      let cs = constrs_of d in
      let tname = cpp_type_name d.d_name in
      List.iter (emit_constr_struct ft) cs;
      match cs with
      | [] -> pf ft "using %s = std::variant<std::monostate>;@ @ " tname
      | _ ->
          pf ft "using %s = std::variant<%a>;@ @ " tname
            (list (fun ft c -> pf ft "%s" (cpp_constr_name c)))
            cs)
    !op_decls;
  (* 9. Kind definition *)
  let kind_constrs =
    match !kind_decl with Some d -> constrs_of d | None -> []
  in
  List.iter (emit_constr_struct ft) kind_constrs;
  (match kind_constrs with
  | [] ->
      pf ft
        "@[<v 2>struct Kind {@ std::variant<std::monostate> v;@ bool \
         operator==(const Kind&) const = default;@ size_t hash() const { \
         return 0; }@]@ };@ @ "
  | _ ->
      pf ft
        "@[<v 2>struct Kind {@ std::variant<%a> v;@ Kind() = default;@ \
         template <typename T>@ requires \
         (!std::same_as<std::remove_cvref_t<T>, Kind>)@ Kind(T&& x) : \
         v(std::forward<T>(x)) {}@ bool operator==(const Kind&) const = \
         default;@ size_t hash() const { return detail::hash_of(v); }@]@ };@ \
         @ "
        (list (fun ft c -> pf ft "%s" (cpp_constr_name c)))
        kind_constrs);
  (* 10. TermNode & Term methods *)
  pf ft "@[<v 2>struct TermNode {@ ";
  pf ft "Kind kind;@ ";
  pf ft "Ty ty;@ ";
  pf ft "uint64_t tag;@]@ };@ @ ";
  pf ft "inline const Kind& Term::kind() const { return ptr->kind; }@ ";
  pf ft "inline const Ty& Term::ty() const { return ptr->ty; }@ ";
  pf ft "inline uint64_t Term::tag() const { return ptr->tag; }@ ";
  if !lang.hashcons = `Off then (
    pf ft
      "inline bool Term::operator==(const Term& o) const { return ptr == o.ptr \
       || (ptr && o.ptr && ptr->kind == o.ptr->kind && ptr->ty == o.ptr->ty); \
       }@ ";
    pf ft
      "inline size_t Term::hash() const { return ptr ? \
       detail::hash_combine(detail::hash_of(ptr->kind), \
       detail::hash_of(ptr->ty)) : 0; }@ @ ";
    pf ft "@[<v 2>inline Term node(Kind kind, Ty ty) {@ ";
    pf ft
      "uint64_t h = \
       static_cast<uint64_t>(detail::hash_combine(detail::hash_of(kind), \
       detail::hash_of(ty)));@ ";
    pf ft
      "return Term{std::make_shared<const TermNode>(TermNode{std::move(kind), \
       std::move(ty), h})};@]@ }@ @ ")
  else (
    pf ft
      "inline bool Term::operator==(const Term& o) const { return ptr == o.ptr \
       || (ptr && o.ptr && ptr->tag == o.ptr->tag); }@ ";
    pf ft
      "inline size_t Term::hash() const { return ptr ? \
       std::hash<uint64_t>{}(ptr->tag) : 0; }@ @ ";
    pf ft "@[<v 2>namespace detail {@ ";
    pf ft "struct NodeKey {@   Kind kind;@   Ty ty;@ ";
    pf ft "  bool operator==(const NodeKey&) const = default;@ };@ ";
    pf ft
      "struct NodeKeyHash {@   size_t operator()(const NodeKey& k) const {@ ";
    pf ft
      "    return detail::hash_combine(detail::hash_of(k.kind), \
       detail::hash_of(k.ty));@   }@ };@]@ }  // namespace detail@ @ ";
    pf ft "@[<v 2>inline Term node(Kind kind, Ty ty) {@ ";
    pf ft
      "static std::unordered_map<detail::NodeKey, Term, detail::NodeKeyHash> \
       kanon_intern;@ ";
    pf ft "static uint64_t kanon_next_tag = 0;@ ";
    pf ft "detail::NodeKey key{std::move(kind), std::move(ty)};@ ";
    pf ft "auto it = kanon_intern.find(key);@ ";
    pf ft "if (it != kanon_intern.end()) return it->second;@ ";
    pf ft
      "Term t{std::make_shared<const TermNode>(TermNode{key.kind, key.ty, \
       kanon_next_tag++})};@ ";
    pf ft "kanon_intern.emplace(std::move(key), t);@ ";
    pf ft "return t;@]@ }@ @ ");
  (* 11. Checked sort constructors *)
  let checked_sorts = List.filter is_checked_sort !lang.constrs in
  if checked_sorts <> [] then (
    pf ft
      "@[<v 2>inline void kanon_bad_nat(const char* sort, int i, int64_t n) {@ \
       throw std::invalid_argument(std::string(sort) + \": nat argument \" + \
       std::to_string(i) + \" must be positive, got \" + \
       std::to_string(n));@]@ }@ @ ";
    List.iter
      (fun (c : constr) ->
        let vars =
          List.mapi (fun i a -> (Printf.sprintf "a%d" (i + 1), a)) c.c_args
        in
        pf ft "@[<v 2>inline Ty %s(%a) {@ " (sort_maker c)
          (list (fun ft (x, a) -> pf ft "%a %s" cpp_arg a x))
          vars;
        List.iteri
          (fun i (x, a) ->
            if a = Small then
              pf ft "if (%s <= 0) kanon_bad_nat(%S, %d, %s);@ " x c.c_name
                (i + 1) x)
          vars;
        pf ft "return Ty{%s{%a}};@]@ }@ @ " (cpp_constr_name c)
          (list (fun ft (x, _) -> pf ft "%s" x))
          vars)
      checked_sorts);
  (* 12. tag_le and sort_by_tag helper *)
  (if has_comm then
     match !lang.cpp_tag_le with
     | Some e ->
         pf ft
           "inline bool kanon_tag_le(const Term& a, const Term& b) { return \
            (%s)(a, b); }@ @ "
           e
     | None ->
         pf ft
           "inline bool kanon_tag_le(const Term& a, const Term& b) { return \
            a.tag() <= b.tag(); }@ @ ");
  pf ft
    "inline List<Term> kanon_sort_by_tag(const List<Term>& l) {@   auto v = \
     l.to_vector();@   std::sort(v.begin(), v.end(), [](const Term& a, const \
     Term& b) { return a.tag() < b.tag(); });@   return \
     List<Term>::from_vector(v);@ }@ @ "

let emit_host_types ft =
  let abstract_decls = ref [] in
  let record_decls = ref [] in
  let user_variant_decls = ref [] in
  List.iter
    (fun (d : decl) ->
      if not (Check.generated_type d.d_name) then
        match (constrs_of d, d.d_fields, cpp_abstract_type d) with
        | [], [], Some _ -> abstract_decls := !abstract_decls @ [ d ]
        | [], [], None -> ()
        | [], _, _ -> record_decls := !record_decls @ [ d ]
        | _, _, _ -> user_variant_decls := !user_variant_decls @ [ d ])
    !lang.decls;
  List.iter
    (fun (d : decl) ->
      pf ft "using %s = %s;@ " (cpp_type_name d.d_name)
        (Option.get (cpp_abstract_type d)))
    !abstract_decls;
  if !abstract_decls <> [] then pf ft "@ ";
  List.iter
    (fun (d : decl) -> emit_boxed_variant_fwd ft (cpp_type_name d.d_name))
    !user_variant_decls;
  List.iter (emit_record_struct ft) (topo_sort_records !record_decls);
  List.iter
    (fun (d : decl) ->
      emit_boxed_variant_def ft (cpp_type_name d.d_name) (constrs_of d))
    !user_variant_decls;
  pf ft "%s@ @ "
    {|namespace detail {
template <typename Host>
struct HostTy {
  using type = int;
};
template <typename Host>
requires requires { typename Host::Ty; }
struct HostTy<Host> {
  using type = typename Host::Ty;
};
}  // namespace detail|}

let emit_profile ft (names : (string * string * string) array) =
  let n = Array.length names in
  pf ft "#ifndef KANON_RULE_PROFILE@ ";
  pf ft "#define KANON_RULE_PROFILE 1@ ";
  pf ft "#endif@ @ ";
  pf ft
    "struct KanonProfileEntry { const char* fn_name; const char* arm_name; \
     const char* group_name; };@ @ ";
  pf ft "@[<v 2>struct KanonProfile {@ ";
  pf ft "static constexpr size_t kNumArms = %d;@ " n;
  if n = 0 then (
    pf ft
      "static inline const KanonProfileEntry names[1] = { { \"\", \"\", \"\" } \
       };@ ";
    pf ft "static inline uint64_t counts[1] = {};@ ")
  else (
    pf ft "@[<v 2>static inline const KanonProfileEntry names[kNumArms] = {@ ";
    Array.iteri
      (fun i (fn_name, arm_name, group_name) ->
        pf ft "{ %S, %S, %S }%s" fn_name arm_name group_name
          (if i + 1 < n then "," else "");
        if i + 1 < n then pf ft "@ ")
      names;
    pf ft "@]@ };@ ";
    pf ft "static inline uint64_t counts[kNumArms] = {};@ ");
  pf ft
    "static void reset() { for (size_t i = 0; i < kNumArms; ++i) counts[i] = \
     0; }@ ";
  pf ft
    "static uint64_t total() { uint64_t s = 0; for (size_t i = 0; i < \
     kNumArms; ++i) s += counts[i]; return s; }@]@ };@ @ "

(* ---------------------------------------------------------------- *)
(* Primitives & Functions *)

let prim_fns (p : program) =
  List.filter
    (fun (q : prim) ->
      (not (List.mem q.pname inline_prims)) && prim_cpp_impl q = None)
    p.prims

let impl_prims (p : program) =
  List.filter
    (fun (q : prim) ->
      (not (List.mem q.pname inline_prims)) && prim_cpp_impl q <> None)
    p.prims

let check_prims (p : program) =
  if not (is_host_mode ()) then
    match (prim_fns p, !lang.cpp_prims) with
    | q :: _, None ->
        raise
          (Check.Error
             ( q.ploc,
               Fmt.str
                 "%s is a primitive/oracle: add [@cpp \"...\"] or \
                  [@@@@@@cpp_prims \"M\"] in the language declaration"
                 (plain_name q.pname) ))
    | _ -> ()

let emit_impl_prim ~qual ft (q : prim) =
  let impl = Option.get (prim_cpp_impl q) in
  let n = id (flat_name q.pname) in
  match q.pargs with
  | [] -> pf ft "%s %a %s() { return (%s); }@ " qual cpp_ty q.pret n impl
  | [ TUnit ] ->
      pf ft "%s %a %s() { return (%s)(); }@ " qual cpp_ty q.pret n impl
  | ts ->
      let ps = List.mapi (fun i t -> (Printf.sprintf "p%d" i, t)) ts in
      pf ft "%s %a %s(%a) { return (%s)(%a); }@ " qual cpp_ty q.pret n
        (list (fun ft (v, t) -> pf ft "%a %s" pp_param_ty t v))
        ps impl
        (list (fun ft (v, _) -> pf ft "%s" v))
        ps

let pp_fn_params ~body ft (ps : (string * ty) list) =
  let ps =
    List.mapi
      (fun i (x, t) ->
        let used = x <> "_" && mentions x body in
        let nm = if x = "_" then Printf.sprintf "kanon_u%d" i else id x in
        (nm, t, used))
      ps
  in
  list
    (fun ft (nm, t, used) ->
      if used then pf ft "%a %s" pp_param_ty t nm
      else pf ft "[[maybe_unused]] %a %s" pp_param_ty t nm)
    ft ps

let emit_fn_decl ~qual ctx ft (f : fn) =
  let name = cpp_fn_name ctx f.name in
  pf ft "%s %a %s(%a);@ " qual cpp_ty f.ret name
    (list (fun ft (_, t) -> pp_param_ty ft t))
    f.params

let emit_fn_def ~qual ctx ft (f : fn) =
  let name = cpp_fn_name ctx f.name in
  let prof_ctx =
    match (ctx.prof, f.spec) with
    | Some prof, Some _ -> Some (prof, f.name)
    | _ -> None
  in
  pf ft "@[<v 2>%s %a %s(%a) {@ %a@]@ }@ @ " qual cpp_ty f.ret name
    (pp_fn_params ~body:f.body)
    f.params (emit_stmt ctx prof_ctx) f.body

(* ---------------------------------------------------------------- *)
(* Top-level Program *)

let program ?(ablation = Ablation.default) ~sources ft (p : program) =
  check_prims p;
  Gen_ocaml.check_names p;
  let hdr = header_name () in
  validate_header_name hdr;
  let fns =
    if is_host_mode () then
      List.filter (fun (f : fn) -> not (is_synthetic_fn f)) p.fns
    else p.fns
  in
  let prof_info =
    if ablation.instrument_rules then Some (Ablation.assign_counters ablation p)
    else None
  in
  let reserved =
    [
      "node";
      "Term";
      "TermNode";
      "Ty";
      "TyData";
      "Kind";
      "Unit";
      "List";
      "Z";
      "Rules";
      "KanonProfile";
      "KanonProfileEntry";
      "detail";
      "kanon_z";
      "kanon_tag_le";
      "kanon_term_eq";
      "kanon_type_of";
      "kanon_sort_by_tag";
      "kanon_bad_nat";
    ]
    @ List.map (fun (q : prim) -> id (flat_name q.pname)) (impl_prims p)
    @ List.map (fun (d : decl) -> cpp_type_name d.d_name) !lang.decls
    @ List.map (fun (c : constr) -> cpp_constr_name c) !lang.constrs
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
  let fn_arities =
    List.map (fun (f : fn) -> (f.name, (List.map snd f.params, f.ret))) fns
  in
  let ctx =
    {
      prims_ext = List.map (fun q -> (q.pname, q)) (prim_fns p);
      prims_impl = List.map (fun q -> (q.pname, q)) (impl_prims p);
      fn_names;
      fn_arities;
      prof = Option.map snd prof_info;
      tmp_counter = ref 0;
    }
  in
  let use_gmp = default_use_gmp p in
  let ns = namespace_name () in
  pf ft "@[<v>// Generated by kanon from %a. Do not edit.@ "
    (list Format.pp_print_string)
    sources;
  pf ft "#pragma once@ @ ";
  emit_runtime_prelude ~use_gmp ft;
  pf ft "namespace %s {@ @ " ns;
  emit_core_helpers ft;
  Option.iter (fun (names, _) -> emit_profile ft names) prof_info;
  if is_host_mode () then (
    emit_host_types ft;
    pf ft "template <typename Host>@ ";
    pf ft "@[<v 2>struct Rules {@ ";
    pf ft "using Term = %s;@ " (term_ty_name ());
    (match !lang.cpp_ty with
    | Some t -> pf ft "using Ty = %s;@ " t
    | None -> pf ft "using Ty = typename detail::HostTy<Host>::type;@ ");
    pf ft "@ ";
    pf ft
      "static bool kanon_term_eq(const Term& a, const Term& b) {@   if \
       constexpr (requires { Host::eq(a, b); }) {@     return Host::eq(a, \
       b);@   } else {@     return a == b;@   }@ }@ @ ";
    (match !lang.cpp_type_of with
    | Some e ->
        pf ft "static Ty kanon_type_of(const Term& a) { return (%s)(a); }@ @ " e
    | None ->
        pf ft
          "static Ty kanon_type_of(const Term& a) { return Host::ty(a); }@ @ ");
    (match !lang.cpp_tag_le with
    | Some e ->
        pf ft
          "static bool kanon_tag_le(const Term& a, const Term& b) { return \
           (%s)(a, b); }@ @ "
          e
    | None ->
        pf ft
          "static bool kanon_tag_le(const Term& a, const Term& b) {@   if \
           constexpr (requires { Host::tag_le(a, b); }) {@     return \
           Host::tag_le(a, b);@   } else {@     return Host::tag(a) <= \
           Host::tag(b);@   }@ }@ @ ");
    List.iter (emit_impl_prim ~qual:"static" ft) (impl_prims p);
    if impl_prims p <> [] then pf ft "@ ";
    List.iter (emit_fn_def ~qual:"static" ctx ft) fns;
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
          let mod_name = if List.mem m reserved then m ^ "_mod" else m in
          pf ft "@[<v 2>struct %s {@ " mod_name;
          List.iter
            (fun (f : fn) ->
              let plain = id (plain_name f.name) in
              let flat = cpp_fn_name ctx f.name in
              let pnames =
                List.mapi
                  (fun i (x, t) ->
                    ((if x = "_" then Printf.sprintf "kanon_u%d" i else id x), t))
                  f.params
              in
              pf ft "static %a %s(%a) { return Rules::%s(%a); }@ " cpp_ty f.ret
                plain
                (list (fun ft (v, t) -> pf ft "%a %s" pp_param_ty t v))
                pnames flat
                (list (fun ft (v, _) -> pf ft "%s" v))
                pnames)
            !r;
          pf ft "@]@ };@ @ ")
        !mods);
    pf ft "@]@ };@ @ ")
  else (
    emit_standalone_types ft;
    List.iter (emit_impl_prim ~qual:"inline" ft) (impl_prims p);
    if impl_prims p <> [] then pf ft "@ ";
    List.iter (emit_fn_decl ~qual:"inline" ctx ft) fns;
    if fns <> [] then pf ft "@ ";
    List.iter (emit_fn_def ~qual:"inline" ctx ft) fns;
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
          let mod_name = if List.mem m reserved then m ^ "_mod" else m in
          pf ft "@[<v 2>namespace %s {@ " mod_name;
          List.iter
            (fun (f : fn) ->
              let plain = id (plain_name f.name) in
              let flat = cpp_fn_name ctx f.name in
              let pnames =
                List.mapi
                  (fun i (x, t) ->
                    ((if x = "_" then Printf.sprintf "kanon_u%d" i else id x), t))
                  f.params
              in
              pf ft "inline %a %s(%a) { return %s::%s(%a); }@ " cpp_ty f.ret
                plain
                (list (fun ft (v, t) -> pf ft "%a %s" pp_param_ty t v))
                pnames ns flat
                (list (fun ft (v, _) -> pf ft "%s" v))
                pnames)
            !r;
          pf ft "@]@ }  // namespace %s@ @ " mod_name)
        !mods));
  pf ft "}  // namespace %s@]@." ns
