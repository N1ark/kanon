(** Abstract syntax of Kanon, the rule language in which smart constructors are
    written, over a value language that is declared (see {!lang}). *)

type ty =
  | TInt  (** mathematical integers: [Z.t] in OCaml, [Int] in Lean *)
  | TBool
  | TUnit
  | TTerm  (** the terms of the language, [t] *)
  | TKind
      (** the kind of a term, generated from the nodes: the leaf nodes, then the
          operators by arity ([Op2 of op2 * t * t]), which Kanon names [kind]
          internally (users cannot) *)
  | TSty  (** the type of a term, [ty], generated from the sorts *)
  | TData of string
      (** the other types: those of operators of each arity ([op1], [op2], ...,
          [opn]), generated from the nodes, and those declared by the language
          (enums, records and abstract types) *)
  | TTuple of ty list
  | TOption of ty
  | TList of ty
  | TArray of ty
      (** immutable arrays, [t array]: [Iarray.t] in OCaml, [Array] in Lean *)
  | TArrow of ty * ty
      (** functions, [a -> b], which only [[@no_lean]] items have: OCaml
          functions *)

(** A doc comment where it cannot be attached: its location, and the message. *)
exception Misplaced_doc of Location.t * string

let rec pp_ty ft = function
  | TInt -> Fmt.string ft "int"
  | TBool -> Fmt.string ft "bool"
  | TUnit -> Fmt.string ft "unit"
  | TTerm -> Fmt.string ft "t"
  | TKind -> Fmt.string ft "kind"
  | TSty -> Fmt.string ft "ty"
  | TData s -> Fmt.string ft s
  | TTuple l -> Fmt.(parens (list ~sep:(any " * ") pp_ty)) ft l
  | TOption t -> Fmt.pf ft "%a option" pp_ty t
  | TList t -> Fmt.pf ft "%a list" pp_ty t
  | TArray t -> Fmt.pf ft "%a array" pp_ty t
  | TArrow (a, b) ->
      let rec codomain ft = function
        | TArrow (a, b) -> Fmt.pf ft "%a -> %a" pp_ty a codomain b
        | t -> pp_ty ft t
      in
      Fmt.pf ft "(%a -> %a)" pp_ty a codomain b

(** An argument of a constructor. [Small] integers are OCaml [int]s (widths,
    indices), as opposed to [Z.t]s; in Kanon both have type [int]. *)
type arg = Arg of ty | Small

let arg_ty = function Arg t -> t | Small -> TInt

type constr = {
  c_name : string;  (** the Kanon (and OCaml and Lean) name *)
  c_res : ty;
  c_args : arg list;
  c_doc : string option;
      (** the doc comment of a node or a sort ([(** ... *)] before [node] or
          [sort]) *)
  c_loc : Location.t;
      (** where it is declared, in the file of its module ({!Location.none} for
          the kinds that Kanon generates) *)
  c_scala : string option;
      (** [[@scala "C"]]: the Scala constructor/extractor name of a node, sort,
          or variant constructor *)
  c_scala_bool : (string * string) option;
      (** [[@scala "C" "T" "F"]]: singleton Scala objects for [true] and [false]
          of a boolean leaf node *)
  c_cpp : string option;
      (** [[@cpp "C"]]: the C++ constructor/trait name of a node, sort, or
          variant constructor *)
  c_cpp_bool : (string * string) option;
      (** [[@cpp "C" "T" "F"]]: singleton C++ trait names for [true] and [false]
          of a boolean leaf node *)
}

(** A type of the language: generated ([kind], [ty] and the types of operators),
    or declared (enums, records and abstract types). *)
type decl = {
  d_name : string;
  d_ocaml : string option;
      (** [[@ocaml]]: the OCaml type of an abstract type, or the one that a
          record or a variant re-exports *)
  d_scala : string option;
      (** [[@scala]]: the Scala type of an abstract type *)
  d_cpp : string option;  (** [[@cpp]]: the C++ type of an abstract type *)
  d_lean : string option;
      (** the Lean type, if it is not the Kanon name, CamelCased ([[@lean]]) *)
  d_eq : bool;
      (** whether [=] and [<>] are allowed at this type: not at an abstract type
          marked [[@noeq]] *)
  d_equal : string option;
      (** the OCaml function that decides [=] at an abstract type, if it is not
          [Stdlib.( = )] ([[@equal]]) *)
  d_hash : string option;
      (** the OCaml function that hashes an abstract type, if it is not
          [Hashtbl.hash] ([[@hash]]) *)
  d_pp : string option;
      (** the OCaml function that prints an abstract type ([[@pp]]) *)
  d_no_lean : bool;
      (** [[@no_lean]]: an abstract type that Lean does not have, which only
          [[@no_lean]] items mention *)
  d_fields : (string * ty) list;  (** the fields of a record type, in order *)
  d_loc : Location.t;  (** of its name *)
  d_doc : string option;  (** the doc comment before [type] *)
}

(** A subsort, [subsort TNonzero of nat : TBitVector n]: a sort of the same
    arguments as its parent, whose terms are known to satisfy a predicate that
    only Lean gives a meaning to. It has no constructor in [ty]: a typing that
    mentions it is the typing of its parent, and records the subsort. *)
type subsort = {
  ss_name : string;
  ss_args : arg list;  (** those of its parent *)
  ss_parent : string;  (** the parent sort *)
  ss_lean : string option;
      (** [[@lean "P"]]: the Lean predicate on terms, [P : Term -> Prop], that
          the terms of the subsort satisfy *)
  ss_doc : string option;
  ss_loc : Location.t;  (** of its name *)
}

(** An operator on terms, e.g. [+]: in expressions it calls its smart
    constructor [smart], with the leading arguments [pre]; in patterns it
    matches its [node], with the parameters [params] (any parameters if there
    are none); on operands that are not terms, of the types of its arguments, it
    is the function [on_value]. *)
type operator = {
  sym : string;
      (** as parsed: ["+"], ["&&"], ["urem"], ...; ["~-"] for the prefix [-] *)
  arity : int;
  node : string;
  params : Ppxlib.expression list;
  smart : string;
  pre : Ppxlib.expression list;
  on_value : string option;
  op_loc : Location.t;  (** of its symbol, in its declaration *)
  op_doc : string option;  (** the doc comment before [infix] or [prefix] *)
}

(** The operators declared with a word, which the lexer reads as operators from
    their declaration on: a word, an infix operator at the level of [*]
    ([infix "urem" = ...]), or a symbol followed by a word ([infix "<u" = ...],
    [prefix "!u" = ...]), at the level of its symbol. *)
let infix_words : (string, unit) Hashtbl.t = Hashtbl.create 8

(** The typing of an operator [C], as declared ([C (x, y) : s1 -> s2 when e]),
    before it is checked with the rules (see {!typing}). *)
type raw_typing = {
  rt_params : Ppxlib.expression list;
  rt_sorts : Ppxlib.expression list;
  rt_nary : bool;
      (** the only operand sort was [s list]: the operands are a list of terms
          of sort [s], the first of [rt_sorts] *)
  rt_subs : string option list;
      (** the subsort that each of [rt_sorts] was written as, which they have
          the parent of *)
  rt_when : Ppxlib.expression option;
  rt_loc : Location.t;
}

(** An algebraic law of an operator, declared by an attribute on its
    constructor, from which Kanon derives the first rules of the operator's rule
    function (see [Check.law_cases]). *)
type law =
  | Fold of string * string option
      (** [[@fold f lift]]: constant folding with [f], whose result [lift] (a
          function or a node) makes a term, if it is not one already *)
  | Unit of string
      (** [[@unit c]]: the literal or the constant [c] is a (right) unit *)
  | Zero of string
      (** [[@zero c]]: the literal or the constant [c] is (right) absorbing *)
  | Idem  (** [[@idem]]: [x op x = x] *)
  | Invol  (** [[@invol]]: [op (op x) = x] *)

(** The language that the rules are written in: its types, constructors and
    operators, as declared in its [.knl] file. *)
type lang = {
  decls : decl list;
  aliases : (string * ty) list;
      (** [type x = a]: the type [x] is [a], which the generated code writes *)
  constrs : constr list;
  commutative : string list;
      (** the binary operators whose operands commute, which patterns match in
          either order: in [[@cases]] functions, [[@comm]] may only swap theirs,
          and the swapped alternative is proved from the other by commutativity
      *)
  subsorts : subsort list;
  node_kinds : string list;
      (** the kind constructors of the operators of each arity, whose first
          argument is an operator, which then stands for the node:
          [Add (c, l, r)] for [Op2 (Add c, l, r)] *)
  notations : string list;
      (** [notation C]: the leaf nodes of one [int] or [bool], which the
          literals of patterns stand for ([0], [true], [#x]) *)
  sort_getters : (string * string) list;
      (** the functions that read the argument of the sort of a term, declared
          by [[@get f]] on the constructors of sorts with one argument *)
  constants : (string * (string option * Ppxlib.expression)) list;
      (** [constant c (v) = e]: the term of the literal or the named constant
          [c] ([0], [true], [ones], ...), at the sort of the term [v] if there
          is one, for the laws [[@unit c]] and [[@zero c]] *)
  constant_docs : (string * string) list;
      (** the doc comments before [constant], by constant (only of those that
          have one) *)
  ty_only : string list;
      (** the functions of a term that only read its type: [type_of], and the
          helpers marked [[@ty_only]] *)
  lean_roots : (string * string) list;
      (** [[@@@lean_root "R"]], in the declarations of a module: the root of its
          Lean files, and its namespace, by module *)
  lean_comm_proofs : (string * string) list;
      (** [[@lean_proofs "F"]] on a [[@comm]] node: the proofs of its
          commutativity import [R/Proofs/F.lean] instead of [R/Proofs.lean], by
          constructor *)
  lean_invs : (string * string) list;
      (** [[@lean_inv "P"]] on a sort or a node: the Lean predicate on the nodes
          of its module, [P : Node T -> Prop], that they satisfy, as part of
          their typing, by constructor *)
  node_pps : (string * string) list;
      (** [[@pp "F"]] on a node: the OCaml function that prints its terms, by
          constructor *)
  lean_laws : string list;
      (** [[@@@lean_laws]], in the declarations of a module: its proofs assume
          the class [Laws] of its [Prims.lean], which each language gives *)
  no_lean_modules : string list;
      (** [[@@@no_lean]], in the declarations of a module: each of its items is
          [[@no_lean]] (see [Check.mark_no_lean]) *)
  ocaml_types : string option;
      (** [[@@@ocaml_types "M"]]: the OCaml module of the types, which the rules
          open *)
  ocaml_prims : string option;
      (** [[@@@ocaml_prims "M"]]: the OCaml module of the primitives *)
  ocaml_rules : string option;
      (** [[@@@ocaml_rules "M"]]: the OCaml module of the rules, which the
          implementation of the typed interface is made of *)
  ocaml_open : string list;
      (** [[@@@ocaml_open "M"]]: OCaml modules opened at the top of the
          generated files of a language ([types.ml], [rules.ml], [typed.ml]) *)
  scala_package : string option;
      (** [[@@@scala_package "p.q"]]: the Scala package of the generated file *)
  scala_object : string option;
      (** [[@@@scala_object "M"]]: the Scala object and file name
          ([GeneratedRules] by default) *)
  scala_imports : string list;
      (** [[@@@scala_import "p.q"]]: Scala imports at the top of the generated
          file *)
  scala_prims : string option;
      (** [[@@@scala_prims "M"]]: the Scala object of the primitives *)
  scala_term : string option;
      (** [[@@@scala_term "Term"]]: an existing host Scala term type; switches
          [kanon scala] to smart-constructor mode without emitting an ADT *)
  scala_ty : string option;
      (** [[@@@scala_ty "Sort"]]: the Scala type of sorts in host-term mode *)
  scala_tag_le : string option;
      (** [[@@@scala_tag_le "e"]]: Scala [(Term, Term) => Boolean] expression
          for [tag_le] in commutative ordering *)
  scala_type_of : string option;
      (** [[@@@scala_type_of "e"]]: Scala [Term => Ty] expression for [type_of]
      *)
  scala_constrs : (string * string) list;
      (** [[@@@scala_constr "C" "S"]]: maps Kanon constructor [C] (from any
          module) to Scala constructor/extractor [S] *)
  scala_bools : (string * (string * string)) list;
      (** [[@@@scala_constr "C" "S" "T" "F"]]: singleton Scala objects for
          [true]/[false] of boolean leaf [C] *)
  scala_prim_impls : (string * string) list;
      (** [[@@@scala_prim "Mod.p" "e"]]: maps a primitive or oracle (from any
          module) to Scala expression [e] *)
  cpp_namespace : string option;
      (** [[@@@cpp_namespace "a::b"]]: the C++ namespace of the generated header
          ([kanon] by default) *)
  cpp_header : string option;
      (** [[@@@cpp_header "Name"]]: the generated C++ header name
          ([GeneratedRules] by default, writing [Name.hpp]) *)
  cpp_includes : string list;
      (** [[@@@cpp_include "<h>"]]: C++ [#include] directives at the top of the
          generated header *)
  cpp_prims : string option;
      (** [[@@@cpp_prims "M"]]: the C++ namespace/struct of the primitives *)
  cpp_term : string option;
      (** [[@@@cpp_term "HostTerm"]]: an existing host C++ term type; switches
          [kanon cpp] to host-term traits/template adapter mode *)
  cpp_ty : string option;
      (** [[@@@cpp_ty "HostSort"]]: the C++ type of sorts in host-term mode *)
  cpp_tag_le : string option;
      (** [[@@@cpp_tag_le "e"]]: C++ callable expression for [tag_le] in
          commutative ordering *)
  cpp_type_of : string option;
      (** [[@@@cpp_type_of "e"]]: C++ callable expression for [type_of] *)
  cpp_constrs : (string * string) list;
      (** [[@@@cpp_constr "C" "S"]]: maps Kanon constructor [C] (from any
          module) to C++ constructor/trait name [S] *)
  cpp_bools : (string * (string * string)) list;
      (** [[@@@cpp_constr "C" "S" "T" "F"]]: singleton C++ trait names for
          [true]/[false] of boolean leaf [C] *)
  cpp_types : (string * string) list;
      (** [[@@@cpp_type "t" "CppType"]]: maps abstract type [t] (from any
          module) to C++ type [CppType] *)
  cpp_prim_impls : (string * string) list;
      (** [[@@@cpp_prim "Mod.p" "e"]]: maps a primitive or oracle (from any
          module) to C++ expression [e] *)
  cpp_int : [ `Auto | `Gmp | `Int64 ];
      (** [[@@@cpp_int "gmp" | "int64"]]: integer representation ([mpz_class]
          via [<gmpxx.h>] or [int64_t]) *)
  hashcons : [ `Ephemeron | `Weak | `Strong | `Off ];
      (** [[@@@hashcons "ephemeron" | "weak" | "strong" | "off"]]: the
          hash-consing table used by [node] *)
  traversals : bool;
      (** [[@@@traversals]]: [ocaml] also generates the traversals of the terms
          and of the sorts (see [Gen_ocaml.traversals]) *)
  operators : operator list;
  raw_typing : (string * raw_typing) list;
  laws : (string * law * Location.t * Location.t) list;
      (** the laws of the operators, in the order of their declaration, with the
          locations of their attributes and of their arguments (of their
          attributes, if they have none) *)
}

let lang =
  ref
    {
      decls = [];
      aliases = [];
      constrs = [];
      commutative = [];
      subsorts = [];
      node_kinds = [];
      notations = [];
      sort_getters = [];
      constants = [];
      constant_docs = [];
      ty_only = [ "type_of" ];
      lean_roots = [];
      lean_comm_proofs = [];
      lean_invs = [];
      node_pps = [];
      lean_laws = [];
      no_lean_modules = [];
      ocaml_types = None;
      ocaml_prims = None;
      ocaml_rules = None;
      ocaml_open = [];
      scala_package = None;
      scala_object = None;
      scala_imports = [];
      scala_prims = None;
      scala_term = None;
      scala_ty = None;
      scala_tag_le = None;
      scala_type_of = None;
      scala_constrs = [];
      scala_bools = [];
      scala_prim_impls = [];
      cpp_namespace = None;
      cpp_header = None;
      cpp_includes = [];
      cpp_prims = None;
      cpp_term = None;
      cpp_ty = None;
      cpp_tag_le = None;
      cpp_type_of = None;
      cpp_constrs = [];
      cpp_bools = [];
      cpp_types = [];
      cpp_prim_impls = [];
      cpp_int = `Auto;
      hashcons = `Ephemeron;
      traversals = false;
      operators = [];
      raw_typing = [];
      laws = [];
    }

(** The traversals of [[@@@traversals]] that [[@no_lean]] functions may call,
    with their parameters and results: those of the generated OCaml (see
    [Gen_ocaml.traversals]). *)
let traversal_builtins =
  [
    ("map_children", ([ TArrow (TTerm, TTerm); TTerm ], TTerm));
    ("exists_child", ([ TArrow (TTerm, TBool); TTerm ], TBool));
    ("for_all_child", ([ TArrow (TTerm, TBool); TTerm ], TBool));
    ("resimplify", ([ TTerm ], TTerm));
    ("map_ty_children", ([ TArrow (TSty, TSty); TSty ], TSty));
    ("exists_ty_child", ([ TArrow (TSty, TBool); TSty ], TBool));
    ("for_all_ty_child", ([ TArrow (TSty, TBool); TSty ], TBool));
  ]

(** The names that Kanon itself provides, which no module defines and which are
    never qualified: [type_of], the functions on arrays, the oracle [tag_le],
    [mk_commut_binop] and the traversals. *)
let builtin_names =
  [
    "type_of";
    "tag_le";
    "mk_commut_binop";
    "array_length";
    "array_get";
    "array_set";
    "array_of_list";
    "array_to_list";
  ]
  @ List.map fst traversal_builtins

(** A name of a function, a primitive or a constant is [Module.name], the
    canonical form of the names that a module scopes ([Bitvec.add]); a built-in
    name has no module. *)
let split_name n =
  match String.index_opt n '.' with
  | Some i ->
      Some (String.sub n 0 i, String.sub n (i + 1) (String.length n - i - 1))
  | None -> None

(** The name without its module. *)
let plain_name n = match split_name n with Some (_, x) -> x | None -> n

(** The name of [n] where a name cannot have a dot (OCaml functions of the rules
    module, the fields of the Lean structures): [Bitvec.add] is [bitvec_add]. *)
let flat_name n =
  match split_name n with
  | Some (m, x) -> String.lowercase_ascii m ^ "_" ^ x
  | None -> n

let find_constr name = List.find_opt (fun c -> c.c_name = name) !lang.constrs
let find_subsort name = List.find_opt (fun s -> s.ss_name = name) !lang.subsorts
let find_decl name = List.find_opt (fun d -> d.d_name = name) !lang.decls

(** The name of the declaration of a type of the language. *)
let decl_name = function
  | TKind -> Some "kind"
  | TSty -> Some "ty"
  | TData s -> Some s
  | _ -> None

let decl_of_ty t =
  match Option.bind (decl_name t) find_decl with
  | Some d -> d
  | None -> Fmt.failwith "type %a is not declared by the language" pp_ty t

(** Whether the values of the type [ty] contain values of the type [target]
    ([TTerm] or [TSty]): as [target], in a list, an array, an option or a tuple,
    or in a type of the language (the fields of a record, the arguments of the
    constructors of a variant), which may be recursive. An abstract type has no
    contents that Kanon knows of. *)
let mentions target ty =
  let rec go seen ty =
    ty = target
    ||
    match ty with
    | TList t | TOption t | TArray t -> go seen t
    | TTuple l -> List.exists (go seen) l
    | TArrow (a, b) -> go seen a || go seen b
    | TData d when not (List.mem d seen) ->
        let seen = d :: seen in
        (match find_decl d with
          | Some decl -> List.exists (fun (_, t) -> go seen t) decl.d_fields
          | None -> false)
        || List.exists
             (fun c ->
               c.c_res = TData d
               && List.exists (fun a -> go seen (arg_ty a)) c.c_args)
             !lang.constrs
    | _ -> false
  in
  go [] ty

let find_operator ~arity sym =
  List.find_opt (fun o -> o.sym = sym && o.arity = arity) !lang.operators

let is_commutative name = List.mem name !lang.commutative

type unop = Neg | Not
type binop = Add | Sub | Mul | Lt | Le | Gt | Ge | Eq | Ne | And | Or

type pat = {
  p : pat_desc;
  pty : ty;
  ploc : Location.t;
  pid : int;
      (** unique to the pattern node, and shared by its copy in the swapped
          alternative of a [[@comm]] pattern *)
}

and pat_desc =
  | PAny
  | PVar of string
  | PAs of pat * string
  | POr of pat * pat
  | PComm of pat * pat  (** [p [@comm]]: [p], or [p] with operands swapped *)
  | PInt of Z.t
  | PBool of bool
  | PUnit
  | PTuple of pat list
  | PConstr of constr * pat list
      (** a constructor of kind type, matched against a term, matches its kind
      *)
  | PSome of pat
  | PNone
  | PNil
  | PCons of pat * pat
  | PRecord of (string * pat) list  (** partial records *)

(** Whether [p] matches anything: [_], or a tuple of blanks, at any depth, which
    is strictly equivalent. [x, _] and [_ as x] are not blank. *)
let rec is_catch_all (p : pat) =
  match p.p with
  | PAny -> true
  | PTuple l -> List.for_all is_catch_all l
  | _ -> false

type expr = { e : expr_desc; ety : ty; eloc : Location.t }

and expr_desc =
  | EVar of string
  | EInt of Z.t
  | EBool of bool
  | EUnit
  | EConstr of constr * expr list
  | ENode of expr * expr
      (** a raw node: its kind and its sort, which Kanon infers from the typing
          of the node *)
  | ECall of string * expr list
      (** global function or primitive, with all its arguments, or fewer in
          [[@no_lean]] code (a partial application) *)
  | EGlobal of string
      (** a global function or primitive of parameters, as a value, in
          [[@no_lean]] code *)
  | ELocalCall of string * expr list
  | EApply of expr * expr list
      (** the application of a function value, in [[@no_lean]] code *)
  | EUnop of unop * expr
  | EBinop of binop * expr * expr
  | EIf of expr * expr * expr
  | ELet of pat * expr * expr
  | ELetFun of string * (string * ty) list * expr * expr
  | EMatch of expr list * case list
  | ETuple of expr list
  | ESome of expr
  | ENone
  | ENil
  | ECons of expr * expr
  | EArray of expr list  (** [[| a; b |]] *)
  | ERecord of (string * expr) list
  | EField of expr * string
  | EAssert of expr * expr
  | EUnreachable
      (** a value that the typing of the spec rules out: [assert false] in
          OCaml, [default] in Lean *)

and case = {
  pat : pat;  (** of tuple type when there are several scrutinees *)
  guard : expr option;
  body : expr;
  rule : string option;
  cloc : Location.t;
  alt : (int * int * bool * string) list;
      (** the alternative of the source case: for each or-pattern (and [[@comm]]
          pattern, flagged) taken, its [pid], the side chosen, and a name for
          that side (see [Check.alternatives]) *)
}

type fn = {
  name : string;
  params : (string * ty) list;
  ret : ty;
  spec : expr option;
      (** for rule functions, the raw term the result must refine *)
  cases : bool;
      (** [[@cases]]: literals are bound to their values, and the rules are
          proved per alternative *)
  body : expr;
  floc : Location.t;
  fdoc : string option;  (** the doc comment before [fn] or [rule] *)
  no_lean : bool;
      (** [[@no_lean]]: a helper that is generated in OCaml but not modelled in
          Lean *)
  param_sorts : (string * string) list;
      (** the head constructor of the sort of each parameter that is annotated
          with one, [(v : TBitVector n)] *)
  ret_sort : string option;
      (** the head constructor of the sort of the result, if it is annotated
          with one: [fn f (v : t) : TBitVector n]. Such a function is typed by
          the typed interface *)
  lean_proofs : string option;
      (** [[@lean_proofs "F"]], on a rule or an extensible helper: its proofs in
          its module of root [R] import [R/Proofs/F.lean] instead of
          [R/Proofs.lean] *)
  ext_lean_proofs : (string * string option) list;
      (** the [[@lean_proofs "F"]] of each [extend] of the function, if it has
          one, with the module of the [extend] *)
  extensible : bool;
      (** [[@extensible]], on a helper: other modules may add cases to it with
          [extend fn] *)
  untyped : bool;
      (** [[@untyped]], on a rule: its operands may have different sorts *)
}

type prim = {
  pname : string;
  pargs : ty list;
  pret : ty;
  oracle : bool;
  ploc : Location.t;  (** of its name *)
  pdoc : string option;  (** the doc comment before [prim] or [oracle] *)
  pno_lean : bool;  (** [[@no_lean]]: a primitive that Lean does not define *)
  pret_sort : string option;
      (** the head constructor of the sort of the result, if it is annotated
          with one: [prim v_true : TBool]. Such a primitive is typed by the
          typed interface *)
  pocaml : string option;
      (** [[@ocaml "e"]]: the OCaml expression that implements the primitive, in
          the scope of the types, instead of the module of the primitives *)
  pscala : string option;
      (** [[@scala "e"]]: the Scala expression that implements the primitive or
          oracle *)
  pcpp : string option;
      (** [[@cpp "e"]]: the C++ expression that implements the primitive or
          oracle *)
}

(** Folds [f] over the calls of global functions and primitives in [e] (and
    their uses as values), with their locations, in the order they are met (a
    call before its arguments). *)
let rec fold_calls f acc (e : expr) =
  let go = fold_calls f in
  match e.e with
  | EVar _ | EInt _ | EBool _ | EUnit | ENone | ENil | EUnreachable -> acc
  | ECall (g, args) -> List.fold_left go (f acc g e.eloc) args
  | EGlobal g -> f acc g e.eloc
  | EConstr (_, l) | ELocalCall (_, l) | ETuple l | EArray l ->
      List.fold_left go acc l
  | EApply (a, l) -> List.fold_left go (go acc a) l
  | ENode (a, b) | EBinop (_, a, b) | ECons (a, b) | EAssert (a, b) ->
      go (go acc a) b
  | ELet (_, a, b) | ELetFun (_, _, a, b) -> go (go acc a) b
  | EUnop (_, a) | ESome a | EField (a, _) -> go acc a
  | EIf (a, b, c) -> go (go (go acc a) b) c
  | ERecord l -> List.fold_left (fun acc (_, e) -> go acc e) acc l
  | EMatch (scruts, cases) ->
      let acc = List.fold_left go acc scruts in
      List.fold_left
        (fun acc (c : case) ->
          let acc = Option.fold ~none:acc ~some:(go acc) c.guard in
          go acc c.body)
        acc cases

(** The typing of a node: its operands, then its result, have the sorts
    [t_sorts] (terms of type [ty] over [t_vars], which are existentially
    quantified, and the arguments [t_params] of the node), under the condition
    [t_when]. A typing may give only the sort of the result. *)
type typing = {
  t_constr : constr;
  t_params : string list;  (** one per argument, [_] if it is unnamed *)
  t_vars : (string * ty) list;
  t_sorts : expr list;
  t_nary : bool;
      (** the operands are a list, whose elements all have the first sort *)
  t_subs : string option list;
      (** the subsort that each of [t_sorts] was written as: the sort of that
          position is then its parent *)
  t_when : expr option;
}

type program = {
  prims : prim list;
  fns : fn list;
  typing : typing list;  (** of the operators *)
  leaf_typing : typing list;  (** of the leaves (only their result) *)
}
