(** The typed interface of the smart constructors of a language (the file
    [typed.ml] of [kanon ocaml]). A term [ 'a t ] has a phantom parameter, a
    polymorphic variant (a tag) that says what is known of the term:
    [module type S] has [[< tag ] t] operands and [[> tag ] t] results. The tag
    of a term is that of its sort, which Kanon generates (see {!tag_types}): the
    tag of a subsort is a refinement of the tag of its parent. [S] is organised
    like the language, one module per Kanon module (per file). [Derived] is the
    implementation of [S]: the rules, whose types are those of [S] but for the
    phantom parameter, which [S] hides. The leaf nodes have the constructors of
    the rules, [mk_foo], typed by their typing. [S] also has the equality, order
    and hash of terms, their sorts, the traversals, and the functions and
    primitives whose result has no term. The refinements are trusted: nothing
    proves them. *)

open Syntax

let pf = Format.fprintf
let list = Gen_ocaml.list

(** Whether the interface is printed standalone (see {!signature}): an abstract
    type is then its [[@ocaml]] type, as no module of types is in scope. *)
let standalone = ref false

(** The tag of a term (or of a sort): the tag type of its sort or of its
    subsort, a sort variable, or none that Kanon knows, for which any term does.
*)
type tag = Tag of string | Var of string | Unknown

(** The name of the tag type of the sort or subsort [c]: its name in lowercase.
*)
let tag_name c = String.lowercase_ascii c

(** The tag of the sort [s] of a typing, written as the subsort [sub]: the tag
    of the subsort, else that of its head constructor, or a sort variable of
    [vars]. *)
let tag_of_sort vars (s : expr) sub =
  match (sub, s.e) with
  | Some ss, _ -> Tag (tag_name ss)
  | None, EVar x when List.mem_assoc x vars -> Var x
  | None, EConstr (c, _) -> Tag (tag_name c.c_name)
  | None, _ -> Unknown

(** The type of a term with the tag [tag]: [[< Tag.tag ] t] for an operand, and
    [[> Tag.tag ] t] for a result, over the type [t] ([ty] for a sort). *)
let term ~operand ~t ft = function
  | Tag s ->
      pf ft "[%s Tag.%s ] %s" (if operand then "<" else ">") (Gen_ocaml.id s) t
  | Var x ->
      pf ft "'%s%s %s"
        (if String.ends_with ~suffix:"'" x then " " else "")
        (Gen_ocaml.id x) t
  | Unknown -> pf ft "_ %s" t

(** Whether the declared type [d] is a record or a variant, which [S] declares
    (see {!signature_s}), and not an abstract type. *)
let is_data (d : decl) =
  (not (Check.generated_type d.d_name))
  && (d.d_fields <> []
     || List.exists
          (fun (c : constr) -> decl_name c.c_res = Some d.d_name)
          !lang.constrs)

(** The OCaml type of a value that is not a term, in the signature, where a term
    nested in it has any tag, or is [raw] in a result ([raw]) and in a function
    type, whose terms have no tag that Kanon knows. An abstract type is its
    [[@ocaml]] type when the interface is standalone; a record or a variant is
    the type of [S]. *)
let rec value_ty ?(raw = false) ft = function
  | TTerm -> pf ft (if raw then "raw" else "_ t")
  | TSty -> pf ft "raw_ty"
  | TTuple l -> pf ft "(%a)" (list ~sep:" * " (value_ty ~raw)) l
  | TOption t -> pf ft "(%a option)" (value_ty ~raw) t
  | TList t -> pf ft "(%a list)" (value_ty ~raw) t
  | TArray t -> pf ft "(%a Iarray.t)" (value_ty ~raw) t
  | TArrow (a, b) ->
      let rec codomain ft = function
        | TArrow (a, b) -> pf ft "%a -> %a" (value_ty ~raw:true) a codomain b
        | t -> value_ty ~raw:true ft t
      in
      pf ft "(%a -> %a)" (value_ty ~raw:true) a codomain b
  | (TKind | TData _) as t when !standalone -> (
      let d = decl_of_ty t in
      match d.d_ocaml with
      | _ when is_data d -> pf ft "%s" (Gen_ocaml.id d.d_name)
      | Some o -> pf ft "%s" o
      | None ->
          raise
            (Check.Error
               ( d.d_loc,
                 Fmt.str "the type %s has no OCaml name: [@ocaml \"M.t\"]"
                   d.d_name )))
  | t -> Gen_ocaml.ocaml_ty ft t

(** The OCaml type of a parameter, a term or a sort of any tag, or a value. *)
let param_ty ft = function
  | TTerm -> pf ft "_ t"
  | TSty -> pf ft "_ ty"
  | t -> value_ty ft t

(** The tags of the operands and of the result of the node [c], from its typing,
    if it has one. A node has [Some n] operands, [None] when it is n-ary, with
    one tag for all. *)
let node_tags (typing : typing option) =
  match typing with
  | None -> ([], Unknown)
  | Some t ->
      let tags = List.map2 (tag_of_sort t.t_vars) t.t_sorts t.t_subs in
      let ops = List.filteri (fun i _ -> i < List.length tags - 1) tags in
      (ops, List.nth tags (List.length tags - 1))

(** The argument of a constructor of the types, as the destructors return it: a
    [nat] is an [int]. *)
let arg_ty ft = function Small -> pf ft "int" | Arg t -> value_ty ft t

(** An item of the interface: [val name : sig_]. *)
type item = {
  name : string;
  doc : string option;
  sig_ : Format.formatter -> unit;
}

let arrow args res ft =
  Format.pp_print_list
    ~pp_sep:(fun ft () -> pf ft " ->@ ")
    (fun ft pp -> pp ft)
    ft (args @ [ res ])

(** The item of the sort [c], which makes the sorts of its terms: its arguments
    are those of its constructor, or sorts of any tag. *)
let sort_item (c : constr) =
  let args =
    List.map
      (fun a ft -> match a with Arg TSty -> pf ft "_ ty" | a -> arg_ty ft a)
      c.c_args
  in
  {
    name = Gen_ocaml.sort_val_name c;
    doc = c.c_doc;
    sig_ =
      arrow args (fun ft ->
          term ~operand:false ~t:"ty" ft (Tag (tag_name c.c_name)));
  }

(** The item of the constructor of the leaf [c] (see {!Gen_ocaml.leaf_ctor}):
    its arguments, then, if it takes its sort, a sort whose tag is that of the
    result, else the result with the tag of its typing. *)
let leaf_item (c : constr) typing =
  let args = List.map (fun a ft -> arg_ty ft a) c.c_args in
  let _, res = node_tags typing in
  let args, res =
    if not (Check.leaf_takes_sort c) then (args, res)
    else
      let sort ft =
        match res with
        | Tag s -> pf ft "([< Tag.%s ] as 'a) ty" (Gen_ocaml.id s)
        | Var _ | Unknown -> pf ft "'a ty"
      in
      (args @ [ sort ], Var "a")
  in
  {
    name = Gen_ocaml.leaf_ctor_name c;
    doc = c.c_doc;
    sig_ = arrow args (fun ft -> term ~operand:false ~t:"t" ft res);
  }

(** The item of a smart constructor: its parameters, in the order of the rule
    function [name], which are values with their types, or operands, terms
    ([`One]) or the list of an n-ary node ([`List]), whose tags are [ops]. *)
let smart ~doc ~name
    (args :
      [ `Param of Format.formatter -> unit | `Operand of [ `One | `List ] ] list)
    (ops, res) =
  let ops_tags = ref ops in
  let next () =
    match !ops_tags with
    | t :: rest ->
        ops_tags := rest;
        t
    | [] -> Unknown
  in
  let nary = List.exists (fun a -> a = `Operand `List) args in
  let args =
    List.map
      (function
        | `Param p -> p
        | `Operand o -> (
            let tag =
              if nary then match ops with t :: _ -> t | [] -> Unknown
              else next ()
            in
            fun ft ->
              match o with
              | `One -> term ~operand:true ~t:"t" ft tag
              | `List -> pf ft "%a list" (term ~operand:true ~t:"t") tag))
      args
  in
  {
    name = plain_name name;
    doc;
    sig_ = arrow args (fun ft -> term ~operand:false ~t:"t" ft res);
  }

(** The item of a function whose result is annotated with a sort,
    [fn f (a : S n) (x : int) : T m]: its parameters in order, the terms with
    the tag of their sort if they have one, else any, and the result with the
    tag of its sort. *)
let typed_fn (f : fn) (res : string) =
  let param (x, t) ft =
    match (t, List.assoc_opt x f.param_sorts) with
    | TTerm, Some c -> term ~operand:true ~t:"t" ft (Tag (tag_name c))
    | _ -> value_ty ft t
  in
  {
    name = plain_name f.name;
    doc = f.fdoc;
    sig_ =
      arrow (List.map param f.params) (fun ft ->
          term ~operand:false ~t:"t" ft (Tag (tag_name res)));
  }

(** The item of a function or a primitive that is not a smart constructor, of
    parameters [params]: a result annotated with the sort [res] has its tag, and
    a value is its type. A term or a sort parameter has any tag. *)
let value_fn ~name ~doc params ret res =
  {
    name = plain_name name;
    doc;
    sig_ =
      arrow
        (List.map (fun t ft -> param_ty ft t) params)
        (fun ft ->
          match res with
          | Some c -> term ~operand:false ~t:"t" ft (Tag (tag_name c))
          | None -> value_ty ~raw:true ft ret);
  }

(** The tag types of the sorts, in the module [Tag]: one for each subsort, the
    variant of its name, and one for each sort, the variant of its name and the
    tag types of its subsorts, which come first. Two sorts whose names differ by
    their case have the same tag type: an error. *)
let tag_types () =
  let sorts = List.filter (fun (c : constr) -> c.c_res = TSty) !lang.constrs in
  let names =
    List.map (fun (c : constr) -> c.c_name) sorts
    @ List.map (fun (s : subsort) -> s.ss_name) !lang.subsorts
  in
  let rec check = function
    | [] -> ()
    | n :: rest -> (
        match List.find_opt (fun m -> tag_name m = tag_name n) rest with
        | Some m ->
            raise
              (Check.Error
                 ( Location.none,
                   Fmt.str "%s and %s have the same tag type, %s" n m
                     (tag_name n) ))
        | None -> check rest)
  in
  check names;
  List.concat_map
    (fun (c : constr) ->
      let subs =
        List.filter (fun (s : subsort) -> s.ss_parent = c.c_name) !lang.subsorts
      in
      List.map
        (fun (s : subsort) -> (tag_name s.ss_name, [ Fmt.str "`%s" s.ss_name ]))
        subs
      @ [
          ( tag_name c.c_name,
            Fmt.str "`%s" c.c_name
            :: List.map (fun s -> Gen_ocaml.id (tag_name s.ss_name)) subs );
        ])
    sorts

(** The destructors of the node or sort [c]: the arguments of the terms that [c]
    builds (see {!Gen_ocaml.destructor}), where its operands have the tags of
    its typing, and the test. *)
let destructor_items (c : constr) typing =
  let suffix = Gen_ocaml.destructor_suffix c in
  let ty = if c.c_res = TSty then "ty" else "t" in
  let params = List.map (fun a ft -> arg_ty ft a) c.c_args in
  let operands =
    match (c.c_res, typing) with
    | TSty, _ | _, None -> []
    | _, Some (t : typing) ->
        let ops, _ = node_tags typing in
        let n = List.length t.t_sorts - 1 in
        if t.t_nary then
          [
            (fun ft ->
              pf ft "%a list" (term ~operand:false ~t:"t") (List.hd ops));
          ]
        else
          List.init n (fun i ft ->
              term ~operand:false ~t:"t" ft (List.nth ops i))
  in
  let tuple =
    match params @ operands with
    | [] -> fun ft -> pf ft "unit"
    | [ x ] -> x
    | l ->
        fun ft ->
          pf ft "(%a)"
            (Format.pp_print_list
               ~pp_sep:(fun ft () -> pf ft " * ")
               (fun ft pp -> pp ft))
            l
  in
  let input ft = pf ft "_ %s" ty in
  [
    {
      name = "as_" ^ suffix;
      doc = None;
      sig_ = arrow [ input ] (fun ft -> pf ft "%t option" tuple);
    };
    {
      name = "is_" ^ suffix;
      doc = None;
      sig_ = arrow [ input ] (fun ft -> pf ft "bool");
    };
  ]

(** The OCaml name of the Kanon module of the file of [loc], which is not the
    name of a module of the generated interface. *)
let module_of = Gen_ocaml.module_of ~reserved:[ "Tag"; "S"; "Derived" ]

(** The items of the typed interface, by Kanon module, in order: for each
    module, its sorts, the constructors of its leaves, its primitives, its smart
    constructors, its other functions, and its destructors. A primitive or a
    function that is not a smart constructor is in the interface if its result
    is annotated with a sort, or has no term. *)
let modules (p : program) =
  let node_typing (c : constr) = List.assoc_opt c.c_name !Check.node_typings in
  let mods : (string * item list ref) list ref = ref [] in
  let add ?loc:_ m it =
    match List.assoc_opt m !mods with
    | Some l -> l := !l @ [ it ]
    | None -> mods := !mods @ [ (m, ref [ it ]) ]
  in
  List.iter
    (fun (c : constr) ->
      if c.c_res = TSty then add ~loc:c.c_loc (module_of c.c_loc) (sort_item c))
    !lang.constrs;
  List.iter
    (fun (c : constr) ->
      add ~loc:c.c_loc (module_of c.c_loc) (leaf_item c (node_typing c)))
    (Check.leaves ());
  List.iter
    (fun (q : prim) ->
      match split_name q.pname with
      | Some (m, _) ->
          add m (value_fn ~name:q.pname ~doc:q.pdoc q.pargs q.pret q.pret_sort)
      | _ -> ())
    p.prims;
  List.iter
    (fun (f : fn) ->
      if f.spec <> None then
        let head = Check.spec_head f in
        let is_operand (_, t) = t = TTerm || t = TList TTerm in
        let operand_params = List.filter is_operand f.params in
        let ops, res =
          match head with
          | None -> (List.map (fun _ -> Unknown) operand_params, Unknown)
          | Some (c, _, operands) ->
              let ops, res = node_tags (node_typing c) in
              (* the operands of an [@untyped] rule may have different sorts *)
              let ops = if f.untyped then [] else ops in
              let op i = Option.value (List.nth_opt ops i) ~default:Unknown in
              let op i =
                (* the operands of an n-ary node have one tag *)
                match node_typing c with
                | Some t when t.t_nary -> op 0
                | _ -> op i
              in
              ( List.map
                  (fun (x, _) ->
                    match Check.index_of_var x operands with
                    | Some i -> op i
                    | None -> Unknown)
                  operand_params,
                res )
        in
        (* the parameters have the types that the rule function declares *)
        let args =
          List.map
            (fun (_, t) ->
              if t = TTerm then `Operand `One
              else if t = TList TTerm then `Operand `List
              else `Param (fun ft -> value_ty ft t))
            f.params
        in
        let doc =
          (* the doc of the node, if the rule is its smart constructor *)
          match (f.fdoc, head) with
          | None, Some (c, pargs, operands)
            when List.map (fun (a : expr) -> a.e) (pargs @ operands)
                 = List.map (fun (x, _) -> EVar x) f.params ->
              c.c_doc
          | doc, _ -> doc
        in
        add ~loc:f.floc (module_of f.floc)
          (smart ~doc ~name:f.name args (ops, res)))
    p.fns;
  List.iter
    (fun (f : fn) ->
      match (f.spec, f.ret_sort, split_name f.name) with
      | None, Some res, _ -> add ~loc:f.floc (module_of f.floc) (typed_fn f res)
      | None, None, Some (m, _) ->
          add m
            (value_fn ~name:f.name ~doc:f.fdoc (List.map snd f.params) f.ret
               None)
      | _ -> ())
    p.fns;
  List.iter
    (fun (c : constr) ->
      List.iter (add (module_of c.c_loc)) (destructor_items c (node_typing c)))
    (Gen_ocaml.destructed ());
  List.map (fun (m, l) -> (m, !l)) !mods

(** Prints [items], one per line, with a blank line around those that are
    documented (a comment between two items would be ambiguous). *)
let print_items ft ~(print : Format.formatter -> item -> unit) items =
  let prev_doc = ref false in
  List.iteri
    (fun i it ->
      pf ft "@ ";
      if i > 0 && (it.doc <> None || !prev_doc) then pf ft "@ ";
      prev_doc := it.doc <> None;
      print ft it)
    items

let print_sig ft it =
  pf ft "%a@[<hov 2>val %s :@ %t@]" Gen_ocaml.doc it.doc (Gen_ocaml.id it.name)
    it.sig_

(** The traversals of the rules ([[@@@traversals]]), on terms and sorts without
    tags. *)
let traversals =
  [
    ("map_children", "(raw -> raw) -> raw -> raw");
    ("iter_children", "(raw -> unit) -> raw -> unit");
    ("exists_child", "(raw -> bool) -> raw -> bool");
    ("for_all_child", "(raw -> bool) -> raw -> bool");
    ("fold_map_children", "('a -> raw -> raw * 'a) -> 'a -> raw -> raw * 'a");
    ("resimplify", "raw -> raw");
    ("map_ty_children", "(raw_ty -> raw_ty) -> raw_ty -> raw_ty");
    ("iter_ty_children", "(raw_ty -> unit) -> raw_ty -> unit");
    ("exists_ty_child", "(raw_ty -> bool) -> raw_ty -> bool");
    ("for_all_ty_child", "(raw_ty -> bool) -> raw_ty -> bool");
  ]

(** The tag types of the sorts, [module Tag] (see {!tag_types}). *)
let tag_module ft =
  let tags = tag_types () in
  pf ft
    "(** The tags of the terms, one polymorphic variant type per sort and per \
     subsort, with the sort in lowercase as its name. A sort that has subsorts \
     has their variants too, which a term of the sort may be. The types may be \
     joined, in a group of tags of the user: [type scalar = [ Tag.tbitvec | \
     Tag.tfloat ]]. *)@ ";
  pf ft "@[<v 2>module Tag = struct";
  List.iter
    (fun (n, variants) ->
      pf ft "@ type %s = [ %s ]" (Gen_ocaml.id n) (String.concat " | " variants))
    tags;
  pf ft "@]@ end@ @ "

(** The signature [S], of the items [mods]: standalone, its types are abstract,
    else they are those of the types of the language. *)
let signature_s ft mods =
  let mod_doc m =
    Fmt.str "The Kanon module %s." (String.uncapitalize_ascii m)
  in
  pf ft "%a@ " Gen_ocaml.ocaml_doc
    "The typed interface of the language, organised like it: a module per \
     Kanon module (per file). A term of type [_ t] has a phantom parameter, \
     one of the tags of [Tag], that says what Kanon knows of the term, and the \
     smart constructors check it at compile time. The tag is not data: a term \
     is the same value as its untyped term, [raw].";
  pf ft "@[<v 2>module type S = sig";
  if !standalone then
    pf ft "@ %a@ type raw@ type raw_ty@ " Gen_ocaml.ocaml_doc
      "The terms and sorts of the language, without tag."
  else
    pf ft "@ %a@ type raw = t@ type raw_ty = ty@ " Gen_ocaml.ocaml_doc
      "The terms and sorts of the types of the language, without tag.";
  pf ft "@ %a@ type +'a t@ @ %a@ type +'a ty@ " Gen_ocaml.ocaml_doc
    "A term, whose phantom parameter is its tag." Gen_ocaml.ocaml_doc
    "A sort of terms of the tag [ 'a ].";
  let data = List.filter is_data !lang.decls in
  if data <> [] then (
    pf ft "@ %a" Gen_ocaml.ocaml_doc
      (if !standalone then "The records and variants of the language."
       else "The records and variants of the types of the language.");
    List.iter
      (fun (d : decl) ->
        let n = Gen_ocaml.id d.d_name in
        if !standalone then pf ft "@ type %s" n
        else pf ft "@ type nonrec %s = %s" n n)
      data;
    pf ft "@ ");
  let vals =
    [
      ("Forgets the tag of a term: the same value.", "untyped", "'a t -> raw");
      ("Trusts the tag of a term: unchecked.", "type_", "raw -> 'a t");
      ("Changes the tag of a term: unchecked.", "cast", "'a t -> 'b t");
      ("Forgets the tag of a sort.", "untype_type", "'a ty -> raw_ty");
      ("Trusts the tag of a sort: unchecked.", "type_type", "raw_ty -> 'a ty");
      ("The sort of a term.", "type_of", "'a t -> 'a ty");
      ( "The equality of terms, which are hash-consed: that of their tags.",
        "equal",
        "'a t -> 'b t -> bool" );
      ( "The order of the hash-consing tags of terms.",
        "compare",
        "'a t -> 'b t -> int" );
      ("The hash of a term: its hash-consing tag.", "hash", "'a t -> int");
      ( "Prints a term, as the printer of the types does.",
        "pp",
        "Stdlib.Format.formatter -> 'a t -> unit" );
      ("Prints a sort.", "pp_ty", "Stdlib.Format.formatter -> 'a ty -> unit");
    ]
  in
  List.iteri
    (fun i (doc, name, ty) ->
      if i > 0 then pf ft "@ ";
      pf ft "@ %a@ val %s : %s" Gen_ocaml.ocaml_doc doc name ty)
    vals;
  if !lang.traversals then (
    pf ft "@ @ %a" Gen_ocaml.ocaml_doc
      "The traversals of the terms and of the sorts, as in the rules.";
    List.iter (fun (n, ty) -> pf ft "@ val %s : %s" n ty) traversals);
  List.iter
    (fun (m, items) ->
      pf ft "@ @ %a@ @[<v 2>module %s : sig" Gen_ocaml.ocaml_doc (mod_doc m) m;
      print_items ft ~print:print_sig items;
      pf ft "@]@ end")
    mods;
  pf ft "@]@ end@ @ "

(** The module [Derived], the implementation of [S]. *)
let derived ft =
  pf ft "%a@ " Gen_ocaml.ocaml_doc
    "The implementation of [S]: the rules, with the types of [S] visible, \
     [type 'a t = raw]. [S] hides it, since a visible equality would make \
     every tag the same type.";
  pf ft "@[<v 2>module Derived = struct";
  pf ft "@ include %s@ " (Option.get !lang.ocaml_rules);
  pf ft "@ type raw = t@ type raw_ty = ty@ type nonrec 'a t = raw@ ";
  pf ft "type nonrec 'a ty = raw_ty@ ";
  List.iter
    (fun (d : decl) ->
      if is_data d then
        let n = Gen_ocaml.id d.d_name in
        pf ft "type nonrec %s = %s@ " n n)
    !lang.decls;
  pf ft "@ ";
  pf ft "let[@inline] untyped (x : 'a t) : raw = x@ ";
  pf ft "let[@inline] type_ (x : raw) : 'a t = x@ ";
  pf ft "let[@inline] cast (x : 'a t) : 'b t = x@ ";
  pf ft "let[@inline] untype_type (x : 'a ty) : raw_ty = x@ ";
  pf ft "let[@inline] type_type (x : raw_ty) : 'a ty = x@ ";
  pf ft "let[@inline] type_of (x : raw) : raw_ty = x.ty@ ";
  pf ft "let equal = equal_t@ let compare = compare_t@ let hash = hash_t@ ";
  pf ft "let pp = pp@ let pp_ty = pp_ty";
  pf ft "@]@ end@ @ ";
  pf ft "%a@ module _ : S = Derived" Gen_ocaml.ocaml_doc
    "Checks that the rules satisfy [S], whatever their tags."

let header ~sources ft =
  pf ft "@[<v>(* Generated by kanon from %a. Do not edit. *)@ @ "
    (list Format.pp_print_string)
    sources;
  pf ft "[@@@@@@warning \"-a\"]@ @ "

(** [typed.ml]: the tags, the signature [S] over the types of the language, and
    its implementation [Derived]. *)
let program ~sources ft (p : program) =
  ignore (Gen_ocaml.module_entries ~reserved:[ "Tag"; "S"; "Derived" ] p);
  if !lang.ocaml_rules = None then
    raise
      (Check.Error
         ( Location.none,
           "ocaml-typed: [@@@ocaml_rules \"M\"], in the declaration of the \
            language, names the OCaml module of the rules (the output of kanon \
            ocaml), which the implementation is made of" ));
  let mods = modules p in
  header ~sources ft;
  List.iter (pf ft "open %s@ @ ") !lang.ocaml_open;
  Option.iter (pf ft "open %s@ @ ") !lang.ocaml_types;
  tag_module ft;
  signature_s ft mods;
  derived ft;
  pf ft "@]@."

(** [sig.ml]: the tags, and the signature [S] standalone, which names no module
    of a language. Its types are abstract, and abstract types are their
    [[@ocaml]] types, so that the [S] of every language that has the modules of
    [p] (and maybe more) satisfies it. *)
let signature ~sources ft (p : program) =
  standalone := true;
  Fun.protect
    ~finally:(fun () -> standalone := false)
    (fun () ->
      ignore (Gen_ocaml.module_entries ~reserved:[ "Tag"; "S" ] p);
      let mods = modules p in
      header ~sources ft;
      tag_module ft;
      signature_s ft mods;
      pf ft "@]@.")
