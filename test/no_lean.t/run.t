`[@no_lean]` on a `fn` or a `prim`: it is checked, and generated in OCaml, but
it does not exist in the Lean files.

  $ cat > lang.knl <<'KN'
  > [@@@ocaml_prims "Prims"]
  > [@@@ocaml_rules "Rules"]
  > sort TInt
  > node Int of int : TInt
  > node Add : TInt -> TInt -> TInt
  > notation Int
  > infix "+" = Add, add
  > KN

  $ cat > rules.kn <<'KN'
  > prim p_lean : int -> int
  > prim p_hidden : int -> int [@no_lean]
  > fn lean_helper (x : int) : int = p_lean x
  > fn hidden_helper (x : int) : int [@no_lean] = p_hidden (lean_helper x) + size_hidden x
  > fn size_hidden (x : int) : int [@no_lean] =
  >   match x with
  >   | 0 -> 1
  >   | _ -> 2
  > rule add : Add (v1, v2) =
  >   | zero: 0, x -> x
  > KN

  $ kanon ocaml out lang.knl rules.kn && cat out/Generated/rules.ml | grep "hidden"
    val p_hidden : Z.t -> Z.t
    let[@inline] rules_size_hidden (x : Z.t) : Z.t =
    let[@inline] rules_hidden_helper (x : Z.t) : Z.t =
        (Z.add (Prims.p_hidden (rules_lean_helper x)) (rules_size_hidden x))
    let p_hidden = Prims.p_hidden
    let hidden_helper = Kanon_flat.rules_hidden_helper
    let size_hidden = Kanon_flat.rules_size_hidden
  $ kanon ocaml out lang.knl rules.kn && cat out/Generated/typed.ml | grep -c "hidden"
  3
  $ kanon ocaml out lang.knl rules.kn && cat out/Generated/tests.ml | grep -c "hidden"
  0
  [1]
  $ kanon lean out lang.knl rules.kn
  $ grep -rl "hidden" out/Generated/Kanon
  [1]
  $ grep "p_lean\|lean_helper" out/Generated/Kanon/Rules/Model.lean
  def Rules.lean_helper (x : Int) : Int :=
    (Kanon.Rules.p_lean x)
  attribute [kanon_body] Rules.lean_helper

A `[@no_lean]` function may call anything. A function or a rule that Lean models
may not call one, or a `[@no_lean]` primitive, even through a derived rule or in
the typing of a node.

  $ cat > bad.kn <<'KN'
  > prim p_hidden : int -> int [@no_lean]
  > fn hidden_helper (x : int) : int [@no_lean] = x
  > fn caller (x : int) : int = hidden_helper x
  > KN
  $ kanon ocaml out lang.knl bad.kn
  bad.kn:3:28: fn Bad.caller calls Bad.hidden_helper, which is [@no_lean]
  [1]

  $ cat > bad.kn <<'KN'
  > prim p_hidden : int -> int [@no_lean]
  > fn caller (x : int) : int = p_hidden x
  > KN
  $ kanon lean out lang.knl bad.kn
  bad.kn:2:28: fn Bad.caller calls Bad.p_hidden, which is [@no_lean]
  [1]

  $ cat > bad.kn <<'KN'
  > fn hidden_helper (x : int) : int [@no_lean] = x
  > rule add : Add (v1, v2) =
  >   | zero: 0, x when hidden_helper 1 = 1 -> x
  > KN
  $ kanon ocaml out lang.knl bad.kn
  bad.kn:3:20: rule Bad.add calls Bad.hidden_helper, which is [@no_lean]
  [1]

  $ cat > bad.kn <<'KN'
  > fn ok (x : int) : int [@no_lean] = x
  > fn unfold (x : int) : int [@no_lean] = ok x
  > KN
  $ kanon ocaml out lang.knl bad.kn && cat out/Generated/rules.ml | grep -c unfold
  2

  $ cat > bad.knl <<'KN'
  > [@@@ocaml_prims "Prims"]
  > sort TInt
  > node Int of int : TInt
  > node Add : TInt -> TInt -> TInt [@fold add_z]
  > node Pos of int (n) : TInt -> TInt when ok n
  > notation Int
  > infix "+" = Add, add
  > KN
  $ cat > bad.kn <<'KN'
  > fn add_z (x y : int) : int [@no_lean] = x + y
  > fn ok (x : int) : bool [@no_lean] = x > 0
  > rule add : Add (v1, v2)
  > KN
  $ kanon ocaml out bad.knl bad.kn
  bad.knl:4:32: rule Bad.add calls Bad.add_z, which is [@no_lean]
  [1]
  $ sed -i 's/ \[@fold add_z\]//' bad.knl
  $ kanon ocaml out bad.knl bad.kn
  bad.knl:5:40: the typing of Pos calls Bad.ok, which is [@no_lean]
  [1]

`extend fn` on a `[@no_lean]` function adds cases to the same function, which
are not modelled either, and may call other `[@no_lean]` functions.

  $ cat > base.kn <<'KN'
  > fn hidden_helper (x : int) : int [@no_lean] =
  >   match x with
  >   | 0 -> 1
  >   | _ -> 2
  > KN
  $ cat > ext.kn <<'KN'
  > fn other (x : int) : int [@no_lean] = x
  > extend fn Base.hidden_helper =
  >   | 3 -> other 4
  > KN
  $ kanon ocaml out lang.knl base.kn ext.kn && cat out/Generated/rules.ml | grep -c "other"
  3
  $ kanon lean out lang.knl base.kn ext.kn
  $ grep -rl "other\|hidden" out/Generated/Kanon
  [1]

Only `fn`, `prim` and abstract `type` items can be `[@no_lean]`, and unknown attributes on
`fn`, `prim` and `rule` are errors.

  $ for item in 'rule add : Add (v1, v2) [@no_lean]' 'oracle o : int -> int [@no_lean]' 'sort TFoo [@no_lean]' 'node Foo : TInt [@no_lean]' 'type foo [@no_lean] = { x : int }' 'fn f (x : int) : int [@ocaml_only] = x' 'prim q : int [@whatever]' 'rule add : Add (v1, v2) [@whatever]' 'rule add : Add (v1, v2) [@ty_only]' 'fn f (v : t) : int [@ty_only] [@no_lean] = 3'; do
  >   echo "=== $item"
  >   case "$item" in
  >   rule*|fn*|prim*|oracle*) printf '%s\n' "$item" > bad.kn; cp lang.knl bad.knl;;
  >   *) { cat lang.knl; printf '%s\n' "$item"; } > bad.knl; echo > bad.kn;;
  >   esac
  >   kanon ocaml out bad.knl bad.kn
  > done
  === rule add : Add (v1, v2) [@no_lean]
  bad.kn:1:26: a rule is proved in Lean and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === oracle o : int -> int [@no_lean]
  bad.kn:1:24: an oracle is a parameter of the Lean model and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === sort TFoo [@no_lean]
  bad.knl:8:12: a sort is part of the Lean model and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === node Foo : TInt [@no_lean]
  bad.knl:8:18: a node is part of the Lean model and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === type foo [@no_lean] = { x : int }
  bad.knl:8:11: [@no_lean] applies to abstract types
  === fn f (x : int) : int [@ocaml_only] = x
  bad.kn:1:23: unknown attribute [@ocaml_only]
  === prim q : int [@whatever]
  bad.kn:1:15: unknown attribute [@whatever]
  === rule add : Add (v1, v2) [@whatever]
  bad.kn:1:26: unknown attribute [@whatever]
  === rule add : Add (v1, v2) [@ty_only]
  bad.kn:1:26: unknown attribute [@ty_only]
  === fn f (v : t) : int [@ty_only] [@no_lean] = 3
  $ grep -c 'let\[@inline\] bad_f' out/Generated/rules.ml
  1

An abstract type marked `[@no_lean]` has no Lean type: only `[@no_lean]` items
may mention it, and it needs no `[@lean]` (which is an error).

  $ cat > hid.knl <<'KN'
  > [@@@ocaml_prims "Prims"]
  > sort TInt
  > node Int of int : TInt
  > type sexp [@ocaml "string"] [@no_lean]
  > KN
  $ cat > hid.kn <<'KN'
  > prim enc : int -> sexp [@no_lean] [@ocaml "Z.to_string"]
  > fn encode (v : t) : sexp list [@no_lean] =
  >   match v with
  >   | Int z -> [enc z]
  >   | _ -> []
  > fn lean_helper (x : int) : int = x
  > KN
  $ kanon ocaml out hid.knl hid.kn && grep "type sexp" out/Generated/types.ml
  type sexp = string
  $ kanon lean lout hid.knl hid.kn && grep -c "lean_helper" lout/Generated/Kanon/Model.lean
  2
  $ grep -rl "sexp\|encode" lout
  [1]

A function, a primitive, an oracle, a node, a sort or a type that Lean has may
not mention it, even in a local binding.

  $ for item in 'prim p : int -> sexp' 'oracle o : sexp -> bool' 'fn f (l : sexp list) : int = 0' 'fn f (x : int) : int = let y : sexp option = None in x'; do
  >   echo "=== $item"
  >   printf '%s\n' "$item" > hid.kn
  >   kanon ocaml out hid.knl hid.kn
  > done
  === prim p : int -> sexp
  hid.kn:1:5: prim Hid.p mentions the type sexp, which is [@no_lean]
  === oracle o : sexp -> bool
  hid.kn:1:7: oracle Hid.o mentions the type sexp, which is [@no_lean]
  === fn f (l : sexp list) : int = 0
  hid.kn:1:0: fn Hid.f mentions the type sexp, which is [@no_lean]
  === fn f (x : int) : int = let y : sexp option = None in x
  hid.kn:1:27: fn Hid.f mentions the type sexp, which is [@no_lean]
  [1]
  $ echo > hid.kn
  $ for item in 'node Foo of sexp' 'sort TFoo of sexp' 'type r = { s : sexp }' 'type v = A of sexp option' 'type w [@no_lean] [@lean "Unit"]'; do
  >   echo "=== $item"
  >   { cat hid.knl; printf '%s\n' "$item"; } > bad.knl
  >   kanon ocaml out bad.knl hid.kn
  > done
  === node Foo of sexp
  bad.knl:5:5: node Foo mentions the type sexp, which is [@no_lean]
  === sort TFoo of sexp
  bad.knl:5:5: sort TFoo mentions the type sexp, which is [@no_lean]
  === type r = { s : sexp }
  bad.knl:5:5: type r mentions the type sexp, which is [@no_lean]
  === type v = A of sexp option
  bad.knl:5:9: constructor A mentions the type sexp, which is [@no_lean]
  === type w [@no_lean] [@lean "Unit"]
  bad.knl:5:20: type w is [@no_lean]: it has no Lean type
  [1]

`[@@@no_lean]` in the declarations of a module makes each of its items
`[@no_lean]`, as if it were written on each: its abstract types, functions and
primitives are OCaml only, and Lean has nothing of the module.

  $ cat > enc.knl <<'KN'
  > [@@@no_lean]
  > use "hid"
  > type code [@ocaml "string"]
  > type pair = code * code
  > KN
  $ cat > enc.kn <<'KN'
  > prim enc_int : int -> code [@ocaml "Z.to_string"]
  > fn encode (v : t) : pair =
  >   match v with
  >   | Int z -> (enc_int z, enc_int (z + 1))
  >   | _ -> (enc_int 0, enc_int 0)
  > fn width (v : t) : int = 2
  > KN
  $ echo > hid.kn
  $ echo 'use "enc"' > l.knl
  $ kanon ocaml out l.knl && grep "type code\|enc_encode (v" out/Generated/*.ml
  out/Generated/rules.ml:  let enc_encode (v : t) : (code * code) =
  out/Generated/types.ml:type code = string
  $ kanon lean lout l.knl && grep -rl "code\|encode\|enc_int" lout
  [1]

Lean still may not use them, and the items that Lean models are errors in such
a module.

  $ echo 'fn f (x : int) : int = Enc.width (Int x)' > hid.kn
  $ kanon ocaml out l.knl
  ./hid.kn:1:23: fn Hid.f calls Enc.width, which is [@no_lean]
  [1]
  $ echo > hid.kn
  $ for item in 'rule r : Int (n)' 'oracle o : int -> bool' 'node Foo : TInt' 'type r = { s : int }'; do
  >   echo "=== $item"
  >   case "$item" in
  >   rule*|oracle*) printf '%s\n' "$item" > enc.kn;;
  >   *) echo > enc.kn; printf '[@@@no_lean]\nuse "hid"\n%s\n' "$item" > enc.knl;;
  >   esac
  >   kanon ocaml out l.knl
  > done
  === rule r : Int (n)
  ./enc.kn:1:5: a rule is proved in Lean and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === oracle o : int -> bool
  ./enc.kn:1:7: an oracle is a parameter of the Lean model and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === node Foo : TInt
  ./enc.knl:3:5: a node is part of the Lean model and cannot be [@no_lean]: only fn, prim and abstract type items can be
  === type r = { s : int }
  ./enc.knl:3:5: [@no_lean] applies to abstract types
  [1]
