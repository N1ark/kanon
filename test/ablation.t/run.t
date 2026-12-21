Compile-time rule-group filtering, representation toggles, and instrumentation.

  $ cat > lang.knl <<'EOF'
  > [@@@ocaml_prims "Prims"]
  > use builtin "bool"
  > use "ext"
  > EOF
  $ cat > ext.knl <<'EOF'
  > node Int of int : TInt
  > notation Int
  > node Plus : TInt -> TInt -> TInt [@comm]
  > node Lt : TInt -> TInt -> TBool
  > sort TInt
  > infix "+" = Plus, add
  > infix "<" = Lt, lt
  > EOF
  $ cat > ext.kn <<'EOF'
  > rule add : Plus (a, b) =
  >   | lits: Int x + Int y -> Int (x + y)
  >   | zero: x + 0 -> x
  >   | assoc: (x + Int c1) + Int c2 -> x + Int (c1 + c2)
  > 
  > rule lt : Lt (a, b) =
  >   | same: x < x -> Bool.v_false
  > 
  > extend rule Bool.not_ before or_ =
  >   | lt: a < b -> b < a
  > EOF

Strict coverage check rejects unmapped arms.

  $ cat > bad.map <<'EOF'
  > @comm = R3
  > Bool.* = R2
  > Ext.add.lits = R1
  > EOF
  $ kanon ocaml --group-map=bad.map out lang.knl
  ./ext.kn:3:10: unmapped rule arm Ext.add.zero
  [1]

Complete map covers all arms, including extended rules and explicit defaults.

  $ cat > full.map <<'EOF'
  > @comm = R3
  > Bool.eq_untyped.* = CORE
  > Bool.and_.* = R2
  > Bool.or_.* = R2
  > Bool.not_.true_ = R1
  > Bool.not_.false_ = R1
  > Bool.not_.not = R2
  > Bool.not_.or_ = R8
  > Bool.not_.and_ = R8
  > Bool.not_.ite = R8
  > Bool.not_.distinct = R3
  > Bool.not_.lt = R3
  > Bool.ite.* = R2
  > Bool.eq.* = R2
  > Bool.distinct.small = R2
  > Bool.distinct.distinct = R8
  > Bool.distinct.not_distinct = R8
  > Bool.distinct.default = R3
  > Ext.add.lits = R1
  > Ext.add.zero = R2
  > Ext.add.assoc = R4
  > Ext.lt.same = R2
  > EOF

  $ kanon ocaml --group-map=full.map out-full lang.knl

Disabling the anchor of [extend rule ... before or_] (R8) works cleanly because
filtering runs after extension splicing.

  $ kanon ocaml --group-map=full.map --disable-group=R8 out-no-r8 lang.knl

Disabling R3 disables @comm (drops mk_commut_binop) and replaces explicit
Bool.distinct.default with raw unsorted Distinct l.

  $ kanon ocaml --group-map=full.map --disable-group=R3 out-no-r3 lang.knl
  $ grep -c 'mk_commut_binop' out-no-r3/Generated/rules.ml
  0
  [1]
  $ grep -A 10 'let bool_distinct ' out-no-r3/Generated/rules.ml
    let bool_distinct (l : (t list)) : t =
        (match l with
        | _ when ((bool_at_most_one l)) -> bool_v_true
        | _
          when ((((Stdlib.Option.equal Stdlib.Bool.equal) (bool_distinct_check l) (Some true)))) ->
          bool_v_true
        | _
          when ((((Stdlib.Option.equal Stdlib.Bool.equal) (bool_distinct_check l) (Some false)))) ->
          bool_v_false
        | _ -> (node (OpN (Distinct, l)) TBool)
        )

Disabling R1 while R4/R6 is enabled now succeeds automatically by inserting
not-literal guards on arms whose RHS calls disabled constant-folding rules on
literals (preventing infinite ping-pong recursion).

  $ kanon ocaml --group-map=full.map --disable-group=R1 out-no-r1 lang.knl

Disabling a specialized literal arm (like Int 0 + Int y) while the general
literal-folding arm (Int x + Int y) remains enabled must NOT mark the rule as a
lost constant fold.

  $ cat > spec_ext.kn <<'EOF'
  > rule add : Plus (a, b) =
  >   | zero_l: Int 0 + Int y -> Int y
  >   | lits: Int x + Int y -> Int (x + y)
  >   | assoc: (x + (Int _ as c1)) + (Int _ as c2) -> x + (c1 + c2)
  > 
  > rule lt : Lt (a, b) =
  >   | same: x < x -> Bool.v_false
  > EOF
  $ cat > spec_lang.knl <<'EOF'
  > [@@@ocaml_prims "Prims"]
  > use builtin "bool"
  > use "ext"
  > EOF
  $ mv ext.kn ext.kn.orig && cp spec_ext.kn ext.kn
  $ cat > spec.map <<'EOF'
  > @comm = R3
  > Bool.eq_untyped.* = CORE
  > Bool.* = R2
  > Ext.add.zero_l = R2
  > Ext.add.lits = R1
  > Ext.add.assoc = R4
  > Ext.lt.same = R2
  > EOF
  $ kanon ocaml --group-map=spec.map --disable-group=R2 out-no-r2 lang.knl
  $ grep -c 'kanon__ab_' out-no-r2/Generated/rules.ml
  0
  [1]
  $ mv ext.kn.orig ext.kn

Disabling CORE or mixing --disable-group and --only-group is rejected.

  $ kanon ocaml --group-map=full.map --disable-group=CORE out-bad lang.knl
  kanon: group CORE cannot be disabled
  [1]
  $ kanon ocaml --group-map=full.map --disable-group=R2 --only-group=R1 out-bad lang.knl
  kanon: --disable-group and --only-group are mutually exclusive
  [1]

--no-rules alone disables @comm too and produces pure raw constructors (except
CORE Bool.eq_untyped) with no mk_commut_binop.

  $ kanon ocaml --no-rules out-raw lang.knl
  $ grep -c 'mk_commut_binop' out-raw/Generated/rules.ml
  0
  [1]
  $ grep -A 5 'let ext_add ' out-raw/Generated/rules.ml
    let ext_add (a : t) (b : t) : t =
        (assert ((match a.ty, b.ty with
                 | ((TInt), (TInt)) -> true
                 | _ -> false
                 ) [@warning "-11"]);
        (node (Op2 (Plus, a, b)) TInt))
  $ grep -A 4 'let bool_eq_untyped ' out-raw/Generated/rules.ml
    let bool_eq_untyped (v1 : t) (v2 : t) : t =
        (match v1, v2 with
        | _ when ((not ((equal_ty v1.ty v2.ty)))) -> bool_v_false
        | _ -> (bool_eq v1 v2)
        )

--hashcons=off emits structural equal_t/compare_t without a hashcons table.

  $ kanon ocaml --hashcons=off out-hc-off lang.knl
  $ grep -c 'Ephemeron' out-hc-off/Generated/types.ml
  0
  [1]
  $ grep -c 'and compare_kind' out-hc-off/Generated/types.ml
  1
  $ grep -c 'compare_t ' out-hc-off/Generated/rules.ml
  1

--instrument-rules emits Kanon_profile with group tags from --group-map.

  $ kanon ocaml --group-map=full.map --instrument-rules out-inst lang.knl
  $ grep -c 'module Kanon_profile = struct' out-inst/Generated/rules.ml
  1
  $ grep '"Ext.add"' out-inst/Generated/rules.ml
      ("Ext.add", "lits", "R1");
      ("Ext.add", "zero", "R2");
      ("Ext.add", "assoc", "R4");
      ("Ext.add", "default", "DEFAULT");
