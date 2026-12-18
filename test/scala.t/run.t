Scala 2.13 backend: standalone ADT mode, host-term smart-constructor mode,
--check, laws ([@comm], [@unit], [@absorb], [@idem], [@invol], [@fold]),
oracles, and ablation flags (--group-map, --disable-group, --only-group,
--no-rules, --no-comm-order, --instrument-rules).

1. Standalone mode: sorts, nodes, laws, BigInt/bool literals, fn helpers, oracle.

  $ cat > standalone.knl <<'EOF'
  > [@@@scala_package "demo.standalone"]
  > 
  > node Int of int : TInt
  > node Bool of bool : TBool
  > node Plus : TInt -> TInt -> TInt [@comm] [@unit 0] [@fold z_add]
  > node Times : TInt -> TInt -> TInt [@comm] [@unit 1] [@absorb 0] [@fold z_mul]
  > node And : TBool -> TBool -> TBool [@comm] [@idem]
  > node Not : TBool -> TBool [@invol]
  > node Lt : TInt -> TInt -> TBool
  > 
  > sort TInt
  > sort TBool
  > 
  > notation Int
  > notation Bool
  > 
  > infix "+" = Plus, add
  > infix "*" = Times, mul
  > infix "&&" = And, and_
  > infix "<" = Lt, lt
  > prefix "not" = Not, not_
  > EOF
  $ cat > standalone.kn <<'EOF'
  > oracle allow_opt : unit -> bool [@scala "() => true"]
  > oracle safe : t -> bool [@scala "(x: Term) => x.tag >= 0"]
  > 
  > fn z_add (x y : int) : int = x + y
  > fn z_mul (x y : int) : int = x * y
  > fn can_fold (x : t) : bool = allow_opt () && safe x
  > 
  > rule add : Plus (a, b) =
  >   | assoc: (x + #c1) + #c2 when can_fold x -> x + Int (c1 + c2)
  > 
  > rule mul : Times (a, b)
  > 
  > rule and_ : And (a, b) =
  >   | false_: false && _ -> Bool false
  >   | true_: true && x -> x
  > 
  > rule not_ : Not v =
  >   | true_: true -> Bool false
  >   | false_: false -> Bool true
  > 
  > rule lt : Lt (a, b) =
  >   | lits: #x < #y -> Bool (x < y)
  >   | same: x < x -> Bool false
  > EOF
  $ kanon scala out standalone.knl standalone.kn
  $ ls out/Generated
  GeneratedRules.scala
  $ grep -E '^(package |object |  sealed trait |  final case class Term)' out/Generated/GeneratedRules.scala
  package demo.standalone
  object GeneratedRules {
    sealed trait Kind
    sealed trait Op1Op
    sealed trait Op2Op
    sealed trait Ty
    final case class Term(kind: Kind, ty: Ty, tag: scala.Int)
  $ grep -E '/\* (lits|unit_zero|zero_zero|unit_one|same|not|assoc) \*/' out/Generated/GeneratedRules.scala | wc -l
  16

2. --check verifies up-to-date, stale, and missing files.

  $ kanon scala --check out standalone.knl standalone.kn
  $ echo "// stale" >> out/Generated/GeneratedRules.scala
  $ kanon scala --check out standalone.knl standalone.kn
  kanon: out/Generated/GeneratedRules.scala is not up to date (run kanon scala)
  [1]
  $ rm out/Generated/GeneratedRules.scala
  $ kanon scala --check out standalone.knl standalone.kn
  kanon: out/Generated/GeneratedRules.scala is missing (run kanon scala)
  [1]
  $ kanon scala out standalone.knl standalone.kn
  $ kanon scala --check out standalone.knl standalone.kn

3. Host-term smart-constructor mode with ablation flags.

  $ cat > host.knl <<'EOF'
  > [@@@scala_package "demo.host"]
  > [@@@scala_object "HostRules"]
  > [@@@scala_import "demo.HostOpt"]
  > [@@@scala_term "Term"]
  > [@@@scala_tag_le "HostOpt.tagLe"]
  > [@@@scala_constr "Int" "IntLiteral"]
  > [@@@scala_constr "Bool" "BooleanLiteral" "True" "False"]
  > 
  > node Int of int : TInt
  > node Bool of bool : TBool
  > node Plus : TInt -> TInt -> TInt [@comm] [@unit 0] [@fold z_add]
  > node Not : TBool -> TBool [@invol]
  > 
  > sort TInt
  > sort TBool
  > 
  > notation Int
  > notation Bool
  > 
  > infix "+" = Plus, plus
  > prefix "not" = Not, not_
  > EOF
  $ cat > host.kn <<'EOF'
  > oracle in_quantifier : unit -> bool [@scala "() => HostOpt.inQuantifier"]
  > oracle trigger_safe : t -> bool [@scala "(t: Term) => HostOpt.triggerSafe(t)"]
  > 
  > fn z_add (x y : int) : int = x + y
  > 
  > rule plus : Plus (a, b) =
  >   | assoc: (x + #c1) + #c2 when not (in_quantifier ()) && trigger_safe x ->
  >       x + Int (c1 + c2)
  > 
  > rule not_ : Not v =
  >   | true_: true -> Bool false
  >   | false_: false -> Bool true
  > EOF
  $ cat > host.map <<'EOF'
  > @comm = CANON
  > Host.plus.lits = R1
  > Host.plus.unit_zero = R2
  > Host.plus.assoc = R4
  > Host.not_.not = R2
  > Host.not_.true_ = R1
  > Host.not_.false_ = R1
  > EOF

  $ kanon scala --group-map=host.map host-full host.knl host.kn
  $ ls host-full/Generated
  HostRules.scala
  $ grep -c 'sealed trait Kind' host-full/Generated/HostRules.scala
  0
  [1]
  $ grep -E '(def plus|def not_|case True|case False|IntLiteral|kanon__tag_le)' host-full/Generated/HostRules.scala
    private val kanon__tag_le: (Term, Term) => Boolean = (HostOpt.tagLe)
    def plus(a: Term, b: Term, raw: (Term, Term) => Term): Term =
      case (IntLiteral(i1), IntLiteral(i2)) =>
        /* lits */ IntLiteral(z_add(i1, i2))
      case (x, IntLiteral(kanon__2)) if (kanon__2 == BigInt(0)) =>
      case (IntLiteral(kanon__2), x) if (kanon__2 == BigInt(0)) =>
      case (Plus(x, IntLiteral(c1)), IntLiteral(c2)) if ((!(host_in_quantifier())) && host_trigger_safe(x)) =>
        /* assoc */ Plus(x, IntLiteral((c1 + c2)))
      case (Plus(IntLiteral(c1), x), IntLiteral(c2)) if ((!(host_in_quantifier())) && host_trigger_safe(x)) =>
        /* assoc */ Plus(x, IntLiteral((c1 + c2)))
      case (IntLiteral(c2), Plus(x, IntLiteral(c1))) if ((!(host_in_quantifier())) && host_trigger_safe(x)) =>
        /* assoc */ Plus(x, IntLiteral((c1 + c2)))
      case (IntLiteral(c2), Plus(IntLiteral(c1), x)) if ((!(host_in_quantifier())) && host_trigger_safe(x)) =>
        /* assoc */ Plus(x, IntLiteral((c1 + c2)))
        /* default */ (if (kanon__tag_le(a, b)) raw(a, b) else raw(b, a))
    def not_(v: Term, raw: (Term) => Term): Term =
      case True => /* true_ */ False
      case False => /* false_ */ True

Disabling R4 removes the assoc arms while keeping lits, unit_zero, and @comm.

  $ kanon scala --group-map=host.map --disable-group=R4 host-no-r4 host.knl host.kn
  $ grep -c '/\* assoc \*/' host-no-r4/Generated/HostRules.scala
  0
  [1]
  $ grep -c '/\* unit_zero \*/' host-no-r4/Generated/HostRules.scala
  2

Disabling CANON or passing --no-comm-order removes commutative ordering swaps.

  $ kanon scala --group-map=host.map --disable-group=CANON host-no-canon host.knl host.kn
  $ grep -c 'if (kanon__tag_le' host-no-canon/Generated/HostRules.scala
  0
  [1]
  $ kanon scala --no-rules --no-comm-order host-raw host.knl host.kn
  $ grep -A 2 'def plus(' host-raw/Generated/HostRules.scala
    def plus(a: Term, b: Term, raw: (Term, Term) => Term): Term = raw(a, b)
    
    def not_(v: Term, raw: (Term) => Term): Term = raw(v)

--instrument-rules emits KanonProfile counters with group tags.

  $ kanon scala --group-map=host.map --instrument-rules host-inst host.knl host.kn
  $ grep -c 'object KanonProfile {' host-inst/Generated/HostRules.scala
  1
  $ grep '"Host.plus"' host-inst/Generated/HostRules.scala
        ("Host.plus", "lits", "R1"),
        ("Host.plus", "unit_zero", "R2"),
        ("Host.plus", "assoc", "R4"),
        ("Host.plus", "default", "DEFAULT"),
