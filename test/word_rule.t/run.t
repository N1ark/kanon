A word declared infix is no longer a name, but a rule may still be named after
it, and the operator calls it.

  $ cat > lang.knl <<'KN'
  > sort TInt
  > node Int of int : TInt
  > node Rem : TInt -> TInt -> TInt
  > infix "rem" = Rem, rem
  > KN
  $ cat > lang.kn <<'KN'
  > rule rem : Rem (v1, v2) =
  >   | one: _ rem Int 1 -> Int 0
  >   | twice: (x rem y) rem y -> x rem y
  > KN
  $ kanon ocaml out lang.knl lang.kn && grep -h "lang_rem" out/Generated/rules.ml
    let rec lang_rem (v1 : t) (v2 : t) : t =
          (lang_rem x y)
    let rem = Kanon_flat.lang_rem
