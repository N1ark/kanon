`kanon fmt` formats `.knl` and `.kn` files in place (80 columns, preserving
comments and doc comments), and `kanon fmt --check` exits 1 when a file needs
formatting.

  $ cat > lang.knl <<'KN'
  > [@@@lean_root   "FmtTest"]
  > use builtin "bool"
  > type checked = { signed : bool; unsigned : bool }
  > (** Bit-vectors. *)
  > sort TBitVector of nat
  > node BitVec of int * nat (_, n) : TBitVector n
  > notation BitVec
  > node Add of checked : TBitVector n -> TBitVector n -> TBitVector n [@comm]
  > infix "+" = Add, add unchecked
  > KN
  $ cat > lang.kn <<'KN'
  > (* helpers *)
  > fn unchecked : checked = { signed = false; unsigned = false }
  > fn mk (n z : int) : t = BitVec (z, n)
  > 
  > (* add rules *)
  > rule add : Add (ck, (v1 : TBitVector n), v2) =
  >   | lits: #l + #r -> mk n (l + r)
  >   (* associative fold *)
  >   | assoc:
  >       (x +[c] #a)
  >       + #b
  >     when c.signed ->
  >       x +[c] mk n (a + b)
  > KN

`--check` fails before formatting:

  $ kanon fmt --check lang.knl lang.kn
  kanon: lang.knl is not formatted (run kanon fmt)
  kanon: lang.kn is not formatted (run kanon fmt)
  [1]

Format in place, then `--check` passes (idempotent):

  $ kanon fmt lang.knl lang.kn
  $ kanon fmt --check lang.knl lang.kn
  $ cat lang.knl
  [@@@lean_root "FmtTest"]
  use builtin "bool"
  type checked = { signed : bool; unsigned : bool }
  
  (** Bit-vectors. *)
  sort TBitVector of nat
  node BitVec of int * nat (_, n) : TBitVector n
  notation BitVec
  node Add of checked : TBitVector n -> TBitVector n -> TBitVector n [@comm]
  infix "+" = Add, add unchecked

  $ cat lang.kn
  (* helpers *)
  fn unchecked : checked = { signed = false; unsigned = false }
  fn mk (n z : int) : t = BitVec (z, n)
  
  (* add rules *)
  rule add : Add (ck, (v1 : TBitVector n), v2) =
    | lits: #l + #r -> mk n (l + r)
    (* associative fold *)
    | assoc: (x +[c] #a) + #b when c.signed -> x +[c] mk n (a + b)

