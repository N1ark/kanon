`type x = a` names the type `a`: `x` is `a` wherever it is written, and the
generated OCaml and Lean write `a`. An alias may name the declared types, and
the aliases before it.

  $ cat > lang.knl <<'KN'
  > [@@@ocaml_prims "Prims"]
  > type var [@ocaml "string"] [@lean "String"]
  > (** A range of integers, [None] for no bound. *)
  > type range = int option * int option
  > type ranged = var * range
  > type box = { r : range }
  > sort TInt
  > node Int of int : TInt
  > node Var of var : TInt
  > notation Int
  > KN
  $ cat > rules.kn <<'KN'
  > fn lit (v : t) : range =
  >   match v with
  >   | Int n -> (Some n, Some n)
  >   | _ -> (None, None)
  > fn named (x : var) (v : t) : ranged = (x, lit v)
  > fn boxed (v : t) : box = { r = lit v }
  > KN
  $ kanon ocaml out lang.knl rules.kn && grep -h "rules_lit (v\|rules_named (x\|  r :" out/Generated/*.ml
    let[@inline] rules_lit (v : t) : ((Z.t option) * (Z.t option)) =
    let[@inline] rules_named (x : var) (v : t) : (var * ((Z.t option) * (Z.t option))) =
    r : ((Z.t option) * (Z.t option));
  $ kanon lean lout lang.knl rules.kn && grep -rh "def Rules.lit\|structure Box\|  r :" lout/Generated
  structure Box where
    r : ((Option Int) × (Option Int))
  def Rules.lit (v : S.Term) : ((Option Int) × (Option Int)) :=

An alias has no attributes, and is not another type.

  $ for item in 'type range2 [@ocaml "int"] = int' 'type var = int' 'type t = int' 'type later = later2' 'type box = int'; do
  >   echo "=== $item"
  >   { cat lang.knl; printf '%s\n' "$item"; } > bad.knl
  >   kanon ocaml out bad.knl rules.kn
  > done
  === type range2 [@ocaml "int"] = int
  bad.knl:11:14: unknown attribute [@ocaml]
  === type var = int
  bad.knl:11:5: type var is already a type
  === type t = int
  bad.knl:11:5: type t is already a type
  === type later = later2
  bad.knl:11:13: unsupported type
  === type box = int
  bad.knl:11:5: type box is already a type
  [1]

The language server hovers an alias and goes to it.

  $ rm bad.knl

  $ msg() {
  >   m=$(printf '%s' "$1" | sed "s|ROOT|$PWD|g")
  >   printf 'Content-Length: %d\r\n\r\n%s' "${#m}" "$m"
  > }
  $ at() {
  >   printf '{"jsonrpc":"2.0","id":%s,"method":"textDocument/%s","params":{"textDocument":{"uri":"file://ROOT/%s"},"position":{"line":%s,"character":%s}}}' "$@"
  > }
  $ RULES=$(awk '{ printf "%s\\n", $0 }' rules.kn)
  $ {
  >   msg '{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"rootUri":"file://ROOT","capabilities":{}}}'
  >   msg "$(printf '{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file://ROOT/rules.kn","languageId":"kanon","version":1,"text":"%s"}}}' "$RULES")"
  >   msg "$(at 1 hover rules.kn 0 18)"
  >   msg "$(at 2 definition rules.kn 0 18)"
  >   msg '{"jsonrpc":"2.0","id":3,"method":"shutdown"}'
  >   msg '{"jsonrpc":"2.0","method":"exit"}'
  > } > input
  $ kanon lsp < input | sed -e 's/Content-Length: [0-9]*\r$//' -e '/^\r*$/d' -e "s|$PWD|ROOT|g" | grep -v '"id":0,\|publishDiagnostics'
  {"jsonrpc":"2.0","id":1,"result":{"contents":{"kind":"markdown","value":"```kanon\ntype range = int option * int option\n```\n\nA range of integers, [None] for no bound.\n\n*lang.knl*"},"range":{"start":{"line":0,"character":17},"end":{"line":0,"character":22}}}}
  {"jsonrpc":"2.0","id":2,"result":[{"uri":"file://ROOT/lang.knl","range":{"start":{"line":3,"character":5},"end":{"line":3,"character":10}}}]}
  {"jsonrpc":"2.0","id":3,"result":null}
