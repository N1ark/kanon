Primitives are scoped by module, like functions: a module declares them once
and the others call them qualified. With `[@ocaml "e"]`, each language that has
the module implements them, with no module of primitives. Here enc declares an
SMT-LIB encoding and its primitives, num extends it, and two languages have
both.

  $ cat > enc.knl <<'KN'
  > type sexp [@ocaml "string"] [@no_lean]
  > KN
  $ cat > enc.kn <<'KN'
  > (** The SMT-LIB integer [z]. *)
  > prim smt_int : int -> sexp [@no_lean] [@ocaml "Z.to_string"]
  > prim smt_add : sexp -> sexp -> sexp [@no_lean] [@ocaml "Stdlib.( ^ )"]
  > 
  > fn encode (v : t) : sexp [@no_lean] [@extensible] =
  >   match v with
  >   | _ -> smt_int 0
  > KN
  $ cat > num.knl <<'KN'
  > use "enc"
  > sort TInt
  > node Int of int : TInt
  > node Add : TInt -> TInt -> TInt
  > KN
  $ cat > num.kn <<'KN'
  > extend fn Enc.encode =
  >   | Int z -> Enc.smt_int z
  >   | Add (a, b) -> Enc.smt_add (Enc.encode a) (Enc.encode b)
  > KN
  $ printf '[@@@ocaml_types "L1_types"]\n[@@@ocaml_rules "L1_rules"]\nuse "num"\n' > l1.knl
  $ printf '[@@@ocaml_types "L2_types"]\n[@@@ocaml_rules "L2_rules"]\nuse "num"\n' > l2.knl
  $ kanon ocaml g1 l1.knl && kanon ocaml g2 l2.knl
  $ cp g1/Generated/l1_*.ml g2/Generated/l2_*.ml .
  $ grep "smt_int" l1_rules.ml
    let enc_smt_int : Z.t -> sexp = (Z.to_string)
         | { kind = Int (z); _ } -> (enc_smt_int z)
         | _ -> (enc_smt_int Z.zero)
    let smt_int = Kanon_flat.enc_smt_int
  $ cat > main.ml <<'ML'
  > let () =
  >   let open L1_types in
  >   let one = L1_rules.Num.mk_int Z.one in
  >   print_endline (L1_rules.Enc.encode (node (Op2 (Add, one, one)) TInt));
  >   print_endline (L2_rules.Enc.encode (L2_rules.Num.mk_int (Z.of_int 3)))
  > ML
  $ ocamlfind ocamlopt -package zarith -linkpkg l1_types.ml l1_rules.ml l2_types.ml l2_rules.ml main.ml -o main.exe 2> /dev/null && ./main.exe
  11
  3

An unknown primitive of another module is an error, and a primitive of another
module is not visible unqualified.

  $ printf 'fn f (z : int) : sexp [@no_lean] = Enc.smt_sub z\n' > bad.kn
  $ kanon ocaml g1 l1.knl bad.kn
  bad.kn:1:35: unknown function Enc.smt_sub
  [1]
  $ printf 'fn f (z : int) : sexp [@no_lean] = smt_int z\n' > bad.kn
  $ kanon ocaml g1 l1.knl bad.kn
  bad.kn:1:35: unknown function smt_int: Enc.smt_int is declared in another module, write it qualified
  [1]

The language server hovers, goes to and completes the primitives of another
module, as it does its functions.

  $ msg() {
  >   m=$(printf '%s' "$1" | sed "s|ROOT|$PWD|g")
  >   printf 'Content-Length: %d\r\n\r\n%s' "${#m}" "$m"
  > }
  $ at() {
  >   printf '{"jsonrpc":"2.0","id":%s,"method":"textDocument/%s","params":{"textDocument":{"uri":"file://ROOT/%s"},"position":{"line":%s,"character":%s}}}' "$@"
  > }
  $ open() {
  >   printf '{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file://ROOT/%s","languageId":"kanon","version":1,"text":"%s"}}}' "$@"
  > }
  $ NUM='extend fn Enc.encode =\n  | Int z -> Enc.smt_int z\n  | Add (a, b) -> Enc.sm'
  $ {
  >   msg '{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"rootUri":"file://ROOT","capabilities":{}}}'
  >   msg "$(open num.kn "$NUM")"
  >   msg "$(at 1 hover num.kn 1 17)"
  >   msg "$(at 2 definition num.kn 1 17)"
  >   msg "$(at 3 completion num.kn 2 22)"
  >   msg '{"jsonrpc":"2.0","id":4,"method":"shutdown"}'
  >   msg '{"jsonrpc":"2.0","method":"exit"}'
  > } > input
  $ kanon lsp < input | sed -e 's/Content-Length: [0-9]*\r$//' -e '/^\r*$/d' -e "s|$PWD|ROOT|g" | grep -v '"id":0,\|publishDiagnostics'
  {"jsonrpc":"2.0","id":1,"result":{"contents":{"kind":"markdown","value":"```kanon\nprim smt_int : int -> sexp [@no_lean] [@ocaml \"Z.to_string\"]\n```\n\nThe SMT-LIB integer [z].\n\n*enc.kn*"},"range":{"start":{"line":1,"character":13},"end":{"line":1,"character":24}}}}
  {"jsonrpc":"2.0","id":2,"result":[{"uri":"file://ROOT/enc.kn","range":{"start":{"line":1,"character":5},"end":{"line":1,"character":12}}}]}
  {"jsonrpc":"2.0","id":3,"result":[{"label":"smt_int","kind":3,"detail":"prim smt_int : int -> sexp [@no_lean] [@ocaml \"Z.to_string\"]"},{"label":"smt_add","kind":3,"detail":"prim smt_add : sexp -> sexp -> sexp [@no_lean] [@ocaml \"Stdlib.( ^ )\"]"},{"label":"encode","kind":3,"detail":"fn encode (v : t) : sexp [@no_lean] [@extensible]"}]}
  {"jsonrpc":"2.0","id":4,"result":null}
