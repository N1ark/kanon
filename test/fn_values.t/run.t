In `[@no_lean]` functions, functions are values: a parameter may have a function
type, `a -> b`, and be applied; a function may be applied to fewer arguments
than it has parameters, and a global or a local function may be passed by its
name. They may call the traversals of `[@@@traversals]`. The generated OCaml
compiles them as OCaml functions.

  $ cat > lang.knl <<'KN'
  > [@@@ocaml_types "Types"]
  > [@@@ocaml_rules "Rules"]
  > [@@@traversals]
  > use "num"
  > KN
  $ cat > num.knl <<'KN'
  > type var [@ocaml "string"]
  > sort TInt
  > node Int of int : TInt
  > node Var of var : TInt
  > node Add : TInt -> TInt -> TInt [@unit 0]
  > notation Int
  > infix "+" = Add, add
  > KN
  $ cat > num.kn <<'KN'
  > rule add : Add (v1, v2)
  > 
  > prim twice : (int -> int) -> int -> int [@no_lean] [@ocaml "fun f x -> f (f x)"]
  > 
  > (* the term with each variable [x] replaced by [s x], everywhere *)
  > fn subst (s : var -> t) (v : t) : t [@no_lean] =
  >   match v with
  >   | Var x -> s x
  >   | _ -> map_children (subst s) v
  > 
  > fn has_var (v : t) : bool [@no_lean] =
  >   match v with
  >   | Var _ -> true
  >   | _ -> exists_child has_var v
  > 
  > fn zero_vars (v : t) : t [@no_lean] =
  >   let zero (x : var) : t = Int 0 in
  >   subst zero v
  > 
  > fn adder (n : int) : int -> int [@no_lean] =
  >   let plus (m : int) : int = n + m in
  >   plus
  > 
  > fn five (n : int) : int [@no_lean] = twice (adder 2) n + adder 1 0 - 1
  > 
  > fn rebuilt (v : t) : t [@no_lean] = resimplify v
  > KN
  $ kanon ocaml out lang.knl && cp out/Generated/*.ml .

The functions that call the traversals come after them: they are in
`Kanon_flat`, which includes the module of the other functions,
`Kanon_flat_base`.

  $ grep "^module\|^open\|^  include\|^let map_children\|num_subst\|five =" rules.ml
  open Types
  module Kanon_flat_base = struct
  open Kanon_flat_base
  let map_children (f : t -> t) (v : t) : t =
  module Kanon_flat = struct
    include Kanon_flat_base
    let rec num_subst (s : (var -> t)) (v : t) : t =
        | _ -> (map_children (num_subst s) v)
        (num_subst zero v))
  module Num = struct
    let subst = Kanon_flat.num_subst
    let five = Kanon_flat.num_five

The typed interface has them, where the terms of a function type, and of a
result, are `raw`: terms without tags.

  $ grep "val subst\|val has_var\|val adder\|val rebuilt" typed.ml
      val subst : (var -> raw) -> _ t -> raw
      val has_var : _ t -> bool
      val adder : Z.t -> (Z.t -> Z.t)
      val rebuilt : _ t -> raw
  $ cat > main.ml <<'ML'
  > module L : Typed.S = Typed.Derived
  > let () =
  >   let x = L.Num.mk_var "x" and one = L.Num.mk_int Z.one in
  >   let v = L.Num.add one x in
  >   Format.printf "%a %b %a %s@." L.pp (L.type_ (L.Num.zero_vars v))
  >     (L.Num.has_var v)
  >     L.pp (L.type_ (L.Num.subst (fun _ -> L.untyped one) v))
  >     (Z.to_string (L.Num.five (Z.of_int 3)))
  > ML
  $ ocamlfind ocamlopt -package zarith -linkpkg types.ml rules.ml typed.ml main.ml -o main.exe && ./main.exe
  1 true (1 + 1) 7

Function types are for `[@no_lean]` items only: a function, a primitive, a node
or a type that Lean has may not mention one, and a function that Lean models
neither applies a function value nor makes one.

  $ for item in 'fn f (g : int -> int) : int = 0' 'fn f (n : int) : int = let y : (int -> int) option = None in n' 'prim p : (int -> int) -> int' 'fn f (n : int) : int = Num.adder n 1' 'fn f (n : int) : int = let g (m : int) : int = m in Num.five g'; do
  >   echo "=== $item"
  >   printf '%s\n' "$item" > bad.kn
  >   kanon ocaml out lang.knl bad.kn
  > done
  === fn f (g : int -> int) : int = 0
  bad.kn:1:0: fn Bad.f mentions the function type (int -> int), which only [@no_lean] items can
  === fn f (n : int) : int = let y : (int -> int) option = None in n
  bad.kn:1:27: fn Bad.f mentions the function type (int -> int) option, which only [@no_lean] items can
  === prim p : (int -> int) -> int
  bad.kn:1:5: prim Bad.p mentions the function type (int -> int), which only [@no_lean] items can
  === fn f (n : int) : int = Num.adder n 1
  bad.kn:1:23: Num.adder expects 1 arguments, got 2
  === fn f (n : int) : int = let g (m : int) : int = m in Num.five g
  bad.kn:1:61: g is a function: it needs arguments
  [1]
  $ for decl in 'node F of (int -> int)' 'type r = { f : int -> int }'; do
  >   echo "=== $decl"
  >   { cat num.knl; echo "$decl"; } > bad.knl
  >   printf 'use "bad"\n' > l2.knl
  >   kanon ocaml out l2.knl
  > done
  === node F of (int -> int)
  ./bad.knl:8:5: node F mentions the function type (int -> int), which only [@no_lean] items can
  === type r = { f : int -> int }
  ./bad.knl:8:5: type r mentions the function type (int -> int), which only [@no_lean] items can
  [1]

Nor does it call a traversal, which needs `[@@@traversals]`. A function that is
built in and compiled inline is not a value, and a value that is not a function
is not applied.

  $ for item in 'fn f (v : t) : t = resimplify v' 'fn f (v : t) : ty -> ty [@no_lean] = type_of' 'fn f (n : int) : int [@no_lean] = n 1'; do
  >   echo "=== $item"
  >   printf '%s\n' "$item" > bad.kn
  >   kanon ocaml out lang.knl bad.kn
  > done
  === fn f (v : t) : t = resimplify v
  bad.kn:1:19: fn Bad.f calls resimplify, which is [@no_lean]
  === fn f (v : t) : ty -> ty [@no_lean] = type_of
  bad.kn:1:37: type_of is built in: it needs its arguments
  === fn f (n : int) : int [@no_lean] = n 1
  bad.kn:1:36: this is an argument of a value of type int
  [1]
  $ grep -v traversals lang.knl > plain.knl
  $ kanon ocaml out plain.knl
  ./num.kn:9:9: map_children is a traversal: the language needs [@@@traversals]
  [1]

The language server finds the parameter of a function type that is applied,
and the local function passed by its name, and hovers a traversal.

  $ msg() {
  >   m=$(printf '%s' "$1" | sed "s|ROOT|$PWD|g")
  >   printf 'Content-Length: %d\r\n\r\n%s' "${#m}" "$m"
  > }
  $ at() {
  >   printf '{"jsonrpc":"2.0","id":%s,"method":"textDocument/%s","params":{"textDocument":{"uri":"file://ROOT/%s"},"position":{"line":%s,"character":%s}}}' "$@"
  > }
  $ NUM=$(sed -e 's/"/\\"/g' num.kn | awk '{ printf "%s\\n", $0 }')
  $ {
  >   msg '{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"rootUri":"file://ROOT","capabilities":{}}}'
  >   msg "$(printf '{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file://ROOT/num.kn","languageId":"kanon","version":1,"text":"%s"}}}' "$NUM")"
  >   msg "$(at 1 definition num.kn 7 13)"
  >   msg "$(at 2 definition num.kn 17 8)"
  >   msg "$(at 3 hover num.kn 8 10)"
  >   msg '{"jsonrpc":"2.0","id":4,"method":"shutdown"}'
  >   msg '{"jsonrpc":"2.0","method":"exit"}'
  > } > input
  $ kanon lsp < input | sed -e 's/Content-Length: [0-9]*\r$//' -e '/^\r*$/d' -e "s|$PWD|ROOT|g" | grep -v '"id":0,\|publishDiagnostics'
  {"jsonrpc":"2.0","id":1,"result":[{"uri":"file://ROOT/num.kn","range":{"start":{"line":5,"character":10},"end":{"line":5,"character":11}}}]}
  {"jsonrpc":"2.0","id":2,"result":[{"uri":"file://ROOT/num.kn","range":{"start":{"line":16,"character":6},"end":{"line":16,"character":10}}}]}
  {"jsonrpc":"2.0","id":3,"result":{"contents":{"kind":"markdown","value":"```kanon\nmap_children : (t -> t) -> t -> t\n```\n\nThe term with `f` applied to each child, rebuilt by its smart constructor, or the term itself if no child changes. One level deep: on the direct children, not recursively.\n\n*built into Kanon*"},"range":{"start":{"line":8,"character":9},"end":{"line":8,"character":21}}}}
  {"jsonrpc":"2.0","id":4,"result":null}

Lean has none of them.

  $ kanon lean lout lang.knl && grep -rl "subst\|adder\|twice\|map_children" lout
  [1]
