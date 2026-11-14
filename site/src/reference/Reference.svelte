<script lang="ts">
  // The reference: the declarations, the attributes and the operators of Kanon.
  import { Heading } from "purr";
  import Code from "../components/Code.svelte";
  import DocPage from "../components/DocPage.svelte";

</script>

<DocPage page="reference" headings="h2, h3">
  <h1>Reference</h1>
  <p class="lede">
    The declarations, attributes, operators and rules of Kanon, the code that it
    generates, and its language server. The <a href="./">tutorial</a> introduces them on an example,
    and the <a href="proving.html">guide to proofs</a> shows how to prove the generated Lean.
  </p>

  <Heading level={2} id="declarations">Declarations</Heading>
  <p>
    A language is declared in <code>.knl</code> files, with <code>use</code>, <code>type</code>,
    <code>sort</code>, <code>subsort</code>, <code>node</code>, <code>notation</code>,
    <code>infix</code>, <code>prefix</code> and <code>constant</code> items and floating attributes; its rules are in
    <code>.kn</code> files, with <code>prim</code>, <code>oracle</code>, <code>fn</code>,
    <code>rule</code> and <code>extend</code> items. A module <code>path</code> is the pair
    <code>path.knl</code> and <code>path.kn</code>, either of which may be missing.
  </p>
  <p>
    A documentation comment <code>(** … *)</code> right before a <code>type</code>,
    <code>sort</code>, <code>subsort</code>, <code>node</code>, <code>prim</code>, <code>oracle</code>,
    <code>fn</code> or
    <code>rule</code> documents it: it is copied to the generated OCaml (as <code>(** … *)</code>)
    and Lean (as <code>/-- … -/</code>). A plain comment <code>(* … *)</code> is ignored. A
    documentation comment is also accepted before <code>infix</code>, <code>prefix</code> and
    <code>constant</code>, but nothing is generated from it there; anywhere else (before a
    <code>notation</code>, a floating attribute, a case, or at the end of a file) it is an error.
  </p>
  <dl>
    <dt id="use"><code>{`use "path"{:kanon}`}</code>, <code>{`use builtin "name"{:kanon}`}</code></dt>
    <dd>
      Uses the module <code>path</code>, relative to the directory of the file, or the module
      <code>name</code> built into <code>kanon</code> (<code>{`use builtin "bool"{:kanon}`}</code>).
      A module is read once, where it is first used; the declarations of a file come before those of
      the modules it uses, and its rules after theirs. <code>{`use builtin "bool"{:kanon}`}</code>
      reads <code>modules/bool.knl</code> and <code>modules/bool.kn</code> from the binary, as
      <code>bool.knl</code> and <code>bool.kn</code> (in the locations of errors and the headers of
      the generated files); see <a href="#bool-module">The bool module</a>. A language
      <code>lang.knl</code> that starts with <code>{`use builtin "bool"{:kanon}`}</code> and
      <code>{`use "int"{:kanon}`}</code> is made of the bool module and of the module <code>int</code>
      (<code>int.knl</code> and <code>int.kn</code>), and <code>kanon ocaml DIR lang.knl</code>
      generates its rules.
    </dd>

    <dt><code>type x attrs</code>, <code>type x attrs = | C of a * b | …</code>, <code>type x attrs = {"{ f : a; … }"}</code>, <code>type x = a</code></dt>
    <dd>
      An abstract, variant or record type, of the arguments of nodes and of the helpers; or an
      alias, <code>{`type range = int option * int option{:kanon}`}</code>, without attributes,
      which is the type <code>a</code> wherever it is written (the generated OCaml and Lean write
      <code>a</code>), and may name the declared types and the aliases before it.
      <code>int</code> (arbitrary precision), <code>bool</code>, <code>unit</code>, tuples,
      <code>option</code>, <code>list</code> and <code>array</code> (see <a href="#arrays">Arrays</a>)
      are built in; <code>nat</code>, in the arguments
      of nodes and sorts, is an OCaml <code>int</code> (a width, an index) and a Kanon
      <code>int</code>; it is also accepted in the signatures of functions, rules and primitives, as a
      synonym of <code>int</code> (<code>Z.t</code> in OCaml, not checked to be non-negative).
      <code>t</code>, the type of terms, and <code>ty</code>, the type of their
      sorts, are generated from the nodes and the sorts, and cannot be declared. A type declared
      <code>nat</code> is used instead of the built-in one. A type may not have the name of a
      predefined OCaml type (<code>string</code>, <code>float</code>, <code>list</code>, …), which
      the generated types use. Identifiers may have primes after their
      first character (<code>l'</code>, <code>x''</code>).
    </dd>

    <dt><code>sort S attrs</code>, <code>sort S of a * b attrs</code></dt>
    <dd>
      A sort, the type of a term: a constructor of <code>ty</code>. Sorts and nodes are
      constructors of different types, so their names differ. A <code>nat</code> argument of a sort
      (<code>n</code> in <code>{`sort TBitVector of nat{:kanon}`}</code>) is a width and must be
      positive: the generated OCaml raises <code>Invalid_argument</code> rather than build the sort of
      a width of zero or less (see <a href="#ocaml">OCaml</a>), and so does Lean's typing of the nodes
      for a variable width. The <code>nat</code> argument of a node, an index for instance, may be zero.
    </dd>

    <dt id="subsort"><code>{`subsort S of a * b : P x y attrs{:kanon}`}</code></dt>
    <dd>
      A subsort <code>S</code> of the sort <code>P</code>, such as
      <code>{`subsort TNonzero of nat : TBitVector n{:kanon}`}</code>. It has the arguments of its
      parent (the same number, of the same types), which the parent applies, as distinct variables.
      A node may use it in its typing, for an operand or its result
      (<code>{`node Div of bool : TBitVector n -> TNonzero n -> TBitVector n{:kanon}`}</code>): a term
      of a subsort is accepted wherever its parent is expected, and not the reverse. It has no
      constructor of its own and no meaning in OCaml, where the types and rules erase it to its
      parent; it is only trusted, but in the typed interface, where the tags of its terms refine
      those of its parent, and in Lean, where <code>{`[@lean "P"]{:kanon}`}</code> gives it a
      predicate. It is not an argument of a sort, nor an annotation <code>(v : S n)</code>, and its
      parent is a sort, not a subsort. Only rules have the assumptions and obligations of their
      subsorts, since functions have no sort annotations; a <code>[@comm]</code> node whose operands
      have different subsorts is rejected.
    </dd>

    <dt><code>node C of a * b (x, y) : s1 -> s2 -> s when e attrs</code></dt>
    <dd>
      A node: a constructor of terms, with its arguments <code>a * b</code> (named <code>x</code>,
      <code>y</code> in its typing), and its typing, all optional. Its operands, then its result,
      have the sorts <code>s1</code>, <code>s2</code>, <code>s</code>, terms of <code>ty</code> over
      the arguments and over variables, which stand for any sort (or any value), under the condition
      <code>e</code> (see <a href="./#typings">Typings</a>). A node without operands
      (<code>{`node Var of var{:kanon}`}</code>) is a leaf; one with <code>k</code> operands is an
      operator of arity <code>k</code>; one whose only operand sort is a list,
      <code>{`node Distinct : a list -> TBool{:kanon}`}</code>, an operator of any number of
      operands, all of the sort <code>a</code>. A sort may also be any expression of type
      <code>ty</code> over the arguments and the variables, such as a call of a function, which
      computes the sort of the result from the sorts of the operands and the arguments
      (<code>{`node Field of nat (i) : TTuple tys -> Rules.nth_ty tys i{:kanon}`}</code>); and a leaf
      can declare the computed sort of its result as well,
      <code>{`node Tuple of t list (vs) : TTuple (Rules.types_of vs){:kanon}`}</code>, so that Kanon can
      build it (<code>Tuple vs</code>) and rebuild it. Lean's typing of the nodes
      (<code>Lang.lean</code>) comes before the model, so a function that a typing calls must be a
      primitive, as for a condition.
    </dd>

    <dt id="notation"><code>{`notation C{:kanon}`}</code></dt>
    <dd>
      Literal patterns for the leaf <code>C</code>, of one <code>bool</code> or <code>int</code>
      argument, a sugar of patterns: <code>true</code> and <code>false</code> stand for
      <code>{`C true{:kanon}`}</code> and <code>{`C false{:kanon}`}</code> (a <code>bool</code>
      notation), the numerals <code>0</code>, <code>1</code>, <code>-1</code>, … for
      <code>{`C 0{:kanon}`}</code>, … (an <code>int</code> one), and <code>#x</code> and
      <code>#_</code> for <code>{`C x{:kanon}`}</code> and <code>{`C _{:kanon}`}</code> (either),
      <code>#x</code> binding the argument. A language may have any number of notations. A literal
      is resolved by its kind (numerals, booleans), then, if several notations remain, by the head
      of the sort of its position (an operand of a spec, an argument of a node in a pattern, a
      parameter of a helper annotated with a sort), compared with the result sort of each notation's
      node; otherwise it is an error, and the pattern names the node
      (<code>{`Int x{:kanon}`}</code>).
    </dd>

    <dt><code>{`infix "op" = Node, f args, g{:kanon}`}</code>, <code>{`prefix "op" = Node, f args, g{:kanon}`}</code></dt>
    <dd>An operator on terms; <code>g</code> is optional (see <a href="#operators">Operators</a>).</dd>

    <dt id="constant"><code>{`constant c = e{:kanon}`}</code>, <code>{`constant c (v) = e{:kanon}`}</code></dt>
    <dd>
      The term of the constant <code>c</code>, at the sort of the term <code>v</code>, for the laws
      <code>{`[@unit c]{:kanon}`}</code> and <code>{`[@zero c]{:kanon}`}</code>. <code>c</code> is a
      literal (<code>0</code>, <code>1</code>, <code>true</code> or <code>false</code>), whose
      <code>constant</code> is optional: Kanon otherwise builds the node of its notation, at the
      sort of the spec (<code>{`Bool false{:kanon}`}</code>, <code>{`Int 0{:kanon}`}</code>). Or
      <code>c</code> is a name, such as <code>ones</code> for the bit-vector of ones of a width:
      <code>{`constant ones (v) = lit_ones (size v){:kanon}`}</code>. A constant belongs to its module
      like a function: the <code>0</code> of <code>bitvec.knl</code> is <code>Bitvec.0</code>, and
      <code>{`[@unit 0]{:kanon}`}</code> on a node of the module <code>Int</code> does not see it
      (<code>{`[@unit Bitvec.ones]{:kanon}`}</code> names a named constant of another module).
    </dd>

    <dt><code>{`[@@@name "arg" …]{:kanon}`}</code></dt>
    <dd>A floating attribute (see <a href="#floating">below</a>).</dd>

    <dt><code>{`prim f : a -> b{:kanon}`}</code>, <code>{`oracle f : a -> b{:kanon}`}</code></dt>
    <dd>
      A primitive, implemented by hand in OCaml (in the module of
      <code>{`[@@@ocaml_prims]{:kanon}`}</code>) and in Lean; the generated code checks that both
      define it, at this type. <code>{`[@ocaml "e"]{:kanon}`}</code> after the type implements it
      in OCaml instead (see <a href="#on-functions">below</a>). Its result may be annotated with a
      sort, as that of a <code>fn</code> (<code>{`prim v_true : TBool{:kanon}`}</code>): it is then
      a <code>t</code>, which the typed interface types with the tag of the sort (unchecked). The Lean model takes an oracle as a parameter, so that the proofs may
      not rely on its behaviour (e.g. a hash-consing order), beyond what the
      <code>{`Oracle.Compat {S} f …{:lean}`}</code> of its module assumes, which may relate it to
      the semantics <code>S</code> (see <a href="proving.html#modules">Modules</a>). <code>{`[@no_lean]{:kanon}`}</code>
      after the type leaves a primitive out of Lean (see <a href="#on-functions">below</a>).
    </dd>

    <dt><code>fn f (x : a) (y z : b) (v : S args) : c attrs = e</code></dt>
    <dd>
      A helper. All functions can call each other. A parameter of type <code>t</code> may be
      annotated with its sort instead (<code>{`(v : TBitVector n){:kanon}`}</code>): it binds the
      variables of the sort in the body, the generated OCaml asserts it on entry, and literals in
      patterns on <code>v</code> resolve with it. The result may be annotated with a sort too
      (<code>{`fn wrapping_add (a b : TBitVector n) : TBitVector n = add unchecked a b{:kanon}`}</code>):
      its sort is a sort constructor applied to expressions over the variables that the parameters
      bind (not a subsort), and the function must return a term of that sort. The generated OCaml
      asserts it on exit, as it asserts the sorts of the parameters on entry, and
      the typed interface types the function with the tags of its sorts (see
      <a href="#typed">Typed OCaml</a>); Lean does not model the annotation (the model of the
      function is the same, and the proofs assume and prove nothing about its sort). A function whose
      result is not annotated is untyped. A helper may recurse on the first parameter that its
      body matches: Lean proves that it decreases, by its size, and for a term by
      <code>Sem.size</code>, of which the children of a node are smaller
      (<code>kanon_decreasing</code>). That parameter is a term, list, option or data value, and
      each recursive call passes a variable bound by a pattern or a <code>let</code> for it;
      other recursions are not supported in Lean.
    </dd>

    <dt><code>rule f params : spec attrs = | r: p -> e | …</code>, <code>… = e</code>, <code>rule f params : spec attrs</code></dt>
    <dd>
      A rule function: it returns a term that refines the raw term <code>spec</code>. Its cases
      match the operands of the spec and are its rules, named by their labels, tried in order after
      the rules derived from the laws of the spec; it ends with the rule <code>default</code>,
      which builds the spec, unless its last case matches anything. When the spec is a node over
      variables, <code>C (x1, …, xn)</code>, they are the parameters of the function, at the types
      of the arguments of <code>C</code>; otherwise the function declares its parameters. A rule
      function may instead have an expression as its body, <code>rule f : e = expr</code>, with no
      rules; one without a body only has the rules derived from the laws of its spec, and
      <code>default</code>. See <a href="#rules">Rules</a>.
    </dd>

    <dt><code>{`extend rule M.f before r = | r': p -> e | …{:kanon}`}</code>, <code>{`extend fn M.f = | p -> e | …{:kanon}`}</code></dt>
    <dd>
      Adds rules to the rule function <code>M.f</code> of a module below (qualified, as everywhere
      outside its own module: see <a href="#names">Names and modules</a>), last but before its final
      catch-all case (<code>_</code>, or a tuple of blanks such as <code>_, _</code>, which is the same:
      <code>{`x, _{:kanon}`}</code> and <code>{`_ as x{:kanon}`}</code> are not), or before its
      rule <code>r</code>; or cases to its helper <code>f</code>. A case that cannot be added is an
      error. Its only attribute, before <code>=</code>, is
      <a href="#on-functions"><code>{`[@lean_proofs "F"]{:kanon}`}</code></a>.
    </dd>
  </dl>
  <p>
    Kanon generates the type <code>t</code> of terms, in OCaml hash-consed records
    <code>{`{ kind; ty; tag }{:ocaml}`}</code>. Their <code>kind</code> has the leaves, in the order of
    their declarations, then, for each arity of operators, <code>{`Op1 of op1 * t{:ocaml}`}</code>,
    <code>{`Op2 of op2 * t * t{:ocaml}`}</code>, …, and
    <code>{`OpN of opn * t list{:ocaml}`}</code>, where the type <code>opk</code> has the operators
    of that arity, with their other arguments (<code>{`Add of checked{:ocaml}`}</code>).
    <code>ty</code> has the sorts. Rules do not name <code>Op2</code>: they write
    <code>{`And (a, b){:kanon}`}</code>, or <code>{`a && b{:kanon}`}</code>.
  </p>
  <p>
    <code>use</code>, <code>builtin</code>, <code>type</code>, <code>sort</code>,
    <code>subsort</code>, <code>notation</code>, <code>of</code>, <code>node</code>, <code>infix</code>,
    <code>prefix</code>, <code>constant</code>, <code>prim</code>, <code>oracle</code>, <code>fn</code>, <code>rule</code>, <code>extend</code>
    and <code>before</code> are keywords, with those of OCaml that Kanon uses (<code>let</code>,
    <code>match</code>, <code>if</code>, <code>when</code>, <code>as</code>, <code>not</code>, …).
    The other keywords of OCaml (<code>end</code>, <code>to</code>, <code>val</code>, …) are names;
    the generated OCaml writes them as raw identifiers (<code>\#end</code>).
  </p>

  <Heading level={3} id="names">Names and modules</Heading>
  <p>
    A module is a file: <code>bitvec.knl</code> and <code>bitvec.kn</code> are the module
    <code>Bitvec</code>, and <code>{`use builtin "bool"{:kanon}`}</code> is <code>Bool</code>: the
    name of a module is that of its file without its extension, capitalised, and must make an OCaml
    module name; two files of the same name, in different directories, are one module. The
    names of the functions, rule functions, primitives and constants are scoped by module, so that
    an <code>Int.add</code> and a <code>Bitvec.add</code> live in the same language. Nodes, sorts,
    subsorts, types, their constructors and fields, and the labels of rules are not: they are those
    of the terms that Kanon generates.
  </p>
  <ul>
    <li>
      In its module, a name is <em>plain</em> (<code>add</code>); from another module it is
      <em>qualified</em>: <code>{`Bitvec.add a b{:kanon}`}</code>, an uppercase name, a dot and a
      lowercase name, with no space (a bare constructor directly followed by <code>.x</code> is read
      as a qualified name). A definition (<code>fn</code>, <code>rule</code>, <code>prim</code>,
      <code>constant</code>) is always plain.
    </li>
    <li>
      A plain name is that of the module of the file where it is written, and never that of a
      module that it uses (there is no implicit opening, so no ambiguity): in a
      <code>extend</code> of another module's function, the cases call their own module's names,
      and <code>Bool.of_bool</code> for the bool module's. The error of an unknown name that another
      module declares says so (<code>unknown function add: Int.add is declared in another module,
      write it qualified</code>). A variable may not have the name of a function of its module, but
      may have that of another module's; nor the flat name of a function
      (<code>int_add</code> for <code>Int.add</code>), which the generated OCaml calls.
    </li>
    <li>
      The names that Kanon provides, <code>type_of</code>, the functions on arrays,
      <code>tag_le</code>, <code>mk_commut_binop</code> and the <a href="#traversals">traversals</a>,
      are never qualified, and no module can define them.
    </li>
    <li>
      The attributes (<code>{`[@fold Int.add]{:kanon}`}</code>, <code>{`[@get size]{:kanon}`}</code>,
      <code>{`[@unit ones]{:kanon}`}</code>), <code>infix</code>, <code>prefix</code> and
      <code>extend</code> name functions and constants in the same way. A literal constant belongs
      to its module (<code>Bitvec.0</code>).
    </li>
    <li>
      The generated files nest the names the same way: Lean defines <code>Bitvec.add</code> in the
      namespace <code>Bitvec</code>, the typed interface has a module <code>Bitvec</code>, and the
      OCaml rules module has the same modules, <code>Rules.Bitvec.add</code>. Primitives keep their plain
      name in the module of the primitives.
    </li>
  </ul>

  <Heading level={3} id="arrays">Arrays</Heading>
  <p>
    <code>t array</code> is the type of immutable arrays of <code>t</code>: a type of its own, not a
    list under other names (<code>Iarray.t</code> in OCaml, <code>Array t</code> in Lean). It has
    a literal and five functions, which are built in: their names cannot be declared again.
  </p>
  <table>
    <thead><tr><th>Expression</th><th>Meaning</th></tr></thead>
    <tbody>
      <tr>
        <td><code>{`[| a; b |]{:kanon}`}</code>, <code>{`[||]{:kanon}`}</code></td>
        <td>The array of these elements. <code>{`[||]{:kanon}`}</code> needs its type to be known (a result, an argument).</td>
      </tr>
      <tr><td><code>{`array_length a{:kanon}`}</code></td><td>The number of elements, an <code>int</code>.</td></tr>
      <tr><td><code>{`array_get a i{:kanon}`}</code></td><td>The element at the index <code>i</code>, which must be in bounds.</td></tr>
      <tr>
        <td><code>{`array_set a i x{:kanon}`}</code></td>
        <td>A copy of <code>a</code> where the element at <code>i</code>, in bounds, is <code>x</code>; <code>a</code> is not changed.</td>
      </tr>
      <tr>
        <td><code>{`array_of_list l{:kanon}`}</code>, <code>{`array_to_list a{:kanon}`}</code></td>
        <td>The conversions between lists and arrays.</td>
      </tr>
      <tr>
        <td><code>{`a = b{:kanon}`}</code>, <code>{`a <> b{:kanon}`}</code></td>
        <td>
          Structural equality: the same length and equal elements. A node with an array argument is
          hash-consed on it.
        </td>
      </tr>
    </tbody>
  </table>
  <p>
    There is no cons, concatenation, array pattern or <code>a.(i)</code>: an array is read and updated by
    index, and a recursion is written on its list (<code>array_to_list</code>). An index out of
    bounds is a precondition that Kanon does not check: OCaml raises <code>Invalid_argument</code>,
    and Lean's total operations (<code>arrayGet</code> and <code>arraySet</code>, in
    <code>KanonCore.Array</code>, with their lemmas) return <code>default</code> and the array
    itself, which must not be relied on, so a rule tests the index first
    (<code>{`Vec a, #k when 0 <= k && k < array_length a -> …{:kanon}`}</code>); an index is an
    <code>int</code> (<code>Z.t</code> in OCaml: one that does not fit an OCaml <code>int</code>
    raises). The generated OCaml uses the standard <code>Iarray</code> (OCaml 5.4) and needs nothing
    else: <code>types.ml</code> has the equality and the hash of the types that hold an
    array, with <code>Iarray.equal</code> and <code>Iarray.fold_left</code>.
    <a href="https://github.com/N1ark/kanon/tree/main/examples/arrays"><code>examples/arrays</code></a>
    is a small language of integers and arrays of integers (<code>Vec of int array</code>,
    <code>Len</code>, <code>Get</code>, <code>Set</code>): its OCaml is compiled and run by the
    tests, and its Lean model has no proofs, only the generated files.
  </p>

  <Heading level={3} id="function-values">Function values</Heading>
  <p>
    In <a href="#on-functions"><code>{`[@no_lean]{:kanon}`}</code></a> functions, functions are
    values, as in OCaml, which compiles them: their type is <code>a -> b</code>, curried
    (<code>{`(int -> int) -> int -> int{:kanon}`}</code>), and Lean has none.
  </p>
  <ul>
    <li>
      A parameter, a result, a <code>let</code> and a primitive may have a function type, and a
      parameter of a function type is applied like a function:
      <code>{`fn to_range (range_of : var -> range) (v : t) : range [@no_lean] = match v with | Var x -> range_of x | …{:kanon}`}</code>.
    </li>
    <li>
      A function or a primitive applied to fewer arguments than it has parameters is a function of
      the others (<code>{`map_children (subst s) v{:kanon}`}</code>), and one whose result is a
      function may be applied to more (<code>{`adder 1 0{:kanon}`}</code>).
    </li>
    <li>
      A function, a primitive or a local function (<code>{`let f (x : t) : t = … in{:kanon}`}</code>)
      is a value by its name: <code>{`exists_child has_var v{:kanon}`}</code>. There is no anonymous
      function: a local function names it. The functions that Kanon compiles inline,
      <code>type_of</code>, <code>tag_le</code>, <code>mk_commut_binop</code> and the functions on
      arrays, are only applied to all their arguments.
    </li>
    <li>
      A function, a rule, a primitive or an oracle that Lean has may not mention a function type,
      in its signature or its body, nor do any of this; nor may a node, a sort, a record or a
      variant. <code>=</code> is not allowed at a function type.
    </li>
  </ul>

  <Heading level={2} id="attributes">Attributes</Heading>
  <p>
    Attributes follow what they apply to. Their arguments are names (of functions, nodes and
    constants), integers, <code>true</code> and <code>false</code>, or strings for anything else
    (<code>{`[@fold f_add]{:kanon}`}</code>, <code>{`[@unit 0]{:kanon}`}</code>,
    <code>{`[@ocaml "Bv.t"]{:kanon}`}</code>).
  </p>

  <Heading level={3} id="on-types">On types</Heading>
  <table>
    <thead><tr><th>Attribute</th><th>Meaning</th></tr></thead>
    <tbody>
      <tr>
        <td><code>{`[@ocaml "M.a"]{:kanon}`}</code></td>
        <td>
          The OCaml type of an abstract type, which <code>types.ml</code> needs. Optional on a
          record or a variant: <code>types.ml</code> then re-exports that type
          (<code>{`type checked = M.checked = { … }{:ocaml}`}</code>), which OCaml checks against
          the declaration, rather than generating it.
        </td>
      </tr>
      <tr>
        <td><code>{`[@lean "A"]{:kanon}`}</code></td>
        <td>
          The Lean type, if it is not the Kanon name, CamelCased (<code>ext_ty</code> is
          <code>ExtTy</code>): the name of the generated record or variant, or of an existing type.
          An abstract type is defined by hand in Lean (<code>Abstract.lean</code>), unless
          <code>{`[@lean]{:kanon}`}</code> names an existing type, or it is
          <code>{`[@no_lean]{:kanon}`}</code>. The types of a module are defined
          once, under its root <code>R</code>, and named <code>R.Name</code> (see
          <a href="proving.html#data">Data types</a>).
        </td>
      </tr>
      <tr>
        <td><code>{`[@noeq]{:kanon}`}</code></td>
        <td>
          On an abstract type: <code>=</code> and <code>&lt;&gt;</code> are not allowed at this type
          (nor at tuples, options and lists of it).
        </td>
      </tr>
      <tr>
        <td><code>{`[@equal "M.equal"]{:kanon}`}</code></td>
        <td>
          On an abstract type <code>a</code>: the OCaml function
          <code>{`M.equal : a -> a -> bool{:ocaml}`}</code> that decides <code>=</code> at this
          type, rather than <code>{`Stdlib.( = ){:ocaml}`}</code>. Terms are always compared as
          hash-consed terms, by their tags, never with <code>{`Stdlib.( = ){:ocaml}`}</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@hash "M.hash"]{:kanon}`}</code></td>
        <td>
          On an abstract type <code>a</code>: the OCaml function
          <code>{`M.hash : a -> int{:ocaml}`}</code> that hashes its values for hash-consing, rather
          than <code>{`Hashtbl.hash{:ocaml}`}</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@pp "M.pp"]{:kanon}`}</code></td>
        <td>
          On an abstract type <code>a</code>: the OCaml function
          <code>{`M.pp : Format.formatter -> a -> unit{:ocaml}`}</code> that prints its values, for the
          <a href="#printers">printers</a> of <code>types.ml</code>. Without it, a value of the type
          prints as <code>&lt;a&gt;</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@no_lean]{:kanon}`}</code></td>
        <td>
          On an abstract type: the type is OCaml only, and does not exist in the Lean files, so it
          has no <code>{`[@lean]{:kanon}`}</code> (an error) and no hand-written Lean definition
          (<code>{`type sexp [@ocaml "Smt.sexp"] [@no_lean]{:kanon}`}</code>). Only the
          <code>{`[@no_lean]{:kanon}`}</code> functions and primitives may mention it: a function, a
          rule, a primitive or an oracle that Lean has, which mentions it in its signature or in its
          body (a <code>let</code>, a pattern), is an error, and so is a node, a sort, or a record or
          a variant type, that mentions it in an argument or a field.
        </td>
      </tr>
    </tbody>
  </table>

  <Heading level={3} id="on-sorts">On sorts, subsorts and nodes</Heading>
  <table>
    <thead><tr><th>Attribute</th><th>On</th><th>Meaning</th></tr></thead>
    <tbody>
      <tr>
        <td><code>{`[@get f]{:kanon}`}</code></td>
        <td>a sort of one argument</td>
        <td>
          The helper <code>{`f : t -> int{:kanon}`}</code> reads that argument from the sort of a
          term (<code>{`sort TArray of nat [@get length]{:kanon}`}</code>): Kanon calls
          <code>{`f v{:kanon}`}</code> rather than matching the sort of <code>v</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@lean "P"]{:kanon}`}</code></td>
        <td>a subsort</td>
        <td>
          The Lean predicate <code>{`P : S.Term → Prop{:lean}`}</code> that its terms satisfy,
          written by hand in the <code>Prims.lean</code> of its module. The Lean statements of a
          rule function assume it of an operand at a position of the subsort
          (<code>{`Nonzero v →{:lean}`}</code>), and the function must prove that what it returns,
          when its node has the subsort for its result, satisfies it
          (<code>f.r.main.post.Stmt</code> and <code>f.spec_post.Stmt</code>). Without it, Lean
          ignores the subsort.
        </td>
      </tr>
      <tr>
        <td><code>{`[@lean_inv "P"]{:kanon}`}</code></td>
        <td>a sort or a node</td>
        <td>
          The invariant of its terms: the Lean predicate <code>P</code> on the nodes of its module
          and their sort, over the arguments of their typing (the embeddings of the sorts and the
          types of the children), written by hand in its <code>Sem.lean</code>, that is part of
          the well-typedness of the nodes whose typing gives that sort, or of that node
          (<code>{`sort TEven [@lean_inv "even_inv"]{:kanon}`}</code>): their typing
          (<code>Node.wt</code>) ends with <code>{`P sBool sEven ty (node …) t{:lean}`}</code> (see
          <a href="proving.html#invariants">Invariants</a>). The sorts and nodes that name the same
          <code>P</code> share it.
        </td>
      </tr>
      <tr>
        <td><code>{`[@pp "F"]{:kanon}`}</code></td>
        <td>a node</td>
        <td>
          The OCaml function <code>F</code> that prints its terms, for the
          <a href="#printers">printers</a> of <code>types.ml</code>, applied to the formatter, then
          to the parameters and the operands of the node:
          <code>{`node Var of var [@pp "Prims.pp_var"]{:kanon}`}</code> needs
          <code>{`F : Format.formatter -> var -> unit{:ocaml}`}</code>. If the node has children
          (values of type <code>t</code> in its parameters or operands), <code>F</code> first takes
          the printer of the terms, and is polymorphic in their type, since it cannot see
          <code>t</code>: <code>{`node Ite : TBool -> TInt -> TInt -> TInt [@pp "F"]{:kanon}`}</code> needs
          <code>{`F : (Format.formatter -> 'a -> unit) -> Format.formatter -> 'a -> 'a -> 'a -> unit{:ocaml}`}</code>,
          and the operands of an n-ary node are an <code>{`'a list{:ocaml}`}</code>.
          <code>F</code> lives in a module that does not depend on the types, such as the
          <code>Prims</code> of another language.
        </td>
      </tr>
    </tbody>
  </table>

  <Heading level={3} id="laws">Laws</Heading>
  <p>
    On an operator, the laws derive the first rules of its <em>rule function</em> (the one whose
    spec is the operator over the function's parameters), in this order, before the rules written by
    hand. They are ordinary rules, generated and proved like the others. Here on <code>Plus</code>,
    <code>And</code> and <code>Not</code>, with the rewrites on whole terms (in
    <code>{`rule not_ : Not v{:kanon}`}</code>, the case of <code>{`[@invol]{:kanon}`}</code> is
    <code>{`not x -> x{:kanon}`}</code>, on the operand <code>v</code>):
  </p>
  <table>
    <thead><tr><th>Law</th><th>Rule</th><th>Rewrite</th></tr></thead>
    <tbody>
      <tr>
        <td><code>{`[@comm]{:kanon}`}</code></td>
        <td>none</td>
        <td>
          The operands commute: the rules match them in either order, the generated OCaml orders
          them by hash-consing tag (<code>{`a && b{:kanon}`}</code> and
          <code>{`b && a{:kanon}`}</code> are the same term), and in Lean one statement that the
          operator commutes proves the arms that swap them.
        </td>
      </tr>
      <tr>
        <td><code>{`[@fold f]{:kanon}`}</code></td>
        <td><code>lits</code>, <code>lit</code></td>
        <td><code>{`Int i1 + Int i2 -> Int (f i1 i2){:kanon}`}</code>, <code>{`not (Bool b) -> Bool (f b){:kanon}`}</code></td>
      </tr>
      <tr>
        <td><code>{`[@fold f lift]{:kanon}`}</code></td>
        <td><code>lits</code>, <code>lit</code></td>
        <td><code>{`Int i1 + Int i2 -> lift (f i1 i2){:kanon}`}</code></td>
      </tr>
      <tr>
        <td><code>{`[@unit c]{:kanon}`}</code></td>
        <td><code>unit_zero</code>, <code>unit_true</code></td>
        <td><code>{`x + 0 -> x{:kanon}`}</code>, <code>{`x && true -> x{:kanon}`}</code></td>
      </tr>
      <tr>
        <td><code>{`[@zero c]{:kanon}`}</code></td>
        <td><code>zero_false</code></td>
        <td><code>{`x && false -> false{:kanon}`}</code></td>
      </tr>
      <tr>
        <td><code>{`[@idem]{:kanon}`}</code></td>
        <td><code>same</code></td>
        <td><code>{`x && x -> x{:kanon}`}</code></td>
      </tr>
      <tr>
        <td><code>{`[@invol]{:kanon}`}</code></td>
        <td><code>not</code>, after the operator</td>
        <td><code>{`not (not x) -> x{:kanon}`}</code></td>
      </tr>
    </tbody>
  </table>
  <ul>
    <li>
      <code>{`[@comm]{:kanon}`}</code>, <code>{`[@unit]{:kanon}`}</code>,
      <code>{`[@zero]{:kanon}`}</code> and <code>{`[@idem]{:kanon}`}</code> apply to binary
      operators, <code>{`[@invol]{:kanon}`}</code> to unary ones.
    </li>
    <li>
      <code>{`[@fold f lift]{:kanon}`}</code>: <code>f : p1 -> … -> a1 -> a2 -> r</code> takes the
      last parameters of the node that it has room for, then the values of the literal operands (the
      arguments of their notations). Its parameters of type <code>ty</code> right before the values
      receive the sorts of the literal operands, in order
      (<code>{`fn z_add (s _ : ty) (l r : int) : int{:kanon}`}</code>).
      <code>{`lift : r -> t{:kanon}`}</code>, a
      function or a node, makes a term of the result. It is optional: by default, it is the node
      of the notation of the type of the result (<code>bool</code> or <code>int</code>), else the
      leaf of one argument of that type. A node is built at the sort that its typing gives, or
      else at the sort of the spec.
    </li>
    <li>
      <code>{`[@unit c]{:kanon}`}</code> and <code>{`[@zero c]{:kanon}`}</code> take a literal,
      <code>0</code>, <code>1</code>, <code>true</code> or <code>false</code>, which the rule
      matches, or a named constant, which it compares, with <code>=</code>, to the constant at the
      sort of the other operand. The rule is named <code>unit_c</code> or <code>zero_c</code>, after
      the literal (<code>unit_zero</code>, <code>unit_one</code>, <code>zero_false</code>, …) or the
      constant. On an operator that does not commute, <code>c</code> is on the right; on one that
      does, on either side. A literal is resolved as in patterns, at the sort of the operands, and
      its term is its <code>constant</code>, or else the node of its notation.
    </li>
  </ul>
  <p>With all-ones, the bitwise and of bit-vectors has a named unit:</p>
  <Code
    code={`constant ones (v) = lit_ones (size v)
constant 0 (v) = lit_zero (size v)

node BvAnd : TBitVector n -> TBitVector n -> TBitVector n [@comm] [@unit ones] [@zero 0]`}
  />
  <p>
    Its rule <code>unit_ones</code> returns <code>x</code> from <code>{`x, y{:kanon}`}</code>, in
    either order, when <code>{`y = lit_ones (size x){:kanon}`}</code>: the constant
    <code>ones</code> at the sort of <code>x</code>.
  </p>

  <Heading level={3} id="on-functions">On functions, rules and patterns</Heading>
  <table>
    <thead><tr><th>Attribute</th><th>On</th><th>Meaning</th></tr></thead>
    <tbody>
      <tr>
        <td><code>{`[@ty_only]{:kanon}`}</code></td>
        <td>a helper of one term (<code>fn</code>), before its <code>=</code></td>
        <td>
          The helper only reads the sort of the term (<code
            >fn size (v : t) : int [@ty_only] = width (type_of v)</code
          >), so that it may be applied to the operands of a commutative spec, as
          <code>type_of</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@ocaml "e"]{:kanon}`}</code></td>
        <td>a <code>prim</code> or an <code>oracle</code>, after its type</td>
        <td>
          The OCaml implementation of the primitive: the expression <code>e</code>, in the scope of
          the types of the language (<code>types.ml</code>), which <code>rules.ml</code> evaluates
          once. The module of <code>{`[@@@ocaml_prims]{:kanon}`}</code> then need not define it, so
          a module whose primitives all have one needs no hand-written OCaml in any language that
          has it; the other modules call them qualified (<code>{`Enc.smt_int z{:kanon}`}</code>). The
          bool module implements its primitives so
          (<code>{`prim v_true : TBool [@ocaml "node (Bool true) TBool"]{:kanon}`}</code>), and its
          oracle with <code>compare_t</code>, the order of the tags of the terms. Lean still defines
          it by hand.
        </td>
      </tr>
      <tr>
        <td><code>{`[@no_lean]{:kanon}`}</code></td>
        <td>a <code>fn</code>, after its result type; a <code>prim</code>, after its type</td>
        <td>
          Generated in OCaml (in every OCaml file), and left out of every Lean file. A function
          that is modelled in Lean (any other helper or rule function, or the typing of a node) may
          not call it; a <code>{`[@no_lean]{:kanon}`}</code> helper may call anything, and the cases
          that <code>extend fn</code> adds to it are not modelled either. Only these functions
          have <a href="#function-values">function values</a> and call the
          <a href="#traversals">traversals</a>. It cannot mark a rule
          function, an oracle, a sort, a node, or a record or a variant type, which are proved or
          modelled; on an abstract type, see <a href="#on-types">above</a>.
          <code>{`[@ty_only]{:kanon}`}</code> combines with it.
        </td>
      </tr>
      <tr>
        <td><code>{`[@total]{:kanon}`}</code></td>
        <td>a <code>fn</code>, after its result type</td>
        <td>
          A per-node function: its body ends with a match on its first term parameter, which must
          have a case for every node of the language (leaf or operator). A catch-all case (<code
            >_</code
          >, a variable, even guarded) is an error, and so is a missing node, listed with all the
          others. The check runs on the final language, after the cases of every <code
            >extend fn</code
          > are added (which append their cases): a module that adds nodes extends the function. A
          case covers a node if it has no guard, and its patterns on the node's arguments and on the
          other scrutinees match anything (<code>Int _</code> does, <code>Int 0</code> does not).
          Combines with <code>{`[@no_lean]{:kanon}`}</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@untyped]{:kanon}`}</code></td>
        <td>a rule function, after its spec</td>
        <td>
          The function also simplifies ill-typed specs: it does not assert the sorts of its
          operands, and the proofs do not assume them.
        </td>
      </tr>
      <tr>
        <td><code>{`[@lean_heartbeats n]{:kanon}`}</code></td>
        <td>a rule function, after its spec</td>
        <td>
          The bound on the heartbeats (Lean's <code>maxHeartbeats</code>, in thousands) of each
          generated proof of its arms, instead of that of the language
          (<code>{`[@@@lean_heartbeats "n"]{:kanon}`}</code>).
        </td>
      </tr>
      <tr>
        <td><code>{`[@lean_proofs "F"]{:kanon}`}</code></td>
        <td>
          a rule function, after its spec, an extensible <code>fn</code>, an <code>extend</code>,
          before <code>=</code>, or a <code>{`[@comm]{:kanon}`}</code> node
        </td>
        <td>
          Its generated proofs import the hand-written <code>R/Proofs/F.lean</code> of its module
          (of root <code>R</code>) instead of <code>R/Proofs.lean</code>, so that editing the
          proofs of another function does not rebuild them (see
          <a href="proving.html#file-proofs">Proofs.lean</a>): those of a function or of an
          <code>extend</code> are in <code>Generated/R/Soundness/M/f.lean</code>, and those of a
          commutativity in <code>Generated/R/Soundness/Comm.lean</code>. A generated file imports the file of
          each of the items that it proves, or <code>R/Proofs.lean</code> for one without it.
          <code>F</code> may contain <code>/</code>: <code>"Bv/Arith"</code> is
          <code>R/Proofs/Bv/Arith.lean</code>.
        </td>
      </tr>
      <tr>
        <td><code>{`[@extensible]{:kanon}`}</code></td>
        <td>a <code>fn</code>, after its result type</td>
        <td>
          Other modules may add cases to it with <code>extend fn</code>, which Lean requires: its
          body is a <code>match</code> that ends with a case that always applies, and each language
          puts its cases together. Its module proves its rules without its body, from what its
          <code>Prims.lean</code> says of it, <code>f.post</code>, which every case proves (as the
          bool module's <code>sure_neq</code>; see <a href="proving.html#modules">Modules</a>). A
          case may call rule functions, oracles and extensible helpers, itself included.
        </td>
      </tr>
      <tr>
        <td><code>{`[@comm]{:kanon}`}</code></td>
        <td>a pattern of a pair</td>
        <td>
          The pattern also matches the components of the pair swapped:
          <code>{`(1, v) [@comm]{:kanon}`}</code> matches both <code>{`1, v{:kanon}`}</code> and
          <code>{`v, 1{:kanon}`}</code>.
        </td>
      </tr>
    </tbody>
  </table>
  <p>
    <code>{`[@ty_only]{:kanon}`}</code> on a rule is an error, and so are the other attributes on
    <code>fn</code>, <code>prim</code> and <code>rule</code> (a rule has
    <code>{`[@untyped]{:kanon}`}</code>, <code>{`[@lean_heartbeats n]{:kanon}`}</code> and
    <code>{`[@lean_proofs "F"]{:kanon}`}</code>, an extensible <code>fn</code>
    <code>{`[@lean_proofs "F"]{:kanon}`}</code>; a <code>{`[@comm]{:kanon}`}</code> node also has
    <code>{`[@lean_proofs "F"]{:kanon}`}</code>).
  </p>

  <Heading level={3} id="floating">Floating attributes</Heading>
  <p>In <code>.knl</code> files, on their own.</p>
  <table>
    <thead><tr><th>Attribute</th><th>Meaning</th></tr></thead>
    <tbody>
      <tr>
        <td><code>{`[@@@ocaml_prims "M"]{:kanon}`}</code></td>
        <td>
          The OCaml module of the primitives, which the generated rules call
          (<code>M.f</code>) and check against their declared types. Required when the language
          has primitives.
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@ocaml_types "M"]{:kanon}`}</code></td>
        <td>
          The OCaml module of the types (<code>types.ml</code> is named after it), which the
          generated rules open. Without it, they must be included where the types are in scope.
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@ocaml_rules "M"]{:kanon}`}</code></td>
        <td>
          The OCaml module of the rules (<code>rules.ml</code> is named after it), which
          <code>typed.ml</code> includes. <code>typed.ml</code> is only written with it.
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@traversals]{:kanon}`}</code></td>
        <td>
          <code>ocaml</code> also generates the <a href="#traversals">traversals</a> of the terms and
          of the sorts.
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@lean_laws]{:kanon}`}</code></td>
        <td>
          The proofs of the module assume the class <code>Laws</code> of its
          <code>Prims.lean</code>, which each language gives in its <code>Typing.lean</code> (see
          <a href="proving.html#laws">What a module needs a language to prove</a>).
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@no_lean]{:kanon}`}</code></td>
        <td>
          Every item of the module is <a href="#on-functions"><code>{`[@no_lean]{:kanon}`}</code></a>,
          as if it were written on each <code>fn</code>, <code>prim</code> and <code>type</code> of
          its <code>.knl</code> and <code>.kn</code>, but not its aliases: the module is OCaml only,
          and Lean has none of it. Its rules, oracles, nodes, sorts, records and variants are then
          errors, and its <code>extend</code> items are as written.
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@lean_root "R"]{:kanon}`}</code></td>
        <td>
          The namespace and directory of the Lean files of the module of the <code>.knl</code>
          (see <a href="proving.html#files">The files</a>). It is a Lean name, identifiers
          separated by dots that are not Lean keywords, and not that of a library: <code>Lean</code>,
          <code>Init</code>, <code>Std</code>, <code>Lake</code> or <code>KanonCore</code>; nor
          <code>KanonBool</code>, in a language that uses the built-in bool module. Without it, those of the language's own
          module, the first file, are under <code>Kanon</code>, and those of another module under
          the root of the language and its name (<code>Kanon.Int</code>). The root of the language's
          own module is that of the language.
        </td>
      </tr>
      <tr>
        <td><code>{`[@@@lean_heartbeats "n"]{:kanon}`}</code></td>
        <td>
          The bound on the heartbeats (Lean's <code>maxHeartbeats</code>, in thousands) of each
          generated proof of an arm or of a law, unless its rule function has
          <code>{`[@lean_heartbeats n]{:kanon}`}</code>: <code>400000</code> by default (twice Lean's
          default). Each proof has its own, so that one that blows up fails fast, naming its arm.
        </td>
      </tr>
    </tbody>
  </table>

  <Heading level={2} id="rules">Rules, terms and patterns</Heading>
  <p>
    The bodies of the <code>.kn</code> files: what a rule function may do, how terms are built, and
    what patterns match.
  </p>

  <Heading level={3} id="rule-cases">Rules</Heading>
  <ul>
    <li>
      A pattern variable may have the name of a parameter of the function and shadow it in its case.
      <code>kanon lean</code> rejects one that has the name of another parameter than the one it matches
      (<code>{`| crossed: v2, v1 -> v1{:kanon}`}</code> in a rule over <code>v1, v2</code>), as the
      statements of the case name the parameters and the pattern variables alike.
    </li>
    <li>
      A case that an earlier case without a guard already matches can never be taken: Kanon leaves
      it out. It does not look into guards, so a case with a guard, or with a repeated variable or
      an integer literal, which are checks too, covers nothing. The generated OCaml enables the
      warning on unused match cases, which would report any it missed.
    </li>
    <li>
      When the spec of a rule is a commutative node over <code>v1, v2</code> (e.g.
      <code>{`And (v1, v2){:kanon}`}</code>), the cases match them in either order, unless the
      pattern is symmetric (the same once swapped, up to renaming) and has no guard, so
      <code>{`| true_: true, x -> x{:kanon}`}</code> covers both <code>{`true && x{:kanon}`}</code>
      and <code>{`x && true{:kanon}`}</code>. The cases must then name the operands rather than use
      <code>v1</code> and <code>v2</code> (other than as the argument of <code>type_of</code> and
      <code>{`[@ty_only]{:kanon}`}</code> helpers).
    </li>
    <li>
      The cases of a rule whose spec is a binary operator may also be written with the operator: in
      <code>{`rule sub : Sub (checked, v1, v2){:kanon}`}</code>,
      <code>{`| sub_sub: l - (l - r) -> r{:kanon}`}</code> stands for
      <code>{`| sub_sub: l, (l - r) -> r{:kanon}`}</code>.
    </li>
    <li>
      The operands of a spec have the sorts that the typing of its node gives them, which the
      generated OCaml asserts on entry to the rule function (the assertion is compiled out with
      <code>-noassert</code>), and the proofs assume. An operand may be annotated with its sort,
      <code>{`(v : TBitVector n){:kanon}`}</code>, to also assert it and bind its variables in the
      rules: <code>{`rule extract : BvExtract (from_, to_, (v : TBitVector sz)){:kanon}`}</code>
      uses <code>sz</code> for the width of <code>v</code>. A rule that also simplifies ill-typed
      specs is marked <code>{`[@untyped]{:kanon}`}</code> after its spec
      (<code>{`rule eq_untyped : Eq (v1, v2) [@untyped]{:kanon}`}</code>), and asserts nothing.
    </li>
  </ul>

  <Heading level={3} id="terms">Terms</Heading>
  <ul>
    <li>
      Nodes build raw terms, without simplification: <code>{`BvNot v{:kanon}`}</code>,
      <code>{`Add (c, l, r){:kanon}`}</code>. Their sort is inferred from their typing: the sort of
      their result when it only depends on their parameters (<code>TBool</code>), else the sort of
      an operand that has the same sort (<code>type_of v</code> for <code>{`BvNot v{:kanon}`}</code>),
      else the result over the sorts of the operands (<code>{`TBitVector (n + m){:kanon}`}</code> for
      <code>{`BvConcat (l, r){:kanon}`}</code>, from the sorts <code>{`TBitVector n{:kanon}`}</code>
      and <code>{`TBitVector m{:kanon}`}</code> of <code>l</code> and <code>r</code>).
    </li>
    <li>
      <code>type_of v</code> is the sort of the term <code>v</code> (<code>v.ty</code> in OCaml).
    </li>
    <li>
      In rule functions, the operands of commutative operators are put in the hash-consing order:
      <code>{`And (v1, v2){:kanon}`}</code> is the node of <code>mk_commut_binop And v1 v2</code>,
      which puts the operand with the smallest tag on the left. A language with commutative
      operators gets this helper and the oracle <code>tag_le</code> (the hash-consing order,
      compiled to a comparison of the tags in OCaml).
    </li>
    <li>
      <code>{`(C x : S args){:kanon}`}</code> builds the node <code>{`C x{:kanon}`}</code> at the
      sort <code>{`S args{:kanon}`}</code>, which its typing must allow: a leaf whose sort its
      arguments do not determine (<code>{`node BitVec of int : TBitVector n{:kanon}`}</code>) is
      built this way.
    </li>
    <li>
      The sort may also be computed: <code>{`(C x : e){:kanon}`}</code>, for any expression
      <code>e</code> of type <code>ty</code> (a variable, a call of a function or of a primitive, or
      a parenthesised expression such as an <code>if</code> or a <code>match</code>), builds
      <code>{`C x{:kanon}`}</code> at the sort <code>e</code>:
      <code>{`(Tuple vs : TTuple (types_of vs)){:kanon}`}</code> (a sort constructor applied to
      arguments, as above), <code>{`(Var x : s){:kanon}`}</code> for a parameter
      <code>{`s : ty{:kanon}`}</code>, <code>{`(Field (i, v) : field_ty v i){:kanon}`}</code>. A
      computed sort is not checked against the typing of <code>C</code>, which the sort-constructor
      form checks for an operator (a leaf has no operands to check), so it is up to the function to
      build <code>C</code> at a sort that its typing allows. In a rule, the Lean spec of the rule is
      built at the sort of the typing of its node, not at the computed sort, and the
      typed interface does not constrain the tag of the result. A constructor-led
      sort is a sort constructor (<code>{`S args{:kanon}`}</code>); <code>{`(C x : t){:kanon}`}</code>
      with the name of a type <code>t</code> is a type annotation. A type annotation
      <code>{`(e : t){:kanon}`}</code> with a parenthesised type or an arrow
      (<code>{`(e : (a * b) list){:kanon}`}</code>) is a syntax error: put the type on a
      <code>let</code>.
    </li>
  </ul>

  <Heading level={3} id="patterns">Patterns</Heading>
  <ul>
    <li>
      Patterns match the kind of a term directly: <code>{`Int z{:kanon}`}</code>,
      <code>{`Add (c, l, r){:kanon}`}</code>. The <a href="#notation">notations</a> of the language
      give literal patterns, which stand for their nodes (<code>true</code>, <code>0</code>,
      <code>#x</code>).
    </li>
    <li>
      A repeated variable matches equal terms (<code>=</code>):
      <code>{`| p, not p -> Bool.v_false{:kanon}`}</code>.
    </li>
    <li>
      The operands of commutative operators match in either order: <code>{`x + #k{:kanon}`}</code>
      also matches <code>{`#k + x{:kanon}`}</code>. The swap is left out when both operands are
      wildcards or variables bound nowhere else and read by no guard, as it matches the same terms.
    </li>
    <li>
      <code>{`p [@comm]{:kanon}`}</code> also matches the components of the pair <code>p</code>
      swapped (the arguments of the rule function): <code>{`(1, v) [@comm]{:kanon}`}</code> matches
      both <code>{`1, v{:kanon}`}</code> and <code>{`v, 1{:kanon}`}</code>.
    </li>
    <li>
      Or-patterns, <code>as</code>, <code>when</code> guards, <code>Some</code>/<code>None</code>,
      lists and partial records (<code>{`{ unsigned = true; _ }{:kanon}`}</code>) are supported. Each
      alternative of an or-pattern is tried in turn, together with the guard.
    </li>
  </ul>

  <Heading level={2} id="commands">Commands</Heading>
  <p>
    <code>kanon ocaml DIR FILE...</code> and <code>kanon lean DIR FILE...</code> read the language
    that the files declare, usually its one <code>.knl</code> file, with the modules it uses (see
    <a href="#use"><code>use</code></a>), and write the generated OCaml and Lean files in
    <code>DIR</code> (see <a href="#write-all">Writing the files</a>). <code>kanon --version</code>
    prints the version of Kanon, and <code>kanon lsp</code> runs the
    <a href="#lsp">language server</a>.
  </p>
  <table>
    <thead><tr><th>File</th><th>Holds</th></tr></thead>
    <tbody>
      <tr>
        <td><code>DIR/Generated/types.ml</code></td>
        <td>
          The OCaml types of the language and its hash-consed terms: a standalone OCaml file that
          only needs Zarith (see <a href="#ocaml">OCaml</a>).
        </td>
      </tr>
      <tr>
        <td><code>DIR/Generated/rules.ml</code></td>
        <td>
          The OCaml rule functions and helpers, which need the types in scope, then the destructors
          and tests of the nodes and the sorts (see <a href="#ocaml">OCaml</a>).
        </td>
      </tr>
      <tr>
        <td><code>DIR/Generated/typed.ml</code></td>
        <td>
          The typed interface of the smart constructors, and its implementation from the rules (see
          <a href="#typed">Typed OCaml</a>).
        </td>
      </tr>
      <tr>
        <td><code>DIR/Generated/tests.ml</code></td>
        <td>OCaml differential tests of the rule functions (see <a href="#tests">Tests</a>).</td>
      </tr>
      <tr>
        <td><code>DIR/Generated/sig.ml</code></td>
        <td>
          With <code>kanon ocaml --sig</code>, alone: the signature of the typed interface of the
          modules, for every language that has them (see <a href="#signature">Signatures of
          modules</a>).
        </td>
      </tr>
      <tr>
        <td><code>DIR/Generated/R/…</code></td>
        <td>
          The Lean files of the model and its proofs, of each root <code>R</code> (see
          <a href="#lean">Lean</a> and the <a href="proving.html">guide</a>).
        </td>
      </tr>
    </tbody>
  </table>
  <p>
    The ppx <code>kanon.ppx_include_file</code> includes the generated OCaml:
    <code>{`[%%include_file "rules.gen.ml"]{:ocaml}`}</code> is the structure of
    <code>rules.gen.ml</code>, a file next to the current one, as
    <code>{`include struct … end{:ocaml}`}</code>, so that it is compiled along with the types it
    needs. A <code>dune</code> rule that runs <code>kanon ocaml</code> into a directory target
    (<code>{`(using directory-targets 0.1)`}</code> in <code>dune-project</code>), and a rule that
    copies each file it needs from <code>gen/Generated/</code> next to the code that uses it,
    give dune the exact files:
  </p>
  <Code
    lang="text"
    code={`(rule
 (deps (glob_files lang/*.kn*))
 (targets (dir gen))
 (action (run kanon ocaml gen lang/lang.knl)))

(rule (copy gen/Generated/rules.ml rules.gen.ml))`}
  />

  <Heading level={3} id="write-all">Writing the files</Heading>
  <p>
    Both commands write the files into <code>Generated</code> directories, which hold nothing
    else: everything in them is generated and belongs to Kanon, and the files that are not
    generated (the hand-written Lean files, your OCaml) are never in one. Kanon <em>deletes</em>
    each directory that it is about to write, with all it holds, then writes its files, so that a
    file of a function, a rule, a module or a root that no longer exists does not stay behind. It
    deletes nothing else.
  </p>
  <ul>
    <li>
      <code>kanon lean</code> writes the Lean files of each root <code>R</code> in
      <code>DIR/Generated/R/</code> (see <a href="#lean">Lean</a>), and the hand-written files of
      the root are in <code>DIR/R/</code>. The directories are those of the roots that the
      language generates, so a root of another language, in the same <code>DIR</code>, is not
      touched: its files are in its own <code>DIR/Generated/R</code>.
    </li>
    <li>
      <code>kanon ocaml</code> writes <code>DIR/Generated/</code> alone: <code>types.ml</code>,
      <code>rules.ml</code>, <code>typed.ml</code> and <code>tests.ml</code>. The file of the
      types, and that of the rules, are named after the OCaml modules of
      <code>{`[@@@ocaml_types "M"]{:kanon}`}</code> and <code>{`[@@@ocaml_rules "M"]{:kanon}`}</code>
      when the language declares them (<code>M</code> in lowercase), as the generated code refers
      to them; <code>typed.ml</code> is only written for a language with
      <code>{`[@@@ocaml_rules]{:kanon}`}</code>, which the typed interface includes; and
      <code>tests.ml</code> opens the module of the rules (<code>Rules</code> if the language
      names none). It needs the rules of the language, in <code>.kn</code> files. It deletes all of
      <code>DIR/Generated</code>, so use different <code>DIR</code>s for the OCaml and the Lean
      files. With <code>--sig</code>, it writes <code>DIR/Generated/sig.ml</code> alone.
    </li>
    <li>
      With <code>--check</code>, nothing is written or deleted: the command fails, on standard
      error, for every file that is missing or differs from what it would write, and for every
      other file under the directories that it would write, whatever its name or first line. It
      passes if and only if they are exactly what the command would write. Kanon's own
      <code>dune</code> rules use it to check the Lean files of the examples.
    </li>
    <li>
      It refuses to write, and deletes nothing, if <code>DIR</code> is not a directory, or if a
      part of the path of a directory that it writes (<code>DIR/Generated</code>,
      <code>DIR/Generated/R</code>) exists and is a symbolic link or not a directory: it follows no
      link, so it only deletes under <code>DIR</code>. A link inside the directories is
      removed, not followed. If <code>DIR</code> does not exist, it is created. The files are all
      generated before anything is deleted, so an error in the language leaves the directory as it
      was.
    </li>
    <li>
      A root does not start with <code>Generated</code> (<code>[@@@lean_root "Generated.A"]</code>
      is an error), the name of the directory of the generated files.
    </li>
  </ul>

  <Heading level={3} id="ocaml">OCaml</Heading>
  <p>
    <code>types.ml</code> has the types of the language, in one recursive
    group, with their Kanon names, and its terms:
  </p>
  <Code lang="ocaml" code={`type t = { kind : kind; ty : ty; tag : int }`} />
  <p>
    where <code>kind</code> has the leaves and the <code>Op1</code>, <code>Op2</code>, … of the
    operators, and <code>ty</code> the sorts. <code>node : kind -> ty -> t</code> hash-conses a term:
    a table of ephemerons, keyed on the kind and the sort of the term, gives the term already
    built, or the new one, with the next tag. <code>equal_x</code> and <code>hash_x</code> compare
    and hash the values of each type: structurally, terms by their tags, and the abstract types with
    their <code>{`[@equal]{:kanon}`}</code> and <code>{`[@hash]{:kanon}`}</code>;
    <code>compare_t</code> orders the terms by their tags. It only needs
    Zarith (<code>int</code> is <code>Z.t</code>), and the standard <code>Iarray</code> (OCaml 5.4)
    if the language has arrays. The table is not safe to use from several OCaml 5 domains at once: a
    known limitation.
  </p>
  <p id="printers">
    <strong>Printers.</strong> <code>types.ml</code> also has the printers
    <code>{`pp : Format.formatter -> t -> unit{:ocaml}`}</code> of the terms,
    <code>{`pp_ty : Format.formatter -> ty -> unit{:ocaml}`}</code> of the sorts, and
    <code>pp_foo</code> of each declared type <code>foo</code>, for every language:
  </p>
  <ul>
    <li>
      a node with a <a href="#on-sorts"><code>{`[@pp "F"]{:kanon}`}</code></a> is printed by
      <code>F</code>;
    </li>
    <li>
      a node of a <a href="#notation">notation</a> is its literal (<code>3</code>,
      <code>true</code>);
    </li>
    <li>
      a node without parameters that has an <code>infix</code> or a <code>prefix</code> operator is
      in its notation, in parentheses: <code>(a + b)</code>, <code>(-a)</code>,
      <code>(not a)</code>. The first declared operator of the node is used. A node with parameters
      has no notation, even if an operator fixes them (<code>Rem(false, a, b)</code>);
    </li>
    <li>
      any other node is its name applied to its parameters, then its operands, and a sort or a
      constructor of a variant its name applied to its arguments: <code>Var(x)</code>,
      <code>Ite(c, a, b)</code>, <code>Distinct([a; b])</code> (the operands of an n-ary node are
      a list), <code>TBitVec(32)</code>; one without arguments is its name alone
      (<code>TInt</code>);
    </li>
    <li>
      the arguments print with <code>Z.pp_print</code> (<code>int</code>), as OCaml booleans,
      lists (<code>[a; b]</code>), arrays (<code>[|a; b|]</code>), options
      (<code>None</code>, <code>Some(a)</code>), tuples (<code>(a, b)</code>) and records
      (<code>{`{ owner = p; offset = 1 }`}</code>), recursively, and the values of an abstract type
      with its <code>{`[@pp]{:kanon}`}</code>, or as <code>&lt;foo&gt;</code> without one.
    </li>
  </ul>
  <p>
    <code>rules.ml</code> has the rule functions and helpers, which need those
    types in scope: included next to them (<code>{`[%%include_file]{:ocaml}`}</code>), or in the
    module of <code>{`[@@@ocaml_types "Lang_types"]{:kanon}`}</code>, which they open. They call the
    primitives in the module of <code>{`[@@@ocaml_prims "Lang_prims"]{:kanon}`}</code>, which they
    check against the declarations (<code>{`module _ : sig … end = Lang_prims{:ocaml}`}</code>), but
    those that have an <code>{`[@ocaml "e"]{:kanon}`}</code>, which they define. On terms,
    <code>=</code> compares their tags.
  </p>
  <p>
    The generated module has the structure of the language: a module per Kanon module, that is per
    file (see <a href="#names">Names and modules</a>), with the plain names: the function
    <code>add</code> of <code>bitvec.kn</code> is <code>Bitvec.add</code>, in the output as a
    program, which calls <code>Lang_rules.Bitvec.add</code>. The generated code calls the standard
    library as <code>Stdlib.Int</code>, <code>Stdlib.Bool</code>, …, so a Kanon module named
    <code>Int</code> or <code>Bool</code> does not hide it. A module has:
  </p>
  <ul>
    <li>its functions: every <code>fn</code> and <code>rule</code> (the zero-parameter ones are values, computed once);</li>
    <li>its primitives, under their plain names;</li>
    <li>
      the function <code>t_foo</code> of each sort <code>TFoo</code> declared in its files
      (<code>t_bitvec</code>: a <code>nat</code> is an <code>int</code>), which makes the sort from
      its arguments. A <code>nat</code> argument of a sort is a width and must be positive: the
      function, and the sort that a rule or a typing builds (<code>{`TBitVector (n + m){:kanon}`}</code>),
      raise <code>Invalid_argument</code> naming the sort and the value for a width that is not. Patterns,
      the destructors and the traversals, which build no new width, check nothing; the constructors
      of the types of the language, which a program may apply itself, are not checked either;
    </li>
    <li>
      the constructor <code>mk_foo</code> of each leaf <code>Foo</code> declared in its files (a node
      without operands, none of whose arguments holds a term), which builds the raw node with
      <code>node</code>: its arguments are those of the node (a <code>nat</code> is an
      <code>int</code>), and it is built at the sort that its typing gives
      (<code>{`mk_int : Z.t -> t{:ocaml}`}</code>). A leaf without a typing, or whose typing does not
      give its sort from its arguments (<code>{`node Lit of int : TBitVec n{:kanon}`}</code>), takes
      its sort last (<code>{`mk_var : var -> ty -> t{:ocaml}`}</code>). It never calls a rule
      function: the smart constructor of a leaf, if it has one, is the rule function;
    </li>
    <li>the destructors of the nodes and sorts declared in its files (below).</li>
  </ul>
  <p>
    The module of <code>{`[@@@ocaml_prims]{:kanon}`}</code> implements the primitives under their
    plain name, whichever module declares them, so two primitives of different modules may not have
    the same name (rename one). The types, <code>node</code>, the terms and the names
    that Kanon provides are not in a module; the destructors are.
  </p>
  <p>
    The functions call each other freely, across modules (an <code>extend</code> calls the functions
    of later modules, and they call back), so they are one recursive group in a module
    <code>Kanon_flat</code>, in the order of their dependencies, under a flat name
    (<code>bitvec_add</code>: the module in lowercase, an underscore, the name; two functions with
    the same flat name are an error); and
    <code>{`module Bitvec = struct let add = Kanon_flat.bitvec_add … end{:ocaml}`}</code> names them.
    A module of <code>Lang_rules</code> is then an alias of the functions of the group: a call of
    <code>Bitvec.add</code> is a direct call of the function, which OCaml inlines when it is small,
    as with flat names. The functions that call the <a href="#traversals">traversals</a> come
    after them: they are in <code>Kanon_flat</code>, which then includes the module of the others,
    <code>Kanon_flat_base</code>, and the traversals between the two. <code>Kanon_flat</code> is not
    for use, and a module cannot be named <code>Kanon_flat</code>, <code>Kanon_flat_base</code>, nor <code>Z</code>, which is Zarith's, nor like the module of
    <code>{`[@@@ocaml_prims]{:kanon}`}</code>, which the tests call once they open the rules.
  </p>
  <p id="destructors">
    <strong>Destructors.</strong> <code>rules.ml</code> has a destructor
    <code>as_foo</code> and a test <code>is_foo</code> for every node and every sort (not the kinds
    that Kanon builds). For the node <code>Foo</code>, <code>as_foo : t -> (args) option</code> gives
    its arguments, as a pattern would bind them: its parameters, then its operands (the list of an
    n-ary node), in a tuple, or alone, or <code>()</code>; <code>is_foo : t -> bool</code> tells
    whether a term is built by <code>Foo</code>. For a sort <code>{`TFoo of nat{:kanon}`}</code>,
    <code>as_tfoo : ty -> int option</code> and <code>is_tfoo</code> read a <code>ty</code>. The name
    is that of the constructor in lowercase (<code>BvAdd</code> gives <code>as_bvadd</code>), in the
    module of the file that declares the node or the sort. A module may not have two items of the
    same name: a function named like a destructor (<code>is_add</code>, in the module of
    <code>Add</code>), like the function of a sort or like the constructor of a leaf
    (<code>mk_int</code>, in the module of <code>Int</code>), or two constructors that differ only
    by their case: these are errors. The prefixes <code>as_</code>, <code>is_</code>,
    <code>mk_</code> and <code>t_</code> keep the generated names apart from each other.
  </p>

  <Heading level={3} id="traversals">Traversals</Heading>
  <p>
    The traversals go <strong>one level</strong> deep: each calls <code>f</code> on the
    <em>direct</em> children of a term (whatever nodes they are, not only leaves) and does not
    recurse. The recursion is up to <code>f</code>.
  </p>
  <p>
    With <code>{`[@@@traversals]{:kanon}`}</code>, <code>kanon ocaml</code> also generates
    these functions for the terms and the sorts, with one case per node and per sort constructor,
    including those added by later modules. They are top-level functions of the rules module
    (<code>Lang_rules.map_children</code>), on which a host writes what Kanon does not know of:
    free variables, substitution, evaluation, search.
  </p>
  <Code
    lang="ocaml"
    code={`val map_children : (t -> t) -> t -> t
val iter_children : (t -> unit) -> t -> unit
val exists_child : (t -> bool) -> t -> bool
val for_all_child : (t -> bool) -> t -> bool
val fold_map_children : ('a -> t -> t * 'a) -> 'a -> t -> t * 'a
val resimplify : t -> t
val map_ty_children : (ty -> ty) -> ty -> ty
(* iter_ty_children, exists_ty_child, for_all_ty_child *)`}
  />
  <p>
    A recursive operation calls itself through them. A host handles binders, which Kanon does not
    know of, by matching them before it delegates to <code>map_children</code>:
  </p>
  <Code
    lang="ocaml"
    code={`(* x replaced by e everywhere *)
let rec subst x e t =
  match t.kind with
  | Var y when y = x -> e
  | _ -> map_children (subst x e) t

(* the same, where Lam (y, body) binds y in body: a Lam that binds x is kept *)
let rec subst x e t =
  match t.kind with
  | Var y when y = x -> e
  | Lam (y, _) when y = x -> t
  | _ -> map_children (subst x e) t`}
  />
  <ul>
    <li>
      The <em>children</em> of a node are the values of type <code>t</code> in its parameters and
      operands, left to right: directly, in a list, an array, an option or a tuple, and in a record
      or variant of the language (its fields or constructor arguments, in order, through a generated
      <code>kanon__map_block</code>, …). Values of abstract types have no children. The children of
      a sort are the values of type <code>ty</code> in its arguments, in the same shapes.
    </li>
    <li>
      <code>iter_children f v</code> calls <code>f</code> on each direct child, in order.
      <code>exists_child f v</code> stops at the first child where <code>f</code> is true, and
      <code>for_all_child f v</code> at the first where it is false.
    </li>
    <li>
      <code>map_children f v</code> applies <code>f</code> to each direct child once, in order. If every
      result is physically equal (<code>==</code>) to its child, it returns <code>v</code> itself:
      nothing is rebuilt or allocated, and no smart constructor is called. Otherwise it rebuilds the
      node with <code>kanon__rebuild_C</code>: through its <em>smart constructor</em> if a rule
      function has the node as its spec, else as the raw node, at the sort that its typing gives (<a
        href="#declarations">node</a>), or at the sort of <code>v</code> if it has none. A term
      without children is its own <code>map_children</code>.
    </li>
    <li>
      <code>fold_map_children f acc v</code> is <code>map_children</code> with an accumulator:
      <code>f acc c</code> returns the new child and the next accumulator, threaded through the
      children in order, and the last one is returned with the term. The term is <code>v</code>
      itself, or rebuilt, as by <code>map_children</code>.
    </li>
    <li>
      <code>resimplify v</code> calls the smart constructor of the node of <code>v</code> on its
      arguments (<code>kanon__rebuild_C</code>), whether or not it has children, and returns
      <code>v</code> if the node has none. It goes one level deep: the children are not
      resimplified.
    </li>
    <li>
      The searches have no exception handler, so they compose with the host's recursion: <code>{`let rec has_var v = is_var v || exists_child has_var v{:ocaml}`}</code>.
      To leave a traversal early, the host raises its own exception.
    </li>
    <li>
      <code>{`[@no_lean]{:kanon}`}</code> functions call <code>map_children</code>,
      <code>exists_child</code>, <code>for_all_child</code>, <code>resimplify</code>,
      <code>map_ty_children</code>, <code>exists_ty_child</code> and <code>for_all_ty_child</code>,
      which are built in, with the types above (<code>t -> t</code> is a
      <a href="#function-values">function type</a>), but not <code>iter_children</code>,
      <code>iter_ty_children</code> and <code>fold_map_children</code>, which have no use in Kanon or
      need a type variable: a simplification that rebuilds a term from its simplified children is
      <code>{`let v' = map_children simplify v in if v' = v then resimplify v else v'{:kanon}`}</code>.
      Without <code>{`[@@@traversals]{:kanon}`}</code>, they are an error.
    </li>
    <li>
      They are OCaml only: nothing is generated for Lean, and the typed interface has them on
      terms and sorts without tags (<code>{`map_children : (raw -> raw) -> raw -> raw{:ocaml}`}</code>).
      <a href="https://github.com/N1ark/kanon/tree/main/examples/traversals"><code>examples/traversals</code></a>
      has nodes with children of every shape; its OCaml is compiled and run by the tests. It has
      no Lean files (a typing that calls a function is not in Lean).
    </li>
  </ul>
  <p>
    For example, this language, whose rules have a smart constructor for <code>Add</code>
    (<code>{`rule add : Add (v1, v2){:kanon}`}</code>, which drops a zero):
  </p>
  <Code
    code={`[@@@traversals]
use "rules"
sort TInt
node Int of int : TInt
notation Int
node Add : TInt -> TInt -> TInt [@unit 0]
node Sum of t list : TInt`}
  />
  <p>
    the generated traversals are as follows, where <code>kanon__rebuild_Add</code> is the smart
    constructor <code>Rules.add</code>, and <code>kanon__rebuild_Sum</code> the raw node at
    <code>TInt</code>:
  </p>
  <Code
    lang="ocaml"
    code={`let rec kanon__list_map f l =
  match l with
  | [] -> l
  | x :: r ->
      let y = f x in
      let s = kanon__list_map f r in
      if y == x && s == r then l else y :: s

(** One level: [f] on each direct child, in order; does not recurse. [v] itself if [f] returns every child unchanged ([==]), else [v] rebuilt. *)
let map_children (f : t -> t) (v : t) : t =
  match v with
  | { kind = Sum (p1); _ } ->
      let y_p1 = (kanon__list_map f) p1 in
      if y_p1 == p1 then v else kanon__rebuild_Sum y_p1
  | { kind = Op2 (Add, x1, x2); _ } ->
      let y_x1 = f x1 in
      let y_x2 = f x2 in
      if y_x1 == x1 && y_x2 == x2 then v else kanon__rebuild_Add y_x1 y_x2
  | _ -> v

(** One level: [f] on each direct child, in order; does not recurse. *)
let iter_children (f : t -> unit) (v : t) : unit =
  match v with
  | { kind = Sum (p1); _ } ->
      (List.iter f) p1
  | { kind = Op2 (Add, x1, x2); _ } ->
      f x1; f x2
  | _ -> ()

(** One level: whether [f] holds for a direct child, from the left; does not recurse. *)
let exists_child (f : t -> bool) (v : t) : bool =
  match v with
  | { kind = Sum (p1); _ } ->
      (List.exists f) p1
  | { kind = Op2 (Add, x1, x2); _ } ->
      f x1 || f x2
  | _ -> false`}
  />

  <Heading level={3} id="typed">Typed OCaml</Heading>
  <p>
    <code>kanon ocaml</code> generates the typed interface of the language, in
    <code>typed.ml</code>, for a language that names the module of its rules.
    The terms of the generated OCaml are all of one type, <code>t</code>: nothing stops
    <code>Bitvec.add</code> from being applied to a boolean, but for the assertions on its entry. In
    the typed interface a term is a <code>'a t</code>, where <code>'a</code> is a <em>tag</em>, a
    polymorphic variant that says what Kanon knows of the term, and OCaml rejects the ill-kinded
    calls. The tag is a phantom type: it is only in the type, and a typed term is the same value as
    the untyped one, at no cost. The tags come from the sorts, and the subsorts refine them. For
  </p>
  <Code
    code={`sort TBitVec of nat
subsort TNonzero of nat : TBitVec n
node Add of checked (c) : TBitVec n -> TBitVec n -> TBitVec n
node Div : TBitVec n -> TNonzero n -> TBitVec n`}
  />
  <p>
    the rule functions <code>add</code> and <code>div</code> of <code>Add</code> and
    <code>Div</code>, in a file <code>bitvec.knl</code> and <code>bitvec.kn</code>, give:
  </p>
  <Code
    lang="ocaml"
    code={`module Tag : sig
  type tnonzero = [ \`TNonzero ]
  type tbitvec = [ \`TBitVec | tnonzero ]
end

module type S = sig
  type +'a t
  (* ... *)
  module Bitvec : sig
    val t_bitvec : int -> [> Tag.tbitvec ] ty
    val add : checked -> [< Tag.tbitvec ] t -> [< Tag.tbitvec ] t -> [> Tag.tbitvec ] t
    val div : [< Tag.tbitvec ] t -> [< Tag.tnonzero ] t -> [> Tag.tbitvec ] t
  end
end`}
  />
  <p>What is generated, in the file, for the language (nothing is a functor):</p>
  <ul>
    <li>
      <code>Tag</code> has a tag type per sort and per subsort: the lowercase name of its
      constructor, the variant of that name (<code>{`\`TNonzero`}</code>), and for a sort, the tag
      types of its subsorts too (<code>tbitvec</code>). So an operand
      <code>[&lt; Tag.tbitvec ] t</code> accepts any bit-vector, including a non-zero one
      (<code>[&gt; Tag.tnonzero ] t</code>), and an operand <code>[&lt; Tag.tnonzero ] t</code> only
      one that is known to be non-zero. Two sorts or subsorts that differ by their case have the same
      tag type: an error. The tag types are plain polymorphic variant types, so that a program may
      join them to make groups of tags of its own:
      <code>{`type scalar = [ Tag.tbitvec | Tag.tfloat ]{:ocaml}`}</code>, and
      <code>{`([< scalar ] as 'a) t{:ocaml}`}</code> for a function over them.
    </li>
    <li>
      A term has the tag that its typing gives: a result is <code>[&gt; tag ] t</code> (the result of
      <code>add</code> is a <code>tbitvec</code>, which is not known to be non-zero), and an operand
      <code>[&lt; tag ] t</code>. A subsort is trusted: nothing proves it, and <code>cast</code> gives
      a term the tag that it needs (<code>{`Bitvec.div x (cast y){:ocaml}`}</code>). The width, and
      other values of a sort, are erased: Kanon does not check them. A sort variable
      (<code>Eq</code>, <code>Ite</code>, <code>Distinct</code>) is shared by the operands and the
      result, as <code>'a t</code>. A node without a typing has any tag, <code>_ t</code>.
    </li>
    <li>
      <code>module type S</code>, the signature, with the types of the language and, for
      <code>'a t</code> and the sorts <code>'a ty</code>, the escape hatches:
      <code>untyped : 'a t -> raw</code> forgets the tag (<code>raw</code> is the term <code>t</code>
      of the types of the language), <code>type_ : raw -> 'a t</code> trusts one and
      <code>cast : 'a t -> 'b t</code> changes it, and <code>untype_type</code> and
      <code>type_type</code> do the same for the sorts. They are the identity at run time.
      <code>{`type_of : 'a t -> 'a ty{:ocaml}`}</code> is the sort of a term, and
      <code>{`equal : 'a t -> 'b t -> bool{:ocaml}`}</code>, <code>compare</code> and
      <code>hash</code> those of the hash-consed terms, by their tags (<code>equal_t</code>,
      <code>compare_t</code> and <code>hash_t</code> of <code>types.ml</code>).
      <code>{`pp : Format.formatter -> 'a t -> unit{:ocaml}`}</code> and
      <code>pp_ty</code> are the <a href="#printers">printers</a> of <code>types.ml</code>. With
      <code>{`[@@@traversals]{:kanon}`}</code>, the <a href="#traversals">traversals</a> follow, on
      <code>raw</code> and <code>raw_ty</code>. Then a module per Kanon module, with:
      <ul>
        <li>
          a <code>val t_s</code> per sort (not subsort), which makes the sorts of its terms from its
          arguments, which are those of its constructor (a <code>nat</code> is an <code>int</code>);
        </li>
        <li>
          the constructor <code>mk_foo</code> of each leaf <code>Foo</code> (see <a
            href="#ocaml">above</a>), with the tag of its typing:
          <code>{`val mk_int : Z.t -> [> Tag.tint ] t{:ocaml}`}</code>. One that takes its sort
          gives the term the tag of the sort: <code>{`val mk_var : var -> 'a ty -> 'a t{:ocaml}`}</code>
          for a leaf without a typing, and
          <code>{`val mk_lit : Z.t -> ([< Tag.tbitvec ] as 'a) ty -> 'a t{:ocaml}`}</code> for
          <code>{`node Lit of int : TBitVec n{:kanon}`}</code>;
        </li>
        <li>
          a <code>val</code> per primitive whose result is annotated with a sort, with its tag
          (<code>{`val v_true : [> Tag.tbool ] t{:ocaml}`}</code>);
        </li>
        <li>
          a <code>val</code> per rule function, named after it, for the node that is its spec. A node
          with operands that no rule function is the spec of has none. The parameters of a rule function have the types that it declares,
          which are those of the generated rules (a <code>nat</code> or an <code>int</code> is a
          <code>Z.t</code>), then come the operands, and the result. Types of the language are those
          of <code>types.ml</code>, opened from <code>{`[@@@ocaml_types]{:kanon}`}</code>, or else
          in scope. The docs of the rule function or the node are carried onto the
          <code>val</code>;
        </li>
        <li>
          the destructors of <code>rules.ml</code> (see <a href="#destructors">above</a>):
          <code>as_foo : _ t -> (args) option</code>, whose operands are <code>[&gt; tag ] t</code>
          (the tags of the typing of <code>Foo</code>), and <code>is_foo : _ t -> bool</code>, for
          every node, and <code>as_tfoo</code>, <code>is_tfoo</code> for every sort (not subsort), on
          <code>_ ty</code>;
        </li>
        <li>
          a <code>val</code> for a <code>fn</code> whose result is annotated with a sort
          (<code>{`fn wrapping_add (a b : TBitVector n) : TBitVector n{:kanon}`}</code>), in the order
          of its parameters, with the tag of the sort of each annotated parameter
          (<code>[&lt; Tag.tbitvector ] t</code>), any tag for the other terms, the types of the
          others (<code>Z.t</code> for an <code>int</code>), and the tag of its result sort
          (<code>[&gt; Tag.tbitvector ] t</code>):
          <code>val wrapping_add : [&lt; Tag.tbitvector ] t -&gt; [&lt; Tag.tbitvector ] t -&gt; [&gt; Tag.tbitvector ] t</code>,
          implemented by <code>Rules.Bitvec.wrapping_add</code>, of the rules module. So a derived
          helper (<code>wrapping_add</code>, with a rule function <code>add</code> that receives the
          flags) is in the interface with the right tags, defined in Kanon, and the tag of its result
          is trusted, as the subsorts are: the generated rules assert the sort, not the subsort;
        </li>
        <li>
          a <code>val</code> for any other <code>fn</code> or primitive, of its types, where a
          parameter that is a term has any tag and a sort is <code>_ ty</code>
          (<code>{`val encode : _ t -> sexp{:ocaml}`}</code>), and the terms of its result, and those
          of a <a href="#function-values">function type</a>, are <code>raw</code>, since Kanon knows
          no tag of theirs: <code>{`val simplify : (raw -> bool option) -> _ t -> raw{:ocaml}`}</code>.
        </li>
      </ul>
    </li>
    <li>
      A sort that is a parameter (<code>ty</code>) is a <code>raw_ty</code>, since its tag is not
      known, and a term that is a parameter and not an operand (the body of
      <code>{`Exists of (var * ty) list * t{:kanon}`}</code>) is <code>_ t</code>: any tag. A rule
      function has a <code>val</code> whatever its spec. When the spec is a node over the parameters
      of the function, it is typed as the node, but for the operands of an
      <code>{`[@untyped]{:kanon}`}</code> rule, which have any tags
      (<code>{`val eq_untyped : _ t -> _ t -> [> Tag.tbool ] t{:ocaml}`}</code>). Otherwise it is
      typed by the outermost node of the
      spec: the result has its tag, a parameter that is one of its operands has the tag of that
      operand, and any other parameter has any tag, <code>_ t</code>; a spec that is not a node (a
      call of a function) has any tag everywhere. For instance
      <code>{`rule to_bool (v : t) : Not (Eq (v, zero (size v))){:kanon}`}</code> is
      <code>_ t -> [&gt; tbool ] t</code>.
    </li>
    <li>
      <code>module Derived</code>, the implementation of <code>S</code>: <code>include Lang_rules</code>,
      the module that names <code>{`[@@@ocaml_rules "Lang_rules"]{:kanon}`}</code> (required: the
      file <code>rules.ml</code> of <code>kanon ocaml</code>), which already has the modules of <code>S</code> with
      their functions, the functions of the sorts and the destructors under the same names, and the
      phantom types, the escape hatches, <code>type_of</code>, the equality, order and hash, and the
      printers (aliases of those of <code>types.ml</code>), which are all that <code>Derived</code> adds. In
      <code>Derived</code>, <code>{`type 'a t = raw{:ocaml}`}</code> is visible, so that the rules
      have the types of <code>S</code>; <code>S</code> hides it, since a visible equality would make
      every tag the same type, and OCaml would accept the division by a bit-vector that is not known
      to be non-zero. The generated file checks <code>S</code> against the rules at compile time
      (<code>{`module _ : S = Derived{:ocaml}`}</code>). <code>S</code> is thus a module type that the
      rules module satisfies, once its types are given a phantom parameter; the rules have no tags,
      and what is not in <code>S</code> (the functions that return untyped terms) is simply not
      exported. There is no functor, so that the escape hatches, which are
      <code>{`let[@inline] f x = x{:ocaml}`}</code>, are known functions to the compiler.
    </li>
  </ul>
  <p>
    The module of a <code>val</code> is that of the Kanon module of its declaration: the file of the
    rule function, the sort or the node, without its extension and with a capital, in
    <code>S</code>, in <code>Derived</code> and in the rules. A module that declares none of them has
    no module in the interface. <code>Tag</code>, <code>S</code>, <code>Derived</code> and
    <code>Kanon_flat</code> are the names of generated modules: a file may not have them. The tags,
    which are not tied to a module, are all in <code>Tag</code>.
  </p>
  <p>
    A program adds its own layers on top of <code>Derived</code> (labelled arguments, a nesting of
    its own, groups of tags), with <code>type_</code> for the terms that it builds from the types:
  </p>
  <Code
    lang="ocaml"
    code={`module Typed = struct
  include (Lang_typed.Derived : Lang_typed.S)

  module Bitvec = struct
    include Bitvec

    let bv_of_int i n : [> Lang_typed.Tag.tbitvec ] t = mk_bitvec (Z.of_int i) n
  end
end`}
  />
  <p>
    The constraint <code>(Derived : S)</code> makes the types abstract (<code>type +'a t</code>):
    OCaml checks the rest of the program against the interface <code>S</code>.
  </p>

  <Heading level={3} id="signature">Signatures of modules</Heading>
  <p>
    Host code written for some modules (a solver, an evaluator) is reused by every language that
    has them, as a functor over the signature of their typed interface.
    <code>kanon ocaml --sig DIR FILE...</code> writes it in <code>DIR/Generated/sig.ml</code>, from
    files that use the modules, with the modules that they use: usually a skeleton, a
    <code>.knl</code> file with only <code>use</code>s, and
    <code>{`[@@@traversals]{:kanon}`}</code> for the traversals. It has <code>Tag</code> and
    <code>S</code>, printed as those of <code>typed.ml</code>, but standalone: no module of a
    language is named.
  </p>
  <ul>
    <li>
      <code>raw</code>, <code>raw_ty</code>, <code>'a t</code> and <code>'a ty</code> are abstract;
    </li>
    <li>
      an abstract type is its <code>{`[@ocaml]{:kanon}`}</code> type
      (<code>{`val mk_var : string -> 'a ty -> 'a t{:ocaml}`}</code>), which must be valid where
      the signature is used;
    </li>
    <li>
      a record or a variant is an abstract type of <code>S</code>
      (<code>type checked</code>), which the <code>S</code> of <code>typed.ml</code> declares as
      that of the types (<code>type nonrec checked = checked</code>).
    </li>
  </ul>
  <p>
    So the <code>S</code> of a language that has the modules, and maybe more, satisfies it:
    <code>{`module Solver (L : Sig.S) = struct … end{:ocaml}`}</code> applies to
    <code>Typed.Derived</code> of each language. A language that adds subsorts to a sort of the
    modules does not, as their tag types differ.
    <a href="https://github.com/N1ark/kanon/tree/main/examples/two_langs"><code>examples/two_langs</code></a>
    runs host code over the signature of the bool and num modules on two languages.
  </p>
  <Code
    lang="text"
    code={`(rule
 (deps (glob_files lib/*.kn*))
 (targets (dir gen_sig))
 (action (run kanon ocaml --sig gen_sig lib/modules.knl)))

(rule (copy gen_sig/Generated/sig.ml language.ml))`}
  />

  <Heading level={3} id="tests">Tests</Heading>
  <p>
    <code>tests.ml</code>, written by <code>kanon ocaml</code>, has, for every rule function, its spec, a call to it and the
    name of the rule that fires, from random arguments, to be compared by evaluation (Soteria's
    <code>soteria/tests/bv_rules/</code> does so for <code>Bv_values</code>). Every rule function is
    listed with its rules, qualified by its module, including one whose spec annotates the sort of an
    operand (<code>{`(v : TBv sz){:kanon}`}</code>): the generated test checks the sorts first, and
    fails an assertion on operands of the wrong sort, so that the harness draws others (the generator
    itself knows nothing of sorts). A rule function takes terms, so there is no array to draw.
  </p>

  <Heading level={3} id="lean">Lean</Heading>
  <p>
    The Lean files (see <a href="proving.html#files">the files</a> of the guide for what each one
    holds) of each module are generated in the namespace <code>R</code> of its root (see
    <a href="#floating"><code>{`[@@@lean_root "R"]{:kanon}`}</code></a>), as the modules
    <code>Generated.R.…</code> of a Lake library whose sources are in a directory <code>DIR</code>,
    and so are those of the language, under its root. <code>kanon lean DIR lang.knl</code>
    clears <code>DIR/Generated/R</code> and writes them there, as
    <code>DIR/Generated/R/….lean</code> (see <a href="#write-all">Writing the files</a>);
    <code>kanon lean --check DIR lang.knl</code> writes nothing, and fails if a file of
    <code>Generated/R</code> is missing, differs or is stale. The hand-written files are in
    <code>DIR/R</code> (<code>R.Sem</code>, <code>R.Proofs</code>…), beside <code>DIR/Generated</code>.
    A Lake library lists the globs of both: <code>{`globs = ["R.+", "Generated.R.+"]`}</code>.
    It does not write those of the bool module, which are in Kanon's library
    (<code>KanonBool</code>). A module uses the modules whose declarations it mentions and those it
    <code>use</code>s, which must not use it. The files are:
  </p>
  <table>
    <thead><tr><th>Files</th><th>Hold</th></tr></thead>
    <tbody>
      <tr><td><code>Types.lean</code></td><td>the data types of each module that has some</td></tr>
      <tr>
        <td><code>Node.lean</code>, <code>Lang.lean</code></td>
        <td>
          its sorts <code>Srt</code> and nodes <code>Node T</code>, and their typing, the classes
          <code>Lang</code> and <code>Typed</code>, of each module with nodes or sorts
        </td>
      </tr>
      <tr>
        <td>
          <code>Model.lean</code>, <code>Lift.lean</code>, <code>Statements/</code>,
          <code>Soundness/</code>, <code>Soundness.lean</code>
        </td>
        <td>
          <code>Model.lean</code> (<code>Ops</code>, the helpers, the specs, the rules,
          <code>Ops.Sound</code>), <code>Lift.lean</code> (the lifting lemmas),
          <code>Statements/Comm.lean</code> and <code>Soundness/Comm.lean</code> (the
          commutativity of its nodes, and its proof), <code>Statements/M/f.lean</code> and
          <code>Soundness/M/f.lean</code> for each function <code>M.f</code> whose arms or cases
          it proves (their statements; their proofs, and the rules from their arms) and
          <code>Soundness.lean</code> (which imports them) of each module with rules or helpers
        </td>
      </tr>
      <tr>
        <td><code>Syntax.lean</code>, <code>Semantics.lean</code>, <code>Rules.lean</code></td>
        <td>
          <code>Syntax.lean</code> (<code>Ty</code> and <code>Term</code>),
          <code>Semantics.lean</code> (<code>WT</code>, <code>ev</code>, <code>sem</code> and the
          <code>Lang</code> instances) and <code>Rules.lean</code> (the rule functions,
          <code>opsN</code> and <code>opsN_sound</code>) of the language
        </td>
      </tr>
    </tbody>
  </table>
  <p>
    A module's <code>Lang.lean</code> imports its hand-written <code>Sem.lean</code>, its
    <code>Model.lean</code> its <code>Prims.lean</code>, and the files under its
    <code>Soundness/</code> its <code>Proofs.lean</code> (which imports the statements it proves,
    <code>Statements/M/f.lean</code>, and where an <code>{`@[kanon_arm]{:lean}`}</code> theorem replaces the
    default proof of its statement), when they exist; the language's <code>Semantics.lean</code>
    imports its <code>Val.lean</code>, and its <code>Rules.lean</code> its <code>Typing.lean</code>.
    Their conventions:
  </p>
  <ul>
    <li>
      The nodes of a module are <code>Node T</code>, over the terms <code>T</code> of a language,
      and its sorts <code>Srt</code>; those that take sorts are <code>Node Ty T</code> and
      <code>Srt Ty</code>, over the sorts <code>Ty</code> of a language; in its files, <code>{`mk (.Plus a b) t{:lean}`}</code> is the
      term of a node, <code>proj e</code> the node of a term (if it is one of the module's),
      <code>sort s</code> a sort, and <code>Node.wt</code> the typing of the nodes. The terms of the
      language are a node of a module at a sort (<code>{`.int (.Plus a b) t{:lean}`}</code>).
    </li>
    <li>
      In the typing of a node (<code>Node.wt</code>), a variable that is the <code>nat</code>
      argument of a sort (<code>n</code> in <code>{`TBitVector n{:kanon}`}</code>) is a width, which Lean
      requires to be positive: <code>{`∃ n : Int, 0 < n ∧ …{:lean}`}</code>, or <code>0 &lt; n</code>
      for an argument of the node, whatever the <code>when</code> condition of the typing says.
      The OCaml enforces it too (see <a href="#ocaml">OCaml</a>): the proofs are about terms of
      positive widths, which are all that the generated code builds. A width that the typing
      computes (<code>{`TBitVector (hi - lo + 1){:kanon}`}</code>) is not required to be positive in Lean,
      only checked by the OCaml.
    </li>
    <li>
      Functions are in the namespace of their module (see <a href="#names">Names and modules</a>): the
      function <code>add</code> of <code>Bitvec</code> is <code>R.Bitvec.add</code>, its rules
      <code>Bitvec.add.r_zero</code>, its spec <code>Bitvec.add.spec</code> and, in the language, its
      step <code>Bitvec.add.step</code>. The fields of the structures (<code>Ops</code>,
      <code>Ops.Sound</code>), which cannot have a dot, have the flat name,
      <code>bitvec_add</code> (<code>O.bitvec_add</code>, and <code>O.word_wsum</code> for the oracle
      <code>wsum</code> of the module <code>Word</code>), and the primitives their plain name.
    </li>
    <li>
      The generated files use some names themselves, which are not supported in Lean as other
      names: the parameters of a rule function may not be <code>h</code>, <code>hO</code>,
      <code>res</code> or <code>sem</code>, nor the arguments of a node <code>f</code>, <code>y</code>,
      <code>ev</code>, <code>evList</code> or <code>allList</code>, no node may be named
      <code>All</code>, <code>Rel</code>, <code>Node</code> or <code>Lang</code>, and a module
      <code>List</code> may not have nodes with lists of terms. A data type may not have the Lean
      name of a declaration that shares its namespace: <code>Srt</code>, <code>Typed</code>,
      <code>Lang</code> and <code>Values</code> in a module with sorts or nodes,
      <code>Ops</code>, <code>Term</code> and <code>Refines</code> in a module with a model,
      <code>Ty</code>, <code>Val</code> and <code>Env</code> in the language's own module,
      <code>Dom</code>, <code>Embed</code>, <code>NodeEmbed</code>, <code>OpsBase</code>,
      <code>Refinement</code> and <code>Sem</code> in the root <code>Kanon</code>, nor
      <code>DecidableEq</code>, <code>Repr</code>, <code>Inhabited</code>, <code>Prop</code>,
      <code>Type</code> or <code>Sort</code> (<code>{`[@lean "N"]{:kanon}`}</code> gives it another
      name); the functions of a module of the same name as a record type may not have the names
      of its fields. A variable may not be named <code>decide</code>, <code>some</code>,
      <code>none</code>, <code>whenSome</code>, <code>firstSome</code>, <code>arrayLength</code>,
      <code>arrayGet</code> or <code>arraySet</code>, which the generated expressions apply. The names that Lean reserves
      (<code>exists</code>, <code>at</code>, <code>from</code>, …) are quoted.
    </li>
    <li>
      The arrays of the language are Lean's <code>Array</code>, and their operations
      (<code>arrayLength</code>, <code>arrayGet</code>, <code>arraySet</code>) are defined, with their
      lemmas (reading after a set, lengths, the conversions to and from lists), in
      <code>KanonCore.Array</code>.
    </li>
    <li>
      An <em>arm</em> is one case of a rule, after expanding its or-patterns and the swaps of
      commutative operands; its statement is over the variables of its pattern, with its guard as a
      hypothesis (<code>f.r_name.arm.Stmt</code>). An arm is named after the choices that produced
      it, so that reordering patterns does not rename it: the head constructor (or operator) of each
      or-pattern branch taken, with an index when both branches have the same head
      (<code>lt_leq</code>, <code>lt1</code>), and <code>swap</code> for a swap (numbered when there
      are several), prefixed by <code>cN</code> when the rule has several cases; an arm with no choice
      is <code>main</code>.
    </li>
    <li>
      An arm that only swaps commutative operands is proved from the unswapped one, if its guard and
      body do not depend on the swaps: by the commutativity of the operators swapped
      (<code>Plus.comm.ok</code>), with <code>kanon_congr</code> for the operands swapped below
      the spec (and for the sort of a spec that is that of an operand, <code>type_of v1</code>, which
      its typing makes equal to that of the other one, by <code>kanon_congr_side</code>). Its body
      may use the swapped terms through their sorts (<code>{`[@ty_only]{:kanon}`}</code> helpers),
      and as operands of the raw nodes that it returns, under its conditionals and
      <code>let</code>s: its body is then refined by that of the unswapped arm by
      <code>Refinement.ite_congr</code> and <code>kanon_comm</code>.
    </li>
    <li>
      Each generated proof of an arm (or of a law, or of a postcondition) is preceded by
      <code>set_option maxHeartbeats n in</code>, from
      <code>{`[@lean_heartbeats n]{:kanon}`}</code> and
      <code>{`[@@@lean_heartbeats "n"]{:kanon}`}</code>.
    </li>
    <li>
      Subsorts are erased in the types and typings, and have a meaning in the statements only through
      <a href="#on-sorts"><code>{`[@lean "P"]{:kanon}`}</code></a>: <code>{`R.P : S.Term → Prop{:lean}`}</code>
      is written by hand, in the <code>Prims.lean</code> of the module
      (<code>{`def Nonzero (e : S.Term) : Prop := ∀ ρ z, S.eval ρ e = some (Values.vint.inj z) → z ≠ 0{:lean}`}</code>).
      A subsort without it assumes and proves nothing. Kanon trusts the subsorts everywhere else, so
      what <code>P</code> says is only checked by what proves the results of the rule functions. A
      rule function whose spec is a node with an operand <code>v</code> at a subsort position is
      stated for the terms that satisfy <code>P</code>: <code>Nonzero v →</code> before the guard of
      its rules and arms, in <code>Ops.Sound</code>, and in its lifting lemma, where it is on the
      arguments of the call. The elements of a list of operands each satisfy it
      (<code>∀ y ∈ vs, P y</code>). One whose node has a subsort for its result must prove that what
      it returns, a rule or, when none fires, its spec, satisfies <code>P</code>:
      <code>Generated/R/Statements/M/f.lean</code> states <code>f.r.arm.post.Stmt</code> for each arm and
      <code>f.spec_post.Stmt</code>, which <code>kanon_proof%</code> proves from a hand-written
      proof (<code>{`@[kanon_arm] theorem … : f.spec_post.Stmt{:lean}`}</code>) or the
      <code>kanon_tactic</code> of <code>f</code>, else <code>kanon_auto</code>; they are fields
      of <code>Ops.Sound</code> (<code>f_post</code>), which the rules that call <code>f</code>
      may use.
    </li>
  </ul>

  <Heading level={2} id="bitvectors">Example: bit-vectors</Heading>
  <p>
    The literals of bit-vectors carry their unsigned integer, and their width is in their sort.
    The folds receive the sorts of the literals, and a helper builds a literal at an explicit
    sort:
  </p>
  <Code
    code={`node BitVec of int : TBitVector n
notation BitVec
sort TBitVector of nat [@get size]
node Add of checked : TBitVector n -> TBitVector n -> TBitVector n [@comm] [@fold z_add]
node BitAnd : TBitVector n -> TBitVector n -> TBitVector n [@comm] [@fold z_and] [@zero 0]

infix "+" = Add, add unchecked
infix "land" = BitAnd, and_, z_land

fn z_add (s _ : ty) (l r : int) : int = wrap (size_of_ty s) (l + r)
fn lit (n z : int) : t = (BitVec (wrap n z) : TBitVector n)

rule add : Add (checked, (v1 : TBitVector n), v2) =
  | add_const: Add (c, #k1, r) + #k2 -> add checked (lit n (k1 + k2)) r`}
  />
  <p>
    In <code>add</code>, <code>#k1</code> and <code>#k2</code> are bit-vector literals, which
    bind their integers, and <code>n</code> is the width of the operands, from the annotation of
    the spec.
  </p>

  <Heading level={2} id="operators">Operators</Heading>
  <p>
    An operator is a word (a lowercase name, such as <code>urem</code>) or a sequence of the symbols
    <code>! $ % &amp; * + - . / : &lt; = &gt; ? @ ^ | ~</code>, of <code>#</code> after the first
    character, and of non-ASCII characters (<code>≤</code>, <code>⊕</code>). Symbols are read as in
    OCaml, as many as possible: <code>{`a +- b{:kanon}`}</code> is the operator <code>+-</code>. The
    reserved <code>=</code>, <code>|</code>, <code>-&gt;</code>, <code>&lt;-</code>, <code>:</code>,
    <code>::</code>, <code>;</code> and <code>.</code> cannot be declared, nor
    <code>&lt;&gt;</code>, which is built in at every type.
  </p>
  <p>
    A symbol directly followed by a word is one operator: <code>&lt;u</code>,
    <code>&lt;=s</code> (a lowercase letter, then letters, digits, <code>_</code> and
    <code>'</code>), whatever the declarations: <code>{`a <u b{:kanon}`}</code> is the operator
    <code>&lt;u</code>, whereas <code>{`a < u b{:kanon}`}</code> is <code>&lt;</code> applied to
    <code>{`u b{:kanon}`}</code>. Its precedence is that of its symbol. An operator that the
    language does not declare is an error.
  </p>
  <p>
    Operators are surrounded by spaces: <code>{`x < y{:kanon}`}</code>,
    <code>{`a <u b{:kanon}`}</code>, <code>{`(x + y){:kanon}`}</code>, and not
    <code>{`x<y{:kanon}`}</code>, <code>{`x +y{:kanon}`}</code> or
    <code>{`f x+1{:kanon}`}</code>, which are errors: <code>{`x<y{:kanon}`}</code> is not
    <code>{`x < y{:kanon}`}</code>. A prefix operator is the exception: it is written right before
    its operand, after a space or an opening bracket (<code>{`-x{:kanon}`}</code>,
    <code>{`~(a + b){:kanon}`}</code>, <code>{`x - -y{:kanon}`}</code>); <code>{`- x{:kanon}`}</code>
    and <code>{`a -x{:kanon}`}</code> are errors, and a prefix operator has no word suffix
    (<code>{`-x{:kanon}`}</code> is <code>-</code> and <code>x</code>). The dot, the colon and the
    hash (<code>{`r.f{:kanon}`}</code>, <code>{`(x : t){:kanon}`}</code>,
    <code>{`#x{:kanon}`}</code>) are not operators and need no spaces.
  </p>

  <Heading level={3} id="precedence">Precedence</Heading>
  <p>
    The first character of an operator gives its precedence and associativity, as in OCaml. From
    the lowest to the highest:
  </p>
  <table>
    <thead><tr><th>Operators</th><th>Associativity</th></tr></thead>
    <tbody>
      <tr><td><code>||</code></td><td>right</td></tr>
      <tr><td><code>&amp;&amp;</code></td><td>right</td></tr>
      <tr>
        <td>
          <code>=…</code> <code>&lt;…</code> <code>&gt;…</code> <code>|…</code> <code>&amp;…</code>
          <code>$…</code> <code>!=</code>, and those that start with a non-ASCII character
        </td>
        <td>left</td>
      </tr>
      <tr><td><code>@…</code> <code>^…</code></td><td>right</td></tr>
      <tr><td><code>::</code></td><td>right</td></tr>
      <tr><td><code>+…</code> <code>-…</code></td><td>left</td></tr>
      <tr><td><code>*…</code> <code>/…</code> <code>%…</code>, words</td><td>left</td></tr>
      <tr><td><code>**…</code></td><td>right</td></tr>
      <tr><td>prefix <code>-</code></td><td></td></tr>
      <tr><td>prefix <code>!…</code> <code>~…</code> <code>?…</code></td><td></td></tr>
    </tbody>
  </table>
  <p>
    The prefix operators are <code>-</code>, <code>not</code> (an application, as in OCaml) and
    the symbols that start with <code>!</code>, <code>~</code> or <code>?</code>; the others are
    infix.
  </p>

  <Heading level={3} id="declaring">Declaring an operator</Heading>
  <Code
    code={`infix "&&" = And, Bool.and_
infix "+" = Add, add unchecked, lit_add
infix "urem" = Rem false, rem false, lit_urem
prefix "not" = Not, Bool.not_`}
  />
  <p>
    <code>{`infix "op" = Node, f args, g{:kanon}`}</code> declares what <code>a op b</code> builds
    and matches: in expressions, it calls the smart constructor <code>f</code> with the leading
    arguments <code>args</code> (<code>{`add unchecked a b{:kanon}`}</code>); in patterns, it
    matches the node (<code>{`Add (_, a, b){:kanon}`}</code>, whatever its parameters); on operands
    that are not terms, it is the function <code>g</code>, which is optional, when they have the
    types of its arguments (<code>{`infix "land" = BitAnd, and_, z_land{:kanon}`}</code> makes
    <code>a land b</code> on integers <code>{`z_land a b{:kanon}`}</code>). <code>prefix</code> is
    the same for one operand.
  </p>
  <ul>
    <li>
      The node may fix its parameters, as in <code>{`Rem false{:kanon}`}</code>: its patterns then
      match only these (<code>a urem b</code> is <code>{`Rem (false, a, b){:kanon}`}</code>).
    </li>
    <li>
      A word is an infix operator, and no longer a name, from its declaration on: in the rest of
      its file, and in the files read after it (the declarations of a module come before its
      rules, and before the modules it uses after them). A rule may still be named after it:
      <code>{`rule rem : Rem (v1, v2){:kanon}`}</code>, which <code>a rem b</code> calls.
    </li>
    <li>
      Built in: on integers, <code>+</code>, <code>-</code>, <code>*</code>, the prefix
      <code>-</code>, <code>&lt;</code>, <code>&lt;=</code>, <code>&gt;</code> and
      <code>&gt;=</code>; on booleans, <code>&amp;&amp;</code>, <code>||</code> and
      <code>not</code>; at every type (but those of <code>{`[@noeq]{:kanon}`}</code>),
      <code>=</code> and <code>&lt;&gt;</code>. On terms, <code>=</code> is the equality of
      hash-consed terms. Any other operator must be declared. An operator with a built-in meaning on
      a type cannot have a
      function <code>g</code> on that type.
    </li>
  </ul>

  <Heading level={2} id="bool-module">The bool module</Heading>
  <p>
    <code>modules/bool.knl</code> and <code>modules/bool.kn</code> are an optional module of
    booleans: boolean literals, <code>Not</code>, <code>And</code>, <code>Or</code>, equality
    (<code>Eq</code>), conditionals (<code>Ite</code>) and <code>Distinct</code>, with their rules
    (the rule functions <code>Bool.not_</code>, <code>and_</code>, <code>or_</code>,
    <code>ite</code>, <code>eq</code>, <code>eq_untyped</code> and <code>distinct</code>). It is
    built into <code>kanon</code>, as the module that <code>{`use builtin "bool"{:kanon}`}</code>
    uses. The modules above it can add rules to its rule functions with <code>extend rule</code>, and
    literals to its helper <code>sure_neq</code> with <code>extend fn</code>. It is the bool module
    of Soteria's <code>Bv_values</code> and <code>Tiny_values</code>. It has
    <code>{`[@@@lean_root "KanonBool"]{:kanon}`}</code>: its Lean rules are proved once, by the
    library (see <a href="proving.html#kanonbool">KanonBool</a>). It implements in OCaml its
    primitives <code>v_true</code> and <code>v_false</code>, of sort <code>TBool</code>, and its
    oracle <code>sort_by_tag</code>, which the proofs assume to permute its list, with
    <code>{`[@ocaml]{:kanon}`}</code>.
  </p>

  <Heading level={2} id="lsp">Language server</Heading>
  <p>
    <code>kanon lsp</code> is a language server (LSP, over standard input and output) for editors.
    As files are edited, it checks the whole language they belong to, as <code>kanon</code> does, and
    reports its errors on the files where they are: all the errors of the functions of a module once
    their signatures are known, and of the independent items of a declaration, rather than only the
    first. It knows the names of the language, as Kanon scopes them:
  </p>
  <ul>
    <li>
      the global names: functions, primitives (written plain in their module, and qualified,
      <code>Bitvec.add</code>, from another one, which renaming changes after the dot), nodes,
      constructors, types, rules (<code>before r</code> goes to the rule <code>r</code> of the
      extended function, or to the law that derives it, <code>{`[@unit 0]{:kanon}`}</code>) and
      operators (<code>+</code>, <code>&amp;&amp;</code>, <code>not</code>, <code>urem</code>, …,
      which go to their <code>infix</code> or <code>prefix</code> declaration, and whose hover says
      what they build, match and compute);
    </li>
    <li>
      the local names: parameters, operands of specs (<code>v1</code> in
      <code>{`And (v1, v2){:kanon}`}</code>), variables of sorts (<code>sz</code> in
      <code>{`(v : TBitVector sz){:kanon}`}</code>, <code>n</code> in a typing), pattern variables
      (<code>x</code>, <code>#x</code>, <code>p as x</code>; a variable bound twice, or in each
      alternative of an or-pattern, is bound where it first appears), <code>let</code>s and the
      arguments of nodes in their typings.
    </li>
  </ul>
  <p>
    It gives their definitions; hovers with the header of a definition and the comment above it, or
    with what a local is (its type, when the source gives it) and where it is bound; their references
    and highlights (of a global, in the files of the language); their renaming, which refuses
    operators, keywords, the names of the built-in modules and invalid new names (a function, a type
    or a rule starts with a lowercase letter, a constructor with an uppercase one, and a function may
    not take the name of another of its module); completion of the names of the language (the names
    of the module of the file plain, those of other modules qualified, and after
    <code>Bitvec.</code> those of <code>Bitvec</code>); and the symbols of a file and of the
    workspace.
  </p>
  <p>
    A <code>.kn</code> file is only meaningful in its language: the server checks a file with each
    <em>root</em> of the workspace that uses it, the <code>.knl</code> files that no other file uses
    (e.g. <code>lang.knl</code>), as <code>kanon ocaml DIR lang.knl</code>; a file that no root uses is
    checked with the only root of its directory, or else alone. In Kanon's own repository,
    <code>modules/</code> stands for the built-in modules, so that they are checked with the
    languages that use them. The files of the workspace are found when it is opened (or a folder
    added), then from the files the editor opens, saves and, if it can watch files
    (<code>workspace/didChangeWatchedFiles</code>), creates and deletes.
  </p>
  <p>
    Limitations: the names come from the last parse of a file, so a file with a syntax error only has
    its global names and operators, found by their text; rename is then refused. The fields of
    records are not names. <code>extend</code> cases see the parameters of the function they extend,
    but not its other locals. A rule derived from a law has no source, so <code>before</code> it goes
    to the law (and the checker rejects it, as the derived rules are added after the
    <code>extend</code>s).
  </p>
</DocPage>

<style>
  .lede {
    font-size: 1.1em;
    color: var(--color2);
  }
  dt {
    margin-top: var(--sp-4);
    font-weight: 600;
  }
  dd {
    margin-left: var(--md-indent);
  }
</style>
