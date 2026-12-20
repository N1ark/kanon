C++20 backend: standalone header-only mode (int64 & GMP), bitvectors + builtin
bool, host-term traits/template adapter mode ([@@@cpp_term]), --check,
--hashcons=strong|off, laws, oracles, and ablation/profiling flags
(--group-map, --disable-group, --only-group, --no-rules, --no-comm-order,
--instrument-rules / KANON_RULE_PROFILE).

Select C++20 compiler (prefer gcc-toolset-15 when present, else g++).

  $ CXX=$(if [ -x /opt/rh/gcc-toolset-15/root/usr/bin/g++ ]; then echo /opt/rh/gcc-toolset-15/root/usr/bin/g++; else echo g++; fi)

1. Standalone mode: sorts, nodes, laws, int/bool literals, helpers, oracles.

  $ cat > standalone.knl <<'EOF'
  > [@@@cpp_namespace "demo::standalone"]
  > 
  > node Int of int : TInt
  > node Bool of bool : TBool
  > node Var of int : TInt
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
  > oracle allow_opt : unit -> bool [@cpp "[]() { return true; }"]
  > oracle safe : t -> bool [@cpp "[](const Term& x) { return x.ptr != nullptr; }"]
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
  $ kanon cpp out standalone.knl standalone.kn
  $ ls out/Generated
  GeneratedRules.hpp
  $ cat > test_standalone.cpp <<'EOF'
  > #include <cassert>
  > #include <iostream>
  > #include "out/Generated/GeneratedRules.hpp"
  > 
  > int main() {
  >   using namespace demo::standalone;
  >   auto i0 = node(Int{0}, TInt{});
  >   auto i1 = node(Int{1}, TInt{});
  >   auto i3 = node(Int{3}, TInt{});
  >   auto i4 = node(Int{4}, TInt{});
  >   auto i7 = node(Int{7}, TInt{});
  >   auto i12 = node(Int{12}, TInt{});
  >   auto x = node(Var{1}, TInt{});
  >   auto y = node(Var{2}, TInt{});
  >   auto t = node(Bool{true}, TBool{});
  >   auto f = node(Bool{false}, TBool{});
  > 
  >   // Constant folding
  >   assert(add(i3, i4) == i7);
  >   assert(mul(i3, i4) == i12);
  >   assert(lt(i3, i4) == t);
  >   assert(lt(x, x) == f);
  > 
  >   // Algebraic identities
  >   assert(add(x, i0) == x);
  >   assert(mul(x, i1) == x);
  >   assert(mul(x, i0) == i0);
  >   assert(add(add(x, i3), i4) == add(x, i7));
  >   assert(and_(t, f) == f);
  >   assert(not_(not_(lt(x, y))) == lt(x, y));
  > 
  >   // Commutative canonical ordering + hash-consing (same tag!)
  >   assert(add(x, y) == add(y, x));
  >   assert(add(x, y).tag() == add(y, x).tag());
  >   assert(mul(x, y).tag() == mul(y, x).tag());
  > 
  >   std::cout << "standalone ok\n";
  >   return 0;
  > }
  > EOF
  $ $CXX -std=c++20 -O2 -Wall -Wextra -Werror test_standalone.cpp -o test_standalone && ./test_standalone
  standalone ok

2. --check verifies up-to-date, stale, and missing files.

  $ kanon cpp --check out standalone.knl standalone.kn
  $ echo "// stale" >> out/Generated/GeneratedRules.hpp
  $ kanon cpp --check out standalone.knl standalone.kn
  kanon: out/Generated/GeneratedRules.hpp is not up to date (run kanon cpp)
  [1]
  $ rm out/Generated/GeneratedRules.hpp
  $ kanon cpp --check out standalone.knl standalone.kn
  kanon: out/Generated/GeneratedRules.hpp is missing (run kanon cpp)
  [1]
  $ kanon cpp out standalone.knl standalone.kn
  $ kanon cpp --check out standalone.knl standalone.kn

3. --hashcons=strong vs --hashcons=off (and rejecting unsupported modes).

  $ kanon cpp --hashcons=weak out-bad standalone.knl standalone.kn
  kanon: invalid --hashcons value "weak" for cpp (expected strong or off)
  [1]
  $ kanon cpp --hashcons=off out-hc-off standalone.knl standalone.kn
  $ grep -c 'kanon_intern' out-hc-off/Generated/GeneratedRules.hpp
  0
  [1]
  $ $CXX -std=c++20 -O2 -Wall -Wextra -Werror -Iout-hc-off/Generated -x c++ - -o test_hc_off <<'EOF'
  > #include <cassert>
  > #include <iostream>
  > #include "GeneratedRules.hpp"
  > int main() {
  >   using namespace demo::standalone;
  >   auto x = node(Var{1}, TInt{});
  >   auto y = node(Var{2}, TInt{});
  >   assert(add(x, node(Int{0}, TInt{})) == x);
  >   assert(add(node(Int{2}, TInt{}), node(Int{5}, TInt{})) == node(Int{7}, TInt{}));
  >   assert(add(x, y) == add(x, y));
  >   std::cout << "hashcons-off ok\n";
  >   return 0;
  > }
  > EOF
  $ ./test_hc_off
  hashcons-off ok

4. Built-in bool.kn + bitvector module (GMP arbitrary precision, records with
C++ keyword fields, extract/concat/bvand/add, checked sorts).

  $ cat > bv_lang.knl <<'EOF'
  > [@@@cpp_namespace "demo::bv"]
  > [@@@cpp_header "BvRules"]
  > [@@@cpp_int "gmp"]
  > [@@@cpp_prim "Bool.v_true" "node(Bool{true}, TBool{})"]
  > [@@@cpp_prim "Bool.v_false" "node(Bool{false}, TBool{})"]
  > [@@@cpp_prim "Bool.sort_by_tag" "kanon_sort_by_tag"]
  > 
  > use builtin "bool"
  > use "bv"
  > EOF
  $ cat > bv.knl <<'EOF'
  > use builtin "bool"
  > 
  > type checked = { signed : bool; unsigned : bool }
  > 
  > sort TBitVector of nat
  > 
  > node BitVec of int * nat (_, n) : TBitVector n
  > node Var of int : TBitVector 8
  > node BvExtract of nat * nat (from_, to_) : TBitVector n -> TBitVector ((to_ - from_) + 1)
  >   when 0 <= from_ && from_ <= to_ && to_ < n
  > node BvConcat : TBitVector n -> TBitVector m -> TBitVector (n + m)
  > node BitAnd : TBitVector n -> TBitVector n -> TBitVector n [@comm] [@idem]
  > node Add of checked : TBitVector n -> TBitVector n -> TBitVector n [@comm]
  > 
  > notation BitVec
  > 
  > infix "+" = Add, add unchecked
  > infix "++" = BvConcat, concat
  > infix "&" = BitAnd, bit_and
  > EOF
  $ cat > bv.kn <<'EOF'
  > prim bv_mask : int -> int -> int [@cpp "kanon_z::bv_mask"]
  > prim bv_to_z : bool -> int -> int -> int [@cpp "kanon_z::bv_to_z"]
  > prim z_land : int -> int -> int [@cpp "kanon_z::z_land"]
  > prim z_lsl : int -> int -> int [@cpp "kanon_z::z_lsl"]
  > prim z_lsr : int -> int -> int [@cpp "kanon_z::z_lsr"]
  > prim z_pow2 : int -> int [@cpp "kanon_z::z_pow2"]
  > 
  > fn unchecked : checked = { signed = false; unsigned = false }
  > fn size_of (v : t) : int [@ty_only] =
  >   match type_of v with
  >   | TBitVector n -> n
  >   | _ -> 1
  > 
  > fn mk (n z : int) : t = BitVec (bv_mask n z, n)
  > 
  > rule extract : BvExtract (from_, to_, v) =
  >   | full: x when from_ = 0 && to_ = size_of x - 1 -> x
  >   | lit: BitVec (z, _) -> mk (to_ - from_ + 1) (z_lsr z from_)
  >   | concat_lo: _ ++ r when to_ < size_of r -> extract from_ to_ r
  >   | concat_hi: l ++ r when from_ >= size_of r ->
  >       extract (from_ - size_of r) (to_ - size_of r) l
  > 
  > rule concat : BvConcat (l, r) =
  >   | lits: BitVec (a, n), BitVec (b, m) -> mk (n + m) (z_lsl a m + b)
  > 
  > rule bit_and : BitAnd (a, b) =
  >   | lits: BitVec (x, n) & BitVec (y, _) -> mk n (z_land x y)
  >   | zero: BitVec (0, n) & _ -> mk n 0
  >   | all_ones: BitVec (z, n) & x when z = z_pow2 n - 1 -> x
  > 
  > rule add : Add (c, a, b) =
  >   | lits: BitVec (x, n) + BitVec (y, _) -> mk n (x + y)
  >   | zero: BitVec (0, _) + x -> x
  > 
  > extend rule Bool.eq before same =
  >   | bvs: BitVec (a, _) == BitVec (b, _) -> Bool.of_bool (a = b)
  > 
  > extend fn Bool.sure_neq =
  >   | BitVec (a, _), BitVec (b, _) -> not (a = b)
  > EOF
  $ kanon cpp out-bv bv_lang.knl
  $ cat > test_bv.cpp <<'EOF'
  > #include <cassert>
  > #include <iostream>
  > #include "out-bv/Generated/BvRules.hpp"
  > 
  > int main() {
  >   using namespace demo::bv;
  >   auto x = node(Var{1}, TBitVector{8});
  >   auto y = node(Var{2}, TBitVector{8});
  >   auto c0 = mk(Z(8), Z(0));
  >   auto c3 = mk(Z(8), Z(3));
  >   auto c5 = mk(Z(8), Z(5));
  >   auto c8 = mk(Z(8), Z(8));
  >   auto cff = mk(Z(8), Z(0xFF));
  >   auto u = unchecked();
  > 
  >   // BV add, bit_and, extract, concat
  >   assert(add(u, c3, c5) == c8);
  >   assert(add(u, x, c0) == x);
  >   assert(add(u, x, y).tag() == add(u, y, x).tag());
  >   assert(bit_and(x, x) == x);
  >   assert(bit_and(x, c0) == c0);
  >   assert(bit_and(x, cff) == x);
  >   assert(bit_and(c3, c5) == mk(Z(8), Z(1)));
  > 
  >   auto xy = concat(x, y);
  >   assert(extract(Z(0), Z(7), xy) == y);
  >   assert(extract(Z(8), Z(15), xy) == x);
  >   assert(extract(Z(4), Z(7), mk(Z(8), Z(0xAB))) == mk(Z(4), Z(0xA)));
  >   assert(concat(mk(Z(4), Z(0xA)), mk(Z(4), Z(0xB))) == mk(Z(8), Z(0xAB)));
  > 
  >   // Built-in Bool rules + extended sure_neq/eq + distinct
  >   assert(eq(c3, c3) == bool_v_true());
  >   assert(eq(c3, c5) == bool_v_false());
  >   auto d = distinct(List<Term>::cons(c3, List<Term>::cons(c5, List<Term>::nil())));
  >   assert(d == bool_v_true());
  > 
  >   // 128-bit arbitrary-precision GMP bitvector arithmetic & signed conversion
  >   auto b1 = mk(Z(128), kanon_z::z_pow2(Z(100)));
  >   auto b2 = mk(Z(128), kanon_z::z_pow2(Z(100)));
  >   assert(add(u, b1, b2) == mk(Z(128), kanon_z::z_pow2(Z(101))));
  >   assert(kanon_z::bv_to_z(true, Z(8), Z(0xFF)) == Z(-1));
  > 
  >   std::cout << "bv+bool gmp ok\n";
  >   return 0;
  > }
  > EOF
  $ $CXX -std=c++20 -O2 -Wall -Wextra -Werror test_bv.cpp -lgmpxx -lgmp -o test_bv && ./test_bv
  bv+bool gmp ok

5. Host-term adapter mode ([@@@cpp_term]) with ablation flags and
--instrument-rules (KANON_RULE_PROFILE), compiled and executed as C++20.

  $ cat > host.knl <<'EOF'
  > [@@@cpp_namespace "demo::host"]
  > [@@@cpp_header "HostRules"]
  > [@@@cpp_term "HostExpr"]
  > [@@@cpp_ty "HostTy"]
  > [@@@cpp_constr "Int" "IntLit"]
  > [@@@cpp_constr "Bool" "BoolLit" "True" "False"]
  > 
  > node Int of int : TInt
  > node Bool of bool : TBool
  > node Var of int : TInt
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
  > oracle allow_assoc : unit -> bool [@cpp "[]() { return true; }"]
  > fn z_add (x y : int) : int = x + y
  > 
  > rule plus : Plus (a, b) =
  >   | assoc: (x + #c1) + #c2 when allow_assoc () -> x + Int (c1 + c2)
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

  $ kanon cpp --group-map=host.map --instrument-rules host-inst host.knl host.kn
  $ ls host-inst/Generated
  HostRules.hpp
  $ grep -c 'struct TermNode' host-inst/Generated/HostRules.hpp
  0
  [1]
  $ grep -E '(#define KANON_RULE_PROFILE|struct KanonProfile|Host\.plus)' host-inst/Generated/HostRules.hpp
  #define KANON_RULE_PROFILE 1
  struct KanonProfileEntry { const char* fn_name; const char* arm_name; const char* group_name; };
  struct KanonProfile {
      { "Host.plus", "lits", "R1" },
      { "Host.plus", "unit_zero", "R2" },
      { "Host.plus", "assoc", "R4" },
      { "Host.plus", "default", "DEFAULT" },

Disabling R4 removes assoc arms; disabling CANON or passing --no-comm-order
removes commutative swaps; --no-rules + --no-comm-order emits raw Host::mk_*.

  $ kanon cpp --group-map=host.map --disable-group=R4 host-no-r4 host.knl host.kn
  $ grep -c '/\* assoc \*/' host-no-r4/Generated/HostRules.hpp
  0
  [1]
  $ grep -c '/\* unit_zero \*/' host-no-r4/Generated/HostRules.hpp
  2

  $ kanon cpp --group-map=host.map --only-group=R1 host-only-r1 host.knl host.kn
  $ grep -c '/\* lits \*/' host-only-r1/Generated/HostRules.hpp
  1
  $ grep -c '/\* unit_zero \*/' host-only-r1/Generated/HostRules.hpp
  0
  [1]

  $ kanon cpp --group-map=host.map --disable-group=CANON host-no-canon host.knl host.kn
  $ grep -c 'kanon_tag_le(' host-no-canon/Generated/HostRules.hpp
  1

  $ kanon cpp --no-rules --no-comm-order host-raw host.knl host.kn
  $ grep -A 2 'static Term plus(' host-raw/Generated/HostRules.hpp
    static Term plus(const Term& a, const Term& b) {
      return Host::mk_Plus(a, b);
    }

Compile and execute host-term adapter for both instrumented full rules and R4-ablated rules.

  $ cat > host_common.hpp <<'EOF'
  > #pragma once
  > #include <cstdint>
  > #include <memory>
  > #include <tuple>
  > 
  > enum class HostTy { Int, Bool };
  > struct HostNode;
  > using HostExpr = std::shared_ptr<const HostNode>;
  > 
  > struct HostNode {
  >   enum class Kind { IntLit, BoolLit, Plus, Not, Var } kind;
  >   HostTy sort;
  >   uint64_t id;
  >   int64_t ival = 0;
  >   bool bval = false;
  >   HostExpr a = nullptr;
  >   HostExpr b = nullptr;
  > };
  > 
  > struct MyHost {
  >   using Term = HostExpr;
  >   using Ty = HostTy;
  >   static inline uint64_t next_id = 1;
  > 
  >   static HostTy ty(const HostExpr& e) { return e->sort; }
  >   static uint64_t tag(const HostExpr& e) { return e->id; }
  >   static bool eq(const HostExpr& a, const HostExpr& b) {
  >     if (a == b) return true;
  >     if (a->kind != b->kind || a->sort != b->sort) return false;
  >     switch (a->kind) {
  >       case HostNode::Kind::IntLit:
  >       case HostNode::Kind::Var: return a->ival == b->ival;
  >       case HostNode::Kind::BoolLit: return a->bval == b->bval;
  >       case HostNode::Kind::Not: return eq(a->a, b->a);
  >       case HostNode::Kind::Plus: return eq(a->a, b->a) && eq(a->b, b->b);
  >     }
  >     return false;
  >   }
  >   static bool is_IntLit(const HostExpr& e) { return e->kind == HostNode::Kind::IntLit; }
  >   static int64_t unpack_IntLit(const HostExpr& e) { return e->ival; }
  >   static HostExpr mk_IntLit(int64_t v) {
  >     return std::make_shared<HostNode>(HostNode{HostNode::Kind::IntLit, HostTy::Int, next_id++, v, false, nullptr, nullptr});
  >   }
  >   static bool is_True(const HostExpr& e) { return e->kind == HostNode::Kind::BoolLit && e->bval; }
  >   static bool is_False(const HostExpr& e) { return e->kind == HostNode::Kind::BoolLit && !e->bval; }
  >   static HostExpr mk_True() {
  >     return std::make_shared<HostNode>(HostNode{HostNode::Kind::BoolLit, HostTy::Bool, next_id++, 0, true, nullptr, nullptr});
  >   }
  >   static HostExpr mk_False() {
  >     return std::make_shared<HostNode>(HostNode{HostNode::Kind::BoolLit, HostTy::Bool, next_id++, 0, false, nullptr, nullptr});
  >   }
  >   static bool is_Plus(const HostExpr& e) { return e->kind == HostNode::Kind::Plus; }
  >   static std::tuple<HostExpr, HostExpr> unpack_Plus(const HostExpr& e) { return {e->a, e->b}; }
  >   static HostExpr mk_Plus(const HostExpr& a, const HostExpr& b) {
  >     return std::make_shared<HostNode>(HostNode{HostNode::Kind::Plus, HostTy::Int, next_id++, 0, false, a, b});
  >   }
  >   static bool is_Not(const HostExpr& e) { return e->kind == HostNode::Kind::Not; }
  >   static HostExpr unpack_Not(const HostExpr& e) { return e->a; }
  >   static HostExpr mk_Not(const HostExpr& a) {
  >     return std::make_shared<HostNode>(HostNode{HostNode::Kind::Not, HostTy::Bool, next_id++, 0, false, a, nullptr});
  >   }
  >   static HostExpr mk_Var(int64_t v) {
  >     return std::make_shared<HostNode>(HostNode{HostNode::Kind::Var, HostTy::Int, next_id++, v, false, nullptr, nullptr});
  >   }
  > };
  > EOF

  $ cat > test_host_inst.cpp <<'EOF'
  > #include <cassert>
  > #include <iostream>
  > #include "host_common.hpp"
  > #include "host-inst/Generated/HostRules.hpp"
  > 
  > int main() {
  >   using R = demo::host::Rules<MyHost>;
  >   demo::host::KanonProfile::reset();
  >   auto x = MyHost::mk_Var(1);
  >   auto y = MyHost::mk_Var(2);
  >   auto c3 = MyHost::mk_IntLit(3);
  >   auto c4 = MyHost::mk_IntLit(4);
  >   auto cm3 = MyHost::mk_IntLit(-3);
  > 
  >   // lits fold
  >   auto r1 = R::plus(c3, c4);
  >   assert(MyHost::is_IntLit(r1) && MyHost::unpack_IntLit(r1) == 7);
  >   // assoc + chained unit_zero: (x + 3) + (-3) -> x
  >   auto r2 = R::plus(R::plus(x, c3), cm3);
  >   assert(MyHost::eq(r2, x));
  >   // commutative ordering: y + x -> Plus(x, y)
  >   auto r3 = R::plus(y, x);
  >   assert(MyHost::is_Plus(r3) && MyHost::eq(r3->a, x) && MyHost::eq(r3->b, y));
  >   // bool not_ singletons & invol
  >   assert(MyHost::is_False(R::not_(MyHost::mk_True())));
  >   assert(MyHost::is_True(R::not_(MyHost::mk_False())));
  >   assert(MyHost::eq(R::not_(MyHost::mk_Not(x)), x));
  >   // KANON_RULE_PROFILE fired
  >   static_assert(KANON_RULE_PROFILE == 1);
  >   assert(demo::host::KanonProfile::total() == 8);
  >   std::cout << "host-inst ok\n";
  >   return 0;
  > }
  > EOF
  $ $CXX -std=c++20 -O2 -Wall -Wextra -Werror test_host_inst.cpp -o test_host_inst && ./test_host_inst
  host-inst ok

  $ cat > test_host_no_r4.cpp <<'EOF'
  > #include <cassert>
  > #include <iostream>
  > #include "host_common.hpp"
  > #include "host-no-r4/Generated/HostRules.hpp"
  > 
  > int main() {
  >   using R = demo::host::Rules<MyHost>;
  >   auto x = MyHost::mk_Var(1);
  >   auto c3 = MyHost::mk_IntLit(3);
  >   auto c4 = MyHost::mk_IntLit(4);
  >   auto cm3 = MyHost::mk_IntLit(-3);
  > 
  >   // lits still folds
  >   auto r1 = R::plus(c3, c4);
  >   assert(MyHost::is_IntLit(r1) && MyHost::unpack_IntLit(r1) == 7);
  >   // assoc is disabled: (x + 3) + (-3) does NOT collapse to x
  >   auto r2 = R::plus(R::plus(x, c3), cm3);
  >   assert(MyHost::is_Plus(r2));
  >   std::cout << "host-no-r4 ok\n";
  >   return 0;
  > }
  > EOF
  $ $CXX -std=c++20 -O2 -Wall -Wextra -Werror test_host_no_r4.cpp -o test_host_no_r4 && ./test_host_no_r4
  host-no-r4 ok
