module Hc_off = struct
  [%%include_file "hc_off_types.gen.ml"]

  module Ab_prims = struct
    let v_true = node (Bool true) TBool
    let v_false = node (Bool false) TBool
    let sort_by_tag l = List.sort compare_t l
  end

  [%%include_file "hc_off_rules.gen.ml"]
end

module Inst = struct
  [%%include_file "inst_types.gen.ml"]

  module Ab_prims = struct
    let v_true = node (Bool true) TBool
    let v_false = node (Bool false) TBool
    let sort_by_tag l = List.sort compare_t l
  end

  [%%include_file "inst_rules.gen.ml"]
end

module No_comm = struct
  [%%include_file "no_comm_types.gen.ml"]

  module Ab_prims = struct
    let v_true = node (Bool true) TBool
    let v_false = node (Bool false) TBool
    let sort_by_tag l = List.sort compare_t l
  end

  [%%include_file "no_comm_rules.gen.ml"]
end

module No_rules = struct
  [%%include_file "no_rules_types.gen.ml"]

  module Ab_prims = struct
    let v_true = node (Bool true) TBool
    let v_false = node (Bool false) TBool
    let sort_by_tag l = List.sort compare_t l
  end

  [%%include_file "no_rules_rules.gen.ml"]
end

module No_r1 = struct
  [%%include_file "no_r1_types.gen.ml"]

  module Ab_prims = struct
    let v_true = node (Bool true) TBool
    let v_false = node (Bool false) TBool
    let sort_by_tag l = List.sort compare_t l
  end

  [%%include_file "no_r1_rules.gen.ml"]
end

let test_hashcons_off () =
  let open Hc_off in
  let x1 = Arith.mk_var (Z.of_int 1) in
  let x2 = Arith.mk_var (Z.of_int 1) in
  let y = Arith.mk_var (Z.of_int 2) in
  (* No hashconsing: freshly allocated nodes are physically distinct *)
  assert (x1 != x2);
  (* Structural equality & comparison *)
  assert (equal_t x1 x2);
  assert (compare_t x1 x2 = 0);
  assert (not (equal_t x1 y));
  assert (compare_t x1 y <> 0);
  assert (compare_t x1 y = -compare_t y x1);
  (* Rules using term equality (x - x -> 0) work across distinct allocations *)
  let zero = Arith.sub x1 x2 in
  assert (equal_t zero (Arith.mk_int Z.zero));
  (* Commutative tag_le uses compare_t: x + y and y + x canonicalize
     identically *)
  let xy = Arith.add x1 y in
  let yx = Arith.add y x2 in
  assert (equal_t xy yx);
  assert (compare_t xy yx = 0)

let test_no_comm_order () =
  let open No_comm in
  let x = Arith.mk_var (Z.of_int 1) in
  let y = Arith.mk_var (Z.of_int 2) in
  let z0 = Arith.mk_int Z.zero in
  (* Output operand order is preserved (not sorted by tag) *)
  let xy = Arith.add x y in
  let yx = Arith.add y x in
  assert (not (equal_t xy yx));
  (match xy.kind with
  | Op2 (Plus, l, r) -> assert (equal_t l x && equal_t r y)
  | _ -> assert false);
  (match yx.kind with
  | Op2 (Plus, l, r) -> assert (equal_t l y && equal_t r x)
  | _ -> assert false);
  (* [@comm] pattern matching STILL fires in both operand orders *)
  assert (equal_t (Arith.add x z0) x);
  assert (equal_t (Arith.add z0 x) x)

let test_no_rules () =
  let open No_rules in
  let x = Arith.mk_var (Z.of_int 1) in
  let y = Arith.mk_var (Z.of_int 2) in
  let z0 = Arith.mk_int Z.zero in
  let res = Arith.add x z0 in
  (* Rule stripped: x + 0 stays raw Plus(x, 0) *)
  assert (not (equal_t res x));
  (match res.kind with Op2 (Plus, _, _) -> () | _ -> assert false);
  (* --no-rules also disables @comm operand ordering *)
  let xy = Arith.add x y in
  let yx = Arith.add y x in
  assert (not (equal_t xy yx));
  (match xy.kind with
  | Op2 (Plus, l, r) -> assert (equal_t l x && equal_t r y)
  | _ -> assert false);
  (match yx.kind with
  | Op2 (Plus, l, r) -> assert (equal_t l y && equal_t r x)
  | _ -> assert false);
  (* CORE Bool.eq_untyped still rejects ill-typed equality *)
  let ill = Bool.eq_untyped x Bool.v_true in
  assert (equal_t ill Bool.v_false)

let test_instrument_rules () =
  let open Inst in
  Kanon_profile.reset ();
  let x = Arith.mk_var (Z.of_int 1) in
  let y = Arith.mk_var (Z.of_int 2) in
  let z0 = Arith.mk_int Z.zero in
  let z3 = Arith.mk_int (Z.of_int 3) in
  let z4 = Arith.mk_int (Z.of_int 4) in
  (* Fire both [@comm] permutations of Arith.add.zero -> same counter = 2 *)
  ignore (Arith.add x z0);
  ignore (Arith.add z0 x);
  (* Fire Arith.add.lits (which contains a nested match) -> counter = 1 *)
  ignore (Arith.add z3 z4);
  (* Fire Arith.add.default -> counter = 1 *)
  ignore (Arith.add x y);
  (* Check counts via JSON dump *)
  let tmp = Filename.temp_file "kanon-prof-" ".json" in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists tmp then Sys.remove tmp)
    (fun () ->
      Out_channel.with_open_text tmp Kanon_profile.dump_json;
      let json = Yojson.Safe.from_file tmp in
      let rules =
        match json with
        | `Assoc [ ("rules", `List rs) ] -> rs
        | _ -> assert false
      in
      let find_entry fn arm =
        List.find_map
          (function
            | `Assoc
                [
                  ("fn", `String f);
                  ("arm", `String a);
                  ("group", `String g);
                  ("count", `Int c);
                ]
              when f = fn && a = arm ->
                Some (g, c)
            | _ -> None)
          rules
      in
      assert (find_entry "Arith.add" "zero" = Some ("R2", 2));
      assert (find_entry "Arith.add" "lits" = Some ("R1", 1));
      assert (find_entry "Arith.add" "default" = Some ("DEFAULT", 1));
      assert (find_entry "Arith.sub" "same" = Some ("R2", 0)))

let test_no_r1_terminates () =
  let open No_r1 in
  let x = Arith.mk_var (Z.of_int 1) in
  let z1 = Arith.mk_int (Z.of_int 1) in
  let z2 = Arith.mk_int (Z.of_int 2) in
  let z3 = Arith.mk_int (Z.of_int 3) in
  (* Concrete literal trees that would ping-pong without automatic not_is_lit
     guards must terminate cleanly when R1 is disabled *)
  let _ = Arith.add (Arith.add z1 z2) z3 in
  let _ = Bool.eq z1 (Arith.add z2 z3) in
  let _ = Bool.eq z1 (Arith.sub z2 z3) in
  (* Symbolic operands still fire the R4/R6 rules cleanly *)
  let sym_eq = Bool.eq z1 (Arith.add z2 x) in
  (match sym_eq.kind with
  | Op2 (Eq, l, r) ->
      assert (
        (equal_t l x
        && match r.kind with Op2 (Minus, _, _) -> true | _ -> false)
        || (equal_t r x
           && match l.kind with Op2 (Minus, _, _) -> true | _ -> false))
  | _ -> assert false);
  let sym_add = Arith.add (Arith.add x z1) z2 in
  match sym_add.kind with
  | Op2 (Plus, l, r) ->
      assert (
        (equal_t l x
        && match r.kind with Op2 (Plus, _, _) -> true | _ -> false)
        || (equal_t r x
           && match l.kind with Op2 (Plus, _, _) -> true | _ -> false))
  | _ -> assert false

let () =
  test_hashcons_off ();
  test_no_comm_order ();
  test_no_rules ();
  test_instrument_rules ();
  test_no_r1_terminates ()
