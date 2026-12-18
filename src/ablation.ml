(** Compile-time rule-group filtering, commutativity-order toggle, and
    rule-firing counter assignment for ablation studies. *)

open Syntax

let fail fmt =
  Format.kasprintf (fun s -> raise (Check.Error (Location.none, s))) fmt

type group_map = {
  exact : (string, string) Hashtbl.t;
  rule_wild : (string, string) Hashtbl.t;
  mod_wild : (string, string) Hashtbl.t;
  comm : string option;
  groups : string list;
}

type config = {
  group_map : group_map option;
  disable_groups : string list;
  only_groups : string list;
  no_rules : bool;
  no_comm_order : bool;
  instrument_rules : bool;
  allow_unsafe : bool;
}

let default : config =
  {
    group_map = None;
    disable_groups = [];
    only_groups = [];
    no_rules = false;
    no_comm_order = false;
    instrument_rules = false;
    allow_unsafe = false;
  }

let has_whitespace s =
  String.exists (function ' ' | '\t' | '\r' | '\n' -> true | _ -> false) s

let load_group_map (path : string) : group_map =
  let text =
    try In_channel.with_open_bin path In_channel.input_all
    with Sys_error msg -> fail "%s" msg
  in
  let exact = Hashtbl.create 512 in
  let rule_wild = Hashtbl.create 32 in
  let mod_wild = Hashtbl.create 16 in
  let comm = ref None in
  let groups = Hashtbl.create 32 in
  let add_unique tbl lineno key group =
    if Hashtbl.mem tbl key then
      fail "%s:%d: duplicate group-map entry %S" path lineno key;
    Hashtbl.add tbl key group
  in
  List.iteri
    (fun i raw_line ->
      let lineno = i + 1 in
      let line =
        match String.index_opt raw_line '#' with
        | Some j -> String.sub raw_line 0 j
        | None -> raw_line
      in
      let line = String.trim line in
      if line <> "" then
        match String.index_opt line '=' with
        | None -> fail "%s:%d: expected 'key = group'" path lineno
        | Some j ->
            let key = String.trim (String.sub line 0 j) in
            let group =
              String.trim (String.sub line (j + 1) (String.length line - j - 1))
            in
            if
              key = ""
              || group = ""
              || has_whitespace key
              || has_whitespace group
              || String.contains group '='
            then fail "%s:%d: invalid entry %S" path lineno line;
            Hashtbl.replace groups group ();
            if key = "@comm" then (
              if Option.is_some !comm then
                fail "%s:%d: duplicate group-map entry \"@comm\"" path lineno;
              comm := Some group)
            else if String.ends_with ~suffix:".*" key then
              let prefix = String.sub key 0 (String.length key - 2) in
              if prefix = "" then
                fail "%s:%d: invalid wildcard %S" path lineno key
              else if String.contains prefix '.' then
                add_unique rule_wild lineno prefix group
              else add_unique mod_wild lineno prefix group
            else (
              if not (String.contains key '.') then
                fail "%s:%d: expected Module.fn.arm, got %S" path lineno key;
              add_unique exact lineno key group))
    (String.split_on_char '\n' text);
  {
    exact;
    rule_wild;
    mod_wild;
    comm = !comm;
    groups =
      List.sort String.compare
        (Hashtbl.fold (fun g () acc -> g :: acc) groups []);
  }

let is_implicit_default (c : case) = c.rule = Some "default" && c.cloc.loc_ghost

let resolve_arm (gm : group_map) (fn_name : string) (c : case) : string =
  if is_implicit_default c then "DEFAULT"
  else
    let arm = Option.value ~default:"default" c.rule in
    let key = fn_name ^ "." ^ arm in
    match Hashtbl.find_opt gm.exact key with
    | Some g -> g
    | None -> (
        match Hashtbl.find_opt gm.rule_wild fn_name with
        | Some g -> g
        | None -> (
            let mod_hit =
              match split_name fn_name with
              | Some (m, _) -> Hashtbl.find_opt gm.mod_wild m
              | None -> None
            in
            match mod_hit with
            | Some g -> g
            | None ->
                raise
                  (Check.Error
                     (c.cloc, Fmt.str "unmapped rule arm %s.%s" fn_name arm))))

let group_enabled (cfg : config) (g : string) : bool =
  if g = "CORE" || g = "DEFAULT" then true
  else if cfg.no_rules then false
  else if cfg.only_groups <> [] then List.mem g cfg.only_groups
  else if cfg.disable_groups <> [] then not (List.mem g cfg.disable_groups)
  else true

let effective_no_comm_order (cfg : config) : bool =
  cfg.no_comm_order
  ||
  match cfg.group_map with
  | Some { comm = Some g; _ }
    when cfg.disable_groups <> [] || cfg.only_groups <> [] ->
      not (group_enabled cfg g)
  | _ -> false

let is_r4_or_r6 g =
  g = "R4"
  || g = "R6"
  || String.starts_with ~prefix:"R4" g
  || String.starts_with ~prefix:"R6" g

let validate_config (cfg : config) : unit =
  if cfg.disable_groups <> [] && cfg.only_groups <> [] then
    fail "--disable-group and --only-group are mutually exclusive";
  if cfg.no_rules && (cfg.disable_groups <> [] || cfg.only_groups <> []) then
    fail "--no-rules cannot be combined with --disable-group or --only-group";
  if (cfg.disable_groups <> [] || cfg.only_groups <> []) && cfg.group_map = None
  then fail "--disable-group and --only-group require --group-map=FILE";
  if List.mem "CORE" cfg.disable_groups || List.mem "DEFAULT" cfg.disable_groups
  then fail "group CORE cannot be disabled";
  match cfg.group_map with
  | None -> ()
  | Some gm ->
      List.iter
        (fun g ->
          if not (List.mem g gm.groups) then
            fail "unknown group %S (not present in group map)" g)
        cfg.disable_groups;
      List.iter
        (fun g ->
          if g <> "CORE" && not (List.mem g gm.groups) then
            fail "unknown group %S (not present in group map)" g)
        cfg.only_groups;
      if (not cfg.allow_unsafe) && not cfg.no_rules then
        let r1_disabled =
          (cfg.disable_groups <> [] && List.mem "R1" cfg.disable_groups)
          || (cfg.only_groups <> [] && not (List.mem "R1" cfg.only_groups))
        in
        let r4_or_r6_enabled =
          if cfg.only_groups <> [] then List.exists is_r4_or_r6 cfg.only_groups
          else if cfg.disable_groups <> [] then
            List.exists
              (fun g -> is_r4_or_r6 g && not (List.mem g cfg.disable_groups))
              gm.groups
          else false
        in
        if r1_disabled && r4_or_r6_enabled then
          fail
            "unsafe ablation: disabling R1 while R4 or R6 is enabled can cause \
             infinite recursion (Bv.div.mul_lits, \
             Bool.eq.{neg_lit,not_lit,add_lit,sub_lit_r,sub_lit_l}); pass \
             --allow-unsafe-ablation to override"

let find_binop_kind (op_ty : ty) : constr =
  match
    List.find_map
      (fun k ->
        let kc = Option.get (find_constr k) in
        match kc.c_args with
        | [ Arg t; Arg TTerm; Arg TTerm ] when t = op_ty -> Some kc
        | _ -> None)
      !lang.node_kinds
  with
  | Some kc -> kc
  | None -> fail "cannot find binary operator kind for mk_commut_binop"

let rec strip_comm_order (e : expr) : expr =
  let go = strip_comm_order in
  let d =
    match e.e with
    | ECall ("mk_commut_binop", [ op; l; r ]) ->
        let op = go op and l = go l and r = go r in
        EConstr (find_binop_kind op.ety, [ op; l; r ])
    | EVar _ | EInt _ | EBool _ | EUnit | ENone | ENil | EUnreachable
    | EGlobal _ ->
        e.e
    | EConstr (c, l) -> EConstr (c, List.map go l)
    | ENode (a, b) -> ENode (go a, go b)
    | ECall (f, l) -> ECall (f, List.map go l)
    | ELocalCall (f, l) -> ELocalCall (f, List.map go l)
    | EApply (a, l) -> EApply (go a, List.map go l)
    | EUnop (o, a) -> EUnop (o, go a)
    | EBinop (o, a, b) -> EBinop (o, go a, go b)
    | EIf (a, b, c) -> EIf (go a, go b, go c)
    | ELet (p, a, b) -> ELet (p, go a, go b)
    | ELetFun (f, ps, a, b) -> ELetFun (f, ps, go a, go b)
    | EMatch (scruts, cases) ->
        EMatch
          ( List.map go scruts,
            List.map
              (fun (c : case) ->
                { c with guard = Option.map go c.guard; body = go c.body })
              cases )
    | ETuple l -> ETuple (List.map go l)
    | ESome a -> ESome (go a)
    | ECons (a, b) -> ECons (go a, go b)
    | EArray l -> EArray (List.map go l)
    | ERecord l -> ERecord (List.map (fun (f, e) -> (f, go e)) l)
    | EField (a, f) -> EField (go a, f)
    | EAssert (a, b) -> EAssert (go a, go b)
  in
  { e with e = d }

let filter_rule_fn (cfg : config) ~filtering (f : fn) : fn =
  let spec = Option.get f.spec in
  let rec walk (e : expr) : expr =
    match e.e with
    | EAssert (c, body) -> { e with e = EAssert (c, walk body) }
    | ELet (({ p = PVar x; _ } as pat), rhs, body) ->
        let body = walk body in
        if filtering && not (Check.uses x body) then body
        else { e with e = ELet (pat, rhs, body) }
    | ELet (pat, rhs, body) -> { e with e = ELet (pat, rhs, walk body) }
    | EMatch (scruts, cases) -> (
        let cases_with_groups =
          List.map
            (fun c ->
              let g =
                Option.map (fun gm -> resolve_arm gm f.name c) cfg.group_map
              in
              (c, g))
            cases
        in
        if not filtering then e
        else
          let keep (c, g_opt) =
            if is_implicit_default c then true
            else
              match g_opt with
              | Some g -> group_enabled cfg g
              | None -> f.untyped
          in
          let kept =
            List.filter_map
              (fun cg -> if keep cg then Some (fst cg) else None)
              cases_with_groups
          in
          let ends_with_catch_all =
            match List.rev kept with
            | { pat; guard = None; _ } :: _ -> is_catch_all pat
            | _ -> false
          in
          let kept =
            if ends_with_catch_all then kept
            else
              let sty =
                match scruts with
                | [ s ] -> s.ety
                | _ -> TTuple (List.map (fun s -> s.ety) scruts)
              in
              let wild_pat = { p = PAny; pty = sty; ploc = f.floc; pid = 0 } in
              let fallback =
                {
                  pat = wild_pat;
                  guard = None;
                  body = spec;
                  rule = Some "default";
                  cloc = { f.floc with loc_ghost = true };
                  alt = [];
                }
              in
              kept @ [ fallback ]
          in
          match kept with
          | [ { pat; guard = None; body; _ } ]
            when (not cfg.instrument_rules) && is_catch_all pat ->
              body
          | _ -> { e with e = EMatch (scruts, kept) })
    | _ -> e
  in
  { f with body = walk f.body }

let filter_program (cfg : config) (p : program) : program =
  validate_config cfg;
  let filtering =
    cfg.no_rules || cfg.disable_groups <> [] || cfg.only_groups <> []
  in
  let no_comm = effective_no_comm_order cfg in
  if (not filtering) && cfg.group_map = None && not no_comm then p
  else
    let fns =
      List.map
        (fun (f : fn) ->
          if Option.is_some f.spec then filter_rule_fn cfg ~filtering f else f)
        p.fns
    in
    let fns =
      if no_comm then
        List.filter_map
          (fun (f : fn) ->
            if f.name = "mk_commut_binop" then None
            else
              Some
                {
                  f with
                  body = strip_comm_order f.body;
                  spec = Option.map strip_comm_order f.spec;
                })
          fns
      else fns
    in
    { p with fns }

let assign_counters (cfg : config) (p : program) :
    (string * string * string) array * (string * string, int) Hashtbl.t =
  let tbl = Hashtbl.create 512 in
  let entries = ref [] in
  let next = ref 0 in
  let register fn_name arm group =
    if not (Hashtbl.mem tbl (fn_name, arm)) then (
      Hashtbl.add tbl (fn_name, arm) !next;
      entries := (fn_name, arm, group) :: !entries;
      incr next)
  in
  let rec collect fn_name (e : expr) =
    match e.e with
    | EAssert (_, body) | ELet (_, _, body) -> collect fn_name body
    | EMatch (_, cases) ->
        List.iter
          (fun (c : case) ->
            let arm = Option.value ~default:"default" c.rule in
            let group =
              if is_implicit_default c then "DEFAULT"
              else
                match cfg.group_map with
                | Some gm -> resolve_arm gm fn_name c
                | None -> if arm = "default" then "DEFAULT" else "UNGROUPED"
            in
            register fn_name arm group)
          cases
    | _ -> register fn_name "default" "DEFAULT"
  in
  List.iter
    (fun (f : fn) -> if Option.is_some f.spec then collect f.name f.body)
    p.fns;
  (Array.of_list (List.rev !entries), tbl)
