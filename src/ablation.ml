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
}

let default : config =
  {
    group_map = None;
    disable_groups = [];
    only_groups = [];
    no_rules = false;
    no_comm_order = false;
    instrument_rules = false;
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
  || cfg.no_rules
  ||
  match cfg.group_map with
  | Some { comm = Some g; _ }
    when cfg.disable_groups <> [] || cfg.only_groups <> [] ->
      not (group_enabled cfg g)
  | _ -> false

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
        cfg.only_groups

let is_lit_constr (c : constr) : bool = List.mem c.c_name !lang.notations
let lit_constrs () : constr list = List.filter is_lit_constr !lang.constrs

let rec unwrap_as (p : pat) : pat =
  match p.p with PAs (p', _) -> unwrap_as p' | _ -> p

let is_lit_pat (p : pat) : bool =
  match (unwrap_as p).p with PConstr (c, _) -> is_lit_constr c | _ -> false

let is_literal_only_pat (p : pat) : bool =
  let ps = match p.p with PTuple l -> l | _ -> [ p ] in
  let term_ps = List.filter (fun q -> q.pty = TTerm) ps in
  term_ps <> [] && List.for_all is_lit_pat term_ps

let is_unconstrained_arg (p : pat) : bool =
  match (unwrap_as p).p with PAny | PVar _ -> true | _ -> false

let is_general_lit_pat (p : pat) : bool =
  match (unwrap_as p).p with
  | PConstr (c, args) ->
      is_lit_constr c && List.for_all is_unconstrained_arg args
  | _ -> false

let is_general_literal_fold_pat (p : pat) : bool =
  let ps = match p.p with PTuple l -> l | _ -> [ p ] in
  let term_ps = List.filter (fun q -> q.pty = TTerm) ps in
  term_ps <> [] && List.for_all is_general_lit_pat term_ps

let head_op_of_spec (e : expr) : string option =
  match e.e with
  | ENode (k, _) -> (
      match k.e with
      | EConstr (op_k, { e = EConstr (op, _); _ } :: _)
        when List.mem op_k.c_name !lang.node_kinds ->
          Some op.c_name
      | ECall ("mk_commut_binop", { e = EConstr (op, _); _ } :: _) ->
          Some op.c_name
      | EConstr (op, _) -> Some op.c_name
      | _ -> None)
  | _ -> None

let compute_lit_returning_fns (p : program) : string list =
  let rec returns_lit known (e : expr) : bool =
    match e.e with
    | ENode ({ e = EConstr (c, _); _ }, _) | EConstr (c, _) -> is_lit_constr c
    | ECall (f, _) -> List.mem f known
    | ELet (_, _, b) | ELetFun (_, _, _, b) | EAssert (_, b) ->
        returns_lit known b
    | EIf (_, t, f) -> returns_lit known t && returns_lit known f
    | EMatch (_, cases) ->
        cases <> []
        && List.for_all (fun (c : case) -> returns_lit known c.body) cases
    | _ -> false
  in
  let init =
    List.filter_map
      (fun (pr : prim) ->
        if pr.pargs = [] && pr.pret = TTerm then Some pr.pname else None)
      p.prims
  in
  let helpers = List.filter (fun (f : fn) -> Option.is_none f.spec) p.fns in
  let rec fix known =
    let added =
      List.filter_map
        (fun (f : fn) ->
          if
            f.ret = TTerm
            && (not (List.mem f.name known))
            && returns_lit known f.body
          then Some f.name
          else None)
        helpers
    in
    if added = [] then known else fix (added @ known)
  in
  fix init

let collect_lit_vars (p : pat) : string list =
  let rec go acc (p : pat) =
    match p.p with
    | PAs (p', x) ->
        let acc = if is_lit_pat p' then x :: acc else acc in
        go acc p'
    | PTuple l | PConstr (_, l) -> List.fold_left go acc l
    | PSome q -> go acc q
    | PCons (a, b) | POr (a, b) | PComm (a, b) -> go (go acc a) b
    | PRecord fs -> List.fold_left (fun acc (_, q) -> go acc q) acc fs
    | PAny | PVar _ | PInt _ | PBool _ | PUnit | PNone | PNil -> acc
  in
  go [] p

let is_lit_expr (lit_fns : string list) (lit_vars : string list) (e : expr) :
    bool =
  match e.e with
  | EVar x -> List.mem x lit_vars
  | ENode ({ e = EConstr (c, _); _ }, _) | EConstr (c, _) -> is_lit_constr c
  | ECall (f, _) -> List.mem f lit_fns
  | _ -> false

let calls_lost_fold_on_lits (lost_fns : string list) (lit_fns : string list)
    (lit_vars : string list) (e : expr) : bool =
  let rec go lvars (e : expr) : bool =
    match e.e with
    | ECall (g, args) ->
        let term_args = List.filter (fun a -> a.ety = TTerm) args in
        let hit =
          List.mem g lost_fns
          && term_args <> []
          && List.for_all (is_lit_expr lit_fns lvars) term_args
        in
        hit || List.exists (go lvars) args
    | ELet ({ p = PVar x; _ }, rhs, body) ->
        go lvars rhs
        ||
        let lvars =
          if rhs.ety = TTerm && is_lit_expr lit_fns lvars rhs then x :: lvars
          else List.filter (fun v -> v <> x) lvars
        in
        go lvars body
    | ELet (_, rhs, body) -> go lvars rhs || go lvars body
    | ELetFun (_, _, a, b)
    | ENode (a, b)
    | EBinop (_, a, b)
    | ECons (a, b)
    | EAssert (a, b) ->
        go lvars a || go lvars b
    | EUnop (_, a) | ESome a | EField (a, _) -> go lvars a
    | EIf (a, b, c) -> go lvars a || go lvars b || go lvars c
    | EConstr (_, l) | ELocalCall (_, l) | ETuple l | EArray l ->
        List.exists (go lvars) l
    | EApply (a, l) -> go lvars a || List.exists (go lvars) l
    | ERecord l -> List.exists (fun (_, a) -> go lvars a) l
    | EMatch (scruts, cases) ->
        List.exists (go lvars) scruts
        || List.exists
             (fun (c : case) ->
               Option.fold ~none:false ~some:(go lvars) c.guard
               || go lvars c.body)
             cases
    | EVar _ | EInt _ | EBool _ | EUnit | ENone | ENil | EUnreachable
    | EGlobal _ ->
        false
  in
  go lit_vars e

let not_is_lit_expr (lits : constr list) (x : string) : expr =
  let mk_b b = { e = EBool b; ety = TBool; eloc = Location.none } in
  let lit_cases =
    List.map
      (fun lc ->
        let args =
          List.map
            (fun a ->
              { p = PAny; pty = arg_ty a; ploc = Location.none; pid = 0 })
            lc.c_args
        in
        {
          pat =
            {
              p = PConstr (lc, args);
              pty = TTerm;
              ploc = Location.none;
              pid = 0;
            };
          guard = None;
          body = mk_b false;
          rule = None;
          cloc = Location.none;
          alt = [];
        })
      lits
  in
  let wild_case =
    {
      pat = { p = PAny; pty = TTerm; ploc = Location.none; pid = 0 };
      guard = None;
      body = mk_b true;
      rule = None;
      cloc = Location.none;
      alt = [];
    }
  in
  {
    e =
      EMatch
        ( [ { e = EVar x; ety = TTerm; eloc = Location.none } ],
          lit_cases @ [ wild_case ] );
    ety = TBool;
    eloc = Location.none;
  }

let guard_case_for_lost_folds ~(lost_ops : string list)
    ~(lost_fns : string list) ~(lit_fns : string list) ~(lits : constr list)
    (c : case) : case option =
  if lost_fns = [] || lits = [] || is_implicit_default c then Some c
  else
    let lit_vars = collect_lit_vars c.pat in
    if not (calls_lost_fold_on_lits lost_fns lit_fns lit_vars c.body) then
      Some c
    else
      let fresh_n = ref 0 in
      let fresh_var () =
        incr fresh_n;
        Printf.sprintf "kanon__ab_%d" !fresh_n
      in
      let impossible = ref false in
      let clauses = ref [] in
      let rec walk_pat (p : pat) : pat =
        match p.p with
        | PConstr (op_k, ({ p = PConstr (op, _); _ } as op_pat) :: term_pats)
          when List.mem op_k.c_name !lang.node_kinds
               && List.mem op.c_name lost_ops ->
            let can_be_all_lits = ref true in
            let vars = ref [] in
            let term_pats' =
              List.map
                (fun tp ->
                  if tp.pty <> TTerm then tp
                  else if is_lit_pat tp then tp
                  else
                    match tp.p with
                    | PVar x ->
                        vars := x :: !vars;
                        tp
                    | PAs ({ p = PAny | PVar _; _ }, x) ->
                        vars := x :: !vars;
                        tp
                    | PAny ->
                        let x = fresh_var () in
                        vars := x :: !vars;
                        { tp with p = PVar x }
                    | _ ->
                        can_be_all_lits := false;
                        walk_pat tp)
                term_pats
            in
            (if !can_be_all_lits then
               match List.rev !vars with
               | [] -> impossible := true
               | xs ->
                   let disj =
                     List.fold_left
                       (fun acc x ->
                         let e = not_is_lit_expr lits x in
                         match acc with
                         | None -> Some e
                         | Some prev ->
                             Some
                               {
                                 e = EBinop (Or, prev, e);
                                 ety = TBool;
                                 eloc = Location.none;
                               })
                       None xs
                   in
                   Option.iter (fun g -> clauses := g :: !clauses) disj);
            { p with p = PConstr (op_k, op_pat :: term_pats') }
        | PAs (p', x) -> { p with p = PAs (walk_pat p', x) }
        | PTuple l -> { p with p = PTuple (List.map walk_pat l) }
        | PConstr (k, l) -> { p with p = PConstr (k, List.map walk_pat l) }
        | PSome q -> { p with p = PSome (walk_pat q) }
        | PCons (a, b) -> { p with p = PCons (walk_pat a, walk_pat b) }
        | PRecord fs ->
            { p with p = PRecord (List.map (fun (k, q) -> (k, walk_pat q)) fs) }
        | POr (a, b) -> { p with p = POr (walk_pat a, walk_pat b) }
        | PComm (a, b) -> { p with p = PComm (walk_pat a, walk_pat b) }
        | PAny | PVar _ | PInt _ | PBool _ | PUnit | PNone | PNil -> p
      in
      let pat' = walk_pat c.pat in
      if !impossible then None
      else
        let extra =
          List.fold_left
            (fun acc g ->
              match acc with
              | None -> Some g
              | Some prev ->
                  Some
                    {
                      e = EBinop (And, prev, g);
                      ety = TBool;
                      eloc = Location.none;
                    })
            None (List.rev !clauses)
        in
        let guard' =
          match (extra, c.guard) with
          | None, g -> g
          | Some e, None -> Some e
          | Some e, Some g ->
              Some { e = EBinop (And, e, g); ety = TBool; eloc = Location.none }
        in
        Some { c with pat = pat'; guard = guard' }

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

let keep_case (cfg : config) (f : fn) (c, g_opt) =
  if is_implicit_default c then true
  else match g_opt with Some g -> group_enabled cfg g | None -> f.untyped

let collect_lost_folds (cfg : config) (p : program) : string list * string list
    =
  let lost_fns = ref [] in
  let lost_ops = ref [] in
  let rec walk f (e : expr) =
    match e.e with
    | EAssert (_, body) | ELet (_, _, body) -> walk f body
    | EMatch (_, cases) ->
        let cases_with_groups =
          List.map
            (fun (c : case) ->
              let g =
                Option.map (fun gm -> resolve_arm gm f.name c) cfg.group_map
              in
              (c, g))
            cases
        in
        let dropped_lit =
          List.exists
            (fun (c, g) ->
              (not (keep_case cfg f (c, g))) && is_literal_only_pat c.pat)
            cases_with_groups
        in
        let has_kept_general_lit =
          List.exists
            (fun (c, g) ->
              keep_case cfg f (c, g) && is_general_literal_fold_pat c.pat)
            cases_with_groups
        in
        if dropped_lit && not has_kept_general_lit then (
          if not (List.mem f.name !lost_fns) then
            lost_fns := f.name :: !lost_fns;
          match head_op_of_spec (Option.get f.spec) with
          | Some op when not (List.mem op !lost_ops) ->
              lost_ops := op :: !lost_ops
          | _ -> ())
    | _ -> ()
  in
  List.iter (fun (f : fn) -> if Option.is_some f.spec then walk f f.body) p.fns;
  (!lost_fns, !lost_ops)

let filter_rule_fn (cfg : config) ~filtering ~lost_fns ~lost_ops ~lit_fns ~lits
    (f : fn) : fn =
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
          let kept =
            List.filter_map
              (fun cg ->
                if keep_case cfg f cg then
                  guard_case_for_lost_folds ~lost_ops ~lost_fns ~lit_fns ~lits
                    (fst cg)
                else None)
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
    let lost_fns, lost_ops =
      if filtering && not cfg.no_rules then collect_lost_folds cfg p
      else ([], [])
    in
    let lit_fns = if lost_fns <> [] then compute_lit_returning_fns p else [] in
    let lits = if lost_fns <> [] then lit_constrs () else [] in
    let fns =
      List.map
        (fun (f : fn) ->
          if Option.is_some f.spec then
            filter_rule_fn cfg ~filtering ~lost_fns ~lost_ops ~lit_fns ~lits f
          else f)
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
