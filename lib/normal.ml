module Core = Checked

type checked = Core.t

module Block = struct
  type 'a application = Core.binding list * Core.binding list * 'a list * 'a

  type 'a proof = {
    commands : Syntax.proof_command list;
    formulas : (Syntax.expr * 'a) list;
    applications : (Syntax.proof_reference * 'a application) list;
    bindings : Core.binding list;
  }

  type 'a statement = { operation : 'a operation; span : Diagnostic.span }

  and 'a operation =
    | Bind of Core.binding * 'a
    | Set of Core.binding * 'a
    | Return of 'a
    | Assert of 'a
    | Have of 'a * Syntax.proof_reference * 'a application option
    | HaveBlock of 'a * 'a proof
    | Loop of 'a * 'a list * 'a option * 'a statement list
    | Branch of 'a * 'a statement list * 'a statement list
    | Eval of 'a
    | Lend of Core.binding * ('a, Core.binding) Storage.partition * 'a statement list
    | Region of Core.binding * 'a option * 'a statement list
    | Unpack of Core.binding * Core.binding * 'a
end

type dispatch =
  | External of Host.operation
  | Scoped of { ordinal : int; request : Core.typ; protocol : Core.resumption }

type value_type =
  | Data of Core.typ
  | U of Core.typ list * computation_type * Effect_row.t
  | U1 of Core.typ list * computation_type * Effect_row.t

and computation_type = F of value_type

type value = {
  id : int;
  at : Diagnostic.span;
  producer : computation option;
  typ : Core.typ;
  form : value_form;
}

and value_form =
  | Number of Z.t
  | Boolean of bool
  | Unit
  | Variable of Core.binding
  | Temporary of int
  | Thunk of Core.binding list * computation

and computation = {
  source : int;
  ctype : computation_type;
  span : Diagnostic.span;
  operation : operation;
}

and operation =
  | Return of value
  | Bind of int * computation * computation
  | Execute of instruction
  | Case of [ `And | `Or | `Implies | `If ] * value * computation * computation
  | MatchSum of value * (string * Core.binding option * computation) list
  | Quantify of Operator.quantifier * Core.binding * value * computation
  | Block of computation Block.statement list
  | ResumeScope of Core.binding * bool * computation
  | Snapshot of computation
  | Handle of
      Core.binding
      * computation
      * Core.binding
      * computation
      * (string * Core.binding option * computation) list

and instruction =
  | Read of Core.binding
  | Text of string
  | Vector of value list
  | Tuple of value list
  | Record of string * (string * value) list
  | Variant of string * value option
  | Projection of value * int
  | Unary of Operator.unary * value
  | Binary of Operator.eager * value * value
  | Index of value * value
  | Force of value * value list
  | Primitive of Operator.primitive * value list
  | Access of Container.definition * value list
  | Construct of Array_plan.definition * value list
  | Rank of int list * value * value list
  | Call of Core.function_id * Core.binding list * Core.typ list * value list
  | Resume of Core.binding * value
  | Perform of Core.binding * dispatch * value list

type statement = computation Block.statement

type function_decl = {
  symbol : Core.function_id;
  source : Syntax.function_decl;
  row : Effect_row.t;
  instances : Core.binding list;
  parameters : Core.binding list;
  dimensions : Core.binding list;
  result : Core.binding;
  witness : Core.binding option;
  requires : computation list;
  ensures : computation list;
  operation_conditions : (((Core.binding * string) * Core.binding) * computation) list;
  body : statement list;
}

(* Arrows are suspended computations. Backends erase the distinction
   only at the boundary where they need a runtime representation. *)
let rec classify = function
  | Core.AffineFunction (ps, r, row) -> U1 (ps, F (classify r), row)
  | Core.Function (ps, r, row) -> U (ps, F (classify r), row)
  | t -> Data t

let rec representation = function
  | U1 (ps, F r, row) -> Core.AffineFunction (ps, representation r, row)
  | U (ps, F r, row) -> Core.Function (ps, representation r, row)
  | Data t -> t

let value_type (v : value) = classify v.typ
let result_type { ctype = F t; _ } = representation t

type operation_contract = {
  type_parameters : int list;
  state_parameter : Core.binding option;
  request_condition : (Core.binding * computation) option;
  response_condition : (Core.binding * Core.binding * computation) option;
  footprint : Syntax.operation_footprint;
}

type t = {
  terms : (int, computation) Hashtbl.t;
  declarations : function_decl array;
  syntax : Syntax.program;
  handler_contracts : (int * computation Core.handler_contract) list;
  operation_contracts : ((string * string) * operation_contract) list;
  guards : Core.guard list;
  calls :
    (int
    * Diagnostic.span
    * Core.function_id
    * Core.function_id
    * computation list
    * computation list)
    list;
  obligations :
    (int * Diagnostic.span * Core.function_id * string * computation * computation list) list;
  invariants : (string * Core.binding list * Core.binding list * computation list) list;
  proofs : (Diagnostic.span * Core.function_id * computation) list;
  applications : (int * computation Block.application) list;
  paths : (string * (int list * int) list) list;
  constructions : (int * Diagnostic.span) list;
  callbacks : (Diagnostic.span * Core.function_id) list;
  substitutions : (int * ((int * Core.typ) list * (int * Core.dim) list)) list;
  call_types : (int * Core.typ list) list;
  call_effects : (int * Effect_row.t) list;
  checked_closures : int list;
  inferred_copy : (string * string) list;
  call_instances : (int * Core.binding list) list;
}

let functions p = Array.to_list p.declarations
let syntax p = p.syntax
let function_by_id p (symbol : Core.function_id) = p.declarations.(symbol.slot)
let body p id = (function_by_id p id).body
let record_paths p name = Option.value ~default:[] (List.assoc_opt name p.paths)
let function_at p at = Core.location_of_function (fun f -> f.source) p.declarations at

let reachable_from p roots =
  Core.reachable_functions ~roots
    ~symbol:(fun f -> f.symbol)
    ~edges:(List.map (fun (_, _, caller, callee, _, _) -> (caller, callee)) p.calls)
    (functions p)

let reachable p ~entry =
  reachable_from p [ Core.entry_symbol ~symbol:(fun f -> f.symbol) entry (functions p) ]

let map_application term (ps, ds, args, formula) = (ps, ds, List.map term args, term formula)

let encode_proof term (p : Core.proof_block) : _ Block.proof =
  {
    commands = p.commands;
    bindings = p.bindings;
    formulas = List.map (fun (e, t) -> (e, term t)) p.formulas;
    applications = List.map (fun (r, a) -> (r, map_application term a)) p.applications;
  }

let operands = function
  | Read _ | Text _ -> []
  | Vector vs
  | Tuple vs
  | Primitive (_, vs)
  | Construct (_, vs)
  | Access (_, vs)
  | Call (_, _, _, vs)
  | Perform (_, _, vs) ->
      vs
  | Record (_, fields) -> List.map snd fields
  | Resume (_, v) | Projection (v, _) | Unary (_, v) -> [ v ]
  | Variant (_, v) -> Option.to_list v
  | Binary (_, a, b) | Index (a, b) -> [ a; b ]
  | Force (f, args) | Rank (_, f, args) -> f :: args

(* Immediate computations, excluding latent thunk bodies. *)
let rec block_roots body =
  List.concat_map
    (fun (s : statement) ->
      match s.operation with
      | Bind (_, x) | Set (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) -> [ x ]
      | Branch (c, yes, no) -> c :: (block_roots yes @ block_roots no)
      | Loop (c, _, _, body)
      | Lend (_, Storage.Split (c, _, _), body)
      | Lend (_, Storage.Focus (c, _), body)
      | Region (_, Some c, body) ->
          c :: block_roots body
      | Region (_, None, body) | Lend (_, Storage.Whole _, body) -> block_roots body
      | Have _ | HaveBlock _ -> [])
    body

let children c =
  match c.operation with
  | Bind (_, a, b) | Case (_, _, a, b) -> [ a; b ]
  | MatchSum (_, arms) -> List.map (fun (_, _, b) -> b) arms
  | Handle (_, body, _, ret, clauses) -> body :: ret :: List.map (fun (_, _, b) -> b) clauses
  | ResumeScope (_, _, b) | Snapshot b | Quantify (_, _, _, b) -> [ b ]
  | Block body -> block_roots body
  | Return _ | Execute _ -> []

let rec logical_block = function
  | [] | [ { Block.operation = Return _; _ } ] -> true
  | { Block.operation = Bind (b, _); _ } :: rest -> (not b.Core.mutable_) && logical_block rest
  | [ { Block.operation = Branch (_, a, b); _ } ] -> logical_block a && logical_block b
  | _ -> false

(* Conservative boundary for pure denotation of bounded predicates. *)
let rec has_effects c =
  let latent v = match v.form with Thunk (_, body) -> has_effects body | _ -> false in
  match c.operation with
  | Execute (Primitive ((`StorePush | `StoreTake | `StoreSize | `DropOwned), _))
  | Handle _
  | Execute (Resume _ | Perform _ | Call _ | Access _) ->
      true
  | Execute (Force (callback, _))
    when match callback.typ with
         | Core.AffineFunction _ -> true
         | Core.Function (parameters, _, row) ->
             (not (Effect_row.has_no_requests row))
             || List.exists
                  (function Core.Storage _ | Core.Capability (Declared _) -> true | _ -> false)
                  parameters
         | _ -> false ->
      true
  | Execute ins -> List.exists latent (operands ins)
  | Return v -> latent v
  | Block body when not (logical_block body) -> true
  | _ -> List.exists has_effects (children c)

(* Only a transfer into a store needs an independent activation. An
   indirect call can still share the enclosing mutable locations. *)
let transfers clause =
  match clause.operation with ResumeScope (_, detached, _) -> detached | _ -> false

let indirect_resumption clause =
  match clause.operation with
  | ResumeScope (k, _, body) ->
      let rec use v =
        match v.form with Variable b -> b.uid = k.uid | Thunk (_, body) -> visit body | _ -> false
      and visit c =
        (match c.operation with
        | Execute ins -> List.exists use (operands ins)
        | Return v | Case (_, v, _, _) | MatchSum (v, _) -> use v
        | _ -> false)
        || List.exists visit (children c)
      in
      visit body
  | _ -> false

(* A tail resumption is evidence passing: no continuation frame is needed.
   This transformation is driven by control position, never by a source grade. *)
let tail_response clause =
  match clause.operation with
  | ResumeScope (k, _, body) when not (indirect_resumption clause) ->
      let response =
        match k.typ with Core.AffineFunction ([ a ], _, _) -> a | _ -> assert false
      in
      let rec uses c =
        (match c.operation with
        | Execute (Resume (b, _)) -> b.uid = k.uid
        | Execute ins ->
            List.exists
              (fun v -> match v.form with Variable b -> b.uid = k.uid | _ -> false)
              (operands ins)
        | _ -> false)
        || List.exists uses (children c)
      in
      let rec rewrite c =
        let result operation = Some { c with ctype = F (classify response); operation } in
        match c.operation with
        | Execute (Resume (b, v)) when b.uid = k.uid -> result (Return v)
        | Bind (id, producer, rest) when not (uses producer) ->
            Option.map
              (fun rest ->
                { c with ctype = F (classify response); operation = Bind (id, producer, rest) })
              (rewrite rest)
        | Case (tag, test, yes, no) -> (
            match (rewrite yes, rewrite no) with
            | Some yes, Some no -> result (Case (tag, test, yes, no))
            | _ -> None)
        | _ when result_type c = Core.Bottom && not (uses c) -> Some c
        | _ -> None
      in
      rewrite body
  | _ -> None

module Temps = Map.Make (Int)

(* Shape equality can be guarded in checked Core. Normalization preserves those
   guards and must accept the same representation on both sides of a branch. *)
let rec same_representation a b =
  Core.same_type a b
  ||
  match (a, b) with
  | Core.Array (s, ds), Core.Array (t, es) ->
      same_representation s t
      && List.length ds = List.length es
      && List.for_all2
           (fun d e -> match (d, e) with Core.Known x, Core.Known y -> Z.equal x y | _ -> true)
           ds es
  | Core.Product ts, Core.Product us ->
      List.length ts = List.length us && List.for_all2 same_representation ts us
  | Core.Record (n, args, ds, fields), Core.Record (m, others, es, values) ->
      n = m
      && List.for_all2 same_representation args others
      && same_representation (Core.Array (Core.unit, ds)) (Core.Array (Core.unit, es))
      && List.map fst fields = List.map fst values
      && List.for_all2 (fun (_, t) (_, u) -> same_representation t u) fields values
  | Core.Sum (n, args, vs), Core.Sum (m, others, us) ->
      n = m
      && List.length args = List.length others
      && List.for_all2 same_representation args others
      && List.for_all2
           (fun (n, t) (m, u) ->
             n = m
             &&
             match (t, u) with
             | Some t, Some u -> same_representation t u
             | None, None -> true
             | _ -> false)
           vs us
  | ( (Core.AffineFunction (ps, r, row) | Core.Function (ps, r, row)),
      (Core.AffineFunction (qs, s, actual) | Core.Function (qs, s, actual)) ) ->
      Effect_row.requests row = Effect_row.requests actual
      && List.length ps = List.length qs
      && List.for_all2 same_representation ps qs
      && same_representation r s
  | Core.Ranked (rs, t), Core.Ranked (ss, u) -> rs = ss && same_representation t u
  | Core.Capability (Store a), Core.Capability (Store b) -> same_representation a b
  | Core.Storage (s, Interval (_, _)), Core.Storage (t, Interval (_, _)) -> s = t
  | Core.Storage (s, Cell _), Core.Storage (t, Cell _) -> same_representation s t
  | _ -> false

let compatible a b = a = Core.Bottom || b = Core.Bottom || same_representation a b

(* Tail position is semantic control position, including administrative binds
   and source return statements. It is never a programmer-supplied grade. *)
let tail_resumptions roots =
  let found = ref [] in
  let rec computation tail c =
    match c.operation with
    | ResumeScope (_, _, body) -> computation true body
    | Execute (Resume _) when tail -> found := c.source :: !found
    | Bind (uid, producer, ({ operation = Return { form = Temporary returned; _ }; _ } as body))
      when uid = returned ->
        computation tail producer;
        computation tail body
    | Bind (_, a, b) ->
        computation false a;
        computation tail b
    | Case (_, _, a, b) ->
        computation tail a;
        computation tail b
    | MatchSum (_, arms) -> List.iter (fun (_, _, b) -> computation tail b) arms
    | Return { form = Thunk (_, body); _ } -> computation false body
    | Execute instruction ->
        List.iter
          (fun (v : value) ->
            match v.form with Thunk (_, body) -> computation false body | _ -> ())
          (operands instruction)
    | Block body -> block tail body
    | _ -> List.iter (computation false) (children c)
  and returns_binding aliases (body : statement list) =
    match body with
    | [ { operation = Return { operation = Return { form = Variable b; _ }; _ }; _ } ] ->
        List.mem b.uid aliases
    | { operation = Bind (b, { operation = Return { form = Variable source; typ; _ }; _ }); _ }
      :: rest
      when List.mem source.uid aliases && b.typ = typ ->
        returns_binding (b.uid :: aliases) rest
    | _ -> false
  and block tail = function
    | [] -> ()
    | (s : statement) :: rest ->
        (match s.operation with
        | Return c -> computation tail c
        | Bind (b, c) when b.typ = result_type c && returns_binding [ b.uid ] rest ->
            computation tail c
        | Branch (c, a, b) ->
            computation false c;
            block tail a;
            block tail b
        | Region (_, None, b) | Lend (_, Storage.Whole _, b) -> block tail b
        | Region (_, Some c, b)
        | Lend (_, Storage.Split (c, _, _), b)
        | Lend (_, Storage.Focus (c, _), b) ->
            computation false c;
            block tail b
        | Loop (c, _, _, b) ->
            computation false c;
            block tail b
        | _ -> List.iter (computation false) (block_roots [ s ]));
        block tail rest
  in
  List.iter (computation false) roots;
  List.sort_uniq Int.compare !found

(* Source bindings have already passed Core's scope and resource checks. Check
   the new administrative scope and the value/computation boundary here. *)
let validate root =
  let require condition = if not condition then invalid_arg "invalid CBPV normalization" in
  let rec value scope (v : value) =
    match v.form with
    | Temporary id ->
        require (match Temps.find_opt id scope with Some t -> compatible t v.typ | None -> false)
    | Variable b -> require ((not b.mutable_) && compatible b.typ v.typ)
    | Thunk (parameters, body) -> (
        match value_type v with
        | U1 (arguments, F result, _) | U (arguments, F result, _) ->
            require (List.length parameters = List.length arguments);
            List.iter2
              (fun (b : Core.binding) t -> require (compatible b.typ t))
              parameters arguments;
            require (compatible (representation result) (result_type body));
            computation scope body
        | _ -> require false)
    | Number _ -> require (Core.numeric_type v.typ)
    | Boolean _ -> require (v.typ = Core.bool)
    | Unit -> require (v.typ = Core.unit)
  and computation scope (c : computation) =
    match c.operation with
    | Block body -> List.iter (computation scope) (block_roots body)
    | MatchSum (v, arms) ->
        value scope v;
        let variants =
          match v.typ with
          | Core.Sum (_, _, vs) -> vs
          | _ ->
              require false;
              []
        in
        require
          (List.sort compare (List.map fst variants)
          = List.sort compare (List.map (fun (n, _, _) -> n) arms));
        List.iter
          (fun (n, b, body) ->
            (match (List.assoc n variants, b) with
            | Some t, Some (b : Core.binding) -> require (compatible t b.typ)
            | None, None -> ()
            | _ -> require false);
            computation scope body;
            require (compatible (result_type c) (result_type body)))
          arms
    | Return v ->
        value scope v;
        require (compatible (result_type c) v.typ)
    | Bind (id, producer, body) ->
        require (id < -1 && not (Temps.mem id scope));
        computation scope producer;
        computation (Temps.add id (result_type producer) scope) body;
        require (compatible (result_type c) (result_type body))
    | Case (_, v, yes, no) ->
        value scope v;
        require (compatible Core.bool v.typ);
        computation scope yes;
        computation scope no;
        require
          (compatible (result_type c) (result_type yes)
          && compatible (result_type c) (result_type no))
    | Quantify (_, b, domain, body) ->
        value scope domain;
        (match domain.typ with
        | Core.Array (s, [ _ ]) -> require (compatible b.typ s)
        | _ -> require false);
        computation scope body;
        require (compatible Core.bool (result_type body) && result_type c = Core.bool)
    | ResumeScope (_, _, body) | Snapshot body ->
        computation scope body;
        require (compatible (result_type c) (result_type body))
    | Handle (instance, body, result, returned, clauses) ->
        computation scope body;
        computation scope returned;
        require
          (compatible result.typ (result_type body)
          && compatible (result_type c) (result_type returned));
        if List.exists (fun (_, _, clause) -> transfers clause) clauses then
          List.iter
            (fun (_, _, clause) ->
              match clause.operation with
              | ResumeScope (binder, _, body) ->
                  let tails = tail_resumptions [ clause ] in
                  let rec check c =
                    (match c.operation with
                    | Execute (Resume (k, _))
                      when k.uid = binder.uid && not (List.mem c.source tails) ->
                        Diagnostic.error c.span
                          "a transferable handler requires immediate resumes in tail position"
                    | _ -> ());
                    List.iter check (children c)
                  in
                  check body
              | _ -> ())
            clauses;
        let declared = List.map (fun (op, _, _) -> op) (Core.effect_operations instance.typ) in
        let handled = List.map (fun (op, _, _) -> op) clauses in
        require (declared <> [] && List.sort compare declared = List.sort compare handled);
        List.iter
          (fun (operation, argument, clause) ->
            computation scope clause;
            match Core.effect_signature instance.typ operation with
            | Some (request, _) ->
                require
                  (match argument with
                  | None -> request = Core.unit
                  | Some (b : Core.binding) -> compatible request b.typ);
                require (compatible (result_type c) (result_type clause))
            | None -> require false)
          clauses
    | Execute instruction -> (
        match instruction with
        | Resume (k, v) -> (
            value scope v;
            match k.typ with
            | Core.AffineFunction ([ response ], result, _) ->
                require (compatible response v.typ && compatible result (result_type c))
            | _ -> require false)
        | Variant (name, payload) -> (
            List.iter (value scope) (Option.to_list payload);
            match result_type c with
            | Core.Sum (_, _, vs) -> (
                match (List.assoc name vs, payload) with
                | Some t, Some v -> require (compatible t v.typ)
                | None, None -> ()
                | _ -> require false)
            | _ -> require false)
        | Force (f, args) -> (
            value scope f;
            List.iter (value scope) args;
            match (value_type f, c.ctype) with
            | (U1 (ps, F result, _) | U (ps, F result, _)), F actual ->
                require
                  (List.length args = List.length ps
                  && compatible (representation result) (representation actual));
                List.iter2 (fun p (v : value) -> require (compatible p v.typ)) ps args
            | _ -> require false)
        | Read b -> require (b.mutable_ && compatible b.typ (result_type c))
        | Text _ -> require (result_type c = Core.Scalar Syntax.String)
        | Vector vs -> (
            List.iter (value scope) vs;
            match result_type c with
            | Core.Array (s, [ Core.Known n ]) ->
                require (Z.equal n (Z.of_int (List.length vs)));
                List.iter (fun (v : value) -> require (compatible v.typ s)) vs
            | _ -> require false)
        | Tuple vs -> (
            List.iter (value scope) vs;
            match result_type c with
            | Core.Product ts ->
                require (List.length ts = List.length vs);
                List.iter2 (fun t (v : value) -> require (v.typ = Core.Bottom || t = v.typ)) ts vs
            | _ -> require false)
        | Record (name, fields) -> (
            List.iter (fun (_, v) -> value scope v) fields;
            match result_type c with
            | Core.Record (n, _, _, types) ->
                require
                  (n = name
                  && List.sort compare (List.map fst fields)
                     = List.sort compare (List.map fst types));
                List.iter
                  (fun (n, (v : value)) -> require (compatible (List.assoc n types) v.typ))
                  fields
            | _ -> require false)
        | Projection (v, i) -> (
            value scope v;
            match v.typ with
            | Core.Product ts when i >= 0 && i < List.length ts ->
                require (compatible (result_type c) (List.nth ts i))
            | Core.Record (_, _, _, fields) when i >= 0 && i < List.length fields ->
                require (compatible (result_type c) (snd (List.nth fields i)))
            | _ -> require false)
        | Rank (ranks, f, args) ->
            require (List.length ranks = List.length args && List.for_all (fun r -> r >= 0) ranks);
            List.iter (value scope) (f :: args)
        | Call (_, instances, types, vs) ->
            List.iter
              (fun (b : Core.binding) ->
                require (match b.typ with Core.Capability _ -> true | _ -> false))
              instances;
            require (List.length types = List.length vs);
            let guarded t = Core.map_dimensions (fun _ -> Core.Dynamic (-1)) t in
            List.iter2
              (fun t (v : value) ->
                value scope v;
                require (compatible (guarded t) (guarded v.typ)))
              types vs
        | Perform (instance, dispatch, vs) -> (
            List.iter (value scope) vs;
            match dispatch with
            | External operation ->
                require
                  (match instance.typ with
                  | Core.Capability (Core.Declared d) -> d.family = operation.Host.family
                  | _ -> false)
            | Scoped { ordinal; request; protocol } ->
                require
                  (match List.nth_opt (Core.effect_operations instance.typ) ordinal with
                  | Some (_, arg, response) -> arg = request && response = protocol
                  | None -> false);
                require
                  (match vs with
                  | [] -> request = Core.unit
                  | [ arg ] -> compatible request arg.typ
                  | _ -> false);
                require
                  (match protocol with
                  | Core.Abort -> result_type c = Core.Bottom
                  | Core.Once result -> compatible result (result_type c)))
        | Primitive (((`StorePush | `StoreTake | `StoreSize | `DropOwned) as op), vs) ->
            List.iter (value scope) vs;
            let result ty = compatible ty (result_type c) in
            require
              (match (op, vs) with
              | `StorePush, [ { typ = Core.Capability (Store t); _ }; v ] ->
                  compatible t v.typ && result Core.unit
              | `StoreTake, [ { typ = Core.Capability (Store t); _ }; i ] ->
                  i.typ = Core.Scalar Nat && result t
              | `StoreSize, [ { typ = Core.Capability (Store _); _ } ] -> result (Core.Scalar Nat)
              | `DropOwned, [ _ ] -> result Core.unit
              | _ -> false)
        | Construct (_, vs) | Access (_, vs) | Primitive (_, vs) -> List.iter (value scope) vs
        | Unary (_, v) ->
            value scope v;
            require (compatible (result_type c) v.typ)
        | Index (array, index) -> (
            value scope array;
            value scope index;
            match Core.index_signature array.typ index.typ with
            | Some (_, result) -> require (result = result_type c)
            | None -> require false)
        | Binary (_, a, b) ->
            value scope a;
            value scope b)
  in
  computation Temps.empty root

let normalizer ~terms ~call =
  let next = ref (-2) in
  let fresh () =
    let id = !next in
    decr next;
    id
  in
  let rec term (t : Core.term) =
    match Hashtbl.find_opt terms t.id with
    | Some c -> c
    | None ->
        let make operation =
          { source = t.id; ctype = F (classify t.typ); span = t.span; operation }
        in
        let return form =
          make (Return { id = t.id; at = t.span; producer = None; typ = t.typ; form })
        in
        let rec sequence id producer body =
          match producer.operation with
          | Bind (inner, prefix, suffix) -> make (Bind (inner, prefix, sequence id suffix body))
          | _ -> make (Bind (id, producer, body))
        in
        let rec operands xs finish =
          match xs with
          | [] -> finish []
          | x :: rest -> (
              let producer = term x in
              let continue v = operands rest (fun vs -> finish (v :: vs)) in
              match producer.operation with
              | Return v -> continue v
              | _ ->
                  let id = fresh () in
                  sequence id producer
                    (continue
                       {
                         id = x.id;
                         at = x.span;
                         producer = Some producer;
                         typ = x.typ;
                         form = Temporary id;
                       }))
        in
        let unary x f = operands [ x ] (function [ v ] -> f v | _ -> assert false) in
        let binary a b f = operands [ a; b ] (function [ a; b ] -> f a b | _ -> assert false) in
        let execute instruction = make (Execute instruction) in
        let c =
          match t.node with
          | Core.Number n -> return (Number n)
          | Core.Boolean b -> return (Boolean b)
          | Core.Variable b when not b.mutable_ -> return (Variable b)
          | Core.Variable b -> execute (Read b)
          | Core.StringLiteral s -> execute (Text s)
          | Core.Tuple [] -> return Unit
          | Core.Vector xs -> operands xs (fun vs -> execute (Vector vs))
          | Core.Tuple xs -> operands xs (fun vs -> execute (Tuple vs))
          | Core.RecordLiteral (name, fields) ->
              operands (List.map snd fields) (fun vs ->
                  execute (Record (name, List.map2 (fun (n, _) v -> (n, v)) fields vs)))
          | Core.Lambda (parameters, body) -> return (Thunk (parameters, term body))
          | Core.Projection (x, i) -> unary x (fun v -> execute (Projection (v, i)))
          | Core.Unary (op, x) -> unary x (fun v -> execute (Unary (op, v)))
          | Core.Binary (((`And | `Or | `Implies) as op), a, b) ->
              unary a (fun v ->
                  let constant b =
                    make
                      (Return
                         {
                           id = t.id;
                           at = t.span;
                           producer = None;
                           typ = Core.bool;
                           form = Boolean b;
                         })
                  in
                  let yes, no =
                    match op with
                    | `And -> (term b, constant false)
                    | `Or -> (constant true, term b)
                    | _ -> (term b, constant true)
                  in
                  make (Case (op, v, yes, no)))
          | Core.Binary ((#Operator.eager as op), a, b) ->
              binary a b (fun a b -> execute (Binary (op, a, b)))
          | Core.Index (a, b) -> binary a b (fun a b -> execute (Index (a, b)))
          | Core.Primitive (`Apply, f :: args) ->
              operands (f :: args) (function
                | f :: args -> execute (Force (f, args))
                | [] -> assert false)
          | Core.Primitive (`RefBorrow, [ ({ node = Core.Variable b; _ } as source); path ]) ->
              operands [ path ] (fun paths ->
                  let path = List.hd paths in
                  execute
                    (Primitive
                       ( `RefBorrow,
                         [
                           {
                             id = source.id;
                             at = source.span;
                             producer = None;
                             typ = source.typ;
                             form = Variable { b with mutable_ = false };
                           };
                           path;
                         ] )))
          | Core.Primitive (name, args) ->
              operands args (fun vs ->
                  match Container.find name with
                  | Some definition -> execute (Access (definition, vs))
                  | None -> (
                      match Array_plan.find name with
                      | Some definition -> execute (Construct (definition, vs))
                      | None -> execute (Primitive (name, vs))))
          | Core.Rank (ranks, f, args) ->
              operands (f :: args) (function
                | f :: args -> execute (Rank (ranks, f, args))
                | _ -> assert false)
          | Core.ProofApply _ -> invalid_arg "theorem in executable code"
          | Core.Call (name, args) -> operands args (fun vs -> execute (call t name vs))
          | Core.Perform (instance, op, args) ->
              let dispatch =
                match op with
                | Core.Host_operation operation -> External operation
                | Core.Scoped_operation ordinal ->
                    let _, request, protocol =
                      List.nth (Core.effect_operations instance.typ) ordinal
                    in
                    Scoped { ordinal; request; protocol }
              in
              operands args (fun vs -> execute (Perform (instance, dispatch, vs)))
          | Core.Conditional (c, a, b) -> unary c (fun v -> make (Case (`If, v, term a, term b)))
          | Core.Variant (name, payload) ->
              operands (Option.to_list payload) (fun vs ->
                  execute
                    (Variant (name, match vs with [] -> None | [ v ] -> Some v | _ -> assert false)))
          | Core.MatchSum (x, arms) ->
              unary x (fun v ->
                  make (MatchSum (v, List.map (fun (n, b, t) -> (n, b, term t)) arms)))
          | Core.Block body -> make (Block (block body))
          | Core.Old x -> make (Snapshot (term x))
          | Core.ResumeScope (k, detached, x) -> make (ResumeScope (k, detached, term x))
          | Core.Resume (k, x) -> unary x (fun v -> execute (Resume (k, v)))
          | Core.Quantify (q, b, domain, body) ->
              unary domain (fun v -> make (Quantify (q, b, v, term body)))
          | Core.Handle (instance, body, result, returned, clauses) ->
              make
                (Handle
                   ( instance,
                     term body,
                     result,
                     term returned,
                     List.map (fun (op, a, c) -> (op, a, term c)) clauses ))
        in
        Hashtbl.add terms t.id c;
        c
  and block body =
    List.map
      (fun (s : Core.statement) ->
        let open Block in
        let operation =
          match s.operation with
          | Core.Bind (b, x) -> Bind (b, term x)
          | Core.Set (b, x) -> Set (b, term x)
          | Core.Return x -> Return (term x)
          | Core.Assert x -> Assert (term x)
          | Core.Eval x -> Eval (term x)
          | Core.Unpack (w, b, x) -> Unpack (w, b, term x)
          | Core.Have (x, r, a) -> Have (term x, r, Option.map (map_application term) a)
          | Core.HaveBlock (x, proof) -> HaveBlock (term x, encode_proof term proof)
          | Core.Loop (c, invariants, decreases, body) ->
              Loop (term c, List.map term invariants, Option.map term decreases, block body)
          | Core.Branch (c, a, b) -> Branch (term c, block a, block b)
          | Core.Lend (p, Storage.Split (c, l, r), b) ->
              Lend (p, Storage.Split (term c, l, r), block b)
          | Core.Region (r, None, b) -> Region (r, None, block b)
          | Core.Lend (p, Storage.Whole v, b) -> Lend (p, Storage.Whole v, block b)
          | Core.Lend (p, Storage.Focus (path, v), b) ->
              Lend (p, Storage.Focus (term path, v), block b)
          | Core.Region (b, Some c, xs) -> Region (b, Some (term c), block xs)
        in
        { operation; span = s.span })
      body
  in
  let computation t =
    let c = term t in
    validate c;
    c
  in
  (computation, block)

(* Standalone theorem and proof terms have no program call table. Their
   observations record actual argument types. Only normalize can construct
   executable blocks, where calls also carry instances and formal guards. *)
let specification t =
  let call _ name vs = Call (name, [], List.map (fun (v : value) -> v.typ) vs, vs) in
  let computation, _ = normalizer ~terms:(Hashtbl.create 8) ~call in
  computation t

let validate_program p =
  let require b = if not b then invalid_arg "invalid CBPV program" in
  let rec statements result body =
    List.iter
      (fun (s : statement) ->
        match s.operation with
        | Bind (b, x) -> require (compatible b.typ (result_type x))
        | Set (b, x) -> require (b.mutable_ && compatible b.typ (result_type x))
        | Return x -> require (compatible result (result_type x))
        | Assert c -> require (compatible Core.bool (result_type c))
        | Branch (c, a, b) ->
            require (compatible Core.bool (result_type c));
            statements result a;
            statements result b
        | Loop (c, inv, _, b) ->
            require (compatible Core.bool (result_type c));
            List.iter (fun (i : computation) -> require (compatible Core.bool (result_type i))) inv;
            statements result b
        | Region (_, _, b) | Lend (_, _, b) -> statements result b
        | Have _ | HaveBlock _ | Eval _ | Unpack _ -> ())
      body
  in
  List.iter
    (fun (_, h) ->
      List.iter
        (fun goal ->
          validate goal;
          require (compatible Core.bool (result_type goal)))
        (h.Core.handler_invariants @ List.map snd (Option.to_list h.answer_condition)))
    p.handler_contracts;
  List.iter
    (fun (_, contract) ->
      List.iter
        (fun condition ->
          validate condition;
          require (compatible Core.bool (result_type condition)))
        (List.filter_map Fun.id
           [
             Option.map snd contract.request_condition;
             Option.map (fun (_, _, condition) -> condition) contract.response_condition;
           ]))
    p.operation_contracts;
  Array.iteri
    (fun slot fn ->
      require (fn.symbol.slot = slot);
      List.iter
        (fun c ->
          validate c;
          require (compatible Core.bool (result_type c)))
        (fn.requires @ fn.ensures @ List.map snd fn.operation_conditions);
      statements fn.result.typ fn.body;
      List.iter validate (block_roots fn.body))
    p.declarations

let map_handler f (id, (h : _ Core.handler_contract)) =
  ( id,
    {
      h with
      handler_invariants = List.map f h.handler_invariants;
      answer_condition = Option.map (fun (b, g) -> (b, f g)) h.answer_condition;
    } )

let normalize (program : Core.t) =
  let terms = Hashtbl.create 128 in
  let call t name vs = Call (name, Core.call_instances program t, Core.call_types program t, vs) in
  let term, block = normalizer ~terms ~call in
  let many = List.map term in
  let declaration (f : Core.function_decl) =
    {
      symbol = f.symbol;
      source = f.source;
      row = f.row;
      instances = f.instances;
      parameters = f.parameters;
      dimensions = f.dimensions;
      result = f.result;
      witness = f.witness;
      requires = many f.requires;
      ensures = many f.ensures;
      operation_conditions = List.map (fun (b, x) -> (b, term x)) f.operation_conditions;
      body = block f.body;
    }
  in
  let declarations = Array.map declaration program.functions in
  let p =
    {
      terms;
      declarations;
      syntax = program.syntax;
      guards = program.guards;
      calls =
        List.map
          (fun (c : Core.call_obligation) ->
            (c.call_id, c.at, c.caller, c.callee, many c.arguments, many c.context))
          program.calls;
      obligations =
        List.map
          (fun (c : Core.safety_obligation) ->
            (c.site, c.at, c.caller, c.reason, term c.proposition, many c.context))
          program.obligations;
      proofs =
        List.map
          (fun (c : Core.proof_obligation) -> (c.at, c.caller, term c.claim))
          program.proof_obligations;
      invariants =
        List.map
          (fun (c : Core.record_invariant) -> (c.record, c.fields, c.dimensions, many c.clauses))
          program.record_invariants;
      applications =
        List.map (fun (id, a) -> (id, map_application term a)) program.proof_applications;
      substitutions = program.call_substitutions;
      paths = program.record_paths;
      constructions = program.constructions;
      callbacks = program.callback_contracts;
      handler_contracts = List.map (map_handler term) program.handler_contracts;
      operation_contracts =
        List.map
          (fun (key, (contract : Core.operation_contract)) ->
            ( key,
              {
                type_parameters = contract.type_parameters;
                state_parameter = contract.state_parameter;
                request_condition =
                  Option.map (fun (a, x) -> (a, term x)) contract.request_condition;
                response_condition =
                  Option.map (fun (a, b, x) -> (a, b, term x)) contract.response_condition;
                footprint = contract.footprint;
              } ))
          program.operation_contracts;
      call_types = program.call_types;
      call_effects = program.call_effects;
      checked_closures = program.checked_closures;
      inferred_copy = program.inferred_copy;
      call_instances = program.call_instances;
    }
  in
  validate_program p;
  p

(* The proof language observes the expression denoted by a computation.
   Temporaries point to their normalized producer, including its original
   binds, so readback works for an isolated operand as well as a whole block. *)
let rec site (v : value) : Core.term =
  let node : Core.node =
    match v.form with
    | Number n -> Number n
    | Boolean b -> Boolean b
    | Unit -> Tuple []
    | Variable b -> Variable b
    | Thunk (ps, c) -> Lambda (ps, origin c)
    | Temporary _ -> (origin (Option.get v.producer)).node
  in
  { id = v.id; span = v.at; typ = v.typ; node }

and origin (c : computation) : Core.term =
  let vs = List.map site in
  let arms = List.map (fun (n, b, x) -> (n, b, origin x)) in
  let node : Core.node =
    match c.operation with
    | Return v -> (site v).node
    | Bind (_, _, body) -> (origin body).node
    | Case (`If, v, a, b) -> Conditional (site v, origin a, origin b)
    | Case (`Or, v, _, b) -> Binary (`Or, site v, origin b)
    | Case (((`And | `Implies) as op), v, a, _) -> Binary ((op :> Operator.binary), site v, origin a)
    | MatchSum (v, xs) -> MatchSum (site v, arms xs)
    | Quantify (q, b, v, x) -> Quantify (q, b, site v, origin x)
    | Block b -> Block (read_block b)
    | ResumeScope (k, detached, x) -> ResumeScope (k, detached, origin x)
    | Snapshot x -> Old (origin x)
    | Handle (i, x, b, r, xs) -> Handle (i, origin x, b, origin r, arms xs)
    | Execute ins -> (
        match ins with
        | Read b -> Variable b
        | Text s -> StringLiteral s
        | Vector xs -> Vector (vs xs)
        | Tuple xs -> Tuple (vs xs)
        | Record (n, xs) -> RecordLiteral (n, List.map (fun (n, v) -> (n, site v)) xs)
        | Variant (n, x) -> Variant (n, Option.map site x)
        | Projection (x, i) -> Projection (site x, i)
        | Unary (op, x) -> Unary (op, site x)
        | Binary (op, a, b) -> Binary ((op :> Operator.binary), site a, site b)
        | Index (a, b) -> Index (site a, site b)
        | Force (f, args) -> Primitive (`Apply, vs (f :: args))
        | Primitive (op, args) -> Primitive (op, vs args)
        | Access (d, args) -> Primitive (d.source, vs args)
        | Construct (d, args) -> Primitive ((d.source :> Operator.primitive), vs args)
        | Rank (rs, f, args) -> Rank (rs, site f, vs args)
        | Call (f, _, _, args) -> Call (f, vs args)
        | Resume (k, v) -> Resume (k, site v)
        | Perform (b, d, args) ->
            Perform
              ( b,
                (match d with
                | External op -> Host_operation op
                | Scoped s -> Scoped_operation s.ordinal),
                vs args ))
  in
  { id = c.source; span = c.span; typ = result_type c; node }

and proof (p : computation Block.proof) : Core.proof_block =
  {
    commands = p.commands;
    bindings = p.bindings;
    formulas = List.map (fun (e, c) -> (e, origin c)) p.formulas;
    applications = List.map (fun (r, a) -> (r, map_application origin a)) p.applications;
  }

and read_block body =
  List.map
    (fun (s : statement) ->
      let operation : Core.operation =
        match s.operation with
        | Bind (b, x) -> Bind (b, origin x)
        | Set (b, x) -> Set (b, origin x)
        | Return x -> Return (origin x)
        | Assert x -> Assert (origin x)
        | Eval x -> Eval (origin x)
        | Unpack (w, b, x) -> Unpack (w, b, origin x)
        | Have (x, r, a) -> Have (origin x, r, Option.map (map_application origin) a)
        | HaveBlock (x, p) -> HaveBlock (origin x, proof p)
        | Loop (x, is, d, b) ->
            Loop (origin x, List.map origin is, Option.map origin d, read_block b)
        | Branch (x, a, b) -> Branch (origin x, read_block a, read_block b)
        | Lend (p, Storage.Split (x, l, r), b) ->
            Lend (p, Storage.Split (origin x, l, r), read_block b)
        | Lend (p, Storage.Whole v, b) -> Lend (p, Storage.Whole v, read_block b)
        | Lend (p, Storage.Focus (path, v), b) ->
            Lend (p, Storage.Focus (origin path, v), read_block b)
        | Region (r, x, b) -> Region (r, Option.map origin x, read_block b)
      in
      { Core.operation; span = s.span })
    body

let application a = map_application origin a

let readback p : Core.t =
  let many = List.map origin in
  let declaration (f : function_decl) : Core.function_decl =
    {
      symbol = f.symbol;
      source = f.source;
      row = f.row;
      instances = f.instances;
      parameters = f.parameters;
      dimensions = f.dimensions;
      result = f.result;
      witness = f.witness;
      requires = many f.requires;
      ensures = many f.ensures;
      operation_conditions = List.map (fun (b, x) -> (b, origin x)) f.operation_conditions;
      body = read_block f.body;
    }
  in
  {
    functions = Array.map declaration p.declarations;
    syntax = p.syntax;
    handler_contracts = List.map (map_handler origin) p.handler_contracts;
    operation_contracts =
      List.map
        (fun (key, contract) ->
          ( key,
            {
              Core.type_parameters = contract.type_parameters;
              state_parameter = contract.state_parameter;
              request_condition =
                Option.map (fun (a, x) -> (a, origin x)) contract.request_condition;
              response_condition =
                Option.map (fun (a, b, x) -> (a, b, origin x)) contract.response_condition;
              footprint = contract.footprint;
            } ))
        p.operation_contracts;
    guards = p.guards;
    calls =
      List.map
        (fun (call_id, at, caller, callee, args, ctx) ->
          { Core.call_id; at; caller; callee; arguments = many args; context = many ctx })
        p.calls;
    obligations =
      List.map
        (fun (site, at, caller, reason, x, ctx) ->
          { Core.site; at; caller; reason; proposition = origin x; context = many ctx })
        p.obligations;
    proof_obligations =
      List.map (fun (at, caller, x) -> { Core.at; caller; claim = origin x }) p.proofs;
    record_invariants =
      List.map
        (fun (record, fields, dimensions, xs) ->
          { Core.record; fields; dimensions; clauses = many xs })
        p.invariants;
    proof_applications = List.map (fun (id, a) -> (id, application a)) p.applications;
    call_substitutions = p.substitutions;
    record_paths = p.paths;
    constructions = p.constructions;
    callback_contracts = p.callbacks;
    call_types = p.call_types;
    call_effects = p.call_effects;
    checked_closures = p.checked_closures;
    inferred_copy = p.inferred_copy;
    call_instances = p.call_instances;
  }

let find program (term : Core.term) = Hashtbl.find program.terms term.id

(* External requests use a flat ABI to avoid tuple allocation on the host
   path. Scoped requests already carry a single, typed payload. *)
let protocol (instance : Core.binding) dispatch =
  let ops = Core.effect_operations instance.typ in
  match dispatch with
  | External op ->
      let ordinal = Option.get (List.find_index (fun (name, _, _) -> name = op.Host.name) ops) in
      let _, request, response = List.nth ops ordinal in
      (ordinal, request, response, Some op)
  | Scoped { ordinal; request; protocol } ->
      let name, _, _ = List.nth ops ordinal in
      let adapter =
        match instance.typ with
        | Core.Capability (Declared d) -> Host.operation d.family name
        | _ -> None
      in
      (ordinal, request, protocol, adapter)

let captures ?(types = []) parameters body =
  let found = ref Temps.empty in
  let add bound uid typ =
    if uid >= 0 && not (Temps.mem uid bound) then found := Temps.add uid typ !found
  in
  let rec typ bound = function
    | Core.Array (element, ds) ->
        typ bound element;
        List.iter
          (function Core.Symbol (uid, _) -> add bound uid (Core.Scalar Syntax.Nat) | _ -> ())
          ds
    | Core.Product ts -> List.iter (typ bound) ts
    | Core.Record (_, args, ds, fields) ->
        List.iter (typ bound) args;
        typ bound (Core.Array (Core.unit, ds));
        List.iter (fun (_, t) -> typ bound t) fields
    | Core.Sum (_, args, variants) ->
        List.iter (typ bound) args;
        List.iter (fun (_, t) -> List.iter (typ bound) (Option.to_list t)) variants
    | Core.AffineFunction (ps, r, _) | Core.Function (ps, r, _) ->
        List.iter (typ bound) ps;
        typ bound r
    | Core.Ranked (_, t) -> typ bound t
    | Core.Capability c -> List.iter (typ bound) (Core.capability_types c)
    | _ -> ()
  in
  let binding bound (b : Core.binding) =
    add bound b.uid b.typ;
    typ bound b.typ
  in
  let bind bound (b : Core.binding) = Temps.add b.uid b.typ bound in
  let rec value bound (v : value) =
    typ bound v.typ;
    match v.form with
    | Variable b -> binding bound b
    | Thunk (ps, body) -> thunk bound ps body
    | Temporary uid ->
        if not (Temps.mem uid bound) then invalid_arg "free CBPV temporary in closure"
    | Number _ | Boolean _ | Unit -> ()
  and thunk bound ps body =
    List.iter (fun (b : Core.binding) -> typ bound b.typ) ps;
    computation (List.fold_left bind bound ps) body
  and computation bound (c : computation) =
    typ bound (result_type c);
    match c.operation with
    | Return v -> value bound v
    | Bind (uid, producer, body) ->
        computation bound producer;
        computation (Temps.add uid (result_type producer) bound) body
    | Case (_, v, a, b) ->
        value bound v;
        computation bound a;
        computation bound b
    | MatchSum (v, arms) ->
        value bound v;
        List.iter
          (fun (_, b, t) -> computation (List.fold_left bind bound (Option.to_list b)) t)
          arms
    | Quantify (_, b, domain, body) ->
        value bound domain;
        computation (bind bound b) body
    | ResumeScope (k, _, body) -> computation (bind bound k) body
    | Snapshot body -> computation bound body
    | Block body -> block bound body
    | Handle (instance, body, result, returned, clauses) ->
        computation (bind bound instance) body;
        computation (bind bound result) returned;
        List.iter
          (fun (_, argument, clause) ->
            computation (List.fold_left bind bound (Option.to_list argument)) clause)
          clauses
    | Execute instruction -> (
        match instruction with
        | Variant (_, v) -> List.iter (value bound) (Option.to_list v)
        | Resume (k, v) ->
            binding bound k;
            value bound v
        | Read b -> binding bound b
        | Text _ -> ()
        | Call (_, instances, types, vs) ->
            List.iter (binding bound) instances;
            List.iter (typ bound) types;
            List.iter (value bound) vs
        | Vector vs | Tuple vs | Primitive (_, vs) | Construct (_, vs) | Access (_, vs) ->
            List.iter (value bound) vs
        | Force (f, args) | Rank (_, f, args) -> List.iter (value bound) (f :: args)
        | Record (_, fields) -> List.iter (fun (_, v) -> value bound v) fields
        | Perform (b, _, vs) ->
            binding bound b;
            List.iter (value bound) vs
        | Projection (v, _) | Unary (_, v) -> value bound v
        | Binary (_, a, b) | Index (a, b) ->
            value bound a;
            value bound b)
  and block bound = function
    | [] -> ()
    | (s : statement) :: rest ->
        let expression = computation bound in
        let bound_after =
          match s.operation with
          | Bind (b, x) ->
              expression x;
              typ bound b.typ;
              bind bound b
          | Unpack (w, b, x) ->
              expression x;
              bind (bind bound w) b
          | Set (b, x) ->
              binding bound b;
              expression x;
              bound
          | Return x | Assert x | Eval x ->
              expression x;
              bound
          | Branch (c, a, b) ->
              expression c;
              block bound a;
              block bound b;
              bound
          | Loop (c, _, _, body) ->
              expression c;
              block bound body;
              bound
          | Region (b, None, body) ->
              block (bind bound b) body;
              bound
          | Lend (p, Storage.Split (c, a, b), body) ->
              expression c;
              binding bound p;
              block (bind (bind bound a) b) body;
              bound
          | Region (b, Some c, body) ->
              expression c;
              block (bind bound b) body;
              bound
          | Lend (p, Storage.Whole b, body) ->
              binding bound p;
              block (bind bound b) body;
              bound
          | Lend (p, Storage.Focus (path, b), body) ->
              expression path;
              binding bound p;
              block (bind bound b) body;
              bound
          | Have _ | HaveBlock _ -> bound
        in
        block bound_after rest
  in
  List.iter (typ Temps.empty) types;
  thunk Temps.empty parameters body;
  Temps.bindings !found

let rec format_value fmt (v : value) =
  match v.form with
  | Number n -> Format.pp_print_string fmt (Z.to_string n)
  | Boolean b -> Format.pp_print_bool fmt b
  | Unit -> Format.pp_print_string fmt "()"
  | Variable b -> Format.fprintf fmt "%s#%d" b.name b.uid
  | Temporary id -> Format.fprintf fmt "t%d" (-id)
  | Thunk (bs, c) ->
      Format.fprintf fmt "thunk (lambda (%s) %a)"
        (String.concat "," (List.map (fun (b : Core.binding) -> b.name) bs))
        format c

and format fmt (c : computation) =
  let open Format in
  let values fmt vs = pp_print_list ~pp_sep:(fun fmt () -> fprintf fmt ", ") format_value fmt vs in
  match c.operation with
  | Return v -> fprintf fmt "return %a" format_value v
  | Bind (id, a, b) -> fprintf fmt "@[<v 0>bind t%d <- (%a);@,%a@]" (-id) format a format b
  | Case (_, v, a, b) ->
      fprintf fmt "case %a { true => (%a); false => (%a) }" format_value v format a format b
  | MatchSum (v, arms) ->
      fprintf fmt "match-sum %a { %a }" format_value v
        (pp_print_list
           ~pp_sep:(fun f () -> fprintf f "; ")
           (fun f (name, binder, body) ->
             fprintf f "%s%s => (%a)" name
               (match binder with None -> "" | Some b -> "(" ^ b.Core.name ^ ")")
               format body))
        arms
  | Quantify (q, b, v, c) ->
      fprintf fmt "%s %s in %a. (%a)" (Operator.name q) b.name format_value v format c
  | ResumeScope (k, _, c) -> fprintf fmt "affine %s (%a)" k.name format c
  | Snapshot c -> fprintf fmt "snapshot (%a)" format c
  | Block body ->
      fprintf fmt "@[<v 2>do@,%a@]@,end"
        (pp_print_list ~pp_sep:(fun fmt () -> fprintf fmt "@,") format_statement)
        body
  | Handle (b, c, r, ret, clauses) ->
      fprintf fmt "handle %s#%d (%a) return %s => (%a)" b.name b.uid format c r.name format ret;
      List.iter
        (fun (op, arg, clause) ->
          fprintf fmt " %s(%s) => (%a)" op
            (match arg with None -> "" | Some b -> b.Core.name)
            format clause)
        clauses
  | Execute i -> (
      match i with
      | Variant (name, None) -> pp_print_string fmt name
      | Variant (name, Some payload) -> fprintf fmt "%s(%a)" name format_value payload
      | Resume (k, v) -> fprintf fmt "%s(%a)" k.name format_value v
      | Read b -> fprintf fmt "read %s#%d" b.name b.uid
      | Text s -> fprintf fmt "text %S" s
      | Vector vs -> fprintf fmt "vector [%a]" values vs
      | Tuple vs -> fprintf fmt "tuple (%a)" values vs
      | Record (name, fields) ->
          fprintf fmt "%s{%a}" name
            (pp_print_list
               ~pp_sep:(fun f () -> fprintf f ",")
               (fun f (label, value) -> fprintf f "%s=%a" label format_value value))
            fields
      | Projection (v, i) -> fprintf fmt "project %a.%d" format_value v i
      | Unary (op, v) -> fprintf fmt "%s(%a)" (Operator.name op) format_value v
      | Binary (op, a, b) ->
          fprintf fmt "%s(%a,%a)" (Operator.name op) format_value a format_value b
      | Index (a, b) -> fprintf fmt "index(%a,%a)" format_value a format_value b
      | Construct (definition, vs) ->
          fprintf fmt "construct[%s,%s](%a)" (Array_plan.name definition)
            (Operator.name definition.source) values vs
      | Access (definition, vs) ->
          fprintf fmt "storage[%s](%a)" (Operator.name definition.source) values vs
      | Force (f, args) -> fprintf fmt "force %a(%a)" format_value f values args
      | Primitive (name, vs) -> fprintf fmt "%s(%a)" (Operator.name name) values vs
      | Rank (ranks, f, args) ->
          fprintf fmt "rank[%s](%a;%a)"
            (String.concat "," (List.map string_of_int ranks))
            format_value f values args
      | Call (name, instances, _, vs) ->
          fprintf fmt "call %s[%s](%a)" name.spelling
            (String.concat "," (List.map (fun (b : Core.binding) -> b.name) instances))
            values vs
      | Perform (b, dispatch, vs) ->
          let op =
            match dispatch with
            | External operation -> operation.Host.name
            | Scoped { ordinal; _ } ->
                let name, _, _ = List.nth (Core.effect_operations b.typ) ordinal in
                name
          in
          fprintf fmt "perform %s#%d.%s(%a)" b.name b.uid op values vs)

and format_statement fmt (s : statement) =
  let open Format in
  let body = pp_print_list ~pp_sep:(fun fmt () -> fprintf fmt "@,") format_statement in
  let named action (b : Core.binding) x =
    fprintf fmt "%s %s#%d (%a)" action b.name b.uid format x
  in
  match s.operation with
  | Bind (b, x) -> named (if b.mutable_ then "var" else "let") b x
  | Set (b, x) -> named "set" b x
  | Return x -> fprintf fmt "yield (%a)" format x
  | Assert x -> fprintf fmt "assert (%a)" format x
  | Eval x -> format fmt x
  | Have _ | HaveBlock _ -> fprintf fmt "have …"
  | Unpack (w, b, x) -> named ("unpack " ^ w.name) b x
  | Branch (c, a, b) -> fprintf fmt "if (%a) { %a } else { %a }" format c body a body b
  | Loop (c, _, _, xs) -> fprintf fmt "while (%a) { %a }" format c body xs
  | Region (({ typ = Core.Capability (Store item); _ } as b), None, xs) ->
      fprintf fmt "store %s#%d : %s { %a }" b.name b.uid (Core.type_name item) body xs
  | Region (b, None, xs) -> fprintf fmt "region %s { %a }" b.name body xs
  | Region (b, Some c, xs) -> fprintf fmt "buffer %s (%a) { %a }" b.name format c body xs
  | Lend (b, Storage.Whole v, xs) -> fprintf fmt "borrow %s as %s { %a }" b.name v.name body xs
  | Lend (b, Storage.Focus (path, v), xs) ->
      fprintf fmt "reference %s (%a) as %s { %a }" b.name format path v.name body xs
  | Lend (p, Storage.Split (c, a, b), xs) ->
      fprintf fmt "split %s (%a) as %s,%s { %a }" p.name format c a.name b.name body xs
