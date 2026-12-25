open Logic_term

(* A predicate is represented in sequent form. Applying it to a substitution and
   hypotheses emits its conjuncts at their individual source locations. A post
   is a predicate indexed by a returned value. Block sequencing is backward
   composition, not concatenation of the remaining program on each path. *)
type env = expression IntMap.t
type context = expression list
type predicate = env -> context -> unit
type post = env -> context -> expression -> unit
type transformer = post -> predicate
type mode = WP | WLP

(* A sequent exists independently of its proof. Keep the source site and
   substitution through simplification, arithmetic and certificate replay. *)
module Source = struct
  type proof_site =
    | Entry
    | Preservation of Cbpv.statement list
    | Postcondition
    | Failure_postcondition
    | Operation_boundary of string
    | Operation_request of string
    | Operation_response of string
    | Missing_evidence of string
    | Handler_contract of string
    | Closure_termination
    | Closure_safety
    | Assertion
    | Requirement of int
    | Proof_step of string
    | Evaluation

  type obligation = {
    condition : Core.term;
    site : proof_site;
    domain : bool;
    bindings : expression IntMap.t;
  }

  let obligation ?(domain = false) ?(bindings = IntMap.empty) site condition =
    { site; condition; domain; bindings }
end

type sequent = {
  subject : string;
  label : string;
  origin : Source.obligation option;
  hypotheses : context;
  conclusion : expression;
}

let sequent ?origin subject label hypotheses conclusion =
  { subject; label; origin; hypotheses; conclusion }

(* Contracts, invariants and call requirements all require definedness
   before the truth of the clause. Keep both checks at the same site. *)
let clause ~subject ~site ~bindings ~label ~domain_label ~domains ~condition facts claim =
  let make domain label =
    sequent ~origin:(Source.obligation ~domain ~bindings site condition) subject label facts
  in
  List.map (make true domain_label) domains @ [ make false label claim ]

let assertion check (post : predicate) env facts proposition =
  check env facts proposition;
  post env (proposition :: facts)

(* Loop cut. The caller proves initialization and supplies an arbitrary
   invariant state with only frame facts preserved for the modified cells.
   The false edge entails Q. The true edge entails wp(body, I && decrease).
   The variant is a logical term in the state before the test and again on
   each back edge. Its domain is required on these same edges. *)
let loop ~mode ~test ~body ~invariant ~measure ~require (post : predicate) head facts =
  test
    (fun env context condition ->
      let active = condition :: context in
      let check_variant =
        match (mode, measure) with
        | WLP, _ -> fun _ _ -> ()
        | WP, None ->
            require "loop needs a decreasing measure" [] (B false);
            fun _ _ -> ()
        | WP, Some value ->
            let old = value head active in
            require "nonnegative loop measure" active (Op (`Ge, [ old; N Z.zero ]));
            fun after facts ->
              let next = value after facts in
              require "strictly decreasing loop measure" facts (Op (`Lt, [ next; old ]))
      in
      body
        (fun after facts ->
          invariant after facts;
          check_variant after facts)
        env active;
      post env (Op (`Not, [ condition ]) :: context))
    head facts

let bind (producer : transformer) (body : expression -> transformer) (post : post) =
  producer (fun env facts value -> body value post env facts)

let assign id rhs (post : predicate) env facts = post (IntMap.add id rhs env) facts

(* The order is fixed for the whole function. Picking a different decreasing
   argument at each call site would allow cycles. *)
let recursive_decrease parameters actuals =
  let rec lexicographic = function
    | [] -> B false
    | ((b : Core.binding), next) :: rest -> (
        if b.typ <> Core.Scalar Syntax.Nat then lexicographic rest
        else
          let previous = V (b.uid, b.typ) in
          let smaller = Op (`Lt, [ next; previous ]) in
          match lexicographic rest with
          | B false -> smaller
          | suffix -> Op (`Or, [ smaller; Op (`And, [ Op (`Equal, [ next; previous ]); suffix ]) ]))
  in
  lexicographic (List.combine parameters actuals)

(* The two implications of wp(case) are independent proof branches. At a
   join compute the strongest post of each arm and share the suffix. Only
   fall-through exits participate. Returns, aborts and runtime checks have
   their own continuations. Multiple exits or incompatible state layouts
   retain the separate implications. *)
let choice ~decide ~join env facts guard yes no post =
  let neg = Op (`Not, [ guard ]) in
  match decide facts guard neg with
  | Some true -> yes post env (guard :: facts)
  | Some false -> no post env (neg :: facts)
  | None -> (
      let collect arm premise =
        let exits = ref [] in
        arm (fun e f v -> exits := (e, f, v) :: !exits) env (premise :: facts);
        List.rev !exits
      in
      let left = collect yes guard in
      let right = collect no neg in
      let continue (e, f, v) = post e f v in
      match (left, right) with
      | [ a ], [ b ] -> (
          match join guard facts env a b with
          | Some state -> continue state
          | None ->
              continue a;
              continue b)
      | _ ->
          List.iter continue left;
          List.iter continue right)

(* Fresh names keep successive diamonds linear, even for x := x + x. A
   definition is an equality in the VC, never an assumption about either
   branch outside its guard. Resource states can only be shared when the
   same root and descriptor survive both paths. *)
let join ~normalize ~fresh ~sort ~result_type ~opaque guard facts before (a, fa, x) (b, fb, y) =
  let exception Separate in
  let equations = ref [] in
  let rec phi ty l r =
    if l = r then l
    else if opaque guard || opaque l || opaque r then raise Separate
    else
      match ty with
      | Some (Core.Scalar (Syntax.Integer | Nat | I64 | Bool) as typ) ->
          let v = fresh typ in
          let rhs =
            match (l, r) with
            | B true, B false -> guard
            | B false, B true -> Op (`Not, [ guard ])
            | _, B false -> Op (`And, [ guard; l ])
            | B true, _ -> Op (`Or, [ guard; r ])
            | _, B true -> Op (`Implies, [ guard; l ])
            | B false, _ -> Op (`And, [ Op (`Not, [ guard ]); r ])
            | _ -> Op (`If, [ guard; l; r ])
          in
          equations := Op (`Equal, [ v; rhs ]) :: !equations;
          v
      | Some (Core.Product types) -> fields types `Tuple l r
      | Some (Core.Record (name, _, _, types)) -> fields (List.map snd types) (`Record name) l r
      | Some (Core.Sum (name, _, variants)) -> (
          match (l, r) with
          | ( Op (`Variant, [ nm; Op (`Constructor tag, []); x ]),
              Op (`Variant, [ nm'; Op (`Constructor tag', []); y ]) )
            when nm = Op (`Nominal name, []) && nm = nm' && tag = tag' ->
              Op (`Variant, [ nm; Op (`Constructor tag, []); phi (List.assoc tag variants) x y ])
          | _ -> raise Separate)
      | Some (Core.Array (element, _) as typ) -> (
          match (l, r) with
          | Op (`Vector, xs), Op (`Vector, ys) when List.length xs = List.length ys ->
              Op (`Vector, List.map2 (phi (Some element)) xs ys)
          | V (_, left), V (_, right)
            when typ = left && left = right
                 && List.for_all
                      (function Core.Dynamic _ -> false | _ -> true)
                      (Core.dimensions_of typ) ->
              let v = fresh typ in
              equations := Op (`Equal, [ v; Op (`If, [ guard; l; r ]) ]) :: !equations;
              v
          | _ -> raise Separate)
      | Some (Core.Storage (scalar, Owner)) -> (
          match (l, r) with
          | Op (`BufferState, [ a; xs ]), Op (`BufferState, [ b; ys ]) ->
              let capacity = phi (Some (Core.Scalar Syntax.Nat)) a b in
              let contents =
                phi
                  (Some (Core.Array (scalar, [ Core.Dynamic (-1) ])))
                  (normalize xs) (normalize ys)
              in
              Op (`BufferState, [ capacity; contents ])
          | _ -> raise Separate)
      | _ -> raise Separate
  and fields types tag l r =
    match (l, r) with
    | Op (a, xs), Op (b, ys)
      when a = tag && b = tag
           && List.length xs = List.length types
           && List.length ys = List.length types ->
        Op (tag, List.map2 (fun ty (x, y) -> phi (Some ty) x y) types (List.combine xs ys))
    | _ -> raise Separate
  in
  (* Only extend the common prefix. Match elimination and unknown effects
     may have replaced facts, in which case the path rule is required. *)
  let rec prefix acc = function
    | xs when xs == facts -> acc
    | [] -> raise Separate
    | h :: t -> prefix (h :: acc) t
  in
  try
    let extras premise fs =
      prefix [] fs
      |> List.filter_map (function
           | x when x = premise -> None
           | Op ((`LoopInduction | `Dependency _ | `Contract _ | `LoopFrame | `BufferStateRules), _)
             as x ->
               Some x
           | Op (`Defined, _) -> None
           | x -> Some (Op (`Implies, [ premise; x ])))
    in
    let env =
      IntMap.mapi
        (fun id _ ->
          match (IntMap.find_opt id a, IntMap.find_opt id b) with
          | Some l, Some r -> phi (sort id) l r
          | _ -> raise Separate)
        before
    in
    let value = phi result_type x y in
    let context = extras guard fa @ extras (Op (`Not, [ guard ])) fb @ facts in
    Some (env, !equations @ context, value)
  with Separate -> None

(* A bounded iteration uses its finite length as a variant. The first
   element is evaluated in the incoming state. Induct over the remaining
   positions with the invariant that the unwritten frame and first-step
   facts hold. Every subsequent step can stop early or be the final step.
   The state transformer for the body also sends aborts to their handlers.
   The optional concrete expansion improves precision without restricting
   the size of a domain that can be verified. *)
let quantify ~choose ~fresh ~frame ~items ~length ~at ~body quantifier (post : post) env facts =
  let identity = quantifier = `Forall in
  let next proceed env facts result =
    let stop env facts = post env facts (B (not identity)) in
    if identity then choose env facts result proceed stop else choose env facts result stop proceed
  in
  let rec prefix items env facts =
    match items with
    | [] -> post env facts (B identity)
    | x :: rest -> body x (next (prefix rest)) env facts
  in
  let zero = N Z.zero and one = N Z.one in
  let remaining env facts =
    choose env facts
      (Op (`Equal, [ length; one ]))
      (fun env facts -> post env facts (B identity))
      (fun env facts ->
        let i = fresh (Core.Scalar Syntax.Nat) in
        let active = Op (`Le, [ one; i ]) :: Op (`Lt, [ i; length ]) :: facts in
        body (at i)
          (fun after facts result ->
            let last = Op (`Equal, [ Op (`Plus, [ i; one ]); length ]) in
            let short = if identity then Op (`Not, [ result ]) else result in
            post after (Op (`Or, [ last; short ]) :: facts) result)
          (frame env) active)
  in
  match items with
  | Some xs -> prefix xs env facts
  | None ->
      choose env facts
        (Op (`Equal, [ length; zero ]))
        (fun env facts -> post env facts (B identity))
        (body (at zero) (next remaining))

(* Pure denotation of normalized values, used for operands, delayed callbacks
   and observer summaries. Only wp_compute may sequence effects. *)
let rec value temps (v : Cbpv.value) =
  match v.form with
  | Temporary id -> IntMap.find id temps
  | Number n -> N n
  | Boolean b -> B b
  | Unit -> Op (`Tuple, [])
  | Variable b -> V (b.uid, b.typ)
  | Thunk (params, body) ->
      Closure (v, Op (`Lambda, List.map variable params @ [ reify temps body ]))

and variable (b : Core.binding) = V (b.uid, b.typ)

and reify temps (c : Cbpv.computation) =
  let v = value temps and term = reify temps in
  let nominal = function Core.Sum (name, _, _) -> Op (`Nominal name, []) | _ -> assert false in
  let arm tag b t =
    Op (`SumArm, (Op (tag, []) :: List.map variable (Option.to_list b)) @ [ term t ])
  in
  match c.operation with
  | Return x -> v x
  | Bind (id, rhs, body) -> reify (IntMap.add id (term rhs) temps) body
  | Case (kind, test, yes, no) -> (
      (* Preserve logical connectives in proof patterns after lowering
         short-circuit operators to cases. *)
      match kind with
      | `And -> Op (`And, [ v test; term yes ])
      | `Or -> Op (`Or, [ v test; term no ])
      | `Implies -> Op (`Implies, [ v test; term yes ])
      | _ -> Op (`If, [ v test; term yes; term no ]))
  | MatchSum (x, arms) ->
      Op
        ( `MatchSum,
          nominal x.typ :: v x :: List.map (fun (n, b, t) -> arm (`Constructor n) b t) arms )
  | Quantify (q, b, x, body) -> Op ((q :> Proof_symbol.t), [ variable b; v x; term body ])
  | Snapshot x -> Op (`Old, [ term x ])
  | Block body when Cbpv.logical_block body ->
      let rec block env = function
        | [] -> Op (`Tuple, [])
        | { Cbpv.Block.operation = Bind (b, x); _ } :: rest ->
            block (IntMap.add b.uid (substitute env (term x)) env) rest
        | [ { operation = Return x; _ } ] -> substitute env (term x)
        | [ { operation = Branch (c, yes, no); _ } ] ->
            Op (`If, [ substitute env (term c); block env yes; block env no ])
        | _ -> assert false
      in
      block IntMap.empty body
  | Block _ -> Unknown c.source
  | ResumeScope _ | Handle _ -> Unknown c.source
  | Execute ins -> (
      match ins with
      | Read b -> variable b
      | Text x -> Op (`Text x, [])
      | Vector xs -> Op (`Vector, List.map v xs)
      | Tuple xs -> Op (`Tuple, List.map v xs)
      | Record (n, xs) ->
          let fields =
            match Cbpv.result_type c with
            | Core.Record (_, _, _, fields) -> fields
            | _ -> assert false
          in
          Op (`Record n, List.map (fun (name, _) -> v (List.assoc name xs)) fields)
      | Variant (n, x) ->
          Op
            ( `Variant,
              nominal (Cbpv.result_type c)
              :: Op (`Constructor n, [])
              :: List.map v (Option.to_list x) )
      | Projection (x, i) -> Op (`Projection, [ v x; N (Z.of_int i) ])
      | Unary (op, x) -> Op ((op :> Proof_symbol.t), [ v x ])
      | Binary ((#Operator.comparison as op), a, b)
        when Core.array_element (Cbpv.result_type c) <> None ->
          let lifting =
            match (a.typ, b.typ) with
            | Array _, Array _ -> `Array_array
            | Array _, Scalar _ -> `Array_scalar
            | Scalar _, Array _ -> `Scalar_array
            | _ -> assert false
          in
          Op (`Pointwise (op, lifting), [ v a; v b ])
      | Binary (op, a, b) -> Op ((op :> Proof_symbol.t), [ v a; v b ])
      | Index (x, i) -> (
          match Core.index_signature x.typ i.typ with
          | Some (Index_array _, _) -> Gather (v x, v i)
          | Some _ -> Op (`Index, [ v x; v i ])
          | None -> assert false)
      | Resume _ | Perform _ -> Unknown c.source
      | Access (definition, args) -> (
          match definition.program with
          | Storage.Return Separate -> B true
          | Return _ -> Op ((definition.source :> Proof_symbol.t), List.map v args)
          | _ -> Unknown c.source)
      | Construct (definition, args) -> Op ((definition.source :> Proof_symbol.t), List.map v args)
      | Force (f, args) -> Op (`Apply, List.map v (f :: args))
      | Primitive (op, args) -> Op ((op :> Proof_symbol.t), List.map v args)
      | Rank (ranks, f, args) ->
          Op
            ( `Rank,
              v f :: Op (`CellRanks, List.map (fun n -> N (Z.of_int n)) ranks) :: List.map v args )
      | Call (f, _, _, args) ->
          Op
            ( `Call
                (f, c.source, Cbpv.result_type c :: List.map (fun (a : Cbpv.value) -> a.typ) args),
              List.map v args ))

(* Traverse executable roots without entering delayed code. *)
let rec for_all_roots ~bind term body =
  let block = for_all_roots ~bind term in
  List.for_all
    (fun (statement : Cbpv.statement) ->
      match statement.operation with
      | Have _ | HaveBlock _ -> true
      | Bind (b, x) ->
          bind b x;
          term x
      | Set (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) -> term x
      | Branch (c, a, b) -> term c && block a && block b
      | Loop (c, _, _, body) -> term c && block body
      | Lend (_, Storage.Split (cut, _, _), body)
      | Lend (_, Storage.Focus (cut, _), body)
      | Region (_, Some cut, body) ->
          term cut && block body
      | Region (_, None, body) | Lend (_, Storage.Whole _, body) -> block body)
    body

(* A call in a stored thunk has one source ID across all applications.
   Specialize its preconditions only when every use is a direct application
   visited by wp_compute. Passing, returning or capturing the closure would
   otherwise let evidence for one argument authorize other arguments. *)
let local_thunks body =
  let locals = ref IntMap.empty in
  let bind (b : Core.binding) (c : Cbpv.computation) =
    match c.operation with
    | Return ({ form = Thunk _; _ } as v) when (not b.mutable_) && b.typ = v.typ ->
        locals := IntMap.add b.uid v !locals
    | _ -> ()
  in
  let rec collect (c : Cbpv.computation) =
    match c.operation with
    | Block body -> for_all_roots ~bind collect body
    | _ -> List.for_all collect (Cbpv.children c)
  in
  let rec escape (v : Cbpv.value) =
    match v.form with
    | Variable b -> locals := IntMap.remove b.uid !locals
    | Thunk (_, body) -> inspect false body
    | _ -> ()
  and inspect direct (c : Cbpv.computation) =
    let direct = match c.operation with Quantify _ -> false | _ -> direct in
    (match c.operation with
    | Execute (Force ({ form = Variable _; _ }, args)) when direct -> List.iter escape args
    | Execute ins -> List.iter escape (Cbpv.operands ins)
    | Return v | Case (_, v, _, _) | MatchSum (v, _) | Quantify (_, _, v, _) -> escape v
    | ResumeScope _ | Bind _ | Block _ | Handle _ | Snapshot _ -> ());
    List.iter (inspect direct) (Cbpv.children c)
  in
  ignore (for_all_roots ~bind collect body);
  ignore
    (for_all_roots
       ~bind:(fun _ _ -> ())
       (fun c ->
         inspect true c;
         true)
       body);
  !locals

let resolve_thunk locals (callback : Cbpv.value) =
  match callback.form with
  | Variable b -> Option.value ~default:callback (IntMap.find_opt b.uid locals)
  | _ -> callback

(* Independent of the summary producer: derive the required exits from
   the instantiated execution row, not from the callee's source parameters.
   One ledger per symbolic visit prevents evidence crossing branches. *)
module Coverage = struct
  type target = Request of int * string | Delayed of int
  type t = { mutable pending : target list }

  let start () = { pending = [] }
  let expect t target = t.pending <- target :: t.pending

  (* An explicit formal and a row tail may instantiate to the same
     instance. A proof for one layer cannot discharge the other. *)
  let cover t target =
    let rec remove = function
      | [] -> []
      | x :: rest when x = target -> rest
      | x :: rest -> x :: remove rest
    in
    t.pending <- remove t.pending

  let expect_row t ~instances ~installed row =
    let row = Effect_row.requests row in
    let instance (b : Core.binding) =
      List.iter (fun (op, _, _) -> expect t (Request (b.uid, op))) (Core.effect_operations b.typ)
    in
    List.iter
      (fun ((uid, _) as label) ->
        if not (Effect_row.is_host label) then
          match List.find_opt (fun (b : Core.binding) -> b.uid = uid) (installed @ instances) with
          | Some b -> instance b
          | None -> expect t (Request (uid, "<unresolved>")))
      row.labels;
    if row.tail <> None then List.iter instance instances

  let check t missing =
    List.iter
      (function
        | Request (id, op) -> missing (Printf.sprintf "uncovered request #%d.%s" id op)
        | Delayed id -> missing (Printf.sprintf "unchecked closure #%d" id))
      (List.sort_uniq compare t.pending)
end

(* A thunk's guarantees apply at every force, including forces in a different
   module. Plan the delayed checks separately from immediate execution. A
   parent must be entered even when only its grandchild has an obligation. *)
let values (c : Cbpv.computation) =
  match c.operation with
  | Return v | Case (_, v, _, _) | MatchSum (v, _) | Quantify (_, _, v, _) -> [ v ]
  | Execute ins -> Cbpv.operands ins
  | _ -> []

let closure_safety program (v : Cbpv.value) = Core.checks_closure program v.id

let delayed_checks ~program ~protocol ~cycle body =
  let planned = ref IntSet.empty in
  let rec computation (c : Cbpv.computation) =
    let own =
      match c.operation with
      | Execute (Perform (instance, Scoped { ordinal; _ }, _)) ->
          let op, _, _ = List.nth (Core.effect_operations instance.typ) ordinal in
          protocol instance op
      | Handle (instance, _, _, _, clauses) ->
          List.mem_assoc instance.uid (Core.handler_contracts program)
          || List.exists (fun (op, _, _) -> protocol instance op) clauses
      | _ -> false
    in
    (* Evaluate both traversals without short-circuiting the planning pass. *)
    let children = List.map computation (Cbpv.children c) in
    let nested = List.map value (values c) in
    own || List.exists Fun.id children || List.exists Fun.id nested
  and value (v : Cbpv.value) =
    match v.form with
    | Thunk (_, body) ->
        let nested = computation body in
        (* An open tail may later be instantiated with an empty row. *)
        (if
           match v.typ with
           | Function (_, _, row) -> not (List.mem Effect_row.div (Effect_row.normalize row).labels)
           | _ -> false
         then
           let rec edges (c : Cbpv.computation) =
             (match c.operation with Execute (Call (target, _, _, _)) -> cycle v target | _ -> ());
             List.iter edges (Cbpv.children c)
           in
           edges body);
        let needed = nested || closure_safety program v in
        if needed then planned := IntSet.add v.id !planned;
        needed
    | _ -> false
  in
  List.iter (fun root -> ignore (computation root)) (Cbpv.block_roots body);
  !planned

(* Creating a thunk does not evaluate its body. Follow latent calls only
   when forced, using the same edges for WP reachability and termination. *)
let for_all_calls ~program ~unknown ?(allows_div = Effect_row.excludes Effect_row.div) ?(path = [])
    ?(arguments = IntMap.empty) ~call body =
  (* Termination depends on immutable value identity, not whether a closure
     escapes a local direct-call optimization. Retain aliases and projections. *)
  let definitions = Hashtbl.create 16 in
  let bind (b : Core.binding) (c : Cbpv.computation) =
    if not b.mutable_ then Hashtbl.replace definitions b.uid c
  in
  let rec collect (c : Cbpv.computation) =
    match c.operation with
    | Block body -> for_all_roots ~bind collect body
    | _ -> List.for_all collect (Cbpv.children c)
  in
  ignore (for_all_roots ~bind collect body);
  (* Follow projection paths through immutable aliases without evaluating the thunk. *)
  let rec resolve visited path (v : Cbpv.value) =
    match v.form with
    | Variable b when not (IntSet.mem b.uid visited) -> (
        match Hashtbl.find_opt definitions b.uid with
        | Some c -> producer (IntSet.add b.uid visited) path c
        | None -> if path = [] then Some v else None)
    | Temporary _ -> Option.bind v.producer (producer visited path)
    | _ -> if path = [] then Some v else None
  and producer visited path (c : Cbpv.computation) =
    match (c.operation, path) with
    | Bind (_, _, body), _ -> producer visited path body
    | Return x, _ -> resolve visited path x
    | Execute (Projection (x, i)), _ -> resolve visited (i :: path) x
    | Execute (Tuple xs), i :: rest -> resolve visited rest (List.nth xs i)
    | Execute (Record (_, xs)), i :: rest -> (
        match Cbpv.result_type c with
        | Record (_, _, _, ts) -> resolve visited rest (List.assoc (fst (List.nth ts i)) xs)
        | _ -> None)
    | _ -> None
  in
  let rec finite_term path (c : Cbpv.computation) =
    match c.operation with
    | Execute (Call (name, _, _, args)) ->
        let callee = Core.function_by_id program name in
        (* Retain the caller's lexical bindings while checking the argument
           on the callee's active call path. *)
        let argument_callbacks =
          List.fold_left2
            (fun bindings (p : Core.binding) (arg : Cbpv.value) ->
              match arg.typ with
              | Core.Function _ -> IntMap.add p.uid (fun path -> finite_callback path arg) bindings
              | _ -> bindings)
            IntMap.empty callee.parameters args
        in
        call path c.source name argument_callbacks
        && List.for_all2
             (fun (p : Core.binding) (arg : Cbpv.value) ->
               (not (Core.finite_arrow p.typ || Core.finite_arrow arg.typ))
               || finite_callback path arg)
             callee.parameters args
    | Execute
        ( Rank (_, f, _)
        | Force (f, _)
        | Primitive ((`Rank | `Foldl | `Foldr | `Scanl), f :: _)
        | Primitive (`Tabulate, [ _; f ]) ) ->
        finite_callback path f
    | Execute (Perform (_, External _, _)) -> unknown
    | _ -> List.for_all (finite_term path) (Cbpv.children c)
  and finite_callback path (f : Cbpv.value) =
    let by_row () =
      unknown || match f.typ with Core.Function (_, _, row) -> allows_div row | _ -> false
    in
    match resolve IntSet.empty [] f with
    | Some { form = Thunk (_, body); _ } -> finite_term path body
    | Some { form = Variable binding; _ } -> (
        match IntMap.find_opt binding.uid arguments with
        | Some finite -> finite path
        | None -> by_row ())
    | _ -> by_row ()
  in
  for_all_roots ~bind:(fun _ _ -> ()) (finite_term path) body
