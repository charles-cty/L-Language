open Diagnostic
open Syntax

type resolver = {
  expand_type : string -> type_argument list -> typ;
  lookup_name : span -> string -> string;
  record_type_count : string -> int option;
  lookup_proof : span -> string -> string;
}

(* Resolve names on the source AST. Local bindings always take precedence over
   unqualified declarations. Qualified aliases name only declared exports. *)
let rec expression resolve bound (e : expr) =
  let recurse = expression resolve bound in
  let node =
    match e.node with
    | Name name ->
        Name
          (match List.assoc_opt name bound with
          | Some name -> name
          | None -> resolve.lookup_name e.span name)
    | Number _ | StringLiteral _ | Boolean _ -> e.node
    | Vector xs -> Vector (List.map recurse xs)
    | Tuple xs -> Tuple (List.map recurse xs)
    | TheoremApply _ -> invalid_arg "theorem application before resolution"
    | Call (f, args) -> Call (recurse f, List.map recurse args)
    | Index (x, i) -> Index (recurse x, recurse i)
    | Unary (op, x) -> Unary (op, recurse x)
    | Binary (op, a, b) -> Binary (op, recurse a, recurse b)
    | If (c, a, b) -> If (recurse c, recurse a, recurse b)
    | Lambda (ps, body) ->
        let ps = List.map (fun (name, t) -> (name, Option.map (typ resolve bound) t)) ps in
        Lambda (ps, expression resolve (List.map (fun (n, _) -> (n, n)) ps @ bound) body)
    | Quantify (q, name, domain, body) ->
        Quantify (q, name, recurse domain, expression resolve ((name, name) :: bound) body)
    | Old x -> Old (recurse x)
    | Perform (instance, op, args) ->
        Perform
          (Option.value (List.assoc_opt instance bound) ~default:instance, op, List.map recurse args)
    | Handle (instance, kind, arguments, spec, body, result, returned, clauses) ->
        let local =
          match spec.initial_state with None -> bound | Some (x, _) -> (x, x) :: bound
        in
        let add name = (name, name) :: local in
        let spec =
          {
            initial_state = Option.map (fun (x, init) -> (x, recurse init)) spec.initial_state;
            handler_invariants = List.map (expression resolve local) spec.handler_invariants;
            answer_condition =
              Option.map
                (fun (x, claim) -> (x, expression resolve (add x) claim))
                spec.answer_condition;
          }
        in
        Handle
          ( instance,
            (if Syntax.is_standard_effect kind then kind else resolve.lookup_name e.span kind),
            List.map (typ resolve bound) arguments,
            spec,
            expression resolve ((instance, instance) :: bound) body,
            result,
            expression resolve (add result) returned,
            List.map
              (fun (operation, argument, clause) ->
                ( operation,
                  argument,
                  expression resolve (List.map (fun n -> (n, n)) argument @ local) clause ))
              clauses )
    | Projection (x, index) -> Projection (recurse x, index)
    | Field (x, name) -> Field (recurse x, name)
    | RecordLiteral (name, members) ->
        RecordLiteral
          (resolve.lookup_name e.span name, List.map (fun (n, x) -> (n, recurse x)) members)
    | Match (x, arms) ->
        Match
          ( recurse x,
            List.map
              (fun (name, binder, body) ->
                ( resolve.lookup_name e.span name,
                  binder,
                  expression resolve
                    (List.map (fun n -> (n, n)) (Option.to_list binder) @ bound)
                    body ))
              arms )
    | Block body -> Block (block resolve bound body)
  in
  { e with node }

and typ resolve bound = function
  | Array (s, ds) -> Array (typ resolve bound s, List.map (expression resolve bound) ds)
  | Product ts -> Product (List.map (typ resolve bound) ts)
  | Result (a, b) -> Result (typ resolve bound a, typ resolve bound b)
  | AffineFunction (ps, r, row) ->
      AffineFunction
        ( List.map (typ resolve bound) ps,
          typ resolve bound r,
          {
            labels = List.map (fun n -> Option.value (List.assoc_opt n bound) ~default:n) row.labels;
            tail = Option.map (fun n -> Option.value (List.assoc_opt n bound) ~default:n) row.tail;
          } )
  | Function (ps, r, row) ->
      Function
        ( List.map (typ resolve bound) ps,
          typ resolve bound r,
          {
            labels = List.map (fun n -> Option.value (List.assoc_opt n bound) ~default:n) row.labels;
            tail = Option.map (fun n -> Option.value (List.assoc_opt n bound) ~default:n) row.tail;
          } )
  | Ranked (callback, ranks) ->
      Ranked (typ resolve bound callback, List.map (expression resolve bound) ranks)
  | Named (name, ds) ->
      let name = resolve.lookup_name Diagnostic.nowhere name in
      resolve.expand_type name
        (List.mapi
           (fun index -> function
             | DimensionArgument e -> DimensionArgument (expression resolve bound e)
             | TypeArgument _ as arg
               when match resolve.record_type_count name with
                    | Some count -> index >= count
                    | _ -> false ->
                 DimensionArgument
                   (expression resolve bound (Syntax.dimension_expression Diagnostic.nowhere arg))
             | TypeArgument t -> TypeArgument (typ resolve bound t))
           ds)
  | Borrowed (family, t) -> Borrowed (family, typ resolve bound t)
  | (Scalar _ | Bytes | Never) as t -> t

and proof_block resolve bound commands =
  let expr = expression resolve bound in
  let reference (r : proof_reference) =
    {
      r with
      lemma = resolve.lookup_proof r.at r.lemma;
      arguments = Option.map (List.map expr) r.arguments;
    }
  in
  let proof = proof_block resolve bound in
  List.map
    (function
      | Assume claim -> Assume (expr claim)
      | Have (claim, r) -> Have (expr claim, reference r)
      | Subproof (claim, body) -> Subproof (expr claim, proof body)
      | Show (claim, r) -> Show (expr claim, reference r)
      | Witness value -> Witness (expr value)
      | Cases (c, yes, no) -> Cases (expr c, proof yes, proof no)
      | Generalize (names, command, at) -> Generalize (names, List.hd (proof [ command ]), at)
      | (SuggestInduction _ | Induct (_, Automatic, _)) as command -> command
      | Induct (names, Branches (kind, base, step), at) ->
          Induct (names, Branches (kind, proof base, proof step), at)
      | Calc (first, steps) ->
          Calc
            ( expr first,
              List.map
                (fun (step : proof_step) ->
                  { step with term = expr step.term; reference = reference step.reference })
                steps ))
    commands

and block resolve bound = function
  | [] -> []
  | (s : stmt) :: rest ->
      let expr = expression resolve bound in
      let statement, next =
        match s.statement with
        | Loan (name, x) -> (Loan (name, expr x), (name, name) :: bound)
        | Let (mut, name, t, x) ->
            (Let (mut, name, Option.map (typ resolve bound) t, expr x), (name, name) :: bound)
        | Unpack (w, name, x) -> (Unpack (w, name, expr x), (w, w) :: (name, name) :: bound)
        | Assign (name, x) ->
            (Assign (Option.value (List.assoc_opt name bound) ~default:name, expr x), bound)
        | IndexAssign (name, index, value) ->
            ( IndexAssign
                (Option.value (List.assoc_opt name bound) ~default:name, expr index, expr value),
              bound )
        | PlaceAssign (target, value) -> (PlaceAssign (expr target, expr value), bound)
        | Return x -> (Return (expr x), bound)
        | Assert x -> (Assert (expr x), bound)
        | HaveProof (claim, r) ->
            ( HaveProof
                ( expr claim,
                  {
                    r with
                    lemma = resolve.lookup_proof r.at r.lemma;
                    arguments = Option.map (List.map expr) r.arguments;
                  } ),
              bound )
        | HaveBlock (claim, commands) ->
            (HaveBlock (expr claim, proof_block resolve bound commands), bound)
        | Eval x -> (Eval (expr x), bound)
        | While (c, invs, dec, body) ->
            ( While (expr c, List.map expr invs, Option.map expr dec, block resolve bound body),
              bound )
        | Branch (c, a, b) -> (Branch (expr c, block resolve bound a, block resolve bound b), bound)
        | Borrow (checked, parent, cut, left, right, body) ->
            ( Borrow
                ( checked,
                  Option.value (List.assoc_opt parent bound) ~default:parent,
                  expr cut,
                  left,
                  right,
                  block resolve ((left, left) :: (right, right) :: bound) body ),
              bound )
        | BufferView (parent, view, body) ->
            ( BufferView
                ( Option.value (List.assoc_opt parent bound) ~default:parent,
                  view,
                  block resolve ((view, view) :: bound) body ),
              bound )
        | MutView (parent, view, body) ->
            ( MutView
                ( Option.value (List.assoc_opt parent bound) ~default:parent,
                  view,
                  block resolve ((view, view) :: bound) body ),
              bound )
        | Reference (mut, parent, view, body) ->
            (Reference (mut, expr parent, view, block resolve ((view, view) :: bound) body), bound)
        | Region (name, kind, body) ->
            let local = if kind = None then bound else (name, name) :: bound in
            (Region (name, Option.map (typ resolve bound) kind, block resolve local body), bound)
        | Buffer (name, scalar, capacity, body) ->
            (Buffer (name, scalar, expr capacity, block resolve ((name, name) :: bound) body), bound)
      in
      { s with statement } :: block resolve next rest

let map_operation resolve state (op : effect_operation) =
  let state = List.map fst (Option.to_list state) in
  let condition names = expression resolve (List.map (fun name -> (name, name)) (names @ state)) in
  {
    op with
    request = typ resolve [] op.request;
    response = Option.map (typ resolve []) op.response;
    request_condition =
      Option.map (fun (a, claim) -> (a, condition [ a ] claim)) op.request_condition;
    response_condition =
      Option.map (fun (a, b, claim) -> (a, b, condition [ a; b ] claim)) op.response_condition;
  }

let function_decl resolve rename name (fn : function_decl) =
  let rename n = Option.value (List.assoc_opt n rename) ~default:n in
  let types = List.map rename fn.type_parameters in
  let enclosing = resolve in
  let resolve =
    {
      resolve with
      lookup_name =
        (fun at name ->
          match List.assoc_opt name (List.combine fn.type_parameters types) with
          | Some n -> n
          | None -> enclosing.lookup_name at name);
    }
  in
  let dimensions = List.map rename fn.dimensions in
  let env =
    List.map (fun n -> (n, rename n)) fn.row_parameters
    @ List.map2 (fun old name -> (old, name)) fn.dimensions dimensions
  in
  let instances =
    List.map
      (fun (n, t) ->
        let t =
          match t with
          | Named (kind, arguments) when Syntax.is_standard_effect kind ->
              Named
                ( kind,
                  List.map
                    (function
                      | TypeArgument payload -> TypeArgument (typ resolve env payload)
                      | DimensionArgument d -> DimensionArgument d)
                    arguments )
          | _ -> typ resolve env t
        in
        (rename n, t))
      fn.instances
  in
  let env = List.map2 (fun (old, _) (name, _) -> (old, name)) fn.instances instances @ env in
  let parameters = List.map (fun (n, t) -> (rename n, typ resolve env t)) fn.parameters in
  let env = List.map2 (fun (old, _) (name, _) -> (old, name)) fn.parameters parameters @ env in
  let post =
    ((fn.result, rename fn.result) :: List.map (fun w -> (w, rename w)) (Option.to_list fn.witness))
    @ env
  in
  {
    fn with
    name;
    type_parameters = types;
    bounds =
      List.map
        (fun b ->
          {
            b with
            subject = rename b.subject;
            label =
              (match b.label with
              | Named (n, args) ->
                  Named
                    ( (if
                         List.mem b.subject fn.row_parameters
                         && not
                              (List.mem_assoc n fn.instances || Syntax.is_standard_effect n
                              || Option.is_some (Effect_row.intrinsic_name n))
                       then resolve.lookup_name fn.span n
                       else rename n),
                      List.map
                        (function TypeArgument t -> TypeArgument (typ resolve env t) | d -> d)
                        args )
              | t -> typ resolve env t);
          })
        fn.bounds;
    provider =
      Option.map (fun (pr : provider) -> { pr with target = typ resolve env pr.target }) fn.provider;
    row_parameters = List.map rename fn.row_parameters;
    effect_tail = Option.map rename fn.effect_tail;
    dimensions;
    instances;
    parameters;
    result = rename fn.result;
    witness = Option.map rename fn.witness;
    result_type = typ resolve post fn.result_type;
    requires = List.map (expression resolve env) fn.requires;
    ensures = List.map (expression resolve post) fn.ensures;
    operation_conditions =
      List.map
        (fun (instance, operation, name, (condition : expr)) ->
          if List.mem_assoc name env || name = fn.result || Some name = fn.witness then
            error condition.span
              "operation payload binder must be distinct from function header bindings";
          let rec fresh index =
            let candidate = "$payload$" ^ string_of_int index in
            if List.exists (fun (_, bound) -> bound = candidate) post then fresh (index + 1)
            else candidate
          in
          let binder =
            if List.exists (fun (_, bound) -> bound = name) post then fresh 0 else name
          in
          (rename instance, operation, binder, expression resolve ((name, binder) :: env) condition))
        fn.operation_conditions;
    body = block resolve env fn.body;
    effects =
      List.map
        (fun name ->
          Option.value
            (List.assoc_opt name
               (List.map2 (fun (old, _) (name, _) -> (old, name)) fn.instances instances))
            ~default:name)
        fn.effects;
  }

(* Compare resolved syntax modulo source locations. Keep type arguments
   distinct from dimension arguments and preserve every operator tag. *)
let rec expression_key (e : expr) =
  let recurse = expression_key in
  let node =
    match e.node with
    | Number _ | StringLiteral _ | Boolean _ | Name _ -> e.node
    | Vector xs -> Vector (List.map recurse xs)
    | Tuple xs -> Tuple (List.map recurse xs)
    | TheoremApply _ -> invalid_arg "theorem application in source signature"
    | Call (f, args) -> Call (recurse f, List.map recurse args)
    | Index (x, i) -> Index (recurse x, recurse i)
    | Unary (op, x) -> Unary (op, recurse x)
    | Binary (op, a, b) -> Binary (op, recurse a, recurse b)
    | If (c, a, b) -> If (recurse c, recurse a, recurse b)
    | Old x -> Old (recurse x)
    | Projection (x, i) -> Projection (recurse x, i)
    | Field (x, name) -> Field (recurse x, name)
    | RecordLiteral (name, members) ->
        RecordLiteral (name, List.map (fun (n, x) -> (n, recurse x)) members)
    | Lambda (ps, body) ->
        Lambda (List.map (fun (n, t) -> (n, Option.map type_key t)) ps, recurse body)
    | Quantify (q, n, d, p) -> Quantify (q, n, recurse d, recurse p)
    | Match (x, arms) -> Match (recurse x, List.map (fun (n, b, t) -> (n, b, recurse t)) arms)
    | Block body -> Block (block_key body)
    | Perform _ | Handle _ -> error e.span "effectful expressions cannot occur in module interfaces"
  in
  expr nowhere node

and block_key body =
  List.map
    (fun (s : stmt) ->
      let statement =
        match s.statement with
        | Let (false, name, annotation, value) ->
            Let (false, name, Option.map type_key annotation, expression_key value)
        | Return value -> Return (expression_key value)
        | Branch (condition, a, b) -> Branch (expression_key condition, block_key a, block_key b)
        | _ -> error s.span "specification blocks require immutable bindings and a result"
      in
      { statement; span = nowhere })
    body

and type_key = function
  | Borrowed (family, t) -> Borrowed (family, type_key t)
  | (Scalar _ | Bytes | Never) as t -> t
  | Named (name, ds) ->
      let argument = function
        | TypeArgument t -> TypeArgument (type_key t)
        | DimensionArgument e -> DimensionArgument (expression_key e)
      in
      Named (name, List.map argument ds)
  | Array (s, ds) -> Array (type_key s, List.map expression_key ds)
  | Product ts -> Product (List.map type_key ts)
  | Result (a, b) -> Result (type_key a, type_key b)
  | AffineFunction (ps, r, row) ->
      AffineFunction
        (List.map type_key ps, type_key r, { row with labels = List.sort String.compare row.labels })
  | Function (ps, r, row) ->
      Function
        (List.map type_key ps, type_key r, { row with labels = List.sort String.compare row.labels })
  | Ranked (callback, ranks) -> Ranked (type_key callback, List.map expression_key ranks)

let row_subset actual expected =
  let rec remove name = function
    | [] -> None
    | x :: xs when x = name -> Some xs
    | x :: xs -> Option.map (fun xs -> x :: xs) (remove name xs)
  in
  let rec check expected = function
    | [] -> true
    | x :: xs -> (
        match remove x expected with None -> false | Some expected -> check expected xs)
  in
  check expected actual

let interface resolve (signature : function_decl) (definition : function_decl) =
  if
    List.length signature.dimensions <> List.length definition.dimensions
    || List.length signature.type_parameters <> List.length definition.type_parameters
    || List.length signature.row_parameters <> List.length definition.row_parameters
    || List.length signature.instances <> List.length definition.instances
    || List.length signature.parameters <> List.length definition.parameters
    || Option.is_some signature.witness <> Option.is_some definition.witness
  then error definition.span "implementation of %s has a different interface arity" definition.name;
  let rename =
    List.combine signature.type_parameters definition.type_parameters
    @ List.combine signature.row_parameters definition.row_parameters
    @ List.combine signature.dimensions definition.dimensions
    @ List.map2 (fun (n, _) (m, _) -> (n, m)) signature.instances definition.instances
    @ List.map2 (fun (n, _) (m, _) -> (n, m)) signature.parameters definition.parameters
    @ [ (signature.result, definition.result) ]
    @ List.combine (Option.to_list signature.witness) (Option.to_list definition.witness)
  in
  let signature = function_decl resolve rename definition.name signature in
  let same_types =
    List.map (fun (_, t) -> type_key t) signature.parameters
    = List.map (fun (_, t) -> type_key t) definition.parameters
    && type_key signature.result_type = type_key definition.result_type
    && List.map (fun (_, t) -> type_key t) signature.instances
       = List.map (fun (_, t) -> type_key t) definition.instances
  in
  if
    (not same_types)
    || List.map (fun b -> { b with label = type_key b.label }) signature.bounds
       <> List.map (fun b -> { b with label = type_key b.label }) definition.bounds
    || (definition.effects_explicit && definition.effect_tail <> signature.effect_tail)
    || not
         (row_subset definition.effects
            (if signature.effects_explicit then signature.effects else Syntax.unspecified_row.labels))
  then
    error definition.span "implementation of %s does not match its signature types or effects"
      definition.name;
  let inherited implementation declared =
    if implementation = [] then declared else implementation
  in
  let implementation =
    {
      definition with
      requires = inherited definition.requires signature.requires;
      ensures = inherited definition.ensures signature.ensures;
      operation_conditions =
        inherited definition.operation_conditions signature.operation_conditions;
      effects = (if definition.effects_explicit then definition.effects else signature.effects);
      effect_tail =
        (if definition.effects_explicit then definition.effect_tail else signature.effect_tail);
      effects_explicit = definition.effects_explicit || signature.effects_explicit;
    }
  in
  let operation_keys clauses =
    List.map
      (fun (instance, operation, name, condition) ->
        let identity = { resolve with lookup_name = (fun _ n -> n) } in
        (instance, operation, expression_key (expression identity [ (name, "$payload") ] condition)))
      clauses
  in
  let same_contracts =
    List.map expression_key implementation.requires = List.map expression_key signature.requires
    && List.map expression_key implementation.ensures = List.map expression_key signature.ensures
    && operation_keys implementation.operation_conditions
       = operation_keys signature.operation_conditions
    && List.sort compare implementation.effects = List.sort compare signature.effects
    && implementation.effects_explicit = signature.effects_explicit
  in
  if same_contracts then [ implementation ]
  else
    (* A checked forwarding call proves refinement through the ordinary resource
       and contract rules. Clients continue to name only the public signature. *)
    let helper = definition.name ^ "$implementation" in
    let at = definition.span in
    let name value = Syntax.expr at (Name value) in
    let target =
      match List.map (fun (instance, _) -> name instance) implementation.instances with
      | [] -> name helper
      | [ instance ] -> Syntax.expr at (Index (name helper, instance))
      | instances -> Syntax.expr at (Index (name helper, Syntax.expr at (Tuple instances)))
    in
    let call =
      Syntax.expr at
        (Call (target, List.map (fun (parameter, _) -> name parameter) implementation.parameters))
    in
    let identity =
      {
        resolve with
        lookup_name = (fun _ name -> if name = definition.name then helper else name);
        lookup_proof = (fun _ name -> name);
      }
    in
    let bound =
      List.map
        (fun name -> (name, name))
        (implementation.dimensions
        @ List.map fst implementation.instances
        @ List.map fst implementation.parameters)
    in
    let implementation =
      { implementation with name = helper; body = block identity bound implementation.body }
    in
    [
      implementation;
      { signature with body = [ { statement = Return call; span = at } ]; span = at };
    ]

let unique at kind entries =
  let seen = Hashtbl.create 16 in
  List.iter
    (fun name ->
      if Hashtbl.mem seen name then error at "duplicate %s %s" kind name;
      Hashtbl.add seen name ())
    entries

let member_name = function
  | Nested (name, _) | Public_module (name, _) -> name
  | Manifest eq -> eq.alias_name
  | Public_model fn -> fn.name
  | Abstract_type (name, _, _, _) -> name
  | Public_function fn -> fn.name
  | Public_record record -> record.record_name
  | Public_sum sum -> sum.sum_name
  | Public_effect effect -> effect.effect_name
  | Public_theorem theorem -> theorem.theorem_name
  | Include reference -> reference.path_name

let anonymous_signature unit =
  let program = unit.implementation in
  List.map
    (fun fn -> if List.mem fn.name program.models then Public_model fn else Public_function fn)
    unit.signatures
  @ List.filter_map
      (fun (record : record_decl) ->
        if not record.public_ then None
        else if record.opaque_ then
          Some
            (Abstract_type
               (record.record_name, record.record_types, record.record_dimensions, record.at))
        else Some (Public_record record))
      program.records
  @ List.filter_map
      (fun (sum : sum_decl) ->
        if not sum.public_ then None
        else if sum.opaque_ then
          Some (Abstract_type (sum.sum_name, sum.type_parameters, [], sum.at))
        else Some (Public_sum sum))
      program.sums
  @ List.filter_map
      (fun (effect : effect_decl) -> if effect.public_ then Some (Public_effect effect) else None)
      program.effect_declarations
  @ List.filter_map
      (fun (lemma : theorem) ->
        if lemma.public_ then Some (Public_theorem { lemma with proof = [] }) else None)
      program.theorems

let identity =
  {
    lookup_name = (fun _ name -> name);
    lookup_proof = (fun _ name -> name);
    record_type_count = (fun _ -> None);
    expand_type = (fun name args -> Named (name, args));
  }

let map_member resolve = function
  | Manifest eq ->
      let lookup_name at name =
        if List.mem name eq.binders then name else resolve.lookup_name at name
      in
      Manifest { eq with target = typ { resolve with lookup_name } [] eq.target }
  | Public_model fn -> Public_model (function_decl resolve [] fn.name fn)
  | Public_function fn -> Public_function (function_decl resolve [] fn.name fn)
  | Public_record record ->
      let resolve =
        {
          resolve with
          lookup_name =
            (fun at name ->
              if List.mem name record.record_types then name else resolve.lookup_name at name);
        }
      in
      let bound = List.map (fun name -> (name, name)) record.record_dimensions in
      Public_record
        {
          record with
          fields = List.map (fun (name, field) -> (name, typ resolve bound field)) record.fields;
        }
  | Public_sum sum ->
      let resolve =
        {
          resolve with
          lookup_name =
            (fun at name ->
              if List.mem name sum.type_parameters then name else resolve.lookup_name at name);
        }
      in
      Public_sum
        {
          sum with
          variants =
            List.map
              (fun (name, payload) -> (name, Option.map (typ resolve []) payload))
              sum.variants;
        }
  | Public_effect effect ->
      let resolve =
        {
          resolve with
          lookup_name =
            (fun at name ->
              if List.mem name effect.parameters then name else resolve.lookup_name at name);
        }
      in
      Public_effect
        {
          effect with
          operations = List.map (map_operation resolve effect.protocol_state) effect.operations;
        }
  | Public_theorem lemma ->
      let resolve =
        {
          resolve with
          lookup_name =
            (fun at name ->
              if List.mem name lemma.type_parameters then name else resolve.lookup_name at name);
        }
      in
      let bound =
        List.map (fun name -> (name, name)) (lemma.dimensions @ List.map fst lemma.parameters)
      in
      Public_theorem
        {
          lemma with
          parameters =
            List.map (fun (name, field) -> (name, typ resolve bound field)) lemma.parameters;
          proposition = expression resolve bound lemma.proposition;
        }
  | item -> item

let rec member_key resolve item =
  let numbered prefix names =
    List.mapi (fun index name -> (name, prefix ^ string_of_int index)) names
  in
  let binders types dims =
    let rename = numbered "$type" types @ numbered "$dim" dims in
    let resolver =
      {
        resolve with
        lookup_name = (fun _ name -> Option.value (List.assoc_opt name rename) ~default:name);
      }
    in
    (rename, resolver, fun field -> type_key (typ resolver rename field))
  in
  let fields key fields = List.map (fun (name, field) -> (name, key field)) fields in
  match item with
  | Public_model fn -> (
      match member_key resolve (Public_function fn) with
      | Public_function decl -> Public_model decl
      | _ -> assert false)
  | Manifest eq ->
      let rename, _, key = binders eq.binders [] in
      Manifest { eq with binders = List.map snd rename; target = key eq.target; location = nowhere }
  | Nested (name, items) -> Nested (name, List.sort compare (List.map (member_key resolve) items))
  | Public_module _ -> assert false
  | Public_function fn ->
      let rename =
        numbered "$header"
          (fn.type_parameters @ fn.row_parameters @ fn.dimensions @ List.map fst fn.instances
         @ List.map fst fn.parameters @ [ fn.result ] @ Option.to_list fn.witness)
      in
      let fn = function_decl resolve rename fn.name fn in
      Public_function
        {
          fn with
          span = nowhere;
          parameters = fields type_key fn.parameters;
          instances = fields type_key fn.instances;
          bounds = List.map (fun b -> { b with label = type_key b.label }) fn.bounds;
          provider =
            Option.map (fun (p : provider) -> { p with target = type_key p.target }) fn.provider;
          result_type = type_key fn.result_type;
          requires = List.map expression_key fn.requires;
          ensures = List.map expression_key fn.ensures;
          operation_conditions =
            List.map
              (fun (instance, operation, name, goal) ->
                let payload = "$payload" in
                let identity = { resolve with lookup_name = (fun _ n -> n) } in
                ( instance,
                  operation,
                  payload,
                  expression_key (expression identity [ (name, payload) ] goal) ))
              fn.operation_conditions
            |> List.sort compare;
          effects = List.sort compare fn.effects;
          body = [];
        }
  | Abstract_type (name, types, dims, _) ->
      Abstract_type
        (name, List.map snd (numbered "$type" types), List.map snd (numbered "$dim" dims), nowhere)
  | Public_theorem lemma ->
      let rename, resolve, key = binders lemma.type_parameters lemma.dimensions in
      let parameters = numbered "$arg" (List.map fst lemma.parameters) in
      Public_theorem
        {
          lemma with
          span = nowhere;
          public_ = true;
          proof = [];
          type_parameters = List.map (fun name -> List.assoc name rename) lemma.type_parameters;
          dimensions = List.map (fun name -> List.assoc name rename) lemma.dimensions;
          parameters =
            List.map (fun (name, field) -> (List.assoc name parameters, key field)) lemma.parameters;
          proposition = expression_key (expression resolve (parameters @ rename) lemma.proposition);
        }
  | Public_record record ->
      let rename, _, key = binders record.record_types record.record_dimensions in
      Public_record
        {
          record with
          at = nowhere;
          public_ = true;
          fields = fields key record.fields;
          record_types = List.map (fun name -> List.assoc name rename) record.record_types;
          record_dimensions = List.map (fun name -> List.assoc name rename) record.record_dimensions;
        }
  | Public_sum sum ->
      let rename, _, key = binders sum.type_parameters [] in
      Public_sum
        {
          sum with
          at = nowhere;
          public_ = true;
          type_parameters = List.map snd rename;
          variants = fields (Option.map key) sum.variants;
        }
  | Public_effect effect ->
      let rename, resolve, key = binders effect.parameters [] in
      let state = List.map (fun (x, _) -> (x, "$state")) (Option.to_list effect.protocol_state) in
      Public_effect
        {
          effect with
          at = nowhere;
          public_ = true;
          parameters = List.map snd rename;
          protocol_state = Option.map (fun (_, sort) -> ("$state", sort)) effect.protocol_state;
          operations =
            List.map
              (fun op ->
                let claim binders body =
                  expression_key (expression resolve (binders @ state) body)
                in
                {
                  op with
                  request = key op.request;
                  response = Option.map key op.response;
                  request_condition =
                    Option.map
                      (fun (a, body) -> ("$request", claim [ (a, "$request") ] body))
                      op.request_condition;
                  response_condition =
                    Option.map
                      (fun (a, b, body) ->
                        ("$request", "$response", claim [ (a, "$request"); (b, "$response") ] body))
                      op.response_condition;
                })
              effect.operations;
        }
  | Include _ -> assert false

type loaded = {
  reexports : (string * loaded) list;
  submodules : (string * loaded) list;
  members : signature_item list;
  file : string;
  digest : string;
  unit : compilation_unit;
  dependencies : (import * loaded) list;
  interfaces : (string * signature_item list) list;
  shared_types : (string * string) list;
  metadata : module_interface;
}

let dependency dependencies at alias =
  match List.find_opt (fun (import, _) -> import.alias = alias) dependencies with
  | Some (_, loaded) -> loaded
  | None -> error at "unknown module alias %s" alias

let split_path name =
  match String.index_opt name ':' with
  | None -> None
  | Some index ->
      Some (String.sub name 0 index, String.sub name (index + 2) (String.length name - index - 2))

let rec descend loaded at name =
  match split_path name with
  | None -> (
      match List.assoc_opt name loaded.reexports with
      | None -> (loaded, name)
      | Some origin -> descend origin at name)
  | Some (child, rest) -> (
      match List.assoc_opt child loaded.submodules with
      | Some next -> descend next at rest
      | None -> error at "unknown or private submodule %s" child)

let exported_names items =
  List.concat_map
    (function
      | Public_sum sum -> sum.sum_name :: List.map fst sum.variants | item -> [ member_name item ])
    items
  |> List.sort_uniq String.compare

let external_name dependencies at name =
  match split_path name with
  | Some (alias, member) ->
      let loaded, member = descend (dependency dependencies at alias) at member in
      if
        not
          (List.exists
             (fun item ->
               member_name item = member
               ||
               match item with Public_sum sum -> List.mem_assoc member sum.variants | _ -> false)
             loaded.members
          || List.mem_assoc member loaded.shared_types)
      then error at "%s is not exported by module %s" member alias;
      Option.value
        (List.assoc_opt member loaded.shared_types)
        ~default:("$" ^ Option.get loaded.unit.module_name ^ "::" ^ member)
  | None -> name

let digest value =
  Digest.BLAKE256.(to_hex (string (Marshal.to_string value [ Marshal.No_sharing ])))

let equations items = List.filter_map (function Manifest eq -> Some eq | _ -> None) items

let rec expand_equation equations path name args =
  match List.find_opt (fun eq -> eq.alias_name = name) equations with
  | None -> Named (name, args)
  | Some eq ->
      if List.mem name path then error eq.location "cyclic type equation %s" name;
      if List.length args <> List.length eq.binders then
        error eq.location "type alias arity mismatch";
      let env = List.combine eq.binders args in
      let expand_type key args =
        match (List.assoc_opt key env, args) with
        | Some (TypeArgument value), [] -> value
        | Some _, _ -> error eq.location "invalid type alias argument"
        | None, _ -> expand_equation equations (name :: path) key args
      in
      typ { identity with expand_type } [] eq.target

let contract_hash name items =
  digest (name, List.map (member_key identity) items |> List.sort compare)

let rec flatten_signature prefix items =
  let local name =
    List.exists
      (fun item ->
        member_name item = name
        || match item with Public_sum sum -> List.mem_assoc name sum.variants | _ -> false)
      items
  in
  let qualify name = prefix ^ name in
  let lookup_name _ name =
    let head = match split_path name with Some (first, _) -> first | None -> name in
    if local head then qualify name else name
  in
  let resolver = { identity with lookup_name } in
  List.concat_map
    (function
      | Nested (name, children) -> flatten_signature (qualify name ^ "::") children
      | item ->
          let name = qualify (member_name item) in
          [
            (match map_member resolver item with
            | Abstract_type (_, types, dims, at) -> Abstract_type (name, types, dims, at)
            | Public_record record -> Public_record { record with record_name = name }
            | Public_sum sum ->
                Public_sum
                  {
                    sum with
                    sum_name = name;
                    variants =
                      List.map (fun (label, payload) -> (qualify label, payload)) sum.variants;
                  }
            | Public_effect effect -> Public_effect { effect with effect_name = name }
            | Public_function fn -> Public_function { fn with name }
            | Public_model fn -> Public_model { fn with name }
            | Manifest eq -> Manifest { eq with alias_name = name }
            | Public_theorem lemma -> Public_theorem { lemma with theorem_name = name }
            | _ -> assert false);
          ])
    items

let check_signature linked items =
  let items = flatten_signature "" items in
  let abstracts =
    List.filter_map (function Abstract_type (name, _, _, _) -> Some name | _ -> None) items
  in
  let models = List.filter_map (function Public_model fn -> Some fn.name | _ -> None) items in
  let external_member name =
    String.contains name ':' && not (List.exists (fun item -> member_name item = name) items)
  in
  let imported name =
    if String.starts_with ~prefix:"$" name then String.sub name 1 (String.length name - 1) else name
  in
  let abstract name types dims at =
    let fields = [] in
    {
      record_name = name;
      record_types = types;
      record_dimensions = dims;
      fields;
      invariants = [];
      public_ = true;
      opaque_ = true;
      at;
    }
  in
  let records =
    List.filter_map
      (function
        | Abstract_type (name, types, dims, at) -> Some (abstract name types dims at)
        | Public_record record -> Some record
        | _ -> None)
      items
    @ List.filter (fun record -> external_member record.record_name) linked.records
  in
  let resolve =
    {
      identity with
      expand_type = expand_equation (equations items) [];
      lookup_name = (fun _ name -> imported name);
      record_type_count =
        (fun name ->
          List.find_map
            (fun record ->
              if record.record_name = name then Some (List.length record.record_types) else None)
            records);
    }
  in
  let items = List.map (map_member resolve) items in
  let functions =
    List.filter_map (function Public_function fn | Public_model fn -> Some fn | _ -> None) items
    @ List.filter_map
        (fun (fn : function_decl) ->
          if external_member fn.name && List.mem fn.name linked.module_exports then
            Some { fn with body = []; requires = []; ensures = []; operation_conditions = [] }
          else None)
        linked.functions
  in
  let records =
    List.filter (fun record -> external_member record.record_name || record.opaque_) records
    @ List.filter_map (function Public_record record -> Some record | _ -> None) items
  in
  let sums =
    List.filter_map (function Public_sum sum -> Some sum | _ -> None) items
    @ List.filter (fun sum -> external_member sum.sum_name) linked.sums
  in
  let effects =
    List.filter_map (function Public_effect effect -> Some effect | _ -> None) items
    @ List.filter (fun effect -> external_member effect.effect_name) linked.effect_declarations
  in
  let theorems =
    List.filter_map (function Public_theorem lemma -> Some lemma | _ -> None) items
  in
  let aliases =
    List.map
      (fun (eq : equation) ->
        unique eq.location "type binder" eq.binders;
        {
          record_name = "$alias:" ^ eq.alias_name;
          record_types = eq.binders;
          record_dimensions = [];
          fields = [ ("target", eq.target) ];
          invariants = [];
          public_ = false;
          opaque_ = false;
          at = eq.location;
        })
      (equations items)
  in
  let declarations = program ~records:(aliases @ records) ~sums ~effects functions theorems in
  Core.check_interface
    {
      declarations with
      abstract_types = abstracts @ linked.abstract_types;
      models = models @ linked.models;
      module_exports = List.map (fun fn -> fn.name) functions;
    }

let seal ?(inherited = []) ?required ?(external_ = false) file source unit dependencies =
  let at = { nowhere with file } in
  let member_key items =
    let record_type_count name =
      let local =
        List.find_map
          (function
            | Abstract_type (member, types, _, _) when member = name -> Some (List.length types)
            | Public_record record when record.record_name = name ->
                Some (List.length record.record_types)
            | _ -> None)
          items
      in
      match local with
      | Some _ -> local
      | None ->
          List.find_map
            (fun (_, loaded) ->
              List.find_map
                (fun record ->
                  if "$" ^ loaded.metadata.owner ^ "::" ^ record.record_name = name then
                    Some (List.length record.record_types)
                  else None)
                loaded.unit.implementation.records)
            dependencies
    in
    member_key { identity with record_type_count }
  in
  let resolve =
    {
      identity with
      lookup_name =
        (fun location name ->
          match split_path name with
          | Some (alias, _)
            when not (List.exists (fun (import, _) -> import.alias = alias) dependencies) ->
              name
          | _ -> external_name dependencies (if location = nowhere then at else location) name);
    }
  in
  let definitions =
    List.map (fun signature -> (signature.signature_name, signature)) unit.module_signatures
  in
  unique at "module signature" (List.map fst definitions);
  let expanded = Hashtbl.create 8 in
  let rec expand path name =
    match Hashtbl.find_opt expanded name with
    | Some items -> items
    | None ->
        let declaration = List.assoc name definitions in
        if List.mem name path then error declaration.location "cyclic signature include %s" name;
        let items =
          List.concat_map
            (function
              | Include reference ->
                  if reference.sharing <> [] then
                    error reference.location "type sharing requires module ascription";
                  lookup (name :: path) reference
              | Public_module (child, reference) ->
                  if reference.sharing <> [] then
                    error reference.location "sharing requires a module header";
                  [ Nested (child, lookup (name :: path) reference) ]
              | item -> [ map_member resolve item ])
            declaration.members
        in
        unique declaration.location "signature member" (List.map member_name items);
        List.iter
          (function
            | Abstract_type (_, types, dims, location) ->
                unique location "type binder" (types @ dims)
            | Public_function fn | Public_model fn ->
                unique fn.span "signature binding"
                  (fn.type_parameters @ fn.row_parameters @ fn.dimensions
                 @ List.map fst fn.instances @ List.map fst fn.parameters @ [ fn.result ]
                 @ Option.to_list fn.witness)
            | Public_theorem lemma ->
                unique lemma.span "theorem binding"
                  (lemma.type_parameters @ lemma.dimensions @ List.map fst lemma.parameters)
            | Public_record record when record.invariants <> [] ->
                error record.at "record invariants are private"
            | _ -> ())
          items;
        Hashtbl.add expanded name items;
        items
  and lookup path (reference : signature_ref) =
    let missing () = error reference.location "unknown module signature %s" reference.path_name in
    match String.split_on_char ':' reference.path_name with
    | [ name ] when List.mem_assoc name definitions -> expand path name
    | [ name ] when List.mem_assoc name inherited -> List.assoc name inherited
    | [ alias; ""; name ] -> (
        let target = dependency dependencies reference.location alias in
        match List.assoc_opt name target.interfaces with Some items -> items | None -> missing ())
    | _ -> missing ()
  in
  let interfaces = List.map (fun (name, _) -> (name, expand [] name)) definitions in
  let required =
    match (required, unit.constraint_) with
    | Some items, Some reference ->
        if reference.sharing <> [] then
          error reference.location "required interface already fixes type identities";
        if List.map (member_key items) items <> List.map (member_key items) (lookup [] reference)
        then error at "module ascription conflicts with required interface";
        Some items
    | None, Some reference -> Some (lookup [] reference)
    | other, None -> other
  in
  let unit =
    match required with
    | Some _ when unit.constraint_ = None ->
        { unit with constraint_ = Some { location = at; path_name = "$required"; sharing = [] } }
    | _ -> unit
  in
  let unit, members, shared_types =
    match unit.constraint_ with
    | None ->
        ( unit,
          List.map (map_member resolve)
            (anonymous_signature unit @ List.map (fun eq -> Manifest eq) unit.equations),
          [] )
    | Some reference ->
        if anonymous_signature unit <> [] then
          error reference.location "ascribed module cannot redeclare exports";
        let items = Option.get required in
        let key = member_key items in
        let program = unit.implementation in
        let find name = List.find_opt (fun item -> member_name item = name) items in
        let shared_types =
          List.map
            (fun (name, target) ->
              let arity =
                match find name with
                | Some (Abstract_type (_, types, dims, _)) -> (List.length types, List.length dims)
                | _ -> error reference.location "sharing requires an abstract type %s" name
              in
              let other, member =
                match split_path target with
                | Some (alias, path) ->
                    descend
                      (dependency dependencies reference.location alias)
                      reference.location path
                | None -> error reference.location "sharing requires an imported type"
              in
              let matches = function
                | Abstract_type (_, types, dims, _) -> (List.length types, List.length dims) = arity
                | Public_record record ->
                    (List.length record.record_types, List.length record.record_dimensions) = arity
                | Public_sum sum -> (List.length sum.type_parameters, 0) = arity
                | _ -> false
              in
              if
                not
                  (List.exists
                     (fun item -> member_name item = member && matches item)
                     other.members)
              then error reference.location "sharing target must be a public type of matching arity";
              (name, external_name dependencies reference.location target))
            reference.sharing
        in
        unique reference.location "shared type" (List.map fst shared_types);
        let declarations =
          List.map (fun eq -> Manifest eq) unit.equations
          @ List.map (fun (record : record_decl) -> Public_record record) program.records
          @ List.map (fun sum -> Public_sum sum) program.sums
          @ List.map (fun effect -> Public_effect effect) program.effect_declarations
          @ List.map (fun theorem -> Public_theorem theorem) program.theorems
          @ List.map
              (fun fn ->
                if List.mem fn.name program.models then Public_model fn else Public_function fn)
              program.functions
        in
        let check item =
          let name = member_name item in
          let implementation = List.find_opt (fun decl -> member_name decl = name) declarations in
          let mismatch () =
            error reference.location "implementation of %s does not match module signature" name
          in
          match (item, implementation) with
          | Nested _, _ -> ()
          | Public_model _, Some (Public_model _) -> ()
          | Public_function _, Some (Public_model _) | Public_model _, Some (Public_function _) ->
              mismatch ()
          | Abstract_type _, None when List.mem_assoc name shared_types -> ()
          | _, None -> error reference.location "signature member %s has no implementation" name
          | _, Some _ when List.mem_assoc name shared_types -> mismatch ()
          | Abstract_type (_, types, dims, _), Some (Public_record record) ->
              if
                List.length record.record_types <> List.length types
                || List.length record.record_dimensions <> List.length dims
              then mismatch ()
          | Abstract_type (_, types, [], _), Some (Public_sum sum) ->
              if List.length sum.type_parameters <> List.length types then mismatch ()
          | Public_function _, Some (Public_function _) -> ()
          | _, Some decl ->
              let sharing =
                {
                  identity with
                  lookup_name =
                    (fun _ name -> Option.value (List.assoc_opt name shared_types) ~default:name);
                }
              in
              if key (map_member sharing item) <> key (map_member sharing (map_member resolve decl))
              then mismatch ()
        in
        if not external_ then List.iter check items;
        let flags name =
          match find name with
          | Some (Abstract_type _) -> (true, true)
          | Some _ -> (true, false)
          | None -> (false, false)
        in
        let records =
          List.map
            (fun (record : record_decl) ->
              let public_, opaque_ = flags record.record_name in
              { record with public_; opaque_ })
            program.records
        in
        let sums =
          List.map
            (fun (sum : sum_decl) ->
              let public_, opaque_ = flags sum.sum_name in
              { sum with public_; opaque_ })
            program.sums
        in
        let effect_declarations =
          List.map
            (fun (effect : effect_decl) ->
              { effect with public_ = Option.is_some (find effect.effect_name) })
            program.effect_declarations
        in
        let theorems =
          List.map
            (fun (lemma : theorem) ->
              { lemma with public_ = Option.is_some (find lemma.theorem_name) })
            program.theorems
        in
        let signatures =
          List.filter_map
            (function Public_function fn | Public_model fn -> Some fn | _ -> None)
            items
        in
        ( {
            unit with
            signatures;
            implementation = { program with records; sums; effect_declarations; theorems };
          },
          items,
          shared_types )
  in
  let owner = Option.value unit.module_name ~default:file in
  let keys items = List.sort compare (List.map (member_key items) items) in
  let interface_hash =
    digest
      ( owner,
        keys members,
        shared_types,
        List.map (fun (name, items) -> (name, keys items)) interfaces )
  in
  let tokens =
    Array.map (fun (token : Lexer.token) -> (token.kind, token.text)) (Lexer.scan ~file source)
  in
  let metadata =
    {
      source_file = file;
      owner;
      ascription = Option.map (fun reference -> reference.path_name) unit.constraint_;
      interface_hash;
      implementation_hash = digest tokens;
      imports_used =
        List.map (fun (_, loaded) -> loaded.metadata.owner) dependencies
        |> List.sort_uniq String.compare;
    }
  in
  {
    submodules = [];
    reexports = [];
    members;
    file;
    digest = Digest.to_hex (Digest.string source);
    unit;
    dependencies;
    interfaces;
    shared_types;
    metadata;
  }

let read file =
  let channel = open_in_bin file in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let canonical file =
  let absolute = if Filename.is_relative file then Filename.concat (Sys.getcwd ()) file else file in
  try Unix.realpath absolute with Unix.Unix_error _ -> absolute

let nested items =
  List.filter_map (function Nested (name, items) -> Some (name, items) | _ -> None) items

let rec external_unit name items =
  let unit = Syntax.parse_unit ~file:name "" in
  let records =
    List.filter_map
      (function
        | Abstract_type (record_name, record_types, record_dimensions, at) ->
            Some
              {
                record_name;
                record_types;
                record_dimensions;
                at;
                fields = [];
                public_ = false;
                opaque_ = true;
                invariants = [];
              }
        | Public_record record -> Some { record with public_ = false }
        | _ -> None)
      items
  in
  let sums =
    List.filter_map
      (function Public_sum sum -> Some { sum with public_ = false } | _ -> None)
      items
  in
  let effects =
    List.filter_map
      (function Public_effect effect -> Some { effect with public_ = false } | _ -> None)
      items
  in
  let functions =
    List.filter_map (function Public_function fn | Public_model fn -> Some fn | _ -> None) items
  in
  let theorems =
    List.filter_map
      (function Public_theorem lemma -> Some { lemma with public_ = false } | _ -> None)
      items
  in
  let models = List.filter_map (function Public_model fn -> Some fn.name | _ -> None) items in
  let abstract_types =
    List.filter_map (function Abstract_type (name, _, _, _) -> Some name | _ -> None) items
  in
  let externals =
    List.map (fun fn -> fn.name) functions @ List.map (fun lemma -> lemma.theorem_name) theorems
  in
  {
    unit with
    module_name = Some name;
    equations = equations items;
    children = List.map (fun (name, items) -> (name, external_unit name items)) (nested items);
    implementation =
      {
        (program ~records ~sums ~effects functions theorems) with
        models;
        abstract_types;
        externals;
      };
  }

let rec module_at dependencies at name =
  match split_path name with
  | None -> dependency dependencies at name
  | Some (alias, rest) ->
      let parent = dependency dependencies at alias in
      let children =
        List.map
          (fun (alias, child) -> ({ alias; at; path = alias; logical = true }, child))
          parent.submodules
      in
      module_at children at rest

let load_source ?(bindings = []) ?(imports = []) ?(separate = false) ?(on_interfaces = ignore) ~file
    source =
  let with_imports owner unit =
    let extra = Option.value (List.assoc_opt owner imports) ~default:[] in
    let hidden =
      List.map
        (fun path -> { path; logical = true; alias = "$use:" ^ path; at = { nowhere with file } })
        extra
    in
    { unit with imports = unit.imports @ hidden }
  in
  let assumptions = ref [] in
  let cache = Hashtbl.create 16 and active = Hashtbl.create 16 in
  let names = Hashtbl.create 16 and order = ref [] in
  let rec load ?(inherited = []) ?(scope = []) ?required ?(external_ = false) at file source unit =
    if Hashtbl.mem active file then error at "cyclic module import of %s" file;
    match Hashtbl.find_opt cache file with
    | Some loaded -> loaded
    | None ->
        Hashtbl.add active file ();

        let at = { nowhere with file } in
        if unit.module_name = None && unit.signatures <> [] then
          error at "function signatures require a module declaration";
        if
          unit.module_name = None
          && List.exists (fun (r : record_decl) -> r.opaque_) unit.implementation.records
        then error at "opaque records require a defining module";
        if
          unit.module_name = None
          && List.exists (fun (d : sum_decl) -> d.opaque_) unit.implementation.sums
        then error at "opaque sums require a defining module";
        unique at "import alias" (List.map (fun (i : import) -> i.alias) unit.imports);
        unique at "function"
          (List.map (fun (f : function_decl) -> f.name) unit.implementation.functions);
        unique at "signature" (List.map (fun (f : function_decl) -> f.name) unit.signatures);
        unique at "record"
          (List.map (fun (r : record_decl) -> r.record_name) unit.implementation.records);
        unique at "declaration"
          (List.map (fun eq -> eq.alias_name) unit.equations
          @ List.map (fun (f : function_decl) -> f.name) unit.implementation.functions
          @ List.map (fun (r : record_decl) -> r.record_name) unit.implementation.records
          @ List.map (fun (d : sum_decl) -> d.sum_name) unit.implementation.sums
          @ List.map
              (fun (d : effect_decl) -> d.effect_name)
              unit.implementation.effect_declarations
          @ List.map (fun (t : theorem) -> t.theorem_name) unit.implementation.theorems);
        unique at "constructor"
          (List.concat_map (fun (d : sum_decl) -> List.map fst d.variants) unit.implementation.sums);
        List.iter
          (fun (signature : function_decl) ->
            unique signature.span "signature binding"
              (signature.type_parameters @ signature.row_parameters @ signature.dimensions
             @ List.map fst signature.instances @ List.map fst signature.parameters
             @ [ signature.result ] @ Option.to_list signature.witness))
          unit.signatures;
        Option.iter
          (fun name ->
            match Hashtbl.find_opt names name with
            | Some previous when previous <> file ->
                error at "module name %s is already used by %s" name previous
            | _ -> Hashtbl.replace names name file)
          unit.module_name;
        let dep alias child = ({ alias; path = alias; logical = true; at }, child) in
        let dependencies =
          List.map
            (fun import ->
              let dependency =
                if import.logical then (
                  let items =
                    match List.assoc_opt import.path bindings with
                    | Some items -> items
                    | None ->
                        error import.at "missing interface for %s; supply --use %s=FILE" import.path
                          import.path
                  in
                  let hash = contract_hash import.path items in
                  assumptions := (import.path, hash) :: !assumptions;
                  load ~external_:true ~required:items import.at ("$interface:" ^ import.path) ""
                    (with_imports import.path (external_unit import.path items)))
                else (
                  if separate then error import.at "separate compilation requires logical imports";
                  if
                    import.path = ""
                    || (not (Filename.is_relative import.path))
                    || String.contains import.path '\000'
                  then error import.at "import path must be a nonempty relative path without NUL";
                  let path = canonical (Filename.concat (Filename.dirname file) import.path) in
                  let text =
                    try read path
                    with Sys_error message -> error import.at "cannot read module: %s" message
                  in
                  load import.at path text (Syntax.parse_unit ~file:path text))
              in
              if dependency.unit.module_name = None then
                error import.at "imported source needs a module declaration";
              (import, dependency))
            unit.imports
          @ scope
        in
        unique at "module binding"
          (List.map (fun (import, _) -> import.alias) dependencies
          @ List.map fst unit.children @ List.map fst unit.aliases);
        List.iter
          (fun (fn : function_decl) ->
            if List.mem fn.name unit.implementation.models then
              error fn.span "use a model declaration in a named signature")
          unit.signatures;
        let loaded = seal ~inherited ?required ~external_ file source unit dependencies in
        let public_children = nested loaded.members in
        let scope, children =
          List.fold_left
            (fun (scope, children) (name, child) ->
              let owner =
                match unit.module_name with None -> name | Some owner -> owner ^ "::" ^ name
              in
              let required = List.assoc_opt name public_children in
              let child =
                load ~inherited:(loaded.interfaces @ inherited) ~scope ?required ~external_ at
                  (file ^ "#" ^ name)
                  source
                  { child with module_name = Some owner }
              in
              (dep name child :: scope, (name, child) :: children))
            (dependencies, []) unit.children
        in
        let scope, children =
          List.fold_left
            (fun (scope, children) (alias, path) ->
              if separate && List.mem_assoc alias public_children then
                error at "an independent provider needs a definition for public submodule %s" alias;
              let child = module_at scope at path in
              (dep alias child :: scope, (alias, child) :: children))
            (scope, children) unit.aliases
        in
        List.iter
          (fun (name, items) ->
            match List.assoc_opt name children with
            | None -> error at "missing submodule %s" name
            | Some child when contract_hash name items <> contract_hash name child.members ->
                error at "submodule %s does not match its signature" name
            | _ -> ())
          public_children;
        let opened = List.map (module_at scope at) unit.includes in
        let included =
          List.concat_map
            (fun child ->
              List.map
                (fun name -> (name, child))
                (exported_names child.members @ List.map fst child.reexports))
            opened
        in
        unique at "included binding" (List.map fst included @ exported_names loaded.members);
        let reexports = if loaded.unit.constraint_ = None then included else [] in
        let children =
          if loaded.unit.constraint_ = None then
            children @ List.concat_map (fun child -> child.submodules) opened
          else children
        in
        unique at "submodule" (List.map fst children);
        let submodules =
          List.filter
            (fun (name, _) -> loaded.unit.constraint_ = None || List.mem_assoc name public_children)
            children
        in
        let imports_used =
          List.map (fun (_, child) -> child.metadata.owner) scope |> List.sort_uniq String.compare
        in
        let children_hash =
          List.map (fun (name, child) -> (name, child.metadata.interface_hash)) submodules
        in
        let included_hash = List.map (fun child -> child.metadata.interface_hash) opened in
        let interface_hash =
          if (children_hash = [] && included_hash = []) || loaded.unit.constraint_ <> None then
            loaded.metadata.interface_hash
          else digest (loaded.metadata.interface_hash, children_hash, included_hash)
        in
        let loaded =
          {
            loaded with
            dependencies = scope;
            submodules;
            reexports;
            metadata = { loaded.metadata with imports_used; interface_hash };
          }
        in
        Hashtbl.remove active file;
        Hashtbl.add cache file loaded;
        order := loaded :: !order;
        loaded
  in
  let file = canonical file in
  let unit = Syntax.parse_unit ~file source in
  let required = Option.bind unit.module_name (fun name -> List.assoc_opt name bindings) in
  let unit = match unit.module_name with Some name -> with_imports name unit | None -> unit in
  let root = load ?required { nowhere with file } file source unit in
  on_interfaces root.interfaces;
  if
    root.unit.module_name = None && root.dependencies = [] && root.unit.signatures = []
    && root.interfaces = [] && root.unit.equations = [] && root.unit.includes = []
  then root.unit.implementation
  else
    let origins = ref [] and exports = ref [] in
    let qualify loaded name =
      if loaded.file = root.file then name else Option.get loaded.unit.module_name ^ "::" ^ name
    in
    let included loaded at name =
      List.filter_map
        (fun path ->
          let child = module_at loaded.dependencies at path in
          let head = match split_path name with Some (head, _) -> head | None -> name in
          if
            List.mem head (exported_names child.members)
            || List.mem_assoc head child.reexports
            || List.mem_assoc head child.submodules
          then Some (path ^ "::" ^ name)
          else None)
        loaded.unit.includes
    in
    let resolve_name loaded public_only at name =
      let name =
        match included loaded at name with
        | [] -> name
        | [ path ] -> path
        | _ -> error at "ambiguous included binding %s" name
      in
      let canonical_name name = String.sub name 1 (String.length name - 1) in
      if String.starts_with ~prefix:"$" name then canonical_name name
      else if List.mem_assoc name loaded.shared_types then
        canonical_name (List.assoc name loaded.shared_types)
      else
        match split_path name with
        | Some (alias, member) ->
            let dependency =
              match List.find_opt (fun (import, _) -> import.alias = alias) loaded.dependencies with
              | Some (_, dependency) -> dependency
              | None -> error at "unknown module alias %s" alias
            in
            if
              public_only && loaded.unit.constraint_ <> None
              && (List.mem_assoc alias loaded.unit.children
                 || List.mem_assoc alias loaded.unit.aliases)
              && not (List.mem_assoc alias loaded.submodules)
            then error at "module interface cannot expose private submodule %s" alias;
            let dependency, member = descend dependency at member in
            if List.mem_assoc member dependency.shared_types then
              canonical_name (List.assoc member dependency.shared_types)
            else (
              if
                not
                  (List.exists
                     (fun (f : function_decl) -> f.name = member)
                     dependency.unit.signatures
                  || List.exists (fun eq -> eq.alias_name = member) (equations dependency.members)
                  || List.exists
                       (fun (d : effect_decl) -> d.effect_name = member && d.public_)
                       dependency.unit.implementation.effect_declarations
                  || List.exists
                       (fun (r : record_decl) -> r.record_name = member && r.public_)
                       dependency.unit.implementation.records
                  || List.exists
                       (fun (d : sum_decl) ->
                         d.public_
                         && (d.sum_name = member
                            || ((not d.opaque_) && List.mem_assoc member d.variants)))
                       dependency.unit.implementation.sums)
              then error at "%s is not exported by module %s" member alias;
              qualify dependency member)
        | None when List.exists (fun eq -> eq.alias_name = name) loaded.unit.equations ->
            if
              public_only
              && not (List.exists (fun eq -> eq.alias_name = name) (equations loaded.members))
            then error at "module interface cannot expose private type equation %s" name;
            qualify loaded name
        | None ->
            let effect =
              List.find_opt
                (fun (d : effect_decl) -> d.effect_name = name)
                loaded.unit.implementation.effect_declarations
            in
            if Option.is_some effect then (
              if public_only && not (Option.get effect).public_ then
                error at "module interface cannot expose private effect %s" name;
              qualify loaded name)
            else
              let sum =
                List.find_opt
                  (fun (d : sum_decl) -> d.sum_name = name || List.mem_assoc name d.variants)
                  loaded.unit.implementation.sums
              in
              if Option.is_some sum then (
                if public_only && not (Option.get sum).public_ then
                  error at "module interface cannot expose private sum %s" name;
                qualify loaded name)
              else if
                List.exists
                  (fun (r : record_decl) -> r.record_name = name)
                  loaded.unit.implementation.records
              then (
                if
                  public_only
                  && not
                       (List.exists
                          (fun (r : record_decl) -> r.record_name = name && r.public_)
                          loaded.unit.implementation.records)
                then error at "module interface cannot expose private record %s" name;
                qualify loaded name)
              else if
                List.exists
                  (fun (f : function_decl) -> f.name = name)
                  loaded.unit.implementation.functions
              then (
                if
                  public_only
                  && not
                       (List.exists
                          (fun (f : function_decl) -> f.name = name)
                          loaded.unit.signatures)
                then error at "module interface cannot refer to private function %s" name;
                qualify loaded name)
              else name
    in

    let record_type_count name =
      List.find_map
        (fun loaded ->
          List.find_map
            (fun (r : record_decl) ->
              if qualify loaded r.record_name = name then Some (List.length r.record_types)
              else None)
            loaded.unit.implementation.records)
        !order
    in
    let resolve_reference loaded (reference : proof_reference) =
      let reference =
        match included loaded reference.at reference.lemma with
        | [] -> reference
        | [ lemma ] -> { reference with lemma }
        | _ -> error reference.at "ambiguous included theorem %s" reference.lemma
      in
      let lemma =
        match split_path reference.lemma with
        | Some (alias, member) ->
            let dependency =
              match List.find_opt (fun (import, _) -> import.alias = alias) loaded.dependencies with
              | Some (_, dependency) -> dependency
              | None -> error reference.at "unknown module alias %s" alias
            in
            let dependency, member = descend dependency reference.at member in
            if
              not
                (List.exists
                   (fun (t : theorem) -> t.theorem_name = member && t.public_)
                   dependency.unit.implementation.theorems)
            then error reference.at "%s is not an exported theorem of module %s" member alias;
            qualify dependency member
        | None ->
            if
              List.exists
                (fun (t : theorem) -> t.theorem_name = reference.lemma)
                loaded.unit.implementation.theorems
            then qualify loaded reference.lemma
            else reference.lemma
      in

      { reference with lemma }
    in
    let all_equations =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (eq : equation) ->
              unique eq.location "type binder" eq.binders;
              let resolve =
                {
                  identity with
                  lookup_name =
                    (fun at name ->
                      if List.mem name eq.binders then name else resolve_name loaded true at name);
                }
              in
              {
                eq with
                alias_name = qualify loaded eq.alias_name;
                target = typ resolve [] eq.target;
              })
            loaded.unit.equations)
        !order
    in
    List.iter
      (fun eq ->
        ignore
          (expand_equation all_equations [] eq.alias_name
             (List.map (fun _ -> TypeArgument (Scalar Unit)) eq.binders)))
      all_equations;
    let resolve loaded public_only =
      {
        expand_type = expand_equation all_equations [];
        lookup_name = resolve_name loaded public_only;
        record_type_count;
        lookup_proof =
          (fun at lemma -> (resolve_reference loaded { lemma; arguments = None; at }).lemma);
      }
    in
    let refinements = ref [] in
    let functions, theorems =
      List.fold_left
        (fun (fs, ts) loaded ->
          List.iter
            (fun (signature : function_decl) ->
              if
                not
                  (List.exists
                     (fun (f : function_decl) -> f.name = signature.name)
                     loaded.unit.implementation.functions)
              then error signature.span "signature %s has no implementation" signature.name)
            loaded.unit.signatures;
          let functions =
            List.concat_map
              (fun (definition : function_decl) ->
                let name = qualify loaded definition.name in
                origins := (name, loaded.file) :: !origins;
                let definition_resolved = function_decl (resolve loaded false) [] name definition in
                match
                  List.find_opt
                    (fun (f : function_decl) -> f.name = definition.name)
                    loaded.unit.signatures
                with
                | Some signature ->
                    exports := name :: !exports;
                    let declarations =
                      interface (resolve loaded true) signature definition_resolved
                    in
                    List.iter
                      (fun (fn : function_decl) ->
                        if fn.name <> name then origins := (fn.name, loaded.file) :: !origins)
                      declarations;
                    List.iter
                      (fun (fn : function_decl) ->
                        if fn.name <> name then refinements := (name, fn.name) :: !refinements)
                      declarations;
                    declarations
                | None ->
                    if
                      loaded.file = root.file && loaded.unit.module_name = None
                      && loaded.unit.signatures = []
                    then exports := name :: !exports;
                    [ definition_resolved ])
              loaded.unit.implementation.functions
          in
          let theorems =
            List.map
              (fun (t : theorem) ->
                origins := (qualify loaded t.theorem_name, loaded.file) :: !origins;
                let env =
                  List.map (fun name -> (name, name)) t.type_parameters
                  @ List.map (fun name -> (name, name)) t.dimensions
                  @ List.map (fun (n, _) -> (n, n)) t.parameters
                in
                let outer = resolve loaded false in
                let resolve =
                  {
                    outer with
                    lookup_name =
                      (fun at name ->
                        if List.mem name t.type_parameters then name else outer.lookup_name at name);
                  }
                in
                let statement_resolve =
                  {
                    resolve with
                    lookup_name =
                      (fun at name ->
                        if List.mem name t.type_parameters then name
                        else resolve_name loaded t.public_ at name);
                  }
                in
                {
                  t with
                  theorem_name = qualify loaded t.theorem_name;
                  parameters =
                    List.map (fun (n, ty) -> (n, typ statement_resolve env ty)) t.parameters;
                  proposition = expression statement_resolve env t.proposition;
                  proof = proof_block resolve env t.proof;
                })
              loaded.unit.implementation.theorems
          in
          (fs @ functions, ts @ theorems))
        ([], []) (List.rev !order)
    in
    let records =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (r : record_decl) ->
              origins := (qualify loaded r.record_name, loaded.file) :: !origins;
              let enclosing = resolve loaded (r.public_ && not r.opaque_) in
              let resolve =
                {
                  enclosing with
                  lookup_name =
                    (fun at name ->
                      if List.mem name r.record_types then name else enclosing.lookup_name at name);
                }
              in
              let bound = List.map (fun n -> (n, n)) r.record_dimensions in
              {
                r with
                record_name = qualify loaded r.record_name;
                fields = List.map (fun (n, t) -> (n, typ resolve bound t)) r.fields;
              })
            loaded.unit.implementation.records)
        (List.rev !order)
    in
    let sums =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (d : sum_decl) ->
              let names = d.sum_name :: List.map fst d.variants in
              List.iter
                (fun name -> origins := (qualify loaded name, loaded.file) :: !origins)
                names;
              let enclosing = resolve loaded (d.public_ && not d.opaque_) in
              let resolve =
                {
                  enclosing with
                  lookup_name =
                    (fun at name ->
                      if List.mem name d.type_parameters then name
                      else enclosing.lookup_name at name);
                }
              in
              {
                d with
                sum_name = qualify loaded d.sum_name;
                variants =
                  List.map
                    (fun (n, t) -> (qualify loaded n, Option.map (typ resolve []) t))
                    d.variants;
              })
            loaded.unit.implementation.sums)
        (List.rev !order)
    in
    let effect_declarations =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (d : effect_decl) ->
              origins := (qualify loaded d.effect_name, loaded.file) :: !origins;
              let outer = resolve loaded d.public_ in
              let resolve =
                {
                  outer with
                  lookup_name =
                    (fun at name ->
                      if List.mem name d.parameters then name else outer.lookup_name at name);
                }
              in
              {
                d with
                effect_name = qualify loaded d.effect_name;
                operations = List.map (map_operation resolve d.protocol_state) d.operations;
              })
            loaded.unit.implementation.effect_declarations)
        (List.rev !order)
    in
    let names field =
      List.concat_map
        (fun loaded -> List.map (qualify loaded) (field loaded.unit.implementation))
        !order
    in
    let rec aliases dependencies =
      List.concat_map
        (fun (import, child) ->
          (import, child)
          :: aliases
               (List.map
                  (fun (name, nested) ->
                    ({ import with alias = import.alias ^ "::" ^ name }, nested))
                  child.submodules))
        dependencies
    in
    let module_rules =
      List.map
        (fun loaded ->
          let rules =
            List.concat_map
              (fun (_, dependency) ->
                let direct =
                  List.filter_map
                    (fun (lemma : theorem) ->
                      if lemma.public_ && lemma.rewrite then
                        Some (qualify dependency lemma.theorem_name)
                      else None)
                    dependency.unit.implementation.theorems
                in
                direct
                @ List.map
                    (fun (name, child) ->
                      let origin, _ = descend child nowhere name in
                      qualify origin name)
                    dependency.reexports)
              (aliases loaded.dependencies)
          in
          (loaded.file, List.sort_uniq String.compare rules))
        !order
    in
    let visible =
      List.filter
        (fun (import, _) ->
          root.unit.constraint_ = None
          || List.mem_assoc import.alias root.submodules
          || List.exists (fun dep -> dep.alias = import.alias) root.unit.imports)
        root.dependencies
    in
    let linked =
      {
        assumptions = List.sort_uniq compare !assumptions;
        externals = names (fun p -> p.externals);
        models = names (fun p -> p.models);
        abstract_types = names (fun p -> p.abstract_types);
        protocols =
          List.concat_map (fun loaded -> loaded.unit.implementation.protocols) (List.rev !order);
        effect_declarations;
        sums;
        records;
        functions;
        theorems;
        module_origins = List.rev !origins;
        module_rules;
        module_exports = List.rev !exports;
        module_refinements = List.rev !refinements;
        module_interfaces = List.map (fun loaded -> loaded.metadata) (List.rev !order);
        module_aliases =
          List.concat_map
            (fun (import, dependency) ->
              List.map
                (fun (name, child) ->
                  let origin, _ = descend child import.at name in
                  (import.alias ^ "::" ^ name, qualify origin name))
                dependency.reexports
              @ List.map
                  (fun (name, target) ->
                    (import.alias ^ "::" ^ name, String.sub target 1 (String.length target - 1)))
                  dependency.shared_types
              @ List.map
                  (fun (signature : function_decl) ->
                    (import.alias ^ "::" ^ signature.name, qualify dependency signature.name))
                  dependency.unit.signatures
              @ List.filter_map
                  (fun (d : effect_decl) ->
                    if d.public_ then
                      Some (import.alias ^ "::" ^ d.effect_name, qualify dependency d.effect_name)
                    else None)
                  dependency.unit.implementation.effect_declarations
              @ List.filter_map
                  (fun (r : record_decl) ->
                    if r.public_ then
                      Some (import.alias ^ "::" ^ r.record_name, qualify dependency r.record_name)
                    else None)
                  dependency.unit.implementation.records
              @ List.concat_map
                  (fun (d : sum_decl) ->
                    if d.public_ then
                      List.map
                        (fun n -> (import.alias ^ "::" ^ n, qualify dependency n))
                        (d.sum_name :: (if d.opaque_ then [] else List.map fst d.variants))
                    else [])
                  dependency.unit.implementation.sums)
            (aliases visible);
        source_files = List.map (fun loaded -> (loaded.file, loaded.digest)) (List.rev !order);
        prelude_digest = Syntax.prelude_digest;
      }
    in
    List.iter
      (fun loaded -> List.iter (fun (_, items) -> check_signature linked items) loaded.interfaces)
      !order;
    linked

let load ~file = load_source ~file (read file)

let public_name program at name =
  if program.source_files = [] then name
  else
    match List.assoc_opt name program.module_aliases with
    | Some resolved -> resolved
    | None when String.contains name ':' -> error at "unknown or private module member %s" name
    | None
      when List.mem_assoc name program.module_origins
           && (not (List.mem name program.module_exports))
           && (not
                 (List.exists
                    (fun (d : effect_decl) -> d.effect_name = name && d.public_)
                    program.effect_declarations))
           && (not
                 (List.exists
                    (fun (r : record_decl) -> r.record_name = name && r.public_)
                    program.records))
           && not
                (List.exists
                   (fun (d : sum_decl) ->
                     d.public_
                     && (d.sum_name = name || ((not d.opaque_) && List.mem_assoc name d.variants)))
                   program.sums) ->
        error at "entry %s is private or absent from the module interface" name
    | None
      when List.exists
             (fun (d : sum_decl) ->
               ((not d.public_) && (d.sum_name = name || List.mem_assoc name d.variants))
               || (d.opaque_ && name <> d.sum_name && List.mem_assoc name d.variants))
             program.sums ->
        error at "entry %s is private or absent from the module interface" name
    | None -> name

let entry program name =
  let resolved = public_name program nowhere name in
  if List.mem resolved program.models then error nowhere "a model cannot be an entry";
  if program.source_files <> [] && not (List.mem resolved program.module_exports) then
    error nowhere "entry %s is private or absent from the module interface" name;
  resolved

let argument program value =
  expression
    {
      identity with
      lookup_name = public_name program;
      lookup_proof = (fun _ name -> name);
      record_type_count =
        (fun n ->
          List.find_map
            (fun (r : record_decl) ->
              if r.record_name = n then Some (List.length r.record_types) else None)
            program.records);
    }
    [] value
