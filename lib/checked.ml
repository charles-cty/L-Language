open Diagnostic

type dim = Known of Z.t | Symbol of int * string | Dynamic of int

type typ =
  | TypeParameter of int * string
  | Scalar of Syntax.scalar
  | Array of typ * dim list
  | Product of typ list
  | Record of string * typ list * dim list * (string * typ) list
  | Sum of string * typ list * (string * typ option) list
  | Function of typ list * typ * Effect_row.t
  | Ranked of int list * typ
  | Storage of typ * Storage.authority
  | Capability of capability
  | Bottom

and capability =
  | RegionScope
  | Declared of {
      family : string;
      arguments : typ list;
      operations : (string * typ * resumption) list;
    }

and resumption = Abort | Once of typ

type binding = { uid : int; name : string; typ : typ; mutable_ : bool }

let finite_arrow = function
  | Function (_, _, row) -> Effect_row.excludes Effect_row.div row
  | _ -> false

let total_arrow = function
  | Function (_, _, row) ->
      Effect_row.has_no_requests row
      && Effect_row.excludes Effect_row.div row
      && Effect_row.excludes Effect_row.trap row
  | _ -> false

(* The nominal family and ordered type arguments stay in the capability even
   when the operation types do not mention some arguments. *)
let capability_types = function
  | RegionScope -> []
  | Declared { arguments; operations; _ } ->
      arguments
      @ List.concat_map
          (function _, request, Abort -> [ request ] | _, request, Once t -> [ request; t ])
          operations

let map_capability f = function
  | RegionScope -> RegionScope
  | Declared { family; arguments; operations } ->
      let map_operation (name, request, protocol) =
        let protocol = match protocol with Abort -> Abort | Once t -> Once (f t) in
        (name, f request, protocol)
      in
      Declared
        { family; arguments = List.map f arguments; operations = List.map map_operation operations }

let effect_operations = function Capability (Declared { operations; _ }) -> operations | _ -> []

let effect_signature typ operation =
  List.find_map
    (fun (name, request, response) -> if name = operation then Some (request, response) else None)
    (effect_operations typ)

let abortive_effect typ =
  match effect_operations typ with
  | [] -> false
  | operations -> List.for_all (fun (_, _, response) -> response = Abort) operations

let resumable_effect typ =
  List.exists (fun (_, _, response) -> response <> Abort) (effect_operations typ)

type operation_ref = Host_operation of Host.operation | Scoped_operation of int
type function_id = { slot : int; spelling : string }

type term = { id : int; typ : typ; node : node; span : span }

and node =
  | Number of Z.t
  | StringLiteral of string
  | Boolean of bool
  | Variable of binding
  | Vector of term list
  | Tuple of term list
  | RecordLiteral of string * (string * term) list
  | Unary of Operator.unary * term
  | Binary of Operator.binary * term * term
  | Primitive of Operator.primitive * term list
  | Rank of int list * term * term list
  | Call of function_id * term list
  | ProofApply of string * term list
  | Index of term * term
  | Conditional of term * term * term
  | Lambda of binding list * term
  | Quantify of Operator.quantifier * binding * term * term
  | Old of term
  | Resume of binding * term
  | ResumeScope of binding * term
  | Perform of binding * operation_ref * term list
  | Handle of binding * term * binding * term * (string * binding option * term) list
  | Projection of term * int
  | Variant of string * term option
  | MatchSum of term * (string * binding option * term) list
  | Block of statement list

and statement = { operation : operation; span : span }

and operation =
  | Bind of binding * term
  | Set of binding * term
  | Return of term
  | Assert of term
  | Have of term * Syntax.proof_reference * (binding list * binding list * term list * term) option
  | HaveBlock of term * proof_block
  | Loop of term * term list * term option * statement list
  | Branch of term * statement list * statement list
  | Eval of term
  | Lend of binding * (term, binding) Storage.partition * statement list
  | Region of binding * term option * statement list
  | Unpack of binding * binding * term

and proof_block = {
  commands : Syntax.proof_command list;
  formulas : (Syntax.expr * term) list;
  applications : (Syntax.proof_reference * (binding list * binding list * term list * term)) list;
  bindings : binding list;
}

let at_span span (term : term) = { term with span }

type function_decl = {
  symbol : function_id;
  source : Syntax.function_decl;
  row : Effect_row.t;
  instances : binding list;
  parameters : binding list;
  dimensions : binding list;
  result : binding;
  witness : binding option;
  requires : term list;
  ensures : term list;
  operation_conditions : (((binding * string) * binding) * term) list;
  body : statement list;
}

type guard = { at : span; reason : string }

type call_obligation = {
  call_id : int;
  at : span;
  caller : function_id;
  callee : function_id;
  arguments : term list;
  context : term list;
}

type safety_obligation = {
  site : int;
  at : span;
  caller : function_id;
  reason : string;
  proposition : term;
  context : term list;
}

type proof_obligation = { at : span; caller : function_id; claim : term }

type record_invariant = {
  record : string;
  fields : binding list;
  dimensions : binding list;
  clauses : term list;
}

type 'a handler_contract = {
  private_state : binding option;
  handler_invariants : 'a list;
  answer_condition : (binding * 'a) option;
}

type operation_contract = {
  type_parameters : int list;
  state_parameter : binding option;
  request_condition : (binding * term) option;
  response_condition : (binding * binding * term) option;
  footprint : Syntax.operation_footprint;
}

type t = {
  callback_contracts : (span * function_id) list;
  functions : function_decl array;
  syntax : Syntax.program;
  handler_contracts : (int * term handler_contract) list;
  operation_contracts : ((string * string) * operation_contract) list;
  guards : guard list;
  calls : call_obligation list;
  obligations : safety_obligation list;
  call_types : (int * typ list) list;
  call_effects : (int * Effect_row.t) list;
  checked_closures : int list;
  call_substitutions : (int * ((int * typ) list * (int * dim) list)) list;
  call_instances : (int * binding list) list;
  proof_obligations : proof_obligation list;
  record_invariants : record_invariant list;
  record_paths : (string * (int list * int) list) list;
  constructions : (int * span) list;
  proof_applications : (int * (binding list * binding list * term list * term)) list;
}

let functions p = Array.to_list p.functions
let handler_contracts p = p.handler_contracts
let operation_contracts p = p.operation_contracts

let location_of_function source functions (at : Diagnostic.span) =
  let closest =
    Array.fold_left
      (fun previous fn ->
        let start = (source fn : Syntax.function_decl).span in
        if start.file <> at.file || start.start > at.start then previous
        else
          match previous with
          | Some prior when (source prior).span.start >= start.start -> previous
          | _ -> Some fn)
      None functions
  in
  Option.fold ~none:"" ~some:(fun fn -> " in " ^ (source fn).name) closest

let function_at p = location_of_function (fun f -> f.source) p.functions
let function_by_id p id = p.functions.(id.slot)
let syntax p = p.syntax
let guards p = p.guards
let calls p = p.calls
let callback_contracts p = p.callback_contracts

let reachable_functions ~entry ~symbol ~edges all =
  let root =
    match List.find_opt (fun fn -> (symbol fn).spelling = entry) all with
    | Some fn -> symbol fn
    | None -> Diagnostic.error Diagnostic.nowhere "unknown entry %s" entry
  in
  let visited = Hashtbl.create 16 in
  let rec visit symbol =
    if not (Hashtbl.mem visited symbol) then (
      Hashtbl.add visited symbol ();
      List.iter (fun (caller, callee) -> if caller = symbol then visit callee) edges)
  in
  visit root;
  List.filter (fun fn -> Hashtbl.mem visited (symbol fn)) all

let reachable p ~entry =
  reachable_functions ~entry
    ~symbol:(fun f -> f.symbol)
    ~edges:(List.map (fun (c : call_obligation) -> (c.caller, c.callee)) p.calls)
    (functions p)

let proofs p = p.proof_obligations
let record_invariants p = p.record_invariants
let record_paths p name = Option.value (List.assoc_opt name p.record_paths) ~default:[]
let constructions p = p.constructions
let obligations p = p.obligations
let call_types p term = List.assoc term.id p.call_types
let call_effects p site = List.assoc site p.call_effects
let checks_closure p site = List.mem site p.checked_closures
let has_checked_closures p = p.checked_closures <> []
let call_instances p term = List.assoc term.id p.call_instances
let proof_application p term = List.assoc term.id p.proof_applications

let scalar_name = function
  | Syntax.Bool -> "Bool"
  | Nat -> "Nat"
  | I64 -> "I64"
  | Integer -> "Integer"
  | Unit -> "()"
  | String -> "String"

(* Dimension binders need a witness that exists in every value of the type.
   A sum branch and a function signature cannot supply such a witness. *)
let rec dimension_path uid = function
  | Array (_, ds) ->
      List.find_mapi
        (fun axis -> function Symbol (id, _) when id = uid -> Some ([], axis) | _ -> None)
        ds
  | Product ts -> dimension_member uid ts
  | Record (_, _, dimensions, []) -> dimension_path uid (Array (Scalar Syntax.Unit, dimensions))
  | Record (_, _, _, fields) -> dimension_member uid (List.map snd fields)
  | _ -> None

and dimension_member uid ts =
  List.find_mapi
    (fun index typ ->
      Option.map (fun (path, axis) -> (index :: path, axis)) (dimension_path uid typ))
    ts

let rec map_dimensions f = function
  | Array (s, ds) -> Array (map_dimensions f s, List.map f ds)
  | Product ts -> Product (List.map (map_dimensions f) ts)
  | Record (name, args, ds, fields) ->
      Record
        ( name,
          List.map (map_dimensions f) args,
          List.map f ds,
          List.map (fun (n, t) -> (n, map_dimensions f t)) fields )
  | Sum (name, args, variants) ->
      Sum
        ( name,
          List.map (map_dimensions f) args,
          List.map (fun (n, t) -> (n, Option.map (map_dimensions f) t)) variants )
  | Capability c -> Capability (map_capability (map_dimensions f) c)
  | Function (ps, r, row) -> Function (List.map (map_dimensions f) ps, map_dimensions f r, row)
  | Ranked (rs, t) -> Ranked (rs, map_dimensions f t)
  | t -> t

let same_failure_type a b =
  let canonical = map_dimensions (function Dynamic _ -> Dynamic (-1) | d -> d) in
  canonical a = canonical b

let source_type at typ =
  let dimension = function
    | Known n -> Syntax.expr at (Syntax.Number n)
    | Symbol (_, name) -> Syntax.expr at (Syntax.Name name)
    | Dynamic _ -> error at "named record result needs stable dimension witnesses"
  in
  let rec reify = function
    | TypeParameter (_, name) -> Syntax.Named (name, [])
    | Scalar s -> Syntax.Scalar s
    | Array (s, ds) when List.for_all (function Dynamic _ -> false | _ -> true) ds ->
        Syntax.Array (reify s, List.map dimension ds)
    | Array (Scalar Syntax.Nat, [ _ ]) -> Syntax.Bytes
    | Array _ -> error at "aggregate result needs stable array dimension witnesses"
    | Record (name, args, ds, _) ->
        Syntax.Named
          ( name,
            List.map (fun t -> Syntax.TypeArgument (reify t)) args
            @ List.map (fun d -> Syntax.DimensionArgument (dimension d)) ds )
    | Sum ("Result", [ a; b ], _) -> Syntax.Result (reify a, reify b)
    | Sum (name, args, _) ->
        Syntax.Named (name, List.map (fun t -> Syntax.TypeArgument (reify t)) args)
    | Product ts -> Syntax.Product (List.map reify ts)
    | Function (ps, r, row) ->
        Syntax.Function
          ( List.map reify ps,
            reify r,
            {
              Syntax.labels = List.map snd (Effect_row.normalize row).labels;
              tail = Option.map (fun v -> v.Effect_row.name) (Effect_row.normalize row).tail;
            } )
    | Ranked (rs, t) ->
        Syntax.Ranked (reify t, List.map (fun n -> Syntax.expr at (Syntax.Number (Z.of_int n))) rs)
    | Storage (scalar, Interval (_, _)) -> Syntax.Borrowed ("MutSlice", reify scalar)
    | Storage (scalar, Owner) -> Syntax.Borrowed ("Buffer", reify scalar)
    | Bottom -> Syntax.Never
    | _ -> error at "result cannot be represented as a source value type"
  in
  reify typ

let rec type_name = function
  | TypeParameter (uid, name) -> Printf.sprintf "%s#%d" name uid
  | Scalar s -> scalar_name s
  | Array (s, dims) ->
      Printf.sprintf "Array[%s%s]" (type_name s)
        ( String.concat ","
            (List.map
               (function
                 | Known n -> Z.to_string n
                 | Symbol (_, s) -> s
                 | Dynamic n -> "?" ^ string_of_int n)
               dims)
        |> fun s -> if s = "" then "" else "," ^ s )
  | Product ts -> "(" ^ String.concat "," (List.map type_name ts) ^ ")"
  | Record (name, args, ds, _) ->
      let arguments =
        List.map type_name args
        @ List.map
            (function
              | Known n -> Z.to_string n | Symbol (_, n) -> n | Dynamic n -> "?" ^ string_of_int n)
            ds
      in
      if arguments = [] then name else name ^ "[" ^ String.concat "," arguments ^ "]"
  | Sum (name, args, _) ->
      if args = [] then name else name ^ "[" ^ String.concat "," (List.map type_name args) ^ "]"
  | Function (args, r, row) ->
      "fn("
      ^ String.concat ", " (List.map type_name args)
      ^ ") -> " ^ type_name r
      ^ if Effect_row.has_no_requests row then "" else " effects " ^ Effect_row.to_string row
  | Ranked (rs, t) ->
      "Ranked[" ^ type_name t ^ "," ^ String.concat "," (List.map string_of_int rs) ^ "]"
  | Storage (s, Interval (r, path)) ->
      Printf.sprintf "MutSlice[%d,%s,%s]" r (type_name s)
        (String.concat "/"
           (List.map
              (fun (split, left) -> Printf.sprintf "%d:%s" split (if left then "left" else "right"))
              path))
  | Capability (Declared { family; arguments; _ }) ->
      family
      ^ if arguments = [] then "" else "[" ^ String.concat "," (List.map type_name arguments) ^ "]"
  | Capability RegionScope -> "Region"
  | Bottom -> "!"
  | Storage (s, Owner) -> "Buffer[" ^ type_name s ^ "]"

let intrinsic label scalar =
  List.exists
    (fun (p : Syntax.protocol) -> p.capability_name = label && List.mem_assoc scalar p.primitives)
    Syntax.prelude.protocols

let numeric = intrinsic "FromInteger"
let element = function Scalar s | Array (Scalar s, _) -> Some s | _ -> None
let array_element = function Array (t, _) -> Some t | _ -> None
let dimensions_of = function Array (_, ds) -> ds | Scalar _ -> [] | _ -> []
let bool = Scalar Syntax.Bool
let unit = Scalar Syntax.Unit
let numeric_type ty = match element ty with Some s -> numeric s | None -> false
let same_type a b = a = b

type index_kind = Scalar_index | Coordinate of int | Index_array of dim list

(* A rank-zero index array selects one cell and keeps its empty shape.
   The Unit coordinate reads the cell of a rank-zero source. *)
let index_signature source indices =
  let scalar = function Scalar s -> numeric s | _ -> false in
  match (source, indices) with
  | Array (element, [ _ ]), Scalar s when numeric s -> Some (Scalar_index, element)
  | Array (element, [ _ ]), Array (Scalar s, ds) when numeric s ->
      Some (Index_array ds, Array (element, ds))
  | Array (element, ds), Product ts
    when List.length ds >= 2 && List.length ds = List.length ts && List.for_all scalar ts ->
      Some (Coordinate (List.length ds), element)
  | Array (element, []), Scalar Syntax.Unit -> Some (Coordinate 0, element)
  | _ -> None

let disjoint_resources (a : binding) (b : binding) =
  let address (b : binding) =
    match b.typ with Storage (_, right) -> Storage.address b.uid right | _ -> (b.uid, [])
  in
  Storage.disjoint (address a) (address b)

let rec map_type_parameters f = function
  | Storage (t, a) -> Storage (map_type_parameters f t, a)
  | TypeParameter (uid, name) -> f uid name
  | Array (t, ds) -> Array (map_type_parameters f t, ds)
  | Product ts -> Product (List.map (map_type_parameters f) ts)
  | Record (n, args, ds, fields) ->
      Record
        ( n,
          List.map (map_type_parameters f) args,
          ds,
          List.map (fun (n, t) -> (n, map_type_parameters f t)) fields )
  | Sum (n, args, variants) ->
      Sum
        ( n,
          List.map (map_type_parameters f) args,
          List.map (fun (n, t) -> (n, Option.map (map_type_parameters f) t)) variants )
  | Function (ps, r, row) ->
      Function (List.map (map_type_parameters f) ps, map_type_parameters f r, row)
  | Ranked (rs, t) -> Ranked (rs, map_type_parameters f t)
  | Capability c -> Capability (map_capability (map_type_parameters f) c)
  | t -> t

let rec map_effect_rows f = function
  | Function (ps, r, row) -> Function (List.map (map_effect_rows f) ps, map_effect_rows f r, f row)
  | Array (t, ds) -> Array (map_effect_rows f t, ds)
  | Product ts -> Product (List.map (map_effect_rows f) ts)
  | Ranked (rs, t) -> Ranked (rs, map_effect_rows f t)
  | Record (n, args, ds, fields) ->
      Record
        ( n,
          List.map (map_effect_rows f) args,
          ds,
          List.map (fun (n, t) -> (n, map_effect_rows f t)) fields )
  | Sum (n, args, variants) ->
      Sum
        ( n,
          List.map (map_effect_rows f) args,
          List.map (fun (n, t) -> (n, Option.map (map_effect_rows f) t)) variants )
  | Capability c -> Capability (map_capability (map_effect_rows f) c)
  | t -> t

let type_uses_instance uid typ =
  let found = ref false in
  ignore
    (map_effect_rows
       (fun row ->
         if Effect_row.contains uid row then found := true;
         row)
       typ);
  !found

let call_substitution p term =
  let types, dimensions = List.assoc term.id p.call_substitutions in
  fun typ ->
    let dimension = function
      | Symbol (uid, _) as dim -> Option.value (List.assoc_opt uid dimensions) ~default:dim
      | dim -> dim
    in
    map_dimensions dimension
      (map_type_parameters
         (fun uid name ->
           Option.value (List.assoc_opt uid types) ~default:(TypeParameter (uid, name)))
         typ)

let rec map_term_types transform (t : term) =
  let term = map_term_types transform in
  let binding (b : binding) = { b with typ = transform b.typ } in
  let node =
    match t.node with
    | Number _ | StringLiteral _ | Boolean _ -> t.node
    | Variable b -> Variable (binding b)
    | Vector xs -> Vector (List.map term xs)
    | Tuple xs -> Tuple (List.map term xs)
    | RecordLiteral (name, fields) ->
        RecordLiteral (name, List.map (fun (n, x) -> (n, term x)) fields)
    | Unary (op, x) -> Unary (op, term x)
    | Old x -> Old (term x)
    | Resume (b, x) -> Resume (binding b, term x)
    | ResumeScope (b, x) -> ResumeScope (binding b, term x)
    | Binary (op, a, b) -> Binary (op, term a, term b)
    | Primitive (name, args) -> Primitive (name, List.map term args)
    | Call (name, args) -> Call (name, List.map term args)
    | ProofApply (name, args) -> ProofApply (name, List.map term args)
    | Rank (ranks, f, args) -> Rank (ranks, term f, List.map term args)
    | Index (a, b) -> Index (term a, term b)
    | Conditional (c, a, b) -> Conditional (term c, term a, term b)
    | Lambda (ps, body) -> Lambda (List.map binding ps, term body)
    | Quantify (q, b, d, p) -> Quantify (q, binding b, term d, term p)
    | Perform (b, op, args) -> Perform (binding b, op, List.map term args)
    | Handle (b, x, r, ret, clauses) ->
        Handle
          ( binding b,
            term x,
            binding r,
            term ret,
            List.map (fun (op, b, x) -> (op, Option.map binding b, term x)) clauses )
    | Projection (x, i) -> Projection (term x, i)
    | Variant (name, payload) -> Variant (name, Option.map term payload)
    | MatchSum (x, arms) ->
        MatchSum
          (term x, List.map (fun (name, b, body) -> (name, Option.map binding b, term body)) arms)
    | Block body -> Block (map_block_types transform body)
  in
  { t with typ = transform t.typ; node }

and map_block_types transform statements =
  let term = map_term_types transform in
  let binding (b : binding) = { b with typ = transform b.typ } in
  let block = map_block_types transform in
  List.map
    (fun (s : statement) ->
      let operation =
        match s.operation with
        | Bind (b, x) -> Bind (binding b, term x)
        | Set (b, x) -> Set (binding b, term x)
        | Return x -> Return (term x)
        | Assert x -> Assert (term x)
        | Have (x, reference, application) ->
            Have
              ( term x,
                reference,
                Option.map
                  (fun (ps, ds, args, formula) ->
                    (List.map binding ps, List.map binding ds, List.map term args, term formula))
                  application )
        | HaveBlock (x, proof) ->
            HaveBlock
              ( term x,
                {
                  proof with
                  formulas = List.map (fun (source, value) -> (source, term value)) proof.formulas;
                  applications =
                    List.map
                      (fun (reference, (ps, ds, args, formula)) ->
                        ( reference,
                          ( List.map binding ps,
                            List.map binding ds,
                            List.map term args,
                            term formula ) ))
                      proof.applications;
                  bindings = List.map binding proof.bindings;
                } )
        | Eval x -> Eval (term x)
        | Unpack (a, b, x) -> Unpack (binding a, binding b, term x)
        | Branch (c, a, b) -> Branch (term c, block a, block b)
        | Loop (c, invs, measure, body) ->
            Loop (term c, List.map term invs, Option.map term measure, block body)
        | Lend (b, Storage.Split (cut, a, c), body) ->
            Lend (binding b, Storage.Split (term cut, binding a, binding c), block body)
        | Region (b, None, body) -> Region (binding b, None, block body)
        | Region (b, Some capacity, body) -> Region (binding b, Some (term capacity), block body)
        | Lend (parent, Storage.Whole view, body) ->
            Lend (binding parent, Storage.Whole (binding view), block body)
      in
      { s with operation })
    statements

let rec statement_terms statements =
  List.concat_map
    (fun s ->
      match s.operation with
      | Bind (_, x) | Set (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) | Have (x, _, _)
        ->
          [ x ]
      | HaveBlock (x, proof) -> x :: List.map snd proof.formulas
      | Branch (c, yes, no) -> c :: (statement_terms yes @ statement_terms no)
      | Loop (c, invs, measure, body) -> (c :: invs) @ Option.to_list measure @ statement_terms body
      | Lend (_, Storage.Split (cut, _, _), body) | Region (_, Some cut, body) ->
          cut :: statement_terms body
      | Region (_, None, body) | Lend (_, Storage.Whole _, body) -> statement_terms body)
    statements

let children t =
  match t.node with
  | Number _ | Boolean _ | StringLiteral _ | Variable _ -> []
  | Resume (_, x) | ResumeScope (_, x) | Unary (_, x) | Old x | Lambda (_, x) | Projection (x, _) ->
      [ x ]
  | Binary (_, a, b) | Index (a, b) | Quantify (_, _, a, b) -> [ a; b ]
  | Vector xs | Tuple xs | Primitive (_, xs) | Call (_, xs) | ProofApply (_, xs) | Perform (_, _, xs)
    ->
      xs
  | Rank (_, f, args) -> f :: args
  | RecordLiteral (_, fields) -> List.map snd fields
  | Variant (_, payload) -> Option.to_list payload
  | Handle (_, c, _, a, clauses) -> c :: a :: List.map (fun (_, _, b) -> b) clauses
  | Conditional (c, a, b) -> [ c; a; b ]
  | MatchSum (x, arms) -> x :: List.map (fun (_, _, body) -> body) arms
  | Block body -> statement_terms body

let rec block_writes statements =
  List.concat_map
    (fun s ->
      match s.operation with
      | Set (b, _) -> [ b ]
      | Branch (_, a, b) -> block_writes a @ block_writes b
      | Lend (b, Storage.Split (_, _, _), body) | Lend (b, Storage.Whole _, body) ->
          b :: block_writes body
      | Loop (_, _, _, body) | Region (_, None, body) | Region (_, Some _, body) ->
          block_writes body
      | _ -> [])
    statements

(* Escape-sensitive, conservative footprint. A parameter may occur only
   as the subject of a storage observation. In particular an empty effect
   row does not authorize forwarding to an arbitrary borrower. *)
let observes_storage (fn : function_decl) =
  let input (b : binding) =
    match b.typ with Storage _ -> List.exists (fun p -> p.uid = b.uid) fn.parameters | _ -> false
  in
  let rec safe t =
    match t.node with
    | Primitive (op, { node = Variable b; _ } :: args) when input b -> (
        match Container.find op with
        | Some { program = Storage.Return _; _ } -> List.for_all safe args
        | _ -> false)
    | Variable b -> not (input b)
    | Block body -> block body
    | _ -> List.for_all safe (children t)
  and block body =
    (not (List.exists input (block_writes body))) && List.for_all safe (statement_terms body)
  in
  fn.body <> []
  && Syntax.promises_safe_termination fn.source
  && fn.instances = [] && fn.source.effects = [] && fn.source.effect_tail = None
  && List.exists input fn.parameters && block fn.body

let rec logical_block = function
  | [] | [ { operation = Return _; _ } ] -> true
  | { operation = Bind (b, _); _ } :: rest -> (not b.mutable_) && logical_block rest
  | [ { operation = Branch (_, a, b); _ } ] -> logical_block a && logical_block b
  | _ -> false

let rec term_has_effects term =
  match term.node with
  | Primitive (`Apply, { typ = Function (parameters, _, row); _ } :: _)
    when (not (Effect_row.has_no_requests row))
         || List.exists (function Storage _ -> true | _ -> false) parameters ->
      true
  | Resume _ | ResumeScope _ | Perform _ | Handle _ | Call _
  | Primitive
      ( ( `Fill | `ViewAt | `ViewWrite | `TryAppend | `BufferReserve | `BufferTruncate
        | `BufferValues | `BufferLength | `BufferCapacity ),
        _ ) ->
      true
  | Block body when not (logical_block body) -> true
  | _ -> List.exists term_has_effects (children term)

let rec cannot_fall_through = function
  | [] -> false
  | { operation = Return _; _ } :: _ -> true
  | { operation = Eval x | Bind (_, x) | Set (_, x) | Assert x | Loop (x, _, _, _); _ } :: _
    when x.typ = Bottom ->
      true
  | { operation = Branch (c, a, b); _ } :: rest ->
      c.typ = Bottom || (cannot_fall_through a && cannot_fall_through b) || cannot_fall_through rest
  | { operation = Lend (_, Storage.Split (x, _, _), _) | Region (_, Some x, _); _ } :: _
    when x.typ = Bottom ->
      true
  | {
      operation =
        ( Region (_, None, body)
        | Lend (_, Storage.Split (_, _, _), body)
        | Region (_, Some _, body)
        | Lend (_, Storage.Whole _, body) );
      _;
    }
    :: rest ->
      cannot_fall_through body || cannot_fall_through rest
  | _ :: rest -> cannot_fall_through rest

let check_affine continuation body =
  let add at a b =
    if a + b > 1 then error at "affine continuation may be resumed at most once";
    a + b
  in
  let rec count t =
    let sequence xs = List.fold_left (fun n t -> add t.span n (count t)) 0 xs in
    match t.node with
    | Resume (k, x) -> add t.span (count x) (if k.uid = continuation.uid then 1 else 0)
    | Conditional (c, a, b) -> add t.span (count c) (max (count a) (count b))
    | MatchSum (x, arms) ->
        add t.span (count x) (List.fold_left (fun n (_, _, b) -> max n (count b)) 0 arms)
    | (Lambda (_, b) | Quantify (_, _, _, b)) when count b <> 0 ->
        error t.span "affine continuation cannot escape or be consumed in a repeated computation"
    | Handle (_, body, _, returned, clauses) ->
        List.iter
          (fun (_, _, c) ->
            if count c <> 0 then
              error c.span "an outer continuation cannot be captured by a repeated handler clause")
          clauses;
        add t.span (count body) (count returned)
    | Block body ->
        let fall, exits = block body in
        max (Option.value fall ~default:0) exits
    | _ -> sequence (children t)
  and block = function
    | [] -> (Some 0, 0)
    | s :: rest -> (
        let prepend n (fall, exits) = (Option.map (add s.span n) fall, add s.span n exits) in
        let fall, exits =
          match s.operation with
          | Return t -> (None, count t)
          | Branch (c, a, b) ->
              let fa, ea = block a and fb, eb = block b in
              let fall =
                match (fa, fb) with None, x | x, None -> x | Some a, Some b -> Some (max a b)
              in
              prepend (count c) (fall, max ea eb)
          | Loop (c, _, _, body) ->
              let fall, exits = block body in
              if count c <> 0 || Option.value fall ~default:0 <> 0 then
                error s.span "affine continuation cannot be consumed on a repeated loop path";
              (Some 0, exits)
          | Region (_, None, body) | Lend (_, Storage.Whole _, body) -> block body
          | Region (_, Some c, body) | Lend (_, Storage.Split (c, _, _), body) ->
              prepend (count c) (block body)
          | _ ->
              let uses =
                List.fold_left (fun n t -> add t.span n (count t)) 0 (statement_terms [ s ])
              in
              if cannot_fall_through [ s ] then (None, uses) else (Some uses, 0)
        in
        match fall with
        | None -> (None, exits)
        | Some n ->
            let fall, more = block rest in
            (Option.map (add s.span n) fall, max exits (add s.span n more)))
  in
  ignore (count body)

exception Need_library of Syntax.function_decl

let elaborate ~interface_only (syntax : Syntax.program) =
  let next = ref 0 in
  let fresh () =
    let id = !next in
    incr next;
    id
  in
  (* A dimension the declaration does not bind becomes a fresh dynamic
     dimension, reused consistently for the same symbol. *)
  let resolve_dimensions env substitutions typ =
    let unknowns = Hashtbl.create 4 in
    map_dimensions
      (function
        | Symbol (uid, _) when not (List.exists (fun (_, (b : binding)) -> b.uid = uid) env) -> (
            match List.assoc_opt uid !substitutions with
            | Some d -> d
            | None -> (
                match Hashtbl.find_opt unknowns uid with
                | Some d -> d
                | None ->
                    let d = Dynamic (fresh ()) in
                    Hashtbl.add unknowns uid d;
                    d))
        | d -> d)
      typ
  in
  let immutable_values = Hashtbl.create 32 in
  let total_callbacks = ref [] in
  let callback_contracts = ref [] in
  let storage_specs = ref [] in
  let guards = ref [] and calls = ref [] in
  let typed_calls = ref [] in
  let call_effects = ref [] in
  let checked_closures = ref [] in
  let handler_contracts = ref [] in
  let call_substitutions = ref [] in
  let theorem_calls = ref [] in
  let instance_calls = ref [] in
  let resource_calls = ref [] in
  let resource_closures = ref [] in
  let handler_clauses = Hashtbl.create 16 in
  let row_environments = Hashtbl.create 16 in
  let function_rows = Hashtbl.create 16 in
  let active_rows = ref [] in
  let effect_escape_checks = ref [] in
  let effect_sink = ref None in
  let handled_effects = ref [] in
  let continuations = Hashtbl.create 16 in
  let obligations = ref [] and frozen = Hashtbl.create 16 in
  let resumptions = ref [] in
  let proof_obligations = ref [] in
  let constructions = ref [] in
  let specification = ref false in
  let entry_condition = ref false in
  let public_specification = ref false in
  let specification_binders = ref [] in
  let operation_entry = ref None in
  let in_specification ?(public = false) action =
    let previous = !specification in
    let previous_public = !public_specification in
    specification := true;
    public_specification := public;
    Fun.protect
      ~finally:(fun () ->
        specification := previous;
        public_specification := previous_public)
      action
  in
  let guard ?(fault = true) at reason =
    if not !specification then (
      guards := { at; reason } :: !guards;
      if fault then
        Option.iter
          (fun effects -> effects := Effect_row.make [ Effect_row.trap ] :: !effects)
          !effect_sink)
  in
  let bind ?(mutable_ = false) name typ : binding = { uid = fresh (); name; typ; mutable_ } in
  let term span typ node = { id = fresh (); typ; node; span } in
  let require at condition message = if not condition then error at "%s" message in
  let rec contains_permission = function
    | Storage _ | Capability _ -> true
    | Product ts -> List.exists contains_permission ts
    | Record (_, args, _, members) ->
        List.exists contains_permission args
        || List.exists (fun (_, t) -> contains_permission t) members
    | Sum (_, args, variants) ->
        List.exists contains_permission args
        || List.exists (fun (_, t) -> List.exists contains_permission (Option.to_list t)) variants
    | Array (t, _) -> contains_permission t
    | Ranked (_, t) -> contains_permission t
    | _ -> false
  in
  let unique at names =
    let seen = Hashtbl.create 16 in
    List.iter
      (fun name ->
        if Hashtbl.mem seen name then error at "duplicate binding %s" name;
        Hashtbl.add seen name ())
      names
  in
  unique nowhere (List.map (fun (f : Syntax.function_decl) -> f.name) syntax.functions);
  unique nowhere (List.map (fun (r : Syntax.record_decl) -> r.record_name) syntax.records);
  unique nowhere
    (List.map (fun (f : Syntax.function_decl) -> f.name) syntax.functions
    @ List.map (fun (r : Syntax.record_decl) -> r.record_name) syntax.records
    @ List.map (fun (d : Syntax.sum_decl) -> d.sum_name) syntax.sums
    @ List.map (fun (d : Syntax.effect_decl) -> d.effect_name) syntax.effect_declarations);
  unique nowhere
    (List.concat_map (fun (d : Syntax.sum_decl) -> List.map fst d.variants) syntax.sums);
  List.iter
    (fun (d : Syntax.sum_decl) ->
      List.iter
        (fun (n, _) ->
          require d.at
            (n = d.sum_name
            || not
                 (List.exists (fun (f : Syntax.function_decl) -> f.name = n) syntax.functions
                 || List.exists (fun (r : Syntax.record_decl) -> r.record_name = n) syntax.records
                 || List.exists (fun (s : Syntax.sum_decl) -> s.sum_name = n) syntax.sums))
            "constructor conflicts with another declaration")
        d.variants)
    syntax.sums;
  let expanding = ref [] in
  let lookup at (env : (string * binding) list) name : binding =
    match List.assoc_opt name env with
    | Some binding ->
        if Hashtbl.mem frozen binding.uid then
          error at "parent permission %s is suspended by a borrow" name;
        binding
    | None -> error at "unbound name %s" name
  in
  let with_expansion at name action =
    require at
      (not (List.mem name !expanding))
      "recursive value storage needs an explicit indirection";
    expanding := name :: !expanding;
    Fun.protect ~finally:(fun () -> expanding := List.tl !expanding) action
  in
  let lower_bounds = Hashtbl.create 16 in
  let translate_row env at (row : Syntax.effect_row) =
    let labels =
      List.map
        (fun name ->
          match Effect_row.intrinsic_name name with
          | Some label -> label
          | None ->
              if (not (List.mem_assoc name env)) && Option.is_some (Host.instance name) then
                let uid, name, _ = Option.get (Host.instance name) in
                (uid, name)
              else
                let b = lookup at env name in
                require at
                  (match b.typ with Capability _ -> true | _ -> false)
                  "effect row must name an effect instance";
                (b.uid, b.name))
        row.labels
    in
    let tail =
      match row.tail with
      | None -> None
      | Some name -> (
          match List.assoc_opt name !active_rows with
          | Some row -> row.Effect_row.tail
          | None -> error at "unbound effect-row parameter %s" name)
    in
    let row = Effect_row.make ?tail labels in
    match tail with
    | Some v ->
        Effect_row.union row
          (Option.value ~default:Effect_row.empty (Hashtbl.find_opt lower_bounds v.id))
    | None -> row
  in
  let row_check at action =
    try action () with Effect_row.Mismatch message -> error at "%s" message
  in
  let unify_rows ?(widen = false) at expected actual =
    try Effect_row.unify ~allow_static_widening:widen actual expected
    with Effect_row.Mismatch message ->
      error at "%s (expected effects %s, found %s)" message (Effect_row.to_string expected)
        (Effect_row.to_string actual)
  in
  let use_row at caller row =
    (* Only a computation being executed needs its minimal effect here. A
       returned arrow may still share an unsolved tail with its consumer. *)
    Effect_row.close row;
    let actual =
      List.fold_left
        (fun row uid -> Effect_row.remove uid row)
        (Effect_row.normalize row) !handled_effects
    in
    match !effect_sink with
    | Some sink when not !specification -> sink := actual :: !sink
    | _ ->
        let allowed =
          if !specification then Effect_row.empty else Hashtbl.find function_rows caller
        in
        row_check at (fun () ->
            Effect_row.check_allowed (Effect_row.requests actual) (Effect_row.requests allowed))
  in
  let borrowed_type at root family scalar =
    require at
      (match scalar with
      | Scalar s -> numeric s || s = Syntax.Bool
      | TypeParameter _ -> true
      | _ -> false)
      "borrowed resources support numeric and Bool elements";
    if family = "MutSlice" then Storage (scalar, Interval (root, [])) else Storage (scalar, Owner)
  in
  let rec translate_type ?(parameters = []) ?(dimensions = []) env at source =
    let recurse = translate_type ~parameters ~dimensions env at in
    match source with
    | Syntax.Borrowed _ ->
        error at "borrowed types are permitted only as direct function parameters"
    | Syntax.Named (name, []) when List.mem_assoc name parameters -> List.assoc name parameters
    | Syntax.Named (name, _) when List.mem_assoc name parameters ->
        error at "type parameter %s has kind Type and cannot be applied" name
    | Syntax.Named (name, arguments) -> (
        match
          List.find_opt (fun (r : Syntax.record_decl) -> r.record_name = name) syntax.records
        with
        | Some declaration ->
            let type_count = List.length declaration.record_types in
            Kind.data at type_count (List.length declaration.record_dimensions) arguments;
            let type_arguments = List.filteri (fun i _ -> i < type_count) arguments in
            let actual_types =
              List.map
                (function
                  | Syntax.TypeArgument t -> recurse t
                  | _ -> error at "record type parameter needs a type argument")
                type_arguments
            in
            let actuals =
              List.map
                (fun arg ->
                  translate_dimension dimensions env at (Syntax.dimension_expression at arg))
                (List.filteri (fun i _ -> i >= type_count) arguments)
            in
            with_expansion at name (fun () ->
                let dimensions = List.combine declaration.record_dimensions actuals in
                let parameters = List.combine declaration.record_types actual_types in
                Record
                  ( name,
                    actual_types,
                    actuals,
                    List.map
                      (fun (n, t) -> (n, translate_type ~parameters ~dimensions env at t))
                      declaration.fields ))
        | None ->
            let declaration =
              match
                List.find_opt
                  (fun (d : Syntax.sum_decl) -> d.sum_name = name)
                  (syntax.sums @ Syntax.standard_sums ())
              with
              | Some d -> d
              | None -> error at "unknown named type %s" name
            in
            require at
              (not (List.mem name !expanding))
              "recursive value storage needs an explicit indirection";
            Kind.data at (List.length declaration.type_parameters) 0 arguments;
            let actuals =
              List.map
                (function
                  | Syntax.TypeArgument t -> recurse t | _ -> error at "sum argument must be a type")
                arguments
            in
            with_expansion at name (fun () ->
                let parameters = List.combine declaration.type_parameters actuals in
                Sum
                  ( name,
                    actuals,
                    List.map
                      (fun (n, t) -> (n, Option.map (translate_type ~parameters env at) t))
                      declaration.variants )))
    | Syntax.Scalar s -> Scalar s
    | Syntax.Never -> Bottom
    | Syntax.Product ts -> Product (List.map recurse ts)
    | Syntax.Result (a, b) ->
        recurse (Syntax.Named ("Result", [ Syntax.TypeArgument a; Syntax.TypeArgument b ]))
    | Syntax.Bytes -> Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])
    | Syntax.Function (ps, r, row) ->
        let parameter = function
          | Syntax.Borrowed (family, scalar) -> borrowed_type at (fresh ()) family (recurse scalar)
          | typ -> recurse typ
        in
        Function (List.map parameter ps, recurse r, translate_row env at row)
    | Syntax.Ranked (callback, ranks) ->
        let ranks =
          List.map
            (fun (r : Syntax.expr) ->
              match r.node with
              | Syntax.Number n when Z.sign n >= 0 && Z.fits_int n -> Z.to_int n
              | _ -> error r.span "cell ranks must be nonnegative integer constants")
            ranks
        in
        let callback = recurse callback in
        (match callback with
        | Function (ps, _, _) when ranks <> [] && List.length ps = List.length ranks ->
            List.iter2
              (fun rank typ ->
                require at
                  (if rank = 0 then true
                   else match typ with Array (_, ds) -> List.length ds = rank | _ -> false)
                  "ranked interface must specify each callback cell rank")
              ranks ps
        | _ -> error at "Ranked needs a callback arrow and one rank per parameter");
        Ranked (ranks, callback)
    | Syntax.Array (s, ds) -> Array (recurse s, List.map (translate_dimension dimensions env at) ds)
  and translate_dimension dimensions env at (e : Syntax.expr) =
    match e.node with
    | Syntax.Number n when Z.sign n >= 0 -> Known n
    | Syntax.Name name when List.mem_assoc name dimensions -> List.assoc name dimensions
    | Syntax.Name name ->
        let b = lookup e.span env name in
        require at (b.typ = Scalar Syntax.Nat && not b.mutable_) "shape index must be a stable Nat";
        Symbol (b.uid, name)
    | _ ->
        error e.span "shape expressions currently require a constant or a Nat dimension parameter"
  in
  let effect_type env parameters at kind arguments =
    require at
      (List.for_all (fun argument -> not (contains_permission argument)) arguments)
      "effect type arguments cannot contain resource permissions";
    let declaration =
      match
        List.find_opt
          (fun (d : Syntax.effect_decl) -> d.effect_name = kind)
          (Syntax.standard_effects () @ syntax.effect_declarations)
      with
      | Some d -> d
      | None -> error at "unknown effect family %s" kind
    in
    Kind.apply at
      { inputs = Kind.types (List.length declaration.parameters); output = Effect }
      (Kind.types (List.length arguments))
      Effect;
    let parameters = List.combine declaration.parameters arguments @ parameters in
    let operations =
      List.map
        (fun (op : Syntax.effect_operation) ->
          (match (op.footprint, op.request) with
          | Syntax.Request_storage, Syntax.Borrowed _ -> ()
          | Syntax.Request_storage, _ -> error at "modifies {request} needs a borrowed request"
          | _ -> ());
          let request =
            match op.request with
            | Syntax.Borrowed (family, scalar) ->
                require at (Option.is_some op.response)
                  "a borrowed request requires a resumable operation";
                borrowed_type at (fresh ()) family (translate_type ~parameters env at scalar)
            | source -> translate_type ~parameters env at source
          in
          let response = Option.map (translate_type ~parameters env at) op.response in
          require at
            (List.for_all (fun t -> not (contains_permission t)) (Option.to_list response))
            "effect types cannot contain resource permissions";
          (op.operation, request, match response with None -> Abort | Some t -> Once t))
        declaration.operations
    in
    Capability (Declared { family = kind; arguments; operations })
  in
  List.iter
    (fun (d : Syntax.effect_decl) ->
      unique d.at (List.map (fun (op : Syntax.effect_operation) -> op.operation) d.operations);
      unique d.at d.parameters;
      let base = List.hd (List.rev (String.split_on_char ':' d.effect_name)) in
      require d.at
        (Effect_row.intrinsic_name base = None)
        "a built-in effect label cannot be redeclared as an effect family";
      require d.at
        (not
           (List.mem base
              [ "Array"; "Ranked"; "Result"; "Bool"; "Nat"; "I64"; "Integer"; "String"; "Bytes" ]))
        "built-in type cannot be redeclared as an effect";
      require d.at
        (not
           (List.exists
              (fun parameter ->
                List.mem parameter
                  [
                    "Array"; "Ranked"; "Result"; "Bool"; "Nat"; "I64"; "Integer"; "String"; "Bytes";
                  ])
              d.parameters))
        "effect type parameter cannot shadow a built-in type";
      ignore (effect_type [] [] d.at d.effect_name (List.map (fun _ -> unit) d.parameters)))
    syntax.effect_declarations;
  let record_paths = ref [] in
  List.iter
    (fun (r : Syntax.record_decl) ->
      unique r.at (r.record_types @ r.record_dimensions);
      require r.at
        (List.for_all
           (fun n ->
             not
               (List.mem n
                  [
                    "Array"; "Ranked"; "Result"; "Bool"; "Nat"; "I64"; "Integer"; "String"; "Bytes";
                  ]))
           r.record_types)
        "record type parameter cannot shadow a built-in type";
      unique r.at (List.map fst r.fields);
      if r.invariants <> [] then (
        require r.at (r.opaque_ || not r.public_)
          "record invariants require a hidden representation";
        unique r.at (r.record_dimensions @ List.map fst r.fields));
      require r.at
        (not
           (List.mem
              (List.hd (List.rev (String.split_on_char ':' r.record_name)))
              [ "Array"; "Ranked"; "Result"; "Bool"; "Nat"; "I64"; "Integer"; "String"; "Bytes" ]))
        "built-in type cannot be redeclared";
      let dimensions = List.map (fun name -> bind name (Scalar Syntax.Nat)) r.record_dimensions in
      let env = List.map (fun (b : binding) -> (b.name, b)) dimensions in
      let typ =
        translate_type env r.at
          (Syntax.Named
             ( r.record_name,
               List.map (fun _ -> Syntax.TypeArgument (Syntax.Scalar Syntax.Unit)) r.record_types
               @ List.map
                   (fun (b : binding) ->
                     Syntax.DimensionArgument (Syntax.expr r.at (Syntax.Name b.name)))
                   dimensions ))
      in
      if not (List.mem r.record_name syntax.abstract_types) then
        let paths =
          List.map
            (fun (binding : binding) ->
              match dimension_path binding.uid typ with
              | Some path when r.fields <> [] -> path
              | _ -> error r.at "record dimension needs a stored array witness")
            dimensions
        in
        if r.opaque_ && paths <> [] then record_paths := (r.record_name, paths) :: !record_paths)
    syntax.records;
  List.iter
    (fun (d : Syntax.sum_decl) ->
      unique d.at d.type_parameters;
      unique d.at (List.map fst d.variants);
      let base name = List.hd (List.rev (String.split_on_char ':' name)) in
      let builtins =
        [ "Array"; "Ranked"; "Result"; "Bool"; "I64"; "Nat"; "Integer"; "String"; "Bytes" ]
      in
      require d.at (not (List.mem (base d.sum_name) builtins)) "built-in type cannot be redeclared";
      require d.at
        (List.for_all (fun n -> not (List.mem n builtins)) d.type_parameters)
        "type parameter cannot shadow a built-in type";
      require d.at
        (List.for_all (fun (n, _) -> not (List.mem (base n) [ "Ok"; "Err" ])) d.variants)
        "built-in Result constructors cannot be redeclared";
      ignore
        (translate_type [] d.at
           (Syntax.Named
              ( d.sum_name,
                List.map
                  (fun _ -> Syntax.TypeArgument (Syntax.Scalar Syntax.Unit))
                  d.type_parameters ))))
    syntax.sums;
  let find_variant name =
    List.find_map
      (fun (d : Syntax.sum_decl) -> if List.mem_assoc name d.variants then Some d else None)
      (syntax.sums
      @
      if List.exists (fun (f : Syntax.function_decl) -> f.name = name) syntax.functions then []
      else Syntax.standard_sums ())
  in
  let type_environments = Hashtbl.create 16 in
  let defaults = Hashtbl.create 8 in
  let host_binding at (uid, name, family) =
    { uid; name; typ = effect_type [] [] at family []; mutable_ = false }
  in
  let resolve_default (env : (string * binding) list) at ((_, name, family) as host) =
    match List.assoc_opt name env with
    | Some ({ typ = Capability (Declared d); _ } as b) when d.family = family -> b
    | _ -> host_binding at host
  in
  let effect_environments = Hashtbl.create 16 in
  let record_resumptions at caller instances =
    if Hashtbl.length frozen <> 0 then
      let suspended = Hashtbl.fold (fun uid () ids -> uid :: ids) frozen [] in
      let parameters = Hashtbl.find effect_environments caller in
      List.iter
        (fun (instance : binding) ->
          if not (List.exists (fun (b : binding) -> b.uid = instance.uid) parameters) then
            resumptions := (at, suspended, instance) :: !resumptions)
        instances
  in
  let parameter ~parameters env at name source =
    match source with
    | Syntax.Borrowed (family, element) ->
        let b = bind name unit in
        { b with typ = borrowed_type at b.uid family (translate_type ~parameters env at element) }
    | _ -> bind name (translate_type ~parameters env at source)
  in
  let protocols = Syntax.prelude.protocols @ syntax.protocols in
  unique nowhere (List.map (fun p -> p.Syntax.capability_name) protocols);
  let protocol at name =
    match List.find_opt (fun p -> p.Syntax.capability_name = name) protocols with
    | Some p -> p
    | None -> error at "unknown capability %s" name
  in
  let method_type (p : Syntax.protocol) target (m : Syntax.function_decl) =
    let translate = translate_type ~parameters:[ (p.parameter, target) ] [] m.span in
    Function
      ( List.map (fun (_, ty) -> translate ty) m.parameters,
        translate m.result_type,
        Effect_row.unknown )
  in
  List.iter
    (fun (p : Syntax.protocol) ->
      unique nowhere (List.map (fun (m : Syntax.function_decl) -> m.name) p.methods);
      require nowhere (p.methods <> []) "empty capability signature";
      List.iter
        (fun (m : Syntax.function_decl) ->
          require m.span
            (m.instances = [] && m.type_parameters = [] && m.dimensions = []
           && m.row_parameters = [] && m.effects = [] && m.effect_tail = None && m.bounds = []
           && m.requires = [] && m.ensures = [] && m.operation_conditions = [] && m.witness = None)
            "dictionary methods require pure first-order signatures without contracts";
          ignore (method_type p (TypeParameter (-1, p.parameter)) m))
        p.methods)
    protocols;
  let type_bounds = Hashtbl.create 16 and effect_bounds = Hashtbl.create 16 in
  let dictionary_slots = Hashtbl.create 16 and providers = ref [] in
  let automatic = Hashtbl.create 16 in
  let interfaces =
    List.map
      (fun (source : Syntax.function_decl) ->
        let rows = List.map (fun n -> (n, Effect_row.fresh ~rigid:true n)) source.row_parameters in
        Hashtbl.add row_environments source.name rows;
        List.iter
          (fun (name, _) ->
            require source.span
              (Effect_row.intrinsic_name name = None)
              "an instance parameter cannot use a built-in effect name")
          source.instances;
        active_rows := rows;
        List.iter
          (fun effect ->
            require source.span
              (Option.is_some (Host.instance effect)
              || List.mem_assoc effect source.instances
              || Option.is_some (Effect_row.intrinsic_name effect))
              "effect row must name an instance parameter or a built-in effect")
          source.effects;
        unique source.span
          (source.type_parameters @ source.row_parameters @ source.dimensions
         @ List.map fst source.instances @ List.map fst source.parameters @ [ source.result ]
         @ Option.to_list source.witness);
        let dimensions = List.map (fun name -> bind name (Scalar Syntax.Nat)) source.dimensions in
        let type_parameters =
          List.map
            (fun name ->
              require source.span
                (not
                   (List.mem name
                      [
                        "Array";
                        "Ranked";
                        "Result";
                        "Bool";
                        "Nat";
                        "I64";
                        "Integer";
                        "String";
                        "Bytes";
                      ]))
                "type parameter cannot shadow a built-in type";
              (name, TypeParameter (fresh (), name)))
            source.type_parameters
        in
        Hashtbl.add type_environments source.name type_parameters;
        let env = List.map (fun b -> (b.name, b)) dimensions in
        let instances =
          List.map
            (fun (name, ty) ->
              match ty with
              | Syntax.Named (kind, arguments) ->
                  let arguments =
                    List.map
                      (function
                        | Syntax.TypeArgument argument ->
                            translate_type ~parameters:type_parameters env source.span argument
                        | Syntax.DimensionArgument _ ->
                            error source.span "effect parameter needs a type argument")
                      arguments
                  in
                  bind name (effect_type env type_parameters source.span kind arguments)
              | _ -> error source.span "instance parameter requires a declared effect family")
            source.instances
        in
        let slots = ref [] and extra = ref [] in
        let env_with_instances = List.map (fun b -> (b.name, b)) instances @ env in
        List.iter
          (fun (bound : Syntax.bound) ->
            let label, args =
              match bound.label with
              | Syntax.Named (name, args) -> (name, args)
              | _ -> error source.span "a constraint requires a capability or effect label"
            in
            let subject = bound.subject in
            let label_kind =
              if List.exists (fun p -> p.Syntax.capability_name = label) protocols then
                Kind.Constraint
              else Effect
            in
            let subject_kind =
              if List.mem_assoc subject type_parameters then Kind.Row Constraint else Row Effect
            in
            Kind.row source.span subject_kind label_kind;
            let add table id value =
              let previous = Option.value ~default:[] (Hashtbl.find_opt table id) in
              require source.span
                (not (List.mem_assoc value previous))
                "duplicate or contradictory row constraint";
              Hashtbl.replace table id ((value, bound.lacks) :: previous)
            in
            match (List.assoc_opt subject type_parameters, List.assoc_opt subject rows) with
            | Some (TypeParameter (id, _) as t), _ ->
                Kind.apply source.span
                  { inputs = [ Type ]; output = Constraint }
                  (Kind.types (1 + List.length args))
                  Constraint;
                let p = protocol source.span label in
                add type_bounds id label;
                if not bound.lacks then
                  List.iter
                    (fun (m : Syntax.function_decl) ->
                      let b =
                        bind (Evidence.method_slot subject label m.name) (method_type p t m)
                      in
                      slots := (b, t, label, m.name) :: !slots)
                    p.methods
            | _, Some row -> (
                let id = (Option.get row.Effect_row.tail).id in
                match Effect_row.intrinsic_name label with
                | Some static ->
                    require source.span
                      (bound.lacks && args = [])
                      "a built-in effect constraint must exclude a bare label";
                    require source.span
                      (not (List.mem static (Option.get row.tail).absent))
                      "duplicate row constraint";
                    Effect_row.assume_absent static row
                | None -> (
                    match List.assoc_opt label env_with_instances with
                    | Some { typ = Capability _; uid; _ } when args = [] ->
                        add effect_bounds id (`Instance uid)
                    | _ ->
                        let arguments =
                          List.map
                            (function
                              | Syntax.TypeArgument t ->
                                  translate_type ~parameters:type_parameters env source.span t
                              | _ -> error source.span "expected effect type argument")
                            args
                        in
                        let typ = effect_type env type_parameters source.span label arguments in
                        add effect_bounds id (`Family typ);
                        if not bound.lacks then (
                          let b = bind ("$effect$" ^ subject ^ "$" ^ label) typ in
                          Hashtbl.add automatic b.uid (subject, label);
                          extra := b :: !extra)))
            | _ -> error source.span "unknown constraint subject %s" subject)
          source.bounds;
        Hashtbl.add dictionary_slots source.name (List.rev !slots);
        (* Allocate implicit host evidence from the public header alone.
           Latent arrows in nested types participate in the same ABI. *)
        let implicit =
          List.filter
            (fun (uid, n, _) ->
              (not (List.mem_assoc n source.instances))
              && (List.mem n source.effects
                 || List.exists
                      (fun ty ->
                        let rec mentions = function
                          | Syntax.Function (ps, r, row) ->
                              List.mem n row.labels || mentions r || List.exists mentions ps
                          | Product ts -> List.exists mentions ts
                          | Result (a, b) -> mentions a || mentions b
                          | Array (t, _) | Ranked (t, _) | Borrowed (_, t) -> mentions t
                          | Named (_, args) ->
                              List.exists
                                (function Syntax.TypeArgument t -> mentions t | _ -> false)
                                args
                          | _ -> false
                        in
                        mentions ty
                        ||
                        match ty with
                        | Named _ ->
                            type_uses_instance uid
                              (translate_type ~parameters:type_parameters env_with_instances
                                 source.span ty)
                        | _ -> false)
                      (source.result_type :: List.map snd source.parameters)))
            Host.instances
        in
        let instances =
          instances @ List.rev !extra
          @ List.map
              (fun host ->
                let b = { (host_binding source.span host) with uid = fresh () } in
                Hashtbl.add defaults b.uid ();
                b)
              implicit
        in
        List.iter
          (fun (r, (row : Effect_row.t)) ->
            let id = (Option.get row.tail).id in
            let required = Option.value ~default:[] (Hashtbl.find_opt effect_bounds id) in
            let labels =
              List.filter_map
                (fun (b : binding) ->
                  if
                    List.assoc_opt (`Instance b.uid) required = Some false
                    ||
                    match Hashtbl.find_opt automatic b.uid with Some (s, _) -> s = r | _ -> false
                  then (
                    require source.span
                      (List.assoc_opt (`Family b.typ) required <> Some true)
                      "contradictory instance and family constraints";
                    Some (b.uid, b.name))
                  else None)
                instances
            in
            Hashtbl.add lower_bounds id (Effect_row.make labels))
          rows;
        Hashtbl.add effect_environments source.name instances;
        let env = List.map (fun b -> (b.name, b)) instances @ env in
        let row =
          if source.effects_explicit then
            translate_row env source.span
              { Syntax.labels = source.effects; tail = source.effect_tail }
          else Effect_row.unknown
        in
        Hashtbl.add function_rows source.name row;
        let parameters =
          List.map
            (fun (name, ty) -> parameter ~parameters:type_parameters env source.span name ty)
            source.parameters
        in
        List.iter
          (fun (b : binding) ->
            require source.span
              (List.exists
                 (fun (p : binding) -> Option.is_some (dimension_path b.uid p.typ))
                 parameters)
              "function dimension needs a stored array witness in its parameters")
          dimensions;
        let witness = Option.map (fun name -> bind name (Scalar Syntax.Nat)) source.witness in
        let result_env = env @ List.map (fun b -> (b.name, b)) (Option.to_list witness) in
        let result =
          bind source.result
            (translate_type ~parameters:type_parameters result_env source.span source.result_type)
        in
        Option.iter
          (fun (pr : Syntax.provider) ->
            let p = protocol source.span pr.protocol in
            let target = translate_type ~parameters:type_parameters env source.span pr.target in
            require source.span
              (match target with TypeParameter _ -> false | _ -> true)
              "implicit module head must have a constructor";
            List.iter
              (fun (_, ty) ->
                match ty with
                | TypeParameter (id, _) ->
                    let seen = ref false in
                    ignore
                      (map_type_parameters
                         (fun i n ->
                           if i = id then seen := true;
                           TypeParameter (i, n))
                         target);
                    require source.span !seen
                      "all implicit module parameters must occur in the instance head"
                | _ -> assert false)
              type_parameters;
            let m =
              Evidence.unique source.span pr.method_name
                (List.filter (fun (m : Syntax.function_decl) -> m.name = pr.method_name) p.methods)
            in
            let actual =
              Function (List.map (fun (b : binding) -> b.typ) parameters, result.typ, row)
            in
            require source.span
              (map_effect_rows Effect_row.requests actual
               = map_effect_rows Effect_row.requests (method_type p target m)
              && instances = [] && source.row_parameters = [] && source.witness = None)
              "implicit method does not match signature";
            providers := (pr, target, source) :: !providers)
          source.provider;
        let parameters = parameters @ List.map (fun (b, _, _, _) -> b) (List.rev !slots) in
        (source, dimensions, parameters, result, witness))
      syntax.functions
  in
  List.iter
    (fun ((pr : Syntax.provider), _, (source : Syntax.function_decl)) ->
      let p = protocol source.span pr.protocol in
      List.iter
        (fun (m : Syntax.function_decl) ->
          require source.span
            (List.exists
               (fun ((other : Syntax.provider), _, (f : Syntax.function_decl)) ->
                 f.span.file = source.span.file && other.module_id = pr.module_id
                 && other.protocol = pr.protocol && other.method_name = m.name)
               !providers)
            "incomplete implicit module")
        p.methods)
    !providers;
  let proof_interfaces =
    List.map
      (fun (t : Syntax.theorem) ->
        let name = t.theorem_name in
        active_rows := [];
        Hashtbl.add row_environments name [];
        Hashtbl.add function_rows name Effect_row.empty;
        if Hashtbl.mem type_environments name then
          error t.span "duplicate theorem or function name %s" name;
        let dims = List.map (fun name -> bind name (Scalar Syntax.Nat)) t.dimensions in
        let type_parameters =
          List.map
            (fun name ->
              require t.span
                (not
                   (List.mem name
                      [
                        "Array";
                        "Ranked";
                        "Result";
                        "Bool";
                        "Nat";
                        "I64";
                        "Integer";
                        "String";
                        "Bytes";
                      ]))
                "theorem type parameter cannot shadow a built-in type";
              (name, TypeParameter (fresh (), name)))
            t.type_parameters
        in
        let env = List.map (fun b -> (b.name, b)) dims in
        let parameters =
          List.map
            (fun (name, typ) -> parameter ~parameters:type_parameters env t.span name typ)
            t.parameters
        in
        let result = bind "proof_result" bool in
        unique t.span (t.type_parameters @ t.dimensions @ List.map fst t.parameters);
        List.iter
          (fun (d : binding) ->
            require t.span
              (List.exists
                 (fun (p : binding) -> Option.is_some (dimension_path d.uid p.typ))
                 parameters)
              "theorem dimension needs a stored array witness")
          dims;
        Hashtbl.add type_environments name type_parameters;
        Hashtbl.add effect_environments name [];
        let source : Syntax.function_decl =
          {
            name;
            type_parameters = t.type_parameters;
            instances = [];
            dimensions = t.dimensions;
            parameters = t.parameters;
            result = "proof_result";
            result_type = Syntax.Scalar Syntax.Bool;
            witness = None;
            requires = [];
            ensures = [];
            operation_conditions = [];
            body = [];
            effects = [];
            effect_tail = None;
            bounds = [];
            provider = None;
            row_parameters = [];
            effects_explicit = true;
            span = t.span;
          }
        in
        (source, dims, parameters, result, None))
      syntax.theorems
  in
  let runtime_interfaces = interfaces in
  let symbols = Hashtbl.create 16 in
  List.iteri
    (fun slot (f, _, _, _, _) -> Hashtbl.add symbols f.Syntax.name { slot; spelling = f.name })
    runtime_interfaces;
  let symbol = Hashtbl.find symbols in
  let interfaces = Hashtbl.create 16 in
  List.iter
    (fun ((f, _, _, _, _) as signature) -> Hashtbl.add interfaces f.Syntax.name signature)
    (runtime_interfaces @ proof_interfaces);
  let find_function at name =
    match Hashtbl.find_opt interfaces name with
    | Some f -> f
    | None -> error at "unknown function %s" name
  in
  let translate_local caller env at ty =
    active_rows := Hashtbl.find row_environments caller;
    translate_type ~parameters:(Hashtbl.find type_environments caller) env at ty
  in
  let check_resource_call ?(observation = false) env at types args instances callbacks =
    require at
      (observation || (not !specification) || not (List.exists contains_permission types))
      "borrowed resources cannot be passed in specifications";
    let resources =
      List.filter_map
        (fun (typ, (argument : term)) ->
          if contains_permission typ then
            match argument.node with
            | Variable b -> Some b
            | _ -> error argument.span "borrowed argument must be a direct resource binding"
          else None)
        (List.combine types args)
    in
    let rec distinct = function
      | [] -> ()
      | resource :: rest ->
          List.iter
            (fun other ->
              require at
                (disjoint_resources resource other)
                "borrowed arguments require distinct resources or disjoint view paths")
            rest;
          distinct rest
    in
    distinct resources;
    let callback_instances = ref [] in
    List.iter
      (fun (argument : term) ->
        ignore
          (map_effect_rows
             (fun row ->
               if resources <> [] then Effect_row.close row;
               let row = Effect_row.normalize row in
               require at
                 (resources = [] || row.tail = None)
                 "borrowed call needs a known effectful callback capture footprint";
               List.iter
                 (fun (uid, _) ->
                   match List.find_opt (fun (_, b) -> b.uid = uid) env with
                   | Some (_, b) -> callback_instances := b :: !callback_instances
                   | None -> ())
                 row.labels;
               row)
             argument.typ))
      (args @ callbacks);
    resource_calls := (at, resources, instances @ !callback_instances) :: !resource_calls
  in

  let inference = Hashtbl.create 16 in
  let rec resolve_type typ =
    map_type_parameters
      (fun uid name ->
        match Hashtbl.find_opt inference uid with
        | Some (Some typ) -> resolve_type typ
        | _ -> TypeParameter (uid, name))
      typ
  in
  let rec shapes_established expected actual =
    match (expected, actual) with
    | Array (t, ds), Array (u, es) ->
        shapes_established t u
        && List.length ds = List.length es
        && List.for_all2 (fun d e -> d = e || match d with Dynamic _ -> true | _ -> false) ds es
    | Record (_, _, ds, []), Record (_, _, es, []) ->
        shapes_established (Array (unit, ds)) (Array (unit, es))
    | Record (_, _, _, ts), Record (_, _, _, us) ->
        List.for_all2 (fun (_, t) (_, u) -> shapes_established t u) ts us
    | Product ts, Product us -> List.for_all2 shapes_established ts us
    | Sum (_, _, ts), Sum (_, _, us) ->
        List.for_all2
          (fun (_, t) (_, u) ->
            match (t, u) with Some t, Some u -> shapes_established t u | _ -> true)
          ts us
    | _ -> true
  in
  let rec unify_type ?(expression = false) ?(widen = false) at expected actual =
    let expected = resolve_type expected and actual = resolve_type actual in
    let infer_type uid t =
      let occurs = ref false in
      ignore
        (map_type_parameters
           (fun id name ->
             if id = uid then occurs := true;
             TypeParameter (id, name))
           t);
      require at (not !occurs) "recursive type inference";
      require at (not (contains_permission t)) "type argument cannot contain resource permissions";
      Hashtbl.replace inference uid (Some t)
    in
    let dims_match a b = a = b || match a with Dynamic _ -> true | _ -> false in
    match (expected, actual) with
    | TypeParameter (uid, _), t when Hashtbl.mem inference uid && expected <> actual ->
        infer_type uid t
    | t, TypeParameter (uid, _) when Hashtbl.mem inference uid && expected <> actual ->
        infer_type uid t
    | _, Bottom when expression -> ()
    | Array (s, ds), Array (t, es) when List.length ds = List.length es ->
        unify_type at s t;
        List.iter2
          (fun d e ->
            match (d, e) with
            | Known a, Known b when not (Z.equal a b) -> error at "incompatible constant shapes"
            | _ -> ())
          ds es;
        if not (List.for_all2 dims_match ds es) then guard at "shape equality"
    | Product ts, Product us when List.length ts = List.length us ->
        List.iter2 (unify_type at) ts us
    | Record (name, args, ds, fields), Record (other, others, es, values)
      when name = other && List.map fst fields = List.map fst values ->
        List.iter2 (unify_type at) args others;
        unify_type at (Array (unit, ds)) (Array (unit, es));
        List.iter2 (fun (_, t) (_, u) -> unify_type at t u) fields values
    | Sum (n, args, variants), Sum (m, others, branches)
      when n = m && List.length args = List.length others ->
        List.iter2 (unify_type at) args others;
        List.iter2
          (fun (_, a) (_, b) ->
            match (a, b) with
            | Some a, Some b -> unify_type at a b
            | None, None -> ()
            | _ -> assert false)
          variants branches
    | Function (ps, r, row), Function (qs, s, actual) when List.length ps = List.length qs ->
        List.iter2 (unify_type at) ps qs;
        unify_type at r s;
        unify_rows ~widen at row actual;
        if widen && Effect_row.excludes Effect_row.trap row then
          require at
            (List.for_all2 shapes_established (List.map resolve_type qs) (List.map resolve_type ps)
            && shapes_established (resolve_type r) (resolve_type s))
            "safe arrow requires established argument and result shapes"
    | Ranked (rs, t), Ranked (ss, u) when rs = ss -> unify_type ~widen at t u
    | Capability (Declared a), Capability (Declared b) when a.family = b.family ->
        List.iter2 (unify_type at) a.arguments b.arguments
    | Storage (s, Owner), Storage (t, Owner) | Storage (s, Interval _), Storage (t, Interval _) ->
        unify_type at s t
    | _ when expected = actual -> ()
    | _ -> error at "expected %s, found %s" (type_name expected) (type_name actual)
  in
  (* An aborting expression never supplies a value. This elimination rule
     does not propagate through arrows or other type constructors. *)
  let compatible = unify_type ~expression:true ~widen:true in
  let result_at expected actual =
    match (actual, expected) with
    | Bottom, Some (TypeParameter (id, _)) when Hashtbl.mem inference id -> Bottom
    | Bottom, Some typ -> typ
    | _ -> actual
  in
  let close_rows typ =
    map_effect_rows
      (fun row ->
        Effect_row.close row;
        Effect_row.normalize row)
      (resolve_type typ)
  in
  (* Store the minimal row in Core. Only the fresh outer tail of an
     immutable lambda (or its alias) is quantified, never a captured
     instance, an argument/result row, or a type from the environment. *)
  let row_schemes = Hashtbl.create 16 in
  let generalizable (x : term) =
    match (x.node, x.typ) with
    | Lambda _, Function (_, _, row) -> Option.is_some (Effect_row.flexible_tail row)
    | Variable b, _ -> Hashtbl.mem row_schemes b.uid
    | _ -> false
  in
  let local_instance (b : binding) =
    match b.typ with
    | Function (ps, r, row) when Hashtbl.mem row_schemes b.uid ->
        { b with typ = Function (ps, r, Effect_row.open_inferred row) }
    | _ -> b
  in
  let fresh_arguments name =
    let instances =
      List.map
        (fun (_, typ) ->
          match typ with
          | TypeParameter (uid, n) ->
              let instance = fresh () in
              Hashtbl.add inference instance None;
              (uid, TypeParameter (instance, n))
          | _ -> assert false)
        (Hashtbl.find type_environments name)
    in
    let row_variables =
      List.map
        (fun (_, row) ->
          let v = Option.get row.Effect_row.tail in
          (v.id, Effect_row.fresh ~absent:v.absent v.name))
        (Hashtbl.find row_environments name)
    in
    (instances, row_variables)
  in
  let value_parameters (source : Syntax.function_decl) parameters =
    List.filteri (fun i _ -> i < List.length source.parameters) parameters
  in
  let unresolved typ =
    let found = ref false in
    ignore
      (map_type_parameters
         (fun id n ->
           if Hashtbl.mem inference id then found := true;
           TypeParameter (id, n))
         (resolve_type typ));
    !found
  in
  (* A callback can relate two unknowns of its enclosing call. For example
     apply(identity, x) equates the input and output before checking x.
     Only project type information here. The ordinary call inside the
     closure checks the body interface, evidence and instance arguments. *)
  let constrain_callback at name ps r =
    let source, _, parameters, result, _ = find_function at name in
    let instances, rows = fresh_arguments name in
    let project t =
      map_type_parameters
        (fun id n -> Option.value ~default:(TypeParameter (id, n)) (List.assoc_opt id instances))
        t
      |> map_effect_rows (Effect_row.instantiate rows)
      |> resolve_dimensions [] (ref [])
    in
    let parameters = value_parameters source parameters in
    require at (List.length ps = List.length parameters) "function argument count mismatch";
    List.iter2 (fun ty (b : binding) -> unify_type at ty (project b.typ)) ps parameters;
    unify_type at r (project result.typ)
  in
  let lifted at a b =
    match (a, b) with
    | Array (t, ds), x when x = t -> Array (t, ds)
    | x, Array (t, ds) when x = t -> Array (t, ds)
    | Array (s, ds), Array (_, es) when List.length ds = List.length es ->
        compatible at a b;
        Array (s, ds)
    | _ when a = b -> a
    | _ -> error at "incompatible lifted operands %s and %s" (type_name a) (type_name b)
  in
  let rec match_dimensions at substitutions expected actual =
    let descend = match_dimensions at substitutions in
    match (expected, actual) with
    | Array (s, ds), Array (t, es) when List.length ds = List.length es ->
        descend s t;
        List.iter2
          (fun d v ->
            match d with
            | Symbol (uid, _) -> (
                match List.assoc_opt uid !substitutions with
                | None -> substitutions := (uid, v) :: !substitutions
                | Some old when old = v -> ()
                | Some _ -> guard at "function dimension agreement")
            | _ -> compatible at (Array (s, [ d ])) (Array (t, [ v ])))
          ds es
    | Product ts, Product us when List.length ts = List.length us -> List.iter2 descend ts us
    | Record (n, args, ds, ts), Record (m, others, es, us)
      when n = m && List.map fst ts = List.map fst us ->
        List.iter2 descend args others;
        descend (Array (unit, ds)) (Array (unit, es));
        List.iter2 (fun (_, t) (_, u) -> descend t u) ts us
    | _ -> compatible at expected actual
  in

  let representation_access caller name =
    let opaque =
      List.exists (fun (r : Syntax.record_decl) -> r.record_name = name && r.opaque_) syntax.records
      || List.exists (fun (d : Syntax.sum_decl) -> d.sum_name = name && d.opaque_) syntax.sums
    in
    if List.mem name syntax.abstract_types then false
    else if opaque then
      (not !public_specification)
      &&
      match
        (List.assoc_opt caller syntax.module_origins, List.assoc_opt name syntax.module_origins)
      with
      | Some caller, Some owner -> caller = owner
      | _ -> false
    else true
  in
  let proof_templates = Hashtbl.create 16 in
  let proof_application id =
    let theorem_name, instances, arguments = List.assoc id !theorem_calls in
    let parameters, dimensions, formula = Hashtbl.find proof_templates theorem_name in
    let typ =
      map_type_parameters (fun uid name ->
          Option.value (List.assoc_opt uid instances) ~default:(TypeParameter (uid, name)))
    in
    let binding (b : binding) = { b with typ = typ b.typ } in
    (List.map binding parameters, dimensions, arguments, map_term_types typ formula)
  in
  (* These packages are purely lexical. Every elimination reconstructs
     direct arguments with their original identities, including under shadowing.
     Neither the package nor a captured permission can cross an ordinary ABI. *)
  let packages = Hashtbl.create 8 and loan_functions = Hashtbl.create 8 in
  let active at (b : binding) =
    require at (not (Hashtbl.mem frozen b.uid)) "borrowed capture is suspended";
    term at b.typ (Variable b)
  in
  (* Matching never binds inference variables. Only variables in the provider
     head are patterns; every dependency must be a proper subterm. *)
  let matches_head head target =
    let variables = Hashtbl.create 4 and dimensions = Hashtbl.create 4 in
    let rec matches a b =
      let many xs ys = List.length xs = List.length ys && List.for_all2 matches xs ys in
      let dims ds es =
        List.length ds = List.length es
        && List.for_all2
             (fun d e ->
               match d with
               | Symbol (id, _) -> (
                   match Hashtbl.find_opt dimensions id with
                   | Some x -> x = e
                   | None ->
                       Hashtbl.add dimensions id e;
                       true)
               | _ -> d = e)
             ds es
      in
      match (a, b) with
      | TypeParameter (i, _), t -> (
          match Hashtbl.find_opt variables i with
          | Some u -> t = u
          | None ->
              Hashtbl.add variables i t;
              true)
      | Capability (Declared a), Capability (Declared b) ->
          a.family = b.family && many a.arguments b.arguments
      | Array (x, ds), Array (y, es) -> dims ds es && matches x y
      | Product xs, Product ys -> many xs ys
      | Record (n, xs, ds, _), Record (m, ys, es, _) -> n = m && dims ds es && many xs ys
      | Sum (n, xs, _), Sum (m, ys, _) -> n = m && many xs ys
      | _ -> a = b
    in
    matches head target
  in
  let rec structural caller = function
    | Scalar s -> intrinsic "Eq" s
    | Array (t, _) -> structural caller t
    | Product ts -> List.for_all (structural caller) ts
    | Record (n, _, _, fs) ->
        representation_access caller n && List.for_all (fun (_, t) -> structural caller t) fs
    | Sum (n, _, vs) ->
        representation_access caller n
        && List.for_all (fun (_, t) -> Option.fold ~none:true ~some:(structural caller) t) vs
    | _ -> false
  in
  let built_in caller label = function
    | Scalar s -> intrinsic label s
    | t -> (protocol nowhere label).structural && structural caller t
  in
  let candidates caller label target =
    let origin = List.assoc_opt caller syntax.module_origins in
    let metadata file =
      List.find_opt (fun m -> Some m.Syntax.source_file = file) syntax.module_interfaces
    in
    let visible (f : Syntax.function_decl) =
      let owner = List.assoc_opt f.name syntax.module_origins in
      owner = origin
      || List.mem f.name syntax.module_exports
         &&
         match (metadata origin, metadata owner) with
         | Some here, Some there -> List.mem there.owner here.imports_used
         | _ -> false
    in
    List.filter_map
      (fun ((pr : Syntax.provider), head, (f : Syntax.function_decl)) ->
        if pr.protocol = label && matches_head head target && visible f then Some (pr, f.name)
        else None)
      !providers
  in
  let rec derives caller label t =
    built_in caller label t
    || candidates caller label t <> []
    ||
    match t with
    | Array (item, _) when (protocol nowhere label).pointwise -> derives caller label item
    | TypeParameter (id, _) ->
        List.assoc_opt label (Option.value ~default:[] (Hashtbl.find_opt type_bounds id))
        = Some false
    | _ -> false
  in
  let type_row caller = function
    | TypeParameter (id, _) ->
        let bounds = Option.value ~default:[] (Hashtbl.find_opt type_bounds id) in
        let labels neg =
          List.filter_map (fun (name, lacks) -> if neg = lacks then Some name else None) bounds
        in
        Evidence.{ members = labels false; excluded = labels true; closed = false }
    | target ->
        let members =
          List.filter_map
            (fun p ->
              let l = p.Syntax.capability_name in
              if derives caller l target then Some l else None)
            protocols
        in
        let closed = ref true in
        ignore
          (map_type_parameters
             (fun id n ->
               closed := false;
               TypeParameter (id, n))
             target);
        Evidence.{ members; excluded = []; closed = !closed }
  in
  let choose ?selected env caller at target label method_name =
    let target = resolve_type target in
    let goal = label ^ "[" ^ type_name target ^ "]" in
    match target with
    | TypeParameter (_, n) ->
        require at (selected = None) "abstract evidence cannot be replaced";
        Evidence.prove at ~matches:( = ) ~describe:Fun.id (type_row caller target) (Has label);
        let b = lookup at env (Evidence.method_slot n label method_name) in
        `Parameter b
    | _ -> (
        let choices =
          List.filter_map
            (fun ((pr : Syntax.provider), name) ->
              if pr.method_name = method_name && (selected = None || Some pr.module_id = selected)
              then Some (`Module name)
              else None)
            (candidates caller label target)
        in
        let choices =
          if
            selected = None && built_in caller label target
            && (choices = [] || match target with Scalar _ -> true | _ -> false)
          then `Intrinsic :: choices
          else choices
        in
        match (choices, target) with
        | [], Array (item, _) when selected = None && (protocol at label).pointwise -> `Lift item
        | _ -> Evidence.unique at goal choices)
  in
  let intrinsic_method at label method_name target ps result =
    let params = List.mapi (fun i ty -> bind ("$x" ^ string_of_int i) ty) ps in
    let args = List.map (fun (b : binding) -> term at b.typ (Variable b)) params in
    let make = term at result in
    let implementation =
      match target with
      | Scalar s -> Option.value ~default:method_name (List.assoc s (protocol at label).primitives)
      | _ -> method_name
    in
    let body =
      match (implementation, args) with
      | "neg", [ x ] -> make (Unary (`Minus, x))
      | "toInteger", [ x ] -> make (Primitive (`ToInteger, [ x ]))
      | "identity", [ x ] -> x
      | "checkedNat", [ x ] -> make (Primitive (`CheckedNat, [ x ]))
      | "min", _ -> make (Primitive (`Min, args))
      | "max", _ -> make (Primitive (`Max, args))
      | _, [ a; b ] ->
          let op =
            List.assoc method_name
              [
                ("add", `Plus);
                ("sub", `Minus);
                ("mul", `Times);
                ("divide", `Divide);
                ("equal", `Equal);
                ("lt", `Lt);
                ("le", `Le);
                ("gt", `Gt);
                ("ge", `Ge);
              ]
          in
          make (Binary (op, a, b))
      | _ -> error at "no intrinsic dictionary for %s[%s]" label (type_name target)
    in
    term at (Function (ps, result, Effect_row.empty)) (Lambda (params, body))
  in
  (* A hint (e.g. a scalar type for a lifted operand) need not be the
     expression's type. Only check_expr enforces a typing judgment. *)
  let rec synth env context caller e = elaborate_expr env context caller e
  and check_expr env context caller expected e =
    let x = elaborate_expr env context caller ~expected e in
    compatible x.span expected x.typ;
    x
  and contextual env context caller expected e =
    match expected with
    | None -> synth env context caller e
    | Some typ -> check_expr env context caller typ e
  and elaborate_expr env context caller ?loan ?parameters ?expected (e : Syntax.expr) =
    let expected = Option.map resolve_type expected in
    let make = term e.span in
    let recurse ?expected x = elaborate_expr env context caller ?expected x in
    let numeric_expected =
      match expected with
      | Some ty when numeric_type ty -> Option.map (fun s -> Scalar s) (element ty)
      | _ -> None
    in
    match e.node with
    | Syntax.Name name when (not (List.mem_assoc name env)) && Option.is_some (find_variant name) ->
        variant env context caller e expected name None
    | Syntax.Call ({ node = Syntax.Name name; _ }, arguments)
      when (not (List.mem_assoc name env)) && Option.is_some (find_variant name) ->
        let payload =
          match arguments with [ x ] -> x | xs -> Syntax.expr e.span (Syntax.Tuple xs)
        in
        variant env context caller e expected name (Some payload)
    | Syntax.Call ({ node = Syntax.Field ({ node = Syntax.Name label; _ }, method_name); _ }, args)
      when (not (List.mem_assoc label env))
           && List.exists (fun p -> p.Syntax.capability_name = label) protocols ->
        let p = protocol e.span label in
        let m =
          Evidence.unique e.span method_name
            (List.filter (fun (m : Syntax.function_decl) -> m.name = method_name) p.methods)
        in
        let is_target ty = ty = Syntax.Named (p.parameter, []) in
        let target = ref (if is_target m.result_type then expected else None) in
        require e.span
          (List.length m.parameters = List.length args)
          "wrong number of method arguments";
        let args =
          List.map2
            (fun (_, ty) arg ->
              let a = recurse ?expected:(if is_target ty then !target else None) arg in
              if is_target ty then target := Some (resolve_type a.typ);
              a)
            m.parameters args
        in
        let target =
          match !target with Some t -> t | None -> error e.span "method needs a type context"
        in
        invoke env context caller e.span target label method_name args
    | Syntax.RecordLiteral (name, members) ->
        require e.span
          (representation_access caller name)
          "opaque record construction requires its defining module";
        unique e.span (List.map fst members);
        let record_type =
          match expected with
          | Some (Record (other, _, _, _) as t) when name = other -> t
          | _ -> translate_local caller env e.span (Syntax.Named (name, []))
        in
        let fields =
          match record_type with Record (_, _, _, fields) -> fields | _ -> assert false
        in
        require e.span
          (List.sort compare (List.map fst members) = List.sort compare (List.map fst fields))
          "record constructor must initialize each declared field exactly once";
        let members =
          List.map
            (fun (name, x) ->
              let typ = List.assoc name fields in
              let x = recurse ~expected:typ x in
              compatible x.span typ x.typ;
              require x.span
                (not (contains_permission x.typ))
                "resource permissions cannot be stored in a record";
              (name, x))
            members
        in
        let substitutions = ref [] in
        List.iter
          (fun (n, x) -> match_dimensions x.span substitutions (List.assoc n fields) x.typ)
          members;
        let record_type = resolve_dimensions env substitutions record_type in
        guard ~fault:false e.span "record field allocation and complete initialization";
        let result = make (resolve_type record_type) (RecordLiteral (name, members)) in
        if
          List.exists
            (fun (record : Syntax.record_decl) ->
              record.record_name = name && record.invariants <> [])
            syntax.records
        then (
          require e.span (not !specification)
            "invariant record construction requires an executable proof site";
          constructions := (result.id, e.span) :: !constructions);
        result
    | Syntax.Field (x, name) ->
        let x = recurse x in
        let fields =
          match x.typ with
          | Record (record, _, _, fields) ->
              require e.span
                (representation_access caller record)
                "opaque record fields require its defining module";
              fields
          | _ -> error e.span "named field access needs a record"
        in
        let index =
          match List.find_index (fun (n, _) -> n = name) fields with
          | Some i -> i
          | None -> error e.span "unknown record field %s" name
        in
        make (snd (List.nth fields index)) (Projection (x, index))
    | Syntax.StringLiteral value ->
        guard ~fault:false e.span "string allocation";
        make (Scalar Syntax.String) (StringLiteral value)
    | Syntax.Number n
      when match expected with
           | Some (TypeParameter (id, _)) ->
               (not (Hashtbl.mem inference id))
               && List.assoc_opt "FromInteger"
                    (Option.value ~default:[] (Hashtbl.find_opt type_bounds id))
                  = Some false
           | Some t -> candidates caller "FromInteger" t <> []
           | _ -> false ->
        require e.span (Z.fits_int64 n) "dictionary literal is out of I64 range";
        invoke env context caller e.span (Option.get expected) "FromInteger" "fromInteger"
          [ make (Scalar Syntax.I64) (Number n) ]
    | Syntax.Number n ->
        let ty = Option.value numeric_expected ~default:(Scalar Syntax.I64) in
        (match ty with
        | Scalar I64 -> require e.span (Z.fits_int64 n) "I64 literal is out of range"
        | Scalar Nat -> require e.span (Z.sign n >= 0) "negative Nat literal"
        | _ -> ());
        make ty (Number n)
    | Syntax.Boolean b -> make bool (Boolean b)
    | Syntax.Name name when List.mem_assoc name env || not (Hashtbl.mem symbols name) ->
        let b = lookup e.span env name in
        require e.span
          (not (Hashtbl.mem packages b.uid || Hashtbl.mem loan_functions b.uid))
          "a lexical loan must be projected or invoked in its scope";
        require e.span
          (not (Hashtbl.mem continuations b.uid))
          "affine continuations can only be consumed by resume";
        (match b.typ with
        | Capability _ -> error e.span "effect instances are used only as operation qualifiers"
        | _ -> ());
        let b = local_instance b in
        make b.typ (Variable b)
    | Syntax.Vector xs ->
        let expected_element = match expected with Some (Array (s, _)) -> Some s | _ -> None in
        let xs =
          match xs with
          | [] ->
              require e.span (Option.is_some expected_element)
                "empty array needs an element type from context";
              []
          | first :: rest ->
              let first = recurse ?expected:expected_element first in
              first
              :: List.map
                   (fun x ->
                     let expected = Option.value expected_element ~default:first.typ in
                     let x = recurse ~expected x in
                     compatible x.span expected x.typ;
                     x)
                   rest
        in
        let s =
          match (xs, expected_element) with
          | x :: _, Some s ->
              compatible x.span s x.typ;
              s
          | x :: _, None -> x.typ
          | [], Some s -> s
          | _ -> assert false
        in
        require e.span
          (not (contains_permission s))
          "resource permissions cannot be stored in an array";
        let substitutions = ref [] in
        List.iter (fun x -> match_dimensions x.span substitutions s x.typ) xs;
        let s = resolve_dimensions env substitutions s in
        guard ~fault:false e.span "array allocation budget";
        make (resolve_type (Array (s, [ Known (Z.of_int (List.length xs)) ]))) (Vector xs)
    | Syntax.Tuple [] -> make unit (Tuple [])
    | Syntax.Tuple xs ->
        let hints =
          match expected with
          | Some (Product ts) when List.length ts = List.length xs -> List.map Option.some ts
          | _ -> List.map (fun _ -> None) xs
        in
        let xs = List.map2 (fun expected x -> recurse ?expected x) hints xs in
        require e.span
          (not (List.exists (fun x -> contains_permission x.typ) xs))
          "resource permissions cannot be stored in a product";
        let types = List.map2 (fun t x -> result_at t x.typ) hints xs in
        make (Product types) (Tuple xs)
    | Syntax.Unary (`Minus, ({ node = Syntax.Number n; _ } as x)) ->
        let negative = { x with Syntax.node = Syntax.Number (Z.neg n) } in
        recurse ?expected negative
    | Syntax.Unary (`Not, x) -> make bool (Unary (`Not, check_expr env context caller bool x))
    | Syntax.Unary (`Minus, x) ->
        let x = recurse ?expected x in
        pointwise env context caller e "Neg" "neg" [ x ] (fun out ->
            if element out = Some Syntax.I64 then guard e.span "checked I64 negation";
            make out (Unary (`Minus, x)))
    | Syntax.Binary (op, a, b) ->
        if List.mem op [ `And; `Or; `Implies; `Iff ] then (
          let a = recurse ~expected:bool a in
          compatible a.span bool a.typ;
          let b = recurse ~expected:bool b in
          compatible b.span bool b.typ;
          make bool (Binary (op, a, b)))
        else
          let prefer =
            match (a.node, b.node) with
            | Syntax.Number _, Syntax.Name name -> Some (lookup b.span env name).typ
            | _ when List.mem op [ `Equal; `NotEqual; `Lt; `Le; `Gt; `Ge ] -> None
            | _ -> expected
          in
          let a = recurse ?expected:prefer a in
          let expected_b =
            match (a.typ, b.Syntax.node) with
            | Array _, Syntax.Vector _ -> a.typ
            | Array _, _ when op = `Equal || op = `NotEqual -> a.typ
            | Array (s, _), _ -> s
            | t, _ -> t
          in
          let b = recurse ~expected:expected_b b in
          let label, method_name =
            match op with
            | `Plus -> ("Add", "add")
            | `Minus -> ("Sub", "sub")
            | `Times -> ("Mul", "mul")
            | `Divide -> ("Div", "divide")
            | `Lt -> ("Ord", "lt")
            | `Le -> ("Ord", "le")
            | `Gt -> ("Ord", "gt")
            | `Ge -> ("Ord", "ge")
            | `Equal | `NotEqual -> ("Eq", "equal")
            | _ -> assert false
          in
          let target = resolve_type a.typ in
          if label = "Eq" then
            match choose env caller e.span target label method_name with
            | `Intrinsic ->
                (match (a.typ, b.typ) with
                | Array (s, _), Array (t, _) -> compatible e.span s t
                | _ -> compatible e.span a.typ b.typ);
                make bool (Binary (op, a, b))
            | _ ->
                let result = invoke env context caller e.span target label method_name [ a; b ] in
                if op = `NotEqual then make bool (Unary (`Not, result)) else result
          else
            pointwise env context caller e label method_name [ a; b ] (fun out ->
                if label <> "Ord" then
                  guard e.span
                    (if element out = Some Syntax.I64 then "checked I64 arithmetic"
                     else "numeric storage and domain checks");
                make out (Binary (op, a, b)))
    | Syntax.If (c, a, b) ->
        let c = recurse ~expected:bool c in
        compatible c.span bool c.typ;
        let a = recurse ?expected a in
        let b = recurse ?expected:(if a.typ = Bottom then expected else Some a.typ) b in
        let result = if a.typ = Bottom then b.typ else a.typ in
        compatible e.span result b.typ;
        make result (Conditional (c, a, b))
    | Syntax.Projection ({ node = Syntax.Name name; _ }, index)
      when List.mem_assoc name env && Hashtbl.mem packages (List.assoc name env).uid ->
        let fields = Hashtbl.find packages (List.assoc name env).uid in
        require e.span (index >= 0 && index < List.length fields) "loan projection out of bounds";
        active e.span (List.nth fields index)
    | Syntax.Projection (x, index) ->
        let x = recurse x in
        let typ =
          match x.typ with
          | Product ts when index < List.length ts -> List.nth ts index
          | _ -> error e.span "product projection is out of range or not a product"
        in
        make typ (Projection (x, index))
    | Syntax.Block body ->
        require e.span
          ((not !specification) || Syntax.logical_block body)
          "specification blocks require immutable bindings and a result";
        let result = ref expected and returned = ref false in
        let local_dimensions = Hashtbl.create 4 in
        let export_type =
          map_dimensions (function
            | Symbol (uid, _) when not (List.exists (fun (_, b) -> b.uid = uid) env) -> (
                match Hashtbl.find_opt local_dimensions uid with
                | Some dimension -> dimension
                | None ->
                    let dimension = Dynamic (fresh ()) in
                    Hashtbl.add local_dimensions uid dimension;
                    dimension)
            | dim -> dim)
        in
        let register typ =
          if typ <> Bottom then (
            returned := true;
            if Option.is_none !result then result := Some (export_type typ))
        in
        let rec stable t =
          match t.node with
          | Variable b -> (not b.mutable_) && not (contains_permission b.typ)
          | Call _ | Perform _ | Handle _ | Block _ -> false
          | _ -> List.for_all stable (children t)
        in
        let premises = List.filter stable context in
        let body, _ = check_block caller premises (fun () -> !result) register env premises body in
        let typ =
          if cannot_fall_through body then if !returned then Option.get !result else Bottom
          else (
            Option.iter (fun typ -> compatible e.span typ unit) !result;
            unit)
        in
        make typ (Block body)
    | Syntax.Match (x, arms) -> (
        let x = recurse x in
        unique e.span (List.map (fun (n, _, _) -> n) arms);
        match x.typ with
        | Sum (name, _, variants) ->
            require e.span
              (representation_access caller name)
              "opaque sum matching requires its defining module";
            require e.span
              (List.sort compare (List.map (fun (n, _, _) -> n) arms)
              = List.sort compare (List.map fst variants))
              "match must cover each constructor exactly once";
            let result = ref expected in
            let arms =
              List.map
                (fun (name, binder, body) ->
                  let payload = List.assoc name variants in
                  require e.span
                    (Option.is_some binder = Option.is_some payload)
                    "constructor pattern has the wrong payload arity";
                  let b = Option.map (fun n -> bind n (Option.get payload)) binder in
                  let env = List.map (fun (b : binding) -> (b.name, b)) (Option.to_list b) @ env in
                  let body = elaborate_expr env context caller ?expected:!result body in
                  (match !result with
                  | None when body.typ <> Bottom -> result := Some body.typ
                  | Some t -> compatible body.span t body.typ
                  | _ -> ());
                  (name, b, body))
                arms
            in
            make (Option.value !result ~default:Bottom) (MatchSum (x, arms))
        | _ -> error e.span "match needs a sum value")
    | Syntax.Index (x, i) -> (
        let x = recurse x in
        let i = recurse ~expected:(Scalar Syntax.Nat) i in
        match (x.typ, i.typ) with
        | Storage (s, Interval (_, _)), Scalar Syntax.Nat ->
            guard e.span "view index bounds before access";
            make s (Primitive (`ViewAt, [ x; i ]))
        | _ -> (
            match index_signature x.typ i.typ with
            | Some (kind, result) ->
                (match kind with
                | Scalar_index -> guard e.span "index bounds"
                | Index_array _ -> guard e.span "gather bounds and allocation"
                | Coordinate 0 -> ()
                | Coordinate _ -> guard e.span "multidimensional index bounds");
                make result (Index (x, i))
            | None ->
                error e.span
                  "indexing needs a scalar, matching scalar coordinates, or a vector source and \
                   numeric index array"))
    | Syntax.Old x ->
        require e.span !specification "old is available only in specifications";
        let entry_env =
          match !operation_entry with
          | Some env -> env
          | None ->
              let _, dims, parameters, _, _ = find_function e.span caller in
              List.map (fun b -> (b.name, b)) (!specification_binders @ parameters @ dims)
        in
        let x = elaborate_expr entry_env [] caller ?expected x in
        make x.typ (Old x)
    | Syntax.Resume value ->
        require e.span (not !specification) "resume cannot occur in a specification";
        let continuation =
          match List.assoc_opt "$resume" env with
          | Some continuation -> continuation
          | None ->
              error e.span "resume requires an enclosing operation clause that does not return !"
        in
        let response, result = Hashtbl.find continuations continuation.uid in
        let value = recurse ~expected:response value in
        compatible value.span response value.typ;
        make result (Resume (continuation, value))
    | Syntax.Perform (name, operation, args) -> (
        require e.span (not !specification) "effect operations cannot occur in a specification";
        if
          Option.is_some (Host.instance name)
          &&
          match List.assoc_opt name env with None -> true | Some b -> Hashtbl.mem defaults b.uid
        then (
          let host = Option.get (Host.instance name) in
          let _, _, family = host in
          let capability = resolve_default env e.span host in
          let uid = capability.uid in
          let operation =
            match Host.operation family operation with
            | Some op -> op
            | None -> error e.span "unknown host operation %s.%s" name operation
          in
          use_row e.span caller (Effect_row.make [ (uid, name) ]);
          let types = List.map (translate_local caller env e.span) operation.parameters in
          let prefix, args =
            match (args, types) with
            | [ request ], (_ :: _ :: _ as types) ->
                let request = recurse ~expected:(Product types) request in
                compatible request.span (Product types) request.typ;
                let typ = if request.typ = Bottom then Product types else request.typ in
                let binding = bind "$host_request" typ in
                let subject = make typ (Variable binding) in
                let actuals = match typ with Product ts -> ts | _ -> assert false in
                ( [ { operation = Bind (binding, request); span = request.span } ],
                  List.mapi (fun i typ -> make typ (Projection (subject, i))) actuals )
            | args, types ->
                require e.span
                  (List.length args = List.length types)
                  "host operation argument count mismatch";
                ( [],
                  List.map2
                    (fun typ arg ->
                      let arg = recurse ~expected:typ arg in
                      compatible arg.span typ arg.typ;
                      arg)
                    types args )
          in
          guard e.span "host protocol, domain, and allocation";
          let result = translate_local caller env e.span operation.result in
          let call = make result (Perform (capability, Host_operation operation, args)) in
          Option.iter
            (fun effects -> effects := Effect_row.make [ Effect_row.div ] :: !effects)
            !effect_sink;
          if prefix = [] then call
          else make result (Block (prefix @ [ { operation = Return call; span = e.span } ])))
        else
          let instance =
            match List.assoc_opt name env with
            | Some _ -> lookup e.span env name
            | None ->
                Evidence.unique e.span name
                  (List.filter_map
                     (fun (_, (b : binding)) ->
                       match b.typ with
                       | Capability (Declared d) when d.family = name -> Some b
                       | _ -> None)
                     (Evidence.visible env))
          in
          use_row e.span caller (Effect_row.make [ (instance.uid, instance.name) ]);
          match (instance.typ, operation, args) with
          | Capability (Declared _), _, arguments ->
              let ordinal, request, response =
                match
                  List.find_mapi
                    (fun ordinal (name, request, response) ->
                      if name = operation then Some (ordinal, request, response) else None)
                    (effect_operations instance.typ)
                with
                | Some signature -> signature
                | None -> error e.span "operation does not match its effect instance"
              in
              let arguments =
                match (request, arguments) with
                | Scalar Syntax.Unit, [] -> []
                | Product types, arguments
                  when List.length arguments > 1 && List.length types = List.length arguments ->
                    let arguments =
                      List.map2
                        (fun typ arg ->
                          let arg = recurse ~expected:typ arg in
                          compatible arg.span typ arg.typ;
                          arg)
                        types arguments
                    in
                    guard ~fault:false e.span "effect request tuple allocation";
                    [
                      make
                        (Product (List.map (fun (x : term) -> x.typ) arguments))
                        (Tuple arguments);
                    ]
                | _, [ argument ] ->
                    let argument = recurse ~expected:request argument in
                    compatible e.span request argument.typ;
                    [ argument ]
                | _ -> error e.span "operation expects one request value (unit may be omitted)"
              in
              (match request with
              | Storage _ -> check_resource_call env e.span [ request ] arguments [] []
              | _ -> ());
              let result =
                match response with
                | Abort -> Bottom
                | Once t ->
                    record_resumptions e.span caller [ instance ];
                    t
              in
              make result (Perform (instance, Scoped_operation ordinal, arguments))
          | _ -> error e.span "operation does not match its effect instance")
    | Syntax.Handle (name, kind, arguments, spec, body, result, returned, clauses) -> (
        require e.span (not !specification) "handlers cannot occur in a specification";
        require e.span
          (Effect_row.intrinsic_name name = None)
          "an effect instance cannot use a built-in effect name";
        let arguments = List.map (translate_local caller env e.span) arguments in
        let typ = effect_type env (Hashtbl.find type_environments caller) e.span kind arguments in
        unique e.span (List.map (fun (op, _, _) -> op) clauses);
        require e.span
          (List.sort compare (List.map (fun (op, _, _) -> op) clauses)
          = List.sort compare (List.map (fun (op, _, _) -> op) (effect_operations typ)))
          "handler must cover each operation exactly once";
        let instance = bind name typ in
        (* State is a fresh, private cell. The handled body does not see
           the binding, so only the handler can implement its transitions. *)
        let declaration =
          List.find
            (fun (d : Syntax.effect_decl) -> d.effect_name = kind)
            (Syntax.standard_effects () @ syntax.effect_declarations)
        in
        let state =
          match (declaration.protocol_state, spec.initial_state) with
          | None, None -> None
          | Some (_, scalar), Some (cell, init) ->
              let value = check_expr env context caller (Scalar scalar) init in
              Some (bind ~mutable_:true cell (Scalar scalar), value)
          | Some _, None -> error e.span "handler needs an initial protocol state"
          | None, Some _ -> error e.span "this effect declares no protocol state"
        in
        let local = match state with None -> env | Some (b, _) -> (b.name, b) :: env in
        let body_expected =
          match returned.node with Syntax.Name name when name = result -> expected | _ -> None
        in
        let previous = !handled_effects in
        handled_effects := instance.uid :: previous;
        let body =
          Fun.protect
            ~finally:(fun () -> handled_effects := previous)
            (fun () ->
              elaborate_expr ((name, instance) :: env) context caller ?expected:body_expected body)
        in
        let result = bind result body.typ in
        let returned =
          elaborate_expr ((result.name, result) :: local) context caller ?expected returned
        in
        let result_type = ref returned.typ in
        let clauses =
          List.map
            (fun (operation, argument, clause) ->
              let request, response = Option.get (effect_signature typ operation) in
              require e.span
                (Option.is_some argument || request = unit)
                "handler clause needs its request binder";
              let argument = Option.map (fun name -> bind name request) argument in
              (* Each operation clause starts a new lexical resume scope, including
                 abortive clauses: they must not expose an outer continuation. *)
              let clause_env =
                List.map (fun b -> (b.name, b)) (Option.to_list argument)
                @ List.remove_assoc "$resume" local
              in
              let continuation =
                match response with
                | Abort -> None
                | Once response ->
                    let result =
                      if !result_type = Bottom then Option.value expected ~default:Bottom
                      else !result_type
                    in
                    let k = bind "$resume" (Function ([ response ], result, Effect_row.empty)) in
                    Hashtbl.add continuations k.uid (response, result);
                    Some k
              in
              let clause_env =
                List.map (fun b -> (b.name, b)) (Option.to_list continuation) @ clause_env
              in
              let clause_expected = if !result_type = Bottom then expected else Some !result_type in
              let clause =
                match request with
                | Storage _ ->
                    (* The sender's frame and its resources stay live until the
                   response. No re-entry, secondary capability or code after
                   resume may retain the transferred permission. *)
                    let saved_sink = !effect_sink and saved_handled = !handled_effects in
                    let effects = ref [] in
                    effect_sink := Some effects;
                    handled_effects := [];
                    let clause =
                      Fun.protect
                        ~finally:(fun () ->
                          effect_sink := saved_sink;
                          handled_effects := saved_handled)
                        (fun () ->
                          elaborate_expr clause_env context caller ?expected:clause_expected clause)
                    in
                    List.iter
                      (fun row ->
                        row_check clause.span (fun () ->
                            Effect_row.check_allowed (Effect_row.requests row) Effect_row.empty))
                      !effects;
                    (* Borrowing masks no static effect of executing the clause. *)
                    Option.iter (fun sink -> sink := !effects @ !sink) saved_sink;
                    let outer (b : binding) =
                      contains_permission b.typ && List.exists (fun (_, x) -> x.uid = b.uid) env
                    in
                    let rec closed t =
                      (match t.node with
                      | Variable b -> not (outer b)
                      | Block body -> not (List.exists outer (block_writes body))
                      | Handle _ | Perform _ -> false
                      | _ -> true)
                      && List.for_all closed (children t)
                    in
                    require clause.span
                      (match clause.node with Resume (_, arg) -> closed arg | _ -> false)
                      "a borrowed request must tail-resume without access to other permissions";
                    clause
                | _ -> elaborate_expr clause_env context caller ?expected:clause_expected clause
              in
              let footprint =
                List.find_map
                  (fun (d : Syntax.effect_decl) ->
                    if d.effect_name <> kind then None
                    else
                      List.find_map
                        (fun (op : Syntax.effect_operation) ->
                          if op.operation = operation then Some op.footprint else None)
                        d.operations)
                  (Syntax.standard_effects () @ syntax.effect_declarations)
                |> Option.value ~default:Syntax.Unspecified
              in
              (if footprint <> Syntax.Unspecified then
                 let protected_ids = List.map (fun (_, b) -> b.uid) env in
                 let protected_ids =
                   if footprint = Syntax.Readonly then
                     List.map (fun b -> b.uid) (Option.to_list argument) @ protected_ids
                   else protected_ids
                 in
                 let protected (b : binding) =
                   List.mem b.uid protected_ids
                   ||
                   match b.typ with
                   | Storage (_, authority) ->
                       List.mem (fst (Storage.address b.uid authority)) protected_ids
                   | _ -> false
                 in
                 let passes_protected_resource args =
                   List.exists
                     (fun (arg : term) ->
                       match arg.node with
                       | Variable b when contains_permission b.typ -> protected b
                       | _ -> false)
                     args
                 in
                 let rec check_footprint (term : term) =
                   (match term.node with
                   | Perform _ ->
                       error term.span "operation clause exceeds its declared resource footprint"
                   | Block statements when List.exists protected (block_writes statements) ->
                       error term.span "operation clause exceeds its declared resource footprint"
                   | Call (callee, args)
                     when passes_protected_resource args
                          || not
                               (Effect_row.has_no_requests
                                  (Hashtbl.find function_rows callee.spelling)) ->
                       error term.span "operation clause exceeds its declared resource footprint"
                   | Primitive (`Apply, { typ = Function (_, _, row); _ } :: args)
                     when passes_protected_resource args || not (Effect_row.has_no_requests row) ->
                       error term.span "operation clause exceeds its declared resource footprint"
                   | Primitive (op, args) when passes_protected_resource args -> (
                       match Container.find op with
                       | Some { program = Storage.Return _; _ } -> ()
                       | _ ->
                           error term.span
                             "operation clause exceeds its declared resource footprint")
                   | _ -> ());
                   List.iter check_footprint (children term)
                 in
                 check_footprint clause);
              Option.iter (fun typ -> compatible clause.span typ clause.typ) clause_expected;
              if !result_type = Bottom then result_type := clause.typ;
              let clause =
                match continuation with
                | None -> clause
                | Some k ->
                    check_affine k clause;
                    term clause.span clause.typ (ResumeScope (k, clause))
              in
              (operation, argument, clause))
            clauses
        in
        Hashtbl.add handler_clauses instance.uid
          (List.filter_map
             (fun (op, _, clause) ->
               if snd (Option.get (effect_signature typ op)) <> Abort then Some clause else None)
             clauses);
        effect_escape_checks := (e.span, instance.uid, !result_type) :: !effect_escape_checks;
        require e.span
          (not (type_uses_instance instance.uid !result_type))
          "handled effect instance escapes in the result type";
        let private_state = Option.map fst state in
        let predicate bindings source =
          let goal = in_specification (fun () -> check_expr bindings [] caller bool source) in
          let rec stable (t : term) =
            match t.node with
            | Variable b ->
                ((not b.mutable_) || Some b = private_state) && not (contains_permission b.typ)
            | Number _ | StringLiteral _ | Boolean _ -> true
            | Binary _ | Unary _ | Conditional _ | Index _ | Projection _ | Tuple _ | Vector _
            | Primitive ((`Size | `Shape | `RankOf), _) ->
                List.for_all stable (children t)
            | _ -> false
          in
          require goal.span (stable goal)
            "handler contracts may observe only immutable data and private state";
          goal
        in
        let handler_invariants = List.map (predicate local) spec.handler_invariants in
        let answer_condition =
          Option.map
            (fun (name, goal) ->
              let answer = bind name !result_type in
              (answer, predicate ((name, answer) :: local) goal))
            spec.answer_condition
        in
        if state <> None || handler_invariants <> [] || answer_condition <> None then
          handler_contracts :=
            (instance.uid, { private_state; handler_invariants; answer_condition })
            :: !handler_contracts;
        let handler = make !result_type (Handle (instance, body, result, returned, clauses)) in
        match state with
        | None -> handler
        | Some (cell, init) ->
            make !result_type
              (Block
                 [
                   { operation = Bind (cell, init); span = init.span };
                   { operation = Return handler; span = e.span };
                 ]))
    | Syntax.Quantify (q, name, domain, body) ->
        let domain = recurse domain in
        let s =
          match domain.typ with
          | Array (s, [ _ ]) -> s
          | _ -> error domain.span "quantifier domain must be a vector"
        in
        let binding = bind name s in
        let previous = !specification_binders in
        if !specification then specification_binders := binding :: previous;
        let body =
          Fun.protect
            ~finally:(fun () -> specification_binders := previous)
            (fun () -> elaborate_expr ((name, binding) :: env) context caller ~expected:bool body)
        in
        compatible body.span bool body.typ;
        make bool (Quantify (q, binding, domain, body))
    | Syntax.Lambda _ | Syntax.Name _ ->
        let hints = match expected with Some (Function (ps, _, _)) -> Some ps | _ -> parameters in
        let params, build_body =
          match e.node with
          | Syntax.Name name ->
              let source, _, formals, _, _ = find_function e.span name in
              let inputs =
                match hints with
                | Some ps -> ps
                | None ->
                    require e.span
                      (source.type_parameters = [] && source.dimensions = []
                     && source.row_parameters = [] && source.instances = [])
                      "generic function value needs a function type context";
                    List.map (fun (b : binding) -> b.typ) (value_parameters source formals)
              in
              require e.span
                (List.length inputs = List.length source.parameters)
                "function argument count mismatch";
              (* Bind fresh arguments, never the declaration's bindings. The
                 generated names cannot shadow a source name or an instance. *)
              let ps =
                List.mapi
                  (fun i ty ->
                    let b = bind ("$arg" ^ string_of_int i) (resolve_type ty) in
                    match b.typ with
                    | Storage (t, Interval _) -> { b with typ = Storage (t, Interval (b.uid, [])) }
                    | _ -> b)
                  inputs
              in
              let args = List.map (fun b -> Syntax.expr e.span (Syntax.Name b.name)) ps in
              ( ps,
                fun env expected ->
                  named_application ~proof:false env context caller expected e name args )
          | Syntax.Lambda (params, body) ->
              ( List.mapi
                  (fun i (name, ty) ->
                    match ty with
                    | None ->
                        let typ =
                          match hints with
                          | Some ps when List.length ps = List.length params ->
                              resolve_type (List.nth ps i)
                          | _ ->
                              error e.span "lambda parameter %s needs a type or a function context"
                                name
                        in
                        require e.span
                          (not (contains_permission typ))
                          "borrowed parameters need explicit types";
                        ignore
                          (map_type_parameters
                             (fun uid n ->
                               require e.span
                                 (not (Hashtbl.mem inference uid))
                                 "lambda parameter type is ambiguous";
                               TypeParameter (uid, n))
                             typ);
                        bind name typ
                    | Some (Syntax.Borrowed (family, scalar)) ->
                        let b = bind name unit in
                        {
                          b with
                          typ =
                            borrowed_type e.span b.uid family
                              (translate_local caller env e.span scalar);
                        }
                    | Some ty -> bind name (translate_local caller env e.span ty))
                  params,
                fun env expected -> elaborate_expr env context caller ?expected body )
          | _ -> assert false
        in
        let result_context =
          match expected with
          | Some (Function (ps, r, _)) when List.length ps = List.length params ->
              List.iter2 (fun (p : binding) t -> compatible e.span p.typ t) params ps;
              Some r
          | _ -> None
        in
        let candidates =
          match loan with
          | None -> []
          | Some _ ->
              List.filter_map
                (fun (name, (b : binding)) ->
                  match b.typ with
                  | Storage _
                    when (not (Hashtbl.mem frozen b.uid)) && (List.assoc name env).uid = b.uid ->
                      Some (b, bind name b.typ)
                  | _ -> None)
                env
        in
        let previous_sink = !effect_sink and previous_handled = !handled_effects in
        let effects = ref [] in
        effect_sink := Some effects;
        handled_effects := [];
        let body =
          Fun.protect
            ~finally:(fun () ->
              effect_sink := previous_sink;
              handled_effects := previous_handled)
            (fun () ->
              build_body
                (List.map (fun b -> (b.name, b)) (params @ List.map snd candidates) @ env)
                result_context)
        in
        require e.span
          (not (contains_permission body.typ))
          "borrowed permissions cannot escape through a lambda result";
        let row =
          row_check e.span (fun () ->
              List.fold_left Effect_row.union Effect_row.empty
                (List.map Effect_row.requests !effects))
        in
        let trap =
          List.exists
            (fun row -> List.mem Effect_row.trap (Effect_row.normalize row).labels)
            !effects
        in
        let check_trap =
          trap
          &&
          match expected with
          | Some (Function (_, _, row)) -> Effect_row.excludes Effect_row.trap row
          | _ -> false
        in
        let row =
          List.fold_left Effect_row.union row
            (List.map
               (fun effects ->
                 let effects = Effect_row.normalize effects in
                 let labels =
                   List.filter
                     (fun label ->
                       Effect_row.is_static label && not (check_trap && label = Effect_row.trap))
                     effects.labels
                 in
                 Effect_row.make ?tail:effects.tail labels)
               !effects)
        in
        let rec captured_instances t =
          let own =
            match t.node with
            | Perform (b, _, _) -> [ b ]
            | Call _ -> Option.value (List.assoc_opt t.id !instance_calls) ~default:[]
            | _ -> []
          in
          own @ List.concat_map captured_instances (children t)
        in
        let scoped =
          List.filter
            (fun (b : binding) -> List.exists (fun (_, outer) -> outer.uid = b.uid) env)
            (captured_instances body)
        in
        let row =
          Effect_row.union row
            (Effect_row.make
               (List.sort_uniq compare (List.map (fun (b : binding) -> (b.uid, b.name)) scoped)))
        in
        let outer_resource (b : binding) =
          (match b.typ with Storage _ -> true | _ -> false)
          && List.exists (fun (_, outer) -> outer.uid = b.uid) env
        in
        let resources =
          List.filter_map (fun (_, b) -> if outer_resource b then Some b else None) env
        in
        if resources <> [] && scoped <> [] then
          resource_closures := (e.span, resources, scoped) :: !resource_closures;
        let rec captures_resource t =
          (match t.node with
          | Variable b -> outer_resource b
          | Block statements -> List.exists outer_resource (block_writes statements)
          | _ -> false)
          || List.exists captures_resource (children t)
        in
        require e.span
          (not (captures_resource body))
          "closure capture of a resource permission requires a scoped usage discipline";
        let rec captures_mutable t =
          match t.node with
          | Variable b -> b.mutable_ && List.exists (fun (_, a) -> a.uid = b.uid) env
          | Block body ->
              List.exists
                (fun b -> List.exists (fun (_, a) -> a.uid = b.uid) env)
                (block_writes body)
              || List.exists captures_mutable (statement_terms body)
          | Call (_, xs) -> List.exists captures_mutable xs
          | _ -> List.exists captures_mutable (children t)
        in
        if captures_mutable body then
          error e.span
            "closure capture of a mutable location requires a usage discipline not supported yet; \
             bind an immutable snapshot";
        let params =
          match loan with
          | None -> params
          | Some captures ->
              let rec used (b : binding) t =
                (match t.node with
                | Variable x -> x.uid = b.uid
                | Block statements -> List.exists (fun x -> x.uid = b.uid) (block_writes statements)
                | _ -> false)
                || List.exists (used b) (children t)
              in
              let actuals, formals =
                List.split (List.filter (fun (_, b) -> used b body) candidates)
              in
              captures := actuals;
              formals @ params
        in
        let rec hide_local_dimensions = function
          | Array (s, ds) ->
              Array
                ( hide_local_dimensions s,
                  List.map
                    (function
                      | Symbol (uid, _) when List.exists (fun (b : binding) -> b.uid = uid) params
                        ->
                          Dynamic (fresh ())
                      | d -> d)
                    ds )
          | Product ts -> Product (List.map hide_local_dimensions ts)
          | Record (n, args, ds, fields) ->
              let map_dim d =
                match d with
                | Symbol (uid, _) when List.exists (fun (b : binding) -> b.uid = uid) params ->
                    Dynamic (fresh ())
                | d -> d
              in
              Record
                ( n,
                  List.map hide_local_dimensions args,
                  List.map map_dim ds,
                  List.map (fun (n, t) -> (n, hide_local_dimensions t)) fields )
          | Sum (n, args, variants) ->
              Sum
                ( n,
                  List.map hide_local_dimensions args,
                  List.map (fun (n, t) -> (n, Option.map hide_local_dimensions t)) variants )
          | Function (ps, r, row) ->
              Function (List.map hide_local_dimensions ps, hide_local_dimensions r, row)
          | Ranked (rs, t) -> Ranked (rs, hide_local_dimensions t)
          | t -> t
        in
        let result, row =
          match (e.node, loan) with
          | Syntax.Name _, _ -> (body.typ, row)
          | _, None -> (result_at result_context body.typ, Effect_row.open_inferred row)
          | _ -> (result_at result_context body.typ, row)
        in
        let closure =
          make
            (Function
               (List.map (fun (b : binding) -> b.typ) params, hide_local_dimensions result, row))
            (Lambda (params, body))
        in
        if check_trap then checked_closures := closure.id :: !checked_closures;
        closure
    | Syntax.Call
        ( { node = Syntax.Call ({ node = Syntax.Name "rank"; _ }, [ callback; ranks ]); _ },
          arguments )
      when (not (List.mem_assoc "rank" env))
           && not (List.exists (fun (f, _, _, _, _) -> f.Syntax.name = "rank") runtime_interfaces)
      ->
        let cell_rank (r : Syntax.expr) =
          match r.node with
          | Syntax.Number n when Z.sign n >= 0 && Z.fits_int n -> Z.to_int n
          | _ -> error r.span "cell ranks must be nonnegative integer constants"
        in
        let ranks =
          match ranks.node with
          | Syntax.Tuple xs -> List.map cell_rank xs
          | _ -> [ cell_rank ranks ]
        in
        require e.span
          (ranks <> [] && List.length ranks = List.length arguments)
          "rank application needs one cell rank per argument";
        let known_callback =
          match callback.node with
          | Syntax.Name name when List.mem_assoc name env -> Some (recurse callback)
          | _ -> None
        in
        let hinted_parameters =
          match (known_callback, callback.node) with
          | Some { typ = Function (ps, _, _); _ }, _ -> Some ps
          | None, Syntax.Lambda (parameters, _)
            when List.for_all (fun (_, t) -> Option.is_some t) parameters ->
              Some
                (List.map
                   (fun (_, typ) -> translate_local caller env callback.span (Option.get typ))
                   parameters)
          | None, Syntax.Name name ->
              Option.bind
                (List.find_opt (fun (f, _, _, _, _) -> f.Syntax.name = name) runtime_interfaces)
                (fun (source, _, ps, _, _) ->
                  if source.type_parameters = [] then
                    Some (List.map (fun (p : binding) -> p.typ) ps)
                  else None)
          | _ -> None
        in
        let input_expected =
          match (callback.node, expected) with
          | Syntax.Name "eq", _ -> None
          | _, Some (Array (s, _)) -> Some (Array (s, [ Dynamic (fresh ()) ]))
          | _, Some t -> Some (Array (t, [ Dynamic (fresh ()) ]))
          | _ -> None
        in
        let arguments =
          List.mapi
            (fun ordinal argument ->
              let expected =
                match hinted_parameters with
                | Some ps when List.length ps = List.length arguments ->
                    Option.map
                      (fun scalar -> Array (scalar, [ Dynamic (fresh ()) ]))
                      (Some
                         (match (List.nth ranks ordinal, List.nth ps ordinal) with
                         | 0, t -> t
                         | _, Array (t, _) -> t
                         | _, t -> t))
                | _ -> input_expected
              in
              recurse ?expected argument)
            arguments
        in
        let cells_and_frames =
          List.map2
            (fun rank (x : term) ->
              let scalar, ds = match x.typ with Array (s, ds) -> (s, ds) | t -> (t, []) in
              require x.span (rank <= List.length ds) "cell rank exceeds argument rank";
              let frame = List.filteri (fun i _ -> i < List.length ds - rank) ds in
              let cell = List.filteri (fun i _ -> i >= List.length ds - rank) ds in
              ((if rank = 0 then scalar else Array (scalar, cell)), frame))
            ranks arguments
        in
        let parameter_types = List.map fst cells_and_frames in
        let result_context =
          let frame =
            List.find_opt (fun (_, frame) -> frame <> []) cells_and_frames
            |> Option.map snd |> Option.value ~default:[]
          in
          match expected with
          | Some typ when frame = [] -> Some typ
          | Some (Array (element, dimensions)) when List.length dimensions >= List.length frame ->
              let cell = List.filteri (fun axis _ -> axis >= List.length frame) dimensions in
              if cell = [] then
                match element with Record _ | Product _ | Sum _ -> Some element | _ -> None
              else Some (Array (element, cell))
          | _ -> None
        in
        let callback =
          match known_callback with
          | None ->
              function_argument ?result:result_context env context caller e.span callback
                parameter_types
          | Some f -> (
              match f.typ with
              | Function (ps, _, _) when List.length ps = List.length parameter_types ->
                  List.iter2 (compatible e.span) ps parameter_types;
                  f
              | _ -> error e.span "rank callback has incompatible parameters")
        in
        ranked_application env e ranks callback arguments
    | Syntax.Call ({ node = Syntax.Name name; _ }, args)
      when (not (List.mem_assoc name env))
           && not (List.exists (fun (f, _, _, _, _) -> f.Syntax.name = name) runtime_interfaces) ->
        primitive env context caller e name args expected
    | Syntax.TheoremApply (name, args) ->
        named_application ~proof:true env context caller expected e name args
    | Syntax.Call
        ({ node = Syntax.Name name | Syntax.Index ({ node = Syntax.Name name; _ }, _); _ }, args)
      when not (List.mem_assoc name env) ->
        named_application ~proof:false env context caller expected e name args
    | Syntax.Call (fn, args) -> (
        let fn, loans =
          match fn.node with
          | Syntax.Name name
            when List.mem_assoc name env && Hashtbl.mem loan_functions (List.assoc name env).uid ->
              let b = lookup fn.span env name in
              ( term fn.span b.typ (Variable b),
                List.map (active fn.span) (Hashtbl.find loan_functions b.uid) )
          | _ -> (recurse fn, [])
        in
        match (fn.node, fn.typ) with
        | _, Ranked (ranks, callback_type) ->
            require e.span
              (List.length ranks = List.length args)
              "rank application needs one cell rank per argument";
            let parameters =
              match callback_type with Function (ps, _, _) -> ps | _ -> assert false
            in
            let arguments =
              List.mapi
                (fun ordinal argument ->
                  let parameter = List.nth parameters ordinal in
                  let element =
                    match (List.nth ranks ordinal, parameter) with
                    | 0, t -> t
                    | _, Array (t, _) -> t
                    | _, t -> t
                  in
                  recurse ~expected:(Array (element, [ Dynamic (fresh ()) ])) argument)
                args
            in
            let callback = term fn.span callback_type (Primitive (`RankCallback, [ fn ])) in
            ranked_application env e ranks callback arguments
        | _, Function (ts, out, row) ->
            use_row e.span caller row;
            let explicit = List.filteri (fun i _ -> i >= List.length loans) ts in
            require e.span
              (List.length explicit = List.length args)
              "lambda argument count mismatch";
            let args =
              loans @ List.map2 (fun expected argument -> recurse ~expected argument) explicit args
            in
            List.iter2 (fun t (a : term) -> compatible e.span t a.typ) ts args;
            check_resource_call env e.span ts args [] [ fn ];
            let row = Effect_row.normalize row in
            require e.span
              (Hashtbl.length frozen = 0 || row.tail = None)
              "call inside a borrow needs a known effect capture footprint";
            let instances =
              List.filter_map
                (fun (uid, _) ->
                  List.find_map (fun (_, b) -> if b.uid = uid then Some b else None) env)
                row.labels
            in
            record_resumptions e.span caller
              (List.filter (fun (b : binding) -> resumable_effect b.typ) instances);
            make out (Primitive (`Apply, fn :: args))
        | _ -> error e.span "only direct functions and explicit lambdas are callable in this subset"
        )
  and pointwise env context caller (e : Syntax.expr) label method_name args lower =
    let at = e.span in
    let first = resolve_type (List.hd args).typ in
    let shape =
      List.fold_left (fun t (a : term) -> lifted at t (resolve_type a.typ)) first (List.tl args)
    in
    let target, frame =
      match shape with
      | Array (t, ds) when candidates caller label shape = [] -> (t, Some ds)
      | t -> (t, None)
    in
    let p = protocol at label in
    let m = List.find (fun (m : Syntax.function_decl) -> m.name = method_name) p.methods in
    let typ = method_type p target m in
    let out = match typ with Function (_, out, _) -> out | _ -> assert false in
    match (choose env caller at target label method_name, frame) with
    | `Intrinsic, _ -> lower (match frame with None -> out | Some ds -> Array (out, ds))
    | _, None -> invoke env context caller at target label method_name args
    | _, Some _ ->
        let callback = dictionary env context caller at target label method_name typ in
        ranked_application env e (List.map (fun _ -> 0) args) callback args
  and dictionary ?selected env context caller at target label method_name typ =
    let ps, result =
      match typ with Function (ps, result, _) -> (ps, result) | _ -> assert false
    in
    match choose ?selected env caller at target label method_name with
    | `Parameter b -> active at b
    | `Intrinsic -> intrinsic_method at label method_name target ps result
    | `Lift item ->
        let p = protocol at label in
        let m = List.find (fun (m : Syntax.function_decl) -> m.name = method_name) p.methods in
        let callback =
          dictionary env context caller at item label method_name (method_type p item m)
        in
        let params = List.mapi (fun i ty -> bind ("$item" ^ string_of_int i) ty) ps in
        let args = List.map (fun (b : binding) -> term at b.typ (Variable b)) params in
        let body =
          ranked_application env
            (Syntax.expr at (Syntax.Name method_name))
            (List.map (fun _ -> 0) args)
            callback args
        in
        compatible at result body.typ;
        term at typ (Lambda (params, body))
    | `Module name ->
        let fn =
          function_argument ~result env context caller at (Syntax.expr at (Syntax.Name name)) ps
        in
        compatible at typ fn.typ;
        fn
  and invoke env context caller at target label method_name args =
    let p = protocol at label in
    let m =
      Evidence.unique at method_name
        (List.filter (fun (m : Syntax.function_decl) -> m.name = method_name) p.methods)
    in
    let typ = method_type p target m in
    let ps, out = match typ with Function (ps, out, _) -> (ps, out) | _ -> assert false in
    require at (List.length ps = List.length args) "method argument count mismatch";
    List.iter2 (fun t (a : term) -> compatible at t a.typ) ps args;
    let fn = dictionary env context caller at target label method_name typ in
    check_resource_call env at ps args [] [ fn ];
    term at out (Primitive (`Apply, fn :: args))
  and named_application ?provided ~proof env context caller expected (e : Syntax.expr) name args =
    let make = term e.span in
    let source, dims, parameters, result, witness = find_function e.span name in
    require e.span (Hashtbl.mem symbols name <> proof) "unknown function or theorem";
    if List.mem name syntax.models then
      require e.span
        ((!specification && not !entry_condition) || List.mem caller syntax.models)
        "model functions are available only in proofs and postconditions";
    let slots = Option.value ~default:[] (Hashtbl.find_opt dictionary_slots name) in
    let parameters = value_parameters source parameters in
    let selections = ref [] in
    let supplied_instances =
      match e.node with
      | Syntax.Name _ | Syntax.TheoremApply _ | Syntax.Call ({ node = Syntax.Name _; _ }, _) -> []
      | Syntax.Call ({ node = Syntax.Index (_, arguments); _ }, _) ->
          let arguments = match arguments.node with Syntax.Tuple xs -> xs | _ -> [ arguments ] in
          List.filter_map
            (fun (a : Syntax.expr) ->
              match a.node with
              | Syntax.Name n
                when (not (List.mem_assoc n env))
                     && List.exists
                          (fun ((pr : Syntax.provider), _, _) -> pr.module_id = n)
                          !providers ->
                  selections := n :: !selections;
                  None
              | Syntax.Name name ->
                  let b =
                    match (Host.instance name, List.assoc_opt name env) with
                    | Some host, None -> host_binding a.span host
                    | _ -> lookup a.span env name
                  in
                  require a.span
                    (match b.typ with Capability _ -> true | _ -> false)
                    "instance argument must name an effect instance";
                  Some b
              | _ -> error a.span "instance argument must name an effect instance")
            arguments
      | _ -> assert false
    in
    let formal_instances = Hashtbl.find effect_environments name in
    (* Implicit search can use known type arguments, but cannot choose the type
       of an unconstrained literal or mutate an inference variable. *)
    let anchors = Hashtbl.create 4 in
    let rec anchor formal actual =
      let many xs ys = if List.length xs = List.length ys then List.iter2 anchor xs ys in
      match (formal, resolve_type actual) with
      | TypeParameter (id, _), t when t <> Bottom -> Hashtbl.replace anchors id t
      | Array (t, _), Array (u, _) -> anchor t u
      | (Record (n, xs, _, _), Record (m, ys, _, _) | Sum (n, xs, _), Sum (m, ys, _)) when n = m ->
          many xs ys
      | Product xs, Product ys -> many xs ys
      | Function (ps, r, _), Function (qs, u, _) ->
          many ps qs;
          anchor r u
      | _ -> ()
    in
    if List.exists (fun (b : binding) -> Hashtbl.mem automatic b.uid) formal_instances then (
      Option.iter (anchor result.typ) expected;
      if List.length parameters = List.length args then
        List.iter2
          (fun (b : binding) (a : Syntax.expr) ->
            match a.node with
            | Name n -> Option.iter (fun (x : binding) -> anchor b.typ x.typ) (List.assoc_opt n env)
            | _ -> ())
          parameters args);
    let explicit_count = List.length source.instances in
    let given = List.filteri (fun i _ -> i < explicit_count) supplied_instances in
    let overrides = ref (List.filteri (fun i _ -> i >= explicit_count) supplied_instances) in
    require e.span (List.length given = explicit_count) "missing explicit effect instance";
    let supplied_instances =
      given
      @ List.filter_map
          (fun (b : binding) ->
            if Hashtbl.mem defaults b.uid then
              Some (resolve_default env e.span (Option.get (Host.instance b.name)))
            else if Hashtbl.mem automatic b.uid then
              match !overrides with
              | x :: xs ->
                  overrides := xs;
                  Some x
              | [] ->
                  let _, family = Hashtbl.find automatic b.uid in
                  let head =
                    map_type_parameters
                      (fun i n ->
                        Option.value ~default:(TypeParameter (i, n)) (Hashtbl.find_opt anchors i))
                      b.typ
                  in
                  let choices =
                    List.filter_map
                      (fun (_, (x : binding)) ->
                        match x.typ with
                        | Capability (Declared d) when d.family = family && matches_head head x.typ
                          ->
                            Some x
                        | _ -> None)
                      (Evidence.visible env)
                  in
                  let choices =
                    match choices with
                    | [] ->
                        List.filter_map
                          (fun ((_, _, f) as h) ->
                            if f = family then Some (resolve_default env e.span h) else None)
                          Host.instances
                    | xs -> xs
                  in
                  Some (Evidence.unique e.span family choices)
            else None)
          formal_instances
    in
    require e.span
      (!overrides = [] && List.length formal_instances = List.length supplied_instances)
      "function needs one explicit instance argument per instance parameter";
    require e.span
      ((not !specification) || supplied_instances = [])
      "effect instances cannot be passed in specifications";
    let instances, row_variables = fresh_arguments name in
    let instance_labels =
      List.map2
        (fun (formal : binding) (actual : binding) -> (formal.uid, (actual.uid, actual.name)))
        formal_instances supplied_instances
      @ List.map
          (fun ((uid, _, _) as host) ->
            let actual = resolve_default env e.span host in
            (uid, (actual.uid, actual.name)))
          Host.instances
    in
    let instantiate_row row =
      (* Only the declared labels are formal. The tail supplied by the
         caller already contains actual identities, even in a recursive call. *)
      Effect_row.map_labels
        (fun ((uid, _) as label) ->
          Option.value (List.assoc_opt uid instance_labels) ~default:label)
        row
      |> Effect_row.instantiate row_variables
      |> Effect_row.include_host_effects
    in
    let instantiate_types typ =
      map_effect_rows instantiate_row
        (map_type_parameters
           (fun uid n ->
             Option.value (List.assoc_opt uid instances) ~default:(TypeParameter (uid, n)))
           typ)
    in
    let formal_types = List.map (fun (b : binding) -> instantiate_types b.typ) parameters in
    if !specification && (not proof) && List.exists contains_permission formal_types then
      storage_specs := (e.span, symbol name) :: !storage_specs;
    let result_type = instantiate_types result.typ in
    List.iter2
      (fun (formal : binding) (actual : binding) ->
        compatible e.span (instantiate_types formal.typ) actual.typ)
      formal_instances supplied_instances;
    Option.iter (fun expected -> compatible e.span expected result_type) expected;
    require e.span (List.length args = List.length parameters) "function argument count mismatch";
    let args =
      match provided with
      | Some values ->
          List.iter2 (fun ty (x : term) -> compatible e.span ty x.typ) formal_types values;
          values
      | None ->
          let check expected a =
            let argument = elaborate_expr env context caller ~expected a in
            (* A named value forwards a parameter, not an aborting computation.
               Keep its arrow exact even when a parameter has type !. *)
            (match e.node with
            | Syntax.Name _ -> unify_type ~widen:true a.span expected argument.typ
            | _ -> compatible a.span expected argument.typ);
            argument
          in
          (* Defer only unresolved named adapters. This lets a later argument
             supply the type for a dictionary without reordering evaluation. *)
          List.map2
            (fun expected (a : Syntax.expr) ->
              match (a.node, resolve_type expected) with
              | Name n, Function (ps, r, _)
                when (not (List.mem_assoc n env)) && Hashtbl.mem symbols n && unresolved expected ->
                  constrain_callback a.span n ps r;
                  lazy (check expected a)
              | _ -> Lazy.from_val (check expected a))
            formal_types args
          |> List.map Lazy.force
    in
    let binding_for uid =
      match
        List.find_opt (fun (b : binding) -> b.uid = uid) (supplied_instances @ List.map snd env)
      with
      | Some _ as b -> b
      | None ->
          Option.map (host_binding e.span) (List.find_opt (fun (i, _, _) -> uid = i) Host.instances)
    in
    let effect_matches ~negative goal uid =
      match goal with
      | `Instance id -> id = uid
      | `Family ty -> (
          match binding_for uid with
          | Some b ->
              let actual = resolve_type b.typ in
              actual = ty || (negative && (matches_head ty actual || matches_head actual ty))
          | None -> negative)
    in
    let constraints id = Option.value ~default:[] (Hashtbl.find_opt effect_bounds id) in
    List.iter
      (fun (id, row) ->
        (* Evidence must hold for the final row. Unconstrained tails can
           still be unified by an enclosing application, in either order. *)
        if constraints id <> [] then Effect_row.close row;
        let row = Effect_row.normalize row in
        let inherited = match row.tail with None -> [] | Some tail -> constraints tail.id in
        let excluded = List.filter_map (fun (l, neg) -> if neg then Some l else None) inherited in
        let obligations =
          List.map
            (fun (l, neg) ->
              let label =
                match l with
                | `Instance i -> `Instance (fst (List.assoc i instance_labels))
                | `Family t -> `Family (resolve_type (instantiate_types t))
              in
              (label, neg))
            (constraints id)
        in
        let required = Option.value ~default:Effect_row.empty (Hashtbl.find_opt lower_bounds id) in
        let members =
          List.map (fun (uid, _) -> `Instance uid) (row.labels @ (instantiate_row required).labels)
          @ List.filter_map (fun (l, neg) -> if neg then None else Some l) inherited
        in
        List.iter
          (fun (l, neg) ->
            let matches goal member =
              match member with
              | `Instance uid -> effect_matches ~negative:neg goal uid
              | `Family _ -> member = goal
            in
            let describe = function `Instance _ -> "effect instance" | `Family t -> type_name t in
            Evidence.prove e.span ~matches ~describe
              { members; excluded; closed = row.tail = None }
              (if neg then Lacks l else Has l))
          obligations)
      row_variables;
    let execution_row = instantiate_row (Hashtbl.find function_rows name) in
    use_row e.span caller execution_row;
    check_resource_call ~observation:true env e.span formal_types args supplied_instances [];
    record_resumptions e.span caller
      (List.filter_map
         (fun ((_formal : binding), (actual : binding)) ->
           if resumable_effect actual.typ then Some actual else None)
         (List.combine formal_instances supplied_instances));
    let substitutions = ref [] in
    List.iter2
      (fun typ (a : term) ->
        compatible e.span typ a.typ;
        match_dimensions e.span substitutions (resolve_type typ) a.typ)
      formal_types args;
    List.iter
      (fun (_, t) ->
        ignore
          (map_type_parameters
             (fun uid n ->
               require e.span
                 (not (Hashtbl.mem inference uid && Hashtbl.find inference uid = None))
                 "cannot infer a function type argument; supply a type through context";
               TypeParameter (uid, n))
             (resolve_type t)))
      instances;
    List.iter
      (fun (d : binding) ->
        require e.span
          (List.mem_assoc d.uid !substitutions)
          "cannot infer an unused dimension parameter")
      dims;
    let rec instantiate = function
      | Array (s, ds) ->
          Array
            ( instantiate s,
              List.map
                (function
                  | Symbol (uid, _) as d -> (
                      match witness with
                      | Some w when w.uid = uid -> Dynamic (fresh ())
                      | _ -> Option.value (List.assoc_opt uid !substitutions) ~default:d)
                  | d -> d)
                ds )
      | Product ts -> Product (List.map instantiate ts)
      | Record (n, args, ds, fields) ->
          let ds =
            List.map
              (function
                | Symbol (uid, _) as d ->
                    Option.value (List.assoc_opt uid !substitutions) ~default:d
                | d -> d)
              ds
          in
          Record
            (n, List.map instantiate args, ds, List.map (fun (n, t) -> (n, instantiate t)) fields)
      | Sum (n, args, variants) ->
          Sum
            ( n,
              List.map instantiate args,
              List.map (fun (n, t) -> (n, Option.map instantiate t)) variants )
      | Function (ps, r, row) -> Function (List.map instantiate ps, instantiate r, row)
      | Ranked (rs, t) -> Ranked (rs, instantiate t)
      | t -> t
    in
    let out = instantiate (resolve_type result_type) in
    let actual t = instantiate (resolve_type (instantiate_types t)) in
    List.iter
      (fun (_, t) ->
        match t with
        | TypeParameter (id, _) ->
            List.iter
              (fun (label, lacks) ->
                if lacks then
                  Evidence.prove e.span ~matches:( = ) ~describe:Fun.id
                    (type_row caller (actual t))
                    (Lacks label))
              (Option.value ~default:[] (Hashtbl.find_opt type_bounds id))
        | _ -> ())
      (Hashtbl.find type_environments name);
    let used = ref [] in
    let dictionaries =
      List.map
        (fun ((b : binding), target, label, method_name) ->
          let target = actual target in
          let alternatives =
            List.filter
              (fun m ->
                List.exists
                  (fun ((pr : Syntax.provider), _) -> pr.module_id = m)
                  (candidates caller label target))
              !selections
          in
          let selected =
            match alternatives with [] -> None | ms -> Some (Evidence.unique e.span label ms)
          in
          used := alternatives @ !used;
          dictionary ?selected env context caller e.span target label method_name (actual b.typ))
        slots
    in
    require e.span
      (List.for_all (fun m -> List.mem m !used) !selections)
      "unused implicit module argument";
    let args = args @ dictionaries in
    let expected_arguments =
      List.map (fun typ -> instantiate (resolve_type typ)) formal_types
      @ List.map (fun (x : term) -> x.typ) dictionaries
    in
    if !specification && (not proof) && Syntax.promises_safe_termination source then
      List.iter2
        (fun expected argument ->
          require argument.span
            (shapes_established expected (resolve_type argument.typ))
            "total specification call requires established argument shapes")
        expected_arguments args;
    let call = make out (if proof then ProofApply (name, args) else Call (symbol name, args)) in
    if not proof then call_effects := (call.id, execution_row) :: !call_effects;
    if (not proof) && ((not !specification) || !entry_condition) then
      calls :=
        {
          call_id = call.id;
          at = e.span;
          caller = symbol caller;
          callee = symbol source.name;
          arguments = args;
          context;
        }
        :: !calls;
    if proof then theorem_calls := (call.id, (name, instances, args)) :: !theorem_calls;
    typed_calls := (call.id, expected_arguments) :: !typed_calls;
    call_substitutions := (call.id, (instances, !substitutions)) :: !call_substitutions;
    instance_calls := (call.id, supplied_instances) :: !instance_calls;
    call
  and ranked_application env e ranks callback arguments =
    let make typ node = term e.Syntax.span typ node in
    let cells_and_frames =
      List.map2
        (fun rank (x : term) ->
          let scalar, ds = match x.typ with Array (s, ds) -> (s, ds) | t -> (t, []) in
          require x.span (rank <= List.length ds) "cell rank exceeds argument rank";
          let frame = List.filteri (fun i _ -> i < List.length ds - rank) ds in
          let cell = List.filteri (fun i _ -> i >= List.length ds - rank) ds in
          ((if rank = 0 then scalar else Array (scalar, cell)), frame))
        ranks arguments
    in
    let frame =
      List.fold_left
        (fun before (_, next) ->
          if next = [] then before
          else if before = [] then next
          else (
            compatible e.span
              (Array (Scalar Syntax.Unit, before))
              (Array (Scalar Syntax.Unit, next));
            before))
        [] cells_and_frames
    in
    let parameter_types = List.map fst cells_and_frames in
    let parameters =
      match callback.typ with
      | Function (ps, _, row) ->
          unify_rows ~widen:true e.span Effect_row.unknown row;
          ps
      | _ -> assert false
    in
    require e.span
      (not (List.exists contains_permission parameters))
      "rank callbacks require value parameters, not resource permissions";
    require e.span
      (List.length parameters = List.length parameter_types)
      "rank callback has incompatible parameters";
    List.iter2 (compatible e.span) parameters parameter_types;
    let cell_result =
      match callback.typ with Function (_, result, _) -> result | _ -> assert false
    in
    let result =
      match cell_result with
      | Scalar s -> if frame = [] then Scalar s else Array (Scalar s, frame)
      | Array (s, ds) ->
          List.iter
            (function
              | Known _ -> ()
              | Symbol (uid, _) ->
                  require e.span
                    (List.exists
                       (fun (_, (b : binding)) ->
                         b.uid = uid && (not b.mutable_) && b.typ = Scalar Syntax.Nat)
                       env)
                    "rank result shape must use stable outer dimensions"
              | Dynamic _ -> error e.span "rank callback needs a uniform declared result shape")
            ds;
          Array (s, frame @ ds)
      | t -> if frame = [] then t else Array (t, frame)
    in
    guard e.span "rank frame agreement, cell shapes, callback domain, and result allocation";
    make result (Rank (ranks, callback, arguments))
  and primitive env context caller e spelling args expected =
    let builtin, extent =
      match (Operator.builtin_of_name spelling, List.assoc_opt spelling Syntax.forwarders) with
      | Some op, _ -> (op, false)
      | None, Some definition -> definition
      | _ -> error e.Syntax.span "unsupported primitive %s" spelling
    in
    let name = (builtin :> Operator.primitive) in
    let descriptor = Operator.describe builtin in
    let arity = descriptor.arity - Bool.to_int extent in
    if List.length args <> arity then error e.span "%s expects %d arguments" spelling arity;
    if extent && name <> `VisitsWithin then error e.span "unsupported implicit dimension";
    let make = term e.Syntax.span in
    let infer_arg ?expected x = elaborate_expr env context caller ?expected x in
    let vector x =
      match x.typ with Array (s, [ _ ]) -> s | _ -> error x.span "%s requires a vector" spelling
    in
    let unary ?expected f =
      let x = infer_arg ?expected (List.hd args) in
      f x
    in
    let arithmetic_context =
      match expected with
      | Some (Scalar s) when numeric s -> Some (Array (Scalar s, [ Dynamic (fresh ()) ]))
      | Some (Array _ as t) -> Some t
      | _ -> None
    in
    let explicit_shape shape =
      match shape.node with
      | Vector xs ->
          List.map
            (fun (x : term) ->
              match x.node with
              | Number n -> Known n
              | Variable b when not b.mutable_ -> Symbol (b.uid, b.name)
              | _ -> Dynamic (fresh ()))
            xs
      | _ -> error shape.span "array construction needs an explicit shape vector"
    in
    match name with
    | `Rank ->
        let cell_rank (rank : Syntax.expr) =
          match rank.node with
          | Syntax.Number n when Z.sign n >= 0 && Z.fits_int n -> Z.to_int n
          | _ -> error rank.span "cell ranks must be nonnegative integer constants"
        in
        let ranks =
          match (List.nth args 1).node with
          | Syntax.Tuple xs -> List.map cell_rank xs
          | _ -> [ cell_rank (List.nth args 1) ]
        in
        let callback_source = List.hd args in
        let callback =
          match expected with
          | Some (Ranked (wanted, Function (parameters, result, _))) ->
              require e.span (wanted = ranks) "ranked interface has different cell ranks";
              function_argument ~result env context caller e.span callback_source parameters
          | _ -> (
              match callback_source.node with
              | Syntax.Name name when not (List.mem_assoc name env) -> (
                  match
                    List.find_opt
                      (fun (source, _, _, _, _) -> source.Syntax.name = name)
                      runtime_interfaces
                  with
                  | Some (source, _, parameters, _, _)
                    when source.type_parameters = [] && source.dimensions = [] ->
                      function_argument env context caller e.span callback_source
                        (List.map (fun (b : binding) -> b.typ) parameters)
                  | _ ->
                      error callback_source.span
                        "stored rank of a standard or generic function needs a Ranked interface")
              | _ -> infer_arg callback_source)
        in
        (match callback.typ with
        | Function (parameters, _, row)
          when List.length parameters = List.length ranks && ranks <> [] ->
            unify_rows ~widen:true e.span Effect_row.unknown row;
            List.iter2
              (fun rank parameter ->
                require e.span
                  (if rank = 0 then true
                   else match parameter with Array (_, ds) -> List.length ds = rank | _ -> false)
                  "ranked callback must match its declared cell rank")
              ranks parameters
        | _ -> error e.span "rank needs a pure callback arrow and one rank per parameter");
        guard ~fault:false e.span "ranked callback value construction";
        make (Ranked (ranks, callback.typ)) (Primitive (`RankValue, [ callback ]))
    | `RankOf ->
        unary (fun x ->
            (match x.typ with Array _ -> () | _ -> error x.span "rankOf needs an array");
            make (Scalar Syntax.Nat) (Primitive (name, [ x ])))
    | `Update ->
        let x = infer_arg ?expected (List.nth args 0) in
        let scalar, dimensions =
          match x.typ with Array (s, ds) -> (s, ds) | _ -> error x.span "update needs an array"
        in
        let index = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
        let valid =
          match (dimensions, index.typ) with
          | [ _ ], Scalar s -> numeric s
          | [], Scalar Syntax.Unit -> true
          | ds, Product ts ->
              List.length ds = List.length ts
              && List.for_all (function Scalar s -> numeric s | _ -> false) ts
          | _ -> false
        in
        require index.span valid "update needs a scalar vector index or one coordinate per axis";
        let value = infer_arg ~expected:scalar (List.nth args 2) in
        compatible value.span scalar value.typ;
        guard e.span "update coordinate bounds and value allocation";
        make x.typ (Primitive (name, [ x; index; value ]))
    | `Scatter ->
        let x = infer_arg ?expected (List.nth args 0) in
        let scalar, dimensions =
          match x.typ with Array (t, ds) -> (t, ds) | _ -> error x.span "scatter needs an array"
        in
        let coordinate =
          match dimensions with
          | [] -> unit
          | [ _ ] -> Scalar Syntax.Nat
          | ds -> Product (List.map (fun _ -> Scalar Syntax.Nat) ds)
        in
        let indices =
          infer_arg ~expected:(Array (coordinate, [ Dynamic (fresh ()) ])) (List.nth args 1)
        in
        let index_element, index_shape =
          match indices.typ with
          | Array (t, ds) -> (t, ds)
          | _ -> error indices.span "scatter indices must be an array of coordinates"
        in
        compatible indices.span coordinate index_element;
        let values = infer_arg ~expected:(Array (scalar, index_shape)) (List.nth args 2) in
        compatible values.span (Array (scalar, index_shape)) values.typ;
        guard e.span "scatter shape, bounds, unique indices, and value allocation";
        make x.typ (Primitive (name, [ x; indices; values ]))
    | `Select ->
        let mask =
          infer_arg ~expected:(Array (Scalar Syntax.Bool, [ Dynamic (fresh ()) ])) (List.nth args 0)
        in
        require mask.span (element mask.typ = Some Syntax.Bool) "select mask needs Bool elements";
        let yes = infer_arg ?expected (List.nth args 1) in
        let scalar = match yes.typ with Array (s, _) -> s | t -> t in
        let no =
          infer_arg
            ~expected:
              (match yes.typ with
              | Array _ -> yes.typ
              | _ -> Array (scalar, [ Dynamic (fresh ()) ]))
            (List.nth args 2)
        in
        let alternatives = lifted e.span yes.typ no.typ in
        let result =
          match mask.typ with
          | Scalar Syntax.Bool -> alternatives
          | Array (Scalar Syntax.Bool, ds) -> lifted e.span (Array (scalar, ds)) alternatives
          | _ -> assert false
        in
        guard e.span "select shape and result allocation";
        make result (Primitive (name, [ mask; yes; no ]))
    | `Tabulate ->
        let shape =
          infer_arg ~expected:(Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])) (List.nth args 0)
        in
        require shape.span (vector shape = Scalar Syntax.Nat) "tabulate shape needs Nat dimensions";
        let dimensions = explicit_shape shape in
        let index_type =
          match dimensions with
          | [ _ ] -> Scalar Syntax.Nat
          | [] -> unit
          | ds -> Product (List.map (fun _ -> Scalar Syntax.Nat) ds)
        in
        let callback =
          function_argument
            ?result:(Option.bind expected array_element)
            env context caller e.span (List.nth args 1) [ index_type ]
        in
        let scalar = match callback.typ with Function (_, s, _) -> s | _ -> assert false in
        guard e.span "tabulate shape product, initialized construction, and callback domain";
        make (Array (scalar, dimensions)) (Primitive (name, [ shape; callback ]))
    | `Transpose ->
        let input_expected =
          Option.map
            (function
              | Array (element, dimensions) -> Array (element, List.rev dimensions) | t -> t)
            expected
        in
        unary ?expected:input_expected (fun x ->
            let scalar, dimensions =
              match x.typ with
              | Array (s, ds) -> (s, ds)
              | _ -> error e.span "transpose requires an array"
            in
            guard ~fault:false e.span "transpose allocation";
            make (Array (scalar, List.rev dimensions)) (Primitive (name, [ x ])))
    | `PermuteAxes ->
        let order =
          infer_arg ~expected:(Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])) (List.hd args)
        in
        let axes =
          match order.node with
          | Vector xs ->
              List.map
                (fun x ->
                  match x.node with
                  | Number n when Z.fits_int n -> Z.to_int n
                  | _ -> error x.span "axis order must be a constant vector")
                xs
          | _ -> error order.span "axis order must be a constant vector"
        in
        require order.span
          (List.sort compare axes = List.init (List.length axes) Fun.id)
          "axis order must be a permutation of the input axes";
        let input_expected =
          Option.map
            (function
              | Array (element, dimensions) when List.length dimensions = List.length axes ->
                  let inverse =
                    List.init (List.length axes) (fun axis ->
                        List.combine axes dimensions |> List.assoc axis)
                  in
                  Array (element, inverse)
              | t -> t)
            expected
        in
        let x = infer_arg ?expected:input_expected (List.nth args 1) in
        let scalar, dimensions =
          match x.typ with
          | Array (s, ds) -> (s, ds)
          | _ -> error e.span "permuteAxes requires an array"
        in
        require order.span
          (List.sort compare axes = List.init (List.length dimensions) Fun.id)
          "axis order must be a permutation of the input axes";
        guard ~fault:false e.span "axis permutation allocation";
        make (Array (scalar, List.map (List.nth dimensions) axes)) (Primitive (name, [ order; x ]))
    | `Reshape ->
        let shape =
          infer_arg ~expected:(Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])) (List.hd args)
        in
        let dims =
          match shape.node with
          | Vector xs ->
              List.map
                (fun x ->
                  match x.node with
                  | Number n -> Known n
                  | Variable b when not b.mutable_ -> Symbol (b.uid, b.name)
                  | Variable _ -> Dynamic (fresh ())
                  | _ -> error x.span "reshape dimensions must be constants or stable Nat values")
                xs
          | _ -> error e.span "reshape needs an explicit shape vector"
        in
        let input_expected =
          match expected with
          | Some (Array (s, _)) -> Some (Array (s, [ Dynamic (fresh ()) ]))
          | _ -> None
        in
        let x = infer_arg ?expected:input_expected (List.nth args 1) in
        let s = vector x in
        guard e.span "reshape element count and allocation";
        make (Array (s, dims)) (Primitive (name, [ shape; x ]))
    | `Shape ->
        unary (fun x ->
            let ds =
              match x.typ with Array (_, ds) -> ds | _ -> error e.span "shape needs an array"
            in
            guard ~fault:false e.span "shape vector allocation";
            make
              (Array (Scalar Syntax.Nat, [ Known (Z.of_int (List.length ds)) ]))
              (Primitive (name, [ x ])))
    | `TryAppend | `BufferReserve | `BufferTruncate | `BufferValues | `BufferLength
    | `BufferCapacity ->
        require e.span
          ((not !specification) || List.mem name [ `BufferLength; `BufferCapacity; `BufferValues ])
          "buffer mutation cannot occur in a specification";
        let buffer = infer_arg (List.hd args) in
        let scalar =
          match (buffer.typ, buffer.node) with
          | Storage (s, Owner), Variable _ -> s
          | _ -> error e.span "buffer operation requires its scoped resource binding"
        in
        let arguments =
          match name with
          | `TryAppend ->
              let values =
                infer_arg ~expected:(Array (scalar, [ Dynamic (fresh ()) ])) (List.nth args 1)
              in
              (match values.typ with
              | Array (s, [ _ ]) when s = scalar -> ()
              | _ -> error e.span "tryAppend requires a vector with the buffer element type");
              [ buffer; values ]
          | `BufferReserve ->
              let capacity = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
              compatible capacity.span (Scalar Syntax.Nat) capacity.typ;
              guard ~fault:false e.span "buffer reserve allocation and initialized-prefix copy";
              [ buffer; capacity ]
          | `BufferTruncate ->
              let length = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
              compatible length.span (Scalar Syntax.Nat) length.typ;
              guard e.span "buffer truncate initialized-prefix boundary";
              [ buffer; length ]
          | _ -> [ buffer ]
        in
        let result =
          match name with
          | `TryAppend -> bool
          | `BufferReserve | `BufferTruncate -> unit
          | `BufferValues ->
              guard ~fault:false e.span "buffer snapshot allocation";
              Array (scalar, [ Dynamic (fresh ()) ])
          | _ -> Scalar Syntax.Nat
        in
        make result (Primitive (name, arguments))
    | `ViewWrite ->
        require e.span (not !specification) "view writes need an execution state";
        let view = infer_arg (List.hd args) in
        let scalar =
          match view.typ with
          | Storage (s, Interval (_, _)) -> s
          | _ -> error e.span "viewWrite needs an exclusive borrowed slice"
        in
        let index = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
        compatible index.span (Scalar Syntax.Nat) index.typ;
        let value = infer_arg ~expected:scalar (List.nth args 2) in
        compatible value.span scalar value.typ;
        guard e.span "view index bounds before write";
        make unit (Primitive (name, [ view; index; value ]))
    | `Fill ->
        require e.span (not !specification) "view writes need an execution state";
        let view = infer_arg (List.hd args) in
        let s =
          match view.typ with
          | Storage (s, Interval (_, _)) -> s
          | _ -> error e.span "fill needs an exclusive borrowed slice"
        in
        let value = infer_arg ~expected:s (List.nth args 1) in
        compatible value.span s value.typ;
        make unit (Primitive (name, [ view; value ]))
    | `Values | `ViewLength ->
        unary (fun view ->
            let s =
              match view.typ with
              | Storage (s, Interval (_, _)) -> s
              | _ -> error e.span "%s needs a borrowed slice" spelling
            in
            let typ =
              if name = `ViewLength then Scalar Syntax.Nat
              else (
                guard ~fault:false e.span "slice snapshot allocation";
                Array (s, [ Dynamic (fresh ()) ]))
            in
            make typ (Primitive (name, [ view ])))
    | `Independent -> (
        let xs = List.map infer_arg args in
        match ((List.hd xs).typ, (List.nth xs 1).typ) with
        | Storage (_, Interval (a, left)), Storage (_, Interval (b, right))
          when a = b && Storage.separate left right ->
            make bool (Primitive (name, xs))
        | _ -> error e.span "independence requires disjoint paths in one borrow tree")
    | `Sum | `Product | `Minimum | `Maximum | `Sums | `Grade | `Sort | `Sorted ->
        let context_hint =
          match name with `Grade | `Sorted -> None | `Sort -> expected | _ -> arithmetic_context
        in
        unary ?expected:context_hint (fun x ->
            let item = vector x in
            let library =
              List.find (fun (f : Syntax.function_decl) -> f.name = spelling) Syntax.constrained
            in
            let direct =
              List.for_all
                (fun (bound : Syntax.bound) ->
                  let label = match bound.label with Named (n, []) -> n | _ -> assert false in
                  let p = protocol e.span label in
                  choose env caller e.span item label (List.hd p.methods).name = `Intrinsic)
                library.bounds
            in
            if direct then (
              let out =
                match name with
                | `Grade -> Array (Scalar Syntax.Nat, dimensions_of x.typ)
                | `Sorted -> bool
                | `Sums | `Sort -> x.typ
                | _ -> item
              in
              if name <> `Sorted then guard e.span "vector operation domain and allocation";
              make out (Primitive (name, [ x ])))
            else
              let name = "$library$" ^ spelling in
              if not (Hashtbl.mem interfaces name) then raise (Need_library { library with name });
              named_application ~provided:[ x ] ~proof:false env context caller expected e name args)
    | `All | `Any ->
        unary
          ~expected:(Array (Scalar Syntax.Bool, [ Dynamic (fresh ()) ]))
          (fun x ->
            require e.span
              (vector x = Scalar Syntax.Bool)
              "boolean reduction requires Bool elements";
            make bool (Primitive (name, [ x ])))
    | `Size ->
        unary (fun x ->
            (match x.typ with Array _ -> () | _ -> error e.span "size needs an array");
            make (Scalar Syntax.Nat) (Primitive (`Size, [ x ])))
    | `Iota ->
        unary ~expected:(Scalar Syntax.Nat) (fun x ->
            compatible x.span (Scalar Syntax.Nat) x.typ;
            guard ~fault:false e.span "iota allocation";
            let d =
              match x.node with
              | Number n -> Known n
              | Variable b when not b.mutable_ -> Symbol (b.uid, b.name)
              | Variable _ -> Dynamic (fresh ())
              | _ -> Dynamic (fresh ())
            in
            make (Array (Scalar Syntax.Nat, [ d ])) (Primitive (name, [ x ])))
    | `Reverse ->
        unary ?expected (fun x ->
            ignore (vector x);
            guard ~fault:false e.span "array allocation";
            make x.typ (Primitive (name, [ x ])))
    | `OrbitAt | `VisitsWithin ->
        let table =
          infer_arg ~expected:(Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])) (List.hd args)
        in
        require table.span (vector table = Scalar Syntax.Nat) "finite iteration needs a Nat vector";
        let indices =
          List.map
            (fun arg ->
              let index = infer_arg ~expected:(Scalar Syntax.Nat) arg in
              compatible index.span (Scalar Syntax.Nat) index.typ;
              index)
            (List.tl args)
        in
        guard e.span "finite self-map and index bounds before iteration";
        make
          (if name = `OrbitAt then Scalar Syntax.Nat else bool)
          (Primitive (name, table :: indices))
    | `Compress ->
        let mask = infer_arg (List.nth args 0) in
        let input_expected =
          match expected with
          | Some (Array (element, [ _ ])) -> Some (Array (element, [ Dynamic (fresh ()) ]))
          | _ -> None
        in
        let x = infer_arg ?expected:input_expected (List.nth args 1) in
        require e.span (vector mask = Scalar Syntax.Bool) "compress mask must be Bool";
        ignore (vector x);
        compatible e.span (Array (Scalar Syntax.Bool, dimensions_of x.typ)) mask.typ;
        guard e.span "compress shape and allocation";
        make (Array (vector x, [ Dynamic (fresh ()) ])) (Primitive (name, [ mask; x ]))
    | `Max | `Min | `Add | `Sub | `Mul | `Eq ->
        let expected =
          match ((List.nth args 0).Syntax.node, (List.nth args 1).Syntax.node) with
          | Syntax.Number _, Syntax.Name name when List.mem_assoc name env ->
              Some (lookup e.span env name).typ
          | _ when name = `Eq -> None
          | _ -> expected
        in
        let a = infer_arg ?expected (List.nth args 0) in
        let hint = match a.typ with Array (t, _) -> t | t -> t in
        let b = infer_arg ~expected:hint (List.nth args 1) in
        let label, method_name =
          match name with
          | `Max -> ("Max", "max")
          | `Min -> ("Min", "min")
          | `Add -> ("Add", "add")
          | `Sub -> ("Sub", "sub")
          | `Mul -> ("Mul", "mul")
          | `Eq -> ("Eq", "equal")
          | _ -> assert false
        in
        pointwise env context caller e label method_name [ a; b ] (fun out ->
            guard e.span "lifted operation domain and allocation";
            make out (Primitive (name, [ a; b ])))
    | `Take | `Drop ->
        let k = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 0) in
        compatible e.span (Scalar Syntax.Nat) k.typ;
        let x = infer_arg ?expected (List.nth args 1) in
        let s = vector x in
        guard e.span "slice bounds and allocation";
        make (Array (s, [ Dynamic (fresh ()) ])) (Primitive (name, [ k; x ]))
    | `Concat ->
        let b = infer_arg ?expected (List.nth args 1) in
        let a = infer_arg ~expected:b.typ (List.nth args 0) in
        let s = vector a in
        compatible e.span s (vector b);
        guard ~fault:false e.span "concat allocation";
        make (Array (s, [ Dynamic (fresh ()) ])) (Primitive (name, [ a; b ]))
    | `Map ->
        let input_expected =
          match (List.hd args).Syntax.node with
          | Syntax.Lambda ([ (_, Some t) ], _) ->
              Some (Array (translate_local caller env e.span t, [ Dynamic (fresh ()) ]))
          | _ -> None
        in
        let x = infer_arg ?expected:input_expected (List.nth args 1) in
        let s = vector x in
        let f =
          function_argument
            ?result:(Option.bind expected array_element)
            env context caller e.span (List.hd args) [ s ]
        in
        total_callbacks := (f, [ s ], None) :: !total_callbacks;
        let out = match f.typ with Function (_, s, _) -> s | _ -> assert false in
        guard ~fault:false e.span "map allocation";
        make (Array (out, dimensions_of x.typ)) (Primitive (name, [ f; x ]))
    | `Foldl | `Foldr | `Scanl ->
        let seed_expected =
          if name = `Scanl then Option.bind expected array_element else expected
        in
        let seed = infer_arg ?expected:seed_expected (List.nth args 1) in
        let x =
          let expected =
            Option.map
              (fun scalar -> Array (Scalar scalar, [ Dynamic (fresh ()) ]))
              (element seed.typ)
          in
          infer_arg ?expected (List.nth args 2)
        in
        let s = vector x in
        let ts = if name = `Foldr then [ s; seed.typ ] else [ seed.typ; s ] in
        let f = function_argument env context caller e.span (List.hd args) ts in
        (match f.typ with
        | Function (_, out, _) -> compatible e.span seed.typ out
        | _ -> assert false);
        guard e.span "fold arithmetic and allocation";
        let result = if name = `Scanl then Array (seed.typ, [ Dynamic (fresh ()) ]) else seed.typ in
        make result (Primitive (name, [ f; seed; x ]))
    | `ToInteger ->
        unary (fun x ->
            pointwise env context caller e "ToInteger" "toInteger" [ x ] (fun out ->
                make out (Primitive (name, [ x ]))))
    | `BoolNot ->
        unary (fun x ->
            require e.span (element x.typ = Some Syntax.Bool) "boolNot requires Bool";
            make x.typ (Primitive (name, [ x ])))
    | `BoolAnd | `BoolOr ->
        let xs = List.map infer_arg args in
        let a = List.hd xs and b = List.nth xs 1 in
        require e.span
          (element a.typ = Some Syntax.Bool && element b.typ = Some Syntax.Bool)
          "boolean array operation requires Bool";
        make (lifted e.span a.typ b.typ) (Primitive (name, xs))
    | `CheckedNat | `Apply | `ViewAt | `RankCallback | `RankValue -> assert false
  and variant env context caller e expected name payload =
    let declaration = Option.get (find_variant name) in
    require e.Syntax.span
      (representation_access caller declaration.sum_name)
      "opaque sum construction requires its defining module";
    let typ =
      match expected with
      | Some (Sum (n, _, _) as t) when n = declaration.sum_name -> t
      | _ ->
          require e.Syntax.span
            (declaration.type_parameters = [])
            "generic constructor needs an expected sum type";
          translate_local caller env e.span (Syntax.Named (declaration.sum_name, []))
    in
    let variants = match typ with Sum (_, _, vs) -> vs | _ -> assert false in
    let wanted = List.assoc name variants in
    require e.span
      (Option.is_some wanted = Option.is_some payload)
      "constructor has the wrong payload arity";
    let payload =
      Option.map
        (fun x ->
          let t = check_expr env context caller (Option.get wanted) x in
          require t.span
            (not (contains_permission t.typ))
            "resource permissions cannot be stored in a sum";
          t)
        payload
    in
    let substitutions = ref [] in
    (match (wanted, payload) with
    | Some t, Some x -> match_dimensions e.span substitutions t x.typ
    | _ -> ());
    let typ = resolve_dimensions env substitutions typ in
    guard e.span "sum construction allocation and payload shape";
    term e.span (resolve_type typ) (Variant (name, payload))
  and function_argument ?result env context caller at e parameters =
    match e.Syntax.node with
    | Syntax.Name name
      when Operator.is_callback name
           && (not (Hashtbl.mem symbols name))
           && not (List.mem_assoc name env) ->
        let ps = List.mapi (fun i ty -> bind ("$arg" ^ string_of_int i) ty) parameters in
        let args = List.map (fun b -> Syntax.expr at (Syntax.Name b.name)) ps in
        let call = Syntax.expr at (Syntax.Call (Syntax.expr at (Syntax.Name name), args)) in
        let body =
          elaborate_expr
            (List.map (fun b -> (b.name, b)) ps @ env)
            context caller ?expected:result call
        in
        term at (Function (parameters, body.typ, Effect_row.empty)) (Lambda (ps, body))
    | _ -> (
        (match e.node with
        | Syntax.Name n when Hashtbl.mem symbols n && not (List.mem_assoc n env) ->
            let source, _, _, _, _ = find_function at n in
            require at
              (List.for_all (fun n -> Option.is_some (Effect_row.intrinsic_name n)) source.effects
              && source.effect_tail = None)
              "array callbacks cannot perform external effects";
            require at
              (not
                 (List.exists
                    (fun (_, ty) -> match ty with Syntax.Borrowed _ -> true | _ -> false)
                    source.parameters))
              "array callbacks require value parameters"
        | _ -> ());
        let expected = Option.map (fun r -> Function (parameters, r, Effect_row.unknown)) result in
        let f = elaborate_expr env context caller ~parameters ?expected e in
        match f.typ with
        | Function (ps, _, row) when List.length ps = List.length parameters ->
            unify_rows ~widen:true at Effect_row.unknown row;
            List.iter2 (compatible at) ps parameters;
            f
        | _ -> error at "function argument has incompatible type")
  and check_block caller requires return_type register_result =
    let rec check env context stmts =
      match stmts with
      | [] -> ([], env)
      | { Syntax.statement = Loan (name, { node = Tuple fields; _ }); span } :: rest ->
          require span ((not !specification) && fields <> []) "expected a nonempty storage package";
          let args = List.map (synth env context caller) fields in
          let resources =
            List.map
              (fun x ->
                match x.node with
                | Variable ({ typ = Storage _; _ } as b) -> b
                | _ -> error span "storage package fields must be direct permissions")
              args
          in
          let types = List.map (fun (b : binding) -> b.typ) resources in
          check_resource_call env span types args [] [];
          let b = bind name (Product types) in
          Hashtbl.add packages b.uid resources;
          check ((name, b) :: env) context rest
      | (s : Syntax.stmt) :: rest ->
          let operation, env', context' =
            match s.statement with
            | Syntax.Loan (name, ({ node = Lambda _; _ } as x)) ->
                require s.span (not !specification) "loan cannot occur in a specification";
                let loan = ref [] in
                let x = elaborate_expr env context caller ~loan x in
                let b = bind name x.typ in
                Hashtbl.add loan_functions b.uid !loan;
                Hashtbl.replace immutable_values b.uid x;
                (Bind (b, x), (name, b) :: env, requires)
            | Syntax.Loan _ -> error s.span "a loan requires a tuple of permissions or a lambda"
            | Syntax.Let (mutable_, name, annotation, x) ->
                let expected = Option.map (translate_local caller env s.span) annotation in
                let x = contextual env context caller expected x in
                require s.span
                  (not (contains_permission x.typ))
                  "borrowed permissions cannot be copied into a value";
                let generalize = (not mutable_) && annotation = None && generalizable x in
                let b = bind ~mutable_ name (close_rows (Option.value expected ~default:x.typ)) in
                if generalize then Hashtbl.add row_schemes b.uid ();
                if not mutable_ then Hashtbl.replace immutable_values b.uid x;
                let context =
                  if term_has_effects x then requires
                  else if mutable_ then context
                  else
                    term s.span bool (Binary (`Equal, term s.span b.typ (Variable b), x)) :: context
                in
                (Bind (b, x), (name, b) :: env, context)
            | Syntax.Unpack (witness, name, x) ->
                require s.span (witness <> name)
                  "existential witness and value must have distinct names";
                let x = synth env context caller x in
                let scalar =
                  match x.typ with
                  | Array (s, [ _ ]) -> s
                  | _ -> error s.span "unpack requires a vector result"
                in
                let witness = bind witness (Scalar Syntax.Nat) in
                let value = bind name (Array (scalar, [ Symbol (witness.uid, witness.name) ])) in
                ( Unpack (witness, value, x),
                  (value.name, value) :: (witness.name, witness) :: env,
                  context )
            | Syntax.Assign (name, x) ->
                let b = lookup s.span env name in
                require s.span b.mutable_ "assignment requires a mutable location";
                let x = check_expr env context caller b.typ x in
                (match b.typ with
                | Array (_, [ Dynamic _ ]) -> guard s.span "assignment preserves vector length"
                | _ -> ());
                (Set (b, x), env, requires)
            | Syntax.Return x ->
                let expected = return_type () in
                let x = contextual env context caller expected x in
                require s.span
                  (not (contains_permission x.typ))
                  "borrowed permissions cannot escape through a return value";
                register_result x.typ;
                (Return x, env, context)
            | Syntax.Assert x ->
                let x = check_expr env context caller bool x in
                (* Assertions remain checked at runtime; their success edge supplies the fact. *)
                guard s.span "assertion";
                (Assert x, env, if term_has_effects x then requires else x :: context)
            | Syntax.HaveProof (claim, reference) ->
                let user =
                  List.exists
                    (fun (t : Syntax.theorem) -> t.theorem_name = reference.lemma)
                    syntax.theorems
                in
                require reference.at
                  (user || Proof_rule.builtin reference.lemma = Some Automatic)
                  "unknown proof rule or theorem";
                let claim, application =
                  in_specification (fun () ->
                      let claim = check_expr env context caller bool claim in
                      let application =
                        match reference.arguments with
                        | Some arguments when user ->
                            Some
                              (elaborate_expr env context caller ~expected:bool
                                 (Syntax.expr reference.at
                                    (Syntax.TheoremApply (reference.lemma, arguments))))
                        | Some _ -> error reference.at "builtin proof rules take no arguments"
                        | None -> None
                      in
                      (claim, application))
                in
                let application =
                  Option.map (fun application -> proof_application application.id) application
                in
                proof_obligations :=
                  { at = s.span; caller = symbol caller; claim } :: !proof_obligations;
                (Have (claim, reference, application), env, claim :: context)
            | Syntax.HaveBlock (claim, commands) ->
                let formulas = ref [] and applications = ref [] in
                let typed ?expected context expression =
                  let value = elaborate_expr env context caller ?expected expression in
                  Option.iter (fun typ -> compatible expression.span typ value.typ) expected;
                  formulas := (expression, value) :: !formulas;
                  value
                in
                let formula context expression = typed ~expected:bool context expression in
                let reference context (r : Syntax.proof_reference) =
                  let user = Hashtbl.mem proof_templates r.lemma in
                  require r.at
                    (user || Option.is_some (Proof_rule.builtin r.lemma))
                    "unknown proof rule or theorem";
                  match r.arguments with
                  | Some arguments when user ->
                      let application =
                        elaborate_expr env context caller ~expected:bool
                          (Syntax.expr r.at (Syntax.TheoremApply (r.lemma, arguments)))
                      in
                      applications := (r, proof_application application.id) :: !applications
                  | Some args when r.lemma = "induction" ->
                      List.iter (fun arg -> ignore (typed context arg)) args
                  | Some _ -> error r.at "builtin proof rules take no arguments"
                  | None -> ()
                in
                let rec check context pending commands =
                  List.fold_left
                    (fun (context, pending) command ->
                      match command with
                      | Syntax.Assume claim ->
                          let claim = formula context claim in
                          let pending =
                            match pending.node with
                            | Binary (`Implies, _, body) -> body
                            | _ -> pending
                          in
                          (claim :: context, pending)
                      | Syntax.Have (claim, r) ->
                          let claim = formula context claim in
                          reference context r;
                          (claim :: context, pending)
                      | Syntax.Subproof (claim, body) ->
                          let claim = formula context claim in
                          ignore (check context claim body);
                          (claim :: context, pending)
                      | Syntax.Show (claim, r) ->
                          ignore (formula context claim);
                          reference context r;
                          (context, pending)
                      | Syntax.Cases (condition, yes, no) ->
                          let condition = formula context condition in
                          ignore (check (condition :: context) pending yes);
                          let negative = term condition.span bool (Unary (`Not, condition)) in
                          ignore (check (negative :: context) pending no);
                          (context, pending)
                      | Syntax.Witness value ->
                          let binder, body =
                            match pending.node with
                            | Quantify (`Exists, binder, _, body) -> (binder, body)
                            | _ -> error value.span "witness needs an existential goal"
                          in
                          ignore (typed ~expected:binder.typ context value);
                          (context, body)
                      | Syntax.Generalize (_, command, _) -> check context pending [ command ]
                      | Syntax.SuggestInduction _ -> (context, pending)
                      | Syntax.Induct (names, body, at) ->
                          let _, _, params, _, _ = find_function at caller in
                          let is_nat name = (lookup at env name).typ = Scalar Syntax.Nat in
                          (match Syntax.induction_kind ~is_nat names body with
                          | Natural ->
                              let parameter = lookup at env (List.hd names) in
                              require at
                                (parameter.typ = Scalar Syntax.Nat
                                && List.exists (fun (b : binding) -> b.uid = parameter.uid) params)
                                "induction needs a Nat value parameter"
                          | Vector_family ->
                              require at
                                (names <> []
                                && List.length (List.sort_uniq String.compare names)
                                   = List.length names)
                                "array induction needs distinct vector value parameters";
                              List.iter
                                (fun name ->
                                  let parameter = lookup at env name in
                                  require at
                                    ((match parameter.typ with
                                     | Array (_, [ _ ]) -> true
                                     | _ -> false)
                                    && List.exists
                                         (fun (b : binding) -> b.uid = parameter.uid)
                                         params)
                                    "array induction needs a vector value parameter")
                                names);
                          Syntax.iter_branches
                            (fun commands -> ignore (check context pending commands))
                            body;
                          (context, pending)
                      | Syntax.Calc (first, steps) ->
                          let previous = ref first in
                          List.iter
                            (fun (step : Syntax.proof_step) ->
                              ignore
                                (formula context
                                   (Syntax.expr step.span
                                      (Syntax.Binary (step.relation, !previous, step.term))));
                              reference context step.reference;
                              previous := step.term)
                            steps;
                          (match steps with
                          | first_step :: _ ->
                              ignore
                                (formula context
                                   (Syntax.expr s.span
                                      (Syntax.Binary (first_step.relation, first, !previous))))
                          | [] -> ());
                          (context, pending))
                    (context, pending) commands
                in
                let claim =
                  in_specification (fun () ->
                      let claim = formula context claim in
                      ignore (check context claim commands);
                      claim)
                in
                proof_obligations :=
                  { at = s.span; caller = symbol caller; claim } :: !proof_obligations;
                let proof =
                  {
                    commands;
                    formulas = !formulas;
                    applications = !applications;
                    bindings = List.map snd env;
                  }
                in
                (HaveBlock (claim, proof), env, claim :: context)
            | Syntax.Eval x ->
                let x = synth env context caller x in
                (Eval x, env, if term_has_effects x then requires else context)
            | Syntax.While (c, invs, dec, body) ->
                Option.iter
                  (fun effects -> effects := Effect_row.make [ Effect_row.div ] :: !effects)
                  !effect_sink;
                let c = check_expr env context caller bool c in
                require c.span
                  (not (term_has_effects c))
                  "loop guards with effects require explicit sequencing in this subset";
                let invs =
                  in_specification (fun () ->
                      List.map
                        (fun i ->
                          let i = check_expr env context caller bool i in
                          i)
                        invs)
                in
                let dec =
                  in_specification (fun () ->
                      Option.map
                        (fun d ->
                          let d = elaborate_expr env context caller d in
                          require d.span (numeric_type d.typ) "decreases requires a number";
                          d)
                        dec)
                in
                let body, _ = check env (c :: requires) body in
                (Loop (c, invs, dec, body), env, requires)
            | Syntax.Branch (c, yes, no) ->
                let c = check_expr env context caller bool c in
                let context = if term_has_effects c then requires else context in
                let yes, _ = check env (if term_has_effects c then context else c :: context) yes in
                let not_c = term c.span bool (Unary (`Not, c)) in
                let no, _ =
                  check env (if term_has_effects c then context else not_c :: context) no
                in
                (Branch (c, yes, no), env, requires)
            | Syntax.Borrow (checked, name, cut, left, right, body) ->
                let parent = lookup s.span env name in
                let scalar, root, path, size =
                  match parent.typ with
                  | Array (Scalar scalar, [ _ ]) when parent.mutable_ ->
                      (Scalar scalar, parent.uid, [], `Size)
                  | Storage (scalar, Interval (root, path)) -> (scalar, root, path, `ViewLength)
                  | Storage (scalar, Owner) when checked -> (scalar, parent.uid, [], `BufferLength)
                  | _ ->
                      error s.span
                        "split borrow requires a mutable vector or view; buffers require \
                         splitMutChecked"
                in
                require s.span
                  (left <> right && left <> name && right <> name)
                  "split names must be distinct from the parent";
                let cut = elaborate_expr env context caller ~expected:(Scalar Syntax.Nat) cut in
                compatible cut.span (Scalar Syntax.Nat) cut.typ;
                let length =
                  term s.span (Scalar Syntax.Nat)
                    (Primitive (size, [ term s.span parent.typ (Variable parent) ]))
                in
                let proposition = term s.span bool (Binary (`Le, cut, length)) in
                if not checked then
                  obligations :=
                    {
                      site = cut.id;
                      at = s.span;
                      caller = symbol caller;
                      reason = "splitMut boundary";
                      proposition;
                      context;
                    }
                    :: !obligations;
                let fork = fresh () in
                let left = bind left (Storage (scalar, Interval (root, path @ [ (fork, true) ])))
                and right =
                  bind right (Storage (scalar, Interval (root, path @ [ (fork, false) ])))
                in
                (match parent.typ with
                | Array _ -> guard ~fault:false s.span "borrow snapshot allocation"
                | _ -> ());
                if checked then guard s.span "checked split boundary before view formation";
                Hashtbl.add frozen parent.uid ();
                let body, _ =
                  Fun.protect
                    ~finally:(fun () -> Hashtbl.remove frozen parent.uid)
                    (fun () -> check ((left.name, left) :: (right.name, right) :: env) context body)
                in
                (Lend (parent, Storage.Split (cut, left, right), body), env, requires)
            | Syntax.BufferView (name, view, body) ->
                let parent = lookup s.span env name in
                let scalar =
                  match parent.typ with
                  | Storage (scalar, Owner) -> scalar
                  | _ -> error s.span "bufferView requires a scoped buffer"
                in
                require s.span (name <> view) "view name must differ from its buffer";
                let view = bind view (Storage (scalar, Interval (parent.uid, []))) in
                Hashtbl.add frozen parent.uid ();
                let body, _ =
                  Fun.protect
                    ~finally:(fun () -> Hashtbl.remove frozen parent.uid)
                    (fun () -> check ((view.name, view) :: env) context body)
                in
                (Lend (parent, Storage.Whole view, body), env, requires)
            | Syntax.Region (name, body) ->
                let region = bind name (Capability RegionScope) in
                let body, _ = check env context body in
                (Region (region, None, body), env, requires)
            | Syntax.Buffer (name, scalar, capacity, body) ->
                require s.span
                  (numeric scalar || scalar = Syntax.Bool)
                  "buffers support numeric and Bool elements";
                let capacity =
                  elaborate_expr env context caller ~expected:(Scalar Syntax.Nat) capacity
                in
                compatible capacity.span (Scalar Syntax.Nat) capacity.typ;
                let buffer = bind name (Storage (Scalar scalar, Owner)) in
                guard ~fault:false s.span "buffer capacity and private storage allocation";
                let body, _ = check ((name, buffer) :: env) context body in
                (Region (buffer, Some capacity, body), env, requires)
          in
          let rest, env'' = check env' context' rest in
          ({ operation; span = s.span } :: rest, env'')
    in
    check
  in
  let record_invariants =
    List.filter_map
      (fun (record : Syntax.record_decl) ->
        if record.invariants = [] then None
        else
          let dimensions =
            List.map (fun name -> bind name (Scalar Syntax.Nat)) record.record_dimensions
          in
          let parameters =
            List.map (fun name -> (name, TypeParameter (fresh (), name))) record.record_types
          in
          let environment = List.map (fun (item : binding) -> (item.name, item)) dimensions in
          let fields =
            List.map
              (fun (name, field) ->
                bind name (translate_type ~parameters environment record.at field))
              record.fields
          in
          let env = List.map (fun (item : binding) -> (item.name, item)) fields @ environment in
          let rec validate (source : Syntax.expr) =
            match source.node with
            | Name name when List.mem_assoc name env -> ()
            | Number _ | Boolean _ -> ()
            | Unary (_, operand) -> validate operand
            | Binary (_, left, right) ->
                validate left;
                validate right
            | Call ({ node = Name "size"; _ }, [ argument ]) when not (Hashtbl.mem symbols "size")
              ->
                validate argument
            | _ ->
                error source.span
                  "record invariant requires fields, dimensions, size and pure scalar operations"
          in
          let clauses =
            List.map
              (fun (source : Syntax.expr) ->
                validate source;
                let claim =
                  in_specification (fun () ->
                      elaborate_expr env [] record.record_name ~expected:bool source)
                in
                compatible source.span bool claim.typ;
                let rec scalar term =
                  match term.node with
                  | Variable _ | Number _ | Boolean _ -> true
                  | Primitive (`Size, [ argument ]) -> scalar argument
                  | Binary _ | Unary _ -> (
                      match term.typ with
                      | Scalar _ -> List.for_all scalar (children term)
                      | _ -> false)
                  | _ -> false
                in
                require source.span (scalar claim)
                  "record invariant must use pure scalar operations";
                claim)
              record.invariants
          in
          Some { record = record.record_name; fields; dimensions; clauses })
      syntax.records
  in
  let operation_contracts =
    List.concat_map
      (fun (declaration : Syntax.effect_decl) ->
        let parameters =
          List.map (fun name -> (name, TypeParameter (fresh (), name))) declaration.parameters
        in
        let args = List.map snd parameters in
        let ids = List.filter_map (function TypeParameter (id, _) -> Some id | _ -> None) args in
        let typ = effect_type [] [] declaration.at declaration.effect_name args in
        let state_parameter =
          Option.map (fun (name, sort) -> bind name (Scalar sort)) declaration.protocol_state
        in
        let state = List.map (fun b -> (b.name, b)) (Option.to_list state_parameter) in
        let check ~entry env source =
          let rec validate (source : Syntax.expr) =
            match source.node with
            | Name name when List.mem_assoc name env -> ()
            | Boolean _ | Number _ | StringLiteral _ -> ()
            | Unary (_, x) | Projection (x, _) | Field (x, _) | Old x -> validate x
            | Binary (_, a, b) | Index (a, b) ->
                validate a;
                validate b
            | If (cond, yes, no) -> List.iter validate [ cond; yes; no ]
            | Vector xs | Tuple xs -> List.iter validate xs
            | Call ({ node = Name name; _ }, args)
              when (not (Hashtbl.mem symbols name))
                   && List.mem name
                        [
                          "size";
                          "bufferLength";
                          "bufferCapacity";
                          "bufferValues";
                          "viewLength";
                          "values";
                        ] ->
                List.iter validate args
            | _ ->
                error source.span "operation contracts require pure expressions over their binders"
          in
          validate source;
          let condition =
            operation_entry := Some entry;
            Fun.protect
              ~finally:(fun () -> operation_entry := None)
              (fun () ->
                in_specification (fun () ->
                    elaborate_expr env [] declaration.effect_name ~expected:bool source))
          in
          compatible source.span bool condition.typ;
          condition
        in
        List.filter_map
          (fun (op : Syntax.effect_operation) ->
            if
              state_parameter = None && op.request_condition = None && op.response_condition = None
              && op.footprint = Syntax.Unspecified
            then None
            else
              let request, response = Option.get (effect_signature typ op.operation) in
              let request_condition =
                Option.map
                  (fun (name, source) ->
                    let input = bind name request in
                    unique declaration.at (name :: List.map fst state);
                    let env = (name, input) :: state in
                    (input, check ~entry:env env source))
                  op.request_condition
              in
              let response_condition =
                Option.map
                  (fun (input, output, (source : Syntax.expr)) ->
                    unique source.Syntax.span (input :: output :: List.map fst state);
                    let response = match response with Once t -> t | Abort -> assert false in
                    let a = bind input request and b = bind output response in
                    let entry = (input, a) :: state in
                    (a, b, check ~entry ((output, b) :: entry) source))
                  op.response_condition
              in
              Some
                ( (declaration.effect_name, op.operation),
                  {
                    type_parameters = ids;
                    state_parameter;
                    request_condition;
                    response_condition;
                    footprint = op.footprint;
                  } ))
          declaration.operations)
      (Syntax.standard_effects () @ syntax.effect_declarations)
  in
  List.iter
    (fun (t : Syntax.theorem) ->
      let source, dims, parameters, _, _ = find_function t.span t.theorem_name in
      let env = List.map (fun b -> (b.name, b)) (parameters @ dims) in
      let formula =
        in_specification ~public:t.public_ (fun () ->
            elaborate_expr env [] source.Syntax.name ~expected:bool t.proposition)
      in
      compatible t.span bool formula.typ;
      Hashtbl.add proof_templates t.theorem_name (parameters, dims, formula))
    syntax.theorems;
  let checked_functions =
    List.map
      (fun (source, dims, params, result, witness) ->
        let instances = Hashtbl.find effect_environments source.Syntax.name in
        let env = List.map (fun b -> (b.name, b)) (instances @ params @ dims) in
        let resource_model =
          List.mem source.name syntax.models
          && List.exists (fun (p : binding) -> contains_permission p.typ) params
        in
        if List.mem source.name syntax.models then
          require source.span
            (Syntax.promises_safe_termination source
            && source.effects = [] && source.effect_tail = None && instances = []
            && source.requires = []
            && ((not resource_model) || Syntax.logical_block source.body))
            "a model must be total, pure and unconditional";
        let requires =
          (* A host entry may evaluate these expressions. Calls in them must
             establish their own domains without assuming the entry condition. *)
          entry_condition := true;
          Fun.protect
            ~finally:(fun () -> entry_condition := false)
            (fun () ->
              in_specification ~public:(List.mem source.name syntax.module_exports) (fun () ->
                  List.map
                    (fun e ->
                      let t = elaborate_expr env [] source.Syntax.name ~expected:bool e in
                      compatible e.span bool t.typ;
                      t)
                    source.requires))
        in
        let post_env = List.map (fun b -> (b.name, b)) (result :: Option.to_list witness) @ env in
        let ensures =
          in_specification ~public:(List.mem source.name syntax.module_exports) (fun () ->
              List.map
                (fun e ->
                  let t = elaborate_expr post_env requires source.name ~expected:bool e in
                  compatible e.span bool t.typ;
                  t)
                source.ensures)
        in
        let operation_conditions =
          List.map
            (fun (instance, operation, name, (condition : Syntax.expr)) ->
              require condition.span
                (not
                   (List.mem_assoc name env || name = source.result || Some name = source.witness))
                "operation payload binder must be distinct from function header bindings";
              let instance =
                match List.find_opt (fun (b : binding) -> b.name = instance) instances with
                | Some instance -> instance
                | None -> error condition.span "operation contract must name an instance parameter"
              in
              let payload, _ =
                match effect_signature instance.typ operation with
                | Some signature -> signature
                | None -> error condition.span "unknown operation %s.%s" instance.name operation
              in
              let binder = bind name payload in
              let checked =
                in_specification ~public:(List.mem source.name syntax.module_exports) (fun () ->
                    elaborate_expr ((name, binder) :: env) requires source.name ~expected:bool
                      condition)
              in
              compatible condition.span bool checked.typ;
              (((instance, operation), binder), checked))
            source.operation_conditions
        in
        unique source.span
          (List.map
             (fun (((instance, operation), _), _) -> instance.name ^ "." ^ operation)
             operation_conditions);
        let result_expected =
          match result.typ with
          | Array (s, _) when Option.is_some witness -> Array (s, [ Dynamic (fresh ()) ])
          | t -> t
        in
        let source_body =
          if result.typ = unit then source.body else Syntax.yield_tail source.body
        in
        let check_body () =
          check_block source.name requires
            (fun () -> Some result_expected)
            (fun _ -> ())
            env requires source_body
        in
        let body, _ = if resource_model then in_specification check_body else check_body () in
        if
          (not interface_only)
          && (not (List.mem source.name syntax.externals))
          && result.typ <> unit
          && not (cannot_fall_through body)
        then error source.span "function %s may finish without a result" source.name;
        {
          symbol = symbol source.name;
          source;
          row = Hashtbl.find function_rows source.name;
          instances;
          parameters = params;
          dimensions = dims;
          result;
          witness;
          requires;
          ensures;
          operation_conditions;
          body;
        })
      runtime_interfaces
  in
  let rec reader_captures visiting (instance : binding) =
    if instance.uid < 0 then Some []
    else if List.mem instance.uid visiting then None
    else
      match Hashtbl.find_opt handler_clauses instance.uid with
      | None -> None
      | Some clauses ->
          let results = List.map (captures (instance.uid :: visiting)) clauses in
          if List.exists Option.is_none results then None
          else Some (List.concat_map Option.get results)
  and captures visiting (t : term) =
    let combine xs =
      if List.exists Option.is_none xs then None else Some (List.concat_map Option.get xs)
    in
    let descend xs = combine (List.map (captures visiting) xs) in
    match t.node with
    | Variable b ->
        Some (if match b.typ with Storage _ -> true | _ -> b.mutable_ then [ b ] else [])
    | Block body ->
        let writes = block_writes body in
        combine [ Some writes; descend (statement_terms body) ]
    | Call (_, args) ->
        let instances = List.assoc t.id !instance_calls in
        combine
          (descend args
          :: List.filter_map
               (fun (b : binding) ->
                 match b.typ with
                 | typ when resumable_effect typ -> Some (reader_captures visiting b)
                 | _ -> None)
               instances)
    | Perform (b, Scoped_operation ordinal, args) -> (
        match List.nth (effect_operations b.typ) ordinal with
        | _, _, Once _ -> combine [ descend args; reader_captures visiting b ]
        | _, _, Abort -> descend args)
    | _ -> descend (children t)
  in
  List.iter
    (fun (at, resources, instances) ->
      List.iter
        (fun instance ->
          match reader_captures [] instance with
          | Some captures ->
              require at
                (not
                   (List.exists
                      (fun (captured : binding) ->
                        List.exists
                          (fun (resource : binding) -> resource.uid = captured.uid)
                          resources)
                      captures))
                "closure effect captures an outer resource permission"
          | None ->
              require at
                (not (resumable_effect instance.typ))
                "closure effect has an unknown resource footprint")
        instances)
    !resource_closures;
  List.iter
    (fun (at, resources, instances) ->
      if resources <> [] then
        List.iter
          (fun (instance : binding) ->
            match instance.typ with
            | typ when resumable_effect typ ->
                let captured =
                  match reader_captures [] instance with
                  | Some captured -> captured
                  | None -> error at "handler capture footprint is unknown for a borrowed call"
                in
                List.iter
                  (fun borrowed ->
                    List.iter
                      (fun captured ->
                        require at
                          (disjoint_resources borrowed captured)
                          "handler clause overlaps an exclusively borrowed argument")
                      captured)
                  resources
            | _ -> ())
          instances)
    !resource_calls;
  List.iter
    (fun (at, suspended, instance) ->
      match reader_captures [] instance with
      | None -> error at "resuming handler capture footprint is unknown inside this borrow"
      | Some captured ->
          require at
            (List.for_all (fun (b : binding) -> not (List.mem b.uid suspended)) captured)
            "resuming handler captures a parent permission suspended by a borrow")
    !resumptions;
  List.iter
    (fun (at, uid, typ) ->
      require at
        (not (type_uses_instance uid (resolve_type typ)))
        "handled effect instance escapes in the result type")
    !effect_escape_checks;
  let rec total path t =
    let total = total path and total_block = total_block path in
    match t.node with
    | Number _ | StringLiteral _ | Boolean _ -> true
    | Variable b -> ( match b.typ with Function _ | Ranked _ -> false | _ -> true)
    | Unary (`Not, x) -> total x
    | Unary (`Minus, x) -> element t.typ = Some Syntax.Integer && total x
    | Binary ((`Plus | `Minus | `Times), a, b) ->
        element t.typ = Some Syntax.Integer && total a && total b
    | Binary (`Divide, a, b) -> (
        total a
        &&
        match b.node with
        | Number n -> Z.sign n <> 0 && element t.typ = Some Syntax.Integer
        | _ -> false)
    | Binary (_, a, b) -> total a && total b
    | Call (callee, args) ->
        let fn = List.find (fun f -> f.symbol = callee) checked_functions in
        (* A total declaration is an obligation, not trusted evidence. Admission
           must discharge the callee and its dependencies before execution. *)
        let declared =
          Syntax.promises_safe_termination fn.source && fn.requires = [] && fn.instances = []
        in
        if declared then callback_contracts := (t.span, callee) :: !callback_contracts;
        declared
        && Effect_row.has_no_requests (Hashtbl.find function_rows fn.source.name)
        && List.for_all total args
        && List.for_all2
             (fun expected (actual : term) -> shapes_established expected actual.typ)
             (List.assoc t.id !typed_calls) args
    | Primitive (`Apply, f :: args) ->
        callable path (List.map (fun (x : term) -> x.typ) args) f && List.for_all total args
    | Primitive (name, xs) -> Operator.total_primitive name && List.for_all total xs
    | Conditional (c, a, b) -> total c && total a && total b
    | Block body -> total_block t.typ body
    | Lambda _ -> true
    | Projection (x, _) -> total x
    | Variant (name, payload) -> (
        List.for_all total (Option.to_list payload)
        &&
        match (t.typ, payload) with
        | Sum (_, _, variants), Some x ->
            shapes_established (Option.get (List.assoc name variants)) x.typ
        | _ -> true)
    | MatchSum (x, arms) -> total x && List.for_all (fun (_, _, t) -> total t) arms
    | Tuple xs -> List.for_all total xs
    | Vector xs ->
        List.for_all
          (fun x -> total x && shapes_established (Option.get (array_element t.typ)) x.typ)
          xs
    | Rank _ -> false
    | RecordLiteral (_, fields) -> (
        match t.typ with
        | Record (_, _, _, types) ->
            List.for_all
              (fun (n, x) -> total x && shapes_established (List.assoc n types) x.typ)
              fields
        | _ -> false)
    | _ -> false
  and total_block path expected body =
    let total = total path and total_block = total_block path in
    match body with
    | [] -> expected = unit
    | { operation = Bind (b, x); _ } :: rest when not b.mutable_ ->
        shapes_established b.typ x.typ && total x && total_block expected rest
    | [ { operation = Return x; _ } ] -> shapes_established expected x.typ && total x
    | [ { operation = Branch (c, a, b); _ } ] ->
        total c && total_block expected a && total_block expected b
    | _ -> false
  and callable path arguments f =
    let rec definition t =
      match t.node with
      | Variable b when not b.mutable_ ->
          Option.fold ~none:t ~some:definition (Hashtbl.find_opt immutable_values b.uid)
      | Projection (x, i) -> (
          match (definition x).node with
          | Tuple xs -> definition (List.nth xs i)
          | RecordLiteral (_, fields) -> (
              match x.typ with
              | Record (_, _, _, types) -> definition (List.assoc (fst (List.nth types i)) fields)
              | _ -> t)
          | _ -> t)
      | _ -> t
    in
    let f = definition f in
    match f.typ with
    | Function (parameters, result, row)
      when Effect_row.has_no_requests row
           && List.length parameters = List.length arguments
           && List.for_all2 shapes_established parameters arguments -> (
        match f.node with
        | Variable b -> total_arrow b.typ
        | Lambda (_, body) -> shapes_established result body.typ && total path body
        | Conditional (c, a, b) ->
            total path c && callable path arguments a && callable path arguments b
        | _ -> false)
    | _ -> false
  in
  List.iter
    (fun (f, arguments, expected) ->
      let result_matches =
        match (expected, resolve_type f.typ) with
        | Some typ, Function (_, r, _) -> shapes_established (resolve_type typ) r
        | None, _ -> true
        | _ -> false
      in
      require f.span
        (result_matches && callable [] (List.map resolve_type arguments) f)
        "expected a pure total callback with established domain, shape and termination")
    !total_callbacks;
  let checked_type typ =
    let typ = close_rows typ in
    ignore
      (map_type_parameters
         (fun uid name ->
           require nowhere (not (Hashtbl.mem inference uid)) "unresolved function type argument";
           TypeParameter (uid, name))
         typ);
    typ
  in
  let binding (b : binding) = { b with typ = checked_type b.typ } in
  let term = map_term_types checked_type in
  let block = map_block_types checked_type in
  let functions =
    List.map
      (fun f ->
        let row = Effect_row.normalize (Hashtbl.find function_rows f.source.name) in
        {
          f with
          row;
          source =
            {
              f.source with
              (* Verification follows the concrete effect identity, including
                 hidden bounds. The syntax stored below remains recheckable. *)
              effects = List.map snd row.labels;
              effect_tail = Option.map (fun v -> v.Effect_row.name) row.tail;
            };
          instances = List.map binding f.instances;
          parameters = List.map binding f.parameters;
          dimensions = List.map binding f.dimensions;
          result = binding f.result;
          witness = Option.map binding f.witness;
          requires = List.map term f.requires;
          ensures = List.map term f.ensures;
          operation_conditions =
            List.map
              (fun (((instance, op), b), t) -> (((binding instance, op), binding b), term t))
              f.operation_conditions;
          body = block f.body;
        })
      checked_functions
  in
  List.iter
    (fun (at, id) ->
      let fn = List.find (fun f -> f.symbol = id) functions in
      require at
        (observes_storage fn && not (List.mem fn.source.name syntax.externals))
        "a specification needs a total function with a checked read-only storage footprint";
      callback_contracts := (at, id) :: !callback_contracts)
    !storage_specs;
  {
    callback_contracts = List.sort_uniq compare !callback_contracts;
    functions = Array.of_list functions;
    handler_contracts =
      List.map
        (fun (id, h) ->
          ( id,
            {
              private_state = Option.map binding h.private_state;
              handler_invariants = List.map term h.handler_invariants;
              answer_condition = Option.map (fun (b, g) -> (binding b, term g)) h.answer_condition;
            } ))
        !handler_contracts;
    checked_closures = !checked_closures;
    syntax;
    operation_contracts;
    record_invariants;
    record_paths = !record_paths;
    constructions = List.rev !constructions;
    guards = List.rev !guards;
    calls =
      List.map
        (fun (c : call_obligation) ->
          { c with arguments = List.map term c.arguments; context = List.map term c.context })
        (List.rev !calls);
    obligations =
      List.map
        (fun (c : safety_obligation) ->
          { c with proposition = term c.proposition; context = List.map term c.context })
        (List.rev !obligations);
    call_types = List.map (fun (id, ts) -> (id, List.map checked_type ts)) (List.rev !typed_calls);
    call_effects = List.map (fun (id, row) -> (id, Effect_row.normalize row)) !call_effects;
    call_substitutions =
      List.map
        (fun (id, (types, dims)) ->
          (id, (List.map (fun (uid, typ) -> (uid, checked_type typ)) types, dims)))
        !call_substitutions;
    call_instances = List.map (fun (id, bs) -> (id, List.map binding bs)) (List.rev !instance_calls);
    proof_obligations =
      List.map
        (fun (p : proof_obligation) -> { p with claim = term p.claim })
        (List.rev !proof_obligations);
    proof_applications =
      List.map
        (fun (id, _) ->
          let parameters, dimensions, arguments, formula = proof_application id in
          ( id,
            ( List.map binding parameters,
              List.map binding dimensions,
              List.map term arguments,
              term formula ) ))
        !theorem_calls;
  }

(* Add each requested library body once. The set of prelude declarations
   bounds retries independently of user recursion and the call graph. *)
let rec check_program ~interface_only (syntax : Syntax.program) =
  try elaborate ~interface_only syntax
  with Need_library fn ->
    check_program ~interface_only { syntax with functions = syntax.functions @ [ fn ] }

let check syntax = check_program ~interface_only:false syntax

(* Check the definitions in their own scope, without exporting runtime
   symbols or occupying slots in user modules. *)
let () = ignore (check { Syntax.prelude with protocols = []; sums = []; effect_declarations = [] })
let check_interface syntax = ignore (check_program ~interface_only:true syntax)

let rec print_term ~ids ~value fmt t =
  let format_term = print_term ~ids ~value in
  let open Format in
  let terms fmt xs = pp_print_list ~pp_sep:(fun f () -> fprintf f ", ") format_term fmt xs in
  match t.node with
  | Number n -> pp_print_string fmt (Z.to_string n)
  | StringLiteral value -> fprintf fmt "%S" value
  | Boolean b -> pp_print_bool fmt b
  | Variable b ->
      if ids then fprintf fmt "%s#%d" b.name b.uid
      else pp_print_string fmt (Option.value (value b) ~default:b.name)
  | Vector xs -> fprintf fmt "[%a]" terms xs
  | Tuple xs -> fprintf fmt "(%a)" terms xs
  | Unary (op, x) -> fprintf fmt "%s(%a)" (Operator.name op) format_term x
  | Binary (op, a, b) -> fprintf fmt "(%a %s %a)" format_term a (Operator.name op) format_term b
  | Primitive (n, xs) -> fprintf fmt "%s(%a)" (Operator.name n) terms xs
  | Call (n, xs) -> fprintf fmt "%s(%a)" n.spelling terms xs
  | ProofApply (n, xs) -> fprintf fmt "%s(%a)" n terms xs
  | Rank (ranks, f, args) ->
      fprintf fmt "rank[%s](%a;%a)"
        (String.concat "," (List.map string_of_int ranks))
        format_term f terms args
  | Index (x, i) -> fprintf fmt "%a[%a]" format_term x format_term i
  | Conditional (c, a, b) ->
      fprintf fmt "if %a then %a else %a%s" format_term c format_term a format_term b
        (if ids then "" else " end")
  | Lambda (bs, b) ->
      fprintf fmt "fun(%s) => %a" (String.concat "," (List.map (fun b -> b.name) bs)) format_term b
  | Quantify (q, b, d, p) ->
      fprintf fmt "%s %s in %a. %a" (Operator.name q) b.name format_term d format_term p
  | Old x -> fprintf fmt "old(%a)" format_term x
  | Resume (_, x) -> fprintf fmt "resume(%a)" format_term x
  | ResumeScope (_, x) -> format_term fmt x
  | Perform (b, op, args) ->
      let name =
        match op with
        | Host_operation op -> op.Host.name
        | Scoped_operation ordinal ->
            let name, _, _ = List.nth (effect_operations b.typ) ordinal in
            name
      in
      let instance = if ids then Printf.sprintf "%s#%d" b.name b.uid else b.name in
      fprintf fmt "perform %s.%s(%a)" instance name terms args
  | Handle (b, body, _, _, _) ->
      let instance = if ids then Printf.sprintf "%s#%d" b.name b.uid else b.name in
      fprintf fmt "handle %s in %a" instance format_term body
  | Projection (({ typ = Record (_, _, _, fields); _ } as x), index) when not ids ->
      fprintf fmt "%a.%s" format_term x (fst (List.nth fields index))
  | Projection (x, index) -> fprintf fmt "%a.%d" format_term x index
  | RecordLiteral (name, members) ->
      fprintf fmt "%s{%a}" name
        (pp_print_list
           ~pp_sep:(fun f () -> fprintf f ", ")
           (fun f (n, x) -> fprintf f "%s=%a" n format_term x))
        members
  | Variant (name, None) -> pp_print_string fmt name
  | Variant (name, Some payload) -> fprintf fmt "%s(%a)" name format_term payload
  | MatchSum (x, _) -> fprintf fmt "match %a" format_term x
  | Block _ -> fprintf fmt "do … end"

let format_term = print_term ~ids:true ~value:(fun _ -> None)
let term_string t = Format.asprintf "%a" format_term t

let diagnostic_term ?(value = fun _ -> None) t =
  Format.asprintf "%a" (print_term ~ids:false ~value) t
