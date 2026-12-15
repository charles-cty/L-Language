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
  | Slice of Syntax.scalar * int * (int * bool) list
  | Capability of capability
  | Result of typ * typ
  | Bottom
  | Buffer of Syntax.scalar

and capability =
  | Reader of typ
  | Fail of typ
  | FileSystem
  | RegionScope
  | Declared of {
      family : string;
      arguments : typ list;
      operations : (string * typ * resumption) list;
    }

and resumption = Abort | Once of typ

type binding = { uid : int; name : string; typ : typ; mutable_ : bool }

(* The nominal family and ordered type arguments stay in the capability even
   when the operation types do not mention some arguments. *)
let capability_types = function
  | Reader t | Fail t -> [ t ]
  | FileSystem | RegionScope -> []
  | Declared { arguments; operations; _ } ->
      arguments
      @ List.concat_map
          (function _, request, Abort -> [ request ] | _, request, Once t -> [ request; t ])
          operations

let map_capability f = function
  | Reader t -> Reader (f t)
  | Fail t -> Fail (f t)
  | FileSystem -> FileSystem
  | RegionScope -> RegionScope
  | Declared { family; arguments; operations } ->
      let map_operation (name, request, protocol) =
        let protocol = match protocol with Abort -> Abort | Once t -> Once (f t) in
        (name, f request, protocol)
      in
      Declared
        { family; arguments = List.map f arguments; operations = List.map map_operation operations }

let effect_operations = function
  | Capability (Reader payload) -> [ ("get", Scalar Syntax.Unit, Once payload) ]
  | Capability (Fail payload) -> [ ("fail", payload, Abort) ]
  | Capability (Declared { operations; _ }) -> operations
  | _ -> []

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

type operation_ref = File of Operator.file | Scoped_operation of int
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
  | Constructor of bool * term
  | Projection of term * int
  | MatchResult of term * binding * term * binding * term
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
  | Borrow of binding * term * binding * binding * statement list
  | BufferView of binding * binding * statement list
  | Region of binding * statement list
  | BufferScope of binding * term * statement list
  | Unpack of binding * binding * term

and proof_block = {
  commands : Syntax.proof_command list;
  formulas : (Syntax.expr * term) list;
  applications : (Syntax.proof_reference * (binding list * binding list * term list * term)) list;
  bindings : binding list;
}

type function_decl = {
  symbol : function_id;
  source : Syntax.function_decl;
  instances : binding list;
  parameters : binding list;
  dimensions : binding list;
  result : binding;
  witness : binding option;
  requires : term list;
  ensures : term list;
  failures : (binding * term) list;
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

type t = {
  functions : function_decl array;
  syntax : Syntax.program;
  guards : guard list;
  calls : call_obligation list;
  obligations : safety_obligation list;
  call_types : (int * typ list) list;
  call_substitutions : (int * ((int * typ) list * (int * dim) list)) list;
  call_instances : (int * binding list) list;
  proof_obligations : proof_obligation list;
  record_invariants : record_invariant list;
  record_paths : (string * (int list * int) list) list;
  constructions : (int * span) list;
  proof_applications : (int * (binding list * binding list * term list * term)) list;
}

let functions p = Array.to_list p.functions

let function_at program (at : Diagnostic.span) =
  let closest =
    Array.fold_left
      (fun previous fn ->
        let start = fn.source.span in
        if start.file <> at.file || start.start > at.start then previous
        else
          match previous with
          | Some prior when prior.source.span.start >= start.start -> previous
          | _ -> Some fn)
      None program.functions
  in
  Option.fold ~none:"" ~some:(fun fn -> " in " ^ fn.source.name) closest

let function_by_id p id = p.functions.(id.slot)
let syntax p = p.syntax
let guards p = p.guards
let calls p = p.calls

let reachable p ~entry =
  let all = functions p in
  let root =
    match List.find_opt (fun fn -> fn.source.name = entry) all with
    | Some fn -> fn.symbol
    | None -> Diagnostic.error Diagnostic.nowhere "unknown entry %s" entry
  in
  let visited = Hashtbl.create 16 in
  let rec visit symbol =
    if not (Hashtbl.mem visited symbol) then (
      Hashtbl.add visited symbol ();
      List.iter
        (fun (edge : call_obligation) -> if edge.caller = symbol then visit edge.callee)
        (calls p))
  in
  visit root;
  List.filter (fun fn -> Hashtbl.mem visited fn.symbol) all

let proofs p = p.proof_obligations
let record_invariants p = p.record_invariants
let record_paths p name = Option.value (List.assoc_opt name p.record_paths) ~default:[]
let constructions p = p.constructions
let obligations p = p.obligations
let call_types p term = List.assoc term.id p.call_types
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
  | Result (a, b) -> Result (map_dimensions f a, map_dimensions f b)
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
    | Sum (name, args, _) ->
        Syntax.Named (name, List.map (fun t -> Syntax.TypeArgument (reify t)) args)
    | Product ts -> Syntax.Product (List.map reify ts)
    | Result (a, b) -> Syntax.Result (reify a, reify b)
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
      ^ if Effect_row.is_empty row then "" else " effects " ^ Effect_row.to_string row
  | Ranked (rs, t) ->
      "Ranked[" ^ type_name t ^ "," ^ String.concat "," (List.map string_of_int rs) ^ "]"
  | Slice (s, r, path) ->
      Printf.sprintf "MutSlice[%d,%s,%s]" r (scalar_name s)
        (String.concat "/"
           (List.map
              (fun (split, left) -> Printf.sprintf "%d:%s" split (if left then "left" else "right"))
              path))
  | Capability (Declared { family; arguments; _ }) ->
      family
      ^ if arguments = [] then "" else "[" ^ String.concat "," (List.map type_name arguments) ^ "]"
  | Capability (Reader t) -> "Reader[" ^ type_name t ^ "]"
  | Capability (Fail t) -> "Fail[" ^ type_name t ^ "]"
  | Capability FileSystem -> "FileSystem"
  | Capability RegionScope -> "Region"
  | Result (ok, err) -> "Result[" ^ type_name ok ^ "," ^ type_name err ^ "]"
  | Bottom -> "!"
  | Buffer s -> "Buffer[" ^ scalar_name s ^ "]"

let numeric = function Syntax.Nat | I64 | Integer -> true | _ -> false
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
  let root (b : binding) = match b.typ with Slice (_, root, _) -> root | _ -> b.uid in
  let rec separate xs ys =
    match (xs, ys) with
    | (split, x) :: xs, (other, y) :: ys when split = other -> x <> y || separate xs ys
    | _ -> false
  in
  root a <> root b
  || match (a.typ, b.typ) with Slice (_, _, xs), Slice (_, _, ys) -> separate xs ys | _ -> false

let rec map_type_parameters f = function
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
  | Result (a, b) -> Result (map_type_parameters f a, map_type_parameters f b)
  | Capability c -> Capability (map_capability (map_type_parameters f) c)
  | t -> t

let rec map_effect_rows f = function
  | Function (ps, r, row) -> Function (List.map (map_effect_rows f) ps, map_effect_rows f r, f row)
  | Array (t, ds) -> Array (map_effect_rows f t, ds)
  | Product ts -> Product (List.map (map_effect_rows f) ts)
  | Result (a, b) -> Result (map_effect_rows f a, map_effect_rows f b)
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
    | Constructor (ok, x) -> Constructor (ok, term x)
    | Projection (x, i) -> Projection (term x, i)
    | MatchResult (x, a, yes, b, no) -> MatchResult (term x, binding a, term yes, binding b, term no)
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
        | Borrow (b, cut, a, c, body) ->
            Borrow (binding b, term cut, binding a, binding c, block body)
        | Region (b, body) -> Region (binding b, block body)
        | BufferScope (b, capacity, body) -> BufferScope (binding b, term capacity, block body)
        | BufferView (parent, view, body) -> BufferView (binding parent, binding view, block body)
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
      | Borrow (_, cut, _, _, body) | BufferScope (_, cut, body) -> cut :: statement_terms body
      | Region (_, body) | BufferView (_, _, body) -> statement_terms body)
    statements

let children t =
  match t.node with
  | Number _ | Boolean _ | StringLiteral _ | Variable _ -> []
  | Resume (_, x)
  | ResumeScope (_, x)
  | Unary (_, x)
  | Old x
  | Lambda (_, x)
  | Constructor (_, x)
  | Projection (x, _) ->
      [ x ]
  | Binary (_, a, b) | Index (a, b) | Quantify (_, _, a, b) -> [ a; b ]
  | Vector xs | Tuple xs | Primitive (_, xs) | Call (_, xs) | ProofApply (_, xs) | Perform (_, _, xs)
    ->
      xs
  | Rank (_, f, args) -> f :: args
  | RecordLiteral (_, fields) -> List.map snd fields
  | Variant (_, payload) -> Option.to_list payload
  | Handle (_, c, _, a, clauses) -> c :: a :: List.map (fun (_, _, b) -> b) clauses
  | Conditional (c, a, b) | MatchResult (c, _, a, _, b) -> [ c; a; b ]
  | MatchSum (x, arms) -> x :: List.map (fun (_, _, body) -> body) arms
  | Block body -> statement_terms body

let rec block_writes statements =
  List.concat_map
    (fun s ->
      match s.operation with
      | Set (b, _) -> [ b ]
      | Branch (_, a, b) -> block_writes a @ block_writes b
      | Borrow (b, _, _, _, body) | BufferView (b, _, body) -> b :: block_writes body
      | Loop (_, _, _, body) | Region (_, body) | BufferScope (_, _, body) -> block_writes body
      | _ -> [])
    statements

let rec logical_block = function
  | [] | [ { operation = Return _; _ } ] -> true
  | { operation = Bind (b, _); _ } :: rest -> (not b.mutable_) && logical_block rest
  | [ { operation = Branch (_, a, b); _ } ] -> logical_block a && logical_block b
  | _ -> false

let rec term_has_effects term =
  match term.node with
  | Primitive (`Apply, { typ = Function (_, _, row); _ } :: _) when not (Effect_row.is_empty row) ->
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
  | { operation = Borrow (_, x, _, _, _) | BufferScope (_, x, _); _ } :: _ when x.typ = Bottom ->
      true
  | {
      operation =
        ( Region (_, body)
        | Borrow (_, _, _, _, body)
        | BufferScope (_, _, body)
        | BufferView (_, _, body) );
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
    | Conditional (c, a, b) | MatchResult (c, _, a, _, b) ->
        add t.span (count c) (max (count a) (count b))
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
          | Region (_, body) | BufferView (_, _, body) -> block body
          | BufferScope (_, c, body) | Borrow (_, c, _, _, body) -> prepend (count c) (block body)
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

let check_program ~interface_only (syntax : Syntax.program) =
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
  let guards = ref [] and calls = ref [] in
  let typed_calls = ref [] in
  let call_substitutions = ref [] in
  let theorem_calls = ref [] in
  let instance_calls = ref [] in
  let resource_calls = ref [] in
  let handler_clauses = Hashtbl.create 16 in
  let row_environments = Hashtbl.create 16 in
  let function_rows = Hashtbl.create 16 in
  let active_rows = ref [] in
  let effect_constraints = ref [] in
  let effect_escape_checks = ref [] in
  let inferred_rows = ref [] in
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
  let guard at reason = if not !specification then guards := { at; reason } :: !guards in
  let bind ?(mutable_ = false) name typ : binding = { uid = fresh (); name; typ; mutable_ } in
  let term span typ node = { id = fresh (); typ; node; span } in
  let require at condition message = if not condition then error at "%s" message in
  let rec contains_permission = function
    | Slice _ | Capability _ | Buffer _ -> true
    | Product ts -> List.exists contains_permission ts
    | Record (_, args, _, members) ->
        List.exists contains_permission args
        || List.exists (fun (_, t) -> contains_permission t) members
    | Sum (_, args, variants) ->
        List.exists contains_permission args
        || List.exists (fun (_, t) -> List.exists contains_permission (Option.to_list t)) variants
    | Array (t, _) -> contains_permission t
    | Ranked (_, t) -> contains_permission t
    | Result (a, b) -> contains_permission a || contains_permission b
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
  let translate_row env at (row : Syntax.effect_row) =
    let labels =
      List.map
        (fun name ->
          if name = "files" then (-1, name)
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
    Effect_row.make ?tail labels
  in
  let row_check at action =
    try action () with Effect_row.Mismatch message -> error at "%s" message
  in
  let use_row at caller row =
    let handled = !handled_effects in
    let actual () =
      List.fold_left (fun row uid -> Effect_row.remove uid row) (Effect_row.normalize row) handled
    in
    if !specification then
      effect_constraints := (at, actual, Effect_row.empty) :: !effect_constraints
    else
      match !effect_sink with
      | Some sink ->
          if handled = [] then sink := row :: !sink
          else
            let masked = Effect_row.fresh "handled" in
            inferred_rows := masked :: !inferred_rows;
            effect_constraints := (at, actual, masked) :: !effect_constraints;
            sink := masked :: !sink
      | None ->
          effect_constraints :=
            (at, actual, Hashtbl.find function_rows caller) :: !effect_constraints
  in
  let rec translate_type ?(parameters = []) ?(dimensions = []) env at source =
    let recurse = translate_type ~parameters ~dimensions env at in
    match source with
    | Syntax.Borrowed _ ->
        error at "borrowed types are permitted only as direct named function parameters"
    | Syntax.Named (name, []) when List.mem_assoc name parameters -> List.assoc name parameters
    | Syntax.Named (name, arguments) -> (
        match
          List.find_opt (fun (r : Syntax.record_decl) -> r.record_name = name) syntax.records
        with
        | Some declaration ->
            let type_count = List.length declaration.record_types in
            require at
              (List.length arguments = type_count + List.length declaration.record_dimensions)
              "record argument count mismatch";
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
              match List.find_opt (fun (d : Syntax.sum_decl) -> d.sum_name = name) syntax.sums with
              | Some d -> d
              | None -> error at "unknown named type %s" name
            in
            require at
              (not (List.mem name !expanding))
              "recursive value storage needs an explicit indirection";
            require at
              (List.length arguments = List.length declaration.type_parameters)
              "sum type argument count mismatch";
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
    | Syntax.Result (a, b) -> Result (recurse a, recurse b)
    | Syntax.Bytes -> Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])
    | Syntax.Function (ps, r, row) ->
        Function (List.map recurse ps, recurse r, translate_row env at row)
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
    if kind = "Reader" || kind = "Fail" then
      match arguments with
      | [ payload ] -> Capability (if kind = "Reader" then Reader payload else Fail payload)
      | _ -> error at "standard effect requires one type argument"
    else
      let declaration =
        match
          List.find_opt
            (fun (d : Syntax.effect_decl) -> d.effect_name = kind)
            syntax.effect_declarations
        with
        | Some d -> d
        | None -> error at "unknown effect family %s" kind
      in
      require at
        (List.length arguments = List.length declaration.parameters)
        "effect type argument count mismatch";
      let parameters = List.combine declaration.parameters arguments @ parameters in
      let operations =
        List.map
          (fun (op : Syntax.effect_operation) ->
            let request = translate_type ~parameters env at op.request in
            let response = Option.map (translate_type ~parameters env at) op.response in
            require at
              ((not (contains_permission request))
              && List.for_all (fun t -> not (contains_permission t)) (Option.to_list response))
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
      syntax.sums
  in
  let type_environments = Hashtbl.create 16 in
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
  let interfaces =
    List.map
      (fun (source : Syntax.function_decl) ->
        let rows = List.map (fun n -> (n, Effect_row.fresh ~rigid:true n)) source.row_parameters in
        Hashtbl.add row_environments source.name rows;
        active_rows := rows;
        List.iter
          (fun effect ->
            require source.span
              (effect = "files" || List.mem_assoc effect source.instances)
              "effect row must name an instance parameter or files")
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
              require source.span (name <> "files") "files is a reserved external capability";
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
        Hashtbl.add effect_environments source.name instances;
        let env = List.map (fun b -> (b.name, b)) instances @ env in
        let row =
          if source.effects_explicit then
            translate_row env source.span
              { Syntax.labels = source.effects; tail = source.effect_tail }
          else Effect_row.fresh (source.name ^ ".effects")
        in
        Hashtbl.add function_rows source.name row;
        let parameters =
          List.map
            (fun (name, ty) ->
              match ty with
              | Syntax.Borrowed (family, scalar) ->
                  require source.span
                    (numeric scalar || scalar = Syntax.Bool)
                    "borrowed resources support numeric and Bool elements";
                  let b = bind name unit in
                  {
                    b with
                    typ = (if family = "MutSlice" then Slice (scalar, b.uid, []) else Buffer scalar);
                  }
              | _ -> bind name (translate_type ~parameters:type_parameters env source.span ty))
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
        (source, dimensions, parameters, result, witness))
      syntax.functions
  in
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
            (fun (name, typ) ->
              bind name (translate_type ~parameters:type_parameters env t.span typ))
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
            failures = [];
            body = [];
            total = false;
            effects = [];
            effect_tail = None;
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
  let inference = Hashtbl.create 16 in
  let rec resolve_type typ =
    map_type_parameters
      (fun uid name ->
        match Hashtbl.find_opt inference uid with
        | Some (Some typ) -> resolve_type typ
        | _ -> TypeParameter (uid, name))
      typ
  in
  let rec compatible at expected actual =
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
    let dims_match a b =
      a = b || match (a, b) with Dynamic _, _ | _, Dynamic _ -> true | _ -> false
    in
    match (expected, actual) with
    | TypeParameter (uid, _), t when Hashtbl.mem inference uid && expected <> actual ->
        infer_type uid t
    | t, TypeParameter (uid, _) when Hashtbl.mem inference uid && expected <> actual ->
        infer_type uid t
    | _, Bottom -> ()
    | Array (s, ds), Array (t, es) when List.length ds = List.length es ->
        compatible at s t;
        List.iter2
          (fun d e ->
            match (d, e) with
            | Known a, Known b when not (Z.equal a b) -> error at "incompatible constant shapes"
            | _ -> ())
          ds es;
        if not (List.for_all2 dims_match ds es) then guard at "shape equality"
    | Result (a, b), Result (x, y) ->
        compatible at a x;
        compatible at b y
    | Product ts, Product us when List.length ts = List.length us ->
        List.iter2 (compatible at) ts us
    | Record (name, args, ds, fields), Record (other, others, es, values)
      when name = other && List.map fst fields = List.map fst values ->
        List.iter2 (compatible at) args others;
        compatible at (Array (unit, ds)) (Array (unit, es));
        List.iter2 (fun (_, t) (_, u) -> compatible at t u) fields values
    | Sum (n, args, variants), Sum (m, others, branches)
      when n = m && List.length args = List.length others ->
        List.iter2 (compatible at) args others;
        List.iter2
          (fun (_, a) (_, b) ->
            match (a, b) with
            | Some a, Some b -> compatible at a b
            | None, None -> ()
            | _ -> assert false)
          variants branches
    | Function (ps, r, row), Function (qs, s, actual) when List.length ps = List.length qs ->
        List.iter2 (compatible at) qs ps;
        compatible at r s;
        row_check at (fun () -> Effect_row.include_ actual row)
    | Ranked (rs, t), Ranked (ss, u) when rs = ss -> compatible at t u
    | Capability (Reader payload), Capability (Reader value) -> compatible at payload value
    | Capability (Fail payload), Capability (Fail value) -> compatible at value payload
    | Capability (Declared a), Capability (Declared b) when a.family = b.family ->
        List.iter2
          (fun expected actual ->
            compatible at expected actual;
            compatible at actual expected)
          a.arguments b.arguments
    | Slice (s, _, _), Slice (t, _, _) when s = t -> ()
    | _ when expected = actual -> ()
    | _ -> error at "expected %s, found %s" (type_name expected) (type_name actual)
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
    | Result (a, b), Result (x, y) -> shapes_established a x && shapes_established b y
    | Sum (_, _, ts), Sum (_, _, us) ->
        List.for_all2
          (fun (_, t) (_, u) ->
            match (t, u) with Some t, Some u -> shapes_established t u | _ -> true)
          ts us
    | _ -> true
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
  let rec infer env context caller ?expected (e : Syntax.expr) =
    let expected = Option.map resolve_type expected in
    let make = term e.span in
    let recurse ?expected x = infer env context caller ?expected x in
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
        guard e.span "record field allocation and complete initialization";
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
        guard e.span "string allocation";
        make (Scalar Syntax.String) (StringLiteral value)
    | Syntax.Number n ->
        let ty = Option.value numeric_expected ~default:(Scalar Syntax.I64) in
        (match ty with
        | Scalar I64 -> require e.span (Z.fits_int64 n) "I64 literal is out of range"
        | Scalar Nat -> require e.span (Z.sign n >= 0) "negative Nat literal"
        | _ -> ());
        make ty (Number n)
    | Syntax.Boolean b -> make bool (Boolean b)
    | Syntax.Name name ->
        let b = lookup e.span env name in
        require e.span
          (not (Hashtbl.mem continuations b.uid))
          "affine continuations can only be consumed by resume";
        (match b.typ with
        | Capability _ -> error e.span "effect instances are used only as operation qualifiers"
        | _ -> ());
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
        guard e.span "array allocation budget";
        make (resolve_type (Array (s, [ Known (Z.of_int (List.length xs)) ]))) (Vector xs)
    | Syntax.Tuple [] -> make unit (Tuple [])
    | Syntax.Tuple xs ->
        let xs =
          match expected with
          | Some (Product ts) when List.length ts = List.length xs ->
              List.map2 (fun typ x -> recurse ~expected:typ x) ts xs
          | _ -> List.map (recurse ?expected:None) xs
        in
        require e.span
          (not (List.exists (fun x -> contains_permission x.typ) xs))
          "resource permissions cannot be stored in a product";
        make (Product (List.map (fun x -> x.typ) xs)) (Tuple xs)
    | Syntax.Unary (`Minus, ({ node = Syntax.Number n; _ } as x)) ->
        let negative = { x with Syntax.node = Syntax.Number (Z.neg n) } in
        recurse ?expected negative
    | Syntax.Unary (op, x) ->
        let x = recurse ?expected x in
        if op = `Not then compatible e.span bool x.typ
        else
          require e.span
            (numeric_type x.typ && element x.typ <> Some Syntax.Nat)
            "negation requires signed numeric elements";
        if op = `Minus && element x.typ = Some Syntax.I64 then guard e.span "checked I64 negation";
        make x.typ (Unary (op, x))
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
          if op = `Equal || op = `NotEqual then (
            let rec comparable = function
              | Scalar _ -> true
              | Array (t, _) -> comparable t
              | Product ts -> List.for_all comparable ts
              | Record (name, _, _, fields) ->
                  representation_access caller name
                  && List.for_all (fun (_, t) -> comparable t) fields
              | Sum (name, _, variants) ->
                  representation_access caller name
                  && List.for_all
                       (fun (_, t) -> List.for_all comparable (Option.to_list t))
                       variants
              | Result (a, b) -> comparable a && comparable b
              | _ -> false
            in
            require e.span
              (comparable a.typ && comparable b.typ)
              "structural equality is unavailable for functions, views, and capabilities";
            (match (a.typ, b.typ) with
            | Array (s, _), Array (t, _) -> compatible e.span s t
            | _ -> compatible e.span a.typ b.typ);
            make bool (Binary (op, a, b)))
          else (
            require e.span
              (numeric_type a.typ && numeric_type b.typ)
              "operator requires numeric operands";
            let out = lifted e.span a.typ b.typ in
            if List.mem op [ `Lt; `Le; `Gt; `Ge ] then
              make
                (match out with Array (_, ds) -> Array (Scalar Syntax.Bool, ds) | _ -> bool)
                (Binary (op, a, b))
            else (
              guard e.span
                (if element out = Some Syntax.I64 then "checked I64 arithmetic"
                 else "numeric storage and domain checks");
              make out (Binary (op, a, b))))
    | Syntax.If (c, a, b) ->
        let c = recurse ~expected:bool c in
        compatible c.span bool c.typ;
        let a = recurse ?expected a in
        let b = recurse ?expected:(if a.typ = Bottom then expected else Some a.typ) b in
        let result = if a.typ = Bottom then b.typ else a.typ in
        compatible e.span result b.typ;
        make result (Conditional (c, a, b))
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
                  let body = infer env context caller ?expected:!result body in
                  (match !result with
                  | None when body.typ <> Bottom -> result := Some body.typ
                  | Some t -> compatible body.span t body.typ
                  | _ -> ());
                  (name, b, body))
                arms
            in
            make (Option.value !result ~default:Bottom) (MatchSum (x, arms))
        | _ ->
            require e.span
              (List.sort compare (List.map (fun (n, _, _) -> n) arms) = [ "Err"; "Ok" ])
              "Result match must cover Ok and Err exactly once";
            let arm name =
              let _, b, t = List.find (fun (n, _, _) -> n = name) arms in
              match b with
              | Some b -> (b, t)
              | None -> error e.span "Result pattern needs a payload binding"
            in
            let ok, yes = arm "Ok" and err, no = arm "Err" in
            let a, b =
              match x.typ with
              | Result (a, b) -> (a, b)
              | _ -> error e.span "match needs a Result value"
            in
            let ok = bind ok a and err = bind err b in
            let yes = infer ((ok.name, ok) :: env) context caller ?expected yes in
            let no =
              infer ((err.name, err) :: env) context caller
                ?expected:(if yes.typ = Bottom then expected else Some yes.typ)
                no
            in
            let result = if yes.typ = Bottom then no.typ else yes.typ in
            compatible e.span result no.typ;
            make result (MatchResult (x, ok, yes, err, no)))
    | Syntax.Index (x, i) -> (
        let x = recurse x in
        let i = recurse ~expected:(Scalar Syntax.Nat) i in
        match (x.typ, i.typ) with
        | Slice (s, _, _), Scalar Syntax.Nat ->
            guard e.span "view index bounds before access";
            make (Scalar s) (Primitive (`ViewAt, [ x; i ]))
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
        let _, dims, parameters, _, _ = find_function e.span caller in
        let entry_env =
          List.map (fun b -> (b.name, b)) (!specification_binders @ parameters @ dims)
        in
        let x = infer entry_env [] caller ?expected x in
        make x.typ (Old x)
    | Syntax.Resume (name, value) ->
        require e.span (not !specification) "resume cannot occur in a specification";
        let continuation = lookup e.span env name in
        require e.span
          (Hashtbl.mem continuations continuation.uid)
          "resume must name an affine continuation";
        let response, result = Hashtbl.find continuations continuation.uid in
        let value = recurse ~expected:response value in
        compatible value.span response value.typ;
        make result (Resume (continuation, value))
    | Syntax.Perform (name, operation, args) -> (
        require e.span (not !specification) "effect operations cannot occur in a specification";
        if name = "files" then (
          use_row e.span caller (Effect_row.make [ (-1, "files") ]);
          let operation =
            match Operator.file_of_name operation with
            | Some op -> op
            | None -> error e.span "unknown file operation %s" operation
          in
          let args =
            match (operation, args) with
            | (`Read | `TryRead), [ path ] ->
                let path = recurse ~expected:(Scalar Syntax.String) path in
                compatible path.span (Scalar Syntax.String) path.typ;
                [ path ]
            | (`Write | `TryWrite), [ path; bytes ] ->
                let path = recurse ~expected:(Scalar Syntax.String) path in
                compatible path.span (Scalar Syntax.String) path.typ;
                let bytes =
                  recurse ~expected:(Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])) bytes
                in
                (match bytes.typ with
                | Array (Scalar Syntax.Nat, [ _ ]) -> ()
                | _ -> error bytes.span "file write requires Bytes (Nat vector)");
                [ path; bytes ]
            | _ ->
                error e.span "file operations are read/tryRead(path) and write/tryWrite(path,bytes)"
          in
          let capability =
            { uid = -1; name = "files"; typ = Capability FileSystem; mutable_ = false }
          in
          guard e.span "file protocol, byte range, and allocation";
          let value_type =
            if operation = `Read || operation = `TryRead then
              Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])
            else unit
          in
          let result_type =
            if Operator.recoverable operation then Result (value_type, Scalar Syntax.String)
            else value_type
          in
          make result_type (Perform (capability, File operation, args)))
        else
          let instance = lookup e.span env name in
          use_row e.span caller (Effect_row.make [ (instance.uid, instance.name) ]);
          match (instance.typ, operation, args) with
          | Capability (Reader payload), "get", [] ->
              record_resumptions e.span caller [ instance ];
              make payload (Perform (instance, Scoped_operation 0, []))
          | Capability (Fail payload), "fail", [ argument ] ->
              let argument = recurse ~expected:payload argument in
              compatible e.span payload argument.typ;
              make Bottom (Perform (instance, Scoped_operation 0, [ argument ]))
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
                | _, [ argument ] ->
                    let argument = recurse ~expected:request argument in
                    compatible e.span request argument.typ;
                    [ argument ]
                | _ -> error e.span "operation expects one request value (unit may be omitted)"
              in
              let result =
                match response with
                | Abort -> Bottom
                | Once t ->
                    record_resumptions e.span caller [ instance ];
                    t
              in
              make result (Perform (instance, Scoped_operation ordinal, arguments))
          | _ -> error e.span "operation does not match its effect instance")
    | Syntax.Handle (name, kind, arguments, body, result, returned, clauses) ->
        require e.span (not !specification) "handlers cannot occur in a specification";
        require e.span (name <> "files") "files is a reserved external capability";
        let arguments = List.map (translate_local caller env e.span) arguments in
        let typ = effect_type env (Hashtbl.find type_environments caller) e.span kind arguments in
        unique e.span (List.map (fun (op, _, _, _) -> op) clauses);
        require e.span
          (List.sort compare (List.map (fun (op, _, _, _) -> op) clauses)
          = List.sort compare (List.map (fun (op, _, _) -> op) (effect_operations typ)))
          "handler must cover each operation exactly once";
        let instance = bind name typ in
        let body_expected =
          match returned.node with Syntax.Name name when name = result -> expected | _ -> None
        in
        let previous = !handled_effects in
        handled_effects := instance.uid :: previous;
        let body =
          Fun.protect
            ~finally:(fun () -> handled_effects := previous)
            (fun () -> infer ((name, instance) :: env) context caller ?expected:body_expected body)
        in
        let result = bind result body.typ in
        let returned = infer ((result.name, result) :: env) context caller ?expected returned in
        let result_type = ref returned.typ in
        let clauses =
          List.map
            (fun (operation, argument, clause, continuation_name) ->
              let request, response = Option.get (effect_signature typ operation) in
              require e.span
                (Option.is_some argument || request = unit)
                "handler clause needs its request binder";
              let argument = Option.map (fun name -> bind name request) argument in
              let clause_env = List.map (fun b -> (b.name, b)) (Option.to_list argument) @ env in
              let continuation =
                match response with
                | Abort ->
                    require e.span (continuation_name = None)
                      "an operation returning ! has no continuation";
                    None
                | Once response ->
                    let result =
                      if !result_type = Bottom then Option.value expected ~default:Bottom
                      else !result_type
                    in
                    let k =
                      bind
                        (Option.value continuation_name ~default:"$resume")
                        (Function ([ response ], result, Effect_row.empty))
                    in
                    Hashtbl.add continuations k.uid (response, result);
                    Some k
              in
              let clause_env =
                List.map (fun b -> (b.name, b)) (Option.to_list continuation) @ clause_env
              in
              let clause_expected = if !result_type = Bottom then expected else Some !result_type in
              let clause = infer clause_env context caller ?expected:clause_expected clause in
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
        make !result_type (Handle (instance, body, result, returned, clauses))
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
            (fun () -> infer ((name, binding) :: env) context caller ~expected:bool body)
        in
        compatible body.span bool body.typ;
        make bool (Quantify (q, binding, domain, body))
    | Syntax.Lambda (params, body) ->
        if
          List.exists
            (fun (_, (b : binding)) -> match b.typ with Slice _ | Buffer _ -> true | _ -> false)
            env
        then
          error e.span
            "closures inside a resource scope or handler are unsupported; capabilities cannot \
             escape";
        let params =
          List.map (fun (name, ty) -> bind name (translate_local caller env e.span ty)) params
        in
        let result_context =
          match expected with
          | Some (Function (ps, r, _)) when List.length ps = List.length params ->
              List.iter2 (fun (p : binding) t -> compatible e.span p.typ t) params ps;
              Some r
          | _ -> None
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
              infer
                (List.map (fun b -> (b.name, b)) params @ env)
                context caller ?expected:result_context body)
        in
        let row =
          row_check e.span (fun () -> List.fold_left Effect_row.union Effect_row.empty !effects)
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
          | Result (a, b) -> Result (hide_local_dimensions a, hide_local_dimensions b)
          | Function (ps, r, row) ->
              Function (List.map hide_local_dimensions ps, hide_local_dimensions r, row)
          | Ranked (rs, t) -> Ranked (rs, hide_local_dimensions t)
          | t -> t
        in
        make
          (Function
             (List.map (fun (b : binding) -> b.typ) params, hide_local_dimensions body.typ, row))
          (Lambda (params, body))
    | Syntax.Call ({ node = Syntax.Name (("Ok" | "Err") as constructor); _ }, [ payload ])
      when (not (List.mem_assoc constructor env))
           && not
                (List.exists
                   (fun (f, _, _, _, _) -> f.Syntax.name = constructor)
                   runtime_interfaces) ->
        let ok = constructor = "Ok" in
        let a, b =
          match expected with
          | Some (Result (a, b)) -> (a, b)
          | _ -> error e.span "Result constructor needs an expected Result type"
        in
        let payload = recurse ~expected:(if ok then a else b) payload in
        compatible e.span (if ok then a else b) payload.typ;
        guard e.span "Result construction allocation";
        make (resolve_type (Result (a, b))) (Constructor (ok, payload))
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
          | None, Syntax.Lambda (parameters, _) ->
              Some
                (List.map (fun (_, typ) -> translate_local caller env callback.span typ) parameters)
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
                match element with
                | Record _ | Product _ | Result _ | Sum _ -> Some element
                | _ -> None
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
        let fn = recurse fn in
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
            require e.span (List.length ts = List.length args) "lambda argument count mismatch";
            let args = List.map2 (fun expected argument -> recurse ~expected argument) ts args in
            List.iter2 (fun t (a : term) -> compatible e.span t a.typ) ts args;
            make out (Primitive (`Apply, fn :: args))
        | _ -> error e.span "only direct functions and explicit lambdas are callable in this subset"
        )
  and named_application ~proof env context caller expected (e : Syntax.expr) name args =
    let make = term e.span in
    let source, dims, parameters, result, witness = find_function e.span name in
    require e.span (Hashtbl.mem symbols name <> proof) "unknown function or theorem";
    if List.mem name syntax.models then
      require e.span
        ((!specification && not !entry_condition) || List.mem caller syntax.models)
        "model functions are available only in proofs and postconditions";
    let supplied_instances =
      match e.node with
      | Syntax.TheoremApply _ | Syntax.Call ({ node = Syntax.Name _; _ }, _) -> []
      | Syntax.Call ({ node = Syntax.Index (_, arguments); _ }, _) ->
          let arguments = match arguments.node with Syntax.Tuple xs -> xs | _ -> [ arguments ] in
          List.map
            (fun (a : Syntax.expr) ->
              match a.node with
              | Syntax.Name name ->
                  let b = lookup a.span env name in
                  require a.span
                    (match b.typ with Capability _ -> true | _ -> false)
                    "instance argument must name an effect instance";
                  b
              | _ -> error a.span "instance argument must name an effect instance")
            arguments
      | _ -> assert false
    in
    let formal_instances = Hashtbl.find effect_environments name in
    require e.span
      (List.length formal_instances = List.length supplied_instances)
      "function needs one explicit instance argument per instance parameter";
    require e.span
      ((not !specification) || supplied_instances = [])
      "effect instances cannot be passed in specifications";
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
          (v.id, Effect_row.fresh v.name))
        (Hashtbl.find row_environments name)
    in
    let instance_labels =
      List.map2
        (fun (formal : binding) (actual : binding) -> (formal.uid, (actual.uid, actual.name)))
        formal_instances supplied_instances
    in
    let instantiate_row row =
      Effect_row.map_labels
        (fun ((uid, _) as label) ->
          Option.value (List.assoc_opt uid instance_labels) ~default:label)
        (Effect_row.instantiate row_variables row)
    in
    let instantiate_types typ =
      map_effect_rows instantiate_row
        (map_type_parameters
           (fun uid n ->
             Option.value (List.assoc_opt uid instances) ~default:(TypeParameter (uid, n)))
           typ)
    in
    let formal_types = List.map (fun (b : binding) -> instantiate_types b.typ) parameters in
    require e.span
      ((not !specification) || not (List.exists contains_permission formal_types))
      "borrowed resources cannot be passed in specifications";
    let result_type = instantiate_types result.typ in
    List.iter2
      (fun (formal : binding) (actual : binding) ->
        compatible e.span (instantiate_types formal.typ) actual.typ)
      formal_instances supplied_instances;
    Option.iter (fun expected -> compatible e.span expected result_type) expected;
    require e.span (List.length args = List.length parameters) "function argument count mismatch";
    let args =
      List.map2
        (fun expected a ->
          let argument = infer env context caller ~expected a in
          compatible a.span expected argument.typ;
          argument)
        formal_types args
    in
    List.iter (fun (_, row) -> Effect_row.close row) row_variables;
    let called_row = Effect_row.fresh (name ^ ".call") in
    inferred_rows := called_row :: !inferred_rows;
    effect_constraints :=
      (e.span, (fun () -> instantiate_row (Hashtbl.find function_rows name)), called_row)
      :: !effect_constraints;
    use_row e.span caller called_row;
    let resources =
      List.filter_map
        (fun (typ, (argument : term)) ->
          if contains_permission typ then
            match argument.node with
            | Variable b -> Some b
            | _ -> error argument.span "borrowed argument must be a direct resource binding"
          else None)
        (List.combine formal_types args)
    in
    let rec distinct = function
      | [] -> ()
      | resource :: rest ->
          List.iter
            (fun other ->
              require e.span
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
               let row = Effect_row.normalize row in
               require e.span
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
      args;
    resource_calls :=
      (e.span, resources, supplied_instances @ !callback_instances) :: !resource_calls;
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
      | Result (a, b) -> Result (instantiate a, instantiate b)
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
    let expected_arguments = List.map (fun typ -> instantiate (resolve_type typ)) formal_types in
    if !specification && (not proof) && source.total then
      List.iter2
        (fun expected argument ->
          require argument.span
            (shapes_established expected (resolve_type argument.typ))
            "total specification call requires established argument shapes")
        expected_arguments args;
    let call = make out (if proof then ProofApply (name, args) else Call (symbol name, args)) in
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
    let parameters = match callback.typ with Function (ps, _, _) -> ps | _ -> assert false in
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
    let builtin =
      match Operator.builtin_of_name spelling with
      | Some op -> op
      | None -> error e.Syntax.span "unsupported primitive %s" spelling
    in
    let name = (builtin :> Operator.primitive) in
    let descriptor = Operator.describe builtin in
    if List.length args <> descriptor.arity then
      error e.span "%s expects %d arguments" spelling descriptor.arity;
    let make = term e.Syntax.span in
    let infer_arg ?expected x = infer env context caller ?expected x in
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
        | Function (parameters, _, _) when List.length parameters = List.length ranks && ranks <> []
          ->
            List.iter2
              (fun rank parameter ->
                require e.span
                  (if rank = 0 then true
                   else match parameter with Array (_, ds) -> List.length ds = rank | _ -> false)
                  "ranked callback must match its declared cell rank")
              ranks parameters
        | _ -> error e.span "rank needs a pure callback arrow and one rank per parameter");
        guard e.span "ranked callback value construction";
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
            guard e.span "transpose allocation";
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
        guard e.span "axis permutation allocation";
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
            guard e.span "shape vector allocation";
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
          | Buffer s, Variable _ -> s
          | _ -> error e.span "buffer operation requires its scoped resource binding"
        in
        let arguments =
          match name with
          | `TryAppend ->
              let values =
                infer_arg
                  ~expected:(Array (Scalar scalar, [ Dynamic (fresh ()) ]))
                  (List.nth args 1)
              in
              (match values.typ with
              | Array (Scalar s, [ _ ]) when s = scalar -> ()
              | _ -> error e.span "tryAppend requires a vector with the buffer element type");
              [ buffer; values ]
          | `BufferReserve ->
              let capacity = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
              compatible capacity.span (Scalar Syntax.Nat) capacity.typ;
              guard e.span "buffer reserve allocation and initialized-prefix copy";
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
              guard e.span "buffer snapshot allocation";
              Array (Scalar scalar, [ Dynamic (fresh ()) ])
          | _ -> Scalar Syntax.Nat
        in
        make result (Primitive (name, arguments))
    | `ViewWrite ->
        require e.span (not !specification) "view writes need an execution state";
        let view = infer_arg (List.hd args) in
        let scalar =
          match view.typ with
          | Slice (s, _, _) -> s
          | _ -> error e.span "viewWrite needs an exclusive borrowed slice"
        in
        let index = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
        compatible index.span (Scalar Syntax.Nat) index.typ;
        let value = infer_arg ~expected:(Scalar scalar) (List.nth args 2) in
        compatible value.span (Scalar scalar) value.typ;
        guard e.span "view index bounds before write";
        make unit (Primitive (name, [ view; index; value ]))
    | `Fill ->
        require e.span (not !specification) "view writes need an execution state";
        let view = infer_arg (List.hd args) in
        let s =
          match view.typ with
          | Slice (s, _, _) -> s
          | _ -> error e.span "fill needs an exclusive borrowed slice"
        in
        let value = infer_arg ~expected:(Scalar s) (List.nth args 1) in
        compatible value.span (Scalar s) value.typ;
        make unit (Primitive (name, [ view; value ]))
    | `Values | `ViewLength ->
        unary (fun view ->
            let s =
              match view.typ with
              | Slice (s, _, _) -> s
              | _ -> error e.span "%s needs a borrowed slice" spelling
            in
            let typ =
              if name = `ViewLength then Scalar Syntax.Nat
              else (
                guard e.span "slice snapshot allocation";
                Array (Scalar s, [ Dynamic (fresh ()) ]))
            in
            make typ (Primitive (name, [ view ])))
    | `Independent -> (
        let xs = List.map infer_arg args in
        let rec separate a b =
          match (a, b) with
          | (fork, x) :: xs, (other, y) :: ys when fork = other -> x <> y || separate xs ys
          | _ -> false
        in
        match ((List.hd xs).typ, (List.nth xs 1).typ) with
        | Slice (_, a, left), Slice (_, b, right) when a = b && separate left right ->
            make bool (Primitive (name, xs))
        | _ -> error e.span "independence requires disjoint paths in one borrow tree")
    | `Sum | `Product | `Minimum | `Maximum | `Sums ->
        unary ?expected:arithmetic_context (fun x ->
            let s =
              match vector x with
              | Scalar s when numeric s -> s
              | _ -> error e.span "numeric reduction requires numeric elements"
            in
            guard e.span "reduction arithmetic, domain, and allocation";
            make (if name = `Sums then x.typ else Scalar s) (Primitive (name, [ x ])))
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
            guard e.span "iota allocation";
            let d =
              match x.node with
              | Number n -> Known n
              | Variable b when not b.mutable_ -> Symbol (b.uid, b.name)
              | Variable _ -> Dynamic (fresh ())
              | _ -> Dynamic (fresh ())
            in
            make (Array (Scalar Syntax.Nat, [ d ])) (Primitive (name, [ x ])))
    | `Grade | `Sort | `Reverse ->
        unary ?expected (fun x ->
            let s = vector x in
            if name <> `Reverse then
              require e.span
                (match s with Scalar s -> numeric s | _ -> false)
                "sort requires scalar integer ordering";
            guard e.span "array allocation";
            make
              (if name = `Grade then Array (Scalar Syntax.Nat, dimensions_of x.typ) else x.typ)
              (Primitive (name, [ x ])))
    | `AncestorAt | `Ancestor ->
        let parent =
          infer_arg ~expected:(Array (Scalar Syntax.Nat, [ Dynamic (fresh ()) ])) (List.hd args)
        in
        require parent.span
          (vector parent = Scalar Syntax.Nat)
          "ancestry requires a Nat parent vector";
        let index = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 1) in
        let last = infer_arg ~expected:(Scalar Syntax.Nat) (List.nth args 2) in
        compatible index.span (Scalar Syntax.Nat) index.typ;
        compatible last.span (Scalar Syntax.Nat) last.typ;
        guard e.span "parent vector and ancestry index bounds before traversal";
        make
          (if name = `AncestorAt then Scalar Syntax.Nat else bool)
          (Primitive (name, [ parent; index; last ]))
    | `Sorted ->
        unary (fun x ->
            let s = vector x in
            require e.span
              (match s with Scalar s -> numeric s | _ -> false)
              "sorted requires scalar numeric elements";
            make bool (Primitive (name, [ x ])))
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
        let scalar =
          match element a.typ with
          | Some scalar -> scalar
          | None -> error e.span "%s needs scalar or array operands" spelling
        in
        let b = infer_arg ~expected:(Scalar scalar) (List.nth args 1) in
        let out = lifted e.span a.typ b.typ in
        let rec equality_visible = function
          | Record (name, _, _, fields) ->
              representation_access caller name
              && List.for_all (fun (_, t) -> equality_visible t) fields
          | Array (t, _) -> equality_visible t
          | Product ts -> List.for_all equality_visible ts
          | Result (a, b) -> equality_visible a && equality_visible b
          | Sum (name, _, vs) ->
              representation_access caller name
              && List.for_all (fun (_, t) -> Option.fold ~none:true ~some:equality_visible t) vs
          | _ -> true
        in
        require e.span
          (name <> `Eq || equality_visible out)
          "opaque representation equality requires its defining module";
        require e.span
          (numeric_type out || name = `Eq)
          "numeric primitive requires numeric operands";
        let out =
          if name = `Eq then
            match out with Array (_, ds) -> Array (Scalar Syntax.Bool, ds) | _ -> bool
          else out
        in
        guard e.span "lifted operation domain and allocation";
        make out (Primitive (name, [ a; b ]))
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
        guard e.span "concat allocation";
        make (Array (s, [ Dynamic (fresh ()) ])) (Primitive (name, [ a; b ]))
    | `Map ->
        let input_expected =
          match (List.hd args).Syntax.node with
          | Syntax.Lambda ([ (_, t) ], _) ->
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
        let rec total t =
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
          | Primitive (name, xs) -> Operator.total_primitive name && List.for_all total xs
          | Conditional (c, a, b) -> total c && total a && total b
          | Block body -> total_block t.typ body
          | Lambda _ -> true
          | Projection (x, _) -> total x
          | Constructor (ok, x) -> (
              total x
              &&
              match t.typ with
              | Result (a, b) -> shapes_established (if ok then a else b) x.typ
              | _ -> false)
          | Variant (name, payload) -> (
              List.for_all total (Option.to_list payload)
              &&
              match (t.typ, payload) with
              | Sum (_, _, variants), Some x ->
                  shapes_established (Option.get (List.assoc name variants)) x.typ
              | _ -> true)
          | MatchSum (x, arms) -> total x && List.for_all (fun (_, _, t) -> total t) arms
          | MatchResult (x, _, a, _, b) -> total x && total a && total b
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
        and total_block expected = function
          | [] -> expected = unit
          | { operation = Bind (b, x); _ } :: rest when not b.mutable_ ->
              shapes_established b.typ x.typ && total x && total_block expected rest
          | [ { operation = Return x; _ } ] -> shapes_established expected x.typ && total x
          | [ { operation = Branch (c, a, b); _ } ] ->
              total c && total_block expected a && total_block expected b
          | _ -> false
        in
        require f.span
          (match f.node with Lambda (_, body) -> total body | _ -> false)
          "map requires a pure total callback; this callback's domain or termination is not \
           established";
        let out = match f.typ with Function (_, s, _) -> s | _ -> assert false in
        guard e.span "map allocation";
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
            require e.span
              (match element x.typ with
              | Some Syntax.Bool -> true
              | Some s -> numeric s
              | None -> false)
              "toInteger requires boolean or numeric elements";
            make
              (match x.typ with
              | Array (_, ds) -> Array (Scalar Syntax.Integer, ds)
              | _ -> Scalar Syntax.Integer)
              (Primitive (name, [ x ])))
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
    | `Apply | `ViewAt | `RankCallback | `RankValue -> assert false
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
          let t = infer env context caller ~expected:(Option.get wanted) x in
          compatible t.span (Option.get wanted) t.typ;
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
      when (Operator.is_callback name
           || List.exists (fun (f, _, _, _, _) -> f.Syntax.name = name) runtime_interfaces)
           && not (List.mem_assoc name env) ->
        (match List.find_opt (fun (f, _, _, _, _) -> f.Syntax.name = name) runtime_interfaces with
        | Some (source, _, _, _, _) ->
            require at
              (source.effects = [] && source.effect_tail = None)
              "array callbacks cannot perform external effects";
            require at
              (not
                 (List.exists
                    (fun (_, typ) -> match typ with Syntax.Borrowed _ -> true | _ -> false)
                    source.parameters))
              "borrowed functions require direct calls; array callbacks have value parameters"
        | None -> ());
        let ps = List.mapi (fun i ty -> bind ("arg" ^ string_of_int i) ty) parameters in
        let args = List.map (fun b -> Syntax.expr at (Syntax.Name b.name)) ps in
        let call = Syntax.expr at (Syntax.Call (Syntax.expr at (Syntax.Name name), args)) in
        let body =
          infer (List.map (fun b -> (b.name, b)) ps @ env) context caller ?expected:result call
        in
        term at (Function (parameters, body.typ, Effect_row.empty)) (Lambda (ps, body))
    | _ -> (
        let expected = Option.map (fun r -> Function (parameters, r, Effect_row.empty)) result in
        let f = infer env context caller ?expected e in
        match f.typ with
        | Function (ps, _, _) when List.length ps = List.length parameters ->
            List.iter2 (compatible at) ps parameters;
            f
        | _ -> error at "function argument has incompatible type")
  and check_block caller requires return_type register_result =
    let rec check env context stmts =
      match stmts with
      | [] -> ([], env)
      | (s : Syntax.stmt) :: rest ->
          let operation, env', context' =
            match s.statement with
            | Syntax.Let (mutable_, name, annotation, x) ->
                let expected = Option.map (translate_local caller env s.span) annotation in
                let x = infer env context caller ?expected x in
                require s.span
                  (not (contains_permission x.typ))
                  "borrowed permissions cannot be copied into a value";
                Option.iter (fun t -> compatible s.span t x.typ) expected;
                let b = bind ~mutable_ name (Option.value expected ~default:x.typ) in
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
                let x = infer env context caller x in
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
                let x = infer env context caller ~expected:b.typ x in
                compatible s.span b.typ x.typ;
                (Set (b, x), env, requires)
            | Syntax.Return x ->
                let expected = return_type () in
                let x = infer env context caller ?expected x in
                require s.span
                  (not (contains_permission x.typ))
                  "borrowed permissions cannot escape through a return value";
                Option.iter (fun t -> compatible s.span t x.typ) expected;
                register_result x.typ;
                (Return x, env, context)
            | Syntax.Assert x ->
                let x = infer env context caller ~expected:bool x in
                compatible s.span bool x.typ;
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
                      let claim = infer env context caller ~expected:bool claim in
                      compatible claim.span bool claim.typ;
                      let application =
                        match reference.arguments with
                        | Some arguments when user ->
                            Some
                              (infer env context caller ~expected:bool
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
                  let value = infer env context caller ?expected expression in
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
                        infer env context caller ~expected:bool
                          (Syntax.expr r.at (Syntax.TheoremApply (r.lemma, arguments)))
                      in
                      applications := (r, proof_application application.id) :: !applications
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
                let x = infer env context caller x in
                (Eval x, env, if term_has_effects x then requires else context)
            | Syntax.While (c, invs, dec, body) ->
                let c = infer env context caller ~expected:bool c in
                compatible s.span bool c.typ;
                require c.span
                  (not (term_has_effects c))
                  "loop guards with effects require explicit sequencing in this subset";
                let invs =
                  in_specification (fun () ->
                      List.map
                        (fun i ->
                          let i = infer env context caller ~expected:bool i in
                          compatible i.span bool i.typ;
                          i)
                        invs)
                in
                let dec =
                  in_specification (fun () ->
                      Option.map
                        (fun d ->
                          let d = infer env context caller d in
                          require d.span (numeric_type d.typ) "decreases requires a number";
                          d)
                        dec)
                in
                let body, _ = check env (c :: requires) body in
                (Loop (c, invs, dec, body), env, requires)
            | Syntax.Branch (c, yes, no) ->
                let c = infer env context caller ~expected:bool c in
                compatible c.span bool c.typ;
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
                      (scalar, parent.uid, [], `Size)
                  | Slice (scalar, root, path) -> (scalar, root, path, `ViewLength)
                  | Buffer scalar when checked -> (scalar, parent.uid, [], `BufferLength)
                  | _ ->
                      error s.span
                        "split borrow requires a mutable vector or view; buffers require \
                         splitMutChecked"
                in
                require s.span
                  (left <> right && left <> name && right <> name)
                  "split names must be distinct from the parent";
                let cut = infer env context caller ~expected:(Scalar Syntax.Nat) cut in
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
                let left = bind left (Slice (scalar, root, path @ [ (fork, true) ]))
                and right = bind right (Slice (scalar, root, path @ [ (fork, false) ])) in
                (match parent.typ with
                | Array _ -> guard s.span "borrow snapshot allocation"
                | _ -> ());
                if checked then guard s.span "checked split boundary before view formation";
                Hashtbl.add frozen parent.uid ();
                let body, _ =
                  Fun.protect
                    ~finally:(fun () -> Hashtbl.remove frozen parent.uid)
                    (fun () -> check ((left.name, left) :: (right.name, right) :: env) context body)
                in
                (Borrow (parent, cut, left, right, body), env, requires)
            | Syntax.BufferView (name, view, body) ->
                let parent = lookup s.span env name in
                let scalar =
                  match parent.typ with
                  | Buffer scalar -> scalar
                  | _ -> error s.span "bufferView requires a scoped buffer"
                in
                require s.span (name <> view) "view name must differ from its buffer";
                let view = bind view (Slice (scalar, parent.uid, [])) in
                Hashtbl.add frozen parent.uid ();
                let body, _ =
                  Fun.protect
                    ~finally:(fun () -> Hashtbl.remove frozen parent.uid)
                    (fun () -> check ((view.name, view) :: env) context body)
                in
                (BufferView (parent, view, body), env, requires)
            | Syntax.Region (name, body) ->
                let region = bind name (Capability RegionScope) in
                let body, _ = check env context body in
                (Region (region, body), env, requires)
            | Syntax.Buffer (name, scalar, capacity, body) ->
                require s.span
                  (numeric scalar || scalar = Syntax.Bool)
                  "buffers support numeric and Bool elements";
                let capacity = infer env context caller ~expected:(Scalar Syntax.Nat) capacity in
                compatible capacity.span (Scalar Syntax.Nat) capacity.typ;
                let buffer = bind name (Buffer scalar) in
                guard s.span "buffer capacity and private storage allocation";
                let body, _ = check ((name, buffer) :: env) context body in
                (BufferScope (buffer, capacity, body), env, requires)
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
                  in_specification (fun () -> infer env [] record.record_name ~expected:bool source)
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
  List.iter
    (fun (t : Syntax.theorem) ->
      let source, dims, parameters, _, _ = find_function t.span t.theorem_name in
      let env = List.map (fun b -> (b.name, b)) (parameters @ dims) in
      let formula =
        in_specification ~public:t.public_ (fun () ->
            infer env [] source.Syntax.name ~expected:bool t.proposition)
      in
      compatible t.span bool formula.typ;
      Hashtbl.add proof_templates t.theorem_name (parameters, dims, formula))
    syntax.theorems;
  let checked_functions =
    List.map
      (fun (source, dims, params, result, witness) ->
        let instances = Hashtbl.find effect_environments source.Syntax.name in
        let env = List.map (fun b -> (b.name, b)) (instances @ params @ dims) in
        if List.mem source.name syntax.models then
          require source.span
            (source.total && source.effects = [] && source.effect_tail = None && instances = []
           && source.requires = []
            && not (List.exists (fun (param : binding) -> contains_permission param.typ) params))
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
                      let t = infer env [] source.Syntax.name ~expected:bool e in
                      compatible e.span bool t.typ;
                      t)
                    source.requires))
        in
        let post_env = List.map (fun b -> (b.name, b)) (result :: Option.to_list witness) @ env in
        let ensures =
          in_specification ~public:(List.mem source.name syntax.module_exports) (fun () ->
              List.map
                (fun e ->
                  let t = infer post_env requires source.name ~expected:bool e in
                  compatible e.span bool t.typ;
                  t)
                source.ensures)
        in
        let failures =
          List.map
            (fun (name, annotation, (condition : Syntax.expr)) ->
              require condition.Syntax.span
                (not
                   (List.mem_assoc name env || name = source.result || Some name = source.witness))
                "failure binder must be distinct from function header bindings";
              let payload = translate_local source.name env condition.span annotation in
              require condition.span
                (List.exists
                   (fun (instance : binding) ->
                     match instance.typ with
                     | typ ->
                         List.exists
                           (fun (_, request, response) ->
                             response = Abort && same_failure_type payload request)
                           (effect_operations typ))
                   instances)
                "fails requires a matching Fail instance parameter";
              let failure = bind name payload in
              let condition =
                in_specification ~public:(List.mem source.name syntax.module_exports) (fun () ->
                    infer ((name, failure) :: env) requires source.name ~expected:bool condition)
              in
              compatible condition.span bool condition.typ;
              (failure, condition))
            source.failures
        in
        List.iteri
          (fun ordinal ((failure : binding), condition) ->
            require condition.span
              (not
                 (List.exists
                    (fun ((other : binding), _) -> same_failure_type failure.typ other.typ)
                    (List.filteri (fun i _ -> i < ordinal) failures)))
              "duplicate fails payload type")
          failures;
        let result_expected =
          match result.typ with
          | Array (s, _) when Option.is_some witness -> Array (s, [ Dynamic (fresh ()) ])
          | t -> t
        in
        let source_body =
          if result.typ = unit then source.body else Syntax.yield_tail source.body
        in
        let body, _ =
          check_block source.name requires
            (fun () -> Some result_expected)
            (fun _ -> ())
            env requires source_body
        in
        if
          (not interface_only)
          && (not (List.mem source.name syntax.externals))
          && result.typ <> unit
          && not (cannot_fall_through body)
        then error source.span "function %s may finish without a result" source.name;
        {
          symbol = symbol source.name;
          source;
          instances;
          parameters = params;
          dimensions = dims;
          result;
          witness;
          requires;
          ensures;
          failures;
          body;
        })
      runtime_interfaces
  in
  let rec reader_captures visiting (instance : binding) =
    if List.mem instance.uid visiting then None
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
        Some (if match b.typ with Slice _ | Buffer _ -> true | _ -> b.mutable_ then [ b ] else [])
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
      if resources <> [] then
        List.iter
          (fun (instance : binding) ->
            match instance.typ with
            | typ when resumable_effect typ ->
                let captured =
                  match reader_captures [] instance with
                  | Some captured -> captured
                  | None -> error at "Reader capture footprint is unknown for a borrowed call"
                in
                List.iter
                  (fun borrowed ->
                    List.iter
                      (fun captured ->
                        require at
                          (disjoint_resources borrowed captured)
                          "Reader clause overlaps an exclusively borrowed argument")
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
  let constraints = List.rev !effect_constraints in
  let propagate () =
    List.iter
      (fun (at, actual, expected) ->
        let actual = Effect_row.normalize (actual ()) in
        let known =
          match actual.tail with
          | Some v when not v.rigid -> { actual with tail = None }
          | _ -> actual
        in
        row_check at (fun () -> Effect_row.include_ known expected))
      constraints
  in
  for _ = 0 to List.length constraints do
    propagate ()
  done;
  Hashtbl.iter (fun _ row -> Effect_row.close row) function_rows;
  List.iter Effect_row.close !inferred_rows;
  propagate ();
  List.iter
    (fun (at, uid, typ) ->
      require at
        (not (type_uses_instance uid (resolve_type typ)))
        "handled effect instance escapes in the result type")
    !effect_escape_checks;
  let checked_type typ =
    let typ = map_effect_rows Effect_row.normalize typ in
    let typ = resolve_type typ in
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
          source =
            {
              f.source with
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
          failures = List.map (fun (b, t) -> (binding b, term t)) f.failures;
          body = block f.body;
        })
      checked_functions
  in
  {
    functions = Array.of_list functions;
    syntax = { syntax with functions = List.map (fun f -> f.source) functions };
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

let check syntax = check_program ~interface_only:false syntax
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
  | Resume (b, x) -> fprintf fmt "resume %s(%a)" b.name format_term x
  | ResumeScope (_, x) -> format_term fmt x
  | Perform (b, op, args) ->
      let name =
        match op with
        | File op -> Operator.file_name op
        | Scoped_operation ordinal ->
            let name, _, _ = List.nth (effect_operations b.typ) ordinal in
            name
      in
      let instance = if ids then Printf.sprintf "%s#%d" b.name b.uid else b.name in
      fprintf fmt "perform %s.%s(%a)" instance name terms args
  | Handle (b, body, _, _, _) ->
      let instance = if ids then Printf.sprintf "%s#%d" b.name b.uid else b.name in
      fprintf fmt "handle %s in %a" instance format_term body
  | Constructor (ok, x) -> fprintf fmt "%s(%a)" (if ok then "Ok" else "Err") format_term x
  | Projection (({ typ = Record (_, _, _, fields); _ } as x), index) when not ids ->
      fprintf fmt "%a.%s" format_term x (fst (List.nth fields index))
  | Projection (x, index) -> fprintf fmt "%a.%d" format_term x index
  | RecordLiteral (name, members) ->
      fprintf fmt "%s{%a}" name
        (pp_print_list
           ~pp_sep:(fun f () -> fprintf f ", ")
           (fun f (n, x) -> fprintf f "%s=%a" n format_term x))
        members
  | MatchResult (x, _, _, _, _) -> fprintf fmt "match %a" format_term x
  | Variant (name, None) -> pp_print_string fmt name
  | Variant (name, Some payload) -> fprintf fmt "%s(%a)" name format_term payload
  | MatchSum (x, _) -> fprintf fmt "match %a" format_term x
  | Block _ -> fprintf fmt "do … end"

let format_term = print_term ~ids:true ~value:(fun _ -> None)
let term_string t = Format.asprintf "%a" format_term t

let diagnostic_term ?(value = fun _ -> None) t =
  Format.asprintf "%a" (print_term ~ids:false ~value) t
