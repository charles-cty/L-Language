open Core
module StringSet = Set.Make (String)
include Logic_term
include Vcgen.Source

type evidence = {
  subject : string;
  goal : string;
  rule : expression Proof_rule.t option;
  dependencies : string list;
  assumptions : expression list;
  proposition : expression;
  origin : obligation option;
  outcome : Diagnostic.outcome;
}

type symbolic_handler = {
  protocol : Core.resumption;
  instance : Core.binding option;
  dispatch :
    ((int * string) * symbolic_handler) list ->
    Core.term ->
    summary:bool ->
    Vcgen.env ->
    Vcgen.context ->
    expression list ->
    Vcgen.post ->
    unit;
}

let proved evidence = Option.is_some evidence.rule
let status_name evidence = if proved evidence then "proved" else "unproved"

let goal_kind evidence =
  match evidence.origin with
  (* Only structural termination and loop measures have no source predicate. *)
  | None -> "termination"
  | Some { site; _ } -> (
      match site with
      | Evaluation | Assertion -> "runtime_check"
      | Requirement _ -> "precondition"
      | Postcondition -> "postcondition"
      | Failure_postcondition -> "failure_postcondition"
      | Operation_boundary _ -> "operation_boundary"
      | Operation_request _ -> "operation_request"
      | Operation_response _ -> "operation_response"
      | Missing_evidence _ -> "missing_evidence"
      | Handler_contract _ -> "handler_contract"
      | Closure_termination -> "termination"
      | Closure_safety -> "runtime_check"
      | Entry | Preservation _ -> "invariant"
      | Proof_step _ -> "proof")

let rule_name evidence =
  Option.fold evidence.rule ~none:"remaining mathematical obligation" ~some:Proof_rule.name

(* This layer retains source types even when symbolic evaluation eliminates
   a term, for example a constant map or an empty gather. Dimension identities
   belong to the checked source, independently of fresh logical variables. *)
type source_sort = { result_type : typ; access : index_kind option }

let source_sort (term : term) =
  let access =
    match term.node with
    | Index (a, i) -> (
        match Core.index_signature a.typ i.typ with
        | Some (kind, result) when result = term.typ -> Some kind
        | _ -> invalid_arg "inconsistent checked index signature")
    | _ -> None
  in
  { result_type = term.typ; access }

type report = { goals : evidence list; sorts : source_sort IntMap.t; requests : Smt.request list }
type match_arm = { tag : Proof_symbol.t; binder : (int * typ) option; arm_body : expression }

let match_expression = function
  | Op (`MatchSum, Op (`Nominal nominal, []) :: subject :: arms) -> Some (nominal, subject, arms)
  | _ -> None

let match_arms arms =
  List.map
    (function
      | Op (`SumArm, [ Op (tag, []); body ]) -> { tag; binder = None; arm_body = body }
      | Op (`SumArm, [ Op (tag, []); V (id, typ); body ]) ->
          { tag; binder = Some (id, typ); arm_body = body }
      | _ -> invalid_arg "invalid proof match arm")
    arms

let constructor_expression nominal tag payload =
  Op (`Variant, Op (`Nominal nominal, []) :: Op (tag, []) :: payload)

let constructor_payload nominal = function
  | Op (`Variant, Op (`Nominal name, []) :: Op (tag, []) :: payload) when nominal = name ->
      Some (tag, payload)
  | _ -> None

let rec shape_independent_type = function
  | Array _ -> false
  | Product fields -> List.for_all shape_independent_type fields
  | Record (_, _, _, fields) -> List.for_all (fun (_, typ) -> shape_independent_type typ) fields
  | Sum (_, _, variants) ->
      List.for_all
        (fun (_, payload) -> Option.fold ~none:true ~some:shape_independent_type payload)
        variants
  | _ -> true

let rec expression_type = function
  | Op (`RefRead, [ reference ]) -> (
      match expression_type reference with Some (Storage (t, Cell _)) -> Some t | _ -> None)
  | Closure (source, _) -> Some source.typ
  | Op (`Call (_, _, result :: _), _) -> Some result
  | Op (`Apply, callback :: _) -> (
      match expression_type callback with
      | Some (Function (_, result, _)) -> Some result
      | _ -> None)
  | V (_, typ) -> Some typ
  | N _ -> Some (Scalar Syntax.Integer)
  | B _ | Op ((#Operator.comparison | `Equal | `NotEqual | `Not | `And | `Or | `Implies | `Iff), _)
    ->
      Some (Scalar Syntax.Bool)
  | Op (`Pointwise (_, lifting), [ a; b ]) -> (
      let array = if lifting = `Scalar_array then b else a in
      match expression_type array with
      | Some (Array (_, dims)) -> Some (Array (Scalar Syntax.Bool, dims))
      | _ -> None)
  | Op (`SelectionIndex, _) -> Some (Scalar Syntax.Nat)
  | Op (((`Foldl | `Foldr) as operation), [ callback; seed; _ ]) -> (
      let accumulator =
        match (operation, callback) with
        | `Foldl, Op (`Lambda, [ V (_, typ); _; _ ]) | `Foldr, Op (`Lambda, [ _; V (_, typ); _ ]) ->
            Some typ
        | _ -> (
            match expression_type callback with
            | Some (Function ([ left; right ], _, _)) ->
                Some (if operation = `Foldr then right else left)
            | _ -> None)
      in
      (* Each result has the seed's type. Callback parameters can have narrower shapes. *)
      match accumulator with
      | Some typ when shape_independent_type typ -> Some typ
      | _ -> expression_type seed)
  | Op (`RankCallback, [ value ]) -> (
      match expression_type value with Some (Ranked (_, callback)) -> Some callback | _ -> None)
  | Op (`BufferValues, [ V (id, Storage (scalar, Owner)) ]) when scalar <> Scalar Syntax.Unit ->
      Some (Array (scalar, [ Dynamic id ]))
  | Op (`Projection, [ value; N index ]) when Z.fits_int index && Z.sign index >= 0 ->
      let fields =
        match expression_type value with
        | Some (Record (_, _, _, fields)) -> List.map snd fields
        | Some (Product ts) -> ts
        | _ -> []
      in
      List.nth_opt fields (Z.to_int index)
  | Op (`Index, [ value; _ ]) -> (
      match expression_type value with Some (Array (element, _)) -> Some element | _ -> None)
  | Gather (value, indices) -> (
      match (expression_type value, expression_type indices) with
      | Some (Array (element, [ _ ])), Some (Array (_, shape)) -> Some (Array (element, shape))
      | _ -> None)
  | Op ((`Plus | `Minus | `Times | `Divide), [ a; b ]) -> (
      match (expression_type a, expression_type b) with
      | (Some (Array _) as t), _ | _, (Some (Array _) as t) -> t
      | (Some (Scalar _) as t), Some (Scalar _) -> t
      | _ -> None)
  | Op (`Minus, [ a ]) -> expression_type a
  | _ -> None

let product dimensions =
  match dimensions with
  | [] -> N Z.one
  | first :: rest ->
      List.fold_left (fun size dimension -> Op (`Times, [ size; dimension ])) first rest

let axis_permutation rank = function
  | Op (`Vector, values) when List.for_all (function N n -> Z.fits_int n | _ -> false) values ->
      let axes = List.map (function N n -> Z.to_int n | _ -> assert false) values in
      if List.sort compare axes = List.init rank Fun.id then Some axes else None
  | _ -> None

let rec array_shape = function
  | Op (`Index, [ Op (`Vector, first :: rest); _ ])
    when Option.is_some (array_shape first)
         && List.for_all (fun value -> array_shape value = array_shape first) rest ->
      array_shape first
  | (Op ((`Index | `Apply | `Projection), _) | Op (`Call _, _) | V _) as array -> (
      match expression_type array with
      | Some (Array (_, dimensions)) ->
          Some
            (List.mapi
               (fun axis -> function
                 | Known n -> N n
                 | Symbol (id, _) -> V (id, Scalar Syntax.Nat)
                 | Dynamic _ ->
                     if List.length dimensions = 1 then Op (`Size, [ array ])
                     else Op (`Axis, [ array; N (Z.of_int axis) ]))
               dimensions)
      | _ -> None)
  | Op (`Vector, values) -> Some [ N (Z.of_int (List.length values)) ]
  | Op (`Iota, [ length ]) -> Some [ length ]
  | Op (`Reshape, [ Op (`Vector, dimensions); _ ]) -> Some dimensions
  | Op (`Tabulate, [ Op (`Vector, dimensions); _ ]) -> Some dimensions
  | Op (`Transpose, [ array ]) -> Option.map List.rev (array_shape array)
  | Op (`PermuteAxes, [ order; array ]) ->
      Option.bind (array_shape array) (fun shape ->
          Option.map (List.map (List.nth shape)) (axis_permutation (List.length shape) order))
  | Op
      ( (`Update | `Scatter | `SegmentFill | `SegmentWrite | `SegmentReplace | `WriteRange),
        array :: _ ) ->
      array_shape array
  | Op (`Segment, [ _; _; length ]) -> Some [ length ]
  | Op (`Take, [ length; _ ]) -> Some [ length ]
  | Op (`Compress, [ _; _ ]) as array -> Some [ Op (`Size, [ array ]) ]
  | Op (`Drop, [ length; array ]) ->
      Option.map (function [ n ] -> [ Op (`Minus, [ n; length ]) ] | ds -> ds) (array_shape array)
  | Op (`Concat, [ a; b ]) -> (
      match (array_shape a, array_shape b) with
      | Some [ n ], Some [ m ] -> Some [ Op (`Plus, [ n; m ]) ]
      | _ -> None)
  | Op (`Scanl, [ _; _; array ]) ->
      Option.map (function [ n ] -> [ Op (`Plus, [ n; N Z.one ]) ] | ds -> ds) (array_shape array)
  | Gather (_, indices) -> array_shape indices
  | Op ((`Plus | `Minus | `Times | `Divide | `Pointwise _), args) -> List.find_map array_shape args
  | Op (`ToInteger, [ array ]) -> array_shape array
  | Op (`If, [ _; yes; no ]) when array_shape yes = array_shape no -> array_shape yes
  | Op (`BufferValues, [ state ]) -> Some [ Op (`BufferLength, [ state ]) ]
  | Op (`Values, [ view ]) -> Some [ Op (`ViewLength, [ view ]) ]
  | _ -> None

let rec scalar_element = function
  | Op (`Call (_, _, result :: _), _) -> Core.element result
  | Op (`Apply, _) as value -> (
      match expression_type value with Some (Scalar scalar) -> Some scalar | _ -> None)
  | V (_, Array (Scalar scalar, _)) | V (_, Scalar scalar) -> Some scalar
  | N _ -> Some Syntax.Integer
  | B _ | Op (#Operator.comparison, _) -> Some Syntax.Bool
  | Op (`Vector, values) ->
      if List.exists (fun value -> Option.is_some (array_shape value)) values then None
      else List.find_map scalar_element values
  | Op (`Iota, _) -> Some Syntax.Nat
  | Op (`PermuteAxes, [ _; array ]) -> scalar_element array
  | Op (`Pointwise _, _) -> Some Syntax.Bool
  | Op (`ToInteger, _) -> Some Syntax.Integer
  | Op (`Tabulate, [ _; Op (`Lambda, [ _; body ]) ]) ->
      if array_shape body = None then scalar_element body else None
  | Op (`Tabulate, [ _; callback ]) -> (
      match expression_type callback with
      | Some (Function ([ _ ], Scalar scalar, _)) -> Some scalar
      | _ -> None)
  | Op (`Reshape, [ _; array ]) | Op ((`Take | `Drop), [ _; array ]) -> scalar_element array
  | Op (`Compress, [ _; array ]) -> scalar_element array
  | Op (`Scanl, [ Op (`Lambda, [ V (_, Scalar scalar); _; _ ]); _; _ ]) -> Some scalar
  | Op (`If, [ _; yes; _ ]) -> scalar_element yes
  | Gather (array, _) | Op (`Index, [ array; _ ]) -> (
      match expression_type array with
      | Some (Array (Scalar scalar, _)) -> Some scalar
      | _ -> if Option.is_some (array_shape array) then scalar_element array else None)
  | Op
      ( ( `Plus | `Minus | `Times | `Divide | `Transpose | `Update | `Scatter | `Segment
        | `SegmentReplace | `WriteRange | `SegmentFill | `SegmentWrite | `Concat ),
        args ) ->
      List.find_map scalar_element args
  | _ -> None

let fresh_symbol context goal typ =
  let rec smallest minimum = function
    | Closure (_, value) -> smallest minimum value
    | V (id, _) -> min minimum id
    | Gather (a, i) -> List.fold_left smallest minimum [ a; i ]
    | Op (_, args) -> List.fold_left smallest minimum args
    | _ -> minimum
  in
  V (List.fold_left smallest (smallest 0 goal) context - 1, typ)

let freshen_proof_binders context goal formula =
  let next =
    match fresh_symbol context (Op (`Proof, [ goal; formula ])) (Scalar Syntax.Nat) with
    | V (id, _) -> ref id
    | _ -> assert false
  in
  let rec rewrite env = function
    | Closure (source, body) -> Closure (source, rewrite env body)
    | V (id, _) as value -> Option.value (IntMap.find_opt id env) ~default:value
    | Op (((`Forall | `Exists) as name), [ V (id, typ); domain; body ]) ->
        let binder = V (!next, typ) in
        decr next;
        Op (name, [ binder; rewrite env domain; rewrite (IntMap.add id binder env) body ])
    | Op (`Lambda, arguments) ->
        let rec bind env = function
          | [ body ] -> [ rewrite env body ]
          | V (id, typ) :: rest ->
              let binder = V (!next, typ) in
              decr next;
              binder :: bind (IntMap.add id binder env) rest
          | _ -> assert false
        in
        Op (`Lambda, bind env arguments)
    | Op (`SumArm, [ tag; V (id, typ); body ]) ->
        let binder = V (!next, typ) in
        decr next;
        Op (`SumArm, [ tag; binder; rewrite (IntMap.add id binder env) body ])
    | Gather (a, i) -> Gather (rewrite env a, rewrite env i)
    | Op (name, args) -> Op (name, List.map (rewrite env) args)
    | value -> value
  in
  rewrite IntMap.empty formula

let range_condition index length =
  Op (`And, [ Op (`Ge, [ index; N Z.zero ]); Op (`Lt, [ index; length ]) ])

let coordinate_value = function [ index ] -> index | indices -> Op (`Tuple, indices)

(* Coordinates must be fresh for the extents and the entire predicate,
   including values that do not occur in the array being enumerated. *)
let fresh_coordinates reserved value dimensions =
  let reserved = dimensions @ reserved in
  List.fold_left
    (fun indices _ -> fresh_symbol (indices @ reserved) value (Scalar Syntax.Nat) :: indices)
    [] dimensions
  |> List.rev

let bind_coordinates (quantifier : Operator.quantifier) coordinates dimensions body =
  List.fold_right2
    (fun binder length body ->
      Op ((quantifier :> Proof_symbol.t), [ binder; Op (`Iota, [ length ]); body ]))
    coordinates dimensions body

let quantify_shape ?(reserved = []) quantifier array dimensions predicate =
  let coordinates = fresh_coordinates reserved array dimensions in
  bind_coordinates quantifier coordinates dimensions (predicate (coordinate_value coordinates))

let quantify_cells quantifier array predicate =
  match array_shape array with
  | Some dimensions -> quantify_shape quantifier array dimensions predicate
  | None -> Unknown (-1)

let forall_cells = quantify_cells `Forall

let rec needs_shape_check expected actual =
  match (expected, actual) with
  | Storage (t, Cell _), Storage (u, Cell _) -> needs_shape_check t u
  | Array (t, ds), Array (u, es) -> ds <> es || needs_shape_check t u
  | Record (_, _, ds, []), Record (_, _, es, []) -> ds <> es
  | Record (_, _, _, ts), Record (_, _, _, us) ->
      List.exists2 (fun (_, t) (_, u) -> needs_shape_check t u) ts us
  | Product ts, Product us -> List.exists2 needs_shape_check ts us
  | Sum (_, _, vs), Sum (_, _, us) ->
      List.exists2
        (fun (_, t) (_, u) ->
          match (t, u) with Some t, Some u -> needs_shape_check t u | _ -> false)
        vs us
  | _ -> false

(* Theorem terms and contracts denote pure observations. They share the
   CBPV encoding of instructions and binders with executable expressions. *)
let formula t = Vcgen.reify IntMap.empty (Cbpv.specification t)
let expression = formula

let rec exists_expression predicate value =
  predicate value
  ||
  match value with
  | Closure (_, value) -> exists_expression predicate value
  | Gather (a, i) -> exists_expression predicate a || exists_expression predicate i
  | Op (_, args) -> List.exists (exists_expression predicate) args
  | _ -> false

(* Theory extensions reason only about completed observations. A binder, a
   closure and an evidence marker each hide their contents: a term under a
   binder mentions variables that are rigid in the enclosing goal, and a
   marker wraps a fact that is already in the context. A fact derived from
   either cannot be lifted out, so every extension enumerates [free_subterms]
   instead of all subterms.

   [exists_expression] above crosses binders on purpose: a rank or a callback
   buried in a quantified body is still an obligation. The two traversals are
   not interchangeable. *)
let opaque_head : Proof_symbol.t -> bool = function
  | `Forall | `Exists | `Lambda | `SumArm -> true
  | _ -> false

let rec free_subterms value =
  match value with
  | Op (head, _) when opaque_head head -> []
  | Closure _ -> []
  | Gather (a, i) -> (value :: free_subterms a) @ free_subterms i
  | Op (_, args) -> value :: List.concat_map free_subterms args
  | _ -> [ value ]

(* A stage derives the facts of one term once. The marker says the term has
   been handled, and [opaque_head] keeps a later stage from deriving facts
   from inside the marker itself. *)
let record_once context marker facts =
  if List.mem marker context then context else marker :: (facts @ context)

let has_rank = exists_expression (function Op (`Rank, _) -> true | _ -> false)

let has_axis_permutation =
  exists_expression (function Op ((`PermuteAxes | `Transpose), _) -> true | _ -> false)

let has_reshape = exists_expression (function Op (`Reshape, _) -> true | _ -> false)

let application = function
  | Op ((`Apply | `Foldl | `Foldr | `Scanl | `Tabulate | `Rank), _) -> true
  | _ -> false

let has_callback = exists_expression (function Closure _ -> true | x -> application x)
let has_application = exists_expression application

let rec rank_callback = function
  | Closure (_, callback) -> rank_callback callback
  | Op ((`RankValue | `RankCallback), [ callback ]) -> rank_callback callback
  | callback -> callback

let rec block_exists term body =
  List.exists
    (fun (statement : Cbpv.statement) ->
      match statement.operation with
      | Bind (_, x) | Set (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) ->
          term (Cbpv.origin x)
      | Have (x, _, _) -> term (Cbpv.origin x)
      | HaveBlock (x, proof) ->
          term (Cbpv.origin x)
          || List.exists (fun (_, value) -> term (Cbpv.origin value)) proof.formulas
      | Branch (c, a, b) -> term (Cbpv.origin c) || block_exists term a || block_exists term b
      | Loop (c, invariants, measure, body) ->
          List.exists (fun c -> term (Cbpv.origin c)) ((c :: invariants) @ Option.to_list measure)
          || block_exists term body
      | Lend (_, Storage.Split (cut, _, _), body)
      | Lend (_, Storage.Focus (cut, _), body)
      | Region (_, Some cut, body) ->
          term (Cbpv.origin cut) || block_exists term body
      | Region (_, None, body) | Lend (_, Storage.Whole _, body) -> block_exists term body)
    body

let block_has_expression predicate =
  let rec term t = predicate (expression t) || nested t
  and nested t =
    let inspect = match t.node with Block _ -> term | _ -> nested in
    List.exists inspect (Core.children t)
  in
  block_exists term

let block_has_rank = block_has_expression has_rank

let source_sorts normalized program =
  let sorts = ref IntMap.empty in
  let rec collect t =
    sorts := IntMap.add t.id (source_sort t) !sorts;
    List.iter collect (Core.children t)
  in
  List.iter
    (fun (_, h) ->
      List.iter collect h.handler_invariants;
      Option.iter (fun (_, goal) -> collect goal) h.answer_condition)
    (Core.handler_contracts program);
  List.iter
    (fun (_, (contract : Core.operation_contract)) ->
      Option.iter (fun (_, goal) -> collect goal) contract.request_condition;
      Option.iter (fun (_, _, goal) -> collect goal) contract.response_condition)
    (Core.operation_contracts program);
  List.iter
    (fun fn ->
      List.iter collect (fn.requires @ fn.ensures @ List.map snd fn.operation_conditions);
      ignore
        (block_exists
           (fun t ->
             collect t;
             false)
           (Cbpv.body normalized fn.symbol)))
    (Core.functions program);
  !sorts

let has_closure = exists_expression (function Closure _ -> true | _ -> false)

let rec stores_callable = function
  | Function _ | Ranked _ -> true
  | Array (element, _) -> stores_callable element
  | Product fields -> List.exists stores_callable fields
  | Record (_, _, _, fields) -> List.exists (fun (_, typ) -> stores_callable typ) fields
  | Sum (_, _, variants) ->
      List.exists
        (fun (_, payload) -> Option.fold ~none:false ~some:stores_callable payload)
        variants
  | _ -> false

let rec callable_value = function
  | Op (`Projection, [ aggregate; N index ]) as value -> (
      match callable_value aggregate with
      | Op ((`Tuple | `Record _), fields) when Z.fits_int index && Z.sign index >= 0 ->
          Option.fold ~none:value ~some:callable_value (List.nth_opt fields (Z.to_int index))
      | _ -> value)
  | Op (`Index, [ aggregate; N index ]) as value -> (
      match callable_value aggregate with
      | Op (`Vector, fields) when Z.fits_int index && Z.sign index >= 0 ->
          Option.fold ~none:value ~some:callable_value (List.nth_opt fields (Z.to_int index))
      | _ -> value)
  | Op (`Apply, callback :: arguments) as value -> (
      match callable_value callback with
      | Closure (_, Op (`Lambda, closed)) when List.length closed = List.length arguments + 1 ->
          let parameters = List.rev (List.tl (List.rev closed)) in
          let body = List.hd (List.rev closed) in
          let env =
            List.fold_left2
              (fun env parameter argument ->
                match parameter with V (id, _) -> IntMap.add id argument env | _ -> assert false)
              IntMap.empty parameters arguments
          in
          callable_value (substitute env body)
      | _ -> value)
  | value -> value

let rec explicit_elements = function
  | Op (`Vector, xs) -> Some xs
  | Op (`Reshape, [ _; xs ]) -> explicit_elements xs
  | _ -> None

let coordinate_components rank = function
  | x when rank = 1 -> Some [ x ]
  | Op (`Tuple, xs) when List.length xs = rank -> Some xs
  | _ -> None

let coordinate_rank = function Op (`Tuple, xs) -> List.length xs | _ -> 1

let coordinate_type = function
  | 0 -> Core.unit
  | 1 -> Scalar Syntax.Nat
  | count -> Product (List.init count (fun _ -> Scalar Syntax.Nat))

let coordinate_fields count index =
  if count = 1 then [ index ]
  else List.init count (fun axis -> Op (`Projection, [ index; N (Z.of_int axis) ]))

let rec rank_value_type = function
  | Scalar (Syntax.Bool | Nat | I64 | Integer | Unit | String) -> true
  | Array (element, _) -> rank_value_type element
  | Product fields -> List.for_all rank_value_type fields
  | Record (_, _, _, fields) -> List.for_all (fun (_, typ) -> rank_value_type typ) fields
  | Sum (_, _, variants) ->
      List.for_all (fun (_, typ) -> Option.fold ~none:true ~some:rank_value_type typ) variants
  | _ -> false

let rec rank_value = function
  | value when Option.fold ~none:false ~some:rank_value_type (expression_type value) -> true
  | Op ((`Tuple | `Variant | `Record _), _) -> true
  | Op (`If, [ _; yes; no ]) -> rank_value yes && rank_value no
  | value -> Option.is_some (scalar_element value) || Option.is_some (array_shape value)

let unary_rank_cell ~context ~goal rank array =
  match array_shape array with
  | Some dimensions when rank >= 0 && rank <= List.length dimensions ->
      let frame = List.filteri (fun axis _ -> axis < List.length dimensions - rank) dimensions in
      let cell = List.filteri (fun axis _ -> axis >= List.length dimensions - rank) dimensions in
      let frame_index = fresh_symbol context goal (coordinate_type (List.length frame)) in
      let frame_coordinates = coordinate_fields (List.length frame) frame_index in
      let contents =
        if frame = [] && rank > 0 then array
        else if rank = 0 then Op (`Index, [ array; coordinate_value frame_coordinates ])
        else
          let cell_index = fresh_symbol (frame_index :: context) goal (coordinate_type rank) in
          Op
            ( `Tabulate,
              [
                Op (`Vector, cell);
                Op
                  ( `Lambda,
                    [
                      cell_index;
                      Op
                        ( `Index,
                          [
                            array;
                            coordinate_value (frame_coordinates @ coordinate_fields rank cell_index);
                          ] );
                    ] );
              ] )
      in
      Some (frame, cell, frame_index, contents)
  | None when rank = 0 && rank_value array ->
      Some ([], [], fresh_symbol context goal Core.unit, array)
  | _ -> None

let rank_cells ~context ~goal ranks arrays =
  if List.length ranks <> List.length arrays || arrays = [] then None
  else
    let rec collect used cells ranks arrays =
      match (ranks, arrays) with
      | [], [] -> Some (List.rev cells)
      | rank :: ranks, array :: arrays -> (
          match unary_rank_cell ~context:used ~goal rank array with
          | Some ((_, _, index, contents) as cell) ->
              collect (contents :: index :: used) (cell :: cells) ranks arrays
          | None -> None)
      | _ -> None
    in
    Option.map
      (fun cells ->
        let frame =
          List.find_opt (fun (frame, _, _, _) -> frame <> []) cells
          |> Option.map (fun (frame, _, _, _) -> frame)
          |> Option.value ~default:[]
        in
        let parameter =
          match frame with
          | [] -> Core.unit
          | [ _ ] -> Scalar Syntax.Nat
          | axes -> Product (List.map (fun _ -> Scalar Syntax.Nat) axes)
        in
        let index =
          fresh_symbol
            (context @ List.concat_map (fun (_, _, index, contents) -> [ index; contents ]) cells)
            goal parameter
        in
        let values =
          List.map
            (fun (own, _, binder, value) ->
              if own = [] then value
              else
                substitute
                  (IntMap.singleton (match binder with V (id, _) -> id | _ -> assert false) index)
                  value)
            cells
        in
        (frame, index, cells, values))
      (collect context [] ranks arrays)

let rank_array_result ~goal frame frame_index result result_shape =
  let index =
    fresh_symbol [ frame_index; result ] goal
      (coordinate_type (List.length frame + List.length result_shape))
  in
  let coordinates = coordinate_fields (List.length frame + List.length result_shape) index in
  let frame_coordinates = List.filteri (fun axis _ -> axis < List.length frame) coordinates in
  let cell_coordinates = List.filteri (fun axis _ -> axis >= List.length frame) coordinates in
  let result =
    substitute
      (IntMap.singleton
         (match frame_index with V (id, _) -> id | _ -> assert false)
         (coordinate_value frame_coordinates))
      result
  in
  Op
    ( `Tabulate,
      [
        Op (`Vector, frame @ result_shape);
        Op (`Lambda, [ index; Op (`Index, [ result; coordinate_value cell_coordinates ]) ]);
      ] )

let coordinate_separation rank a b =
  match (coordinate_components rank a, coordinate_components rank b) with
  | Some xs, Some ys ->
      Some
        (List.fold_right2
           (fun x y rest -> Op (`Or, [ Op (`NotEqual, [ x; y ]); rest ]))
           xs ys (B false))
  | _ -> None

let fold_unroll_limit operation callback =
  match rank_callback callback with
  | Op (`Lambda, [ V (left, _); V (right, _); body ]) ->
      let accumulator = if operation = `Foldr then right else left in
      let rec measure = function
        | V (id, _) -> (1, if id = accumulator then 1 else 0)
        | Op (_, args) ->
            List.fold_left
              (fun (size, uses) arg ->
                let child_size, child_uses = measure arg in
                (min 2049 (size + child_size), min 2049 (uses + child_uses)))
              (1, 0) args
        | _ -> (1, 0)
      in
      let body_size, uses = measure body in
      let rec limit steps size =
        if steps = 64 then steps
        else
          let next = body_size + (uses * size) in
          if next > 2048 then steps else limit (steps + 1) next
      in
      limit 0 1
  | callback -> (
      match expression_type callback with Some (Function ([ _; _ ], _, _)) -> 64 | _ -> 0)

(* An unknown shape does not establish scalar broadcasting. In particular,
   an opaque array can be paired with a literal vector. *)
let rec known_scalar value =
  match value with
  | Op ((`Plus | `Minus | `Times | `Divide | `ToInteger), operands) ->
      List.for_all known_scalar operands
  | Op (`If, [ _; yes; no ]) -> known_scalar yes && known_scalar no
  | Op ((`Size | `RankOf | `BufferLength | `BufferCapacity | `ViewLength), _) -> true
  | _ -> ( match expression_type value with Some (Scalar _) -> true | _ -> false)

(* A lifted primitive has the same scalar interpretation at an arbitrary
   coordinate and at the last element of an append. *)
let scalar_operation : Proof_symbol.t -> Proof_symbol.t option = function
  | `Pointwise (comparison, _) -> Some (comparison :> Proof_symbol.t)
  | (`Plus | `Minus | `Times | `Divide | `ToInteger) as op -> Some op
  | _ -> None

let rec normalize = function
  | Closure (_, value) -> normalize value
  | Gather (array, indices) -> (
      let array = normalize array and indices = normalize indices in
      match array with
      | Gather (source, outer) -> normalize (Gather (source, Gather (outer, indices)))
      | _ -> Gather (array, indices))
  | Op (name, args) -> (
      let args = List.map normalize args in
      match (name, args) with
      | `RefRead, [ Op (`ReferenceValue, [ value ]) ] -> value
      | `RefBorrow, [ source; Op (`Tuple, steps) ] ->
          let contents =
            match source with
            | Op (`ReferenceValue, [ value ]) -> value
            | Op (`ReferenceState, _) -> Op (`RefRead, [ source ])
            | _ -> (
                match expression_type source with
                | Some (Storage (_, Cell _)) -> Op (`RefRead, [ source ])
                | _ -> source)
          in
          let value =
            List.fold_left
              (fun value -> function
                | Op (`Tuple, [ B field; index ]) ->
                    normalize (Op ((if field then `Projection else `Index), [ value; index ]))
                | _ -> Unknown 0)
              contents steps
          in
          Op (`ReferenceValue, [ value ])
      | `Pointwise (cmp, `Array_array), [ Op (`Vector, xs); Op (`Vector, ys) ] ->
          if List.length xs <> List.length ys then Op (name, args)
          else
            Op
              ( `Vector,
                List.map2 (fun x y -> normalize (Op ((cmp :> Proof_symbol.t), [ x; y ]))) xs ys )
      | `Pointwise (cmp, `Array_scalar), [ Op (`Vector, xs); scalar ] ->
          Op
            (`Vector, List.map (fun x -> normalize (Op ((cmp :> Proof_symbol.t), [ x; scalar ]))) xs)
      | `Pointwise (cmp, `Scalar_array), [ scalar; Op (`Vector, xs) ] ->
          Op
            (`Vector, List.map (fun x -> normalize (Op ((cmp :> Proof_symbol.t), [ scalar; x ]))) xs)
      | `If, [ B condition; yes; no ] -> if condition then yes else no
      | `Index, [ Op (`If, [ condition; yes; no ]); index ]
        when Option.is_some (array_shape yes) && array_shape yes = array_shape no ->
          normalize
            (Op (`If, [ condition; Op (`Index, [ yes; index ]); Op (`Index, [ no; index ]) ]))
      | `ToInteger, [ N n ] -> N n
      | `ToInteger, [ B b ] -> N (if b then Z.one else Z.zero)
      | `Divide, [ N a; N b ] when not (Z.equal b Z.zero) -> N (Z.div a b)
      | `BufferCapacity, [ Op (`BufferState, [ capacity; _ ]) ] -> capacity
      | `BufferValues, [ Op (`BufferState, [ _; contents ]) ] -> contents
      | `BufferLength, [ Op (`BufferState, [ _; contents ]) ] ->
          normalize (Op (`Size, [ contents ]))
      | `RankValue, [ callback ] -> callback
      | `RankCallback, [ callback ] -> (
          match expression_type callback with Some (Ranked _) -> Op (name, args) | _ -> callback)
      | `Apply, Op (`Lambda, callback) :: arguments
        when List.length callback = List.length arguments + 1 ->
          let parameters = List.rev (List.tl (List.rev callback)) in
          let body = List.hd (List.rev callback) in
          let env =
            List.fold_left2
              (fun env parameter argument ->
                match parameter with V (id, _) -> IntMap.add id argument env | _ -> assert false)
              IntMap.empty parameters arguments
          in
          normalize (substitute env body)
      | `ViewLength, [ Op (`ViewValue, [ contents ]) ] -> normalize (Op (`Size, [ contents ]))
      | `ViewLength, [ Op (`ViewState, [ _; _; length ]) ] -> length
      | `Values, [ Op (`ViewValue, [ contents ]) ] -> contents
      | `ViewAt, [ Op (`ViewValue, [ contents ]); index ] ->
          normalize (Op (`Index, [ contents; index ]))
      | `Plus, [ x; Op (`Plus, [ y; N one ]) ]
        when Z.equal one Z.one && known_scalar x && known_scalar y ->
          normalize (Op (`Plus, [ Op (`Plus, [ x; y ]); N Z.one ]))
      | `Plus, [ N zero; x ] when Z.equal zero Z.zero -> x
      | `Plus, [ x; N zero ] when Z.equal zero Z.zero -> x
      | `Minus, [ Op (`Plus, [ x; N a ]); N b ] -> normalize (Op (`Plus, [ x; N (Z.sub a b) ]))
      | `Segment, [ contents; N start; length ]
        when Z.equal start Z.zero && length = normalize (Op (`Size, [ contents ])) ->
          contents
      | `SegmentReplace, [ contents; N start; length; replacement ]
        when Z.equal start Z.zero && length = normalize (Op (`Size, [ contents ])) ->
          replacement
      | `SegmentReplace, [ Op (`Vector, xs); N start; N length; Op (`Vector, replacement) ]
        when Z.sign start >= 0
             && Z.sign length >= 0
             && Z.leq (Z.add start length) (Z.of_int (List.length xs))
             && Z.equal length (Z.of_int (List.length replacement)) ->
          Op
            ( `Vector,
              List.mapi
                (fun i old ->
                  if i >= Z.to_int start && i < Z.to_int (Z.add start length) then
                    List.nth replacement (i - Z.to_int start)
                  else old)
                xs )
      | `Segment, [ Op (`SegmentReplace, [ _; start; length; replacement ]); other; extent ]
        when start = other && length = extent ->
          replacement
      | `Segment, [ Op (`SegmentReplace, [ contents; N start; N length; _ ]); N other; N extent ]
        when Z.leq (Z.add start length) other || Z.leq (Z.add other extent) start ->
          normalize (Op (`Segment, [ contents; N other; N extent ]))
      | `Size, [ Op (`BufferValues, [ state ]) ] -> normalize (Op (`BufferLength, [ state ]))
      | `Concat, [ Op (`Vector, xs); Op (`Vector, ys) ] -> Op (`Vector, xs @ ys)
      | `Concat, [ Op (`Vector, []); xs ] | `Concat, [ xs; Op (`Vector, []) ] -> xs
      (* Defining equations for the append constructor of finite vectors. *)
      | ( `Compress,
          [
            Op (`Concat, [ m; Op (`Vector, [ bit ]) ]); Op (`Concat, [ x; Op (`Vector, [ last ]) ]);
          ] )
        when array_shape m = array_shape x && Option.is_some (array_shape m) ->
          let prefix = Op (`Compress, [ m; x ]) in
          normalize (Op (`If, [ bit; Op (`Concat, [ prefix; Op (`Vector, [ last ]) ]); prefix ]))
      | `Compress, [ mask; _ ] when array_shape mask = Some [ N Z.zero ] -> Op (`Vector, [])
      | `Compress, [ Op (`Vector, mask); Op (`Vector, values) ]
        when List.length mask = List.length values
             && List.for_all (function B _ -> true | _ -> false) mask ->
          Op
            ( `Vector,
              List.filter_map
                (fun (selected, value) -> if selected = B true then Some value else None)
                (List.combine mask values) )
      | `Iota, [ N n ] when Z.equal n Z.zero -> Op (`Vector, [])
      | `Size, [ Op (`Concat, [ xs; ys ]) ] ->
          normalize (Op (`Plus, [ Op (`Size, [ xs ]); Op (`Size, [ ys ]) ]))
      | `Size, [ Op (`Iota, [ n ]) ] -> n
      | `Size, [ Op (`Scanl, [ _; _; array ]) ] ->
          normalize (Op (`Plus, [ Op (`Size, [ array ]); N Z.one ]))
      | `Size, [ Op (`Take, [ n; _ ]) ] -> n
      | `Size, [ Op (`Drop, [ n; xs ]) ] -> normalize (Op (`Minus, [ Op (`Size, [ xs ]); n ]))
      | `Size, [ Op (`Segment, [ _; _; length ]) ] -> length
      | `Size, [ Op ((`SegmentFill | `SegmentWrite | `SegmentReplace), contents :: _) ] ->
          normalize (Op (`Size, [ contents ]))
      | `Segment, [ contents; N start; N length ] when Z.sign start >= 0 && Z.sign length >= 0 -> (
          match explicit_elements contents with
          | Some xs when Z.leq (Z.add start length) (Z.of_int (List.length xs)) ->
              Op
                ( `Vector,
                  List.filteri
                    (fun i _ -> Z.geq (Z.of_int i) start && Z.lt (Z.of_int i) (Z.add start length))
                    xs )
          | _ -> Op (name, args))
      | `SegmentFill, [ Op (`Vector, xs); N start; N length; value ] ->
          Op
            ( `Vector,
              List.mapi
                (fun i old ->
                  if Z.geq (Z.of_int i) start && Z.lt (Z.of_int i) (Z.add start length) then value
                  else old)
                xs )
      | `SegmentFill, [ contents; N start; length; value ] when Z.equal start Z.zero ->
          normalize (Op (`WriteRange, [ contents; length; B true; value ]))
      | `SegmentWrite, [ contents; index; value ] ->
          normalize (Op (`Update, [ contents; index; value ]))
      | `Index, [ Op (`Scatter, [ original; indices; replacements ]); coordinate ] -> (
          match (explicit_elements indices, explicit_elements replacements) with
          | Some positions, Some values when List.length positions = List.length values -> (
              match List.find_index (( = ) coordinate) positions with
              | Some i -> List.nth values i
              | None ->
                  let rank = coordinate_rank coordinate in
                  if
                    List.for_all
                      (fun p ->
                        match coordinate_separation rank p coordinate with
                        | Some condition -> normalize condition = B true
                        | _ -> false)
                      positions
                  then normalize (Op (`Index, [ original; coordinate ]))
                  else Op (name, args))
          | _ -> Op (name, args))
      | (`MatchSum as kind), arguments when Option.is_some (match_expression (Op (kind, arguments)))
        -> (
          let nominal, subject, arms = Option.get (match_expression (Op (kind, arguments))) in
          match constructor_payload nominal subject with
          | None -> Op (kind, arguments)
          | Some (constructor, payload) -> (
              match
                List.find_opt
                  (function Op (`SumArm, Op (n, []) :: _) -> n = constructor | _ -> false)
                  arms
              with
              | Some (Op (`SumArm, [ _; body ])) when payload = [] -> body
              | Some (Op (`SumArm, [ _; V (uid, _); body ])) -> (
                  match payload with
                  | [ v ] -> normalize (substitute (IntMap.singleton uid v) body)
                  | _ -> Op (name, args))
              | _ -> Op (name, args)))
      | `Equal, [ Op (`Variant, a); Op (`Variant, b) ] -> (
          match (a, b) with
          | [ na; ca ], [ nb; cb ] -> B (na = nb && ca = cb)
          | [ na; ca; x ], [ nb; cb; y ] ->
              if na = nb && ca = cb then normalize (Op (`Equal, [ x; y ])) else B false
          | _ -> B false)
      | `Projection, [ Op ((`Tuple | `Record _), fields); N index ]
        when Z.sign index >= 0 && Z.lt index (Z.of_int (List.length fields)) ->
          List.nth fields (Z.to_int index)
      | `Projection, [ Op (`Index, [ Op (`Vector, values); index ]); field ] ->
          normalize
            (Op
               ( `Index,
                 [
                   Op (`Vector, List.map (fun value -> Op (`Projection, [ value; field ])) values);
                   index;
                 ] ))
      | `Index, [ Op (`Index, [ Op (`Vector, values); outer ]); inner ]
        when array_shape outer = None ->
          normalize
            (Op
               ( `Index,
                 [
                   Op (`Vector, List.map (fun value -> Op (`Index, [ value; inner ])) values); outer;
                 ] ))
      | `Transpose, [ array ] when Option.is_some (array_shape array) ->
          let rank = List.length (Option.get (array_shape array)) in
          normalize
            (Op
               ( `PermuteAxes,
                 [
                   Op (`Vector, List.init rank (fun axis -> N (Z.of_int (rank - 1 - axis)))); array;
                 ] ))
      | `PermuteAxes, [ order; array ] -> (
          match
            Option.bind (array_shape array) (fun shape ->
                axis_permutation (List.length shape) order)
          with
          | None -> Op (name, args)
          | Some axes when axes = List.init (List.length axes) Fun.id -> array
          | Some axes -> (
              match array with
              | Op (`PermuteAxes, [ inner; source ]) -> (
                  match axis_permutation (List.length axes) inner with
                  | Some previous ->
                      normalize
                        (Op
                           ( `PermuteAxes,
                             [
                               Op
                                 ( `Vector,
                                   List.map (fun axis -> N (Z.of_int (List.nth previous axis))) axes
                                 );
                               source;
                             ] ))
                  | None -> Op (name, args))
              | _ -> Op (name, args)))
      | `Reshape, [ Op (`Vector, [ length ]); array ] when array_shape array = Some [ length ] ->
          array
      | `Size, [ Op (`Vector, xs) ] -> N (Z.of_int (List.length xs))
      | `Size, [ Op ((`Update | `Scatter), [ x; _; _ ]) ] -> normalize (Op (`Size, [ x ]))
      | `Shape, [ Op ((`Update | `Scatter), [ x; _; _ ]) ] -> normalize (Op (`Shape, [ x ]))
      | `Index, [ Op (`Update, [ _; i; v ]); j ] when i = j -> v
      | `Index, [ Op (`Update, [ x; N i; _ ]); N j ] when not (Z.equal i j) ->
          normalize (Op (`Index, [ x; N j ]))
      | `Update, [ Op (`Vector, xs); N i; v ]
        when Z.fits_int i && Z.sign i >= 0 && Z.lt i (Z.of_int (List.length xs)) ->
          Op (`Vector, List.mapi (fun index old -> if index = Z.to_int i then v else old) xs)
      | `Index, [ Op (`Vector, xs); N i ]
        when Z.fits_int i && Z.sign i >= 0 && Z.lt i (Z.of_int (List.length xs)) ->
          List.nth xs (Z.to_int i)
      | `Index, [ Gather (array, indices); index ] ->
          normalize (Op (`Index, [ array; Op (`Index, [ indices; index ]) ]))
      | `Index, [ Op (`Iota, [ _ ]); index ] -> index
      | `Index, [ Op (`Concat, [ a; b ]); index ] ->
          normalize
            (Op
               ( `If,
                 [
                   Op (`Lt, [ index; Op (`Size, [ a ]) ]);
                   Op (`Index, [ a; index ]);
                   Op (`Index, [ b; Op (`Minus, [ index; Op (`Size, [ a ]) ]) ]);
                 ] ))
      | `Index, [ Op (`Take, [ _; array ]); index ] -> normalize (Op (`Index, [ array; index ]))
      | `Index, [ Op (`Drop, [ count; array ]); index ] ->
          normalize (Op (`Index, [ array; Op (`Plus, [ count; index ]) ]))
      | `Index, [ Op (`Segment, [ contents; offset; _ ]); index ] ->
          normalize (Op (`Index, [ contents; Op (`Plus, [ offset; index ]) ]))
      | `Index, [ Op (`WriteRange, [ contents; boundary; B left; value ]); index ] ->
          normalize
            (Op
               ( `If,
                 [
                   Op ((if left then `Lt else `Ge), [ index; boundary ]);
                   value;
                   Op (`Index, [ contents; index ]);
                 ] ))
      | `Index, [ Op (`SegmentReplace, [ contents; offset; length; replacement ]); index ] ->
          normalize
            (Op
               ( `If,
                 [
                   Op
                     ( `And,
                       [
                         Op (`Ge, [ index; offset ]);
                         Op (`Lt, [ index; Op (`Plus, [ offset; length ]) ]);
                       ] );
                   Op (`Index, [ replacement; Op (`Minus, [ index; offset ]) ]);
                   Op (`Index, [ contents; index ]);
                 ] ))
      | `Index, [ Op (`Update, [ contents; changed; value ]); index ] ->
          normalize
            (Op (`If, [ Op (`Equal, [ index; changed ]); value; Op (`Index, [ contents; index ]) ]))
      | ( `Index,
          [ Op (`Tabulate, [ Op (`Vector, dimensions); Op (`Lambda, [ V (id, _); body ]) ]); index ]
        )
        when array_shape index = None
             && Option.is_some (coordinate_components (List.length dimensions) index) ->
          normalize (substitute (IntMap.singleton id index) body)
      | `Index, [ Op (`Tabulate, [ Op (`Vector, dimensions); callback ]); index ]
        when array_shape index = None
             && Option.is_some (coordinate_components (List.length dimensions) index)
             &&
             match expression_type callback with
             | Some (Function ([ _ ], _, _)) -> true
             | _ -> false ->
          normalize (Op (`Apply, [ callback; index ]))
      | `Index, [ Op (`Transpose, [ contents ]); Op (`Tuple, coordinates) ] ->
          normalize (Op (`Index, [ contents; Op (`Tuple, List.rev coordinates) ]))
      | `Index, [ Op (`Reshape, [ Op (`Vector, dimensions); contents ]); index ]
        when array_shape index = None -> (
          match coordinate_components (List.length dimensions) index with
          | Some coordinates ->
              let offset =
                List.fold_left2
                  (fun offset dimension coordinate ->
                    Op (`Plus, [ Op (`Times, [ offset; dimension ]); coordinate ]))
                  (N Z.zero) dimensions coordinates
              in
              normalize (Op (`Index, [ contents; offset ]))
          | None -> Op (name, args))
      | `Index, [ Op (`PermuteAxes, [ order; contents ]); index ] -> (
          match array_shape contents with
          | Some shape -> (
              match
                ( axis_permutation (List.length shape) order,
                  coordinate_components (List.length shape) index )
              with
              | Some axes, Some coordinates ->
                  let original =
                    List.init (List.length axes) (fun source_axis ->
                        List.combine axes coordinates |> List.assoc source_axis)
                  in
                  normalize (Op (`Index, [ contents; coordinate_value original ]))
              | _ -> Op (name, args))
          | _ -> Op (name, args))
      | `Index, [ Op (`Transpose, [ contents ]); index ]
        when array_shape contents |> Option.fold ~none:false ~some:(fun ds -> List.length ds = 1) ->
          normalize (Op (`Index, [ contents; index ]))
      | `Index, [ Op (`Pointwise (comparison, lifting), [ a; b ]); index ] ->
          let read value = Op (`Index, [ value; index ]) in
          let a, b =
            match lifting with
            | `Array_scalar -> (read a, b)
            | `Scalar_array -> (a, read b)
            | `Array_array -> (read a, read b)
          in
          normalize (Op ((comparison :> Proof_symbol.t), [ a; b ]))
      | `Index, [ Op (op, operands); index ]
        when Option.is_some (scalar_operation op)
             && List.for_all (fun x -> Option.is_some (array_shape x) || known_scalar x) operands ->
          let operation = Option.get (scalar_operation op) in
          normalize
            (Op
               ( operation,
                 List.map
                   (fun value ->
                     if Option.is_some (array_shape value) then Op (`Index, [ value; index ])
                     else value)
                   operands ))
      | `Tabulate, [ Op (`Vector, [ n ]); Op (`Lambda, [ V (id, _); V (other, _) ]) ]
        when id = other ->
          Op (`Iota, [ n ])
      | `Tabulate, [ Op (`Vector, [ N length ]); _ ] when Z.equal length Z.zero -> Op (`Vector, [])
      | `Rank, [ Op (`Lambda, [ V (id, Array _); V (other, _) ]); Op (`CellRanks, [ N rank ]); x ]
        when id = other && Z.sign rank > 0 ->
          x
      | ( `Rank,
          [
            Op (`Lambda, [ V (id, Scalar _); V (other, _) ]);
            Op (`CellRanks, [ N rank ]);
            ((V (_, Array (_, _ :: _)) | Op (`Vector, _)) as x);
          ] )
        when id = other && Z.sign rank = 0 ->
          x
      | `Rank, Op (`Lambda, callback) :: Op (`CellRanks, ranks) :: arrays
        when List.for_all (function N rank -> Z.fits_int rank | _ -> false) ranks
             && List.length callback = List.length arrays + 1 ->
          let body = List.hd (List.rev callback)
          and parameters = List.rev (List.tl (List.rev callback)) in
          if rank_value body then
            match
              rank_cells ~context:[]
                ~goal:(Op (name, args))
                (List.map (function N n -> Z.to_int n | _ -> assert false) ranks)
                arrays
            with
            | Some (frame, index, _, cells) -> (
                let env =
                  List.fold_left2
                    (fun env parameter cell ->
                      match parameter with V (id, _) -> IntMap.add id cell env | _ -> env)
                    IntMap.empty parameters cells
                in
                let result = normalize (substitute env body) in
                if frame = [] then result
                else
                  match array_shape result with
                  | None -> Op (`Tabulate, [ Op (`Vector, frame); Op (`Lambda, [ index; result ]) ])
                  | Some cell ->
                      normalize (rank_array_result ~goal:(Op (name, args)) frame index result cell))
            | None -> Op (name, args)
          else Op (name, args)
      | `Rank, callback :: Op (`CellRanks, ranks) :: arrays
        when List.for_all (function N rank -> Z.fits_int rank | _ -> false) ranks -> (
          match expression_type callback with
          | Some (Function (parameters, result_type, _))
            when List.length parameters = List.length arrays && rank_value_type result_type -> (
              match
                rank_cells ~context:[]
                  ~goal:(Op (name, args))
                  (List.map (function N n -> Z.to_int n | _ -> assert false) ranks)
                  arrays
              with
              | Some (frame, index, _, cells) -> (
                  let result = Op (`Apply, callback :: cells) in
                  if frame = [] then result
                  else
                    match array_shape result with
                    | None ->
                        Op (`Tabulate, [ Op (`Vector, frame); Op (`Lambda, [ index; result ]) ])
                    | Some cell ->
                        normalize
                          (rank_array_result ~goal:(Op (name, args)) frame index result cell))
              | None -> Op (name, args))
          | _ -> Op (name, args))
      | `Size, [ Gather (_, indices) ] -> normalize (Op (`Size, [ indices ]))
      | `Size, [ V (_, Array (_, [ Known n ])) ] -> N n
      | `Size, [ x ]
        when match expression_type x with Some (Array (_, [ Known _ ])) -> true | _ -> false -> (
          match expression_type x with Some (Array (_, [ Known n ])) -> N n | _ -> assert false)
      | `Size, [ Op (`WriteRange, [ x; _; _; _ ]) ] -> normalize (Op (`Size, [ x ]))
      | `Drop, [ cut; Op (`WriteRange, [ x; boundary; B true; _ ]) ] when cut = boundary ->
          normalize (Op (`Drop, [ cut; x ]))
      | `Take, [ cut; Op (`WriteRange, [ x; boundary; B false; _ ]) ] when cut = boundary ->
          normalize (Op (`Take, [ cut; x ]))
      | `WriteRange, [ Op (`Vector, xs); N cut; B left; value ]
        when Z.fits_int cut && Z.sign cut >= 0 && Z.leq cut (Z.of_int (List.length xs)) ->
          let cut = Z.to_int cut in
          Op (`Vector, List.mapi (fun i old -> if i < cut = left then value else old) xs)
      | ((`Take | `Drop) as name), [ N n; Op (`Vector, xs) ]
        when Z.fits_int n && Z.sign n >= 0 && Z.leq n (Z.of_int (List.length xs)) ->
          let n = Z.to_int n in
          Op (`Vector, List.filteri (fun i _ -> if name = `Take then i < n else i >= n) xs)
      | `Take, [ N n; x ] when Z.equal n Z.zero ->
          ignore x;
          Op (`Vector, [])
      | `Take, [ Op (`Plus, [ i; N one ]); array ] when Z.equal one Z.one ->
          normalize
            (Op (`Concat, [ Op (`Take, [ i; array ]); Op (`Vector, [ Op (`Index, [ array; i ]) ]) ]))
      | `Take, [ count; array ]
        when array_shape array
             |> Option.fold ~none:false ~some:(function
                  | [ length ] -> normalize count = normalize length
                  | _ -> false) ->
          array
      | ((`Foldl | `Foldr | `Scanl) as operation), [ _; seed; array ]
        when array_shape array
             |> Option.fold ~none:false ~some:(function
                  | [ length ] -> normalize length = N Z.zero
                  | _ -> false) ->
          if operation = `Scanl then Op (`Vector, [ seed ]) else seed
      | ( ((`Foldl | `Foldr | `Scanl) as operation),
          [
            (Op (`Lambda, [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op (`Vector, values);
          ] )
        when List.length values <= fold_unroll_limit operation callback ->
          let apply a b = normalize (substitute (IntMap.of_list [ (left, a); (right, b) ]) body) in
          if operation = `Foldr then List.fold_right apply values seed
          else
            let result, reversed =
              List.fold_left
                (fun (acc, values) item ->
                  let acc = apply acc item in
                  (acc, acc :: values))
                (seed, [ seed ]) values
            in
            if operation = `Scanl then Op (`Vector, List.rev reversed) else result
      | ((`Foldl | `Foldr | `Scanl) as operation), [ callback; seed; Op (`Vector, values) ]
        when List.length values <= fold_unroll_limit operation callback
             &&
             match expression_type callback with
             | Some (Function ([ _; _ ], _, _)) -> true
             | _ -> false ->
          let apply left right = normalize (Op (`Apply, [ callback; left; right ])) in
          if operation = `Foldr then List.fold_right apply values seed
          else
            let result, reversed =
              List.fold_left
                (fun (acc, values) item ->
                  let next = apply acc item in
                  (next, next :: values))
                (seed, [ seed ]) values
            in
            if operation = `Scanl then Op (`Vector, List.rev reversed) else result
      | `Foldl, [ Op (`Lambda, [ V (id, _); _; V (other, _) ]); seed; _ ]
      | `Foldr, [ Op (`Lambda, [ _; V (id, _); V (other, _) ]); seed; _ ]
        when id = other ->
          seed
      | ( `Foldl,
          [
            (Op (`Lambda, [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op (`Concat, [ prefix; Op (`Vector, [ last ]) ]);
          ] ) ->
          normalize
            (substitute
               (IntMap.of_list [ (left, Op (`Foldl, [ callback; seed; prefix ])); (right, last) ])
               body)
      | ( `Foldr,
          [
            (Op (`Lambda, [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op (`Concat, [ Op (`Vector, [ first ]); suffix ]);
          ] ) ->
          normalize
            (substitute
               (IntMap.of_list [ (left, first); (right, Op (`Foldr, [ callback; seed; suffix ])) ])
               body)
      | `Index, [ Op (`Scanl, [ callback; seed; array ]); index ] ->
          normalize (Op (`Foldl, [ callback; seed; Op (`Take, [ index; array ]) ]))
      | `Foldl, [ callback; seed; Op (`Concat, [ prefix; Op (`Vector, [ last ]) ]) ]
        when match expression_type callback with
             | Some (Function ([ _; _ ], _, _)) -> true
             | _ -> false ->
          normalize (Op (`Apply, [ callback; Op (`Foldl, [ callback; seed; prefix ]); last ]))
      | `Foldr, [ callback; seed; Op (`Concat, [ Op (`Vector, [ first ]); suffix ]) ]
        when match expression_type callback with
             | Some (Function ([ _; _ ], _, _)) -> true
             | _ -> false ->
          normalize (Op (`Apply, [ callback; first; Op (`Foldr, [ callback; seed; suffix ]) ]))
      | `Take, [ cut; Op (`Concat, [ prefix; _ ]) ]
        when array_shape prefix
             |> Option.fold ~none:false ~some:(function
                  | [ length ] ->
                      normalize cut = normalize length
                      || normalize cut = normalize (Op (`Size, [ prefix ]))
                  | _ -> false) ->
          prefix
      (* Append commutes with a lifted operation when all
         its array operands use the same frame. Scalars are replicated. *)
      | op, operands
        when Option.is_some (scalar_operation op)
             && List.exists
                  (function Op (`Concat, [ _; Op (`Vector, [ _ ]) ]) -> true | _ -> false)
                  operands
             && List.for_all
                  (function
                    | Op (`Concat, [ _; Op (`Vector, [ _ ]) ]) -> true | x -> known_scalar x)
                  operands ->
          let parts =
            List.map
              (function
                | Op (`Concat, [ prefix; Op (`Vector, [ item ]) ]) -> (prefix, item)
                | scalar -> (scalar, scalar))
              operands
          in
          let scalar_op = Option.get (scalar_operation op) in
          normalize
            (Op
               ( `Concat,
                 [
                   Op (op, List.map fst parts); Op (`Vector, [ Op (scalar_op, List.map snd parts) ]);
                 ] ))
      | ((`Plus | `Minus | `Times) as op), [ Op (`Vector, xs); Op (`Vector, ys) ] ->
          if List.length xs = List.length ys then
            Op (`Vector, List.map2 (fun a b -> normalize (Op (op, [ a; b ]))) xs ys)
          else Op (name, args)
      | ((`Plus | `Minus | `Times) as op), [ Op (`Vector, xs); b ] when known_scalar b ->
          Op (`Vector, List.map (fun a -> normalize (Op (op, [ a; b ]))) xs)
      | ((`Plus | `Minus | `Times) as op), [ a; Op (`Vector, xs) ] when known_scalar a ->
          Op (`Vector, List.map (fun b -> normalize (Op (op, [ a; b ]))) xs)
      | `Gt, [ N a; N b ] -> B (Z.gt a b)
      | `Ge, [ N a; N b ] -> B (Z.geq a b)
      | `Lt, [ N a; N b ] -> B (Z.lt a b)
      | `Le, [ N a; N b ] -> B (Z.leq a b)
      | `Equal, [ N a; N b ] -> B (Z.equal a b)
      | `NotEqual, [ N a; N b ] -> B (not (Z.equal a b))
      | `Old, [ x ] -> Op (`Old, [ x ])
      | `Defined, [ V (_, Scalar _) ] -> B true
      | `Equal, [ a; b ] when a = b -> B true
      | `Equal, [ Op (`Vector, xs); Op (`Vector, ys) ] when List.length xs <> List.length ys ->
          B false
      | `Equal, [ a; b ]
        when match (array_shape a, array_shape b) with
             | Some left, Some right ->
                 left = right && List.exists (function N n -> Z.equal n Z.zero | _ -> false) left
             | _ -> false ->
          B true
      | `Equal, [ Op (`Tuple, xs); Op (`Tuple, ys) ] when List.length xs = List.length ys ->
          normalize
            (List.fold_right2
               (fun x y rest -> Op (`And, [ Op (`Equal, [ x; y ]); rest ]))
               xs ys (B true))
      | `NotEqual, [ a; b ] when a = b -> B false
      | (`Le | `Ge), [ a; b ] when a = b -> B true
      | (`Lt | `Gt), [ a; b ] when a = b -> B false
      | `Not, [ B b ] -> B (not b)
      | `Iff, [ p; B true ] -> p
      | `Implies, [ B false; _ ] -> B true
      | `Implies, [ B true; x ] -> x
      | `And, [ B true; b ] | `And, [ b; B true ] -> b
      | `And, [ B false; _ ] | `And, [ _; B false ] -> B false
      | `Or, [ B false; b ] | `Or, [ b; B false ] -> b
      | `Or, [ B true; _ ] | `Or, [ _; B true ] -> B true
      | `Plus, [ N a; N b ] -> N (Z.add a b)
      | `Minus, [ N a; N b ] -> N (Z.sub a b)
      | `Times, [ N a; N b ] -> N (Z.mul a b)
      | `Minus, [ N a ] -> N (Z.neg a)
      | `Shape, [ value ] -> (
          match array_shape value with
          | Some dimensions -> normalize (Op (`Vector, dimensions))
          | None -> Op (name, args))
      | `Size, [ value ] -> (
          match array_shape value with
          | Some dimensions when product dimensions <> Op (name, args) ->
              normalize (product dimensions)
          | _ -> Op (name, args))
      | _ -> Op (name, args))
  | x -> x

let alpha_normalize value =
  let rec rewrite bound = function
    | V (id, _) as value -> (
        match List.assoc_opt id bound with
        | Some depth -> Op (`Bound, [ N (Z.of_int depth) ])
        | None -> value)
    | Op (((`Forall | `Exists) as name), [ V (id, _); domain; body ]) ->
        Op (name, [ rewrite bound domain; rewrite ((id, List.length bound) :: bound) body ])
    | Op (`Lambda, arguments) ->
        let rec parameters bound = function
          | [ body ] -> [ rewrite bound body ]
          | V (id, typ) :: rest ->
              Op (`Parameter typ, []) :: parameters ((id, List.length bound) :: bound) rest
          | _ -> assert false
        in
        Op (`Lambda, parameters bound arguments)
    | Op (`SumArm, [ tag; V (id, _); body ]) ->
        Op
          ( `SumArm,
            [
              tag;
              Op (`Bound, [ N (Z.of_int (List.length bound)) ]);
              rewrite ((id, List.length bound) :: bound) body;
            ] )
    | Op (`MatchSum, nominal :: subject :: arms) ->
        Op
          ( `MatchSum,
            rewrite bound nominal :: rewrite bound subject
            :: List.sort compare (List.map (rewrite bound) arms) )
    | Gather (a, i) -> Gather (rewrite bound a, rewrite bound i)
    | Op (name, args) -> Op (name, List.map (rewrite bound) args)
    | value -> value
  in
  rewrite [] (normalize value)

let rec rewrite_value before after value =
  if value = before then after
  else
    match value with
    | Closure (source, body) -> Closure (source, rewrite_value before after body)
    | Gather (a, i) -> Gather (rewrite_value before after a, rewrite_value before after i)
    | Op (name, args) -> Op (name, List.map (rewrite_value before after) args)
    | value -> value

let rec first_match value =
  match match_expression value with
  | Some _ -> Some value
  | None -> (
      match value with
      | Op ((`Forall | `Exists | `Lambda | `SumArm), _) -> None
      | Gather (a, i) -> List.find_map first_match [ a; i ]
      | Op (_, args) -> List.find_map first_match args
      | _ -> None)

let match_cases context goal selected =
  let nominal, subject, arms = Option.get (match_expression selected) in
  List.map
    (fun arm ->
      let payload =
        match arm.binder with None -> [] | Some (_, typ) -> [ fresh_symbol context goal typ ]
      in
      let replacement = constructor_expression nominal arm.tag payload in
      let body =
        match (arm.binder, payload) with
        | Some (id, _), [ value ] -> substitute (IntMap.singleton id value) arm.arm_body
        | _ -> arm.arm_body
      in
      let rewrite value =
        normalize (rewrite_value subject replacement (rewrite_value selected body value))
      in
      (rewrite goal, List.map rewrite context))
    (match_arms arms)

let known_constructor context nominal subject =
  match constructor_payload nominal subject with
  | Some _ as known -> known
  | None ->
      let rec find = function
        | Op (`And, [ a; b ]) -> ( match find a with Some _ as known -> known | None -> find b)
        | Op (`Equal, [ a; b ]) when a = subject -> constructor_payload nominal b
        | Op (`Equal, [ a; b ]) when b = subject -> constructor_payload nominal a
        | _ -> None
      in
      List.find_map (fun condition -> find (normalize condition)) context

let rec conjunction_facts = function
  | Op (`And, [ a; b ]) -> conjunction_facts a @ conjunction_facts b
  | value -> [ value ]

let observes_resource =
  exists_expression (function
    | Op ((`BufferValues | `BufferLength | `BufferCapacity | `Values | `ViewLength | `ViewAt), _) ->
        true
    | _ -> false)

let array_reference value =
  match value with
  | Op (`Call _, _) -> true
  | _ -> (
      observes_resource value
      || match expression_type value with Some (Array _) -> true | _ -> false)

let contains_expression needle = exists_expression (( = ) needle)

let array_extension context goal =
  let original = normalize goal in
  let facts = List.concat_map (fun fact -> conjunction_facts (normalize fact)) context in
  let shapes =
    List.concat_map
      (function
        | Op (`Equal, [ a; b ]) -> (
            match (array_shape a, array_shape b) with
            | Some left, Some right when List.length left = List.length right ->
                List.map2 (fun a b -> normalize (Op (`Equal, [ a; b ]))) left right
            | _ -> [])
        | _ -> [])
      facts
  in
  let rec has_read = function
    | Gather _ | Op (`Index, _) -> true
    | Op (_, args) -> List.exists has_read args
    | _ -> false
  in
  let cells =
    if not (has_read goal) then []
    else
      List.concat_map
        (function
          | equality when List.mem (Op (`ArrayCellEvidence, [ equality ])) facts -> []
          | Op (`Equal, [ a; b ]) as equality -> (
              match (array_shape a, array_shape b) with
              | Some dimensions, Some other when List.length dimensions = List.length other ->
                  let body coordinate =
                    Op (`Equal, [ Op (`Index, [ a; coordinate ]); Op (`Index, [ b; coordinate ]) ])
                  in
                  [
                    Op (`ArrayCellEvidence, [ equality ]);
                    quantify_shape ~reserved:(goal :: context) `Forall equality dimensions body
                    |> normalize;
                  ]
              | _ -> [])
          | _ -> [])
        facts
  in
  let equalities =
    List.filter_map
      (function
        | Op (`Equal, [ a; b ]) ->
            if array_reference a && array_reference b then Some (Rewrite.orient a b)
            else if array_reference a && Option.is_some (array_shape b) then Some (a, b)
            else if array_reference b && Option.is_some (array_shape a) then Some (b, a)
            else None
        | _ -> None)
      facts
  in
  let apply equalities value =
    List.fold_left (fun value (before, after) -> rewrite_value before after value) value equalities
    |> normalize
  in
  let observations =
    List.fold_left
      (fun substitutions (before, after) ->
        let left = apply substitutions before and right = apply substitutions after in
        let candidate =
          if array_reference left && Option.is_some (array_shape right) then Some (left, right)
          else if array_reference right && Option.is_some (array_shape left) then Some (right, left)
          else None
        in
        match candidate with
        | Some (before, after) when not (contains_expression before after) ->
            (before, after)
            :: List.map
                 (fun (key, value) -> (key, normalize (rewrite_value before after value)))
                 substitutions
        | _ -> substitutions)
      [] equalities
  in
  let goal =
    match goal with
    | Op (`Defined, _) -> normalize goal
    | _ ->
        List.fold_left
          (fun goal (before, after) -> rewrite_value before after goal)
          goal observations
        |> normalize
  in
  let evidence =
    if shapes <> [] || cells <> [] || goal <> original then [ Op (`ArrayEqualityRules, []) ] else []
  in
  (List.sort_uniq compare (evidence @ facts @ shapes @ cells), goal)

let reference_steps = function Op (`Tuple, steps) -> steps | _ -> []

let reference_read contents path =
  List.fold_left
    (fun contents -> function
      | Op (`Tuple, [ B true; index ]) -> normalize (Op (`Projection, [ contents; index ]))
      | Op (`Tuple, [ B false; index ]) -> normalize (Op (`Index, [ contents; index ]))
      | _ -> Unknown 0)
    contents (reference_steps path)

let rec reference_write contents steps replacement =
  match steps with
  | [] -> replacement
  | Op (`Tuple, [ B field; index ]) :: rest ->
      let old = normalize (Op ((if field then `Projection else `Index), [ contents; index ])) in
      let replacement = reference_write old rest replacement in
      if field then
        match (normalize contents, index) with
        | Op (((`Tuple | `Record _) as tag), fields), N n when Z.fits_int n ->
            Op (tag, List.mapi (fun i x -> if i = Z.to_int n then replacement else x) fields)
        | _, N n when Z.fits_int n -> (
            match expression_type contents with
            | Some (Record (name, _, _, fields)) ->
                Op
                  ( `Record name,
                    List.mapi
                      (fun i _ ->
                        if i = Z.to_int n then replacement
                        else Op (`Projection, [ contents; N (Z.of_int i) ]))
                      fields )
            | Some (Product fields) ->
                Op
                  ( `Tuple,
                    List.mapi
                      (fun i _ ->
                        if i = Z.to_int n then replacement
                        else Op (`Projection, [ contents; N (Z.of_int i) ]))
                      fields )
            | _ -> Unknown 0)
        | _ -> Unknown 0
      else normalize (Op (`Update, [ contents; index; replacement ]))
  | _ -> Unknown 0

let reference_bounds ~dimension typ contents path =
  let rec bounds typ contents = function
    | Op (`Tuple, [ B true; N index ]) :: rest when Z.fits_int index ->
        let fields =
          match typ with
          | Product ts -> ts
          | Record (_, _, _, fields) -> List.map snd fields
          | _ -> []
        in
        bounds
          (List.nth fields (Z.to_int index))
          (normalize (Op (`Projection, [ contents; N index ])))
          rest
    | Op (`Tuple, [ B false; index ]) :: rest ->
        let element, ds = match typ with Array (t, ds) -> (t, ds) | _ -> assert false in
        let extents =
          match array_shape contents with
          | Some sizes when List.length sizes = List.length ds -> sizes
          | _ ->
              List.mapi
                (fun axis -> function
                  | Known n -> N n
                  | Symbol (uid, _) -> dimension uid
                  | Dynamic _ ->
                      if List.length ds = 1 then Op (`Size, [ contents ])
                      else Op (`Axis, [ contents; N (Z.of_int axis) ]))
                ds
        in
        let coordinates =
          match coordinate_components (List.length ds) (normalize index) with
          | Some cs -> cs
          | None -> coordinate_fields (List.length ds) index
        in
        List.map2 range_condition coordinates extents
        @ bounds element (normalize (Op (`Index, [ contents; index ]))) rest
    | [] -> []
    | _ -> [ Unknown 0 ]
  in
  match path with Op (`Tuple, steps) -> bounds typ contents steps | _ -> [ Unknown 0 ]

let rec logical_expression ?(reduce = true) ~entry env value =
  let recurse = logical_expression ~reduce ~entry env in
  let simplify value = if reduce && not (has_closure value) then normalize value else value in
  match value with
  | Closure (source, body) -> Closure (source, logical_expression ~reduce:false ~entry env body)
  | V (id, _) -> (
      match IntMap.find_opt id env with
      | Some replacement when replacement <> value -> recurse replacement
      | _ -> value)
  | Op (`Old, [ value ]) -> logical_expression ~reduce ~entry entry value
  | Gather (a, i) -> simplify (Gather (recurse a, recurse i))
  | Op (name, args) -> (
      let args = List.map recurse args in
      match (name, args) with
      | `RefBorrow, _ ->
          let value = normalize (Op (name, args)) in
          if value = Op (name, args) then value else recurse value
      | `RefRead, [ Op (`ReferenceValue, [ contents ]) ] -> simplify contents
      | `RefRead, [ Op (`ReferenceState, [ N root; path ]) ] -> (
          match IntMap.find_opt (Z.to_int root) env with
          | Some contents -> simplify (reference_read (recurse contents) path)
          | None -> Op (name, args))
      | `Call _, _ ->
          (* An interval identity alone would equate calls before and after
             a write. Snapshot its relative contents at the observation. *)
          let snapshot = function
            | Op (`ViewState, _) as view -> Op (`ViewValue, [ recurse (Op (`Values, [ view ])) ])
            | Op (`ReferenceState, _) as reference ->
                Op (`ReferenceValue, [ recurse (Op (`RefRead, [ reference ])) ])
            | value -> value
          in
          simplify (Op (name, List.map snapshot args))
      | (`Values | `ViewAt | `ViewLength), Op (`ViewState, [ N root; offset; length ]) :: rest -> (
          if name = `ViewLength then simplify length
          else
            match IntMap.find_opt (Z.to_int root) env with
            | Some state ->
                let contents =
                  match state with
                  | Op (`BufferState, [ _; contents ]) -> contents
                  | state -> Op (`BufferValues, [ state ])
                in
                let contents = recurse contents in
                simplify
                  (if name = `Values then Op (`Segment, [ contents; offset; length ])
                   else Op (`Index, [ contents; Op (`Plus, [ offset; List.hd rest ]) ]))
            | _ -> Op (name, args))
      | _ -> simplify (Op (name, args)))
  | _ -> value

let rec contract_expression ?(reduce = true) ~entry env = function
  | Closure (source, body) -> Closure (source, contract_expression ~reduce:false ~entry env body)
  | V (id, _) as value -> Option.value (IntMap.find_opt id env) ~default:value
  | Gather (a, i) ->
      let value =
        Gather (contract_expression ~reduce ~entry env a, contract_expression ~reduce ~entry env i)
      in
      if reduce then normalize value else value
  | Op (`Old, [ value ]) -> contract_expression ~reduce ~entry entry value
  | Op (`RefRead, [ source ]) -> (
      match contract_expression ~reduce ~entry env source with
      | Op (`ReferenceValue, [ value ]) -> value
      | source -> Op (`RefRead, [ source ]))
  | Op (name, args) ->
      let value = Op (name, List.map (contract_expression ~reduce ~entry env) args) in
      if reduce then normalize value else value
  | value -> value

let dimension_argument uid parameters arguments =
  List.find_map
    (fun ((parameter : binding), argument) ->
      Option.map
        (fun (path, axis) ->
          let projected =
            normalize
              (List.fold_left
                 (fun x i ->
                   if i = -1 then
                     match x with Op (`ReferenceValue, [ v ]) -> v | _ -> Op (`RefRead, [ x ])
                   else Op (`Projection, [ x; N (Z.of_int i) ]))
                 argument path)
          in
          match expression_type projected with
          | Some (Array (_, ds) | Record (_, _, ds, [])) -> (
              match List.nth ds axis with
              | Known n -> N n
              | Symbol (id, _) -> V (id, Scalar Syntax.Nat)
              | Dynamic _ -> Op (`Index, [ Op (`Shape, [ projected ]); N (Z.of_int axis) ]))
          | _ -> (
              let leaf =
                List.fold_left
                  (fun t i ->
                    match t with
                    | Storage (t, Cell _) when i = -1 -> t
                    | Product ts -> List.nth ts i
                    | Record (_, _, _, fields) -> snd (List.nth fields i)
                    | _ -> assert false)
                  parameter.typ path
              in
              match leaf with
              | Array (_, [ _ ]) -> Op (`Size, [ projected ])
              | _ -> Op (`Index, [ Op (`Shape, [ projected ]); N (Z.of_int axis) ])))
        (Core.dimension_path uid parameter.typ))
    (List.combine parameters arguments)

let rule context goal =
  let goal = normalize goal in
  let reflexive =
    match goal with
    | Op ((`Equal | `Iff), [ a; b ]) -> alpha_normalize a = alpha_normalize b
    | _ -> false
  in
  if reflexive || goal = B true || List.mem goal (List.map normalize context) then
    Some Proof_rule.Assumption
  else None

exception Unsupported

type scalar_query = { answer : Smt.result; omitted_assumptions : int; abstract_values : int }

let scalar_problem ~full context goal =
  let declarations = Hashtbl.create 16 in
  let atoms = ref [] in
  let declare id ty =
    (match Hashtbl.find_opt declarations id with
    | Some prior when prior <> ty -> raise Unsupported
    | _ -> Hashtbl.replace declarations id ty);
    Smt_term.Var id
  in
  let atom value scalar =
    let value = alpha_normalize value in
    let id =
      match List.assoc_opt value !atoms with
      | Some id -> id
      | None ->
          let id = List.length !atoms in
          atoms := (value, id) :: !atoms;
          id
    in
    declare (Abstract id) scalar
  in
  let rec encode : expression -> Smt_term.t = function
    | N n -> Int n
    | B b -> Bool b
    | V (id, Scalar ((Syntax.Bool | Nat | I64 | Integer) as ty)) -> declare (Binding id) ty
    | Op (`Projection, _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> raise Unsupported)
    | Op (`Index, [ Op (`Vector, first :: rest); index ]) ->
        let index = encode index in
        let rec select ordinal value = function
          | [] -> encode value
          | next :: remaining ->
              If
                ( Binary (`Equal, index, Int (Z.of_int ordinal)),
                  encode value,
                  select (ordinal + 1) next remaining )
        in
        select 0 first rest
    | Op (`Index, _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> (
            match (array_shape value, scalar_element value) with
            | None, Some ((Syntax.Bool | Nat | I64 | Integer) as scalar) -> atom value scalar
            | _ -> raise Unsupported))
    | (Op (`Apply, _) | Op (`Call (_, -1, _), _)) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> raise Unsupported)
    | (Op (`Size, [ Op (`Compress, _) ]) | Op (`SelectionIndex, _)) as value ->
        atom value Syntax.Nat
    | Op ((`Foldl | `Foldr), _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> raise Unsupported)
    | Op (`Axis, [ V (_, Array (_, dimensions)); N axis ]) as value
      when Z.sign axis >= 0 && Z.lt axis (Z.of_int (List.length dimensions)) ->
        atom value Syntax.Nat
    | Op (`ToInteger, [ value ]) -> (
        match expression_type value with
        | Some (Scalar Syntax.Bool) -> If (encode value, Int Z.one, Int Z.zero)
        | Some (Scalar (Syntax.Nat | I64 | Integer)) -> encode value
        | _ -> raise Unsupported)
    | Op (`Size, [ V (id, Array (_, [ Symbol (symbol, _) ])) ]) -> (
        match
          List.find_map
            (function
              | Op (`Dimension, [ (V (id, _) as value) ]) when id = symbol -> Some value | _ -> None)
            context
        with
        | Some value -> encode value
        | None -> declare (Length id) Syntax.Nat)
    | Op (`ViewLength, [ V (id, Storage (_, Interval _)) ]) -> declare (View_length id) Syntax.Nat
    | Op (`Size, [ V (id, Array (_, [ _ ])) ]) -> declare (Length id) Syntax.Nat
    | Op (((`BufferLength | `BufferCapacity) as operation), [ V (id, Storage (_, Owner)) ]) ->
        declare (Buffer_field (operation, id)) Syntax.Nat
    | Op (`Size, [ value ]) -> (
        match expression_type value with
        | Some (Array (_, [ Symbol (uid, _) ]))
          when List.exists
                 (function Op (`Dimension, [ V (id, _) ]) -> id = uid | _ -> false)
                 context ->
            encode (V (uid, Scalar Syntax.Nat))
        | Some (Array (_, [ _ ])) -> atom (Op (`Size, [ value ])) Syntax.Nat
        | _ -> raise Unsupported)
    | Op (`If, [ test; yes; no ]) -> If (encode test, encode yes, encode no)
    | Op (`Not, [ x ]) -> Not (encode x)
    | Op (`Minus, [ x ]) -> Negate (encode x)
    | Op (`Iff, [ a; b ]) -> Binary (`Equal, encode a, encode b)
    | Op (`Times, [ a; b ]) when known_scalar a && known_scalar b ->
        let rec multiply x y =
          match (x, y) with
          | Smt_term.Int _, _ | _, Smt_term.Int _ -> Smt_term.Binary (`Times, x, y)
          | If (c, t, f), other | other, If (c, t, f) ->
              Smt_term.If (c, multiply t other, multiply f other)
          | _ -> raise Unsupported
        in
        multiply (encode a) (encode b)
    | Op ((#Smt_term.binary as op), [ a; b ]) ->
        (match (op, a, b) with
        | `Times, N _, _ | `Times, _, N _ -> ()
        | `Times, _, _ -> raise Unsupported
        | _ -> ());
        Binary (op, encode a, encode b)
    | _ -> raise Unsupported
  in
  let sort id = Hashtbl.find declarations id in
  let translate term =
    try
      let term = encode (normalize term) in
      if Linear.boolean sort term then Some term else None
    with Unsupported -> None
  in
  Option.map
    (fun goal ->
      let facts = List.filter_map translate context in
      (* Abstract reads get a structural order independent of traversal order. *)
      let ordered = List.sort compare !atoms |> List.map snd |> Array.of_list in
      let ranks = Array.make (Array.length ordered) 0 in
      Array.iteri (fun rank id -> ranks.(id) <- rank) ordered;
      let stable = function Smt_term.Abstract i -> Smt_term.Abstract ranks.(i) | id -> id in
      let sort = function
        | Smt_term.Abstract rank -> sort (Abstract ordered.(rank))
        | id -> sort id
      in
      let problem = Linear.prepare ~full ~sort ~stable facts goal in
      (problem, List.length context - List.length facts, Array.length ordered))
    (translate goal)

let scalar_query context goal =
  Option.map
    (fun (problem, omitted_assumptions, abstract_values) ->
      let answer =
        Smt.check ~usage:"entry feasibility"
          ~assumptions:(List.length problem.Linear.facts)
          (Linear.script problem)
      in
      { answer; omitted_assumptions; abstract_values })
    (scalar_problem ~full:true context goal)

let arithmetic ?(local = false) ?(usage = "residual arithmetic") context goal =
  match scalar_problem ~full:false context goal with
  | None -> None
  | Some (problem, _, _) when Linear.proves problem -> Some Proof_rule.Interval
  | Some (problem, _, _) when local || (problem.goal = Bool false && problem.facts = []) -> None
  | Some (problem, _, _) -> (
      let script = Linear.script problem in
      match Smt.check ~usage ~assumptions:(List.length problem.facts) script with
      | Smt.Unsat -> Some (Proof_rule.Linear_arithmetic (Certificate.query_digest script))
      | Sat | Unknown _ -> None)

let contains_unknown = exists_expression (function Unknown _ -> true | _ -> false)

let scalar_candidates goal =
  let rec collect value =
    let children =
      match value with
      | Op ((`Forall | `Exists | `Lambda), _) -> []
      | Gather (a, i) -> List.concat_map collect [ a; i ]
      | Op (_, args) -> List.concat_map collect args
      | _ -> []
    in
    match expression_type value with
    | Some (Scalar (Syntax.Nat | I64 | Integer)) -> value :: children
    | _ -> children
  in
  List.sort_uniq compare (N Z.zero :: collect goal)

let witness_candidates context goal =
  List.sort_uniq compare
    (scalar_candidates goal
    @ List.filter_map
        (function
          | Op (`ExistentialEvidence, [ _; index ]) | Op (`SelectionRules, [ index ]) -> Some index
          | _ -> None)
        context)

(* A true bounded existential supplies a valid position and its predicate.
   Witnesses stay inside this logical context and never become source values. *)
let existential_context context goal =
  let opened =
    List.filter_map
      (function Op (`ExistentialEvidence, [ source; _ ]) -> Some source | _ -> None)
      context
  in
  let remaining = ref (max 0 (64 - List.length opened)) in
  let facts = ref context and opened = ref opened in
  let rec visit source =
    let source = normalize source in
    match source with
    | Op (`And, [ a; b ]) ->
        visit a;
        visit b
    | _ when !remaining = 0 || contains_unknown source || List.mem source !opened -> ()
    | _ -> (
        let existential =
          match source with
          | Op (`Not, [ Op (`Forall, [ binder; domain; body ]) ]) ->
              Op (`Exists, [ binder; domain; Op (`Not, [ body ]) ])
          | value -> value
        in
        match existential with
        | Op (`Exists, [ V (id, _); domain; body ]) -> (
            match array_shape domain with
            | Some [ length ] ->
                let index = fresh_symbol !facts goal (Scalar Syntax.Nat) in
                let value =
                  match domain with
                  | Op (`Iota, _) -> index
                  | _ -> normalize (Op (`Index, [ domain; index ]))
                in
                let predicate = normalize (substitute (IntMap.singleton id value) body) in
                decr remaining;
                opened := source :: !opened;
                facts :=
                  Op (`ExistentialEvidence, [ source; index ])
                  :: normalize (range_condition index length)
                  :: predicate :: !facts;
                visit predicate
            | _ -> ())
        | _ -> ())
  in
  List.iter visit context;
  !facts

let instantiate_universals ~check context goal =
  let rec observations = function
    | Op (`Apply, _ :: _) as value -> value :: children value
    | value -> children value
  and children = function
    | Op ((`Forall | `Exists | `Lambda | `SumArm), _) | Closure _ -> []
    | Gather (a, i) -> List.concat_map observations [ a; i ]
    | Op (_, args) -> List.concat_map observations args
    | _ -> []
  in
  let targets = observations (normalize goal) |> List.sort_uniq compare in
  let targeted = ref [] in
  let targeted_sources = ref [] in
  let rec visit_target binders guards = function
    | Op (`And, [ a; b ]) ->
        visit_target binders guards a;
        visit_target binders guards b
    | Op (`Implies, [ condition; body ]) -> visit_target binders (condition :: guards) body
    | Op (`Forall, [ (V (_, _) as binder); Op (`Iota, [ length ]); body ]) ->
        visit_target (binder :: binders) (range_condition binder length :: guards) body
    | fact when binders <> [] && List.length !targeted < 256 ->
        let rec matching locals env pattern actual =
          if List.mem pattern binders then
            if List.exists (fun local -> contains_expression local actual) locals then None
            else
              let id = match pattern with V (id, _) -> id | _ -> assert false in
              match IntMap.find_opt id env with
              | None -> Some (IntMap.add id actual env)
              | Some previous when previous = actual -> Some env
              | _ -> None
          else
            match (pattern, actual) with
            | Op (`Lambda, pattern), Op (`Lambda, actual)
              when List.length pattern = List.length actual && pattern <> [] ->
                let parameters values = List.rev (List.tl (List.rev values)) in
                let renamed =
                  List.fold_left2
                    (fun env expected actual ->
                      match (expected, actual) with
                      | V (_, typ), V (id, other) when typ = other ->
                          Option.map (IntMap.add id expected) env
                      | _ -> None)
                    (Some IntMap.empty) (parameters pattern) (parameters actual)
                in
                Option.bind renamed (fun renamed ->
                    matching
                      (parameters pattern @ locals)
                      env
                      (List.hd (List.rev pattern))
                      (substitute renamed (List.hd (List.rev actual))))
            | Gather (a, i), Gather (b, j) ->
                Option.bind (matching locals env a b) (fun env -> matching locals env i j)
            | Op (name, args), Op (other, values)
              when name = other && List.length args = List.length values ->
                List.fold_left2
                  (fun env pattern actual ->
                    Option.bind env (fun env -> matching locals env pattern actual))
                  (Some env) args values
            | a, b when a = b -> Some env
            | _ -> None
        in
        List.iter
          (fun pattern ->
            List.iter
              (fun target ->
                match matching [] IntMap.empty pattern target with
                | Some env
                  when List.for_all (function V (id, _) -> IntMap.mem id env | _ -> false) binders
                  ->
                    let conclusion = substitute env fact in
                    let guards = List.map (substitute env) guards in
                    let guard = List.fold_right (fun a b -> Op (`And, [ a; b ])) guards (B true) in
                    let consequence =
                      if
                        Option.is_some (rule context guard)
                        || Option.is_some (check "universal instance guard" context guard)
                      then conclusion
                      else Op (`Implies, [ guard; conclusion ])
                    in
                    targeted := normalize consequence :: !targeted
                | _ -> ())
              targets)
          (observations fact)
    | _ -> ()
  in
  List.iter
    (fun fact ->
      let before = List.length !targeted in
      visit_target [] [] (normalize fact);
      if List.length !targeted > before then targeted_sources := fact :: !targeted_sources)
    context;
  let candidates = witness_candidates context goal in
  let remaining = ref 256 in
  let rec visit guards = function
    | Op (`Not, [ Op (`Exists, [ binder; domain; body ]) ]) ->
        visit guards (Op (`Forall, [ binder; domain; Op (`Not, [ body ]) ]))
    | Op (`And, [ a; b ]) -> visit guards a @ visit guards b
    | Op (`Implies, [ condition; body ]) -> visit (condition :: guards) body
    | Op (`Forall, [ V (id, _); domain; body ]) when !remaining > 0 ->
        (* A successor extent exposes its last valid coordinate even if
           the goal only mentions the elements, not their positions. *)
        let candidates =
          match normalize (Op (`Size, [ domain ])) with
          | Op (`Plus, [ index; N one ]) when Z.equal one Z.one ->
              if List.mem index candidates then candidates else index :: candidates
          | _ -> candidates
        in
        let instances =
          match normalize domain with
          | Op (`Vector, values) -> List.map (fun value -> (value, B true)) values
          | Op (`Iota, [ length ]) ->
              List.map (fun value -> (value, range_condition value length)) candidates
          | domain
            when array_shape domain |> Option.fold ~none:false ~some:(fun ds -> List.length ds = 1)
            ->
              List.map
                (fun index ->
                  (Op (`Index, [ domain; index ]), range_condition index (Op (`Size, [ domain ]))))
                candidates
          | _ -> []
        in
        List.concat_map
          (fun (value, condition) ->
            if !remaining = 0 then []
            else (
              decr remaining;
              visit (condition :: guards) (normalize (substitute (IntMap.singleton id value) body))))
          instances
    | fact ->
        if guards = [] then [ fact ]
        else
          [
            Op (`Implies, [ List.fold_right (fun a b -> Op (`And, [ a; b ])) guards (B true); fact ]);
          ]
  in
  List.sort_uniq compare
    (!targeted @ context
    @ List.map normalize
        (List.concat_map
           (fun fact -> if List.mem fact !targeted_sources then [] else visit [] fact)
           context))

let quantified_extension ~check context goal =
  let context = existential_context context goal in
  let context = instantiate_universals ~check context goal in
  existential_context context goal

(* Suggest a cut for arithmetic involving filtered lengths. Only a proof
   in the current theory can add the bound. Never collect under binders. *)
let selection_extension ~derive context goal =
  let bound = function
    | Op (`Compress, [ _; data ]) as selected -> (
        match array_shape data with
        | Some [ n ] -> Some (Op (`Le, [ Op (`Size, [ selected ]); n ]))
        | _ -> None)
    | _ -> None
  in
  let candidates value = List.filter_map bound (free_subterms value) in
  let bounds =
    List.concat_map candidates (goal :: context)
    |> List.sort_uniq compare
    |> List.filter (fun bound ->
           bound <> goal && (not (List.mem bound context)) && derive context bound)
  in
  let context = bounds @ context in
  (* The source position of a selected element depends on its mask and
     output position. All reads through that mask share the same strictly
     increasing map. Its properties hold only at valid output indices. *)
  let positions = ref [] in
  let rec reads = function
    | Op ((`Forall | `Exists | `Lambda | `SumArm), _) -> []
    | Op (`Index, [ (Op (`Compress, [ mask; data ]) as selected); i ]) as read ->
        let valid = range_condition i (Op (`Size, [ selected ])) in
        let source = Op (`SelectionIndex, [ mask; i ]) in
        let guard fact = Op (`Implies, [ valid; fact ]) in
        let order =
          List.concat_map
            (fun (other, j, target, condition) ->
              if mask <> other || i = j then []
              else
                let increasing a b x y =
                  guard
                    (Op
                       ( `Implies,
                         [ condition; Op (`Implies, [ Op (`Lt, [ a; b ]); Op (`Lt, [ x; y ]) ]) ] ))
                in
                [ increasing i j source target; increasing j i target source ])
            !positions
        in
        positions := (mask, i, source, valid) :: !positions;
        let cell = Op (`Index, [ data; source ]) in
        let bit = Op (`Index, [ mask; source ]) in
        [
          Op (`SelectionRules, [ source ]);
          guard (range_condition source (Op (`Size, [ data ])));
          guard bit;
          guard (Op (`Equal, [ read; cell ]));
        ]
        @ order @ reads cell @ reads bit
    | Op (_, args) -> List.concat_map reads args
    | Gather (a, i) -> reads a @ reads i
    | _ -> []
  in
  let facts = reads (normalize goal) in
  if facts = [] then context else (Op (`SelectionRules, []) :: facts) @ context

let boundary_extension ~check context goal =
  let rec has_boundary = function
    | Op ((`Take | `Drop), _) -> true
    | Gather (a, i) -> List.exists has_boundary [ a; i ]
    | Op (_, args) -> List.exists has_boundary args
    | _ -> false
  in
  let decisions = Hashtbl.create 8 in
  let equal cut array =
    let condition = Op (`Equal, [ cut; Op (`Size, [ array ]) ]) in
    match Hashtbl.find_opt decisions condition with
    | Some valid -> valid
    | None ->
        let valid = Option.is_some (check "slice boundary" context condition) in
        Hashtbl.add decisions condition valid;
        valid
  in
  let rec rewrite = function
    | Op ((`Forall | `Exists | `Lambda | `SumArm), _) as value -> value
    | Gather (a, i) -> normalize (Gather (rewrite a, rewrite i))
    | Op (name, args) -> (
        let args = List.map rewrite args in
        match (name, args) with
        | (`Take | `Drop), [ cut; array ] when Option.is_some (array_shape array) && equal cut array
          ->
            if name = `Take then array else Op (`Vector, [])
        | _ -> normalize (Op (name, args)))
    | value -> value
  in
  if List.exists has_boundary (goal :: context) then (List.map rewrite context, rewrite goal)
  else (context, goal)

let callback_extension ~check establish context goal =
  (* Establish argument equalities before identifying two pure observations. *)
  let rec applications = function
    | Op (`Apply, _ :: arguments) as value -> List.concat_map applications arguments @ [ value ]
    | Op ((`Forall | `Exists | `Lambda), _) | Closure _ -> []
    | Gather (a, i) -> List.concat_map applications [ a; i ]
    | Op (_, arguments) -> List.concat_map applications arguments
    | _ -> []
  in
  let replace substitutions value =
    List.fold_left
      (fun value (before, after) -> rewrite_value before after value)
      value substitutions
  in
  let equalities = Hashtbl.create 32 in
  let rec has_application = function
    | Op (`Apply, _) -> true
    | Gather (a, i) -> List.exists has_application [ a; i ]
    | Op (_, args) -> List.exists has_application args
    | _ -> false
  in
  let arithmetic_context = List.filter (fun fact -> not (has_application fact)) context in
  let rec equal substitutions left right =
    let left = normalize left and right = normalize right in
    if alpha_normalize left = alpha_normalize right then true
    else
      match (left, right) with
      | N _, N _ | B _, B _ -> false
      | Op (`Tuple, xs), Op (`Tuple, ys) when List.length xs = List.length ys ->
          List.for_all2 (equal substitutions) xs ys
      | _ -> (
          let key = (left, right, substitutions) in
          match Hashtbl.find_opt equalities key with
          | Some answer -> answer
          | None ->
              let answer =
                let goal = Op (`Equal, [ left; right ]) in
                Smt.with_purpose "callback argument equality" (fun () ->
                    (not (has_application left || has_application right))
                    && Option.is_some
                         (establish (List.map (replace substitutions) arithmetic_context) goal)
                    || Option.is_some
                         (check "callback substitution"
                            (List.map (replace substitutions) context)
                            goal))
              in
              Hashtbl.add equalities key answer;
              answer)
  in
  let context_applications = List.concat_map applications context |> List.sort_uniq compare in
  let substitutions, _ =
    List.fold_left
      (fun (substitutions, seen) observed ->
        let value = replace substitutions observed in
        let same =
          match value with
          | Op (`Apply, callback :: arguments) ->
              List.find_opt
                (function
                  | Op (`Apply, other :: actuals)
                    when callback = other && List.length arguments = List.length actuals ->
                      List.for_all2 (equal substitutions) arguments actuals
                  | _ -> false)
                seen
          | _ -> None
        in
        match same with
        | Some original when value <> original -> ((value, original) :: substitutions, seen)
        | _ -> (substitutions, seen))
      ([], context_applications)
      (applications (normalize goal))
  in
  (List.map (replace substitutions) context, replace substitutions goal)

let structural_layout value =
  match expression_type value with
  | Some (Record (_, _, _, [])) -> None
  | Some (Record (name, _, _, fields)) -> Some (`Record name, List.length fields)
  | Some (Product fields) -> Some (`Tuple, List.length fields)
  | _ -> (
      match value with
      | Op (((`Tuple | `Record _) as name), fields) -> Some (name, List.length fields)
      | _ -> None)

let structural_field_count left right =
  match (structural_layout left, structural_layout right) with
  | Some a, Some b when a = b -> Some (snd a)
  | Some _, Some _ -> None
  | Some (_, count), None | None, Some (_, count) -> Some count
  | None, None -> None

let structural_extension context =
  let rec fields = function
    | Op (`Implies, [ guard; fact ]) ->
        List.map (fun consequence -> Op (`Implies, [ guard; consequence ])) (fields fact)
    | Op (`And, [ left; right ]) -> fields left @ fields right
    | Op (`Equal, [ left; right ]) -> (
        match structural_field_count left right with
        | Some count ->
            List.init count (fun index ->
                normalize
                  (Op
                     ( `Equal,
                       [
                         Op (`Projection, [ left; N (Z.of_int index) ]);
                         Op (`Projection, [ right; N (Z.of_int index) ]);
                       ] )))
        | None -> [])
    | _ -> []
  in
  let fields = List.concat_map fields context in
  if fields = [] then context
  else List.sort_uniq compare ((Op (`ValueStructureRules, []) :: fields) @ context)

let rec map_expression_types typ = function
  | Op (`Call (symbol, site, types), args) ->
      Op (`Call (symbol, site, List.map typ types), List.map (map_expression_types typ) args)
  | V (id, t) -> V (id, typ t)
  | Closure (source, body) -> Closure (source, map_expression_types typ body)
  | Gather (a, i) -> Gather (map_expression_types typ a, map_expression_types typ i)
  | Op (name, args) -> Op (name, List.map (map_expression_types typ) args)
  | value -> value

(* Only match types justified by the actual logical value. Repeated shape
   witnesses generate obligations instead of relying on source binder IDs. *)
let instantiate_rule (rule : Rewrite.rule) matched application =
  let shapes = ref [] and env = ref matched and types = Hashtbl.create 4 in
  let rec header_type expected actual =
    match (expected, actual) with
    | TypeParameter (id, _), actual -> (
        match Hashtbl.find_opt types id with
        | None ->
            Hashtbl.add types id actual;
            true
        | Some previous -> previous = actual)
    | Array (a, ds), Array (b, es) -> List.length ds = List.length es && header_type a b
    | Function (xs, r, a), Function (ys, s, b) ->
        Effect_row.has_no_requests a && Effect_row.has_no_requests b
        && header_types (r :: xs) (s :: ys)
    | Storage (a, Cell (mut, _, _)), Storage (b, Cell (other, _, _)) when mut = other ->
        header_type a b
    | Storage (a, Owner), Storage (b, Owner) | Storage (a, Interval _), Storage (b, Interval _) ->
        header_type a b
    | Product xs, Product ys -> header_types xs ys
    | Record (n, xs, ds, _), Record (m, ys, es, _) ->
        n = m && List.length ds = List.length es && header_types xs ys
    | Sum (n, xs, _), Sum (m, ys, _) -> n = m && header_types xs ys
    | a, b -> a = b
  and header_types xs ys = List.length xs = List.length ys && List.for_all2 header_type xs ys in
  let rec call_headers pattern actual =
    match (pattern, actual) with
    | Op (`Call (symbol, -1, xs), args), Op (`Call (other, -1, ys), values) ->
        symbol = other && header_types xs ys && children args values
    | Op (_, args), Op (_, values) -> children args values
    | Gather (a, i), Gather (b, j) -> call_headers a b && call_headers i j
    | _ -> true
  and children xs ys = List.length xs = List.length ys && List.for_all2 call_headers xs ys in
  let headers_valid = call_headers rule.lhs application in
  let instance_type =
    Core.map_type_parameters (fun id name ->
        Option.value (Hashtbl.find_opt types id) ~default:(TypeParameter (id, name)))
  in
  let bind dimension actual =
    (match normalize actual with
    | V (_, Scalar Syntax.Nat) -> ()
    | N n when Z.sign n >= 0 -> ()
    | _ -> shapes := Op (`Ge, [ actual; N Z.zero ]) :: !shapes);
    let require expected =
      if normalize expected <> normalize actual then
        shapes := Op (`Equal, [ expected; actual ]) :: !shapes
    in
    match dimension with
    | Known n -> require (N n)
    | Symbol (id, _) -> (
        match IntMap.find_opt id !env with
        | None -> env := IntMap.add id actual !env
        | Some value -> require value)
    | Dynamic _ -> ()
  in
  let element expected actual =
    match expected with
    | TypeParameter (id, _) -> (
        match Hashtbl.find_opt types id with
        | Some previous -> previous = actual
        | None ->
            Hashtbl.add types id actual;
            true)
    | Scalar _ -> expected = actual
    | _ -> false
  in
  let valid (b : binding) =
    let value = IntMap.find b.uid matched in
    match (instance_type b.typ, value) with
    | Scalar Syntax.Nat, N n -> Z.sign n >= 0
    | Scalar Syntax.I64, N n -> Z.fits_int64 n
    | Array (expected, dims), _ -> (
        let actual =
          match (expected, value) with
          | Scalar Syntax.Nat, Op (`Vector, items)
            when List.for_all (function N n -> Z.sign n >= 0 | _ -> false) items ->
              Some expected
          | Scalar Syntax.I64, Op (`Vector, items)
            when List.for_all (function N n -> Z.fits_int64 n | _ -> false) items ->
              Some expected
          | _ -> (
              match expression_type value with
              | Some (Array (typ, _)) -> Some typ
              | _ -> Option.map (fun s -> Scalar s) (scalar_element value))
        in
        match (actual, array_shape value) with
        | Some typ, Some axes when element expected typ && List.length axes = List.length dims ->
            List.iter2 bind dims axes;
            true
        | _ -> false)
    | Storage _, (Op ((`BufferState | `ViewValue), _) | V (_, Storage _)) -> true
    | (Function _ as expected), _ when Core.total_arrow b.typ ->
        Option.fold ~none:false ~some:(header_type expected) (expression_type value)
    | expected, _ -> Option.fold ~none:false ~some:(element expected) (expression_type value)
  in
  if
    headers_valid
    && List.for_all valid rule.parameters
    && List.for_all (fun (b : binding) -> IntMap.mem b.uid !env) rule.dimensions
  then
    let typ =
      Core.map_type_parameters (fun id name ->
          Option.value (Hashtbl.find_opt types id) ~default:(TypeParameter (id, name)))
    in
    let dimension = function
      | Symbol (id, _) as original -> (
          match IntMap.find_opt id !env with
          | None -> original
          | Some value -> (
              match normalize value with
              | N n -> Known n
              | V (id, Scalar Syntax.Nat) -> Symbol (id, "$shape")
              | _ -> Dynamic (-1)))
      | Dynamic _ -> Dynamic (-1)
      | d -> d
    in
    let canonical = function
      | Symbol (id, _) -> Symbol (id, "$shape")
      | Dynamic _ -> Dynamic (-1)
      | d -> d
    in
    let typ value = Core.map_dimensions canonical (typ (Core.map_dimensions dimension value)) in
    Some ((fun value -> substitute !env (map_expression_types typ value)), List.rev !shapes)
  else None

let no_rules _ _ = []

(* Only residual obligations need the specialized primitive semantics,
   bounded quantifiers, extensionality or the external decision procedure. *)
let solve_residual ~check ~derive ~split establish context goal =
  if match goal with Op ((`Forall | `Exists), [ _; Op (`Vector, []); _ ]) -> true | _ -> false
  then match goal with Op (`Forall, _) -> Some Proof_rule.Empty_forall | _ -> None
  else if
    match normalize goal with
    | Op (`Forall, [ _; Op (`Iota, [ length ]); _ ]) ->
        Option.is_some (arithmetic ~local:true context (Op (`Equal, [ length; N Z.zero ])))
    | _ -> false
  then Some (Proof_rule.Subgoals (Empty_forall, [ Interval ]))
  else if
    List.exists has_application (goal :: context)
    && match normalize goal with Op (`Forall, [ V _; Op (`Iota, [ _ ]); _ ]) -> true | _ -> false
  then
    let binder, length, body =
      match normalize goal with
      | Op (`Forall, [ V (id, typ); Op (`Iota, [ length ]); body ]) -> ((id, typ), length, body)
      | _ -> assert false
    in
    let id, typ = binder in
    let index = fresh_symbol context goal typ in
    if
      Option.is_some
        (establish
           (range_condition index length :: context)
           (substitute (IntMap.singleton id index) body))
    then Some Proof_rule.Bounded_forall
    else None
  else
    let context = List.filter (fun fact -> not (contains_unknown fact)) context in
    (* Theory extensions. Each stage may add facts, or rewrite the goal, so
       that a later stage matches. The order is deliberate and documented in
       docs/rewriting.md:

       - [array] and [boundary] decide shape equalities, slice endpoints and
         array observations. Both may rewrite the goal.
       - [selection] adds the finite-index
         definition of a primitive over the vectors a term mentions.
       - [quantified] instantiates bounded universals against the goal.
       - [array] runs again because the stages above can expose shapes the
         first pass could not see.
       - [structural] adds the field equalities of structurally equal values.

       Every stage derives facts from [free_subterms] only. A term under a
       binder mentions rigid variables, so a fact about it would not hold of
       the goal. *)
    let extend context goal =
      let context, goal = array_extension context goal in
      let context, goal = boundary_extension ~check context goal in
      let context = selection_extension ~derive context goal in
      let context = quantified_extension ~check context goal in
      let context, goal = array_extension context goal in
      (structural_extension context, goal)
    in
    let context, goal = extend context goal in
    let context, goal, immediate =
      match rule context goal with
      | Some _ as proof -> (context, goal, proof)
      | None -> (
          match normalize goal with
          | Op ((`Forall | `Exists | `And | `Or | `Implies | `Iff | `Defined), _) ->
              (context, goal, None)
          | _ ->
              let context, goal = callback_extension ~check establish context goal in
              (context, goal, rule context goal))
    in
    match immediate with
    | Some rule -> Some rule
    | None -> (
        let goal_terms = free_subterms (normalize goal) in
        let relevant_match fact =
          Option.bind
            (first_match (normalize fact))
            (fun selected ->
              let _, subject, _ = Option.get (match_expression selected) in
              if List.mem subject goal_terms then Some selected else None)
        in
        let selected =
          match first_match (normalize goal) with
          | Some _ as selected -> selected
          | None -> List.find_map relevant_match context
        in
        match selected with
        | Some selected when split () ->
            if
              List.for_all
                (fun (goal, context) ->
                  List.exists (fun condition -> normalize condition = B false) context
                  || Option.is_some (establish context goal))
                (match_cases (List.map normalize context) (normalize goal) selected)
            then Some Proof_rule.Exhaustive_match
            else None
        | _ -> (
            match normalize goal with
            | Op (`Defined, [ Op (`Apply, _) ]) ->
                let admitted context goal =
                  let rec guarded guards = function
                    | Op (`Implies, [ premise; conclusion ]) ->
                        guarded (premise :: guards) conclusion
                    | conclusion ->
                        alpha_normalize conclusion = alpha_normalize goal
                        && List.for_all
                             (fun guard -> Option.is_some (establish context guard))
                             guards
                  in
                  List.exists (guarded []) context
                in
                if admitted context goal then Some Proof_rule.Callback_domain
                else
                  let context, goal = callback_extension ~check establish context goal in
                  if admitted context goal then Some Proof_rule.Callback_domain else None
            | Op (((`Forall | `Exists) as quantifier), [ V (id, typ); domain; body ]) ->
                let prove value assumptions =
                  let predicate = substitute (IntMap.singleton id value) body in
                  Option.is_some (establish (assumptions @ context) predicate)
                in
                let solved =
                  match normalize domain with
                  | Op (`Vector, values) ->
                      (if quantifier = `Forall then List.for_all else List.exists)
                        (fun value -> prove value [])
                        values
                  | Op (`Iota, [ N length ]) when Z.equal length Z.zero -> quantifier = `Forall
                  | Op (`Iota, [ length ]) when quantifier = `Forall ->
                      let index = fresh_symbol context goal typ in
                      let bounds = range_condition index length in
                      prove index [ bounds ]
                  | Op (`Iota, [ length ]) ->
                      List.exists
                        (fun index ->
                          Option.is_some (establish context (range_condition index length))
                          && prove index [])
                        (List.filter
                           (fun value -> value <> V (id, typ))
                           (witness_candidates context body))
                  | domain
                    when array_shape domain
                         |> Option.fold ~none:false ~some:(fun ds -> List.length ds = 1) ->
                      let length = Op (`Size, [ domain ]) in
                      if quantifier = `Forall then
                        let index = fresh_symbol context goal (Scalar Syntax.Nat) in
                        prove
                          (normalize (Op (`Index, [ domain; index ])))
                          [ range_condition index length ]
                      else
                        List.exists
                          (fun index ->
                            Option.is_some (establish context (range_condition index length))
                            && prove (normalize (Op (`Index, [ domain; index ]))) [])
                          (witness_candidates context goal)
                  | _ -> false
                in
                if solved then
                  Some
                    (if quantifier = `Forall then Proof_rule.Bounded_forall
                     else Proof_rule.Bounded_exists)
                else None
            | Op (`Not, [ Op (((`Forall | `Exists) as quantifier), [ binder; domain; body ]) ]) ->
                establish context
                  (Op
                     ( (if quantifier = `Forall then `Exists else `Forall),
                       [ binder; domain; Op (`Not, [ body ]) ] ))
            | Op (`And, [ a; b ])
              when Option.is_some (establish context a) && Option.is_some (establish context b) ->
                Some Proof_rule.Conjunction
            | Op (`Implies, [ a; b ]) -> (
                match establish (a :: context) b with
                | Some _ as proof -> proof
                | None ->
                    Option.map
                      (fun _ -> Proof_rule.Vacuous_implication)
                      (establish context (Op (`Not, [ a ]))))
            | Op (`Iff, [ a; b ])
              when Option.is_some (establish (a :: context) b)
                   && Option.is_some (establish (b :: context) a) ->
                Some Proof_rule.Equivalence
            | Op (`Or, [ a; b ])
              when Option.is_some (establish context a) || Option.is_some (establish context b) ->
                Some Proof_rule.Disjunction
            | Op (`SameShape, [ a; b ]) -> (
                match (array_shape a, array_shape b) with
                | Some left, Some right
                  when List.length left = List.length right
                       && List.for_all2
                            (fun x y -> Option.is_some (establish context (Op (`Equal, [ x; y ]))))
                            left right ->
                    Some Proof_rule.Shape_equality
                | _ -> None)
            | Op (`Equal, [ Op (`Index, [ a; i ]); Op (`Index, [ b; j ]) ])
              when a = b
                   && Option.is_some (array_shape a)
                   && array_shape i = None
                   && array_shape j = None ->
                if Option.is_some (establish context (Op (`Equal, [ i; j ]))) then
                  Some Proof_rule.Coordinate_congruence
                else arithmetic context goal
            | Op
                ( `Equal,
                  [
                    Op (`If, [ Op (`Equal, [ i; j ]); _; Op (`Index, [ x; k ]) ]);
                    Op (`Index, [ y; l ]);
                  ] )
              when x = y && k = l
                   && Option.is_some (check "frame separation" context (Op (`NotEqual, [ i; j ])))
              ->
                Some Proof_rule.Update_frame
            | Op (`Equal, [ Op (`WriteRange, [ contents; length; B true; _ ]); original ])
              when contents = original
                   && Option.is_some (establish context (Op (`Equal, [ length; N Z.zero ]))) ->
                Some Proof_rule.Empty_prefix_frame
            | Op
                ( `Equal,
                  [
                    Op
                      ( `Segment,
                        [ Op (`SegmentReplace, [ contents; start; length; _ ]); offset; extent ] );
                    original;
                  ] )
              when original = normalize (Op (`Segment, [ contents; offset; extent ]))
                   && Option.is_some
                        (establish context
                           (Op
                              ( `Or,
                                [
                                  Op (`Le, [ Op (`Plus, [ start; length ]); offset ]);
                                  Op (`Le, [ Op (`Plus, [ offset; extent ]); start ]);
                                ] ))) ->
                Some Proof_rule.Borrowed_frame
            | Op (`Equal, [ Op (`Index, [ Op (`Update, [ x; i; _ ]); j ]); Op (`Index, [ y; k ]) ])
              when x = y && j = k
                   && Option.is_some (check "frame separation" context (Op (`NotEqual, [ i; j ])))
              ->
                Some Proof_rule.Update_frame
            | Op
                ( `Equal,
                  [
                    Op (`Index, [ Op (`Scatter, [ x; indices; _ ]); coordinate ]);
                    Op (`Index, [ y; same ]);
                  ] )
              when x = y && coordinate = same -> (
                match explicit_elements indices with
                | Some positions
                  when List.for_all
                         (fun p ->
                           match
                             coordinate_separation (coordinate_rank coordinate) p coordinate
                           with
                           | Some condition -> Option.is_some (establish context condition)
                           | _ -> false)
                         positions ->
                    Some Proof_rule.Scatter_frame
                | _ -> None)
            | Op (`Equal, [ a; b ]) when Option.is_some (structural_field_count a b) ->
                let count = Option.get (structural_field_count a b) in
                if
                  List.for_all
                    (fun index ->
                      Option.is_some
                        (establish context
                           (Op
                              ( `Equal,
                                [
                                  Op (`Projection, [ a; N (Z.of_int index) ]);
                                  Op (`Projection, [ b; N (Z.of_int index) ]);
                                ] ))))
                    (List.init count Fun.id)
                then Some Proof_rule.Value_extensionality
                else None
            | Op (`Equal, [ a; b ])
              when Option.is_some (array_shape a) && Option.is_some (array_shape b) ->
                let left = Option.get (array_shape a) and right = Option.get (array_shape b) in
                if
                  List.length left <> List.length right
                  || not
                       (List.for_all2
                          (fun x y -> Option.is_some (establish context (Op (`Equal, [ x; y ]))))
                          left right)
                then None
                else
                  let coordinates = fresh_coordinates context goal left in
                  let assumptions = List.rev_map2 range_condition coordinates left in
                  let index = coordinate_value coordinates in
                  if
                    Option.is_some
                      (Smt.with_purpose "array extensionality" (fun () ->
                           establish (assumptions @ context)
                             (Op (`Equal, [ Op (`Index, [ a; index ]); Op (`Index, [ b; index ]) ]))))
                  then Some Proof_rule.Array_extensionality
                  else None
            | _ -> arithmetic context goal))

let establish_with rules context goal =
  (* Budgets are local to an obligation. A failed attempt never adds an
     assumption or changes the theory seen by another proof. *)
  let attempts = ref 96 and fuel = ref 64 and splits = ref 8 in
  let take_split () =
    if !splits <= 0 then false
    else (
      decr splits;
      true)
  in
  let limit = 256 + (4 * Rewrite.weight goal) in
  (* Only implications introduced by the proof can trigger local rewriting.
     Residual solvers keep generated instances in their subgoal contexts. *)
  let sources context =
    List.concat_map (fun fact -> conjunction_facts (normalize fact)) context
    |> List.filter (function Op (`Implies, _) -> true | _ -> false)
  in
  let rec solve local_sources active context goal =
    let normalized = normalize goal in
    if contains_unknown goal then None
    else if normalized = B true then Some Proof_rule.Assumption
    else if List.mem (normalized, context) active then None
    else
      let next = (normalized, context) :: active in
      let establish = solve local_sources next in
      let prove claim =
        if List.mem_assoc (normalize claim) next then None else establish context claim
      in
      let children = ref [] in
      let record answer =
        (match answer with
        | Some
            (( Proof_rule.Chain _ | Interval | Linear_arithmetic _ | Congruence _ | Split _
             | Subgoals _ ) as step)
          when not (List.mem step !children) ->
            children := step :: !children
        | _ -> ());
        answer
      in
      let indexed key term =
        List.map
          (fun (r : Rewrite.rule) ->
            { r with guards = List.map (freshen_proof_binders context normalized) r.guards })
          (rules key term)
      in
      (* Try an exact rule before local substitutions hide the application.
         This is a cut, so record the proof even when the final goal is
         solved by arithmetic on the enriched context. *)
      let derive facts = function
        | Op (head, args) as claim when !fuel > 0 ->
            let prove usage condition =
              if List.mem_assoc (normalize condition) next then None
              else Smt.with_purpose usage (fun () -> establish facts condition)
            in
            let use rule =
              match
                Rewrite.apply ~canonical:alpha_normalize ~facts ~limit ~normalize
                  ~instantiate:instantiate_rule ~prove ~blocked:ignore ~branch:[] claim rule
              with
              | Some (B true, step) ->
                  decr fuel;
                  children := step :: !children;
                  true
              | _ -> false
            in
            List.exists use (indexed (head, List.length args) claim)
        | _ -> false
      in
      let residual () =
        let subgoal facts claim =
          let introduced =
            match normalized with
            | Op (`Implies, [ a; _ ]) -> sources [ a ]
            | Op (`Iff, [ a; b ]) -> sources [ a; b ]
            | _ -> []
          in
          record (solve (introduced @ local_sources) next facts claim)
        in
        let check usage facts claim = record (arithmetic ~usage facts claim) in
        Option.map
          (fun proof ->
            match List.filter (fun child -> child <> proof) !children with
            | [] -> proof
            | children -> Proof_rule.Subgoals (proof, List.rev children))
          (solve_residual ~check ~derive ~split:take_split subgoal context goal)
      in
      let direct () =
        match arithmetic ~local:true context normalized with
        | Some _ as proof -> proof
        | None -> (
            match normalized with
            | Op (`Equal, [ a; b ]) ->
                Smt.with_purpose "congruence" (fun () -> Rewrite.congruence prove a b)
            | _ -> None)
      in
      let simplify facts =
        decr attempts;
        let candidate = ref None in
        let rec blocked = function
          | B _ -> ()
          | Op (`Not, [ test ]) -> blocked test
          | test ->
              if
                !splits > 0 && !candidate = None && Rewrite.first_order test
                && not
                     (List.mem test context || List.mem test facts
                     || List.mem (Op (`Not, [ test ])) facts)
              then candidate := Some test
        in
        let split condition =
          if !attempts <= 0 || not (take_split ()) then None
          else
            let branch label fact =
              Smt.with_purpose label (fun () ->
                  solve (sources [ fact ] @ local_sources) next (fact :: context) goal)
            in
            let ( let* ) = Option.bind in
            let* yes = branch "automatic case true" condition in
            let* no = branch "automatic case false" (Op (`Not, [ condition ])) in
            Some (Proof_rule.Split { goal; condition; yes; no })
        in
        let local () =
          let ( let* ) = Option.bind in
          let occurs term = contains_expression term normalized in
          let guard label claim =
            if !attempts <= 0 then None else Smt.with_purpose label (fun () -> prove claim)
          in
          let* conclusion, step =
            Rewrite.local_fact ~occurs ~sources:local_sources ~blocked ~prove:guard facts
          in
          let* result = establish (conclusion :: context) goal in
          Some (Proof_rule.Chain [ step; result ])
        in
        let fertilize () =
          if !fuel <= 0 then None
          else
            match Rewrite.fertilize ~normalize facts with
            | [] -> None
            | consequences ->
                decr fuel;
                let more, steps = List.split consequences in
                Option.map
                  (fun proof -> Proof_rule.Chain (steps @ [ proof ]))
                  (establish (more @ context) goal)
        in
        let eliminate () =
          if !fuel <= 0 then None
          else
            let ( let* ) = Option.bind in
            let* before, after, step =
              Rewrite.eliminate_read ~prove ~range:range_condition ~normalize ~facts normalized
            in
            decr fuel;
            let rec replace = function
              | t when t = before -> after
              | Op (head, args) when Rewrite.value_head head -> Op (head, List.map replace args)
              | Gather (a, i) -> Gather (replace a, replace i)
              | t -> t
            in
            let reduced = normalize (replace normalized) in
            if Rewrite.weight reduced > limit then None
            else Option.map (fun proof -> Proof_rule.Chain [ step; proof ]) (prove reduced)
        in
        let decide branch test =
          if List.mem test (branch @ facts) then Some Proof_rule.Assumption
          else arithmetic ~local:true (branch @ context) test
        in
        let relieve branch usage claim =
          Smt.with_purpose usage (fun () -> establish (branch @ context) claim)
        in
        let rewritten =
          Rewrite.simplify ~canonical:alpha_normalize ~blocked ~fuel ~limit ~normalize
            ~instantiate:instantiate_rule ~decide ~prove:relieve ~rules:indexed ~facts normalized
        in
        let continue (term, steps) =
          Option.map (fun last -> Proof_rule.Chain (steps @ [ last ])) (prove term)
        in
        List.find_map
          (fun attempt -> attempt ())
          [
            (fun () -> Option.bind rewritten continue);
            local;
            direct;
            eliminate;
            (fun () -> Option.bind !candidate split);
            fertilize;
            residual;
          ]
      in
      let facts = List.concat_map (fun fact -> conjunction_facts (normalize fact)) context in
      if
        List.mem normalized facts
        ||
        match normalized with
        | Op ((`Forall | `Exists), _) ->
            List.exists (fun p -> alpha_normalize p = alpha_normalize normalized) facts
        | _ -> false
      then Some Proof_rule.Assumption
      else if List.mem (B false) facts then Some Proof_rule.Inconsistent_premises
      else if !attempts <= 0 || Rewrite.weight normalized > limit then residual ()
      else simplify facts
  in

  solve (sources context) [] context goal

let establish = establish_with no_rules

let call_substitution p call =
  let callee = Core.function_by_id p call.callee in
  let env =
    List.fold_left2
      (fun env b a -> IntMap.add b.uid (expression a) env)
      IntMap.empty callee.parameters call.arguments
  in
  let env =
    List.fold_left
      (fun env b ->
        match dimension_argument b.uid callee.parameters (List.map expression call.arguments) with
        | Some value -> IntMap.add b.uid value env
        | None -> env)
      env callee.dimensions
  in
  (callee, env)

let observer_header ?(unconditional = true) fn =
  Syntax.promises_safe_termination fn.source
  && fn.source.effects = [] && fn.source.effect_tail = None && fn.instances = []
  && ((not unconditional) || fn.requires = [])
  && (not (stores_callable fn.result.typ))
  && List.for_all
       (fun (parameter : binding) ->
         match parameter.typ with
         | Storage _ -> Core.observes_storage fn
         | Capability _ -> false
         | _ -> Core.total_arrow parameter.typ || not (stores_callable parameter.typ))
       fn.parameters

(* An inferred higher-order definition can be total for specific callbacks. *)
let checks_callback_instance caller callee =
  Syntax.promises_safe_termination caller.source
  && (not callee.source.effects_explicit)
  && callee.source.body <> []
  && callee.source.type_parameters <> []
  && callee.instances = [] && callee.requires = [] && callee.witness = None
  && List.exists
       (fun (parameter : binding) ->
         match parameter.typ with Function _ -> not (Core.total_arrow parameter.typ) | _ -> false)
       callee.parameters

let observations ?normalized p =
  let normalized = match normalized with Some n -> n | None -> Cbpv.normalize p in
  let rec safe path symbol =
    let fn = Core.function_by_id p symbol in
    let immediate (v : Cbpv.value) = match v.form with Thunk _ -> false | _ -> true in
    let rec term (c : Cbpv.computation) =
      let arm (t : Cbpv.computation) =
        (not (needs_shape_check (Cbpv.result_type c) (Cbpv.result_type t))) && term t
      in
      match c.operation with
      | Return v -> immediate v
      | Bind (_, producer, rest) -> term producer && term rest
      | Case (`If, _, a, b) -> arm a && arm b
      | MatchSum (_, arms) -> List.for_all (fun (_, _, t) -> arm t) arms
      | Block statements -> body (Cbpv.result_type c) statements
      | Execute ins -> (
          List.for_all immediate (Cbpv.operands ins)
          &&
          match (ins, Cbpv.result_type c) with
          | Record (_, fields), Record (_, _, _, types) ->
              List.for_all
                (fun (label, (field : Cbpv.value)) ->
                  not (needs_shape_check (List.assoc label types) field.typ))
                fields
          | Variant (label, Some payload), Sum (_, _, variants) ->
              Option.fold ~none:false
                ~some:(fun expected -> not (needs_shape_check expected payload.typ))
                (List.assoc label variants)
          | ( ( Text _ | Projection _ | Tuple _
              | Variant (_, None)
              | Primitive ((`Size | `Shape | `RankOf | `RefRead), _) ),
              _ ) ->
              true
          | Binary ((`Plus | `Times), _, _), Scalar Syntax.Nat
          | Binary ((`Plus | `Times | `Minus), _, _), Scalar Syntax.Integer
          | Binary ((#Operator.comparison | `Equal | `NotEqual), _, _), Scalar Syntax.Bool ->
              true
          | Call (callee, _, types, args), _ ->
              List.for_all2
                (fun expected (arg : Cbpv.value) -> not (needs_shape_check expected arg.typ))
                types args
              && safe (symbol :: path) callee
          | _ -> false)
      | _ -> false
    and body expected (statements : Cbpv.statement list) =
      match statements with
      | [ { operation = Return result; _ } ] ->
          (not (needs_shape_check expected (Cbpv.result_type result))) && term result
      | { operation = Have _ | HaveBlock _; _ } :: rest -> body expected rest
      | { operation = Assert { operation = Return { form = Boolean true; _ }; _ }; _ } :: rest ->
          body expected rest
      | { operation = Bind (binding, value); _ } :: rest ->
          (not (needs_shape_check binding.typ (Cbpv.result_type value)))
          && term value && body expected rest
      | [ { operation = Branch (c, yes, no); _ } ] ->
          term c && body expected yes && body expected no
      | _ -> false
    in
    (not (List.mem symbol path))
    && observer_header fn
    && (List.mem fn.source.name (Core.syntax p).externals
       || body fn.result.typ (Cbpv.body normalized symbol))
  in
  List.filter_map (fun fn -> if safe [] fn.symbol then Some fn.symbol else None) (Core.functions p)

let rec observe symbols = function
  | Op (`Call (symbol, _, types), args)
    when List.exists (fun id -> id.spelling = symbol.spelling) symbols ->
      let symbol = List.find (fun id -> id.spelling = symbol.spelling) symbols in
      let typ =
        Core.map_dimensions (function
          | Dynamic _ -> Dynamic (-1)
          | Symbol (id, _) -> Symbol (id, "$shape")
          | d -> d)
      in
      Op (`Call (symbol, -1, List.map typ types), List.map (observe symbols) args)
  | Op (head, args) -> Op (head, List.map (observe symbols) args)
  | Gather (array, index) -> Gather (observe symbols array, observe symbols index)
  | value -> value

let make_evidence ?(timed_out = false) ?(concrete = false)
    ({ subject; label = goal; hypotheses = assumptions; conclusion = proposition; origin } :
      Vcgen.sequent) solved =
  let structural =
    exists_expression (function
      | V (_, (Record _ | Product _ | Array ((Record _ | Product _ | Array _ | Sum _), _))) -> true
      | Op ((`Tuple | `ValueStructureRules | `Record _), _) -> true
      | _ -> false)
  in
  let structural_dependencies =
    if Option.is_some solved && List.exists structural (proposition :: assumptions) then
      [ "trusted value structure and array extensionality rules" ]
    else []
  in
  let fold =
    exists_expression (function Op ((`Foldl | `Foldr | `Scanl), _) -> true | _ -> false)
  in
  let fold_dependencies =
    if Option.is_some solved && List.exists fold (proposition :: assumptions) then
      [ "trusted ordered fold and scan rules" ]
    else []
  in
  let existential =
    exists_expression (function
      | Op (`Exists, _) | Op (`Not, [ Op (`Forall, _) ]) -> true
      | _ -> false)
  in
  let existential_assumptions =
    if List.exists existential assumptions then
      let context, goal = array_extension assumptions proposition in
      existential_context context goal
    else assumptions
  in
  let existential_dependencies =
    if
      Option.is_some solved
      && List.exists
           (function Op (`ExistentialEvidence, _) -> true | _ -> false)
           existential_assumptions
    then [ "trusted bounded existential elimination"; "proof rules"; "primitive contracts" ]
    else []
  in
  let assumptions = existential_assumptions in
  let equality_dependencies =
    if Option.is_some solved then
      let context, _ = array_extension assumptions proposition in
      if List.mem (Op (`ArrayEqualityRules, [])) context then [ "trusted array equality rules" ]
      else []
    else []
  in
  let selection = exists_expression (function Op (`Compress, _) -> true | _ -> false) in
  let tabulation = exists_expression (function Op (`Tabulate, _) -> true | _ -> false) in
  let tabulation_dependencies =
    if Option.is_some solved && List.exists tabulation (proposition :: assumptions) then
      [ "trusted fixed-rank tabulation rules"; "proof rules"; "primitive contracts" ]
    else []
  in
  {
    subject;
    origin =
      (match solved with
      | None -> origin
      | Some _ -> Option.map (fun source -> { source with bindings = IntMap.empty }) origin);
    outcome =
      (if Option.is_some solved then Diagnostic.Proved
       else if concrete && normalize proposition = B false then Diagnostic.Disproved
       else if timed_out then Diagnostic.Timeout
       else Diagnostic.Unknown);
    goal;
    assumptions;
    proposition;
    rule = solved;
    dependencies =
      structural_dependencies @ tabulation_dependencies @ fold_dependencies
      @ existential_dependencies @ equality_dependencies
      @ (if solved = Some Proof_rule.Array_induction then [ "trusted vector induction" ] else [])
      @ (if Option.is_some solved && List.exists selection (proposition :: assumptions) then
           [ "trusted stable selection rules" ]
         else [])
      @ List.filter_map
          (function
            | Op (`LoopFrame, []) -> Some "trusted SCI loop frame"
            | Op (`BufferStateRules, []) -> Some "trusted buffer state rules"
            | Op (`ArrayEqualityRules, []) -> Some "trusted array equality rules"
            | Op (`SelectionRules, []) -> Some "trusted stable selection rules"
            | Op (`Dependency name, []) -> Some name
            | Op (`RankLiftingRules, []) -> Some "trusted rank cell rules"
            | Op (`AxisPermutationRules, []) -> Some "trusted finite axis permutation rules"
            | Op (`ReshapeRules, []) -> Some "trusted row-major reshape rules"
            | Op (`CallbackRules, []) -> Some "trusted pure callback rules"
            | Op (((`Theorem _ | `Contract _) as dep), []) -> Some (Proof_symbol.name dep)
            | _ -> None)
          assumptions
      @ Option.fold ~none:[] ~some:Proof_rule.dependencies solved
      |> List.sort_uniq compare;
  }

let closure_environment pattern actual =
  let add env id value =
    match IntMap.find_opt id env with
    | None -> Some (IntMap.add id value env)
    | Some previous when normalize previous = normalize value -> Some env
    | _ -> None
  in
  let rec dimensions env typ value =
    match typ with
    | Storage (t, Cell _) -> dimensions env t (normalize (Op (`RefRead, [ value ])))
    | Array (_, declared) -> (
        match array_shape (normalize value) with
        | Some actual when List.length declared = List.length actual ->
            List.fold_left2
              (fun env declared actual ->
                Option.bind env (fun env ->
                    match declared with
                    | Symbol (id, _) -> add env id (normalize actual)
                    | _ -> Some env))
              (Some env) declared actual
        | _ -> Some env)
    | Product fields ->
        List.fold_left
          (fun env (index, typ) ->
            Option.bind env (fun env ->
                dimensions env typ (Op (`Projection, [ value; N (Z.of_int index) ]))))
          (Some env)
          (List.mapi (fun i t -> (i, t)) fields)
    | Record (_, _, _, fields) ->
        List.fold_left
          (fun env (index, (_, typ)) ->
            Option.bind env (fun env ->
                dimensions env typ (Op (`Projection, [ value; N (Z.of_int index) ]))))
          (Some env)
          (List.mapi (fun i t -> (i, t)) fields)
    | _ -> Some env
  in
  let rec matching env pattern actual =
    match (pattern, actual) with
    | V (id, typ), value -> Option.bind (add env id value) (fun env -> dimensions env typ value)
    | Closure (source, body), Closure (other, actual) when source = other ->
        matching env body actual
    | Gather (a, i), Gather (b, j) -> Option.bind (matching env a b) (fun env -> matching env i j)
    | Op (name, args), Op (other, values) when name = other && List.length args = List.length values
      ->
        List.fold_left2
          (fun env pattern value -> Option.bind env (fun env -> matching env pattern value))
          (Some env) args values
    | a, b when a = b -> Some env
    | _ -> None
  in
  matching IntMap.empty pattern actual

let rec value_shape_goals env expected actual value =
  if not (needs_shape_check expected actual) then []
  else
    let pending () = [ Op (`ValueShape, [ value ]) ] in
    let project index = normalize (Op (`Projection, [ value; N (Z.of_int index) ])) in
    match (expected, actual) with
    | Storage (t, Cell _), Storage (u, Cell _) ->
        value_shape_goals env t u (normalize (Op (`RefRead, [ value ])))
    | Array (wanted, dimensions), Array (element, axes)
      when List.length dimensions = List.length axes
           && List.for_all (function Dynamic _ -> true | _ -> false) dimensions
           && not (needs_shape_check wanted element) ->
        []
    | Array (wanted, dimensions), Array (element, axes) -> (
        match array_shape value with
        | Some shape when List.length shape = List.length dimensions ->
            let extents =
              List.filter_map
                (fun (dimension, extent) ->
                  match dimension with
                  | Dynamic _ -> None
                  | Known n -> Some (Op (`Equal, [ N n; extent ]))
                  | Symbol (uid, _) ->
                      Some (Op (`Equal, [ substitute env (V (uid, Scalar Syntax.Nat)); extent ])))
                (List.combine dimensions shape)
            in
            if needs_shape_check wanted element then
              let reserved = IntMap.bindings env |> List.map snd in
              let indices = fresh_coordinates reserved value shape in
              let contents = normalize (Op (`Index, [ value; coordinate_value indices ])) in
              let domains = value_shape_goals env wanted element contents in
              extents @ List.map (bind_coordinates `Forall indices shape) domains
            else extents
        | _ -> if List.length axes <> List.length dimensions then [ B false ] else pending ())
    | Product wanted, Product fields ->
        List.concat
          (List.mapi
             (fun index typ -> value_shape_goals env typ (List.nth fields index) (project index))
             wanted)
    | Record (_, _, _, wanted), Record (_, _, _, fields) ->
        List.concat
          (List.mapi
             (fun index (_, typ) ->
               value_shape_goals env typ (snd (List.nth fields index)) (project index))
             wanted)
    | Sum (_, _, wanted), Sum (_, _, variants) -> (
        match normalize value with
        | Op (`Variant, [ _; Op (`Constructor tag, []); payload ]) ->
            value_shape_goals env
              (Option.get (List.assoc tag wanted))
              (Option.get (List.assoc tag variants))
              payload
        | Op (`Variant, [ _; _ ]) -> []
        | _ -> pending ())
    | _ -> pending ()

(* Domain checks follow the normalized binding spine. Every operand of an
   instruction is a value, so producers are checked exactly once, in order.
   Executable operands have already passed through wp_compute. *)
let rec contains_block (c : Cbpv.computation) =
  match c.operation with Block _ -> true | _ -> List.exists contains_block (Cbpv.children c)

let rec domain_goals ?(translate = expression) ?entry_translate env context t =
  let entry_translate = Option.value entry_translate ~default:translate in
  computation_domains ~executing:false ~translate ~entry_translate env context
    (Cbpv.specification t)

and computation_domains ~executing ~translate ~entry_translate env context (c : Cbpv.computation) =
  let t = Cbpv.origin c in
  let value = substitute env (translate t) in
  if (not executing) && List.mem (Op (`Defined, [ value ])) context && not (contains_block c) then
    []
  else
    let sub env context body =
      computation_domains ~executing:false ~translate ~entry_translate env context body
    in
    let expression (v : Cbpv.value) = translate (Cbpv.site v) in
    let unresolved () = if executing then [ Unknown c.source ] else [ Op (`Defined, [ value ]) ] in
    let shape_domains (a : Cbpv.value) (b : Cbpv.value) =
      match (a.typ, b.typ) with
      | Array (_, ds), Array (_, es) when ds <> es ->
          [ Op (`SameShape, [ substitute env (expression a); substitute env (expression b) ]) ]
      | _ -> []
    in
    let i64_bounds x =
      [
        Op (`Ge, [ x; N (Z.of_int64 Int64.min_int) ]); Op (`Le, [ x; N (Z.of_int64 Int64.max_int) ]);
      ]
    in
    let arithmetic () =
      match Core.element t.typ with
      | Some Syntax.I64 -> (
          match t.typ with
          | Scalar _ -> i64_bounds value
          | _ ->
              [
                forall_cells value (fun index ->
                    Op (`And, i64_bounds (Op (`Index, [ value; index ]))));
              ])
      | Some Syntax.Nat -> (
          match t.typ with
          | Scalar _ -> [ Op (`Ge, [ value; N Z.zero ]) ]
          | _ ->
              [
                forall_cells value (fun index ->
                    Op (`Ge, [ Op (`Index, [ value; index ]); N Z.zero ]));
              ])
      | _ -> []
    in
    match c.operation with
    | Return _ -> []
    | Bind (_, producer, rest) -> sub env context producer @ sub env context rest
    | Snapshot body ->
        computation_domains ~executing:false ~translate:entry_translate ~entry_translate env context
          body
    | ResumeScope _ | Handle _ -> unresolved ()
    | Block body when Cbpv.logical_block body ->
        let rec block env context (body : Cbpv.statement list) =
          match body with
          | [] -> []
          | { Cbpv.Block.operation = Bind (b, x); _ } :: rest ->
              let value = substitute env (translate (Cbpv.origin x)) in
              sub env context x
              @ value_shape_goals env b.typ (Cbpv.result_type x) value
              @ block (IntMap.add b.uid value env) (Op (`Defined, [ value ]) :: context) rest
          | [ { operation = Return x; _ } ] ->
              sub env context x
              @ value_shape_goals env (Cbpv.result_type c) (Cbpv.result_type x)
                  (substitute env (translate (Cbpv.origin x)))
          | [ { operation = Branch (test, a, b); _ } ] ->
              let guard = substitute env (translate (Cbpv.origin test)) in
              let branch guard body =
                List.map
                  (fun goal -> Op (`Implies, [ guard; goal ]))
                  (block env (guard :: context) body)
              in
              sub env context test @ branch guard a @ branch (Op (`Not, [ guard ])) b
          | _ -> assert false
        in
        block env context body
    | Block _ -> unresolved ()
    | Case (_, test, yes, no) ->
        let guard = substitute env (expression test) in
        let branch condition body =
          List.map
            (fun goal -> Op (`Implies, [ condition; goal ]))
            (sub env (condition :: context) body)
        in
        branch guard yes @ branch (Op (`Not, [ guard ])) no
    | Quantify (quantifier, binder, domain, predicate) -> (
        let domain_value = normalize (substitute env (expression domain)) in
        let body_value env = substitute env (translate (Cbpv.origin predicate)) in
        let continue predicate =
          if quantifier = `Forall then predicate else Op (`Not, [ predicate ])
        in
        let predicate_domains env context = sub env context predicate in
        match explicit_elements domain_value with
        | Some values ->
            let rec prefix context conditions = function
              | [] -> []
              | value :: rest ->
                  let env = IntMap.add binder.uid value env in
                  let condition =
                    List.fold_right (fun a b -> Op (`And, [ a; b ])) conditions (B true)
                  in
                  let goals =
                    List.map
                      (fun goal -> Op (`Implies, [ condition; goal ]))
                      (predicate_domains env context)
                  in
                  let next = continue (body_value env) in
                  goals @ prefix (next :: context) (next :: conditions) rest
            in
            prefix context [] values
        | None ->
            let index = fresh_symbol context value (Scalar Syntax.Nat) in
            let index_id = match index with V (id, _) -> id | _ -> assert false in
            let earlier = fresh_symbol (index :: context) value (Scalar Syntax.Nat) in
            let item at = normalize (Op (`Index, [ domain_value; at ])) in
            let earlier_env = IntMap.add binder.uid (item earlier) env in
            let prefix =
              Op (`Forall, [ earlier; Op (`Iota, [ index ]); continue (body_value earlier_env) ])
            in
            let env = IntMap.add binder.uid (item index) env in
            let length = normalize (Op (`Size, [ domain_value ])) in
            let context = prefix :: range_condition index length :: context in
            List.map
              (fun goal ->
                Op
                  ( `Forall,
                    [
                      V (index_id, Scalar Syntax.Nat);
                      Op (`Iota, [ length ]);
                      Op (`Implies, [ prefix; goal ]);
                    ] ))
              (predicate_domains env context))
    | MatchSum _ -> (
        let x, nominal, arms =
          match c.operation with
          | MatchSum (x, arms) ->
              let name = match x.typ with Sum (n, _, _) -> n | _ -> assert false in
              ( x,
                name,
                List.map (fun (tag, b, t) -> ((`Constructor tag : Proof_symbol.t), b, t)) arms )
          | _ -> assert false
        in
        let subject = normalize (substitute env (expression x)) in
        match known_constructor context nominal subject with
        | Some (tag, payload) ->
            let _, binder, body = List.find (fun (n, _, _) -> n = tag) arms in
            let env =
              match (binder, payload) with Some b, [ v ] -> IntMap.add b.uid v env | _ -> env
            in
            sub env context body
        | None ->
            List.concat_map
              (fun (tag, _, body) ->
                List.map
                  (fun domain ->
                    let arm_expressions =
                      List.map
                        (fun (name, binder, _) ->
                          Op
                            ( `SumArm,
                              Op (name, [])
                              :: List.map
                                   (fun (b : binding) -> V (b.uid, b.typ))
                                   (Option.to_list binder)
                              @ [ (if name = tag then domain else B true) ] ))
                        arms
                    in
                    Op (`MatchSum, Op (`Nominal nominal, []) :: subject :: arm_expressions))
                  (sub env context body))
              arms)
    | Execute instruction -> (
        match instruction with
        | Read _ | Text _ -> []
        | Primitive ((`RankValue | `RankCallback), [ _ ]) -> []
        | Force (callback, arguments) ->
            callback_domain_goals
              ~total:(match callback.form with Variable b -> Core.total_arrow b.typ | _ -> false)
              ~entry_translate env context
              (substitute env (expression callback))
              (List.map
                 (fun (argument : Cbpv.value) ->
                   (argument.typ, substitute env (expression argument)))
                 arguments)
              t.typ
        | Access ({ program = Return Load; _ }, [ view; index ]) ->
            [
              Op (`Ge, [ substitute env (expression index); N Z.zero ]);
              Op
                ( `Lt,
                  [
                    substitute env (expression index);
                    Op (`ViewLength, [ substitute env (expression view) ]);
                  ] );
            ]
        | Access ({ program = Return _; _ }, _) -> []
        | Access _ -> unresolved ()
        | Variant (name, payload) -> (
            let variants = match t.typ with Sum (_, _, vs) -> vs | _ -> assert false in

            match (List.assoc name variants, payload) with
            | Some expected, Some actual when needs_shape_check expected actual.typ ->
                value_shape_goals env expected actual.typ (substitute env (expression actual))
            | _ -> [])
        | Vector xs ->
            let element = Option.get (Core.array_element t.typ) in
            List.concat_map
              (fun (x : Cbpv.value) ->
                value_shape_goals env element x.typ (substitute env (expression x)))
              xs
        | Tuple _ -> []
        | Record (_, fields) ->
            let declared = match t.typ with Record (_, _, _, ts) -> ts | _ -> assert false in
            List.concat_map
              (fun (name, (x : Cbpv.value)) ->
                value_shape_goals env (List.assoc name declared) x.typ
                  (substitute env (expression x)))
              fields
        | Projection (_, _) -> []
        | Unary (`Minus, _) -> arithmetic ()
        | Unary (_, _) -> []
        | Binary ((`Plus | `Minus | `Times), a, b) -> shape_domains a b @ arithmetic ()
        | Binary (`Divide, a, b) ->
            let left = substitute env (expression a) and right = substitute env (expression b) in
            let valid x y =
              let nonzero = Op (`NotEqual, [ y; N Z.zero ]) in
              if Core.element t.typ <> Some Syntax.I64 then nonzero
              else
                Op
                  ( `And,
                    [
                      nonzero;
                      Op
                        ( `Or,
                          [
                            Op (`NotEqual, [ x; N (Z.of_int64 Int64.min_int) ]);
                            Op (`NotEqual, [ y; N Z.minus_one ]);
                          ] );
                    ] )
            in
            let at typ v i = match typ with Array _ -> Op (`Index, [ v; i ]) | _ -> v in
            let check =
              match t.typ with
              | Array _ -> forall_cells value (fun i -> valid (at a.typ left i) (at b.typ right i))
              | _ -> valid left right
            in
            shape_domains a b @ [ check ]
        | Binary ((`Equal | `NotEqual), _, _) -> []
        | Binary (_, a, b) -> shape_domains a b
        | Index (x, i) -> (
            let array = substitute env (expression x) and index = substitute env (expression i) in
            let bound n = range_condition n (Op (`Size, [ array ])) in
            let extents value dimensions =
              match array_shape value with
              | Some shape when List.length shape = List.length dimensions -> shape
              | _ ->
                  List.mapi
                    (fun axis -> function
                      | Known n -> N n
                      | Symbol (uid, _) -> substitute env (V (uid, Scalar Syntax.Nat))
                      | Dynamic _ -> Op (`Axis, [ value; N (Z.of_int axis) ]))
                    dimensions
            in
            match Option.map fst (Core.index_signature x.typ i.typ) with
            | Some Scalar_index ->
                [ Op (`Ge, [ index; N Z.zero ]); Op (`Lt, [ index; Op (`Size, [ array ]) ]) ]
            | Some (Coordinate rank) -> (
                match coordinate_components rank (normalize index) with
                | Some coordinates ->
                    List.concat
                      (List.map2
                         (fun coordinate extent ->
                           [ Op (`Ge, [ coordinate; N Z.zero ]); Op (`Lt, [ coordinate; extent ]) ])
                         coordinates
                         (extents array (Core.dimensions_of x.typ)))
                | None -> unresolved ())
            | Some (Index_array dimensions) ->
                [
                  quantify_shape ~reserved:(array :: context) `Forall index
                    (extents index dimensions) (fun coordinate ->
                      bound (Op (`Index, [ index; coordinate ])));
                ]
            | None -> assert false)
        | Primitive (`Reshape, [ shape; input ]) -> (
            match substitute env (expression shape) with
            | Op (`Vector, dimensions) ->
                [
                  Op
                    ( `Equal,
                      [ product dimensions; Op (`Size, [ substitute env (expression input) ]) ] );
                ]
            | _ -> unresolved ())
        | Primitive ((`RankOf | `Shape), [ _ ]) -> []
        | Rank ([ rank ], callback, [ x ])
          when match rank_callback (substitute env (expression callback)) with
               | Op (`Lambda, [ V (id, _); V (other, _) ]) -> id = other
               | _ -> false -> (
            match rank_callback (substitute env (expression callback)) with
            | Op (`Lambda, [ V (id, parameter); V (other, _) ])
              when id = other
                   &&
                   match callback.typ with
                   | Function ([ declared ], result, _) ->
                       declared = parameter && result = parameter
                   | _ -> false ->
                let dimension = function
                  | Known n -> N n
                  | Symbol (uid, _) -> substitute env (V (uid, Scalar Syntax.Nat))
                  | Dynamic id -> Unknown id
                in
                let cell_domains =
                  match (parameter, x.typ) with
                  | Scalar _, _ -> []
                  | _, Array (element, _) when rank = 0 ->
                      if needs_shape_check parameter element then unresolved () else []
                  | Array (_, cell), Array (_, ds) when List.length cell <= List.length ds ->
                      let actual =
                        List.filteri (fun i _ -> i >= List.length ds - List.length cell) ds
                      in
                      List.filter_map
                        (fun (wanted, actual) ->
                          match wanted with
                          | Dynamic _ -> None
                          | _ when wanted = actual -> None
                          | _ -> Some (Op (`Equal, [ dimension wanted; dimension actual ])))
                        (List.combine cell actual)
                  | _ -> [ Op (`RankCellShape, [ value ]) ]
                in
                cell_domains
            | _ -> unresolved ())
        | Rank (ranks, callback, arguments) -> (
            match callback.typ with
            | Function (parameters, result, _) when rank_value_type result -> (
                let arrays =
                  List.map (fun argument -> substitute env (expression argument)) arguments
                in
                match rank_cells ~context ~goal:value ranks arrays with
                | None -> unresolved ()
                | Some (frame, frame_index, cells, contents) ->
                    let reserved =
                      (frame_index :: contents)
                      @ List.map (fun (_, _, index, _) -> index) cells
                      @ context
                    in
                    let indices = fresh_coordinates reserved value frame in
                    let index_id = match frame_index with V (id, _) -> id | _ -> assert false in
                    let contents =
                      List.map
                        (substitute (IntMap.singleton index_id (coordinate_value indices)))
                        contents
                    in
                    let assumptions = List.map2 range_condition indices frame in
                    let dimension = function
                      | Known n -> N n
                      | Symbol (id, _) -> substitute env (V (id, Scalar Syntax.Nat))
                      | Dynamic id -> Unknown id
                    in
                    let shape_domains =
                      List.concat
                        (List.map2
                           (fun parameter (own, cell, _, _) ->
                             let frame_goals =
                               if own = [] then []
                               else if List.length own = List.length frame then
                                 List.map2
                                   (fun left right -> Op (`Equal, [ left; right ]))
                                   own frame
                               else [ Op (`RankFrameShape, [ value ]) ]
                             in
                             let cell_goals =
                               match parameter with
                               | Array (_, expected)
                                 when List.length expected = List.length cell && cell <> [] ->
                                   List.filter_map
                                     (fun (expected, actual) ->
                                       match expected with
                                       | Dynamic _ -> None
                                       | _ -> Some (Op (`Equal, [ dimension expected; actual ])))
                                     (List.combine expected cell)
                               | _ when cell = [] -> []
                               | _ -> [ Op (`RankCellShape, [ value ]) ]
                             in
                             frame_goals @ cell_goals)
                           parameters cells)
                    in
                    let actuals =
                      List.map2
                        (fun (argument : Cbpv.value) rank ->
                          match argument.typ with
                          | Array (element, dimensions) ->
                              if rank = 0 then element
                              else
                                Array
                                  ( element,
                                    List.filteri
                                      (fun axis _ -> axis >= List.length dimensions - rank)
                                      dimensions )
                          | typ -> typ)
                        arguments ranks
                    in
                    let callback_domains =
                      callback_domain_goals
                        ~total:
                          (match callback.form with
                          | Variable b -> Core.total_arrow b.typ
                          | _ -> false)
                        ~entry_translate env (assumptions @ context)
                        (substitute env (expression callback))
                        (List.combine actuals contents) result
                    in
                    shape_domains
                    @ List.map (bind_coordinates `Forall indices frame) callback_domains)
            | _ -> unresolved ())
        | Construct (definition, operands) -> (
            match Array_plan.bind definition operands with
            | Overlay (Singleton, x, i, v) -> (
                value_shape_goals env
                  (Option.get (Core.array_element x.typ))
                  v.typ
                  (substitute env (expression v))
                @
                match (x.typ, i.typ) with
                | Array (_, [ _ ]), Scalar _ ->
                    [
                      Op (`Ge, [ substitute env (expression i); N Z.zero ]);
                      Op
                        ( `Lt,
                          [
                            substitute env (expression i);
                            Op (`Size, [ substitute env (expression x) ]);
                          ] );
                    ]
                | _ -> unresolved ())
            | Overlay (Batch, x, indices, replacements) ->
                let rank = List.length (Core.dimensions_of x.typ) in
                let shape =
                  List.mapi
                    (fun axis d ->
                      match d with
                      | Known n -> N n
                      | Symbol (uid, _) -> substitute env (V (uid, Scalar Syntax.Nat))
                      | Dynamic _ ->
                          Op
                            ( `Index,
                              [ Op (`Shape, [ substitute env (expression x) ]); N (Z.of_int axis) ]
                            ))
                    (Core.dimensions_of x.typ)
                in
                let shape_goal =
                  if Core.dimensions_of indices.typ = Core.dimensions_of replacements.typ then []
                  else
                    [
                      Op
                        ( `SameShape,
                          [
                            substitute env (expression indices);
                            substitute env (expression replacements);
                          ] );
                    ]
                in
                let element_goal =
                  if
                    needs_shape_check
                      (Option.get (Core.array_element x.typ))
                      (Option.get (Core.array_element replacements.typ))
                  then unresolved ()
                  else []
                in
                let coordinate_goals =
                  match explicit_elements (normalize (substitute env (expression indices))) with
                  | None -> [ Op (`ScatterCoordinates, [ value ]) ]
                  | Some coordinates ->
                      let bounds =
                        List.concat_map
                          (fun coordinate ->
                            match coordinate_components rank coordinate with
                            | Some xs ->
                                List.concat
                                  (List.map2
                                     (fun x extent ->
                                       [ Op (`Ge, [ x; N Z.zero ]); Op (`Lt, [ x; extent ]) ])
                                     xs shape)
                            | None -> [ Op (`ScatterCoordinate, [ coordinate ]) ])
                          coordinates
                      in
                      let rec distinct = function
                        | [] -> []
                        | a :: rest ->
                            List.map
                              (fun b ->
                                Option.value (coordinate_separation rank a b)
                                  ~default:(Op (`ScatterDistinct, [ a; b ])))
                              rest
                            @ distinct rest
                      in
                      bounds @ distinct coordinates
                in
                shape_goal @ element_goal @ coordinate_goals
            | Filter (mask, x) -> shape_domains mask x
            | Axes _ -> []
            | Spans pieces ->
                let bound x = function
                  | Array_plan.Cut k ->
                      let index = substitute env (expression k) in
                      [
                        Op (`Ge, [ index; N Z.zero ]);
                        Op (`Le, [ index; Op (`Size, [ substitute env (expression x) ]) ]);
                      ]
                  | Start | End -> []
                in
                let element (v : Cbpv.value) = Option.get (Core.array_element v.typ) in
                List.concat_map
                  (fun (piece : Cbpv.value Array_plan.span) ->
                    let x = piece.input in
                    bound x piece.lo @ bound x piece.hi
                    @
                    if needs_shape_check (element (List.hd pieces).input) (element x) then
                      unresolved ()
                    else [])
                  pieces)
        | Primitive (`Tabulate, [ shape; callback ]) -> (
            match substitute env (expression shape) with
            | Op (`Vector, extents) ->
                let indices = fresh_coordinates context value extents in
                let coordinate = coordinate_value indices in
                let assumptions = List.map2 range_condition indices extents in
                List.map
                  (bind_coordinates `Forall indices extents)
                  (callback_domain_goals
                     ~total:
                       (match callback.form with
                       | Variable b -> Core.total_arrow b.typ
                       | _ -> false)
                     ~entry_translate env (assumptions @ context)
                     (substitute env (expression callback))
                     [ (coordinate_type (List.length extents), coordinate) ]
                     (Option.get (Core.array_element t.typ)))
            | _ -> unresolved ())
        | Primitive (`Iota, _) -> []
        | Primitive (((`Foldl | `Foldr | `Scanl) as operation), [ callback; seed; array ]) ->
            let callback_value = substitute env (expression callback) in
            let initial = substitute env (expression seed) in
            let array_value = substitute env (expression array) in
            let step accumulator_value element context =
              let accumulator = (seed.typ, accumulator_value)
              and item = (Option.get (Core.array_element array.typ), element) in
              let arguments =
                if operation = `Foldr then [ item; accumulator ] else [ accumulator; item ]
              in
              ( callback_domain_goals
                  ~total:
                    (match callback.form with Variable b -> Core.total_arrow b.typ | _ -> false)
                  ~entry_translate env context callback_value arguments seed.typ,
                Op (`Apply, callback_value :: List.map snd arguments) )
            in
            let checks =
              match explicit_elements (normalize array_value) with
              | Some values when List.length values <= fold_unroll_limit operation callback_value ->
                  let order = if operation = `Foldr then List.rev values else values in
                  let _, checks =
                    List.fold_left
                      (fun (acc, checks) element ->
                        let goals, acc = step acc element context in
                        (acc, List.rev_append goals checks))
                      (initial, []) order
                  in
                  List.rev checks
              | Some _ | None ->
                  let index = fresh_symbol context value (Scalar Syntax.Nat) in
                  let length = Op (`Size, [ array_value ]) in
                  let acc =
                    if operation = `Foldr then
                      Op
                        ( `Foldr,
                          [
                            callback_value;
                            initial;
                            Op (`Drop, [ Op (`Plus, [ index; N Z.one ]); array_value ]);
                          ] )
                    else Op (`Foldl, [ callback_value; initial; Op (`Take, [ index; array_value ]) ])
                  in
                  let goals, _ =
                    step acc
                      (Op (`Index, [ array_value; index ]))
                      (range_condition index length :: context)
                  in
                  List.map (fun goal -> Op (`Forall, [ index; Op (`Iota, [ length ]); goal ])) goals
            in
            checks
        | Primitive (`CheckedNat, [ x ]) ->
            [ Op (`Ge, [ substitute env (expression x); N Z.zero ]) ]
        | Primitive (`RefRead, _) -> []
        | Primitive (`RefBorrow, [ source; path ]) ->
            let typ = match source.typ with Storage (t, Cell _) -> t | t -> t in
            let source_value = substitute env (expression source) in
            let contents =
              match source.typ with
              | Storage (_, Cell _) -> normalize (Op (`RefRead, [ source_value ]))
              | _ -> source_value
            in
            reference_bounds
              ~dimension:(fun uid -> substitute env (V (uid, Scalar Syntax.Nat)))
              typ contents
              (substitute env (expression path))
        | Primitive ((`Size | `ToInteger), _) -> []
        | Call _ -> [ Op (`Defined, [ value ]) ]
        | Resume _ | Primitive _ | Perform _ -> unresolved ())

and callback_domain_goals ?(total = false) ~entry_translate env context callback arguments
    result_type =
  let callback = callable_value callback in
  let application = Op (`Apply, callback :: List.map snd arguments) in
  let shape expected (actual, value) = value_shape_goals env expected actual (normalize value) in
  match callback with
  | Closure ({ form = Thunk (parameters, body); _ }, Op (`Lambda, closed))
    when List.length closed = List.length parameters + 1 -> (
      let closed_body = List.hd (List.rev closed) in
      match closure_environment (Vcgen.reify IntMap.empty body) closed_body with
      | Some captures ->
          let body_env =
            List.fold_left2
              (fun captures (parameter : binding) (_, argument) ->
                IntMap.add parameter.uid argument captures)
              (IntMap.union (fun _ captured _ -> Some captured) captures env)
              parameters arguments
          in
          List.concat
            (List.map2
               (fun (parameter : binding) (actual, value) ->
                 value_shape_goals body_env parameter.typ actual (normalize value))
               parameters arguments)
          @ computation_domains ~executing:false ~translate:formula ~entry_translate body_env
              context body
          @ value_shape_goals body_env result_type (Cbpv.result_type body)
              (normalize (substitute body_env (Vcgen.reify IntMap.empty body)))
      | None -> [ Op (`Defined, [ application ]) ])
  | _ -> (
      match expression_type callback with
      | Some (Function (parameters, result, _)) ->
          List.concat (List.map2 shape parameters arguments)
          @ (if total then [] else [ Op (`Defined, [ application ]) ])
          @ value_shape_goals env result_type result (normalize application)
      | _ -> [ Op (`Defined, [ application ]) ])

let inline_calls ?only ?normalized ?(allow = fun _ -> false) p ~caller =
  let normalized = lazy (match normalized with Some n -> n | None -> Cbpv.normalize p) in
  let functions = Core.functions p in
  let origins = (Core.syntax p).module_origins in
  let same_module fn =
    Syntax.is_prelude_name fn.source.name
    || List.assoc_opt caller origins = List.assoc_opt fn.source.name origins
  in
  let conjunction = List.fold_right (fun a b -> Op (`And, [ a; b ])) in
  let rec expand path = function
    | Closure (source, body) -> Closure (source, expand path body)
    | Op (`Defined, [ Op (`Call (name, site, types), args) ]) -> call path true name site types args
    | Op (`Call (name, site, types), args) -> call path false name site types args
    | Gather (a, i) -> Gather (expand path a, expand path i)
    | Op (name, args) -> Op (name, List.map (expand path) args)
    | value -> value
  and call path domains (name : Core.function_id) site types args =
    let application = Op (`Call (name, site, types), args) in
    let residual () =
      let call = Op (`Call (name, site, types), List.map (expand path) args) in
      if domains then Op (`Defined, [ call ]) else call
    in
    (* A rechecked specification can assign different slots to library calls. *)
    match List.find_opt (fun fn -> fn.symbol.spelling = name.spelling) functions with
    | Some fn when fn.source.effect_tail <> None || not (Effect_row.has_no_requests fn.row) ->
        if domains then residual () else Unknown site
    | Some fn
      when same_module fn
           && (not (List.mem fn.symbol path))
           && (fn.requires = [] || ((not domains) && allow application))
           && fn.instances = [] && fn.witness = None
           && (not
                 (List.exists
                    (fun (b : binding) ->
                      match b.typ with
                      | Storage (_, Cell (false, _, _)) -> false
                      | Storage _ -> true
                      | _ -> false)
                    fn.parameters))
           && Option.fold ~none:true ~some:(List.mem fn.symbol) only
           && List.length fn.parameters = List.length args
           && List.length types = List.length args + 1 ->
        let actuals = List.tl types in
        let rec infer map expected actual =
          match (expected, actual) with
          | TypeParameter (uid, _), actual ->
              IntMap.update uid (function None -> Some actual | before -> before) map
          | Storage (expected, Cell _), Storage (actual, Cell _) -> infer map expected actual
          | Array (expected, _), Array (actual, _) -> infer map expected actual
          | Product expected, Product actual -> List.fold_left2 infer map expected actual
          | Record (_, expected, _, _), Record (_, actual, _, _)
          | Sum (_, expected, _), Sum (_, actual, _) ->
              List.fold_left2 infer map expected actual
          | _ -> map
        in
        let types =
          List.fold_left2
            (fun map (b : binding) actual -> infer map b.typ actual)
            (infer IntMap.empty fn.result.typ (List.hd types))
            fn.parameters actuals
        in
        let instantiate =
          Core.map_type_parameters (fun uid name ->
              Option.value (IntMap.find_opt uid types) ~default:(TypeParameter (uid, name)))
        in
        let env =
          let values =
            List.map2
              (fun typ value -> if domains && stores_callable typ then value else expand path value)
              actuals args
          in
          List.fold_left2 (fun env b a -> IntMap.add b.uid a env) IntMap.empty fn.parameters values
        in
        let env =
          List.fold_left
            (fun env dimension ->
              match dimension_argument dimension.uid fn.parameters args with
              | Some argument -> IntMap.add dimension.uid argument env
              | None -> env)
            env fn.dimensions
        in
        let result env term =
          substitute env (map_expression_types instantiate (Vcgen.reify IntMap.empty term))
        in
        let shape env expected actual value =
          value_shape_goals env (instantiate expected) (instantiate actual)
            (normalize (expand path value))
        in
        let checks env term =
          if domains then
            computation_domains ~executing:false ~translate:formula ~entry_translate:formula env []
              term
            |> List.map (map_expression_types instantiate)
          else []
        in
        let rec summarize env (statements : Cbpv.statement list) =
          match statements with
          | {
              operation =
                Have _ | HaveBlock _ | Assert { operation = Return { form = Boolean true; _ }; _ };
              _;
            }
            :: rest ->
              summarize env rest
          | [ { operation = Return term; _ } ] ->
              let value = result env term in
              if domains then
                Some
                  (conjunction
                     (checks env term @ shape env fn.result.typ (Cbpv.result_type term) value)
                     (B true))
              else Some value
          | { operation = Bind (b, term); _ } :: rest when not b.mutable_ ->
              let value = result env term in
              let next = summarize (IntMap.add b.uid value env) rest in
              if domains then
                Option.map
                  (conjunction (checks env term @ shape env b.typ (Cbpv.result_type term) value))
                  next
              else next
          | [ { operation = Branch (test, yes, no); _ } ] -> (
              match (summarize env yes, summarize env no) with
              | Some yes, Some no ->
                  Some (conjunction (checks env test) (Op (`If, [ result env test; yes; no ])))
              | _ -> None)
          | _ -> None
        in
        if List.for_all (fun dimension -> IntMap.mem dimension.uid env) fn.dimensions then
          match summarize env (Cbpv.body (Lazy.force normalized) fn.symbol) with
          | Some body when not (contains_unknown body) ->
              let parameter_checks =
                if domains then
                  List.concat
                    (List.map2
                       (fun (b : binding) (actual, value) -> shape env b.typ actual value)
                       fn.parameters (List.combine actuals args))
                else []
              in
              expand (fn.symbol :: path) (conjunction parameter_checks body)
          | _ -> residual ()
        else residual ()
    | _ -> residual ()
  in
  expand []

let unfold_for_proof expand establish context goal =
  match establish context goal with
  | Some _ as proved -> proved
  | None ->
      let unfolded = expand goal in
      let facts =
        List.filter_map
          (fun fact ->
            let next = expand fact in
            if next = fact then None else Some next)
          context
      in
      if unfolded = goal && facts = [] then None
      else
        Option.map
          (fun proof -> Proof_rule.Chain [ Contextual (goal, unfolded); proof ])
          (establish (facts @ context) unfolded)

type established_theorem = {
  declaration : Syntax.theorem;
  formula : expression;
  parameters : binding list;
  dimensions : binding list;
  dependencies : string list;
}

let same_formula a b = alpha_normalize a = alpha_normalize b

let same_unfolded reduce left right =
  let left = reduce left and right = reduce right in
  (not (contains_unknown left || contains_unknown right))
  && same_formula (normalize left) (normalize right)

(* Stable call identity and a proof of its domain are separate. These templates
   are installed only after checking the complete function, without the client
   theorems that will subsequently use them. *)
let observer_instance context (fn : Core.function_decl) call =
  match call with
  | Op (`Call (_, -1, result_type :: types), args)
    when List.length args = List.length fn.parameters && List.length types = List.length args ->
      let substitutions = ref [] in
      let rec match_type expected actual =
        match (expected, actual) with
        | TypeParameter (id, _), actual -> (
            match List.assoc_opt id !substitutions with
            | Some previous -> previous = actual
            | None ->
                substitutions := (id, actual) :: !substitutions;
                true)
        | Array (a, ds), Array (b, es) -> List.length ds = List.length es && match_type a b
        | Function (xs, r, a), Function (ys, s, b) ->
            Effect_row.has_no_requests a && Effect_row.has_no_requests b
            && match_types (r :: xs) (s :: ys)
        | Storage (a, Cell (mut, _, _)), Storage (b, Cell (other, _, _)) when mut = other ->
            match_type a b
        | Storage (a, Owner), Storage (b, Owner) | Storage (a, Interval _), Storage (b, Interval _)
          ->
            match_type a b
        | Product xs, Product ys -> match_types xs ys
        | Record (n, xs, ds, _), Record (m, ys, es, _) ->
            n = m && List.length ds = List.length es && match_types xs ys
        | Sum (n, xs, _), Sum (m, ys, _) -> n = m && match_types xs ys
        | _ -> expected = actual
      and match_types xs ys = List.length xs = List.length ys && List.for_all2 match_type xs ys in
      if
        not
          (match_types
             (fn.result.typ :: List.map (fun (b : binding) -> b.typ) fn.parameters)
             (result_type :: types))
      then None
      else
        let env =
          List.fold_left2
            (fun env (b : binding) arg -> IntMap.add b.uid arg env)
            IntMap.empty fn.parameters args
        in
        let env =
          List.fold_left
            (fun env (b : binding) ->
              match dimension_argument b.uid fn.parameters args with
              | Some value -> IntMap.add b.uid value env
              | None -> env)
            env fn.dimensions
        in
        if not (List.for_all (fun (b : binding) -> IntMap.mem b.uid env) fn.dimensions) then None
        else
          let typ =
            Core.map_type_parameters (fun id name ->
                Option.value (List.assoc_opt id !substitutions) ~default:(TypeParameter (id, name)))
          in
          let translate term =
            contract_expression ~entry:env env (map_expression_types typ (expression term))
          in
          let shapes =
            List.concat
              (List.map2
                 (fun (parameter : binding) (actual, arg) ->
                   value_shape_goals env (typ parameter.typ) actual arg)
                 fn.parameters (List.combine types args))
          in
          let premises =
            shapes
            @ List.concat_map
                (fun condition ->
                  domain_goals ~translate IntMap.empty context condition @ [ translate condition ])
                fn.requires
          in
          let after = IntMap.add fn.result.uid call env in
          let after =
            match fn.witness with
            | None -> after
            | Some witness -> IntMap.add witness.uid (Op (`Size, [ call ])) after
          in
          let facts =
            List.map
              (fun term ->
                contract_expression ~entry:env after (map_expression_types typ (expression term)))
              fn.ensures
          in
          Some (premises, facts)
  | _ -> None

let observation_solver ?(contracts = []) symbols establish context goal =
  let context = List.map (observe symbols) context and goal = observe symbols goal in
  let remaining = ref 32 in
  let contract call =
    match call with
    | Op (`Call (symbol, -1, _), _) ->
        List.find_opt (fun (fn : Core.function_decl) -> fn.symbol = symbol) contracts
    | _ -> None
  in
  let basic context goal =
    match establish context goal with
    | Some _ as proof -> proof
    | None ->
        let reduced =
          List.fold_left
            (fun value -> function
              | Op (`Equal, [ (Op (`Call (_, -1, _), _) as lhs); rhs ])
                when not (contains_unknown rhs || contains_expression lhs rhs) ->
                  rewrite_value lhs rhs value
              | Op (`Equal, [ rhs; (Op (`Call (_, -1, _), _) as lhs) ])
                when not (contains_unknown rhs || contains_expression lhs rhs) ->
                  rewrite_value lhs rhs value
              | _ -> value)
            goal context
        in
        if reduced = goal then None
        else
          Option.map
            (fun proof -> Proof_rule.Chain [ Contextual (goal, reduced); proof ])
            (establish context reduced)
  in
  let rec solve active context goal =
    if List.mem goal active || !remaining <= 0 then basic context goal
    else (
      decr remaining;
      let active = goal :: active in
      let instantiate fn call =
        Option.bind (observer_instance context fn call) (fun (premises, facts) ->
            let proofs =
              List.map (fun premise -> solve active context (observe symbols premise)) premises
            in
            if List.exists Option.is_none proofs then None
            else
              Some
                ( List.map (observe symbols) facts,
                  Proof_rule.Subgoals (Function_contract fn.source.name, List.map Option.get proofs)
                ))
      in
      match goal with
      | Op (`Defined, [ (Op (`Call (symbol, -1, _), _) as call) ]) when not (contains_unknown goal)
        -> (
          match contract call with
          | Some fn -> Option.map snd (instantiate fn call)
          | None when List.mem symbol symbols -> Some Proof_rule.Termination
          | None -> basic context goal)
      | _ -> (
          match basic context goal with
          | Some _ as proof -> proof
          | None -> (
              let logical =
                match goal with
                | Op (`Implies, [ premise; conclusion ]) ->
                    Option.map
                      (fun proof -> Proof_rule.Subgoals (Implication_introduction, [ proof ]))
                      (solve active (premise :: context) conclusion)
                | Op (`And, [ left; right ]) -> (
                    match (solve active context left, solve active context right) with
                    | Some left, Some right ->
                        Some (Proof_rule.Subgoals (Conjunction, [ left; right ]))
                    | _ -> None)
                | Op (`Forall, [ V (id, typ); Op (`Iota, [ length ]); body ]) ->
                    let index = fresh_symbol context goal typ in
                    let body = substitute (IntMap.singleton id index) body in
                    Option.map
                      (fun proof -> Proof_rule.Subgoals (Bounded_forall, [ proof ]))
                      (solve active (range_condition index length :: context) body)
                | _ -> None
              in
              match logical with
              | Some _ -> logical
              | None ->
                  let additions =
                    free_subterms goal @ List.concat_map free_subterms context
                    |> List.sort_uniq compare
                    |> List.filter_map (fun call ->
                           Option.bind (contract call) (fun fn ->
                               if List.mem call active then None else instantiate fn call))
                  in
                  if additions = [] then None
                  else
                    Option.map
                      (fun proof -> Proof_rule.Chain (List.map snd additions @ [ proof ]))
                      (basic (List.concat_map fst additions @ context) goal))))
  in
  solve [] context goal

let rec canonical_match_order = function
  | Closure (source, body) -> Closure (source, canonical_match_order body)
  | Op (`MatchSum, nominal :: subject :: arms) ->
      Op (`MatchSum, nominal :: canonical_match_order subject :: ordered_arms arms)
  | Gather (a, i) -> Gather (canonical_match_order a, canonical_match_order i)
  | Op (name, args) -> Op (name, List.map canonical_match_order args)
  | value -> value

and ordered_arms arms =
  let tag = function Op (`SumArm, tag :: _) -> tag | _ -> assert false in
  List.sort (fun a b -> compare (tag a) (tag b)) (List.map canonical_match_order arms)

let apply_theorem ~reduce ~observed ~establish ~established ~context ~value ~domains ~application
    (r : Syntax.proof_reference) goal =
  match List.find_opt (fun lemma -> lemma.declaration.theorem_name = r.lemma) established with
  | None -> None
  | Some lemma -> (
      let context = if r.arguments = None then existential_context context goal else context in
      let lemma = { lemma with formula = freshen_proof_binders context goal lemma.formula } in
      let rec apply premises formula =
        let formula = observe observed formula and goal = observe observed goal in
        if same_formula formula goal || same_unfolded reduce formula goal then
          if
            List.for_all
              (fun (index, premise) ->
                Smt.with_purpose
                  (Printf.sprintf "theorem %s premise %d" r.lemma (index + 1))
                  (fun () -> Option.is_some (establish context premise)))
              (List.mapi (fun i p -> (i, p)) premises)
          then Some (formula, premises)
          else None
        else
          match normalize formula with
          | Op (`Implies, [ premise; result ]) -> apply (premises @ [ premise ]) result
          | _ -> None
      in
      let finish types env =
        let formula =
          contract_expression ~entry:env env (map_expression_types types lemma.formula)
        in
        Option.map (fun (_, premises) -> (formula, premises, lemma.dependencies)) (apply [] formula)
      in
      match r.arguments with
      | Some _ ->
          let parameters, dimensions, actuals, formula = Option.get application in
          let values = List.map value actuals in
          let env =
            List.fold_left2
              (fun env (parameter : binding) value -> IntMap.add parameter.uid value env)
              IntMap.empty parameters values
          in
          let env =
            List.fold_left
              (fun env (dimension : binding) ->
                match dimension_argument dimension.uid parameters values with
                | Some value -> IntMap.add dimension.uid value env
                | None -> env)
              env dimensions
          in
          let instantiated =
            contract_expression ~entry:env env
              (freshen_proof_binders context goal (expression formula))
          in
          let rec shape_domains expected actual value =
            match (expected, actual) with
            | Array (_, dimensions), Array (_, other)
              when List.length dimensions = List.length other ->
                List.mapi
                  (fun axis dimension ->
                    let expected =
                      match dimension with
                      | Known n -> N n
                      | Symbol (id, _) ->
                          Option.value (IntMap.find_opt id env) ~default:(V (id, Scalar Syntax.Nat))
                      | Dynamic _ -> Op (`Index, [ Op (`Shape, [ value ]); N (Z.of_int axis) ])
                    in
                    Op
                      ( `Equal,
                        [ expected; Op (`Index, [ Op (`Shape, [ value ]); N (Z.of_int axis) ]) ] ))
                  dimensions
            | Product wanted, Product actual when List.length wanted = List.length actual ->
                List.concat
                  (List.mapi
                     (fun index expected ->
                       shape_domains expected (List.nth actual index)
                         (Op (`Projection, [ value; N (Z.of_int index) ])))
                     wanted)
            | Record (_, _, _, wanted), Record (_, _, _, actual) ->
                List.concat
                  (List.mapi
                     (fun index (_, expected) ->
                       shape_domains expected
                         (snd (List.nth actual index))
                         (Op (`Projection, [ value; N (Z.of_int index) ])))
                     wanted)
            | expected, actual when needs_shape_check expected actual -> [ B false ]
            | _ -> []
          in
          let actual_domains =
            List.concat_map domains actuals
            @ List.concat
                (List.map2
                   (fun (parameter : binding) actual ->
                     shape_domains parameter.typ actual.typ (value actual))
                   parameters actuals)
          in
          if List.for_all (fun domain -> Option.is_some (establish context domain)) actual_domains
          then
            Option.map
              (fun (_, premises) -> (instantiated, actual_domains @ premises, lemma.dependencies))
              (apply [] instantiated)
          else None
      | None ->
          let ids = List.map (fun (b : binding) -> b.uid) (lemma.parameters @ lemma.dimensions) in
          let types = ref [] in
          let type_variables = ref [] in
          List.iter
            (fun (b : binding) ->
              ignore
                (Core.map_type_parameters
                   (fun uid name ->
                     type_variables := uid :: !type_variables;
                     TypeParameter (uid, name))
                   b.typ))
            lemma.parameters;
          let type_variables = List.sort_uniq compare !type_variables in
          let rec matching_type expected actual =
            match (expected, actual) with
            | TypeParameter (uid, _), actual when List.mem uid type_variables -> (
                match List.assoc_opt uid !types with
                | Some before -> before = actual
                | None ->
                    types := (uid, actual) :: !types;
                    true)
            | Array (t, ds), Array (u, es) when List.length ds = List.length es -> matching_type t u
            | Product ts, Product us when List.length ts = List.length us ->
                List.for_all2 matching_type ts us
            | Record (n, args, _, _), Record (m, other, _, _)
              when n = m && List.length args = List.length other ->
                List.for_all2 matching_type args other
            | Sum (n, args, _), Sum (m, other, _) when n = m && List.length args = List.length other
              ->
                List.for_all2 matching_type args other
            | Function (ps, r, _), Function (qs, s, _) when List.length ps = List.length qs ->
                List.for_all2 matching_type ps qs && matching_type r s
            | Ranked (rs, t), Ranked (ss, u) when rs = ss -> matching_type t u
            | a, b -> a = b
          in
          let rec matching bound env pattern actual =
            match (pattern, actual) with
            | V (id, _), V (other, _) when List.mem_assoc id bound ->
                if List.assoc id bound = other then Some env else None
            | V (id, _), actual when List.mem id ids -> (
                if
                  List.exists
                    (fun (_, uid) -> IntSet.mem uid (Rewrite.variables IntSet.empty actual))
                    bound
                then None
                else
                  match IntMap.find_opt id env with
                  | Some before when normalize before <> normalize actual -> None
                  | Some _ -> Some env
                  | None -> Some (IntMap.add id actual env))
            | V (id, _), V (other, _) when id = other -> Some env
            | N a, N b when Z.equal a b -> Some env
            | B a, B b when a = b -> Some env
            | ( Op (((`Forall | `Exists) as name), [ V (id, typ); domain; body ]),
                Op (other, [ V (uid, actual_typ); actual_domain; actual_body ]) )
              when name = other && matching_type typ actual_typ ->
                Option.bind (matching bound env domain actual_domain) (fun env ->
                    matching ((id, uid) :: bound) env body actual_body)
            | ( Op (`SumArm, [ tag; V (id, typ); body ]),
                Op (`SumArm, [ other; V (uid, actual_typ); actual_body ]) )
              when tag = other && matching_type typ actual_typ ->
                matching ((id, uid) :: bound) env body actual_body
            | Gather (a, i), Gather (b, j) ->
                Option.bind (matching bound env a b) (fun env -> matching bound env i j)
            | Op (name, args), Op (other, values)
              when name = other && List.length args = List.length values ->
                List.fold_left2
                  (fun env pattern actual ->
                    Option.bind env (fun env -> matching bound env pattern actual))
                  (Some env) args values
            | _ -> None
          in
          let rec attempts guards formula =
            types := [];
            let here =
              Option.bind
                (matching [] IntMap.empty (canonical_match_order formula)
                   (canonical_match_order goal))
                (fun env ->
                  let initial = !types in
                  Rewrite.bind_free ~canonical:alpha_normalize ~parameters:lemma.parameters
                    ~facts:(List.concat_map conjunction_facts context)
                    ~guards env
                  |> List.find_map (fun env ->
                         types := initial;
                         let values =
                           List.map
                             (fun (b : binding) -> IntMap.find_opt b.uid env)
                             lemma.parameters
                         in
                         if List.exists Option.is_none values then None
                         else
                           let values = List.map Option.get values in
                           let typecheck =
                             List.for_all2
                               (fun (b : binding) value ->
                                 match expression_type value with
                                 | Some typ -> matching_type b.typ typ
                                 | None -> type_variables = [])
                               lemma.parameters values
                           in
                           let instantiate =
                             Core.map_type_parameters (fun uid name ->
                                 Option.value (List.assoc_opt uid !types)
                                   ~default:(TypeParameter (uid, name)))
                           in
                           let env =
                             List.fold_left
                               (fun env (b : binding) ->
                                 match dimension_argument b.uid lemma.parameters values with
                                 | Some value -> IntMap.add b.uid value env
                                 | None -> env)
                               env lemma.dimensions
                           in
                           let valid_type expected actual =
                             match (expected, actual, expression_type actual) with
                             | Scalar Syntax.Integer, N _, _ -> true
                             | Scalar Syntax.Nat, N n, _ -> Z.sign n >= 0
                             | Scalar Syntax.I64, N n, _ ->
                                 Z.geq n (Z.of_string "-9223372036854775808")
                                 && Z.leq n (Z.of_string "9223372036854775807")
                             | Scalar Syntax.Bool, B _, _ -> true
                             | expected, _, Some actual when actual = expected -> true
                             | expected, _, Some actual
                               when match actual with
                                    | Array _ | Product _ | Record _ | Sum _ | Function _ | Ranked _
                                      ->
                                        true
                                    | _ -> false ->
                                 let expected =
                                   Core.map_dimensions
                                     (function
                                       | Symbol (id, _) as d -> (
                                           match IntMap.find_opt id env with
                                           | Some (N n) -> Known n
                                           | Some (V (other, _)) -> Symbol (other, "")
                                           | _ -> d)
                                       | d -> d)
                                     expected
                                 in
                                 let erase_names =
                                   Core.map_dimensions (function
                                     | Symbol (id, _) -> Symbol (id, "")
                                     | d -> d)
                                 in
                                 erase_names expected = erase_names actual
                             | _ -> false
                           in
                           if
                             (type_variables = [] || typecheck)
                             && List.length type_variables
                                = List.length lemma.declaration.type_parameters
                             && List.for_all (fun uid -> List.mem_assoc uid !types) type_variables
                             && List.for_all2
                                  (fun (b : binding) actual ->
                                    valid_type (instantiate b.typ) actual)
                                  lemma.parameters values
                             && List.for_all
                                  (fun (b : binding) -> IntMap.mem b.uid env)
                                  lemma.dimensions
                           then finish instantiate env
                           else None))
            in
            match here with
            | Some _ -> here
            | None -> (
                match formula with
                | Op (`Implies, [ premise; conclusion ]) -> attempts (premise :: guards) conclusion
                | _ -> None)
          in
          attempts [] lemma.formula)

(* A waterfall pass uses only solved sequents. Splits and specialized
   hypotheses return to the simplifier. The strong Nat scheme proves
   P(n) assuming P(m) for arbitrary m<n, i.e. ordinary induction on
   Q(k) = forall m in iota(k). P(m). Changing arguments are generalized
   together with every hypothesis that mentions them. *)
let waterfall ~establish ~unfold ~eligible ~parameters ~suggest context goal =
  let ( let* ) = Option.bind in
  let nat = Scalar Syntax.Nat in
  let zero = N Z.zero in
  let subgoals = ref 64 in
  let solve facts goal =
    if !subgoals = 0 then None
    else (
      decr subgoals;
      establish facts goal)
  in
  let available =
    List.fold_left
      (fun ids (p : binding) -> if p.typ = nat && eligible p then IntSet.add p.uid ids else ids)
      IntSet.empty parameters
  in
  let rec try_scheme available facts goal (scheme : Rewrite.scheme) =
    (* A heuristic supplies only a call site and a suggested axis.
       Reconstruct the equation from the checked definition here. *)
    let* symbol, parameters =
      match scheme.application with
      | Op (`Call (symbol, -1, _ :: types), args)
        when List.mem scheme.application (free_subterms goal)
             && List.length types = List.length args
             && List.for_all (( = ) nat) types ->
          Option.map
            (fun params -> (symbol, params))
            (Rewrite.collect
               (function
                 | V (uid, t) when t = nat && IntSet.mem uid available -> Some uid | _ -> None)
               args)
      | _ -> None
    in
    let symbols = IntSet.of_list parameters in
    let unfolding = unfold scheme.application in
    if
      IntSet.cardinal symbols <> List.length parameters
      || (not (IntSet.mem scheme.measure symbols))
      || unfolding = scheme.application
      || (not (Rewrite.first_order unfolding))
      || not (IntSet.subset (Rewrite.variables IntSet.empty unfolding) symbols)
    then None
    else
      let measure = V (scheme.measure, nat) in
      let remaining = IntSet.diff available symbols in
      let changing t = not (IntSet.disjoint symbols (Rewrite.variables IntSet.empty t)) in
      let guards = List.filter changing facts in
      let predicate =
        List.fold_right (fun fact result -> Op (`Implies, [ fact; result ])) guards goal
      in
      let rec scalar = function
        | N n -> Z.sign n >= 0
        | V (_, Scalar Syntax.Nat) -> true
        | Op ((`Plus | `Minus | `Times), [ a; b ]) -> scalar a && scalar b
        | _ -> false
      in
      let rec branch path body =
        match body with
        | Op (`If, [ condition; yes; no ]) when !subgoals > 0 ->
            let* yes = branch (condition :: path) yes in
            let* no = branch (Op (`Not, [ condition ]) :: path) no in
            Some (Proof_rule.Split { goal; condition; yes; no })
        | body ->
            let facts = path @ facts in
            let recursive =
              List.filter_map
                (function
                  | Op (`Call (callee, -1, _), args) when callee = symbol -> Some args | _ -> None)
                (free_subterms body)
              |> List.sort_uniq compare
            in
            let instance args =
              if List.length args <> List.length parameters || not (List.for_all scalar args) then
                None
              else
                let env =
                  List.fold_left2
                    (fun env id arg -> IntMap.add id arg env)
                    IntMap.empty parameters args
                in
                let specialize t = normalize (substitute env t) in
                let smaller = specialize measure in
                let conditions =
                  Op (`Lt, [ smaller; measure ])
                  :: List.map (fun arg -> Op (`Ge, [ arg; zero ])) args
                  @ List.map specialize guards
                in
                let* premises =
                  Rewrite.collect
                    (fun claim -> Option.map (fun proof -> (claim, proof)) (solve facts claim))
                    conditions
                in
                let conclusion = specialize goal in
                Some (conclusion, Proof_rule.Instance { arguments = args; conclusion; premises })
            in
            let* instances = Rewrite.collect instance recursive in
            let ih, proofs = List.split instances in
            let reduced = normalize (rewrite_value scheme.application body goal) in
            let* result = search remaining (ih @ facts) reduced in
            Some (Proof_rule.Chain ((Proof_rule.Contextual (goal, reduced) :: proofs) @ [ result ]))
      in
      let* proof = branch [] unfolding in
      Some
        (Proof_rule.Scheme
           {
             definition = Some symbol.spelling;
             measure;
             predicate;
             generalized =
               List.filter_map
                 (fun id -> if id = scheme.measure then None else Some (V (id, nat)))
                 parameters;
             proof;
           })
  and natural available facts goal name =
    let parameter = List.find (fun (p : binding) -> p.name = name) parameters in
    let id = parameter.uid in
    let remaining = IntSet.remove id available in
    let index = fresh_symbol facts goal nat in
    let at argument = substitute (IntMap.singleton id argument) in
    let predicate =
      List.fold_right
        (fun fact rest ->
          if IntSet.mem id (Rewrite.variables IntSet.empty fact) then Op (`Implies, [ fact; rest ])
          else rest)
        facts goal
    in
    let branch argument extra =
      let specialize = at argument in
      let claim = specialize goal in
      let* proof = search remaining (extra @ List.map specialize facts) claim in
      Some (Proof_rule.Chain [ Contextual (goal, claim); proof ])
    in
    let* base = branch zero [] in
    let* step = branch (Op (`Plus, [ index; N Z.one ])) [ at index predicate ] in
    Some
      (Proof_rule.Scheme
         {
           definition = None;
           measure = V (id, nat);
           predicate;
           generalized = [];
           proof = Subgoals (Natural_induction, [ base; step ]);
         })
  and search ?(force = false) available facts goal =
    if !subgoals = 0 then None
    else
      match if force then None else solve facts goal with
      | Some _ as answer -> answer
      | None -> (
          match goal with
          | Op (`Implies, [ a; b ]) ->
              Option.map
                (fun p -> Proof_rule.Subgoals (Implication_introduction, [ p ]))
                (search available (a :: facts) b)
          | Op (`And, [ a; b ]) ->
              let* left = search available facts a in
              let* right = search available facts b in
              Some (Proof_rule.Subgoals (Conjunction, [ left; right ]))
          | _ when Rewrite.first_order goal && not (IntSet.is_empty available) -> (
              let facts = Rewrite.relevant goal facts in
              (* A case split can expose different recursive definitions in
                 each arm. The inner simplifier alone cannot start induction. *)
              let split () =
                let* condition =
                  List.find_map
                    (function Op (`If, [ condition; _; _ ]) -> Some condition | _ -> None)
                    (free_subterms goal)
                in
                let arm truth =
                  let fact = if truth then condition else Op (`Not, [ condition ]) in
                  let reduced = normalize (rewrite_value condition (B truth) goal) in
                  let* proof = search available (fact :: facts) reduced in
                  Some (Proof_rule.Chain [ Contextual (goal, reduced); proof ])
                in
                let* yes = arm true in
                let* no = arm false in
                Some (Proof_rule.Split { condition; goal; yes; no })
              in
              match split () with
              | Some _ as answer -> answer
              | None -> (
                  let schemes = Rewrite.schemes ~available ~unfold ~terms:free_subterms [ goal ] in
                  let variable = fresh_symbol facts goal nat in
                  let generalize (term, strengthened) =
                    let id = match variable with V (id, _) -> id | _ -> assert false in
                    if not (same_formula (substitute (IntMap.singleton id term) strengthened) goal)
                    then None
                    else
                      let* proof = search (IntSet.add id available) facts strengthened in
                      Some (Proof_rule.Generalization { variable; term; strengthened; proof })
                  in
                  match List.find_map (try_scheme available facts goal) schemes with
                  | Some _ as solved -> solved
                  | None -> (
                      match
                        List.find_map generalize
                          (Rewrite.generalizations ~terms:free_subterms ~unfold
                             ~replace:rewrite_value ~variable goal)
                      with
                      | Some _ as answer -> answer
                      | None ->
                          let eligible (p : binding) = IntSet.mem p.uid available in
                          Rewrite.induction_candidates ~normalize ~eligible parameters [ goal ]
                          |> List.find_map (natural available facts goal))))
          | _ -> None)
  in
  search ~force:suggest available context goal

let structured_goals ~unfold ~reduce ~observed ~establish ~(syntax : Syntax.program) ~established
    ~subject ~span ~typed ~witness ~application ~parameters ~dimensions ~bindings ~generalized
    ~reserved ~translate ~entry_translate ~initial_context ~proposition commands =
  let conclusions = ref []
  and context = ref initial_context
  and pending = ref (translate proposition) in
  let general = ref [] and hypotheses = ref [] in
  let proof_env = ref IntMap.empty in
  let value term = substitute !proof_env (translate term) in
  let entry_value term = substitute !proof_env (entry_translate term) in
  let matches left right = same_formula left right || same_unfolded reduce left right in
  let domains term =
    domain_goals ~translate:value ~entry_translate:entry_value IntMap.empty !context term
  in
  let last_timeout = ref (Smt.timeout_count ()) in
  let add ?(condition = proposition) ?(domain = false) label assumptions formula solved dependencies
      =
    let timed_out = Smt.timeout_count () > !last_timeout in
    last_timeout := Smt.timeout_count ();
    let origin = obligation ~domain (Proof_step label) condition in
    let vc = Vcgen.sequent ~origin subject label assumptions formula in
    let evidence = make_evidence ~timed_out vc solved in
    let evidence =
      { evidence with dependencies = List.sort_uniq compare (dependencies @ evidence.dependencies) }
    in
    conclusions := evidence :: !conclusions;
    proved evidence
  in
  let domain label claim =
    List.map
      (fun goal ->
        add ~condition:claim ~domain:true label !context goal
          (Smt.with_purpose label (fun () -> establish !context goal))
          [])
      (domains claim)
    |> List.for_all Fun.id
  in
  ignore (domain "theorem expression domain" proposition);
  let instantiate (r : Syntax.proof_reference) goal =
    let application = application r in
    apply_theorem ~reduce ~observed ~establish ~established ~context:!context ~value ~domains
      ~application r goal
  in
  let eligible (p : binding) =
    let dependent (other : binding) =
      let found = ref false in
      ignore
        (Core.map_dimensions
           (fun d ->
             (match d with Symbol (id, _) when id = p.uid -> found := true | _ -> ());
             d)
           other.typ);
      !found
    in
    generalized p && (not (IntMap.mem p.uid !proof_env)) && not (List.exists dependent bindings)
  in
  let automatic ?(suggest = false) goal =
    waterfall ~establish ~unfold ~eligible ~parameters ~suggest
      (List.map (observe observed) !context)
      (observe observed goal)
  in
  let instance args goal =
    match !hypotheses with
    | (params, premise_count, hypothesis) :: _
      when List.length params = List.length args && params <> [] ->
        let arguments = List.map2 (fun (p : binding) source -> witness source p.typ) params args in
        let checks =
          List.map2
            (fun (p : binding) (actual : term) ->
              let compatible =
                match (p.typ, actual.typ) with
                | Array (Scalar Syntax.Nat, [ Dynamic _ ]), Array (Scalar Syntax.Nat, [ _ ]) -> true
                | Scalar s, Scalar t -> s = t
                | _ -> false
              in
              compatible && domain "induction argument domain" actual)
            params arguments
        in
        if not (List.for_all Fun.id checks) then None
        else
          let subst =
            List.fold_left2
              (fun env (p : binding) actual -> IntMap.add p.uid (value actual) env)
              IntMap.empty params arguments
          in
          let hypothesis =
            freshen_proof_binders (List.map value arguments @ !context) goal hypothesis
          in
          let rec discharge count proofs formula =
            match (count, formula) with
            | 0, _ when same_formula formula goal ->
                Some
                  (Proof_rule.Instance
                     {
                       arguments = List.map value arguments;
                       conclusion = goal;
                       premises = List.rev proofs;
                     })
            | n, Op (`Implies, [ guard; rest ]) when n > 0 ->
                Option.bind (automatic guard) (fun proof ->
                    discharge (n - 1) ((guard, proof) :: proofs) rest)
            | _ -> None
          in
          discharge premise_count [] (substitute subst hypothesis)
    | _ -> None
  in
  let prove (r : Syntax.proof_reference) label claim =
    let domains = domain (label ^ " expression domain") claim in
    let goal = value claim in
    let user = List.exists (fun (t : Syntax.theorem) -> t.theorem_name = r.lemma) syntax.theorems in
    let assumptions, solved, dependencies =
      if user then
        match instantiate r goal with
        | Some (formula, premises, dependencies) ->
            ( (formula :: premises) @ !context,
              Some (Proof_rule.Theorem r.lemma),
              ("theorem:" ^ r.lemma) :: dependencies )
        | None -> (!context, None, [])
      else
        ( !context,
          (match Proof_rule.builtin r.lemma with
          | Some Hypothesis when Option.is_some r.arguments ->
              instance (Option.get r.arguments) goal
          | Some Hypothesis -> (
              let hypotheses =
                List.filter_map
                  (function
                    | Op (`InductionHypothesis, [ hypothesis ]) -> Some hypothesis | _ -> None)
                  !context
              in
              match hypotheses with
              | [] -> None
              | _ when List.exists (fun h -> same_formula h goal) hypotheses ->
                  Some Proof_rule.Induction_hypothesis
              | _ -> Smt.with_purpose label (fun () -> establish !context goal))
          | Some Automatic ->
              Smt.with_purpose label (fun () ->
                  if r.lemma = "auto" then automatic goal else establish !context goal)
          | None -> None),
          [] )
    in
    let proved = add ~condition:claim label assumptions goal solved dependencies in
    domains && proved
  in
  let rec run commands =
    List.iter
      (function
        | Syntax.Assume claim -> (
            let claim = typed claim in
            match normalize !pending with
            | Op (`Implies, [ antecedent; consequent ]) when same_formula (value claim) antecedent
              ->
                let valid = domain "assumption expression domain" claim in
                ignore
                  (add "assume implication premise" !context
                     (Op (`Equal, [ value claim; antecedent ]))
                     (Some Proof_rule.Implication_introduction) []);
                if valid then (
                  context := value claim :: !context;
                  pending := consequent)
            | _ ->
                ignore
                  (add "assume needs the current implication premise" !context (B false) None []))
        | Syntax.Have (claim, r) ->
            let claim = typed claim in
            if prove r ("have by " ^ r.lemma) claim then (
              context := value claim :: !context;
              if List.exists (fun (t : Syntax.theorem) -> t.theorem_name = r.lemma) syntax.theorems
              then context := Op (`Theorem r.lemma, []) :: !context)
        | Syntax.Subproof (claim, body) ->
            let claim = typed claim in
            let before = !context and goal = !pending and env = !proof_env in
            let count = List.length !conclusions in
            let defined = domain "subproof expression domain" claim in
            pending := value claim;
            run body;
            let closed = normalize !pending = B true in
            ignore
              (add "subproof closes its goal" !context (B closed)
                 (if closed then Some Proof_rule.Scoped_completion else None)
                 []);
            let valid =
              defined && closed
              && List.for_all proved
                   (List.filteri
                      (fun index _ -> index < List.length !conclusions - count)
                      !conclusions)
            in
            context := if valid then value claim :: before else before;
            pending := goal;
            proof_env := env
        | Syntax.Show (claim, r) ->
            let claim = typed claim in
            let matches = matches (value claim) !pending in
            ignore
              (add "show matches the current goal" !context (B matches)
                 (if matches then Some Proof_rule.Goal_identity else None)
                 []);
            if prove r ("show by " ^ r.lemma) claim && matches then pending := B true
        | Syntax.Calc (first, steps) ->
            let previous = ref first in
            let relations = List.map (fun (step : Syntax.proof_step) -> step.relation) steps in
            let homogeneous =
              match relations with [] -> false | first :: rest -> List.for_all (( = ) first) rest
            in
            let valid =
              List.map
                (fun (step : Syntax.proof_step) ->
                  let claim =
                    typed
                      (Syntax.expr step.span (Syntax.Binary (step.relation, !previous, step.term)))
                  in
                  previous := step.term;
                  prove step.reference ("calc by " ^ step.reference.lemma) claim)
                steps
            in
            let endpoint =
              match relations with
              | relation :: _ ->
                  value (typed (Syntax.expr span (Syntax.Binary (relation, first, !previous))))
              | [] -> B false
            in
            let matches = homogeneous && matches endpoint !pending in
            ignore
              (add "calc endpoints match the theorem" !context (B matches)
                 (if matches then Some Proof_rule.Chain_endpoints else None)
                 []);
            if matches && List.for_all Fun.id valid then pending := B true
        | Syntax.Cases (condition, yes, no) ->
            let condition = typed condition in
            let defined = domain "case condition domain" condition in
            let before = !context and goal = !pending and env = !proof_env in
            let branch assumption commands =
              context := assumption :: before;
              pending := goal;
              proof_env := env;
              run commands;
              let closed = normalize !pending = B true in
              ignore
                (add "case branch closes the goal" !context (B closed)
                   (if closed then Some Proof_rule.Case_elimination else None)
                   []);
              closed
            in
            let yes = branch (value condition) yes in
            context := before;
            pending := goal;
            proof_env := env;
            let no = branch (Op (`Not, [ value condition ])) no in
            context := before;
            proof_env := env;
            pending := if defined && yes && no then B true else goal
        | Syntax.Witness source -> (
            match normalize !pending with
            | Op (`Exists, [ V (id, typ); range; body ]) ->
                let term = witness source typ in
                let defined = domain "witness expression domain" term in
                let witness = value term in
                let member =
                  match normalize range with
                  | Op (`Iota, [ length ]) -> range_condition witness length
                  | Op (`Vector, items) ->
                      List.fold_right
                        (fun item rest -> Op (`Or, [ Op (`Equal, [ witness; item ]); rest ]))
                        items (B false)
                  | range ->
                      let index = fresh_symbol (reserved @ !context) !pending (Scalar Syntax.Nat) in
                      Op
                        ( `Exists,
                          [
                            index;
                            Op (`Iota, [ Op (`Size, [ range ]) ]);
                            Op (`Equal, [ Op (`Index, [ range; index ]); witness ]);
                          ] )
                in
                let valid =
                  add "existential witness membership" !context member (establish !context member)
                    []
                in
                if defined && valid then pending := substitute (IntMap.singleton id witness) body
            | _ -> ignore (add "witness needs an existential goal" !context (B false) None []))
        | Syntax.Generalize (names, (Syntax.Induct ([ name ], body, _) as command), at) ->
            let chosen =
              List.map
                (fun n ->
                  match List.find_opt (fun (b : binding) -> b.name = n) parameters with
                  | Some b
                    when eligible b
                         &&
                         match b.typ with
                         | Scalar _ | Array (Scalar Syntax.Nat, [ Dynamic _ ]) -> true
                         | _ -> false ->
                      b
                  | _ ->
                      Diagnostic.error at
                        "generalization needs an independent scalar or Bytes parameter")
                names
            in
            if
              List.mem name names
              || List.length names <> List.length (List.sort_uniq compare names)
              || (not
                    (List.exists
                       (fun (p : binding) -> p.name = name && p.typ = Scalar Syntax.Nat)
                       parameters))
              || match body with Syntax.Branches (Vector_family, _, _) -> true | _ -> false
            then Diagnostic.error at "expected a distinct Nat induction parameter";
            let old = !general in
            general := chosen;
            run [ command ];
            general := old
        | Syntax.Generalize (_, _, at) ->
            Diagnostic.error at "generalization requires Nat induction"
        | Syntax.SuggestInduction _ -> (
            match automatic ~suggest:true !pending with
            | Some ((Proof_rule.Scheme _ | Generalization _ | Subgoals _ | Split _) as proof) ->
                ignore (add "automatic induction" !context !pending (Some proof) []);
                pending := B true
            | _ ->
                let candidates =
                  Rewrite.induction_candidates ~normalize ~eligible parameters (!pending :: !context)
                in
                let previous = !conclusions and goal = !pending in
                let rec attempt = function
                  | [] -> ignore (add "no applicable induction" !context goal None [])
                  | name :: rest ->
                      conclusions := previous;
                      pending := goal;
                      induct [ name ] Syntax.Automatic;
                      (* The ordinary induction checker restores the context
                     and substitution even when a branch stays open. *)
                      if !pending <> B true && rest <> [] then attempt rest
                in
                attempt candidates)
        | Syntax.Induct (names, body, _) -> induct names body)
      commands
  and induct names body =
    let parameter name = List.find (fun (b : binding) -> b.name = name) parameters in
    let is_nat name = (parameter name).typ = Scalar Syntax.Nat in
    match Syntax.induction_kind ~is_nat names body with
    | Natural ->
        let name = List.hd names in
        let parameter = parameter name in
        if not (eligible parameter) then
          ignore
            (add "induction needs a generalized Nat parameter and independent parameter types"
               !context (B false) None [])
        else
          let index =
            fresh_symbol
              (reserved @ List.map snd (IntMap.bindings !proof_env) @ !context)
              !pending (Scalar Syntax.Nat)
          in
          induction ~name ~rule:Proof_rule.Natural_induction ~variables:[ parameter.uid ]
            ~base:(IntMap.singleton parameter.uid (N Z.zero))
            ~predecessor:(IntMap.singleton parameter.uid index)
            ~step:(IntMap.singleton parameter.uid (Op (`Plus, [ index; N Z.one ])))
            ~step_facts:[] ~base_label:"zero" ~step_label:"successor" body
    | Vector_family ->
        let subjects = List.map parameter names in
        let families =
          List.map
            (fun (parameter : binding) ->
              match parameter.typ with
              | Array (element, [ length ]) -> (parameter, element, length)
              | _ -> assert false)
            subjects
        in
        let family_dimensions =
          List.filter_map
            (fun (_, _, length) ->
              match length with
              | Symbol (uid, _) -> List.find_opt (fun (b : binding) -> b.uid = uid) dimensions
              | _ -> None)
            families
          |> List.sort_uniq (fun (a : binding) b -> compare a.uid b.uid)
        in
        let variables = List.map (fun (b : binding) -> b.uid) (subjects @ family_dimensions) in
        let dependent_type typ =
          let found = ref false in
          ignore
            (Core.map_dimensions
               (function
                 | Symbol (uid, _) as d ->
                     if List.mem uid variables then found := true;
                     d
                 | d -> d)
               typ);
          !found
        in
        let valid =
          List.for_all
            (fun (parameter, element, length) ->
              generalized parameter
              && (not (IntMap.mem parameter.uid !proof_env))
              && (match length with
                 | Dynamic _ -> true
                 | Symbol (uid, _) ->
                     List.exists (fun (b : binding) -> b.uid = uid) family_dimensions
                 | Known _ -> false)
              && not (dependent_type element))
            families
          && List.for_all
               (fun (b : binding) -> generalized b && not (IntMap.mem b.uid !proof_env))
               family_dimensions
          && not
               (List.exists
                  (fun (b : binding) -> (not (List.mem b.uid variables)) && dependent_type b.typ)
                  bindings)
        in
        if not valid then
          ignore
            (add "array induction needs generalized vector families and independent binding types"
               !context (B false) None [])
        else
          let sizes =
            List.map
              (fun (parameter : binding) ->
                normalize (Op (`Size, [ V (parameter.uid, parameter.typ) ])))
              subjects
          in
          let synchronized =
            match sizes with
            | [] -> assert false
            | size :: rest ->
                List.map
                  (fun other ->
                    let goal = Op (`Equal, [ size; other ]) in
                    add "synchronized vector lengths" !context goal (establish !context goal) [])
                  rest
                |> List.for_all Fun.id
          in
          if synchronized then
            let reserved = reserved @ List.map snd (IntMap.bindings !proof_env) @ !context in
            let length = fresh_symbol reserved !pending (Scalar Syntax.Nat) in
            let length_id = match length with V (id, _) -> id | _ -> assert false in
            let _, vectors =
              List.fold_left
                (fun (reserved, values) (parameter, element, _) ->
                  let prefix =
                    fresh_symbol reserved !pending
                      (Array (element, [ Symbol (length_id, "$prefix") ]))
                  in
                  let last = fresh_symbol (prefix :: reserved) !pending element in
                  (last :: prefix :: reserved, (parameter, prefix, last) :: values))
                (length :: reserved, [])
                families
            in
            let mapping length select =
              let env =
                List.fold_left
                  (fun env (b : binding) -> IntMap.add b.uid length env)
                  IntMap.empty family_dimensions
              in
              List.fold_left
                (fun env (parameter, prefix, last) ->
                  IntMap.add parameter.uid (select prefix last) env)
                env vectors
            in
            let dimension_fact = Op (`Dimension, [ length ]) in
            induction ~name:(String.concat ", " names) ~rule:Proof_rule.Array_induction ~variables
              ~base:(mapping (N Z.zero) (fun _ _ -> Op (`Vector, [])))
              ~predecessor:(mapping length (fun prefix _ -> prefix))
              ~step:
                (mapping
                   (Op (`Plus, [ length; N Z.one ]))
                   (fun prefix last -> Op (`Concat, [ prefix; Op (`Vector, [ last ]) ])))
              ~step_facts:[ dimension_fact ] ~base_label:"empty" ~step_label:"append" body
  and induction ~name ~rule ~variables ~base ~predecessor ~step ~step_facts ~base_label ~step_label
      body =
    let params = !general in
    general := [];
    let variables = variables @ List.map (fun (p : binding) -> p.uid) params in
    let rec contains_variables = function
      | Closure (_, body) -> contains_variables body
      | V (id, _) -> List.mem id variables
      | Gather (a, i) -> List.exists contains_variables [ a; i ]
      | Op (_, args) -> List.exists contains_variables args
      | _ -> false
    in
    let before = !context and goal = !pending and env = !proof_env in
    let premises =
      List.filter
        (fun fact ->
          contains_variables fact
          && match fact with Op ((`InductionHypothesis | `Dimension), _) -> false | _ -> true)
        before
    in
    let predicate =
      List.fold_right (fun premise body -> Op (`Implies, [ premise; body ])) premises goal
    in
    let base_commands, step_commands =
      match body with
      | Syntax.Automatic -> (None, None)
      | Branches (_, base, step) -> (Some base, Some step)
    in
    let branch replacement assumptions commands label =
      proof_env := IntMap.union (fun _ replacement _ -> Some replacement) replacement env;
      context := assumptions @ List.map (substitute replacement) before;
      pending := substitute replacement goal;
      let excluded () =
        Smt.with_purpose (label ^ " feasibility") (fun () -> establish !context (B false))
        |> Option.map (fun proof -> Proof_rule.Subgoals (Inconsistent_premises, [ proof ]))
      in
      match commands with
      | None ->
          let solved = Smt.with_purpose label (fun () -> automatic !pending) in
          let proof = match solved with Some _ -> solved | None -> excluded () in
          add (label ^ " by auto") !context !pending proof []
      | Some commands ->
          (match excluded () with
          | Some reason ->
              ignore
                (add "induction branch excluded by premises" !context (B false) (Some reason) []);
              pending := B true
          | None -> run commands);
          let closed = normalize !pending = B true in
          ignore (add label !context (B closed) (if closed then Some rule else None) []);
          closed
    in
    (* A nested base case has no predecessor of its own. Outer
       specializations remain visible as ordinary guarded facts. *)
    let previous = !hypotheses in
    hypotheses := [];
    let base_closed = branch base [] base_commands ("induction " ^ base_label ^ " case") in
    context := before;
    pending := goal;
    proof_env := env;
    let hypothesis = substitute predecessor predicate in
    hypotheses := (params, List.length premises, hypothesis) :: previous;
    let step_closed =
      branch step
        (hypothesis :: Op (`InductionHypothesis, [ hypothesis ]) :: step_facts)
        step_commands
        ("induction " ^ step_label ^ " case")
    in
    hypotheses := previous;
    general := params;
    context := before;
    proof_env := env;
    let label =
      if params = [] then name
      else
        name ^ " generalizing " ^ String.concat ", " (List.map (fun (p : binding) -> p.name) params)
    in
    let valid =
      add ("induction on " ^ label)
        (List.filter (fun fact -> not (contains_variables fact)) before)
        predicate
        (if base_closed && step_closed then Some rule else None)
        []
    in
    pending := if valid then B true else goal
  in
  run commands;
  ignore
    (add "proof closes the theorem" !context
       (B (normalize !pending = B true))
       (if normalize !pending = B true then Some Proof_rule.Structured_completion else None)
       []);
  List.rev !conclusions

let compile_rule (t : Syntax.theorem) parameters dimensions dependencies formula =
  match Rewrite.compile ~name:t.theorem_name ~parameters ~dimensions ~dependencies formula with
  | Some entry -> entry
  | None ->
      Diagnostic.error t.span
        "rewrite theorem needs a first-order equality or iff with parameters bound by a quantified \
         premise or its left application"

let theorem_goals p ~contracts ~observed ~establish ~established (theorem : Syntax.theorem) =
  let syntax = Core.syntax p in
  let typed =
    Elaborate.theorem_formula ~context:syntax ~records:syntax.records ~sums:syntax.sums
      ~theorems:syntax.theorems syntax.functions theorem
  in
  let proposition = typed theorem.proposition in
  let environment, _ =
    Elaborate.theorem_environment ~context:syntax ~records:syntax.records ~sums:syntax.sums
      ~theorems:syntax.theorems syntax.functions theorem theorem.proposition
  in
  let reduce value = inline_calls environment ~caller:theorem.theorem_name value in
  let rewrite_formula (owner : Core.function_decl) proposition =
    let original = observe observed (expression proposition) in
    if theorem.rewrite then
      match
        Rewrite.compile ~name:theorem.theorem_name ~parameters:owner.parameters
          ~dimensions:owner.dimensions ~dependencies:[] original
      with
      | Some _ -> original
      | None -> normalize (reduce original)
    else original
  in
  let owner =
    List.find
      (fun fn ->
        List.exists
          (fun statement ->
            match statement.operation with Return term -> term.id = proposition.id | _ -> false)
          fn.body)
      (Core.functions environment)
  in
  (if theorem.rewrite then
     let _, rule =
       compile_rule theorem owner.parameters owner.dimensions [] (rewrite_formula owner proposition)
     in
     (* Rewriting must not manufacture a totality assumption when matching
       an ordinary function variable. Only an already checked total parameter
       of the same call can supply the evidence. *)
     List.iter
       (fun (b : binding) ->
         if Core.total_arrow b.typ then
           match rule.lhs with
           | Op (`Call (symbol, -1, _), args)
             when List.exists2
                    (fun (formal : binding) arg ->
                      Core.total_arrow formal.typ && arg = V (b.uid, b.typ))
                    (Core.function_by_id p symbol).parameters args ->
               ()
           | _ ->
               Diagnostic.error theorem.span
                 "a total callback must match a total parameter in the rewrite head")
       owner.parameters);
  let dimension_facts =
    List.map (fun (b : binding) -> Op (`Dimension, [ V (b.uid, b.typ) ])) owner.dimensions
    @ (if has_rank (expression proposition) then [ Op (`RankLiftingRules, []) ] else [])
    @ (if has_axis_permutation (expression proposition) then [ Op (`AxisPermutationRules, []) ]
       else [])
    @ (if has_reshape (expression proposition) then [ Op (`ReshapeRules, []) ] else [])
    @ if has_callback (expression proposition) then [ Op (`CallbackRules, []) ] else []
  in
  let translate term = observe observed (expression term) in
  let establish context goal =
    match observation_solver ~contracts observed establish context goal with
    | Some _ as proof -> proof
    | None ->
        let allow call =
          Option.is_some
            (observation_solver ~contracts observed establish context
               (Op (`Defined, [ observe observed call ])))
        in
        let expand = inline_calls ~allow environment ~caller:theorem.theorem_name in
        observation_solver ~contracts observed establish
          (context @ List.map expand context)
          (expand goal)
  in
  let witness (source : Syntax.expr) typ =
    snd
      (Elaborate.theorem_environment ~context:syntax ~records:syntax.records ~sums:syntax.sums
         ~theorems:syntax.theorems
         ~result_type:(Core.source_type source.Syntax.span typ)
         syntax.functions theorem source)
  in
  let application (r : Syntax.proof_reference) =
    Option.map
      (fun arguments ->
        Elaborate.theorem_application ~context:syntax ~records:syntax.records ~sums:syntax.sums
          ~theorems:syntax.theorems syntax.functions theorem r.lemma arguments)
      r.arguments
  in
  let assumed = List.mem theorem.theorem_name syntax.externals in
  let goals =
    if assumed then []
    else
      let unfold call =
        match call with
        | Op (`Call (symbol, -1, _), _)
          when List.mem symbol observed && (Core.function_by_id p symbol).requires = [] ->
            inline_calls ~only:[ symbol ] p ~caller:theorem.theorem_name call |> observe observed
        | _ -> call
      in
      structured_goals ~unfold ~reduce ~observed ~establish ~syntax ~established
        ~subject:theorem.theorem_name ~span:theorem.span ~typed ~witness ~application
        ~parameters:owner.parameters ~dimensions:owner.dimensions ~bindings:owner.parameters
        ~generalized:(fun _ -> true)
        ~reserved:[] ~translate ~entry_translate:translate ~initial_context:dimension_facts
        ~proposition theorem.proof
  in
  let exported =
    if List.for_all proved goals then
      let checked, formula =
        Elaborate.theorem_environment ~context:syntax ~records:syntax.records ~sums:syntax.sums
          ~theorems:syntax.theorems syntax.functions theorem theorem.proposition
      in
      let owner =
        List.find
          (fun fn ->
            List.exists
              (fun statement ->
                match statement.operation with Return term -> term.id = formula.id | _ -> false)
              fn.body)
          (Core.functions checked)
      in
      Some
        {
          declaration = theorem;
          formula = rewrite_formula owner formula;
          parameters = owner.parameters;
          dimensions = owner.dimensions;
          dependencies =
            (if assumed then [ "assume:" ^ theorem.theorem_name ]
             else
               List.sort_uniq compare (List.concat_map (fun (e : evidence) -> e.dependencies) goals));
        }
    else None
  in
  (goals, exported)

let visible_rule (syntax : Syntax.program) subject (lemma : Syntax.theorem) =
  let owner = List.assoc_opt subject syntax.module_origins in
  lemma.rewrite
  && (List.assoc_opt lemma.theorem_name syntax.module_origins = owner
     || lemma.public_
        &&
        match Option.bind owner (fun file -> List.assoc_opt file syntax.module_rules) with
        | Some names -> List.mem lemma.theorem_name names
        | None -> false)

let theory_for p ~base ~subject established =
  let index =
    List.fold_right
      (fun lemma index ->
        let t = lemma.declaration in
        if not (visible_rule (Core.syntax p) subject t) then index
        else
          Rewrite.add
            (compile_rule t lemma.parameters lemma.dimensions lemma.dependencies lemma.formula)
            index)
      established Rewrite.empty
  in
  fun key term -> Option.value ~default:[] (Rewrite.Index.find_opt key index) @ base key term

let theorem_checker ?(contracts = []) ?(defer = false) ~base ~observed p =
  let established = ref [] and checked = Hashtbl.create 16 and visiting = Hashtbl.create 16 in
  let theorems = (Core.syntax p).theorems in
  let rec references commands =
    List.concat_map
      (function
        | Syntax.Have (_, reference) | Syntax.Show (_, reference) -> [ reference ]
        | Syntax.Calc (_, steps) ->
            List.map (fun (step : Syntax.proof_step) -> step.reference) steps
        | Syntax.Subproof (_, body) -> references body
        | Syntax.Cases (_, yes, no) | Syntax.Induct (_, Branches (_, yes, no), _) ->
            references yes @ references no
        | Syntax.Generalize (_, command, _) -> references [ command ]
        | Syntax.SuggestInduction _
        | Syntax.Induct (_, Automatic, _)
        | Syntax.Assume _ | Syntax.Witness _ ->
            [])
      commands
  in
  let rec verify (theorem : Syntax.theorem) =
    if Hashtbl.mem checked theorem.theorem_name || Hashtbl.mem visiting theorem.theorem_name then []
    else (
      Hashtbl.add visiting theorem.theorem_name ();
      let dependencies =
        List.concat_map
          (fun (r : Syntax.proof_reference) ->
            match List.find_opt (fun (t : Syntax.theorem) -> t.theorem_name = r.lemma) theorems with
            | Some target -> verify target
            | None -> [])
          (references theorem.proof)
      in
      let base key term =
        base key term
        |> List.filter (fun (rule : Rewrite.rule) -> rule.name <> theorem.theorem_name)
      in
      let rules = theory_for p ~base ~subject:theorem.theorem_name !established in
      let goals, exported =
        Smt.with_purpose theorem.theorem_name (fun () ->
            theorem_goals p ~contracts ~observed ~establish:(establish_with rules)
              ~established:!established theorem)
      in
      Option.iter (fun theorem -> established := theorem :: !established) exported;
      Hashtbl.remove visiting theorem.theorem_name;
      Hashtbl.add checked theorem.theorem_name ();
      dependencies @ goals)
  in
  fun targets ->
    let goals =
      List.concat_map
        (fun target ->
          if defer then try verify target with Diagnostic.Error _ -> [] else verify target)
        targets
    in
    (goals, !established)

let prove_theorems ~base p =
  let observed = observations p in
  theorem_checker ~base ~observed p (Core.syntax p).theorems

type path_result = Established | Unproved | Blocked of obligation

let rec literal term =
  match term.node with
  | Number _ | Boolean _ | StringLiteral _ -> true
  | Unary (`Minus, { node = Number _; _ }) -> true
  | Vector items | Tuple items -> List.for_all literal items
  | _ -> false

let simple_predicate condition =
  let atom term = match term.node with Variable _ | Number _ | Boolean _ -> true | _ -> false in
  match condition.node with
  | Binary ((`Gt | `Ge | `Lt | `Le | `Equal | `NotEqual), left, right) -> atom left && atom right
  | _ -> atom condition

(* Direct application and lexical admission share the generated clauses.
   Admission can also check a latent call without running a body. *)
let requirements ~subject ~site ~bindings ~translate context (callee : Core.function_decl) =
  let label = "call precondition: " ^ callee.symbol.spelling in
  List.concat_map
    (fun condition ->
      Vcgen.clause ~subject ~site:(Requirement site) ~bindings ~label ~domain_label:label
        ~domains:(domain_goals ~translate IntMap.empty context condition)
        ~condition context (translate condition))
    callee.requires

let solve_vc establish (vc : Vcgen.sequent) =
  let before = Smt.timeout_count () in
  let solved = Smt.with_purpose vc.label (fun () -> establish vc.hypotheses vc.conclusion) in
  (solved, Smt.timeout_count () > before)

let prove_function ~normalized ~establish ?(recursion = false) ?(on_descent = fun _ _ -> ())
    ?(observed = []) ?(termination = false) ?(checks = false) ?(contracts = [])
    ?(on_call = fun _ _ -> ()) ?(on_proof = fun _ _ -> ()) ?(theorems = []) p
    (fn : Core.function_decl) =
  let mode = if termination then Vcgen.WP else WLP in
  let allowed_trap = Effect_row.remove (fst Effect_row.trap) fn.row in
  let permits_trap row = Effect_row.permits_static Effect_row.trap ~allowed:allowed_trap row in
  let computation_body = Cbpv.body normalized fn.symbol in
  let direct = Vcgen.local_thunks computation_body in
  let goals = ref [] and fresh = ref (-1) in
  let proof_results = ref [] and call_results = ref [] in
  let detached = ref false in
  let checking_closure = ref false in
  let loop_checks = Hashtbl.create 8 in
  let induction_dependencies context =
    List.filter_map
      (function Op (`LoopInduction, [ N id ]) -> Some (Z.to_int id) | _ -> None)
      context
  in
  (* An obligation can prove locally but depend on induction hypotheses
     that failed on another path. Keep that distinction through admission. *)
  let rec failed_induction visited =
    List.find_map (fun id ->
        if List.mem id visited then None
        else
          match Hashtbl.find loop_checks id with
          | Some failure, _ -> Some failure
          | None, dependencies -> failed_induction (id :: visited) dependencies)
  in
  let path_result dependencies valid =
    if not valid then Unproved
    else
      match failed_induction [] dependencies with
      | None -> Established
      | Some failure -> Blocked failure
  in
  let record_call term context valid =
    call_results := (term, induction_dependencies context, valid) :: !call_results
  in
  let fresh_value typ =
    let id = !fresh in
    decr fresh;
    V (id, typ)
  in
  (* A formal instance carries a versioned logical state, separate from
     resource roots. Distinct formals may alias. An unknown interaction
     invalidates all old versions before constraining the responding one. *)
  let state_keys =
    List.filter_map
      (fun (instance : binding) ->
        match instance.typ with
        | Capability (Declared { family; _ }) ->
            List.find_map
              (fun ((name, _), (c : Core.operation_contract)) ->
                if family <> name then None
                else Option.map (fun (b : binding) -> (instance.uid, b.typ)) c.state_parameter)
              (Core.operation_contracts p)
        | _ -> None)
      fn.instances
  in
  let fresh_states env =
    List.fold_left (fun env (key, ty) -> IntMap.add key (fresh_value ty) env) env state_keys
  in
  let reference_types = Hashtbl.create 16 in
  let initial_env =
    List.fold_left
      (fun env (b : binding) ->
        match b.typ with
        | Storage (t, Cell _) ->
            let root = !fresh in
            decr fresh;
            Hashtbl.replace reference_types root t;
            IntMap.add b.uid
              (Op (`ReferenceState, [ N (Z.of_int root); Op (`Tuple, []) ]))
              (IntMap.add root (fresh_value t) env)
        | Storage (scalar, Owner) ->
            let capacity = fresh_value (Scalar Syntax.Nat) in
            let contents = fresh_value (Array (scalar, [ Dynamic b.uid ])) in
            IntMap.add b.uid (Op (`BufferState, [ capacity; contents ])) env
        | Storage (scalar, Interval (_, _)) ->
            let contents = fresh_value (Array (scalar, [ Dynamic b.uid ])) in
            let root = !fresh in
            decr fresh;
            let length = Op (`Size, [ contents ]) in
            IntMap.add b.uid
              (Op (`ViewState, [ N (Z.of_int root); N Z.zero; length ]))
              (IntMap.add root (Op (`BufferState, [ length; contents ])) env)
        | _ -> env)
      (fresh_states IntMap.empty) fn.parameters
  in
  let logical env value = logical_expression ~entry:initial_env env value in
  let logical_raw env value = logical_expression ~reduce:false ~entry:initial_env env value in
  let invariant name =
    List.find_opt
      (fun (rule : Core.record_invariant) -> rule.record = name)
      (Core.record_invariants p)
  in
  let invariant_env (rule : Core.record_invariant) value =
    let fields =
      List.mapi
        (fun index _ -> normalize (Op (`Projection, [ value; N (Z.of_int index) ])))
        rule.fields
    in
    let env =
      List.fold_left2
        (fun env (field : binding) value -> IntMap.add field.uid value env)
        IntMap.empty rule.fields fields
    in
    List.fold_left
      (fun env (dimension : binding) ->
        let actual = Option.get (dimension_argument dimension.uid rule.fields fields) in
        IntMap.add dimension.uid actual env)
      env rule.dimensions
  in
  let private_invariants =
    let origins = (Core.syntax p).module_origins in
    List.concat_map
      (fun (parameter : binding) ->
        match parameter.typ with
        | Record (name, _, _, _)
          when List.assoc_opt name origins = List.assoc_opt fn.source.name origins -> (
            match invariant name with
            | None -> []
            | Some rule ->
                let env = invariant_env rule (V (parameter.uid, parameter.typ)) in
                List.map (fun clause -> logical env (expression clause)) rule.clauses)
        | _ -> [])
      fn.parameters
  in
  let initial_context =
    (* Call admission establishes these required application domains at entry. *)
    List.map (fun t -> logical initial_env (expression t)) fn.requires
    @ private_invariants
    @ (if
         block_has_rank computation_body
         || List.exists (fun term -> has_rank (expression term)) fn.ensures
       then [ Op (`RankLiftingRules, []) ]
       else [])
    @ (if
         block_has_expression has_axis_permutation computation_body
         || List.exists
              (fun term -> has_axis_permutation (expression term))
              (fn.requires @ fn.ensures)
       then [ Op (`AxisPermutationRules, []) ]
       else [])
    @ (if
         block_has_expression has_reshape computation_body
         || List.exists (fun term -> has_reshape (expression term)) (fn.requires @ fn.ensures)
       then [ Op (`ReshapeRules, []) ]
       else [])
    @ (if
         block_has_expression has_callback computation_body
         || List.exists
              (fun term -> has_callback (expression term))
              (fn.requires @ fn.ensures @ List.map snd fn.operation_conditions)
       then [ Op (`CallbackRules, []) ]
       else [])
    @ (if
         List.exists
           (fun (b : binding) -> match b.typ with Storage _ -> true | _ -> false)
           fn.parameters
       then [ Op (`BufferStateRules, []) ]
       else [])
    @ List.filter_map
        (fun (b : binding) ->
          match b.typ with
          | Storage (_, Owner) ->
              Some
                (logical initial_env
                   (Op
                      ( `Le,
                        [
                          Op (`BufferLength, [ V (b.uid, b.typ) ]);
                          Op (`BufferCapacity, [ V (b.uid, b.typ) ]);
                        ] )))
          | _ -> None)
        fn.parameters
    @ List.map (fun b -> Op (`Dimension, [ V (b.uid, b.typ) ])) fn.dimensions
  in
  let initial_context =
    let translate term = logical_raw initial_env (expression term) in
    List.concat_map
      (fun premise ->
        if has_application (expression premise) then
          domain_goals ~translate IntMap.empty initial_context premise
        else [])
      fn.requires
    @ initial_context
  in
  let concrete origin =
    match (origin, computation_body) with
    | Some { domain = false; site; condition; _ }, [ { operation = Return result; _ } ]
      when fn.requires = [] && fn.parameters = [] && simple_predicate condition -> (
        let result = Cbpv.origin result in
        match (site, result.node) with
        | Postcondition, _ -> literal result
        | Requirement id, Call (_, args) -> result.id = id && List.for_all literal args
        | _ -> false)
    | _ -> false
  in
  let discharge (vc : Vcgen.sequent) =
    let solved, timed_out = solve_vc establish vc in
    goals := make_evidence ~concrete:(concrete vc.origin) ~timed_out vc solved :: !goals;
    Option.is_some solved
  in
  let emit ?origin label context proposition =
    ignore (discharge (Vcgen.sequent ?origin fn.source.name label context proposition))
  in
  let runtime_check t context =
    let site = if !checking_closure then Closure_safety else Evaluation in
    emit ~origin:(obligation ~domain:true site t) ("domain of " ^ Core.term_string t) context
  in
  let safety_required () = if !detached then !checking_closure else checks in
  let reference_state env context (parent : binding) source_path path =
    let current_type = match parent.typ with Storage (t, Cell _) -> t | t -> t in
    let current_value =
      match parent.typ with
      | Storage (_, Cell _) -> logical env (Op (`RefRead, [ V (parent.uid, parent.typ) ]))
      | _ -> logical env (V (parent.uid, parent.typ))
    in
    if safety_required () then
      List.iter
        (runtime_check (Cbpv.origin source_path) context)
        (reference_bounds
           ~dimension:(fun uid -> logical env (V (uid, Scalar Syntax.Nat)))
           current_type current_value path);
    let root, base, env =
      match IntMap.find_opt parent.uid env with
      | Some (Op (`ReferenceState, [ N root; base ])) -> (Z.to_int root, base, env)
      | _ ->
          (* All projections of one owned location share its state. *)
          Hashtbl.replace reference_types parent.uid parent.typ;
          let contents = logical env (V (parent.uid, parent.typ)) in
          (parent.uid, Op (`Tuple, []), IntMap.add parent.uid contents env)
    in
    let route = Op (`Tuple, reference_steps base @ reference_steps path) in
    let state = Op (`ReferenceState, [ N (Z.of_int root); route ]) in
    (env, state)
  in
  let check_shape env context expected (actual : term) value =
    if safety_required () then
      List.iter (runtime_check actual context) (value_shape_goals env expected actual.typ value)
  in
  let emit_term ?(prefix = "") ?(site = Postcondition) ?(on_failure = fun _ -> ()) env context goal
      =
    let translate t = logical_raw env (expression t) in
    let entry_translate t = logical_raw initial_env (expression t) in
    let text = Core.term_string goal in
    Vcgen.clause ~subject:fn.source.name ~site ~bindings:env ~label:(prefix ^ text)
      ~domain_label:(prefix ^ "domain of " ^ text)
      ~domains:(domain_goals ~translate ~entry_translate IntMap.empty context goal)
      ~condition:goal context
      (logical env (expression goal))
    |> List.iter (fun vc -> if not (discharge vc) then Option.iter on_failure vc.origin)
  in
  let check_invariants site env context invariants =
    let first = ref None in
    let on_failure failure = if Option.is_none !first then first := Some failure in
    List.iter (emit_term ~site ~on_failure env context) invariants;
    !first
  in
  (* The checked borrow paths identify the writable root of a view.
     An unmodelled handler may modify a root that is absent from its operands. *)
  let union_writes left right =
    match (left, right) with Some left, Some right -> Some (IntSet.union left right) | _ -> None
  in
  let no_writes = Some IntSet.empty in
  let resource_root (b : binding) =
    match b.typ with
    | Storage (_, Owner) -> Some b.uid
    | Storage (_, Interval (root, _)) -> Some root
    | Storage (_, Cell (_, root, _)) -> Some root
    | _ -> None
  in
  let writes_arguments arguments =
    Some
      (IntSet.of_list
         (List.filter_map
            (fun (v : Cbpv.value) ->
              match (v.form, v.typ) with
              | Variable b, _ -> resource_root b
              | _, Storage (_, Cell (_, root, _)) -> Some root
              | _ -> None)
            arguments))
  in
  let rec term_writes field (c : Cbpv.computation) =
    match c.operation with
    | Execute (Call (name, _, _, args)) ->
        let callee = Core.function_by_id p name in
        if
          callee.source.effect_tail <> None
          || List.exists
               (fun b -> List.mem b.name callee.source.effects && Core.resumable_effect b.typ)
               callee.instances
        then None
        else writes_arguments args
    | Execute (Perform _) -> None
    | Execute (Force ({ typ = AffineFunction _; _ }, _)) -> None
    | Execute (Force ({ typ = Function (_, _, row); _ }, args)) ->
        if not (Effect_row.has_no_requests row) then None else writes_arguments args
    | Execute (Access (definition, args)) when Storage.writes field definition.program ->
        writes_arguments args
    | Execute (Primitive (`RefWrite, args)) -> writes_arguments args
    | Snapshot _ -> no_writes
    | _ ->
        List.fold_left
          (fun roots c -> union_writes roots (term_writes field c))
          no_writes (Cbpv.children c)
  in
  let rec block_writes field body =
    let term_writes = term_writes field and block_writes = block_writes field in
    List.fold_left
      (fun roots (s : Cbpv.statement) ->
        let writes =
          match s.operation with
          | Have _ | HaveBlock _ -> no_writes
          | Bind (_, x) | Set (_, x) | Assert x | Return x | Eval x | Unpack (_, _, x) ->
              term_writes x
          | Branch (c, a, b) ->
              union_writes (term_writes c) (union_writes (block_writes a) (block_writes b))
          | Loop (c, _, _, b)
          | Region (_, Some c, b)
          | Lend (_, Storage.Split (c, _, _), b)
          | Lend (_, Storage.Focus (c, _), b) ->
              union_writes (term_writes c) (block_writes b)
          | Lend (_, Storage.Whole _, b) | Region (_, None, b) -> block_writes b
        in
        union_writes roots writes)
      no_writes body
  in
  let rec assigned_term (c : Cbpv.computation) =
    match c.operation with
    | Block body -> assigned body
    | _ -> List.concat_map assigned_term (Cbpv.children c)
  and assigned body =
    List.concat_map
      (fun (s : Cbpv.statement) ->
        match s.operation with
        | Set (b, x) -> b :: assigned_term x
        | Lend (b, Storage.Focus (c, _), body) -> b :: (assigned_term c @ assigned body)
        | Lend (({ typ = Array _; _ } as b), Storage.Split (c, _, _), body) ->
            b :: (assigned_term c @ assigned body)
        | Lend (_, Storage.Split (c, _, _), body) | Loop (c, _, _, body) | Region (_, Some c, body)
          ->
            assigned_term c @ assigned body
        | Lend (_, Storage.Whole _, body) | Region (_, None, body) -> assigned body
        | Branch (c, a, b) -> assigned_term c @ assigned a @ assigned b
        | Bind (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) -> assigned_term x
        | Have _ | HaveBlock _ -> [])
      body
  in
  let havoc env bindings =
    List.fold_left
      (fun env (b : binding) ->
        match b.typ with
        | Storage (_, Cell _) -> env
        | _ ->
            let id = !fresh in
            decr fresh;
            IntMap.add b.uid (V (id, b.typ)) env)
      env bindings
  in
  let forget_buffers ?contents_written ?capacity_written env =
    IntMap.mapi
      (fun key value ->
        if
          Hashtbl.mem reference_types key
          && Option.fold ~none:true ~some:(IntSet.mem key) contents_written
        then fresh_value (Hashtbl.find reference_types key)
        else
          let is_buffer =
            match value with Op (`BufferState, _) | V (_, Storage (_, Owner)) -> true | _ -> false
          in
          let written = Option.fold ~none:true ~some:(IntSet.mem key) in
          if (not is_buffer) || not (written contents_written || written capacity_written) then
            value
          else
            let capacity, contents, scalar =
              match value with
              | V (_, Storage (scalar, Owner)) ->
                  (Op (`BufferCapacity, [ value ]), Op (`BufferValues, [ value ]), scalar)
              | Op (`BufferState, [ capacity; contents ]) ->
                  ( capacity,
                    contents,
                    Option.value
                      (Option.bind (expression_type contents) Core.array_element)
                      ~default:(Scalar Syntax.Unit) )
              | _ -> assert false
            in
            let unknown = fresh_value (Storage (scalar, Owner)) in
            if written contents_written && written capacity_written then unknown
            else
              let capacity =
                if written capacity_written then Op (`BufferCapacity, [ unknown ]) else capacity
              in
              let contents =
                if written contents_written then Op (`BufferValues, [ unknown ]) else contents
              in
              Op (`BufferState, [ capacity; contents ]))
      env
  in
  let forget_protocol_states env =
    let states =
      List.filter_map
        (fun (_, h) ->
          Option.bind h.private_state (fun b -> if IntMap.mem b.uid env then Some b else None))
        (Core.handler_contracts p)
    in
    fresh_states (havoc env states)
  in
  let forget_effect_state env =
    let bindings =
      List.filter
        (fun (b : binding) -> IntMap.mem b.uid env)
        (assigned (Cbpv.body normalized fn.symbol))
    in
    forget_protocol_states (forget_buffers (havoc env bindings))
  in
  let buffer_facts env =
    IntMap.fold
      (fun _ value facts ->
        match value with
        | Op (`BufferState, [ capacity; contents ]) ->
            Op (`Le, [ Op (`Size, [ contents ]); capacity ]) :: facts
        | V (_, Storage (_, Owner)) ->
            Op (`Le, [ Op (`BufferLength, [ value ]); Op (`BufferCapacity, [ value ]) ]) :: facts
        | _ -> facts)
      env []
  in
  let view_state env (view : binding) =
    match IntMap.find_opt view.uid env with
    | Some (Op (`ViewState, [ N root; offset; length ])) -> (
        let root = Z.to_int root in
        match IntMap.find_opt root env with
        | Some (Op (`BufferState, [ capacity; contents ])) ->
            Some (root, capacity, contents, offset, length)
        | Some state ->
            Some
              (root, Op (`BufferCapacity, [ state ]), Op (`BufferValues, [ state ]), offset, length)
        | None -> None)
    | _ -> None
  in
  let root_aliases = Hashtbl.create 8 in
  let operation_contract (instance : binding) operation =
    match instance.typ with
    | Capability (Declared { family; arguments; _ }) ->
        Option.map
          (fun (c : Core.operation_contract) ->
            let substitution = List.combine c.type_parameters arguments in
            let apply =
              Core.map_type_parameters (fun id name ->
                  Option.value (List.assoc_opt id substitution) ~default:(TypeParameter (id, name)))
            in
            ( Option.map (fun (a, claim) -> (a, Core.map_term_types apply claim)) c.request_condition,
              Option.map
                (fun (a, b, claim) -> (a, b, Core.map_term_types apply claim))
                c.response_condition,
              c.footprint,
              c.state_parameter ))
          (List.assoc_opt (family, operation) (Core.operation_contracts p))
    | _ -> None
  in
  (* A returned arrow must not certify its own termination through the
     factory that constructed it. Until delayed recursion has a descent
     rule, keep cycles through a finite thunk out of the evidence graph. *)
  let scheduled =
    Vcgen.delayed_checks ~program:p
      ~protocol:(fun instance op -> Option.is_some (operation_contract instance op))
      ~cycle:(fun value target ->
        if List.exists (fun dep -> dep.symbol = fn.symbol) (Core.reachable p ~entry:target.spelling)
        then
          emit
            ~origin:(obligation Closure_termination (Cbpv.site value))
            "cyclic termination evidence for a delayed call" [] (B false))
      computation_body
  in
  let forget_loop_buffers env condition body =
    let roots field =
      let roots = union_writes (term_writes field condition) (block_writes field body) in
      Option.map
        (fun roots ->
          IntSet.fold
            (fun key roots ->
              match IntMap.find_opt key env with
              | Some (Op (`ViewState, [ N root; _; _ ]))
              | Some (Op (`ReferenceState, [ N root; _ ])) ->
                  IntSet.add (Z.to_int root) roots
              | _ ->
                  let aliases = Option.value (Hashtbl.find_opt root_aliases key) ~default:[] in
                  List.fold_left
                    (fun roots alias -> IntSet.add alias roots)
                    (IntSet.add key roots) aliases)
            roots IntSet.empty)
        roots
    in
    let env =
      forget_buffers ?contents_written:(roots `Contents) ?capacity_written:(roots `Capacity) env
    in
    (* A request in the loop may change a cell in a clause outside the loop. *)
    forget_protocol_states env
  in
  let snapshot env (argument : Cbpv.value) value =
    match (argument.form, argument.typ) with
    | _, Storage (_, Cell _) -> Op (`ReferenceValue, [ logical env (Op (`RefRead, [ value ])) ])
    | Variable view, Storage (_, Interval _) -> (
        match view_state env view with
        | Some (_, _, contents, offset, length) ->
            Op (`ViewValue, [ normalize (Op (`Segment, [ contents; offset; length ])) ])
        | None -> value)
    | Variable buffer, Storage (_, Owner) ->
        Option.value (IntMap.find_opt buffer.uid env) ~default:value
    | _ -> value
  in
  let instantiate (callee : Core.function_decl) values =
    let env =
      List.fold_left2
        (fun env (b : binding) value -> IntMap.add b.uid value env)
        IntMap.empty callee.parameters values
    in
    List.fold_left
      (fun env (b : binding) ->
        match dimension_argument b.uid callee.parameters values with
        | Some value -> IntMap.add b.uid value env
        | None -> env)
      env callee.dimensions
  in
  let operation_name (instance : binding) operation = instance.name ^ "." ^ operation in
  let payload = function
    | [] -> Op (`Tuple, [])
    | [ value ] -> value
    | values -> Op (`Tuple, values)
  in
  let operation_exit env context (instance : binding) operation response arguments =
    List.iter
      (fun ((((target : binding), name), binder), condition) ->
        if target.uid = instance.uid && name = operation then
          let site =
            match response with
            | Abort -> Failure_postcondition
            | Once _ -> Operation_boundary (operation_name instance operation)
          in
          emit_term ~site
            ~prefix:("on " ^ operation_name instance operation ^ ": ")
            (IntMap.add binder.uid (payload arguments) env)
            context condition)
      fn.operation_conditions
  in
  let request_snapshot env value =
    match value with
    | V (id, Storage (_, Owner)) -> Option.value (IntMap.find_opt id env) ~default:value
    | V (id, Storage (_, Interval _)) -> (
        match IntMap.find_opt id env with
        | Some (Op (`ViewState, [ N root; offset; length ])) -> (
            match IntMap.find_opt (Z.to_int root) env with
            | Some state ->
                let contents = normalize (Op (`BufferValues, [ state ])) in
                Op (`ViewValue, [ normalize (Op (`Segment, [ contents; offset; length ])) ])
            | None -> value)
        | _ -> value)
    | _ -> value
  in
  let protocol_conditions ?site ~at ~entry env context goal =
    let translate t = logical_expression ~reduce:false ~entry env (expression t) in
    let entry_translate t = logical_expression ~reduce:false ~entry entry (expression t) in
    let domains = domain_goals ~translate ~entry_translate IntMap.empty context goal in
    let value = logical_expression ~entry env (expression goal) in
    Option.iter
      (fun site ->
        let origin = Core.at_span at goal in
        Vcgen.clause ~subject:fn.source.name ~site ~bindings:env ~label:(Core.term_string goal)
          ~domain_label:("domain of " ^ Core.term_string goal)
          ~domains ~condition:origin context value
        |> List.iter (fun vc -> ignore (discharge vc)))
      site;
    domains @ [ value ]
  in
  let state_bindings state env bindings =
    match state with
    | None -> bindings
    | Some ((b : binding), key) ->
        let value =
          match IntMap.find_opt key env with Some value -> value | None -> fresh_value b.typ
        in
        IntMap.add b.uid value bindings
  in
  let request_conditions ?site ~at ~state env context arguments (binder, goal) =
    let bindings = IntMap.singleton binder.uid (request_snapshot env (payload arguments)) in
    let bindings = state_bindings state env bindings in
    protocol_conditions ?site ~at ~entry:bindings bindings context goal
  in
  let response_conditions ?site ~at ~state before env context arguments response (a, b, goal) =
    let argument = payload arguments in
    let entry = IntMap.singleton a.uid (request_snapshot before argument) in
    let bindings =
      IntMap.singleton a.uid (request_snapshot env argument) |> IntMap.add b.uid response
    in
    let entry = state_bindings state before entry in
    let bindings = state_bindings state env bindings in
    protocol_conditions ?site ~at ~entry bindings context goal
  in
  let split_sites =
    Core.obligations p
    |> List.filter_map (fun (goal : Core.safety_obligation) ->
           if goal.caller = fn.symbol then Some (goal.site, goal.proposition) else None)
    |> List.to_seq |> Hashtbl.of_seq
  in
  let split_proof context site prove =
    Option.iter
      (fun claim ->
        proof_results := (claim, induction_dependencies context, prove ()) :: !proof_results)
      (Hashtbl.find_opt split_sites site)
  in
  let check_split context (cut : Cbpv.computation) condition =
    if safety_required () then runtime_check (Cbpv.origin cut) context condition;
    split_proof context cut.source (fun () ->
        Smt.with_purpose "splitMut boundary" (fun () ->
            Option.is_some (establish context condition)))
  in
  let rec unreachable context (c : Cbpv.computation) =
    match c.operation with
    | Execute (Call _) -> record_call (Cbpv.origin c) context true
    | Block body -> unreachable_block context body
    | _ -> List.iter (unreachable context) (Cbpv.children c)
  and unreachable_block context (body : Cbpv.statement list) =
    List.iter
      (fun s ->
        match s.Cbpv.Block.operation with
        | Have (claim, _, _) | HaveBlock (claim, _) ->
            proof_results :=
              (Cbpv.origin claim, induction_dependencies context, true) :: !proof_results
        | Branch (c, a, b) ->
            unreachable context c;
            unreachable_block context a;
            unreachable_block context b
        | Lend (_, Storage.Split (c, _, _), b) | Lend (_, Storage.Focus (c, _), b) ->
            split_proof context c.source (fun () -> true);
            unreachable context c;
            unreachable_block context b
        | Loop (c, _, _, b) | Region (_, Some c, b) ->
            unreachable context c;
            unreachable_block context b
        | Lend (_, Storage.Whole _, b) | Region (_, None, b) -> unreachable_block context b
        | Bind (_, c) | Set (_, c) | Return c | Assert c | Eval c | Unpack (_, _, c) ->
            unreachable context c)
      body
  in
  let havoc_resources env arguments values =
    List.fold_left
      (fun (after, facts) ((argument : Cbpv.value), value) ->
        match (argument.form, argument.typ) with
        | _, Storage (t, Cell (mut, _, _)) when mut -> (
            match value with
            | Op (`ReferenceState, [ N root; path ]) ->
                let root = Z.to_int root in
                let previous = IntMap.find root after in
                ( IntMap.add root
                    (reference_write previous (reference_steps path) (fresh_value t))
                    after,
                  facts )
            | _ -> (after, facts))
        | Variable buffer, Storage (scalar, Owner) ->
            let contents = fresh_value (Array (scalar, [ Dynamic buffer.uid ])) in
            let capacity = fresh_value (Scalar Syntax.Nat) in
            (IntMap.add buffer.uid (Op (`BufferState, [ capacity; contents ])) after, facts)
        | Variable view, Storage (scalar, Interval (_, _)) -> (
            match view_state after view with
            | Some (root, capacity, contents, offset, length) ->
                let replacement = fresh_value (Array (scalar, [ Dynamic view.uid ])) in
                ( IntMap.add root
                    (Op
                       ( `BufferState,
                         [
                           capacity; Op (`SegmentReplace, [ contents; offset; length; replacement ]);
                         ] ))
                    after,
                  Op (`Equal, [ Op (`Size, [ replacement ]); length ]) :: facts )
            | None -> (after, facts))
        | _ -> (after, facts))
      (env, []) (List.combine arguments values)
  in
  let call ~request ~handled ~excluded env context (t : term) symbol instances arguments values
      finish =
    let callee = Core.function_by_id p symbol in
    let expression term =
      let value = expression term in
      if callee.source.type_parameters = [] && callee.dimensions = [] then value
      else map_expression_types (Core.call_substitution p t) value
    in
    let name = symbol.spelling in
    if
      safety_required ()
      && (not (permits_trap (Core.call_effects p t.id)))
      && (!checking_closure || callee.source.effects_explicit || callee.source.effect_tail <> None
         || List.mem callee.source.name (Core.syntax p).externals)
    then runtime_check t context (Unknown t.id);
    (* Resource observations occur after all operands have completed. *)
    let input_values = List.map2 (snapshot env) arguments values in
    let before = instantiate callee input_values in
    List.iter2
      (fun (parameter : binding) ((argument : Cbpv.value), value) ->
        check_shape before context parameter.typ (Cbpv.site argument) value)
      callee.parameters (List.combine arguments values);
    (if termination && checks_callback_instance fn callee then
       let types = t.typ :: List.map (fun (argument : Cbpv.value) -> argument.typ) arguments in
       let application = Op (`Call (symbol, t.id, types), input_values) in
       let valid =
         discharge
           (Vcgen.sequent
              ~origin:(obligation ~domain:true Evaluation t)
              fn.source.name
              ("domain of " ^ Core.term_string t)
              context
              (Op (`Defined, [ application ])))
       in
       on_descent t.id valid);
    let translate goal = contract_expression ~reduce:false ~entry:before before (expression goal) in
    let preconditions =
      requirements ~subject:fn.source.name ~site:t.id ~bindings:before ~translate context callee
    in
    let has_resources =
      List.exists
        (fun (b : binding) -> match b.typ with Storage _ -> true | _ -> false)
        callee.parameters
    in
    let results = List.map discharge preconditions in
    let requires = List.for_all Fun.id results in
    record_call t (if preconditions = [] then [] else context) requires;
    let induction =
      if termination && symbol = fn.symbol then (
        let descent = Vcgen.recursive_decrease fn.parameters values in
        let proved =
          discharge
            (Vcgen.sequent fn.source.name
               ("recursive decrease at " ^ Core.term_string t)
               context descent)
        in
        on_descent t.id proved;
        recursion && requires && proved)
      else false
    in
    let contract = induction || List.mem symbol contracts in
    let dependency =
      if induction then Op (`Dependency ("well-founded induction:" ^ name), [])
      else Op (`Contract symbol, [])
    in
    (* A transparent, verified tail forwarder has exactly one request and
       the identity continuation. Only use that fact inside its defining
       module. A public row plus "on" alone never promises occurrence. *)
    let direct_forward =
      let origins = (Core.syntax p).module_origins in
      if
        (not contract) || (not requires) || has_resources || callee.source.effect_tail <> None
        || List.assoc_opt name origins <> List.assoc_opt fn.source.name origins
        || List.mem name (Core.syntax p).externals
      then None
      else
        match Cbpv.body normalized symbol with
        | [
         {
           operation =
             Return { operation = Execute (Perform (formal, Scoped { ordinal; _ }, args)); _ };
           _;
         };
        ]
          when List.for_all
                 (fun (v : Cbpv.value) ->
                   match v.form with Variable _ | Unit | Boolean _ | Number _ -> true | _ -> false)
                 args ->
            let instance =
              List.assoc_opt formal.uid
                (List.map2 (fun (b : binding) actual -> (b.uid, actual)) callee.instances instances)
            in
            Option.bind instance (fun (actual : binding) ->
                let op, _, response = List.nth (Core.effect_operations actual.typ) ordinal in
                if response = Abort || not (handled actual op) then None
                else
                  Some
                    ( formal.uid,
                      actual,
                      op,
                      List.map (fun arg -> substitute before (Vcgen.value IntMap.empty arg)) args ))
        | _ -> None
    in
    match direct_forward with
    | Some (selected, actual, op, args) ->
        (* The checked body has no other exits, including sibling
           operations of the same family. *)
        List.iter2
          (fun (formal : binding) (b : binding) ->
            if List.mem formal.name callee.source.effects then
              List.iter
                (fun (other, _, _) ->
                  if formal.uid <> selected || other <> op then excluded b other)
                (Core.effect_operations b.typ))
          callee.instances instances;
        request ~summary:false env (dependency :: context) actual op args finish
    | None ->
        let first_post_id = !fresh in
        let abortive_effect name =
          List.exists
            (fun (instance : binding) -> instance.name = name && Core.abortive_effect instance.typ)
            callee.instances
        in
        let preserves_frame name =
          abortive_effect name
          || Option.is_some (Effect_row.intrinsic_name name)
          ||
          match List.find_opt (fun (b : binding) -> b.name = name) callee.instances with
          | Some instance ->
              List.for_all
                (fun (op, _, response) ->
                  response = Abort
                  ||
                  match operation_contract instance op with
                  | Some (_, _, Syntax.Readonly, _) -> true
                  | _ -> false)
                (Core.effect_operations instance.typ)
          | None -> false
        in
        let after =
          if
            callee.source.effect_tail <> None
            || not (List.for_all preserves_frame callee.source.effects)
          then forget_effect_state env
          else if
            List.exists
              (fun name -> Effect_row.intrinsic_name name = None && not (abortive_effect name))
              callee.source.effects
          then forget_protocol_states env
          else env
        in
        let readonly =
          Core.observes_storage callee
          && not (List.mem callee.source.name (Core.syntax p).externals)
        in
        let after, facts =
          if readonly then (after, []) else havoc_resources after arguments values
        in
        let result =
          if
            (has_resources && not readonly) || callee.source.effect_tail <> None
            || List.exists
                 (fun label -> Effect_row.intrinsic_name label = None)
                 callee.source.effects
            || (contract && callee.ensures <> [] && not (List.mem symbol observed))
          then if t.typ = Scalar Syntax.Unit then Op (`Tuple, []) else fresh_value t.typ
          else
            normalize
              (Op
                 ( `Call
                     (symbol, t.id, t.typ :: List.map (fun (arg : Cbpv.value) -> arg.typ) arguments),
                   input_values ))
        in
        let instantiated = instantiate callee (List.map2 (snapshot after) arguments values) in
        let instantiated = IntMap.add callee.result.uid result instantiated in
        let instantiated =
          match callee.witness with
          | Some b -> IntMap.add b.uid (Op (`Size, [ result ])) instantiated
          | None -> instantiated
        in
        let postconditions =
          if contract then
            dependency
            :: List.concat_map
                 (fun goal ->
                   let translate goal =
                     contract_expression ~reduce:false ~entry:before instantiated (expression goal)
                   in
                   let entry_translate goal =
                     contract_expression ~reduce:false ~entry:before before (expression goal)
                   in
                   (if has_application (expression goal) then
                      domain_goals ~translate ~entry_translate IntMap.empty context goal
                    else [])
                   @ [ contract_expression ~entry:before instantiated (expression goal) ])
                 callee.ensures
          else []
        in
        (* Eliminate fresh post-state variables only with established equalities.
       This allows the array rules to consume an exact contents contract. *)
        let resolve_post postconditions =
          let contains id =
            exists_expression (function V (other, _) -> id = other | _ -> false)
          in
          let rec equalities = function
            | Op (`And, [ a; b ]) -> equalities a @ equalities b
            | Op (`Equal, [ a; b ]) -> [ (a, b) ]
            | _ -> []
          in
          let replacements =
            List.fold_left
              (fun replacements (a, b) ->
                let a = normalize (substitute replacements a)
                and b = normalize (substitute replacements b) in
                match (a, b) with
                | V (id, _), value when id <= first_post_id && not (contains id value) ->
                    IntMap.add id value replacements
                | value, V (id, _) when id <= first_post_id && not (contains id value) ->
                    IntMap.add id value replacements
                | _ -> replacements)
              IntMap.empty
              (List.concat_map equalities postconditions)
          in
          fun value -> logical_expression ~entry:IntMap.empty replacements value
        in
        let resolve = resolve_post postconditions in
        let normal_context = List.map resolve (postconditions @ facts) @ context in
        if not (List.exists (fun condition -> normalize condition = B false) normal_context) then
          finish (IntMap.map resolve after) normal_context (resolve result);
        List.iter2
          (fun (formal : binding) (actual : binding) ->
            if List.mem formal.name callee.source.effects then
              List.iter
                (fun (operation, _, response) ->
                  let payload_type =
                    fst (Option.get (Core.effect_signature actual.typ operation))
                  in
                  let payload =
                    if payload_type = Core.unit then Op (`Tuple, []) else fresh_value payload_type
                  in
                  let instantiated =
                    instantiate callee (List.map2 (snapshot after) arguments values)
                  in
                  let conditions =
                    if contract then
                      List.concat_map
                        (fun ((((target : binding), name), binder), condition) ->
                          if target.uid <> formal.uid || name <> operation then []
                          else
                            let bindings = IntMap.add binder.uid payload instantiated in
                            let translate goal =
                              contract_expression ~reduce:false ~entry:before bindings
                                (expression goal)
                            in
                            let entry_translate goal =
                              contract_expression ~reduce:false ~entry:before before
                                (expression goal)
                            in
                            (if has_application (expression condition) then
                               domain_goals ~translate ~entry_translate IntMap.empty context
                                 condition
                             else [])
                            @ [ contract_expression ~entry:before bindings (expression condition) ])
                        callee.operation_conditions
                    else []
                  in
                  let resolve = resolve_post conditions in
                  let context =
                    List.map resolve (conditions @ facts)
                    @ context
                    @ if contract then [ dependency ] else []
                  in
                  if List.exists (fun condition -> normalize condition = B false) context then
                    excluded actual operation
                  else
                    request ~summary:true (IntMap.map resolve after) context actual operation
                      [ resolve payload ]
                      (match response with
                      | Abort -> fun _ _ _ -> assert false
                      | Once _ -> fun _ _ _ -> ()))
                (Core.effect_operations formal.typ))
          callee.instances instances
  in
  let sorts = Hashtbl.create 32 in
  List.iter (fun (b : binding) -> Hashtbl.replace sorts b.uid b.typ) fn.parameters;
  let sort id = Hashtbl.find_opt sorts id in
  let decide context test negative =
    match normalize test with
    | B b -> Some b
    | V (_, Scalar Syntax.Bool)
      when not
             (List.exists
                (function Op (`Defined, _) -> false | fact -> contains_expression test fact)
                context) ->
        None
    | _ ->
        if Option.is_some (establish context test) then Some true
        else if Option.is_some (establish context negative) then Some false
        else None
  in
  let choose env context test yes no =
    let test = normalize test in
    let negative = Op (`Not, [ test ]) in
    match decide context test negative with
    | Some true -> yes env (test :: context)
    | Some false -> no env (negative :: context)
    | None ->
        yes env (test :: context);
        no env (negative :: context)
  in
  let choice ?(skip_yes = fun _ -> ()) ?(skip_no = fun _ -> ()) result_type =
    let decide context guard negative =
      let result = decide context guard negative in
      (match result with
      | Some true -> skip_no context
      | Some false -> skip_yes context
      | None -> ());
      result
    in
    Vcgen.choice ~decide
      ~join:(Vcgen.join ~normalize ~opaque:contains_unknown ~fresh:fresh_value ~sort ~result_type)
  in
  (* Administrative temporaries are distinct from logical witnesses. The
     checked source node carries only domains, shapes and diagnostic sites. *)
  let rec wp_compute ~verify ~handlers temps (c : Cbpv.computation) : Vcgen.transformer =
   fun finish env context ->
    let t = Cbpv.origin c in
    let operand v = logical_raw env (Vcgen.value temps v) in
    let compute ?(handlers = handlers) c = wp_compute ~verify ~handlers temps c in
    let context = match c.operation with Bind _ -> context | _ -> buffer_facts env @ context in
    let module Coverage = Vcgen.Coverage in
    let coverage = Coverage.start () in
    let covered (b : binding) op = Coverage.cover coverage (Request (b.uid, op)) in
    let installed = List.filter_map (fun (_, h) -> h.instance) handlers in
    let expect_row row =
      (* Detached checks verify the code that produces a closure. Captured
         installations are dispatched only on an actual force. *)
      let row =
        if !detached then
          let visible (id, _) =
            List.exists (fun (b : binding) -> b.uid = id) (installed @ fn.instances)
          in
          { row with Effect_row.labels = List.filter visible row.Effect_row.labels }
        else row
      in
      Coverage.expect_row coverage ~instances:fn.instances ~installed row
    in
    List.iter
      (fun (v : Cbpv.value) ->
        if IntSet.mem v.id scheduled then Coverage.expect coverage (Delayed v.id))
      (Vcgen.values c);
    let verify_closure (value : Cbpv.value) =
      match value.form with
      | Thunk (parameters, body) when IntSet.mem value.id scheduled ->
          let env =
            List.fold_left
              (fun env (b : binding) -> IntMap.add b.uid (fresh_value b.typ) env)
              env parameters
          in
          let env = fresh_states env in
          let previous = !detached in
          let previous_safety = !checking_closure in
          let verify = Vcgen.closure_safety p value in
          detached := true;
          checking_closure := verify;
          Fun.protect
            ~finally:(fun () ->
              detached := previous;
              checking_closure := previous_safety)
            (fun () -> wp_compute ~verify ~handlers:[] temps body (fun _ _ _ -> ()) env context);
          Coverage.cover coverage (Delayed value.id)
      | _ -> ()
    in
    List.iter verify_closure (Vcgen.values c);
    let done_ env context value =
      (match c.operation with
      | Execute (Record (name, _)) ->
          Option.iter
            (fun (rule : Core.record_invariant) ->
              let bindings = invariant_env rule value in
              let valid = ref true in
              List.iter
                (emit_term
                   ~prefix:("record invariant " ^ name ^ ": ")
                   ~site:(Proof_step "record invariant")
                   ~on_failure:(fun _ -> valid := false)
                   bindings context)
                rule.clauses;
              proof_results := (t, induction_dependencies context, !valid) :: !proof_results)
            (invariant name)
      | _ -> ());
      finish env
        (Op (`Defined, [ value ]) :: context)
        (match t.typ with
        | Function _ | Ranked _ -> value
        | _ -> if stores_callable t.typ && has_closure value then value else normalize value)
    in
    let handler_spec uid = List.assoc_opt uid (Core.handler_contracts p) in
    let state_at instance parameter =
      let key =
        if List.exists (fun ((id, _), _) -> id = instance.uid) handlers then
          match Option.bind (handler_spec instance.uid) (fun h -> h.private_state) with
          | Some b -> b.uid
          | None -> instance.uid
        else instance.uid
      in
      Option.map (fun param -> (param, key)) parameter
    in
    let request ~summary env context (instance : binding) operation arguments finish =
      let name = operation_name instance operation in
      let input, output, footprint, parameter =
        Option.value
          (operation_contract instance operation)
          ~default:(None, None, Syntax.Unspecified, None)
      in
      let context =
        match input with
        | None -> context
        | Some condition ->
            let site = if summary then None else Some (Operation_request name) in
            request_conditions ?site ~at:t.span ~state:(state_at instance parameter) env context
              arguments condition
            @ context
      in
      covered instance operation;
      match List.assoc_opt (instance.uid, operation) handlers with
      | Some handler -> handler.dispatch handlers t ~summary env context arguments finish
      | None -> (
          match Core.effect_signature instance.typ operation with
          | Some (_, Abort) ->
              if not !detached then operation_exit env context instance operation Abort arguments
          | Some (_, Once response) ->
              if not !detached then
                operation_exit env context instance operation (Once response) arguments;
              let after =
                match (footprint, payload arguments) with
                | Syntax.Readonly, _ -> env
                | Syntax.Request_storage, V (id, Storage _) ->
                    let root =
                      match IntMap.find_opt id env with
                      | Some (Op (`ViewState, [ N root; _; _ ])) -> Z.to_int root
                      | _ -> id
                    in
                    let written = IntSet.singleton root in
                    forget_buffers ~contents_written:written ~capacity_written:written env
                | _ -> forget_buffers env
              in
              let after = fresh_states after in
              let value = fresh_value response in
              let context =
                match output with
                | None -> context
                | Some condition ->
                    response_conditions ~at:t.span ~state:(state_at instance parameter) env after
                      context arguments value condition
                    @ context
              in
              finish after context value
          | None ->
              emit
                ~origin:(obligation (Missing_evidence name) t)
                ("unresolved effect operation " ^ name)
                [] (B false))
    in
    (* Both unknown forces and instantiated row tails have the same
       possible exits. Even a protocol with no predicates must run its
       clause. Unhandled operations go through the function boundary. *)
    let abstract_requests row env context =
      let row = Effect_row.requests row in
      let dispatch (instance : binding) =
        List.iter
          (fun (operation, typ, _) ->
            match typ with
            | Storage _ ->
                covered instance operation;
                emit
                  ~origin:(obligation (Operation_request (operation_name instance operation)) t)
                  "borrowed request requires a concrete resource" context (B false)
            | _ ->
                let args = if typ = Core.unit then [] else [ fresh_value typ ] in
                request ~summary:true env context instance operation args (fun _ _ _ -> ()))
          (Core.effect_operations instance.typ)
      in
      List.iter
        (fun (uid, _) ->
          Option.iter dispatch
            (List.find_opt (fun (b : binding) -> b.uid = uid) (installed @ fn.instances)))
        row.labels;
      if row.tail <> None then List.iter dispatch fn.instances
    in
    let branch (arm : Cbpv.computation) post env context =
      compute arm
        (fun env context value ->
          check_shape env context t.typ (Cbpv.origin arm) value;
          post env context value)
        env context
    in
    let callback_row row args =
      List.fold_left
        (fun row (v : Cbpv.value) ->
          match (v.form, v.typ) with
          | Variable b, Capability (Declared _) ->
              Effect_row.union row (Effect_row.make [ (b.uid, b.name) ])
          | _ -> row)
        row args
    in
    let operation =
      match c.operation with
      | Execute (Force (_, args))
        when List.exists
               (fun (v : Cbpv.value) ->
                 match v.typ with Capability (Declared _) -> true | _ -> false)
               args ->
          `Compute c.operation
      | Execute (Force (callback, args)) -> (
          match (Vcgen.resolve_thunk direct callback).form with
          | Thunk (parameters, body)
            when (not
                    (List.exists
                       (fun (b : binding) -> match b.typ with Storage _ -> true | _ -> false)
                       parameters))
                 ||
                 match callback.typ with
                 | Function (_, _, row) -> Effect_row.has_no_requests row
                 | _ -> false ->
              `Force (parameters, body, args)
          | _ -> `Compute c.operation)
      | other -> `Compute other
    in
    (match operation with
    | `Compute (Execute (Call _)) -> expect_row (Core.call_effects p t.id)
    | `Compute
        (Execute
          (Force
            ({ typ = Function (parameters, _, row) | AffineFunction (parameters, _, row); _ }, args)))
      ->
        List.iter2
          (fun typ arg -> check_shape env context typ (Cbpv.site arg) (operand arg))
          parameters args;
        expect_row (callback_row row args)
    | `Compute (Execute (Perform (b, Scoped { ordinal; _ }, _))) ->
        let op, _, _ = List.nth (Core.effect_operations b.typ) ordinal in
        Coverage.expect coverage (Request (b.uid, op))
    | _ -> ());
    (match operation with
    | `Force (parameters, body, args) ->
        let local =
          List.fold_left2
            (fun local (p : binding) (arg : Cbpv.value) ->
              let value = operand arg in
              check_shape local context p.typ (Cbpv.site arg) value;
              IntMap.add p.uid value local)
            env parameters args
        in
        compute body
          (fun after facts result ->
            check_shape after facts (Cbpv.result_type c) (Cbpv.origin body) result;
            let after =
              List.fold_left2
                (fun after (parameter : binding) (argument : Cbpv.value) ->
                  match (parameter.typ, argument.form) with
                  | Storage (_, Owner), Variable actual -> (
                      match IntMap.find_opt parameter.uid after with
                      | Some state -> IntMap.add actual.uid state after
                      | None -> after)
                  | _ -> after)
                after parameters args
            in
            let outer =
              List.fold_left (fun e (p : binding) -> IntMap.remove p.uid e) after parameters
            in
            done_ outer facts result)
          local context
    | `Compute operation -> (
        match operation with
        | Bind (id, producer, body) ->
            Vcgen.bind (compute producer)
              (fun value -> wp_compute ~verify ~handlers (IntMap.add id value temps) body)
              finish env context
        | Return v -> done_ env context (operand v)
        | Execute (Read b) -> done_ env context (logical_raw env (V (b.uid, b.typ)))
        | Execute (Primitive (`RefBorrow, [ { form = Variable b; _ }; path ])) ->
            let env, state = reference_state env context b c (operand path) in
            done_ env context state
        | Execute (Primitive (`RefRead, [ reference ])) ->
            done_ env context (logical env (Op (`RefRead, [ operand reference ])))
        | Execute (Primitive (`RefWrite, [ reference; replacement ])) ->
            let after =
              match operand reference with
              | Op (`ReferenceState, [ N root; path ]) ->
                  let root = Z.to_int root in
                  let contents = IntMap.find root env in
                  (match reference.typ with
                  | Storage ((Array _ as typ), Cell _) when verify ->
                      check_shape env context typ (Cbpv.site replacement) (operand replacement);
                      runtime_check (Cbpv.origin c) context
                        (Op (`SameShape, [ reference_read contents path; operand replacement ]))
                  | _ -> ());
                  IntMap.add root
                    (reference_write contents (reference_steps path) (operand replacement))
                    env
              | _ -> forget_buffers env
            in
            done_ after context (Op (`Tuple, []))
        | Case (_, test, a, b) ->
            choice
              ~skip_yes:(fun context -> unreachable context a)
              ~skip_no:(fun context -> unreachable context b)
              (Some (Cbpv.result_type c))
              env context
              (normalize (operand test))
              (branch a) (branch b) done_
        | Execute (Access ({ program = Return Separate; _ }, _)) -> done_ env context (B true)
        | Execute (Access (definition, { form = Variable resource; _ } :: arguments)) -> (
            let target =
              match resource.typ with
              | Storage (_, Owner) ->
                  let state =
                    Option.value
                      (IntMap.find_opt resource.uid env)
                      ~default:(V (resource.uid, resource.typ))
                  in
                  let capacity, contents =
                    match normalize state with
                    | Op (`BufferState, [ capacity; contents ]) -> (capacity, contents)
                    | state -> (Op (`BufferCapacity, [ state ]), Op (`BufferValues, [ state ]))
                  in
                  Some (resource.uid, capacity, contents, N Z.zero, Op (`Size, [ contents ]))
              | _ -> view_state env resource
            in
            match target with
            | None ->
                if verify then runtime_check t context (Unknown t.id);
                done_ (forget_buffers env) context (Unknown t.id)
            | Some (root, capacity, contents, offset, length) ->
                let values = List.map operand arguments in
                let arg () = List.hd values in
                let test = function
                  | Storage.Fits ->
                      Op (`Le, [ Op (`Plus, [ length; Op (`Size, [ arg () ]) ]); capacity ])
                  | Larger -> Op (`Gt, [ arg (); capacity ])
                  | Initialized ->
                      Op (`And, [ Op (`Ge, [ arg (); N Z.zero ]); Op (`Le, [ arg (); length ]) ])
                in
                let index context =
                  if verify then (
                    runtime_check t context (Op (`Ge, [ arg (); N Z.zero ]));
                    runtime_check t context (Op (`Lt, [ arg (); length ])));
                  Op (`Plus, [ offset; arg () ])
                in
                let change (env, context) edit =
                  let capacity, contents =
                    match edit with
                    | Storage.Initialize -> (capacity, Op (`Concat, [ contents; arg () ]))
                    | Reallocate -> (arg (), contents)
                    | Forget -> (capacity, Op (`Take, [ arg (); contents ]))
                    | Broadcast ->
                        (capacity, Op (`SegmentFill, [ contents; offset; length; arg () ]))
                    | Store ->
                        ( capacity,
                          Op (`SegmentWrite, [ contents; index context; List.nth values 1 ]) )
                  in
                  (IntMap.add root (Op (`BufferState, [ capacity; contents ])) env, context)
                in
                let finish (env, context) answer =
                  let result =
                    match answer with
                    | Storage.Flag b -> B b
                    | Unit -> Op (`Tuple, [])
                    | Extent -> length
                    | Capacity -> capacity
                    | Snapshot -> (
                        match resource.typ with
                        | Storage (_, Owner) -> contents
                        | _ -> Op (`Segment, [ contents; offset; length ]))
                    | Load -> Op (`Index, [ contents; index context ])
                    | Separate -> assert false
                  in
                  done_ env context result
                in
                let branch (env, context) guard yes no =
                  choose env context (test guard) (fun e c -> yes (e, c)) (fun e c -> no (e, c))
                in
                let check (env, context) guard next =
                  if verify then runtime_check t context (test guard);
                  branch (env, context) guard next (fun _ -> ())
                in
                Storage.run ~branch ~check ~change ~finish (env, context) definition.program)
        | Execute (Call (symbol, instances, _, args)) ->
            let values = List.map operand args in
            let context =
              List.fold_right (fun v facts -> Op (`Defined, [ v ]) :: facts) values context
            in
            let callee = Core.function_by_id p symbol in
            (if callee.source.effect_tail <> None then
               (* Subtract exactly the layers handled by the named summaries.
                 An aliased label in the actual tail still needs coverage. *)
               let explicit =
                 Effect_row.map_labels
                   (fun ((uid, _) as label) ->
                     List.find_map
                       (fun ((formal : binding), (actual : binding)) ->
                         if formal.uid = uid then Some (actual.uid, actual.name) else None)
                       (List.combine callee.instances instances)
                     |> Option.value ~default:label)
                   callee.row
               in
               let actual = Core.call_effects p t.id in
               let labels, _ = Effect_row.difference actual.labels explicit.labels in
               abstract_requests { actual with labels } (forget_effect_state env) context);
            let handled (b : binding) op = List.mem_assoc (b.uid, op) handlers in
            call ~request ~handled ~excluded:covered env context t symbol instances args values
              done_
        | Execute (Perform (instance, dispatch, arguments)) -> (
            match dispatch with
            | External operation ->
                if verify && not (Host.recoverable operation) then
                  runtime_check t context (Unknown t.id);
                done_ (forget_buffers env) context (Unknown t.id)
            | Scoped { ordinal; request = payload; _ } ->
                let name, _, _ = List.nth (Core.effect_operations instance.typ) ordinal in
                let values =
                  match (payload, arguments) with
                  | Storage _, [ { form = Variable b; _ } ] -> [ V (b.uid, b.typ) ]
                  | _ -> List.map operand arguments
                in
                (match (arguments, values) with
                | [ argument ], [ value ] ->
                    check_shape env context payload (Cbpv.site argument) value
                | _ -> ());
                request ~summary:false env context instance name values done_)
        | ResumeScope (_, _, body) -> compute body done_ env context
        | Execute (Primitive (((`StorePush | `StoreTake | `StoreSize | `DropOwned) as op), _)) ->
            if verify && op = `StoreTake then runtime_check t context (Unknown t.id);
            (* Scheduling is opaque. A wake can run arbitrary effectful code.
               Never carry mutable facts from one turn to the next. *)
            done_ (forget_effect_state env) context (fresh_value (Cbpv.result_type c))
        | Execute (Resume (binder, value)) -> (
            match List.assoc_opt (binder.uid, "$resume") handlers with
            | Some handler ->
                handler.dispatch handlers t ~summary:false env context [ operand value ] done_
            | None ->
                emit
                  ~origin:(obligation (Missing_evidence "missing resume scope") t)
                  "missing resume scope" [] (B false))
        | Handle (instance, body, result, returned, clauses) ->
            let spec = handler_spec instance.uid in
            let invariants = Option.fold ~none:[] ~some:(fun h -> h.handler_invariants) spec in
            let answer = Option.bind spec (fun h -> h.answer_condition) in
            let check label = emit_term ~site:(Handler_contract (instance.name ^ " " ^ label)) in
            let invariant label env facts = List.iter (check label env facts) invariants in
            let assumptions env facts =
              List.map (fun goal -> logical env (expression goal)) invariants @ facts
            in
            let check_answer k env facts value =
              invariant "invariant at answer" env facts;
              Option.iter
                (fun (b, goal) -> check "answer" (IntMap.add b.uid value env) facts goal)
                answer;
              k env facts value
            in
            (* At a summary cut, the continuation can return via the return
               arm or a subsequent operation. Both must establish the same
               answer predicate before the suffix may depend on it. *)
            let continuation_answer after env facts =
              let env = forget_effect_state env in
              let value = fresh_value t.typ in
              let facts = assumptions env facts in
              let facts =
                match answer with
                | None -> facts
                | Some (b, goal) -> logical (IntMap.add b.uid value env) (expression goal) :: facts
              in
              after env facts value
            in
            invariant "invariant on installation" env context;
            let boundary = ref done_ in
            let installed =
              List.map
                (fun (operation, argument, (clause : Cbpv.computation)) ->
                  let protocol = snd (Option.get (Core.effect_signature instance.typ operation)) in
                  let dispatch active _ ~summary env context arguments resume =
                    let before = env in
                    let context = if summary then assumptions env context else context in
                    let response, state =
                      match operation_contract instance operation with
                      | Some (_, response, _, parameter) ->
                          ( response,
                            Option.map
                              (fun b ->
                                match Option.bind spec (fun h -> h.private_state) with
                                | Some cell -> (b, cell.uid)
                                | None -> invalid_arg "missing checked protocol state")
                              parameter )
                      | None -> (None, None)
                    in
                    let resume_checked at env context value =
                      invariant "invariant before resume" env context;
                      let context =
                        match response with
                        | None -> context
                        | Some condition ->
                            let site = Operation_response (operation_name instance operation) in
                            response_conditions ~site ~at ~state before env context arguments value
                              condition
                            @ context
                      in
                      resume env context value
                    in
                    let env, resume =
                      match (argument, arguments) with
                      | Some ({ typ = Storage _; _ } as binder : binding), [ V (id, Storage _) ]
                        when IntMap.mem id env ->
                          let restore at env context result =
                            let state = IntMap.find binder.uid env in
                            resume_checked at
                              (IntMap.add id state (IntMap.remove binder.uid env))
                              context result
                          in
                          (IntMap.add binder.uid (IntMap.find id env) env, restore)
                      | Some ({ typ = Storage _; _ } as binder : binding), [ payload ] ->
                          ( IntMap.add binder.uid payload (forget_buffers env),
                            fun at env context result ->
                              resume_checked at (forget_buffers env) context result )
                      | _ ->
                          ( (match (argument, arguments) with
                            | Some binder, [ payload ] -> IntMap.add binder.uid payload env
                            | Some binder, [] -> IntMap.add binder.uid (Op (`Tuple, [])) env
                            | None, [] -> env
                            | None, [ _ ]
                              when fst (Option.get (Core.effect_signature instance.typ operation))
                                   = Core.unit ->
                                env
                            | _ -> assert false),
                            resume_checked )
                    in
                    let enclosing =
                      match protocol with
                      | Abort -> handlers
                      | Once _ ->
                          (* A resumption clause can abort to an enclosing handler while
                             the request's scopes are still live. Keep its unwind actions. *)
                          List.map
                            (fun (key, handler) ->
                              (key, Option.value (List.assoc_opt key active) ~default:handler))
                            handlers
                    in
                    match (protocol, Cbpv.tail_response clause) with
                    | Once response, Some clause ->
                        compute ~handlers:enclosing clause
                          (fun env context value ->
                            check_shape env context response (Cbpv.origin clause) value;
                            resume (Cbpv.origin clause).span env context value)
                          env context
                    | Abort, _ ->
                        compute ~handlers:enclosing clause
                          (fun env context value ->
                            check_shape env context t.typ (Cbpv.origin clause) value;
                            check_answer !boundary env context value)
                          env context
                    | Once response, None ->
                        let binder, body =
                          match clause.operation with
                          | ResumeScope (binder, _, body) -> (binder, body)
                          | _ -> assert false
                        in
                        let outer = !boundary in
                        (* A later wake can choose any well-typed response. Check
                           the deferred suffix separately and keep its answer
                           out of the original handler's return path. *)
                        if Cbpv.indirect_resumption clause && not summary then (
                          (boundary := fun _ _ _ -> ());
                          Fun.protect
                            ~finally:(fun () -> boundary := outer)
                            (fun () ->
                              resume clause.span (forget_effect_state env) context
                                (fresh_value response)));
                        let tails = Cbpv.tail_resumptions [ clause ] in
                        let dispatch _ (site : term) ~summary:_ env context arguments after =
                          let value = List.hd arguments in
                          check_shape env context response (Cbpv.origin body) value;
                          let previous = !boundary in
                          boundary := after;
                          Fun.protect
                            ~finally:(fun () -> boundary := previous)
                            (fun () ->
                              resume site.span env context value;
                              if summary && not (List.mem site.id tails) then
                                continuation_answer after env context)
                        in
                        let resume_handler = { protocol; instance = None; dispatch } in
                        compute
                          ~handlers:(((binder.uid, "$resume"), resume_handler) :: enclosing)
                          body (check_answer outer) env context
                  in
                  ((instance.uid, operation), { protocol; instance = Some instance; dispatch }))
                clauses
            in
            compute ~handlers:(installed @ handlers) body
              (fun env context value ->
                branch returned
                  (fun env context value -> check_answer !boundary env context value)
                  (IntMap.add result.uid value env) (assumptions env context))
              env context
        | MatchSum _ -> (
            let subject, nominal, arms =
              match c.operation with
              | MatchSum (x, arms) ->
                  let name = match x.typ with Sum (n, _, _) -> n | _ -> assert false in
                  ( x,
                    name,
                    List.map (fun (tag, b, t) -> ((`Constructor tag : Proof_symbol.t), b, t)) arms
                  )
              | _ -> assert false
            in
            let value = operand subject in
            let enter (tag, binder, body) payload =
              let representation = constructor_expression nominal tag payload in
              let env =
                IntMap.map
                  (fun observed -> normalize (rewrite_value value representation observed))
                  env
              in
              let env =
                match value with V (id, _) -> IntMap.add id representation env | _ -> env
              in
              let env =
                match (binder, payload) with
                | Some b, [ v ] -> IntMap.add b.uid v env
                | None, [] -> env
                | _ -> assert false
              in
              let context =
                Op (`Equal, [ value; representation ])
                :: List.map
                     (fun condition -> normalize (rewrite_value value representation condition))
                     context
              in
              branch body done_ env context
            in
            match known_constructor context nominal value with
            | Some (tag, payload) ->
                List.iter (fun (name, _, body) -> if name <> tag then unreachable context body) arms;
                enter (List.find (fun (n, _, _) -> n = tag) arms) payload
            | None ->
                List.iter
                  (fun ((_, binder, _) as arm) ->
                    enter arm
                      (List.map (fun (b : binding) -> fresh_value b.typ) (Option.to_list binder)))
                  arms)
        | Quantify (q, binder, domain, body) when Cbpv.has_effects body ->
            let values = normalize (operand domain) in
            let length = normalize (Op (`Size, [ values ])) in
            let at index = normalize (Op (`Index, [ values; index ])) in
            let items =
              match values with
              | Op (`Iota, [ N n ]) when Z.sign n >= 0 && Z.leq n (Z.of_int 64) ->
                  Some (List.init (Z.to_int n) (fun i -> N (Z.of_int i)))
              | _ -> (
                  match explicit_elements values with
                  | Some xs when List.length xs <= 64 -> Some xs
                  | _ -> None)
            in
            let step item k env facts =
              compute body
                (fun env facts -> k (IntMap.remove binder.uid env) facts)
                (IntMap.add binder.uid item env) facts
            in
            Vcgen.quantify ~choose ~fresh:fresh_value ~items ~at ~length
              ~frame:(fun env -> forget_loop_buffers (havoc env (assigned_term body)) body [])
              ~body:step q done_ env context
        | Block body ->
            let finish after facts value =
              done_ (IntMap.filter (fun uid _ -> IntMap.mem uid env) after) facts value
            in
            let exit (source : Core.term) after facts value =
              check_shape after facts (Cbpv.result_type c) source value;
              finish after facts value
            in
            wp_block ~verify ~handlers ~exit body
              (fun env facts -> finish env facts (Op (`Tuple, [])))
              env context
        | Snapshot body -> compute body (fun _ _ v -> done_ env context v) initial_env context
        | Execute (Force ({ typ = AffineFunction (_, _, row); _ }, args)) ->
            let row = callback_row row args in
            if verify && not (permits_trap row) then runtime_check t context (Unknown t.id);
            let env = forget_effect_state env in
            abstract_requests row env context;
            done_ env context (fresh_value (Cbpv.result_type c))
        | Execute (Force ({ typ = Function (_, _, row); _ }, args))
          when not (Effect_row.has_no_requests (callback_row row args)) ->
            let row = callback_row row args in
            if verify && not (permits_trap row) then runtime_check t context (Unknown t.id);
            let env = forget_effect_state env in
            abstract_requests row env context;
            done_ env context (fresh_value (Cbpv.result_type c))
        | Execute (Force ({ typ = Function (parameters, _, row); _ }, args))
          when List.exists (function Storage _ -> true | _ -> false) parameters ->
            (* A borrowed arrow specifies access, not a state postcondition.
               Forget resource facts even when its effect row is empty. *)
            if verify && not (permits_trap row) then runtime_check t context (Unknown t.id);
            let after, facts = havoc_resources env args (List.map operand args) in
            done_ after (facts @ context) (fresh_value (Cbpv.result_type c))
        | (Quantify _ | Execute _) as operation ->
            (match operation with
            | Execute (Force ({ typ = Function (_, _, row); _ }, _))
              when verify && not (permits_trap row) ->
                runtime_check t context (Unknown t.id)
            | _ -> ());
            let replacements =
              match operation with
              | Execute ins ->
                  List.map (fun (v : Cbpv.value) -> (v.id, operand v)) (Cbpv.operands ins)
              | Quantify (_, _, domain, _) -> [ (domain.id, operand domain) ]
              | _ -> assert false
            in
            let context =
              List.fold_right
                (fun (_, v) facts -> Op (`Defined, [ v ]) :: facts)
                replacements context
            in
            let value = logical_raw env (Vcgen.reify temps c) in
            let translate term =
              if term.id = c.source then value
              else
                match List.assoc_opt term.id replacements with
                | Some evaluated -> evaluated
                | None -> logical_raw env (expression term)
            in
            if verify then
              List.iter (runtime_check t context)
                (computation_domains ~executing:true ~translate
                   ~entry_translate:(fun t -> logical_raw initial_env (expression t))
                   IntMap.empty context c);
            let env =
              match operation with
              | Execute
                  ( Rank _ | Force _
                  | Primitive ((`Fill | `ViewWrite | `Foldl | `Foldr | `Scanl | `Tabulate), _) ) ->
                  forget_buffers env
              | _ -> env
            in
            done_ env context value));
    Coverage.check coverage (fun reason ->
        emit ~origin:(obligation (Missing_evidence reason) t) reason [] (B false))
  and wp_block ~verify ~handlers ~exit statements post =
    match statements with
    | [] -> post
    | first :: rest ->
        let continuation = wp_block ~verify ~handlers ~exit rest post in
        let leave source env context value =
          unreachable_block context rest;
          exit source env context value
        in
        wp_statement ~verify ~handlers ~exit:leave first continuation
  and wp_statement ~verify ~handlers ~exit (s : Cbpv.statement) (post : Vcgen.predicate) :
      Vcgen.predicate =
   fun env context ->
    let evaluate ?(verify = verify) env context c post =
      wp_compute ~verify ~handlers IntMap.empty c post env context
    in
    let block = wp_block ~verify ~handlers ~exit in
    let nested ?(leave = fun env context -> (env, context)) env context body post =
      let continued env context =
        let env, context = leave env context in
        post env context
      in
      let exit source env context value =
        let env, context = leave env context in
        exit source env context value
      in
      let handlers =
        List.map
          (fun (key, handler) ->
            match handler.protocol with
            | Abort ->
                let dispatch active at ~summary env context values resume =
                  let env, context = leave env context in
                  handler.dispatch active at ~summary env context values resume
                in
                (key, { handler with dispatch })
            | Once _ -> (key, handler))
          handlers
      in
      wp_block ~verify ~handlers ~exit body continued env context
    in
    match s.operation with
    | Have (claim, reference, application) ->
        let claim = Cbpv.origin claim and application = Option.map Cbpv.application application in
        let value term = logical_raw env (expression term) in
        let domains term =
          domain_goals ~translate:value
            ~entry_translate:(fun term -> logical_raw initial_env (expression term))
            IntMap.empty context term
        in
        let domains_valid =
          List.map
            (Vcgen.sequent
               ~origin:(obligation ~domain:true (Proof_step "have") claim)
               fn.source.name "have expression domain" context)
            (domains claim)
          |> List.map discharge |> List.for_all Fun.id
        in
        let before = Smt.timeout_count () in
        let goal = value claim in
        let user =
          List.exists
            (fun (t : Syntax.theorem) -> t.theorem_name = reference.lemma)
            (Core.syntax p).theorems
        in
        let solved, instances, dependencies =
          if user then
            match
              apply_theorem
                ~reduce:(inline_calls ~normalized p ~caller:fn.source.name)
                ~observed ~establish ~established:theorems ~context ~value ~domains ~application
                reference goal
            with
            | Some (formula, premises, dependencies) ->
                ( Some (Proof_rule.Theorem reference.lemma),
                  formula :: premises,
                  List.map
                    (fun name -> Op (`Dependency name, []))
                    (("theorem:" ^ reference.lemma) :: dependencies) )
            | None -> (None, [], [])
          else (establish context goal, [], [])
        in
        let assumptions = instances @ dependencies @ context in
        let vc =
          Vcgen.sequent
            ~origin:(obligation (Proof_step "have") claim)
            fn.source.name ("have by " ^ reference.lemma) assumptions goal
        in
        let evidence = make_evidence ~timed_out:(Smt.timeout_count () > before) vc solved in
        goals := evidence :: !goals;
        let valid = Option.is_some solved && domains_valid in
        proof_results := (claim, induction_dependencies context, valid) :: !proof_results;
        (* The proof record retains instances used locally. Keep existential
           witnesses and their instantiated premises out of the continuation. *)
        let context = if valid then normalize goal :: (dependencies @ context) else context in
        post env context
    | HaveBlock (claim, proof) ->
        let claim = Cbpv.origin claim and proof = Cbpv.proof proof in
        let translate term = logical_raw env (expression term) in
        let entry_translate term = logical_raw initial_env (expression term) in
        let typed source = List.assoc source proof.formulas in
        let witness (source : Syntax.expr) typ =
          match
            List.find_opt
              (fun (expression, term) ->
                expression = source
                && (term.typ = typ
                   ||
                   match (typ, term.typ) with
                   | Array (Scalar Syntax.Nat, [ Dynamic _ ]), Array (Scalar Syntax.Nat, [ _ ]) ->
                       true
                   | _ -> false))
              proof.formulas
          with
          | Some (_, term) -> term
          | None -> Diagnostic.error source.span "proof argument has incompatible type"
        in
        let generalized (parameter : binding) = not (IntMap.mem parameter.uid env) in
        let evidence =
          structured_goals
            ~reduce:(inline_calls ~normalized p ~caller:fn.source.name)
            ~unfold:(fun call ->
              match call with
              | Op (`Call (symbol, -1, _), _)
                when List.mem symbol observed && (Core.function_by_id p symbol).requires = [] ->
                  inline_calls ~only:[ symbol ] ~normalized p ~caller:fn.source.name call
                  |> observe observed
              | _ -> call)
            ~observed ~establish ~syntax:(Core.syntax p) ~established:theorems
            ~subject:fn.source.name ~span:s.span ~typed ~witness
            ~application:(fun r -> List.assoc_opt r proof.applications)
            ~parameters:fn.parameters ~dimensions:fn.dimensions ~bindings:proof.bindings
            ~generalized
            ~reserved:
              (List.map snd (IntMap.bindings env)
              @ List.map (fun (_, term) -> translate term) proof.formulas)
            ~translate ~entry_translate ~initial_context:context ~proposition:claim proof.commands
        in
        let valid = List.for_all proved evidence in
        goals := List.rev_append evidence !goals;
        proof_results := (claim, induction_dependencies context, valid) :: !proof_results;
        let context =
          if valid then
            let dependencies =
              List.sort_uniq compare
                (List.concat_map (fun (e : evidence) -> e.dependencies) evidence)
            in
            normalize (translate claim)
            :: List.map (fun name -> Op (`Dependency name, [])) dependencies
            @ context
          else context
        in
        post env context
    | Bind (b, x) | Set (b, x) ->
        evaluate env context x (fun env context value ->
            check_shape env context b.typ (Cbpv.origin x) value;
            (match (s.operation, b.typ) with
            | Set _, Array (_, [ Dynamic _ ]) when verify ->
                let previous = logical env (V (b.uid, b.typ)) in
                runtime_check (Cbpv.origin x) context (Op (`SameShape, [ previous; value ]))
            | _ -> ());
            Hashtbl.replace sorts b.uid b.typ;
            Vcgen.assign b.uid value post env context)
    | Unpack (witness, b, x) ->
        evaluate env context x (fun env context value ->
            post
              (IntMap.add witness.uid (Op (`Size, [ value ])) (IntMap.add b.uid value env))
              context)
    | Assert x ->
        let check env facts value =
          emit
            ~origin:
              (obligation ~bindings:env
                 (if !checking_closure then Closure_safety else Assertion)
                 (Cbpv.origin x))
            (Core.term_string (Cbpv.origin x))
            facts value
        in
        evaluate ~verify:true env context x (Vcgen.assertion check post)
    | Return x -> evaluate env context x (exit (Cbpv.origin x))
    | Branch (c, a, b) ->
        evaluate env context c (fun env context condition ->
            let arm body k = block body (fun env context -> k env context (Op (`Tuple, []))) in
            choice
              ~skip_yes:(fun context -> unreachable_block context a)
              ~skip_no:(fun context -> unreachable_block context b)
              None env context (normalize condition) (arm a) (arm b)
              (fun env context _ -> post env context))
    | Region (_, None, body) -> block body post env context
    | Region (buffer, Some capacity, body) ->
        Hashtbl.replace sorts buffer.uid buffer.typ;
        evaluate env context capacity (fun env context capacity ->
            nested
              ~leave:(fun env context -> (IntMap.remove buffer.uid env, context))
              (IntMap.add buffer.uid (Op (`BufferState, [ capacity; Op (`Vector, []) ])) env)
              (Op (`BufferStateRules, []) :: context)
              body post)
    | Lend (parent, Storage.Focus (path, view), body) ->
        let source_path = path in
        evaluate env context path (fun env context path ->
            let env, state = reference_state env context parent source_path path in
            let leave after context = (IntMap.remove view.uid after, context) in
            nested ~leave (IntMap.add view.uid state env) context body post)
    | Lend (parent, Storage.Whole view, body)
      when match parent.typ with Array _ -> true | _ -> false ->
        let contents = logical env (V (parent.uid, parent.typ)) in
        let length = normalize (Op (`Size, [ contents ])) in
        let root = !fresh in
        decr fresh;
        let aliases = Option.value (Hashtbl.find_opt root_aliases parent.uid) ~default:[] in
        Hashtbl.replace root_aliases parent.uid (root :: aliases);
        let view_value = Op (`ViewState, [ N (Z.of_int root); N Z.zero; length ]) in
        let env =
          IntMap.add root (Op (`BufferState, [ length; contents ])) env
          |> IntMap.add view.uid view_value
        in
        let leave after context =
          let contents =
            logical after (Op (`BufferValues, [ V (root, Storage (Scalar Syntax.Unit, Owner)) ]))
          in
          ( IntMap.remove root after |> IntMap.remove view.uid |> IntMap.add parent.uid contents,
            context )
        in
        nested ~leave env (Op (`BufferStateRules, []) :: context) body post
    | Lend (parent, Storage.Whole view, body) when Option.is_some (view_state env parent) ->
        let root, _, _, offset, length = Option.get (view_state env parent) in
        let view_value = Op (`ViewState, [ N (Z.of_int root); offset; length ]) in
        nested
          ~leave:(fun env context -> (IntMap.remove view.uid env, context))
          (IntMap.add view.uid view_value env)
          context body post
    | Lend (parent, Storage.Whole view, body) -> (
        match IntMap.find_opt parent.uid env with
        | Some (Op (`BufferState, [ _; contents ])) ->
            let view_value =
              Op
                ( `ViewState,
                  [ N (Z.of_int parent.uid); N Z.zero; normalize (Op (`Size, [ contents ])) ] )
            in
            nested
              ~leave:(fun env context -> (IntMap.remove view.uid env, context))
              (IntMap.add view.uid view_value env)
              context body post
        | _ ->
            nested
              ~leave:(fun env _ -> (havoc env [ parent ], initial_context))
              env initial_context body post)
    | Loop (condition, invariants, decrease, body) ->
        let invariants = List.map Cbpv.origin invariants
        and decrease = Option.map Cbpv.origin decrease in
        let failure = ref (check_invariants Entry env context invariants) in
        let dependencies = ref (induction_dependencies context) in
        let induction =
          match invariants with
          | [] -> []
          | _ ->
              let id = !fresh in
              decr fresh;
              [ Op (`LoopInduction, [ N (Z.of_int id) ]) ]
        in
        let env =
          forget_loop_buffers (havoc env (assigned_term condition @ assigned body)) condition body
        in
        let invs = List.map (fun inv -> logical_raw env (expression inv)) invariants in
        let frame = if IntMap.is_empty env then [] else [ Op (`LoopFrame, []) ] in
        let loop_context = induction @ invs @ frame @ context in
        let measure d env facts =
          let translate t = logical_raw env (expression t) in
          let entry_translate t = logical_raw initial_env (expression t) in
          List.iter (runtime_check d facts)
            (domain_goals ~translate ~entry_translate IntMap.empty facts d);
          translate d
        in
        let invariant after facts =
          let next = check_invariants (Preservation body) after facts invariants in
          if Option.is_none !failure then failure := next;
          dependencies := induction_dependencies facts @ !dependencies
        in
        Vcgen.loop ~mode ~measure:(Option.map measure decrease)
          ~test:(fun k env facts -> evaluate env facts condition k)
          ~body:(block body) ~invariant
          ~require:(fun label -> emit label)
          post env loop_context;
        List.iter
          (function
            | Op (`LoopInduction, [ N id ]) ->
                Hashtbl.add loop_checks (Z.to_int id)
                  (!failure, List.sort_uniq Int.compare !dependencies)
            | _ -> assert false)
          induction
    | Lend (parent, Storage.Split (cut, left, right), body)
      when match parent.typ with Array _ -> true | _ -> false ->
        evaluate env context cut (fun env context boundary ->
            let contents = logical env (V (parent.uid, parent.typ)) in
            let length = normalize (Op (`Size, [ contents ])) in
            check_split context cut (Op (`Le, [ boundary; length ]));
            let cut = boundary in
            let root = !fresh in
            decr fresh;
            let aliases = Option.value (Hashtbl.find_opt root_aliases parent.uid) ~default:[] in
            Hashtbl.replace root_aliases parent.uid (root :: aliases);
            let view offset length = Op (`ViewState, [ N (Z.of_int root); offset; length ]) in
            let env =
              IntMap.add root (Op (`BufferState, [ length; contents ])) env
              |> IntMap.add left.uid (view (N Z.zero) cut)
              |> IntMap.add right.uid (view cut (Op (`Minus, [ length; cut ])))
            in
            let leave after context =
              let contents =
                logical after
                  (Op (`BufferValues, [ V (root, Storage (Scalar Syntax.Unit, Owner)) ]))
              in
              let env =
                IntMap.remove root after |> IntMap.remove left.uid |> IntMap.remove right.uid
                |> IntMap.add parent.uid contents
              in
              (env, context)
            in
            nested ~leave env
              (Op (`BufferStateRules, []) :: Op (`Le, [ cut; length ]) :: context)
              body post)
    | Lend (parent, Storage.Split (cut, left, right), body)
      when match parent.typ with
           | Storage (_, Owner) -> true
           | _ -> Option.is_some (view_state env parent) ->
        evaluate env context cut (fun env context boundary ->
            let root, offset, length =
              match view_state env parent with
              | Some (root, _, _, offset, length) -> (root, offset, length)
              | None ->
                  let state = IntMap.find parent.uid env in
                  (parent.uid, N Z.zero, normalize (Op (`BufferLength, [ state ])))
            in
            check_split context cut (Op (`Le, [ boundary; length ]));
            let cut = boundary in
            let view offset length = Op (`ViewState, [ N (Z.of_int root); offset; length ]) in
            let env =
              IntMap.add left.uid (view offset cut)
                (IntMap.add right.uid
                   (view (Op (`Plus, [ offset; cut ])) (Op (`Minus, [ length; cut ])))
                   env)
            in
            let context = Op (`Le, [ cut; length ]) :: context in
            nested
              ~leave:(fun env context ->
                (IntMap.remove left.uid (IntMap.remove right.uid env), context))
              env context body post)
    | Lend (parent, Storage.Split (cut, _, _), body) ->
        check_split context cut (Unknown cut.source);
        nested
          ~leave:(fun env _ -> (havoc env [ parent ], initial_context))
          (forget_buffers env) initial_context body post
    | Eval x -> evaluate env context x (fun env context _ -> post env context)
  in
  let fallthrough env context =
    if fn.result.typ = Scalar Syntax.Unit then
      let env = IntMap.add fn.result.uid (Op (`Tuple, [])) env in
      List.iter (emit_term env context) fn.ensures
  in
  let exit source env context value =
    let context = Op (`Defined, [ value ]) :: context in
    let env = IntMap.add fn.result.uid value env in
    let env =
      match fn.witness with Some b -> IntMap.add b.uid (Op (`Size, [ value ])) env | None -> env
    in
    check_shape env context fn.result.typ source value;
    List.iter (emit_term env context) fn.ensures
  in
  wp_block ~verify:checks ~handlers:[] ~exit computation_body fallthrough initial_env
    initial_context;
  List.iter
    (fun (claim, dependencies, valid) -> on_proof claim (path_result dependencies valid))
    !proof_results;
  List.iter
    (fun (term, dependencies, valid) -> on_call term (path_result dependencies valid))
    !call_results;
  List.rev !goals
  |> List.map (fun goal ->
         match goal.origin with
         | Some
             {
               site =
                 ( Evaluation | Assertion | Operation_request _ | Operation_response _
                 | Missing_evidence _ | Handler_contract _ | Closure_termination | Closure_safety );
               _;
             }
           when proved goal
                && Option.is_some (failed_induction [] (induction_dependencies goal.assumptions)) ->
             { goal with rule = None; outcome = Diagnostic.Blocked }
         | _ -> goal)

(* The installed library is ordinary L source. Its rules are verified in
   isolation, without the client's assumptions or the library itself. Cache
   only inside this run, so that certificate capture and replay see the same
   solver obligations. *)
let standard_theory_file () =
  match Sys.getenv_opt "L_STDLIB" with
  | Some directory -> Filename.concat directory "rewrite.l"
  | None ->
      let prefix = Filename.dirname (Filename.dirname (Unix.realpath Sys.executable_name)) in
      let installed = Filename.concat prefix "share/l_language/rewrite.l" in
      if Sys.file_exists installed then installed else Filename.concat prefix "stdlib/rewrite.l"

(* The implicit import is restricted to theorem declarations: in particular
   a replacement cannot smuggle in an external assumption or an unchecked
   function body. Use exactly the user theorem checker, including dependency
   traversal and domain VCs. Patterns only select work, never authorize it. *)
let checked_rewrites ~file source =
  let syntax = Syntax.parse ~file source in
  if
    syntax.functions <> [] || syntax.externals <> [] || syntax.assumptions <> []
    || syntax.records <> [] || syntax.sums <> [] || syntax.effect_declarations <> []
    || syntax.models <> [] || syntax.abstract_types <> []
  then
    Diagnostic.error { Diagnostic.nowhere with file }
      "implicit rewrite imports must be theorem-only";
  let program = Elaborate.check syntax in
  let digest = Digest.to_hex (Digest.string source) in
  let index =
    List.fold_left
      (fun index (t : Syntax.theorem) ->
        if not t.rewrite then index
        else
          let typed =
            Elaborate.theorem_formula ~context:syntax ~theorems:syntax.theorems syntax.functions t
              t.proposition
          in
          let rec head = function
            | Op (`Implies, [ _; body ]) -> head body
            | Op ((`Equal | `Iff), [ (Op (name, args) as lhs); _ ]) ->
                ((name, List.length args), lhs)
            | _ -> Diagnostic.error t.span "invalid rewrite theorem"
          in
          let formula = expression typed in
          let key, lhs = head formula in
          let key, lhs =
            if Rewrite.first_order lhs then (key, lhs)
            else head (normalize (inline_calls program ~caller:t.theorem_name formula))
          in
          let verified =
            lazy
              (let goals, lemmas = theorem_checker ~base:no_rules ~observed:[] program [ t ] in
               if not (List.for_all proved goals) then
                 Diagnostic.error t.span "rewrite theorem %s did not verify" t.theorem_name;
               let lemma =
                 List.find (fun l -> l.declaration.theorem_name = t.theorem_name) lemmas
               in
               let deps = ("rewrite source:" ^ digest) :: lemma.dependencies in
               snd (compile_rule t lemma.parameters lemma.dimensions deps lemma.formula))
          in
          Rewrite.Index.update key
            (fun prior -> Some ((lhs, verified) :: Option.value ~default:[] prior))
            index)
      Rewrite.Index.empty syntax.theorems
  in
  fun key term ->
    Option.value ~default:[] (Rewrite.Index.find_opt key index)
    |> List.filter_map (fun (lhs, verified) ->
           if Option.is_some (Rewrite.match_term IntMap.empty lhs term) then
             Some (Lazy.force verified)
           else None)

let standard_theory ?source () =
  let file = standard_theory_file () in
  let checked =
    lazy
      (checked_rewrites ~file
         (match source with Some text -> Lazy.force text | None -> Modules.read file))
  in
  fun key term -> (Lazy.force checked) key term

module Proof_cache : sig
  type t

  val create : unit -> t
  val hits : t -> int

  val verify_program :
    ?cache:t ->
    Cbpv.t ->
    source_sort IntMap.t
    * evidence list
    * (int * path_result) list
    * (int * path_result) list
    * (string -> expression list -> expression -> expression Proof_rule.t option)
end = struct
  type t = {
    entries : (string, (string, expression Proof_rule.t) Hashtbl.t) Hashtbl.t;
    mutable hits : int;
  }

  let create () = { entries = Hashtbl.create 64; hits = 0 }
  let hits cache = cache.hits

  let solve cache standard_source program theorems observed certified subject establish =
    let syntax = Core.syntax program in
    let owner = List.assoc_opt subject syntax.module_origins in
    let dependencies =
      List.filter_map
        (fun (entry : Syntax.module_interface) ->
          if Some entry.source_file = owner then
            Some
              ( entry.interface_hash,
                entry.implementation_hash,
                List.filter_map
                  (fun (import : Syntax.module_interface) ->
                    if List.mem import.owner entry.imports_used then
                      Some (import.owner, import.interface_hash)
                    else None)
                  syntax.module_interfaces )
          else None)
        syntax.module_interfaces
    in
    let rules = List.filter (fun lemma -> visible_rule syntax subject lemma.declaration) theorems in
    let entries =
      lazy
        (let environment =
           Marshal.to_string
             ( Lazy.force standard_source,
               syntax.prelude_digest,
               dependencies,
               rules,
               observed,
               certified,
               subject )
             [ Marshal.No_sharing ]
         in
         match Hashtbl.find_opt cache.entries environment with
         | Some table -> table
         | None ->
             let table = Hashtbl.create 16 in
             Hashtbl.add cache.entries environment table;
             table)
    in
    fun context goal ->
      if Smt.certificate_mode () || dependencies = [] then establish context goal
      else
        let entries = Lazy.force entries in
        let key =
          Marshal.to_string
            (List.map (observe observed) context, observe observed goal)
            [ Marshal.No_sharing ]
        in
        match Hashtbl.find_opt entries key with
        | Some rule ->
            cache.hits <- cache.hits + 1;
            Some rule
        | None ->
            let before = Smt.query_count () in
            let result = establish context goal in
            if before = Smt.query_count () then
              Option.iter (fun rule -> Hashtbl.replace entries key rule) result;
            result

  let verify_program ?cache normalized =
    let p = Cbpv.readback normalized in
    let standard_source = lazy (Modules.read (standard_theory_file ())) in
    let base = standard_theory ~source:standard_source () in
    let structural = observations ~normalized p in
    let functions = if (Core.syntax p).theorems = [] then Core.linked p else Core.functions p in
    let solver observed certified theorems subject =
      let establish =
        observation_solver ~contracts:certified observed
          (establish_with (theory_for p ~base ~subject theorems))
        |> unfold_for_proof (inline_calls ~normalized p ~caller:subject)
      in
      match cache with
      | None -> establish
      | Some cache -> solve cache standard_source p theorems observed certified subject establish
    in
    let verify_functions observed certified theorems targets =
      let calls = ref [] and proofs = ref [] in
      let solver = solver observed certified theorems in
      let dependencies label =
        let required = Hashtbl.create 16 in
        let visited = Hashtbl.create 16 in
        let rec mark path name arguments =
          let closed = IntMap.is_empty arguments in
          if not (List.mem name path || (closed && Hashtbl.mem visited name)) then (
            if closed then Hashtbl.add visited name ();
            Hashtbl.replace required name ();
            ignore
              (Vcgen.for_all_calls ~program:p ~unknown:true ~path:(name :: path) ~arguments
                 ~call:(fun path _ callee arguments ->
                   if
                     label = "div"
                     || not
                          (checks_callback_instance (Core.function_by_id p name)
                             (Core.function_by_id p callee))
                   then mark path callee arguments;
                   true)
                 (Cbpv.body normalized name)))
        in
        List.iter
          (fun fn -> if Syntax.requires_check label fn.source then mark [] fn.symbol IntMap.empty)
          functions;
        required
      in
      let terminating_dependencies = dependencies "div" in
      let safe_dependencies = dependencies "trap" in
      let descents = Hashtbl.create 8 in
      let record_descent id valid =
        let previous = Option.value ~default:true (Hashtbl.find_opt descents id) in
        Hashtbl.replace descents id (previous && valid)
      in
      let rec terminating path name arguments =
        let fn = Core.function_by_id p name in
        let allowed = Effect_row.remove (fst Effect_row.div) fn.row in
        let allows_div row = Effect_row.permits_static Effect_row.div ~allowed row in
        let may_block =
          List.exists
            (fun (b : binding) ->
              b.name = "files" && List.mem b.name fn.source.effects
              && not (List.mem_assoc b.name fn.source.instances))
            fn.instances
        in
        if List.mem fn.source.name (Core.syntax p).externals then
          Syntax.requires_check "div" fn.source
        else
          (not (List.mem name path))
          && (not may_block)
          && ((not fn.source.effects_explicit) || not (List.mem "div" fn.source.effects))
          && Vcgen.for_all_calls ~program:p ~unknown:false ~allows_div ~path:(name :: path)
               ~arguments
               ~call:(fun path site callee arguments ->
                 let target = Core.function_by_id p callee in
                 let descends = Hashtbl.find_opt descents site = Some true in
                 if name = callee || (descends && checks_callback_instance fn target) then descends
                 else
                   ((not target.source.effects_explicit)
                    && target.source.effect_tail = None
                    && not (List.mem target.source.name (Core.syntax p).externals)
                   || allows_div (Core.call_effects p site))
                   && terminating path callee arguments)
               (Cbpv.body normalized name)
      in
      let checked = Hashtbl.create 16 and visiting = Hashtbl.create 16 in
      let external_fn fn = List.mem fn.source.name (Core.syntax p).externals in
      let contracts =
        ref (List.filter_map (fun fn -> if external_fn fn then Some fn.symbol else None) functions)
      in
      let rec verify fn =
        if external_fn fn then []
        else if Hashtbl.mem checked fn.symbol || Hashtbl.mem visiting fn.symbol then []
        else (
          Hashtbl.add visiting fn.symbol ();
          let dependencies =
            List.concat_map
              (fun (edge : Core.call_obligation) ->
                if edge.caller = fn.symbol then verify (Core.function_by_id p edge.callee) else [])
              (Core.calls p)
          in
          let termination = Hashtbl.mem terminating_dependencies fn.symbol in
          let checks = Hashtbl.mem safe_dependencies fn.symbol in
          let recursive =
            termination
            && List.exists
                 (fun (edge : Core.call_obligation) ->
                   edge.caller = fn.symbol && edge.callee = fn.symbol)
                 (Core.calls p)
          in
          let generate recursion =
            let local_calls = ref [] and local_proofs = ref [] in
            let goals =
              Smt.with_purpose fn.source.name (fun () ->
                  prove_function ~normalized ~observed ~establish:(solver fn.source.name)
                    ~termination ~checks ~recursion ~on_descent:record_descent
                    ~on_call:(fun (term : term) valid ->
                      local_calls := (term.id, valid) :: !local_calls)
                    ~on_proof:(fun (claim : term) valid ->
                      local_proofs := (claim.id, valid) :: !local_proofs)
                    ~theorems ~contracts:!contracts p fn)
            in
            let goals =
              if Syntax.requires_check "div" fn.source then
                let finite = terminating [] fn.symbol IntMap.empty in
                let vc = Vcgen.sequent fn.source.name "call graph termination" [] (B finite) in
                goals @ [ make_evidence vc (if finite then Some Proof_rule.Termination else None) ]
              else goals
            in
            (goals, !local_calls, !local_proofs)
          in
          (* Evidence depending on a provisional recursive contract is admitted
           only after closing the entire induction. On failure regenerate the
           independent call/claim checks without the induction hypothesis. *)
          let goals, sites, claims = generate recursive in
          let goals, sites, claims =
            if recursive && not (List.for_all proved goals) then generate false
            else (goals, sites, claims)
          in
          calls := sites @ !calls;
          proofs := claims @ !proofs;
          Hashtbl.remove visiting fn.symbol;
          Hashtbl.add checked fn.symbol ();
          if List.for_all proved goals then contracts := fn.symbol :: !contracts;
          dependencies @ goals)
      in
      let goals = List.concat_map verify targets in
      (goals, !calls, !proofs, !contracts)
    in
    (* Grow an acyclic evidence graph. Each round checks functions using only
       theorems established in the preceding round, then checks theorems using
       those completed function contracts. Failed attempts publish nothing. *)
    let candidates =
      let specs_call_functions =
        List.exists
          (fun fn ->
            List.exists
              (fun t ->
                exists_expression (function Op (`Call _, _) -> true | _ -> false) (expression t))
              (fn.requires @ fn.ensures @ List.map snd fn.operation_conditions))
          functions
      in
      List.filter
        (fun fn ->
          ((Core.syntax p).theorems <> []
          || Core.proofs p <> []
          || Core.observes_storage fn || specs_call_functions)
          && observer_header ~unconditional:false fn
          && not (List.mem fn.symbol structural))
        functions
    in
    let observed certified =
      List.sort_uniq compare (structural @ List.map (fun fn -> fn.symbol) certified)
    in
    let rec bootstrap certified theorems evidence =
      let independent, _, _, verified =
        verify_functions (observed certified) certified theorems candidates
      in
      let rec complete path symbol =
        List.mem symbol path
        || List.mem symbol verified
           && List.for_all
                (fun (goal : evidence) -> goal.subject <> symbol.spelling || proved goal)
                independent
           && List.for_all
                (fun (edge : Core.call_obligation) ->
                  edge.caller <> symbol || complete (symbol :: path) edge.callee)
                (Core.calls p)
      in
      let added =
        List.filter
          (fun fn ->
            complete [] fn.symbol
            && not (List.exists (fun before -> before.symbol = fn.symbol) certified))
          candidates
      in
      let certified = certified @ added in
      let checked, available =
        theorem_checker ~contracts:certified ~defer:true ~base ~observed:(observed certified) p
          (Core.syntax p).theorems
      in
      let new_theorems =
        List.filter
          (fun lemma ->
            not
              (List.exists
                 (fun before -> before.declaration.theorem_name = lemma.declaration.theorem_name)
                 theorems))
          available
      in
      let independent =
        if added = [] then []
        else
          List.filter
            (fun (e : evidence) ->
              List.exists
                (fun fn -> fn.source.name = e.subject && List.mem fn.symbol verified)
                functions)
            independent
      in
      let checked =
        List.filter
          (fun (e : evidence) ->
            List.exists (fun lemma -> lemma.declaration.theorem_name = e.subject) new_theorems)
          checked
      in
      let evidence = evidence @ independent @ checked in
      if added = [] && new_theorems = [] then (certified, evidence)
      else bootstrap certified (theorems @ new_theorems) evidence
    in
    let certified, independent = if candidates = [] then ([], []) else bootstrap [] [] [] in
    let observed = observed certified in
    let theorem_goals, theorems =
      theorem_checker ~contracts:certified ~base ~observed p (Core.syntax p).theorems
    in
    let goals, calls, proofs, _ = verify_functions observed certified theorems functions in
    let independent =
      List.map (fun e -> { e with goal = "independent observer: " ^ e.goal }) independent
    in
    ( source_sorts normalized p,
      independent @ goals @ theorem_goals,
      calls,
      proofs,
      solver observed certified theorems )
end

let verify_program ?cache p = Proof_cache.verify_program ?cache (Cbpv.normalize p)

let run_normalized_with_calls ?cache p =
  let (sorts, goals, calls, proofs, solver), requests =
    Smt.trace (fun () -> Proof_cache.verify_program ?cache p)
  in
  ({ goals; sorts; requests }, calls, proofs, solver)

let run_with_calls ?cache p = run_normalized_with_calls ?cache (Cbpv.normalize p)

let run_incremental cache p =
  Smt.with_cache (fun () ->
      let report, _, _, _ = run_with_calls ~cache p in
      report)

let run p =
  Smt.with_cache (fun () ->
      let report, _, _, _ = run_with_calls p in
      report)

(* Assignment notes identify candidate updates in the loop, including
   other branches. Binder IDs keep shadowed variables out of the notes. *)
let assignment_notes condition body =
  let rec variables ids term =
    match term.node with
    | Variable b -> IntSet.add b.uid ids
    | _ -> List.fold_left variables ids (Core.children term)
  in
  let ids = variables IntSet.empty condition in
  let rec writes statements =
    List.concat_map
      (fun (s : Cbpv.statement) ->
        match s.operation with
        | Set (b, rhs) when IntSet.mem b.uid ids ->
            [
              ( s.span,
                Printf.sprintf "note: loop assignment: %s := %s" b.name
                  (Core.diagnostic_term (Cbpv.origin rhs)) );
            ]
        | Branch (_, a, b) -> writes a @ writes b
        | Loop (_, _, _, body)
        | Region (_, None, body)
        | Region (_, Some _, body)
        | Lend (_, Storage.Whole _, body)
        | Lend (_, Storage.Split (_, _, _), body)
        | Lend (_, Storage.Focus (_, _), body) ->
            writes body
        | _ -> [])
      statements
  in
  writes body

let scalar_value bindings (binding : binding) =
  match IntMap.find_opt binding.uid bindings with
  | Some value -> (
      match normalize value with
      | N number -> Some (Z.to_string number)
      | B boolean -> Some (string_of_bool boolean)
      | _ -> None)
  | None -> None

let proof_diagnostic outcome { condition; site; domain; bindings } =
  let what, phase, labels =
    match site with
    | Entry -> ("loop invariant", " on entry", [])
    | Preservation body ->
        ("loop invariant", " after a loop iteration", assignment_notes condition body)
    | Postcondition -> ("postcondition", "", [])
    | Failure_postcondition -> ("failure postcondition", "", [])
    | Operation_boundary op -> ("outgoing request of " ^ op, "", [])
    | Operation_request op -> ("request of " ^ op, "", [])
    | Operation_response op -> ("response of " ^ op, "", [])
    | Missing_evidence label | Handler_contract label -> (label, "", [])
    | Closure_termination ->
        ( "termination of a closure",
          "",
          [ (condition.span, "cyclic delayed call needs a well-founded decrease") ] )
    | Closure_safety -> ("runtime check in a closure", "", [])
    | Assertion -> ("assertion", "", [])
    | Evaluation -> ("runtime check", "", [])
    | Requirement _ -> ("precondition", "", [])
    | Proof_step label -> (label, "", [])
  in
  let original = Core.diagnostic_term condition in
  let actual = Core.diagnostic_term ~value:(scalar_value bindings) condition in
  let notes = if actual = original || domain then [] else [ "instantiated: " ^ actual ] in
  let notes =
    match (site, outcome, condition.node) with
    | Postcondition, Diagnostic.Disproved, Binary (_, { node = Variable result; _ }, _)
    | Postcondition, Diagnostic.Disproved, Binary (_, _, { node = Variable result; _ }) -> (
        match scalar_value bindings result with
        | Some value -> ("returned: " ^ result.name ^ " = " ^ value) :: notes
        | None -> notes)
    | _ -> notes
  in
  let notes =
    match outcome with
    | Diagnostic.Disproved -> notes @ [ "result: false" ]
    | Timeout -> notes @ [ "solver time limit reached" ]
    | _ -> notes
  in
  let message =
    Printf.sprintf "%s%s %s%s: %s" what
      (if domain && site <> Evaluation then " domain" else "")
      (if outcome = Diagnostic.Disproved then "is false" else "unproved")
      phase original
  in
  let code =
    match site with
    | Requirement _ -> "E2001"
    | Entry | Preservation _ -> "E2201"
    | Assertion -> "E2301"
    | Proof_step _ -> "E2401"
    | Evaluation | Closure_safety -> "E2501"
    | Postcondition | Failure_postcondition | Operation_boundary _ -> "E2101"
    | Closure_termination -> "E2601"
    | Missing_evidence _ | Handler_contract _ | Operation_request _ | Operation_response _ ->
        "E2701"
  in
  Diagnostic.make ~labels ~notes code condition.span outcome message

let proof_diagnostics program report =
  let diagnostic goal =
    match goal.origin with
    | Some origin -> proof_diagnostic goal.outcome origin
    | None ->
        let span =
          List.find_map
            (fun fn -> if fn.source.name = goal.subject then Some fn.source.span else None)
            (Core.functions program)
          |> Option.value ~default:Diagnostic.nowhere
        in
        Diagnostic.make "E2601" span goal.outcome goal.goal
  in
  List.filter_map (fun goal -> if proved goal then None else Some (diagnostic goal)) report.goals
  |> List.sort_uniq compare

let call_diagnostic program (edge : Core.call_obligation) failed =
  let callee = Core.function_by_id program edge.callee in
  let source, outcome = failed in
  let diagnostic = proof_diagnostic outcome source in
  let args = List.map (fun argument -> Core.diagnostic_term argument) edge.arguments in
  let call = Printf.sprintf "call: %s(%s)" edge.callee.spelling (String.concat ", " args) in
  let arguments =
    List.map2
      (fun (formal : binding) actual ->
        let value = Option.value (scalar_value source.bindings formal) ~default:actual in
        Printf.sprintf "argument: %s = %s" formal.name value)
      callee.parameters args
  in
  let dimensions =
    List.filter_map
      (fun (dimension : binding) ->
        Option.map
          (Printf.sprintf "inferred: %s = %s" dimension.name)
          (scalar_value source.bindings dimension))
      callee.dimensions
  in
  let call_site, label =
    match edge.arguments with
    | argument :: _ when argument.span.file = "<argument>" ->
        (argument.span, "command-line call to " ^ edge.callee.spelling ^ " rejected")
    | _ ->
        ( edge.at,
          Printf.sprintf "call to %s has an unproved precondition; execution rejected"
            edge.callee.spelling )
  in
  let excerpt = Option.to_list (Diagnostic.excerpt source.condition.span) in
  {
    diagnostic with
    notes = excerpt @ (call :: arguments) @ dimensions @ diagnostic.notes;
    labels = [ (call_site, label) ];
  }

(* The admission token has no public constructor. Only this module can join
   path evidence to a checked program. Source positions are diagnostic data. *)
module Admission : sig
  type t

  val check : ?on_reject:(Diagnostic.t -> unit) -> ?development:bool -> Core.t -> t * report Lazy.t
  val verify_open : ?on_reject:(Diagnostic.t -> unit) -> Core.t -> t * report Lazy.t
  val normalized : t -> Cbpv.t
  val executable : t -> Cbpv.t

  val check_normalized :
    ?on_reject:(Diagnostic.t -> unit) -> ?development:bool -> Cbpv.t -> t * report Lazy.t

  val closed : t -> Core.t
  val checked : t -> Core.t
  val requests : t -> Smt.request list
end = struct
  type t = Admitted of Cbpv.t * Smt.request list

  let normalized (Admitted (p, _)) = p
  let checked admitted = Cbpv.readback (normalized admitted)
  let requests (Admitted (_, requests)) = requests

  let require_closed p =
    if (Cbpv.syntax p).assumptions <> [] || (Cbpv.syntax p).externals <> [] then
      Diagnostic.error Diagnostic.nowhere "conditional module requires a verified link";
    p

  let executable admitted = require_closed (normalized admitted)
  let closed admitted = Cbpv.readback (executable admitted)

  let verify_normalized ?(on_reject = fun _ -> ()) ?(require_effect_guarantees = false) normalized =
    let p = Cbpv.readback normalized in
    let reject (diagnostic : Diagnostic.t) =
      on_reject diagnostic;
      Diagnostic.error diagnostic.primary "%s" (Diagnostic.message_text diagnostic)
    in
    let established at what outcomes =
      match outcomes with
      | [] -> false
      | _ when List.mem Unproved outcomes -> false
      | _ -> (
          match List.find_map (function Blocked failure -> Some failure | _ -> None) outcomes with
          | Some failure ->
              let diagnostic = proof_diagnostic Diagnostic.Blocked failure in
              let label = "note: " ^ what ^ " depends on this invariant; execution rejected" in
              reject { diagnostic with labels = diagnostic.labels @ [ (at, label) ] }
          | None -> true)
    in
    let verification = lazy (Smt.with_cache (fun () -> run_normalized_with_calls normalized)) in
    let results id outcomes =
      List.filter_map (fun (site, valid) -> if site = id then Some valid else None) outcomes
    in
    let proof (obligation : Core.proof_obligation) =
      let report, _, proofs, _ = Lazy.force verification in
      if not (established obligation.at "have claim" (results obligation.claim.id proofs)) then
        let outcome =
          List.find_map
            (fun goal ->
              match goal.origin with
              | Some origin
                when (not (proved goal)) && origin.condition.span = obligation.claim.span ->
                  Some goal.outcome
              | _ -> None)
            report.goals
          |> Option.value ~default:Diagnostic.Unknown
        in
        reject
          (Diagnostic.make "E2401" obligation.at outcome
             "have claim is unproved; execution rejected")
    in
    let call (obligation : Core.call_obligation) =
      let report, calls, _, solver = Lazy.force verification in
      let failed = ref None in
      let establish = solver (Core.function_by_id p obligation.caller).source.name in
      let established =
        match results obligation.call_id calls with
        | _ :: _ as outcomes ->
            established obligation.at ("call to " ^ obligation.callee.spelling) outcomes
        | [] ->
            (* Calls inside closures and quantifiers may have no symbolic execution
               path. Require a direct proof in the lexical context in that case. *)
            let callee, env = call_substitution p obligation in
            let context = List.map expression obligation.context in
            if
              List.exists
                (fun (b : binding) -> match b.typ with Storage _ -> true | _ -> false)
                callee.parameters
            then callee.requires = [] || List.exists (fun fact -> normalize fact = B false) context
            else
              let translate term =
                contract_expression ~reduce:false ~entry:env env (expression term)
              in
              requirements ~subject:obligation.caller.spelling ~site:obligation.call_id
                ~bindings:env ~translate context callee
              |> List.for_all (fun vc ->
                     let solved, timed_out = solve_vc establish vc in
                     if Option.is_some solved then true
                     else (
                       failed :=
                         Option.map
                           (fun source ->
                             (source, if timed_out then Diagnostic.Timeout else Unknown))
                           vc.origin;
                       false))
      in
      if not established then (
        if Option.is_none !failed then
          failed :=
            List.find_map
              (fun goal ->
                match goal.origin with
                | Some ({ site = Requirement id; _ } as source)
                  when id = obligation.call_id && not (proved goal) ->
                    Some (source, goal.outcome)
                | _ -> None)
              report.goals;
        match !failed with
        | Some failure -> reject (call_diagnostic p obligation failure)
        | None -> (
            let callee, bindings = call_substitution p obligation in
            match callee.requires with
            | condition :: _ ->
                let source =
                  { site = Requirement obligation.call_id; condition; domain = false; bindings }
                in
                reject (call_diagnostic p obligation (source, Diagnostic.Unknown))
            | [] ->
                Diagnostic.error obligation.at
                  "call to %s has an unproved precondition; execution rejected"
                  obligation.callee.spelling))
    in
    let safety (goal : Core.safety_obligation) =
      let _, _, proofs, solver = Lazy.force verification in
      let outcomes = results goal.proposition.id proofs in
      let valid, timed_out =
        match outcomes with
        | [] ->
            let fn = Core.function_by_id p goal.caller in
            let dimensions =
              List.map (fun b -> Op (`Dimension, [ V (b.uid, b.typ) ])) fn.dimensions
            in
            let context = dimensions @ List.map expression goal.context in
            let vc =
              Vcgen.sequent
                ~origin:(obligation ~domain:true Evaluation goal.proposition)
                fn.source.name goal.reason context (expression goal.proposition)
            in
            let solved, timed_out = solve_vc (solver fn.source.name) vc in
            (Option.is_some solved, timed_out)
        | _ -> (established goal.at goal.reason outcomes, false)
      in
      if not valid then
        reject
          (Diagnostic.make "E2501" goal.at
             (if timed_out then Diagnostic.Timeout else Unknown)
             (goal.reason ^ " is unproved; execution rejected"))
    in
    let (), requests =
      Smt.trace (fun () ->
          (if require_effect_guarantees then
             let required label =
               List.fold_left
                 (fun required fn ->
                   if Syntax.requires_check label fn.source then
                     Core.reachable p ~entry:fn.source.name
                     |> List.fold_left
                          (fun required dep -> StringSet.add dep.source.name required)
                          required
                   else required)
                 StringSet.empty (Core.functions p)
             in
             let termination = required "div" and safety = required "trap" in
             if not (StringSet.is_empty termination && StringSet.is_empty safety) then
               let report, _, _, _ = Lazy.force verification in
               let relevant goal =
                 match goal_kind goal with
                 | "runtime_check" -> StringSet.mem goal.subject safety
                 | "termination" -> StringSet.mem goal.subject termination
                 | _ -> false
               in
               match
                 proof_diagnostics p { report with goals = List.filter relevant report.goals }
               with
               | first :: _ -> reject first
               | [] -> ());
          (let report, _, _, _ = Lazy.force verification in
           List.iter
             (fun goal ->
               match goal.origin with
               | Some
                   ({
                      site =
                        ( Operation_request _ | Operation_response _ | Missing_evidence _
                        | Handler_contract _ | Closure_termination | Closure_safety );
                      _;
                    } as origin)
                 when not (proved goal) ->
                   reject (proof_diagnostic goal.outcome origin)
               | _ -> ())
             report.goals);
          List.iter
            (fun (at, symbol) ->
              let report, _, _, _ = Lazy.force verification in
              let dependencies = Core.reachable p ~entry:symbol.spelling in
              let subjects = List.map (fun fn -> fn.source.name) dependencies in
              let failures =
                List.filter
                  (fun goal -> List.mem goal.subject subjects && not (proved goal))
                  report.goals
              in
              if failures <> [] then
                reject
                  (Diagnostic.make "E2501" at Diagnostic.Unknown
                     ("total callback contract for " ^ symbol.spelling
                    ^ " is unproved; execution rejected")))
            (Core.callback_contracts p);
          List.iter
            (fun (id, at) ->
              let _, _, proofs, _ = Lazy.force verification in
              if not (established at "record construction" (results id proofs)) then
                reject
                  (Diagnostic.make "E2401" at Diagnostic.Unknown
                     "record invariant is unproved; construction rejected"))
            (Core.constructions p);
          List.iter proof (Core.proofs p);
          List.iter
            (fun (edge : Core.call_obligation) ->
              Smt.with_purpose ("admit call " ^ edge.callee.spelling) (fun () -> call edge))
            (Core.calls p);
          List.iter
            (fun (goal : Core.safety_obligation) ->
              Smt.with_purpose goal.reason (fun () -> safety goal))
            (Core.obligations p))
    in
    ( Admitted (normalized, requests),
      lazy
        (let report, _, _, _ = Lazy.force verification in
         report) )

  let verify_open ?on_reject p = verify_normalized ?on_reject (Cbpv.normalize p)

  let check_normalized ?on_reject ?(development = false) p =
    verify_normalized ?on_reject ~require_effect_guarantees:(not development) (require_closed p)

  let check ?on_reject ?development p = check_normalized ?on_reject ?development (Cbpv.normalize p)
end

let admit p = fst (Admission.check p)

let rec expression_json = function
  | Closure (source, value) ->
      `List [ `String "closure-source"; `Int source.id; expression_json value ]
  | N n -> `List [ `String "number"; `String (Z.to_string n) ]
  | B b -> `List [ `String "bool"; `Bool b ]
  | V (id, typ) -> `List [ `String "variable"; `Int id; `String (Core.type_name typ) ]
  | Unknown id -> `List [ `String "unknown"; `Int id ]
  | Gather (a, i) -> `List [ `String "gather"; expression_json a; expression_json i ]
  | Op (name, args) -> `List (`String (Proof_symbol.name name) :: List.map expression_json args)

let rec derivation_json proof =
  let children steps = [ ("steps", `List (List.map derivation_json steps)) ] in
  let premise (goal, proof) =
    `Assoc [ ("goal", expression_json goal); ("proof", derivation_json proof) ]
  in
  let details =
    match proof with
    | Proof_rule.Generalization step ->
        [
          ("variable", expression_json step.variable);
          ("term", expression_json step.term);
          ("strengthened", expression_json step.strengthened);
          ("proof", derivation_json step.proof);
        ]
    | Proof_rule.Instance step ->
        [
          ("arguments", `List (List.map expression_json step.arguments));
          ("conclusion", expression_json step.conclusion);
          ("premises", `List (List.map premise step.premises));
        ]
    | Scheme step ->
        [
          ("definition", Option.fold ~none:`Null ~some:(fun s -> `String s) step.definition);
          ("predicate", expression_json step.predicate);
          ("measure", expression_json step.measure);
          ("generalized", `List (List.map expression_json step.generalized));
          ("proof", derivation_json step.proof);
        ]
    | Proof_rule.Local_fact step ->
        [
          ("source", expression_json step.source);
          ("conclusion", expression_json step.conclusion);
          ("premises", `List (List.map premise step.premises));
        ]
    | Split { goal; condition; yes; no } ->
        [
          ("goal", expression_json goal);
          ("condition", expression_json condition);
          ("yes", derivation_json yes);
          ("no", derivation_json no);
        ]
    | Rewrite step ->
        [
          ("theorem", `String step.theorem);
          ("before", expression_json step.before);
          ("after", expression_json step.after);
          ("branch", `List (List.map expression_json step.branch));
          ("premises", `List (List.map premise step.premises));
        ]
    | Contextual (before, after) ->
        [ ("before", expression_json before); ("after", expression_json after) ]
    | Linear_arithmetic digest -> [ ("query", `String digest) ]
    | Chain steps | Congruence steps -> children steps
    | Subgoals (outer, steps) -> ("conclusion", derivation_json outer) :: children steps
    | _ -> []
  in
  `Assoc (("rule", `String (Proof_rule.name proof)) :: details)

let success report = List.for_all proved report.goals
let rules_version = "l-rules-92"

let sort_json (id, sort) =
  let dimension = function
    | Known n -> `List [ `String "known"; `String (Z.to_string n) ]
    | Symbol (uid, name) -> `List [ `String "symbol"; `Int uid; `String name ]
    | Dynamic uid -> `List [ `String "dynamic"; `Int uid ]
  in
  let shape = function
    | Array (_, dimensions) -> `List (List.map dimension dimensions)
    | _ -> `Null
  in
  let access =
    match sort.access with
    | None -> `Null
    | Some Scalar_index -> `String "scalar"
    | Some (Coordinate rank) -> `List [ `String "coordinate"; `Int rank ]
    | Some (Index_array ds) -> `List [ `String "gather"; `List (List.map dimension ds) ]
  in
  `Assoc
    [
      ("id", `Int id);
      ("type", `String (Core.type_name sort.result_type));
      ("shape", shape sort.result_type);
      ("index", access);
    ]

let module_evidence p report =
  let syntax = Core.syntax p in
  let interfaces = syntax.module_interfaces in
  let lookup owner =
    List.find (fun (entry : Syntax.module_interface) -> entry.owner = owner) interfaces
  in
  let evidence = Hashtbl.create 16 in
  List.map
    (fun (entry : Syntax.module_interface) ->
      let belongs subject = List.assoc_opt subject syntax.module_origins = Some entry.source_file in
      let goals = List.filter (fun (goal : evidence) -> belongs goal.subject) report.goals in
      let dependencies =
        List.map (fun name -> (name, (lookup name).interface_hash)) entry.imports_used
      in
      let proof_inputs =
        List.map
          (fun (goal : evidence) ->
            ( goal.subject,
              goal.goal,
              goal.dependencies,
              goal.rule,
              goal.assumptions,
              goal.proposition ))
          goals
      in
      let evidence_hash =
        Modules.digest
          ( rules_version,
            syntax.prelude_digest,
            entry.interface_hash,
            entry.implementation_hash,
            dependencies,
            proof_inputs )
      in
      let linked_hash =
        Modules.digest (evidence_hash, List.map (Hashtbl.find evidence) entry.imports_used)
      in
      Hashtbl.add evidence entry.owner linked_hash;
      let names items = `List (List.map (fun name -> `String name) items) in
      `Assoc
        [
          ("module", `String entry.owner);
          ("source", `String entry.source_file);
          ("signature", Option.fold ~none:`Null ~some:(fun name -> `String name) entry.ascription);
          ("interface_hash", `String entry.interface_hash);
          ("implementation_hash", `String entry.implementation_hash);
          ("evidence_hash", `String evidence_hash);
          ("linked_hash", `String linked_hash);
          ("dependencies", `Assoc (List.map (fun (name, hash) -> (name, `String hash)) dependencies));
          ("functions", names (List.filter belongs syntax.module_exports));
          ( "theorems",
            names
              (List.filter_map
                 (fun (lemma : Syntax.theorem) ->
                   if lemma.public_ && belongs lemma.theorem_name then Some lemma.theorem_name
                   else None)
                 syntax.theorems) );
          ("goals", `Int (List.length goals));
          ("unproved", `Int (List.length (List.filter (fun goal -> not (proved goal)) goals)));
        ])
    interfaces

let admitted_json admitted report =
  let p = Admission.checked admitted in
  let extra =
    if success report then []
    else [ ("diagnostics", `List (List.map Diagnostic.json (proof_diagnostics p report))) ]
  in
  let report_json fields = `Assoc (extra @ fields) in
  report_json
    [
      ("schema_version", `Int 1);
      ("rules_version", `String rules_version);
      ("conditional", `Bool ((Core.syntax p).assumptions <> []));
      ( "assumptions",
        `Assoc (List.map (fun (owner, hash) -> (owner, `String hash)) (Core.syntax p).assumptions)
      );
      ("module_interfaces", `List (module_evidence p report));
      ( "record_invariants",
        `List
          (List.map
             (fun (rule : Core.record_invariant) ->
               `Assoc
                 [ ("type", `String rule.record); ("clauses", `Int (List.length rule.clauses)) ])
             (Core.record_invariants p)) );
      ( "smt_requests",
        `List (List.map Smt.request_json (report.requests @ Admission.requests admitted)) );
      ("source_sorts", `List (List.map sort_json (IntMap.bindings report.sorts)));
      ( "theorem_interfaces",
        `List
          (List.map
             (fun (t : Syntax.theorem) ->
               `Assoc
                 [
                   ("name", `String t.theorem_name);
                   ("rewrite", `Bool t.rewrite);
                   ("type_parameters", `List (List.map (fun n -> `String n) t.type_parameters));
                   ("dimensions", `List (List.map (fun n -> `String n) t.dimensions));
                 ])
             (Core.syntax p).theorems) );
      ( "handler_contracts",
        `List
          (List.map
             (fun (id, h) ->
               `Assoc
                 [
                   ("instance", `Int id);
                   ("state", Option.fold ~none:`Null ~some:(fun b -> `String b.name) h.private_state);
                   ( "invariants",
                     `List
                       (List.map
                          (fun goal -> expression_json (expression goal))
                          h.handler_invariants) );
                   ( "answer",
                     Option.fold ~none:`Null
                       ~some:(fun (_, goal) -> expression_json (expression goal))
                       h.answer_condition );
                 ])
             (Core.handler_contracts p)) );
      ( "effect_interfaces",
        `List
          (List.map
             (fun (d : Syntax.effect_decl) ->
               `Assoc
                 [
                   ("family", `String d.effect_name);
                   ( "state",
                     Option.fold ~none:`Null
                       ~some:(fun (name, sort) ->
                         `Assoc
                           [
                             ("name", `String name); ("type", `String (Core.type_name (Scalar sort)));
                           ])
                       d.protocol_state );
                   ("type_parameters", `List (List.map (fun name -> `String name) d.parameters));
                   ( "operations",
                     `List
                       (List.map
                          (fun (op : Syntax.effect_operation) ->
                            let contract =
                              List.assoc_opt (d.effect_name, op.operation)
                                (Core.operation_contracts p)
                            in
                            let predicate term = expression_json (expression term) in
                            `Assoc
                              [
                                ("operation", `String op.operation);
                                ( "protocol",
                                  `String (if Option.is_none op.response then "never" else "once")
                                );
                                ( "request_condition",
                                  Option.fold ~none:`Null ~some:predicate
                                    (Option.bind contract (fun c ->
                                         Option.map snd c.request_condition)) );
                                ( "response_condition",
                                  Option.fold ~none:`Null ~some:predicate
                                    (Option.bind contract (fun c ->
                                         Option.map (fun (_, _, goal) -> goal) c.response_condition))
                                );
                                ( "modifies",
                                  match op.footprint with
                                  | Syntax.Unspecified -> `Null
                                  | Syntax.Readonly -> `List []
                                  | Syntax.Request_storage -> `List [ `String "request" ] );
                              ])
                          d.operations) );
                 ])
             (Core.syntax p).effect_declarations) );
      ( "opaque_records",
        `List
          (List.filter_map
             (fun (r : Syntax.record_decl) ->
               if r.opaque_ then Some (`String r.record_name) else None)
             (Core.syntax p).records) );
      ( "opaque_sums",
        `List
          (List.filter_map
             (fun (d : Syntax.sum_decl) -> if d.opaque_ then Some (`String d.sum_name) else None)
             (Core.syntax p).sums) );
      ( "module_refinements",
        `List
          (List.map
             (fun (public, implementation) ->
               `Assoc [ ("public", `String public); ("implementation", `String implementation) ])
             (Core.syntax p).module_refinements) );
      ( "source_fingerprint",
        `String
          (Digest.to_hex (Digest.string (Marshal.to_string (Core.syntax p) [ Marshal.No_sharing ])))
      );
      ("certificate_checked", `Bool false);
      ( "operation_contracts",
        `List
          (List.concat_map
             (fun (fn : Core.function_decl) ->
               List.map
                 (fun ((((instance : binding), operation), binder), condition) ->
                   `Assoc
                     [
                       ("function", `String fn.source.name);
                       ("instance", `String instance.name);
                       ("operation", `String operation);
                       ("binder", `String binder.name);
                       ("payload", `String (Core.type_name binder.typ));
                       ("condition", expression_json (expression condition));
                     ])
                 fn.operation_conditions)
             (Core.functions p)) );
      ("status", `String (if success report then "proved (trusted backend)" else "unproved"));
      ( "safety",
        `Assoc
          [
            ("status", `String "admitted with runtime guards");
            ("guards", `List (List.map (fun (g : Core.guard) -> `String g.reason) (Core.guards p)));
            ( "static_obligations",
              `List
                (List.map
                   (fun (goal : Core.safety_obligation) ->
                     `Assoc
                       [
                         ("kind", `String goal.reason);
                         ("caller", `String goal.caller.spelling);
                         ("claim", `String (Core.term_string goal.proposition));
                         ("status", `String "established");
                       ])
                   (Core.obligations p)
                @ List.map
                    (fun (goal : Core.call_obligation) ->
                      `Assoc
                        [
                          ("kind", `String "call preconditions");
                          ("caller", `String goal.caller.spelling);
                          ("callee", `String goal.callee.spelling);
                          ("status", `String "established");
                        ])
                    (Core.calls p)
                @ List.map
                    (fun (goal : Core.proof_obligation) ->
                      `Assoc
                        [
                          ("kind", `String "erased have claim");
                          ("caller", `String goal.caller.spelling);
                          ("claim", `String (Core.term_string goal.claim));
                          ("status", `String "established");
                        ])
                    (Core.proofs p)) );
          ] );
      ( "trusted",
        `List
          (List.map
             (fun s -> `String s)
             [ "frontend"; "admission checker"; "runtime"; "primitive implementations" ]) );
      ( "modules",
        `List
          (List.map
             (fun (file, digest) ->
               `Assoc [ ("file", `String file); ("source_digest", `String digest) ])
             (Core.syntax p).source_files) );
      ( "goals",
        `List
          (List.map
             (fun e ->
               let details =
                 if proved e then []
                 else
                   [ ("outcome", `String (Diagnostic.outcome_name e.outcome)) ]
                   @
                   match e.origin with
                   | None -> []
                   | Some source -> [ ("location", Diagnostic.span_json source.condition.span) ]
               in
               `Assoc
                 (details
                 @ [
                     ("subject", `String e.subject);
                     ("goal", `String e.goal);
                     ("kind", `String (goal_kind e));
                     ("domain", `Bool (Option.fold ~none:false ~some:(fun o -> o.domain) e.origin));
                     ("status", `String (status_name e));
                     ("rule", `String (rule_name e));
                     ("derivation", Option.fold ~none:`Null ~some:derivation_json e.rule);
                     ("assumptions", `List (List.map expression_json e.assumptions));
                     ("proposition", expression_json e.proposition);
                     ("dependencies", `List (List.map (fun d -> `String d) e.dependencies));
                   ]))
             report.goals) );
    ]

let json p report = admitted_json (fst (Admission.verify_open p)) report

let replay p recorded =
  match recorded with
  | `Assoc fields when List.assoc_opt "rules_version" fields = Some (`String rules_version) -> (
      match Admission.verify_open p with
      | admitted, report ->
          let current = Lazy.force report in
          success current && admitted_json admitted current = recorded
      | exception Diagnostic.Error _ -> false)
  | _ -> false
