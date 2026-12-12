open Core
module IntMap = Map.Make (Int)
module IntSet = Set.Make (Int)

type expression =
  | N of Z.t
  | B of bool
  | V of int * typ
  (* Only a collection of indices constructs a new array with the index shape.
     The named "index" operation reads one element at a scalar or tuple coordinate. *)
  | Gather of expression * expression
  | Op of string * expression list
  (* Keep the checked body for source-domain checks after value normalization. *)
  | Closure of term * expression
  | Unknown of int

type evidence = {
  subject : string;
  goal : string;
  status : string;
  rule : string;
  dependencies : string list;
  assumptions : expression list;
  proposition : expression;
}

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

type report = { goals : evidence list; sorts : source_sort IntMap.t }
type match_arm = { tag : string; binder : (int * typ) option; arm_body : expression }

let match_expression = function
  | Op ("match-sum", Op (nominal, []) :: subject :: arms) -> Some (Some nominal, subject, arms)
  | Op ("match-result", subject :: arms) -> Some (None, subject, arms)
  | _ -> None

let match_arms arms =
  List.map
    (function
      | Op ("sum-arm", [ Op (tag, []); body ]) -> { tag; binder = None; arm_body = body }
      | Op ("sum-arm", [ Op (tag, []); V (id, typ); body ]) ->
          { tag; binder = Some (id, typ); arm_body = body }
      | _ -> invalid_arg "invalid proof match arm")
    arms

let constructor_expression nominal tag payload =
  match nominal with
  | Some name -> Op ("variant", Op (name, []) :: Op (tag, []) :: payload)
  | None -> Op (tag, payload)

let constructor_payload nominal = function
  | Op ("variant", Op (name, []) :: Op (tag, []) :: payload) when nominal = Some name ->
      Some (tag, payload)
  | Op ((("Ok" | "Err") as tag), [ payload ]) when nominal = None -> Some (tag, [ payload ])
  | _ -> None

let rec shape_independent_type = function
  | Array _ -> false
  | Product fields -> List.for_all shape_independent_type fields
  | Record (_, _, _, fields) -> List.for_all (fun (_, typ) -> shape_independent_type typ) fields
  | Result (yes, no) -> shape_independent_type yes && shape_independent_type no
  | Sum (_, _, variants) ->
      List.for_all
        (fun (_, payload) -> Option.fold ~none:true ~some:shape_independent_type payload)
        variants
  | _ -> true

let rec expression_type = function
  | Closure (source, _) -> Some source.typ
  | Op ("reverse", [ array ]) -> expression_type array
  | Op ("apply", callback :: _) -> (
      match expression_type callback with Some (Function (_, result)) -> Some result | _ -> None)
  | V (_, typ) -> Some typ
  | N _ -> Some (Scalar Syntax.Integer)
  | B _ -> Some (Scalar Syntax.Bool)
  | Op ("ancestorAt", _) -> Some (Scalar Syntax.Nat)
  | Op ((("foldl" | "foldr") as operation), [ callback; seed; _ ]) -> (
      let accumulator =
        match (operation, callback) with
        | "foldl", Op ("lambda", [ V (_, typ); _; _ ]) | "foldr", Op ("lambda", [ _; V (_, typ); _ ])
          ->
            Some typ
        | _ -> (
            match expression_type callback with
            | Some (Function ([ left; right ], _)) ->
                Some (if operation = "foldr" then right else left)
            | _ -> None)
      in
      (* Each result has the seed's type. Callback parameters can have narrower shapes. *)
      match accumulator with
      | Some typ when shape_independent_type typ -> Some typ
      | _ -> expression_type seed)
  | Op ("rankCallback", [ value ]) -> (
      match expression_type value with Some (Ranked (_, callback)) -> Some callback | _ -> None)
  | Op ("bufferValues", [ V (id, Buffer scalar) ]) when scalar <> Syntax.Unit ->
      Some (Array (Scalar scalar, [ Dynamic id ]))
  | Op ("projection", [ value; N index ]) when Z.fits_int index && Z.sign index >= 0 ->
      let fields =
        match expression_type value with
        | Some (Record (_, _, _, fields)) -> List.map snd fields
        | Some (Product ts) -> ts
        | _ -> []
      in
      List.nth_opt fields (Z.to_int index)
  | Op ("index", [ value; _ ]) -> (
      match expression_type value with Some (Array (element, _)) -> Some element | _ -> None)
  | Gather (value, indices) -> (
      match (expression_type value, expression_type indices) with
      | Some (Array (element, [ _ ])), Some (Array (_, shape)) -> Some (Array (element, shape))
      | _ -> None)
  | Op (("+" | "-" | "*" | "/" | "max" | "min"), args) -> List.find_map expression_type args
  | _ -> None

let product dimensions =
  match dimensions with
  | [] -> N Z.one
  | first :: rest -> List.fold_left (fun size dimension -> Op ("*", [ size; dimension ])) first rest

let axis_permutation rank = function
  | Op ("vector", values) when List.for_all (function N n -> Z.fits_int n | _ -> false) values ->
      let axes = List.map (function N n -> Z.to_int n | _ -> assert false) values in
      if List.sort compare axes = List.init rank Fun.id then Some axes else None
  | _ -> None

let rec array_shape = function
  | Op ("index", [ Op ("vector", first :: rest); _ ])
    when Option.is_some (array_shape first)
         && List.for_all (fun value -> array_shape value = array_shape first) rest ->
      array_shape first
  | (Op (("index" | "apply" | "projection"), _) | V _) as array -> (
      match expression_type array with
      | Some (Array (_, dimensions)) ->
          Some
            (List.mapi
               (fun axis -> function
                 | Known n -> N n
                 | Symbol (id, _) -> V (id, Scalar Syntax.Nat)
                 | Dynamic _ ->
                     if List.length dimensions = 1 then Op ("size", [ array ])
                     else Op ("axis", [ array; N (Z.of_int axis) ]))
               dimensions)
      | _ -> None)
  | Op ("vector", values) -> Some [ N (Z.of_int (List.length values)) ]
  | Op ("iota", [ length ]) -> Some [ length ]
  | Op ("reshape", [ Op ("vector", dimensions); _ ]) -> Some dimensions
  | Op ("tabulate", [ Op ("vector", dimensions); _ ]) -> Some dimensions
  | Op ("transpose", [ array ]) -> Option.map List.rev (array_shape array)
  | Op ("reverse", [ array ]) -> array_shape array
  | Op ("permuteAxes", [ order; array ]) ->
      Option.bind (array_shape array) (fun shape ->
          Option.map (List.map (List.nth shape)) (axis_permutation (List.length shape) order))
  | Op
      ( ("update" | "scatter" | "segmentFill" | "segmentWrite" | "segmentReplace" | "writeRange"),
        array :: _ ) ->
      array_shape array
  | Op ("segment", [ _; _; length ]) -> Some [ length ]
  | Op ("take", [ length; _ ]) -> Some [ length ]
  | Op ("compress", [ _; _ ]) as array -> Some [ Op ("size", [ array ]) ]
  | Op ("drop", [ length; array ]) ->
      Option.map (function [ n ] -> [ Op ("-", [ n; length ]) ] | ds -> ds) (array_shape array)
  | Op ("concat", [ a; b ]) -> (
      match (array_shape a, array_shape b) with
      | Some [ n ], Some [ m ] -> Some [ Op ("+", [ n; m ]) ]
      | _ -> None)
  | Op ("map", [ _; array ]) -> array_shape array
  | Op ("sums", [ array ]) -> array_shape array
  | Op (("grade" | "sort"), [ array ]) -> array_shape array
  | Op ("scanl", [ _; _; array ]) ->
      Option.map (function [ n ] -> [ Op ("+", [ n; N Z.one ]) ] | ds -> ds) (array_shape array)
  | Gather (_, indices) -> array_shape indices
  | Op
      ( ( "+" | "-" | "*" | "/" | "max" | "min" | ">" | ">=" | "<" | "<=" | "eq" | "boolAnd"
        | "boolOr" ),
        args ) ->
      List.find_map array_shape args
  | Op (("toInteger" | "boolNot"), [ array ]) -> array_shape array
  | Op ("if", [ _; yes; no ]) when array_shape yes = array_shape no -> array_shape yes
  | Op ("bufferValues", [ state ]) -> Some [ Op ("bufferLength", [ state ]) ]
  | Op ("values", [ view ]) -> Some [ Op ("viewLength", [ view ]) ]
  | _ -> None

let rec scalar_element = function
  | Op ("apply", _) as value -> (
      match expression_type value with Some (Scalar scalar) -> Some scalar | _ -> None)
  | V (_, Array (Scalar scalar, _)) | V (_, Scalar scalar) -> Some scalar
  | N _ -> Some Syntax.Integer
  | B _ -> Some Syntax.Bool
  | Op ("vector", values) ->
      if List.exists (fun value -> Option.is_some (array_shape value)) values then None
      else List.find_map scalar_element values
  | Op ("iota", _) -> Some Syntax.Nat
  | Op ("grade", _) -> Some Syntax.Nat
  | Op ("ancestorAt", _) -> Some Syntax.Nat
  | Op (("sort" | "reverse"), [ array ]) -> scalar_element array
  | Op ("permuteAxes", [ _; array ]) -> scalar_element array
  | Op (("eq" | ">" | ">=" | "<" | "<=" | "boolAnd" | "boolOr" | "boolNot"), _) -> Some Syntax.Bool
  | Op ("toInteger", _) -> Some Syntax.Integer
  | Op ("map", [ Op ("lambda", [ _; body ]); _ ]) ->
      if array_shape body = None then scalar_element body else None
  | Op ("tabulate", [ _; Op ("lambda", [ _; body ]) ]) ->
      if array_shape body = None then scalar_element body else None
  | Op ("tabulate", [ _; callback ]) -> (
      match expression_type callback with
      | Some (Function ([ _ ], Scalar scalar)) -> Some scalar
      | _ -> None)
  | Op ("reshape", [ _; array ]) | Op (("take" | "drop"), [ _; array ]) -> scalar_element array
  | Op ("compress", [ _; array ]) -> scalar_element array
  | Op ("sums", [ array ]) -> scalar_element array
  | Op (("sum" | "product"), [ array ]) -> scalar_element array
  | Op (("minimum" | "maximum"), [ array ]) -> scalar_element array
  | Op ("scanl", [ Op ("lambda", [ V (_, Scalar scalar); _; _ ]); _; _ ]) -> Some scalar
  | Op ("if", [ _; yes; _ ]) -> scalar_element yes
  | Gather (array, _) | Op ("index", [ array; _ ]) -> (
      match expression_type array with
      | Some (Array (Scalar scalar, _)) -> Some scalar
      | _ -> if Option.is_some (array_shape array) then scalar_element array else None)
  | Op
      ( ( "+" | "-" | "*" | "/" | "max" | "min" | "transpose" | "update" | "scatter" | "segment"
        | "segmentReplace" | "writeRange" | "segmentFill" | "segmentWrite" | "concat" ),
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

let range_condition index length =
  Op ("and", [ Op (">=", [ index; N Z.zero ]); Op ("<", [ index; length ]) ])

let valid_parents parent =
  let index = fresh_symbol [] parent (Scalar Syntax.Nat) in
  Op
    ( "forall",
      [
        index;
        Op ("iota", [ Op ("size", [ parent ]) ]);
        range_condition (Op ("index", [ parent; index ])) (Op ("size", [ parent ]));
      ] )

let coordinate_value = function [ index ] -> index | indices -> Op ("tuple", indices)

(* Coordinates must be fresh for the extents and the entire predicate,
   including values that do not occur in the array being enumerated. *)
let fresh_coordinates reserved value dimensions =
  let reserved = dimensions @ reserved in
  List.fold_left
    (fun indices _ -> fresh_symbol (indices @ reserved) value (Scalar Syntax.Nat) :: indices)
    [] dimensions
  |> List.rev

let bind_coordinates quantifier coordinates dimensions body =
  List.fold_right2
    (fun binder length body -> Op (quantifier, [ binder; Op ("iota", [ length ]); body ]))
    coordinates dimensions body

let quantify_shape ?(reserved = []) quantifier array dimensions predicate =
  let coordinates = fresh_coordinates reserved array dimensions in
  bind_coordinates quantifier coordinates dimensions (predicate (coordinate_value coordinates))

let quantify_cells quantifier array predicate =
  match array_shape array with
  | Some dimensions -> quantify_shape quantifier array dimensions predicate
  | None -> Unknown (-1)

let forall_cells = quantify_cells "forall"

let rec needs_shape_check expected actual =
  match (expected, actual) with
  | Array (t, ds), Array (u, es) -> ds <> es || needs_shape_check t u
  | Record (_, _, _, ts), Record (_, _, _, us) ->
      List.exists2 (fun (_, t) (_, u) -> needs_shape_check t u) ts us
  | Product ts, Product us -> List.exists2 needs_shape_check ts us
  | Result (a, b), Result (x, y) -> needs_shape_check a x || needs_shape_check b y
  | Sum (_, _, vs), Sum (_, _, us) ->
      List.exists2
        (fun (_, t) (_, u) ->
          match (t, u) with Some t, Some u -> needs_shape_check t u | _ -> false)
        vs us
  | _ -> false

let rec expression_with override t =
  match override t with
  | Some value -> value
  | None -> (
      let expression = expression_with override in
      match t.node with
      | Rank (ranks, f, args) ->
          Op
            ( "rank",
              expression f
              :: Op ("cell-ranks", List.map (fun n -> N (Z.of_int n)) ranks)
              :: List.map expression args )
      | Variant (name, payload) ->
          let nominal = match t.typ with Sum (n, _, _) -> n | _ -> assert false in
          Op
            ( "variant",
              [ Op (nominal, []); Op (name, []) ] @ List.map expression (Option.to_list payload) )
      | MatchSum (x, arms) ->
          let nominal = match x.typ with Sum (n, _, _) -> n | _ -> assert false in
          Op
            ( "match-sum",
              Op (nominal, [])
              :: expression x
              :: List.map
                   (fun (n, b, t) ->
                     Op
                       ( "sum-arm",
                         Op (n, [])
                         :: List.map (fun (b : binding) -> V (b.uid, b.typ)) (Option.to_list b)
                         @ [ expression t ] ))
                   arms )
      | Number n -> N n
      | StringLiteral value -> Op ("string:" ^ value, [])
      | Boolean b -> B b
      | Variable b -> V (b.uid, b.typ)
      | Binary (op, a, b) -> Op (op, [ expression a; expression b ])
      | Unary (op, x) -> Op (op, [ expression x ])
      | Primitive (("fill" | "viewWrite" | "tryAppend" | "bufferReserve" | "bufferTruncate"), _) ->
          Unknown t.id
      | Primitive ("independent", _) -> B true
      | Primitive (name, args) -> Op (name, List.map expression args)
      | Index (array, index) -> (
          let array_value = expression array and index_value = expression index in
          match (source_sort t).access with
          | Some (Index_array _) -> Gather (array_value, index_value)
          | Some (Scalar_index | Coordinate _) -> Op ("index", [ array_value; index_value ])
          | None -> assert false)
      | Vector xs -> Op ("vector", List.map expression xs)
      | Conditional (c, a, b) -> Op ("if", List.map expression [ c; a; b ])
      | Old x -> Op ("old", [ expression x ])
      | Quantify (q, b, d, p) -> Op (q, [ V (b.uid, b.typ); expression d; expression p ])
      | Lambda (ps, body) ->
          Closure (t, Op ("lambda", List.map (fun b -> V (b.uid, b.typ)) ps @ [ expression body ]))
      | Call (name, args) ->
          Op ("call:" ^ name, Op ("callsite", [ N (Z.of_int t.id) ]) :: List.map expression args)
      | Tuple xs -> Op ("tuple", List.map expression xs)
      | RecordLiteral (name, fields) ->
          let declared = match t.typ with Record (_, _, _, types) -> types | _ -> assert false in
          Op
            ( "record:" ^ name,
              List.map (fun (label, _) -> expression (List.assoc label fields)) declared )
      | Perform _ | Handle _ -> Unknown t.id
      | Constructor (ok, x) -> Op ((if ok then "Ok" else "Err"), [ expression x ])
      | Projection (x, index) -> Op ("projection", [ expression x; N (Z.of_int index) ])
      | MatchResult (x, a, yes, b, no) ->
          Op
            ( "match-result",
              [
                expression x;
                Op ("sum-arm", [ Op ("Ok", []); V (a.uid, a.typ); expression yes ]);
                Op ("sum-arm", [ Op ("Err", []); V (b.uid, b.typ); expression no ]);
              ] ))

let expression = expression_with (fun _ -> None)

let rec exists_expression predicate value =
  predicate value
  ||
  match value with
  | Closure (_, value) -> exists_expression predicate value
  | Gather (a, i) -> exists_expression predicate a || exists_expression predicate i
  | Op (_, args) -> List.exists (exists_expression predicate) args
  | _ -> false

let has_rank = exists_expression (function Op ("rank", _) -> true | _ -> false)

let has_axis_permutation =
  exists_expression (function Op (("permuteAxes" | "transpose"), _) -> true | _ -> false)

let has_reshape = exists_expression (function Op ("reshape", _) -> true | _ -> false)
let has_reverse = exists_expression (function Op ("reverse", _) -> true | _ -> false)

let application = function
  | Op (("apply" | "foldl" | "foldr" | "scanl" | "tabulate" | "rank"), _) -> true
  | _ -> false

let has_callback = exists_expression (function Closure _ -> true | x -> application x)
let has_application = exists_expression application

let rec rank_callback = function
  | Closure (_, callback) -> rank_callback callback
  | Op (("rankValue" | "rankCallback"), [ callback ]) -> rank_callback callback
  | callback -> callback

let rec block_exists term body =
  List.exists
    (fun statement ->
      match statement.operation with
      | Bind (_, x) | Set (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) | Have (x, _, _)
        ->
          term x
      | HaveBlock (x, proof) -> term x || List.exists (fun (_, value) -> term value) proof.formulas
      | Branch (c, a, b) -> term c || block_exists term a || block_exists term b
      | Loop (c, invariants, measure, body) ->
          List.exists term ((c :: invariants) @ Option.to_list measure) || block_exists term body
      | Borrow (_, cut, _, _, body) | BufferScope (_, cut, body) ->
          term cut || block_exists term body
      | Region (_, body) | BufferView (_, _, body) -> block_exists term body)
    body

let block_has_expression predicate = block_exists (fun t -> predicate (expression t))
let block_has_rank = block_has_expression has_rank

let source_sorts program =
  let sorts = ref IntMap.empty in
  let rec collect t =
    sorts := IntMap.add t.id (source_sort t) !sorts;
    List.iter collect (Core.children t)
  in
  List.iter
    (fun fn ->
      List.iter collect (fn.requires @ fn.ensures @ List.map snd fn.failures);
      ignore
        (block_exists
           (fun t ->
             collect t;
             false)
           fn.body))
    (Core.functions program);
  !sorts

let rec substitute env = function
  | Closure (source, value) -> Closure (source, substitute env value)
  | V (id, _) as x -> Option.value (IntMap.find_opt id env) ~default:x
  | Gather (a, i) -> Gather (substitute env a, substitute env i)
  | Op (name, args) -> Op (name, List.map (substitute env) args)
  | x -> x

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
  | Result (yes, no) -> stores_callable yes || stores_callable no
  | _ -> false

let rec callable_value = function
  | Op ("projection", [ aggregate; N index ]) as value -> (
      match callable_value aggregate with
      | Op (name, fields)
        when (name = "tuple" || String.starts_with ~prefix:"record:" name)
             && Z.fits_int index
             && Z.sign index >= 0 ->
          Option.fold ~none:value ~some:callable_value (List.nth_opt fields (Z.to_int index))
      | _ -> value)
  | Op ("index", [ aggregate; N index ]) as value -> (
      match callable_value aggregate with
      | Op ("vector", fields) when Z.fits_int index && Z.sign index >= 0 ->
          Option.fold ~none:value ~some:callable_value (List.nth_opt fields (Z.to_int index))
      | _ -> value)
  | Op ("apply", callback :: arguments) as value -> (
      match callable_value callback with
      | Closure (_, Op ("lambda", closed)) when List.length closed = List.length arguments + 1 ->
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
  | Op ("vector", xs) -> Some xs
  | Op ("reshape", [ _; xs ]) -> explicit_elements xs
  | _ -> None

let coordinate_components rank = function
  | x when rank = 1 -> Some [ x ]
  | Op ("tuple", xs) when List.length xs = rank -> Some xs
  | _ -> None

let coordinate_rank = function Op ("tuple", xs) -> List.length xs | _ -> 1

let coordinate_type = function
  | 0 -> Core.unit
  | 1 -> Scalar Syntax.Nat
  | count -> Product (List.init count (fun _ -> Scalar Syntax.Nat))

let coordinate_fields count index =
  if count = 1 then [ index ]
  else List.init count (fun axis -> Op ("projection", [ index; N (Z.of_int axis) ]))

let rec rank_value_type = function
  | Scalar (Syntax.Bool | Nat | I64 | Integer | Unit | String) -> true
  | Array (element, _) -> rank_value_type element
  | Product fields -> List.for_all rank_value_type fields
  | Record (_, _, _, fields) -> List.for_all (fun (_, typ) -> rank_value_type typ) fields
  | Sum (_, _, variants) ->
      List.for_all (fun (_, typ) -> Option.fold ~none:true ~some:rank_value_type typ) variants
  | Result (yes, no) -> rank_value_type yes && rank_value_type no
  | _ -> false

let rec rank_value = function
  | value when Option.fold ~none:false ~some:rank_value_type (expression_type value) -> true
  | Op (name, _)
    when name = "tuple" || name = "variant" || name = "Ok" || name = "Err"
         || String.starts_with ~prefix:"record:" name ->
      true
  | Op ("if", [ _; yes; no ]) -> rank_value yes && rank_value no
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
        else if rank = 0 then Op ("index", [ array; coordinate_value frame_coordinates ])
        else
          let cell_index = fresh_symbol (frame_index :: context) goal (coordinate_type rank) in
          Op
            ( "tabulate",
              [
                Op ("vector", cell);
                Op
                  ( "lambda",
                    [
                      cell_index;
                      Op
                        ( "index",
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
    ( "tabulate",
      [
        Op ("vector", frame @ result_shape);
        Op ("lambda", [ index; Op ("index", [ result; coordinate_value cell_coordinates ]) ]);
      ] )

let coordinate_separation rank a b =
  match (coordinate_components rank a, coordinate_components rank b) with
  | Some xs, Some ys ->
      Some
        (List.fold_right2
           (fun x y rest -> Op ("or", [ Op ("!=", [ x; y ]); rest ]))
           xs ys (B false))
  | _ -> None

let fold_unroll_limit operation callback =
  match rank_callback callback with
  | Op ("lambda", [ V (left, _); V (right, _); body ]) ->
      let accumulator = if operation = "foldr" then right else left in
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
      match expression_type callback with Some (Function ([ _; _ ], _)) -> 64 | _ -> 0)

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
      | "if", [ B condition; yes; no ] -> if condition then yes else no
      | ("add" | "sub" | "mul"), [ a; b ] ->
          normalize
            (Op ((if name = "add" then "+" else if name = "sub" then "-" else "*"), [ a; b ]))
      | "toInteger", [ N n ] -> N n
      | "toInteger", [ B b ] -> N (if b then Z.one else Z.zero)
      | "/", [ N a; N b ] when not (Z.equal b Z.zero) -> N (Z.div a b)
      | "bufferCapacity", [ Op ("buffer-state", [ capacity; _ ]) ] -> capacity
      | "bufferValues", [ Op ("buffer-state", [ _; contents ]) ] -> contents
      | "bufferLength", [ Op ("buffer-state", [ _; contents ]) ] ->
          normalize (Op ("size", [ contents ]))
      | "rankValue", [ callback ] -> callback
      | "rankCallback", [ callback ] -> (
          match expression_type callback with Some (Ranked _) -> Op (name, args) | _ -> callback)
      | "apply", Op ("lambda", callback) :: arguments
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
      | "viewLength", [ Op ("view-value", [ contents ]) ] -> normalize (Op ("size", [ contents ]))
      | "viewLength", [ Op ("view-state", [ _; _; length ]) ] -> length
      | "values", [ Op ("view-value", [ contents ]) ] -> contents
      | "viewAt", [ Op ("view-value", [ contents ]); index ] ->
          normalize (Op ("index", [ contents; index ]))
      | "+", [ N zero; x ] when Z.equal zero Z.zero -> x
      | "+", [ x; N zero ] when Z.equal zero Z.zero -> x
      | "-", [ Op ("+", [ x; N a ]); N b ] -> normalize (Op ("+", [ x; N (Z.sub a b) ]))
      | "segment", [ contents; N start; length ]
        when Z.equal start Z.zero && length = normalize (Op ("size", [ contents ])) ->
          contents
      | "segmentReplace", [ contents; N start; length; replacement ]
        when Z.equal start Z.zero && length = normalize (Op ("size", [ contents ])) ->
          replacement
      | "segmentReplace", [ Op ("vector", xs); N start; N length; Op ("vector", replacement) ]
        when Z.sign start >= 0
             && Z.sign length >= 0
             && Z.leq (Z.add start length) (Z.of_int (List.length xs))
             && Z.equal length (Z.of_int (List.length replacement)) ->
          Op
            ( "vector",
              List.mapi
                (fun i old ->
                  if i >= Z.to_int start && i < Z.to_int (Z.add start length) then
                    List.nth replacement (i - Z.to_int start)
                  else old)
                xs )
      | "segment", [ Op ("segmentReplace", [ _; start; length; replacement ]); other; extent ]
        when start = other && length = extent ->
          replacement
      | "segment", [ Op ("segmentReplace", [ contents; N start; N length; _ ]); N other; N extent ]
        when Z.leq (Z.add start length) other || Z.leq (Z.add other extent) start ->
          normalize (Op ("segment", [ contents; N other; N extent ]))
      | "size", [ Op ("bufferValues", [ state ]) ] -> normalize (Op ("bufferLength", [ state ]))
      | "concat", [ Op ("vector", xs); Op ("vector", ys) ] -> Op ("vector", xs @ ys)
      | "concat", [ Op ("vector", []); xs ] | "concat", [ xs; Op ("vector", []) ] -> xs
      | "compress", [ Op ("vector", mask); Op ("vector", values) ]
        when List.length mask = List.length values
             && List.for_all (function B _ -> true | _ -> false) mask ->
          Op
            ( "vector",
              List.filter_map
                (fun (selected, value) -> if selected = B true then Some value else None)
                (List.combine mask values) )
      | "iota", [ N n ] when Z.equal n Z.zero -> Op ("vector", [])
      | "concat", [ Op ("iota", [ n ]); Op ("vector", [ next ]) ] when n = next ->
          Op ("iota", [ normalize (Op ("+", [ n; N Z.one ])) ])
      | "size", [ Op ("concat", [ xs; ys ]) ] ->
          normalize (Op ("+", [ Op ("size", [ xs ]); Op ("size", [ ys ]) ]))
      | "size", [ Op ("iota", [ n ]) ] -> n
      | "size", [ Op ("sums", [ array ]) ] -> normalize (Op ("size", [ array ]))
      | "size", [ Op ("scanl", [ _; _; array ]) ] ->
          normalize (Op ("+", [ Op ("size", [ array ]); N Z.one ]))
      | "size", [ Op ("take", [ n; _ ]) ] -> n
      | "size", [ Op ("drop", [ n; xs ]) ] -> normalize (Op ("-", [ Op ("size", [ xs ]); n ]))
      | "size", [ Op ("segment", [ _; _; length ]) ] -> length
      | "size", [ Op (("segmentFill" | "segmentWrite" | "segmentReplace"), contents :: _) ] ->
          normalize (Op ("size", [ contents ]))
      | "segment", [ contents; N start; N length ] when Z.sign start >= 0 && Z.sign length >= 0 -> (
          match explicit_elements contents with
          | Some xs when Z.leq (Z.add start length) (Z.of_int (List.length xs)) ->
              Op
                ( "vector",
                  List.filteri
                    (fun i _ -> Z.geq (Z.of_int i) start && Z.lt (Z.of_int i) (Z.add start length))
                    xs )
          | _ -> Op (name, args))
      | "segmentFill", [ Op ("vector", xs); N start; N length; value ] ->
          Op
            ( "vector",
              List.mapi
                (fun i old ->
                  if Z.geq (Z.of_int i) start && Z.lt (Z.of_int i) (Z.add start length) then value
                  else old)
                xs )
      | "segmentFill", [ contents; N start; length; value ] when Z.equal start Z.zero ->
          normalize (Op ("writeRange", [ contents; length; B true; value ]))
      | "segmentWrite", [ contents; index; value ] ->
          normalize (Op ("update", [ contents; index; value ]))
      | "index", [ Op ("scatter", [ original; indices; replacements ]); coordinate ] -> (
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
                  then normalize (Op ("index", [ original; coordinate ]))
                  else Op (name, args))
          | _ -> Op (name, args))
      | (("match-sum" | "match-result") as kind), arguments
        when Option.is_some (match_expression (Op (kind, arguments))) -> (
          let nominal, subject, arms = Option.get (match_expression (Op (kind, arguments))) in
          match constructor_payload nominal subject with
          | None -> Op (kind, arguments)
          | Some (constructor, payload) -> (
              match
                List.find_opt
                  (function Op ("sum-arm", Op (n, []) :: _) -> n = constructor | _ -> false)
                  arms
              with
              | Some (Op ("sum-arm", [ _; body ])) when payload = [] -> body
              | Some (Op ("sum-arm", [ _; V (uid, _); body ])) -> (
                  match payload with
                  | [ v ] -> normalize (substitute (IntMap.singleton uid v) body)
                  | _ -> Op (name, args))
              | _ -> Op (name, args)))
      | "==", [ Op ((("Ok" | "Err") as left), [ a ]); Op ((("Ok" | "Err") as right), [ b ]) ] ->
          if left = right then normalize (Op ("==", [ a; b ])) else B false
      | "==", [ Op ("variant", a); Op ("variant", b) ] -> (
          match (a, b) with
          | [ na; ca ], [ nb; cb ] -> B (na = nb && ca = cb)
          | [ na; ca; x ], [ nb; cb; y ] ->
              if na = nb && ca = cb then normalize (Op ("==", [ x; y ])) else B false
          | _ -> B false)
      | "projection", [ Op (constructor, fields); N index ]
        when (constructor = "tuple" || String.starts_with ~prefix:"record:" constructor)
             && Z.sign index >= 0
             && Z.lt index (Z.of_int (List.length fields)) ->
          List.nth fields (Z.to_int index)
      | "projection", [ Op ("index", [ Op ("vector", values); index ]); field ] ->
          normalize
            (Op
               ( "index",
                 [
                   Op ("vector", List.map (fun value -> Op ("projection", [ value; field ])) values);
                   index;
                 ] ))
      | "index", [ Op ("index", [ Op ("vector", values); outer ]); inner ]
        when array_shape outer = None ->
          normalize
            (Op
               ( "index",
                 [
                   Op ("vector", List.map (fun value -> Op ("index", [ value; inner ])) values);
                   outer;
                 ] ))
      | "sort", [ x ] -> normalize (Gather (x, Op ("grade", [ x ])))
      | "reverse", [ Op ("reverse", [ array ]) ] -> array
      | "reverse", [ Op ("vector", values) ] -> Op ("vector", List.rev values)
      | "transpose", [ Op ("transpose", [ x ]) ] -> x
      | "transpose", [ array ] when Option.is_some (array_shape array) ->
          let rank = List.length (Option.get (array_shape array)) in
          normalize
            (Op
               ( "permuteAxes",
                 [
                   Op ("vector", List.init rank (fun axis -> N (Z.of_int (rank - 1 - axis)))); array;
                 ] ))
      | "permuteAxes", [ order; array ] -> (
          match
            Option.bind (array_shape array) (fun shape ->
                axis_permutation (List.length shape) order)
          with
          | None -> Op (name, args)
          | Some axes when axes = List.init (List.length axes) Fun.id -> array
          | Some axes -> (
              match array with
              | Op ("permuteAxes", [ inner; source ]) -> (
                  match axis_permutation (List.length axes) inner with
                  | Some previous ->
                      normalize
                        (Op
                           ( "permuteAxes",
                             [
                               Op
                                 ( "vector",
                                   List.map (fun axis -> N (Z.of_int (List.nth previous axis))) axes
                                 );
                               source;
                             ] ))
                  | None -> Op (name, args))
              | _ -> Op (name, args)))
      | "reshape", [ Op ("vector", [ length ]); array ] when array_shape array = Some [ length ] ->
          array
      | "sum", [ Op ("compress", [ Op (">", [ x; N z ]); y ]) ] when x = y && Z.equal z Z.zero ->
          normalize (Op ("sum", [ Op ("max", [ N Z.zero; x ]) ]))
      | ( "sum",
          [
            Op
              ( "*",
                [
                  Op
                    ( "map",
                      [
                        Op ("lambda", [ V (id, _); Op ("toInteger", [ V (id2, _) ]) ]);
                        Op (">", [ x; N z ]);
                      ] );
                  y;
                ] );
          ] )
        when id = id2 && x = y && Z.equal z Z.zero ->
          normalize (Op ("sum", [ Op ("max", [ N Z.zero; x ]) ]))
      | "size", [ Op ("vector", xs) ] -> N (Z.of_int (List.length xs))
      | "size", [ Op ("reverse", [ array ]) ] -> normalize (Op ("size", [ array ]))
      | "size", [ Op (("update" | "scatter"), [ x; _; _ ]) ] -> normalize (Op ("size", [ x ]))
      | "shape", [ Op (("update" | "scatter"), [ x; _; _ ]) ] -> normalize (Op ("shape", [ x ]))
      | "index", [ Op ("update", [ _; i; v ]); j ] when i = j -> v
      | "index", [ Op ("update", [ x; N i; _ ]); N j ] when not (Z.equal i j) ->
          normalize (Op ("index", [ x; N j ]))
      | "update", [ Op ("vector", xs); N i; v ]
        when Z.fits_int i && Z.sign i >= 0 && Z.lt i (Z.of_int (List.length xs)) ->
          Op ("vector", List.mapi (fun index old -> if index = Z.to_int i then v else old) xs)
      | "index", [ Op ("vector", xs); N i ]
        when Z.fits_int i && Z.sign i >= 0 && Z.lt i (Z.of_int (List.length xs)) ->
          List.nth xs (Z.to_int i)
      | "index", [ Gather (array, indices); index ] ->
          normalize (Op ("index", [ array; Op ("index", [ indices; index ]) ]))
      | "ancestorAt", [ _; index; N steps ] when Z.equal steps Z.zero -> index
      | "ancestorAt", [ parent; index; N steps ] when Z.equal steps Z.one ->
          normalize (Op ("index", [ parent; index ]))
      | "index", [ Op ("iota", [ _ ]); index ] -> index
      | "index", [ Op ("reverse", [ array ]); index ] when array_shape index = None ->
          normalize
            (Op
               ( "index",
                 [ array; Op ("-", [ Op ("-", [ Op ("size", [ array ]); N Z.one ]); index ]) ] ))
      | "index", [ Op ("concat", [ a; b ]); index ] ->
          normalize
            (Op
               ( "if",
                 [
                   Op ("<", [ index; Op ("size", [ a ]) ]);
                   Op ("index", [ a; index ]);
                   Op ("index", [ b; Op ("-", [ index; Op ("size", [ a ]) ]) ]);
                 ] ))
      | "index", [ Op ("take", [ _; array ]); index ] -> normalize (Op ("index", [ array; index ]))
      | "index", [ Op ("drop", [ count; array ]); index ] ->
          normalize (Op ("index", [ array; Op ("+", [ count; index ]) ]))
      | "index", [ Op ("segment", [ contents; offset; _ ]); index ] ->
          normalize (Op ("index", [ contents; Op ("+", [ offset; index ]) ]))
      | "index", [ Op ("writeRange", [ contents; boundary; B left; value ]); index ] ->
          normalize
            (Op
               ( "if",
                 [
                   Op ((if left then "<" else ">="), [ index; boundary ]);
                   value;
                   Op ("index", [ contents; index ]);
                 ] ))
      | "index", [ Op ("segmentReplace", [ contents; offset; length; replacement ]); index ] ->
          normalize
            (Op
               ( "if",
                 [
                   Op
                     ( "and",
                       [
                         Op (">=", [ index; offset ]);
                         Op ("<", [ index; Op ("+", [ offset; length ]) ]);
                       ] );
                   Op ("index", [ replacement; Op ("-", [ index; offset ]) ]);
                   Op ("index", [ contents; index ]);
                 ] ))
      | "index", [ Op ("update", [ contents; changed; value ]); index ] ->
          normalize
            (Op ("if", [ Op ("==", [ index; changed ]); value; Op ("index", [ contents; index ]) ]))
      | "index", [ Op ("map", [ Op ("lambda", [ V (id, _); body ]); contents ]); index ] ->
          normalize (substitute (IntMap.singleton id (Op ("index", [ contents; index ]))) body)
      | ( "index",
          [
            Op ("tabulate", [ Op ("vector", dimensions); Op ("lambda", [ V (id, _); body ]) ]);
            index;
          ] )
        when array_shape index = None
             && Option.is_some (coordinate_components (List.length dimensions) index) ->
          normalize (substitute (IntMap.singleton id index) body)
      | "index", [ Op ("tabulate", [ Op ("vector", dimensions); callback ]); index ]
        when array_shape index = None
             && Option.is_some (coordinate_components (List.length dimensions) index)
             &&
             match expression_type callback with Some (Function ([ _ ], _)) -> true | _ -> false ->
          normalize (Op ("apply", [ callback; index ]))
      | "index", [ Op ("transpose", [ contents ]); Op ("tuple", coordinates) ] ->
          normalize (Op ("index", [ contents; Op ("tuple", List.rev coordinates) ]))
      | "index", [ Op ("reshape", [ Op ("vector", dimensions); contents ]); index ]
        when array_shape index = None -> (
          match coordinate_components (List.length dimensions) index with
          | Some coordinates ->
              let offset =
                List.fold_left2
                  (fun offset dimension coordinate ->
                    Op ("+", [ Op ("*", [ offset; dimension ]); coordinate ]))
                  (N Z.zero) dimensions coordinates
              in
              normalize (Op ("index", [ contents; offset ]))
          | None -> Op (name, args))
      | "index", [ Op ("permuteAxes", [ order; contents ]); index ] -> (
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
                  normalize (Op ("index", [ contents; coordinate_value original ]))
              | _ -> Op (name, args))
          | _ -> Op (name, args))
      | "index", [ Op ("transpose", [ contents ]); index ]
        when array_shape contents |> Option.fold ~none:false ~some:(fun ds -> List.length ds = 1) ->
          normalize (Op ("index", [ contents; index ]))
      | ( "index",
          [
            Op
              ( (( "+" | "-" | "*" | "/" | "max" | "min" | ">" | ">=" | "<" | "<=" | "eq"
                 | "boolAnd" | "boolOr" | "toInteger" | "boolNot" ) as operation),
                operands );
            index;
          ] ) ->
          let operation =
            match operation with
            | "eq" -> "=="
            | "boolAnd" -> "and"
            | "boolOr" -> "or"
            | "boolNot" -> "not"
            | other -> other
          in
          normalize
            (Op
               ( operation,
                 List.map
                   (fun value ->
                     if Option.is_some (array_shape value) then Op ("index", [ value; index ])
                     else value)
                   operands ))
      | "select", [ B mask; yes; no ]
        when match (yes, no) with (N _ | B _), (N _ | B _) -> true | _ -> false ->
          if mask then yes else no
      | "tabulate", [ Op ("vector", [ n ]); Op ("lambda", [ V (id, _); V (other, _) ]) ]
        when id = other ->
          Op ("iota", [ n ])
      | "tabulate", [ Op ("vector", [ N length ]); _ ] when Z.equal length Z.zero ->
          Op ("vector", [])
      | ( "rank",
          [ Op ("lambda", [ V (id, Array _); V (other, _) ]); Op ("cell-ranks", [ N rank ]); x ] )
        when id = other && Z.sign rank > 0 ->
          x
      | ( "rank",
          [
            Op ("lambda", [ V (id, Scalar _); V (other, _) ]);
            Op ("cell-ranks", [ N rank ]);
            ((V (_, Array (_, _ :: _)) | Op ("vector", _)) as x);
          ] )
        when id = other && Z.sign rank = 0 ->
          x
      | "rank", Op ("lambda", callback) :: Op ("cell-ranks", ranks) :: arrays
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
                  | None ->
                      Op ("tabulate", [ Op ("vector", frame); Op ("lambda", [ index; result ]) ])
                  | Some cell ->
                      normalize (rank_array_result ~goal:(Op (name, args)) frame index result cell))
            | None -> Op (name, args)
          else Op (name, args)
      | "rank", callback :: Op ("cell-ranks", ranks) :: arrays
        when List.for_all (function N rank -> Z.fits_int rank | _ -> false) ranks -> (
          match expression_type callback with
          | Some (Function (parameters, result_type))
            when List.length parameters = List.length arrays && rank_value_type result_type -> (
              match
                rank_cells ~context:[]
                  ~goal:(Op (name, args))
                  (List.map (function N n -> Z.to_int n | _ -> assert false) ranks)
                  arrays
              with
              | Some (frame, index, _, cells) -> (
                  let result = Op ("apply", callback :: cells) in
                  if frame = [] then result
                  else
                    match array_shape result with
                    | None ->
                        Op ("tabulate", [ Op ("vector", frame); Op ("lambda", [ index; result ]) ])
                    | Some cell ->
                        normalize
                          (rank_array_result ~goal:(Op (name, args)) frame index result cell))
              | None -> Op (name, args))
          | _ -> Op (name, args))
      | "size", [ Gather (_, indices) ] -> normalize (Op ("size", [ indices ]))
      | "size", [ V (_, Array (_, [ Known n ])) ] -> N n
      | "size", [ x ]
        when match expression_type x with Some (Array (_, [ Known _ ])) -> true | _ -> false -> (
          match expression_type x with Some (Array (_, [ Known n ])) -> N n | _ -> assert false)
      | "size", [ Op ("writeRange", [ x; _; _; _ ]) ] -> normalize (Op ("size", [ x ]))
      | "drop", [ cut; Op ("writeRange", [ x; boundary; B true; _ ]) ] when cut = boundary ->
          normalize (Op ("drop", [ cut; x ]))
      | "take", [ cut; Op ("writeRange", [ x; boundary; B false; _ ]) ] when cut = boundary ->
          normalize (Op ("take", [ cut; x ]))
      | "writeRange", [ Op ("vector", xs); N cut; B left; value ]
        when Z.fits_int cut && Z.sign cut >= 0 && Z.leq cut (Z.of_int (List.length xs)) ->
          let cut = Z.to_int cut in
          Op ("vector", List.mapi (fun i old -> if i < cut = left then value else old) xs)
      | (("take" | "drop") as name), [ N n; Op ("vector", xs) ]
        when Z.fits_int n && Z.sign n >= 0 && Z.leq n (Z.of_int (List.length xs)) ->
          let n = Z.to_int n in
          Op ("vector", List.filteri (fun i _ -> if name = "take" then i < n else i >= n) xs)
      | "take", [ N n; x ] when Z.equal n Z.zero ->
          ignore x;
          Op ("vector", [])
      | "take", [ count; Op ("take", [ limit; array ]) ] when count = limit ->
          Op ("take", [ count; array ])
      | "take", [ count; array ]
        when array_shape array
             |> Option.fold ~none:false ~some:(function
                  | [ length ] -> normalize count = normalize length
                  | _ -> false) ->
          array
      | (("foldl" | "foldr" | "scanl") as operation), [ _; seed; array ]
        when array_shape array
             |> Option.fold ~none:false ~some:(function
                  | [ length ] -> normalize length = N Z.zero
                  | _ -> false) ->
          if operation = "scanl" then Op ("vector", [ seed ]) else seed
      | ( (("foldl" | "foldr" | "scanl") as operation),
          [
            (Op ("lambda", [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op ("vector", values);
          ] )
        when List.length values <= fold_unroll_limit operation callback ->
          let apply a b = normalize (substitute (IntMap.of_list [ (left, a); (right, b) ]) body) in
          if operation = "foldr" then List.fold_right apply values seed
          else
            let result, reversed =
              List.fold_left
                (fun (acc, values) item ->
                  let acc = apply acc item in
                  (acc, acc :: values))
                (seed, [ seed ]) values
            in
            if operation = "scanl" then Op ("vector", List.rev reversed) else result
      | (("foldl" | "foldr" | "scanl") as operation), [ callback; seed; Op ("vector", values) ]
        when List.length values <= fold_unroll_limit operation callback
             &&
             match expression_type callback with
             | Some (Function ([ _; _ ], _)) -> true
             | _ -> false ->
          let apply left right = normalize (Op ("apply", [ callback; left; right ])) in
          if operation = "foldr" then List.fold_right apply values seed
          else
            let result, reversed =
              List.fold_left
                (fun (acc, values) item ->
                  let next = apply acc item in
                  (next, next :: values))
                (seed, [ seed ]) values
            in
            if operation = "scanl" then Op ("vector", List.rev reversed) else result
      | "foldl", [ Op ("lambda", [ V (id, _); _; V (other, _) ]); seed; _ ]
      | "foldr", [ Op ("lambda", [ _; V (id, _); V (other, _) ]); seed; _ ]
        when id = other ->
          seed
      | ( "foldl",
          [
            (Op ("lambda", [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op ("concat", [ prefix; Op ("vector", [ last ]) ]);
          ] ) ->
          normalize
            (substitute
               (IntMap.of_list [ (left, Op ("foldl", [ callback; seed; prefix ])); (right, last) ])
               body)
      | ( "foldr",
          [
            (Op ("lambda", [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op ("concat", [ Op ("vector", [ first ]); suffix ]);
          ] ) ->
          normalize
            (substitute
               (IntMap.of_list [ (left, first); (right, Op ("foldr", [ callback; seed; suffix ])) ])
               body)
      | ( "foldl",
          [
            (Op ("lambda", [ V (left, _); V (right, _); body ]) as callback);
            seed;
            Op ("take", [ Op ("+", [ index; N one ]); array ]);
          ] )
        when Z.equal one Z.one ->
          normalize
            (substitute
               (IntMap.of_list
                  [
                    (left, Op ("foldl", [ callback; seed; Op ("take", [ index; array ]) ]));
                    (right, Op ("index", [ array; index ]));
                  ])
               body)
      | "index", [ Op ("scanl", [ callback; seed; array ]); index ] ->
          normalize (Op ("foldl", [ callback; seed; Op ("take", [ index; array ]) ]))
      | "foldl", [ callback; seed; Op ("concat", [ prefix; Op ("vector", [ last ]) ]) ]
        when match expression_type callback with
             | Some (Function ([ _; _ ], _)) -> true
             | _ -> false ->
          normalize (Op ("apply", [ callback; Op ("foldl", [ callback; seed; prefix ]); last ]))
      | "foldr", [ callback; seed; Op ("concat", [ Op ("vector", [ first ]); suffix ]) ]
        when match expression_type callback with
             | Some (Function ([ _; _ ], _)) -> true
             | _ -> false ->
          normalize (Op ("apply", [ callback; first; Op ("foldr", [ callback; seed; suffix ]) ]))
      | "foldl", [ callback; seed; Op ("take", [ Op ("+", [ index; N one ]); array ]) ]
        when Z.equal one Z.one
             &&
             match expression_type callback with
             | Some (Function ([ _; _ ], _)) -> true
             | _ -> false ->
          normalize
            (Op
               ( "apply",
                 [
                   callback;
                   Op ("foldl", [ callback; seed; Op ("take", [ index; array ]) ]);
                   Op ("index", [ array; index ]);
                 ] ))
      | "index", [ Op ("sums", [ array ]); index ] ->
          normalize (Op ("sum", [ Op ("take", [ Op ("+", [ index; N Z.one ]); array ]) ]))
      | "take", [ cut; Op ("concat", [ prefix; _ ]) ]
        when array_shape prefix
             |> Option.fold ~none:false ~some:(function
                  | [ length ] ->
                      normalize cut = normalize length
                      || normalize cut = normalize (Op ("size", [ prefix ]))
                  | _ -> false) ->
          prefix
      | "max", [ _; Op ("vector", []) ] -> Op ("vector", [])
      | "sum", [ Op ("vector", []) ] -> N Z.zero
      | "sum", [ Op ("concat", [ prefix; Op ("vector", [ last ]) ]) ]
        when match scalar_element prefix with Some (Syntax.Nat | Integer) -> true | _ -> false ->
          normalize (Op ("+", [ Op ("sum", [ prefix ]); last ]))
      | "sum", [ Op ("iota", [ N n ]) ] when Z.equal n Z.zero -> N Z.zero
      | "sum", [ Op ("iota", [ N n ]) ] when Z.sign n >= 0 ->
          N (Z.div (Z.mul n (Z.sub n Z.one)) (Z.of_int 2))
      | "sum", [ Op ("iota", [ Op ("+", [ n; N one ]) ]) ] when Z.equal one Z.one ->
          normalize (Op ("+", [ Op ("sum", [ Op ("iota", [ n ]) ]); n ]))
      | "sum", [ Op ("take", [ Op ("+", [ k; N one ]); array ]) ]
        when Z.equal one Z.one && scalar_element array = Some Syntax.Integer ->
          normalize
            (Op ("+", [ Op ("sum", [ Op ("take", [ k; array ]) ]); Op ("index", [ array; k ]) ]))
      | "sum", [ Op ("vector", xs) ] when List.for_all (function N _ -> true | _ -> false) xs ->
          N
            (List.fold_left
               (fun acc -> function N n -> Z.add acc n | _ -> assert false)
               Z.zero xs)
      | ( (("+" | "-" | "*" | "max" | "min" | ">" | ">=" | "<" | "<=") as op),
          [ Op ("vector", xs); Op ("vector", ys) ] ) ->
          if List.length xs = List.length ys then
            Op ("vector", List.map2 (fun a b -> normalize (Op (op, [ a; b ]))) xs ys)
          else Op (name, args)
      | ( (("+" | "-" | "*" | "max" | "min" | ">" | ">=" | "<" | "<=") as op),
          [ Op ("vector", xs); b ] ) ->
          Op ("vector", List.map (fun a -> normalize (Op (op, [ a; b ]))) xs)
      | ( (("+" | "-" | "*" | "max" | "min" | ">" | ">=" | "<" | "<=") as op),
          [ a; Op ("vector", xs) ] ) ->
          Op ("vector", List.map (fun b -> normalize (Op (op, [ a; b ]))) xs)
      | "max", [ N a; N b ] -> N (Z.max a b)
      | "min", [ N a; N b ] -> N (Z.min a b)
      | ("minimum" | "maximum"), [ Op ("vector", first :: rest) ] ->
          let operation = if name = "minimum" then "min" else "max" in
          List.fold_left
            (fun result item -> normalize (Op (operation, [ result; item ])))
            first rest
      | ("minimum" | "maximum"), [ Op ("+", [ a; b ]) ]
        when scalar_element a = Some Syntax.Integer
             && Option.is_some (array_shape a)
             && array_shape b = None
             && scalar_element b = Some Syntax.Integer
             || scalar_element b = Some Syntax.Integer
                && Option.is_some (array_shape b)
                && array_shape a = None
                && scalar_element a = Some Syntax.Integer ->
          let array, scalar = if Option.is_some (array_shape a) then (a, b) else (b, a) in
          normalize (Op ("+", [ scalar; Op (name, [ array ]) ]))
      | ">", [ N a; N b ] -> B (Z.gt a b)
      | ">=", [ N a; N b ] -> B (Z.geq a b)
      | "<", [ N a; N b ] -> B (Z.lt a b)
      | "<=", [ N a; N b ] -> B (Z.leq a b)
      | "==", [ N a; N b ] -> B (Z.equal a b)
      | "!=", [ N a; N b ] -> B (not (Z.equal a b))
      | "all", [ Op ("vector", xs) ] when List.for_all (function B _ -> true | _ -> false) xs ->
          B (List.for_all (( = ) (B true)) xs)
      | "old", [ x ] -> Op ("old", [ x ])
      | "defined", [ V (_, Scalar _) ] -> B true
      | "==", [ a; b ] when a = b -> B true
      | "==", [ a; b ]
        when match (array_shape a, array_shape b) with
             | Some left, Some right ->
                 left = right && List.exists (function N n -> Z.equal n Z.zero | _ -> false) left
             | _ -> false ->
          B true
      | "==", [ Op ("tuple", xs); Op ("tuple", ys) ] when List.length xs = List.length ys ->
          normalize
            (List.fold_right2
               (fun x y rest -> Op ("and", [ Op ("==", [ x; y ]); rest ]))
               xs ys (B true))
      | "!=", [ a; b ] when a = b -> B false
      | ("<=" | ">="), [ a; b ] when a = b -> B true
      | ("<" | ">"), [ a; b ] when a = b -> B false
      | "not", [ B b ] -> B (not b)
      | "implies", [ B false; _ ] -> B true
      | "implies", [ B true; x ] -> x
      | "and", [ B true; b ] | "and", [ b; B true ] -> b
      | "and", [ B false; _ ] | "and", [ _; B false ] -> B false
      | "or", [ B false; b ] | "or", [ b; B false ] -> b
      | "or", [ B true; _ ] | "or", [ _; B true ] -> B true
      | "+", [ N a; N b ] -> N (Z.add a b)
      | "-", [ N a; N b ] -> N (Z.sub a b)
      | "*", [ N a; N b ] -> N (Z.mul a b)
      | "-", [ N a ] -> N (Z.neg a)
      | "shape", [ value ] -> (
          match array_shape value with
          | Some dimensions -> normalize (Op ("vector", dimensions))
          | None -> Op (name, args))
      | "size", [ value ] -> (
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
        | Some depth -> Op ("bound", [ N (Z.of_int depth) ])
        | None -> value)
    | Op ((("forall" | "exists") as name), [ V (id, _); domain; body ]) ->
        Op (name, [ rewrite bound domain; rewrite ((id, List.length bound) :: bound) body ])
    | Op ("lambda", arguments) ->
        let rec parameters bound = function
          | [ body ] -> [ rewrite bound body ]
          | V (id, typ) :: rest ->
              Op ("parameter:" ^ Core.type_name typ, [])
              :: parameters ((id, List.length bound) :: bound) rest
          | _ -> assert false
        in
        Op ("lambda", parameters bound arguments)
    | Op ("sum-arm", [ tag; V (id, _); body ]) ->
        Op
          ( "sum-arm",
            [
              tag;
              Op ("bound", [ N (Z.of_int (List.length bound)) ]);
              rewrite ((id, List.length bound) :: bound) body;
            ] )
    | Op ("match-sum", nominal :: subject :: arms) ->
        Op
          ( "match-sum",
            rewrite bound nominal :: rewrite bound subject
            :: List.sort compare (List.map (rewrite bound) arms) )
    | Op ("match-result", subject :: arms) ->
        Op
          ( "match-result",
            rewrite bound subject :: List.sort compare (List.map (rewrite bound) arms) )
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
      | Op (("forall" | "exists" | "lambda" | "sum-arm"), _) -> None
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
        | Op ("and", [ a; b ]) -> ( match find a with Some _ as known -> known | None -> find b)
        | Op ("==", [ a; b ]) when a = subject -> constructor_payload nominal b
        | Op ("==", [ a; b ]) when b = subject -> constructor_payload nominal a
        | _ -> None
      in
      List.find_map (fun condition -> find (normalize condition)) context

let rec conjunction_facts = function
  | Op ("and", [ a; b ]) -> conjunction_facts a @ conjunction_facts b
  | value -> [ value ]

let observes_resource =
  exists_expression (function
    | Op
        ( ("bufferValues" | "bufferLength" | "bufferCapacity" | "values" | "viewLength" | "viewAt"),
          _ ) ->
        true
    | _ -> false)

let array_reference value =
  match value with
  | Op (name, _) when String.starts_with ~prefix:"call:" name -> true
  | _ -> (
      observes_resource value
      || match expression_type value with Some (Array _) -> true | _ -> false)

let contains_expression needle = exists_expression (( = ) needle)

let array_context context goal =
  let original = normalize goal in
  let facts = List.concat_map (fun fact -> conjunction_facts (normalize fact)) context in
  let shapes =
    List.concat_map
      (function
        | Op ("==", [ a; b ]) -> (
            match (array_shape a, array_shape b) with
            | Some left, Some right when List.length left = List.length right ->
                List.map2 (fun a b -> normalize (Op ("==", [ a; b ]))) left right
            | _ -> [])
        | _ -> [])
      facts
  in
  let rec has_read = function
    | Gather _ | Op ("index", _) -> true
    | Op (_, args) -> List.exists has_read args
    | _ -> false
  in
  let cells =
    if not (has_read goal) then []
    else
      List.concat_map
        (function
          | equality when List.mem (Op ("array-cell-evidence", [ equality ])) facts -> []
          | Op ("==", [ a; b ]) as equality -> (
              match (array_shape a, array_shape b) with
              | Some dimensions, Some other when List.length dimensions = List.length other ->
                  let body coordinate =
                    Op ("==", [ Op ("index", [ a; coordinate ]); Op ("index", [ b; coordinate ]) ])
                  in
                  [
                    Op ("array-cell-evidence", [ equality ]);
                    quantify_shape ~reserved:(goal :: context) "forall" equality dimensions body
                    |> normalize;
                  ]
              | _ -> [])
          | _ -> [])
        facts
  in
  let equalities =
    List.filter_map
      (function
        | Op ("==", [ a; b ]) ->
            if array_reference a && Option.is_some (array_shape b) then Some (a, b)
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
    | Op ("defined", _) -> normalize goal
    | _ ->
        List.fold_left
          (fun goal (before, after) -> rewrite_value before after goal)
          goal observations
        |> normalize
  in
  let evidence =
    if shapes <> [] || cells <> [] || goal <> original then [ Op ("array-equality-rules", []) ]
    else []
  in
  (List.sort_uniq compare (evidence @ facts @ shapes @ cells), goal)

let rec logical_expression ?(reduce = true) ~entry env value =
  let recurse = logical_expression ~reduce ~entry env in
  let simplify value = if reduce && not (has_closure value) then normalize value else value in
  match value with
  | Closure (source, body) -> Closure (source, logical_expression ~reduce:false ~entry env body)
  | V (id, _) -> (
      match IntMap.find_opt id env with
      | Some replacement when replacement <> value -> recurse replacement
      | _ -> value)
  | Op ("old", [ value ]) -> logical_expression ~reduce ~entry entry value
  | Gather (a, i) -> simplify (Gather (recurse a, recurse i))
  | Op (name, args) -> (
      let args = List.map recurse args in
      match (name, args) with
      | ("values" | "viewAt" | "viewLength"), Op ("view-state", [ N root; offset; length ]) :: rest
        -> (
          if name = "viewLength" then simplify length
          else
            match IntMap.find_opt (Z.to_int root) env with
            | Some state ->
                let contents =
                  match state with
                  | Op ("buffer-state", [ _; contents ]) -> contents
                  | state -> Op ("bufferValues", [ state ])
                in
                let contents = recurse contents in
                simplify
                  (if name = "values" then Op ("segment", [ contents; offset; length ])
                   else Op ("index", [ contents; Op ("+", [ offset; List.hd rest ]) ]))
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
  | Op ("old", [ value ]) -> contract_expression ~reduce ~entry entry value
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
              (List.fold_left (fun x i -> Op ("projection", [ x; N (Z.of_int i) ])) argument path)
          in
          match expression_type projected with
          | Some (Array (_, ds)) -> (
              match List.nth ds axis with
              | Known n -> N n
              | Symbol (id, _) -> V (id, Scalar Syntax.Nat)
              | Dynamic _ -> Op ("index", [ Op ("shape", [ projected ]); N (Z.of_int axis) ]))
          | _ -> (
              let leaf =
                List.fold_left
                  (fun t i ->
                    match t with
                    | Product ts -> List.nth ts i
                    | Record (_, _, _, fields) -> snd (List.nth fields i)
                    | _ -> assert false)
                  parameter.typ path
              in
              match leaf with
              | Array (_, [ _ ]) -> Op ("size", [ projected ])
              | _ -> Op ("index", [ Op ("shape", [ projected ]); N (Z.of_int axis) ])))
        (Core.dimension_path uid parameter.typ))
    (List.combine parameters arguments)

let rec sorted = function
  | Gather (x, Op ("grade", [ y ])) when x = y -> true
  | Op ("compress", [ _; x ]) -> sorted x
  | _ -> false

let positive = function
  | Op ("compress", [ Op (">", [ x; N z ]); y ]) when x = y && Z.equal z Z.zero -> true
  | Op ("max", [ N z; _ ]) when Z.sign z > 0 -> true
  | _ -> false

let rec length_of = function
  | V (_, Array (_, [ d ])) -> Some d
  | Gather (_, i) | Op ("grade", [ i ]) -> length_of i
  | Op ("vector", xs) -> Some (Known (Z.of_int (List.length xs)))
  | Op (("update" | "scatter"), [ x; _; _ ]) -> length_of x
  | _ -> None

let rule context goal =
  let goal = normalize goal in
  if goal = B true || List.mem goal (List.map normalize context) then
    Some "local equality/assumption"
  else
    match goal with
    | Op ("sorted", [ x ]) when sorted x -> Some "grade ordering + stable subsequence"
    | Op ("all", [ Op (">", [ x; N z ]) ]) when Z.equal z Z.zero && positive x ->
        Some "filter predicate"
    | Op ("<=", [ Op ("size", [ Op ("compress", [ _; x ]) ]); n ]) -> (
        match (n, length_of x) with
        | V (id, _), Some (Symbol (dimension, _))
          when List.exists
                 (function
                   | Op ("dimension", [ V (i, _); Op (s, []) ]) ->
                       i = id && i = dimension && s <> ""
                   | _ -> false)
                 context ->
            Some "filter length"
        | N n, Some (Known m) when Z.leq m n -> Some "filter length"
        | _ -> None)
    | _ -> None

exception Unsupported

type scalar_query = { answer : Smt.result; omitted_assumptions : int; abstract_values : int }

let scalar_query context goal =
  let declarations = Hashtbl.create 16 in
  let atoms = ref [] in
  let variable id = if id < 0 then "v_m" ^ string_of_int (-id) else "v_" ^ string_of_int id in
  let add name ty = Hashtbl.replace declarations name ty in
  let atom value scalar =
    let value = alpha_normalize value in
    match List.assoc_opt value !atoms with
    | Some name -> name
    | None ->
        let name = "read_" ^ string_of_int (List.length !atoms) in
        atoms := (value, name) :: !atoms;
        add name (Scalar scalar);
        name
  in
  let rec encode = function
    | N n -> if Z.sign n < 0 then Printf.sprintf "(- %s)" (Z.to_string (Z.neg n)) else Z.to_string n
    | B b -> string_of_bool b
    | V (id, (Scalar (Syntax.Bool | Nat | I64 | Integer) as ty)) ->
        let name = variable id in
        add name ty;
        name
    | Op ("projection", _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> raise Unsupported)
    | Op ("index", [ Op ("vector", first :: rest); index ]) ->
        let index = encode index in
        let rec select ordinal value = function
          | [] -> encode value
          | next :: remaining ->
              "(ite (= " ^ index ^ " " ^ string_of_int ordinal ^ ") " ^ encode value ^ " "
              ^ select (ordinal + 1) next remaining
              ^ ")"
        in
        select 0 first rest
    | Op ("index", _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> (
            match (array_shape value, scalar_element value) with
            | None, Some ((Syntax.Bool | Nat | I64 | Integer) as scalar) -> atom value scalar
            | _ -> raise Unsupported))
    | Op ("apply", _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> raise Unsupported)
    | Op ("sum", [ Op ("iota", [ _ ]) ]) as value -> atom value Syntax.Nat
    | Op ("size", [ Op ("compress", _) ]) as value -> atom value Syntax.Nat
    | Op ("ancestorAt", _) as value -> atom value Syntax.Nat
    | Op ("sum", [ Op ("take", [ _; array ]) ]) as value
      when scalar_element array = Some Syntax.Integer ->
        atom value Syntax.Integer
    | Op ("sum", [ array ]) as value -> (
        match scalar_element array with
        | Some ((Syntax.Nat | Integer) as scalar) -> atom value scalar
        | _ -> raise Unsupported)
    | Op (("minimum" | "maximum"), [ array ]) as value -> (
        match scalar_element array with
        | Some ((Syntax.Nat | I64 | Integer) as scalar) -> atom value scalar
        | _ -> raise Unsupported)
    | Op (("foldl" | "foldr"), _) as value -> (
        match expression_type value with
        | Some (Scalar ((Syntax.Bool | Nat | I64 | Integer) as scalar)) -> atom value scalar
        | _ -> raise Unsupported)
    | Op ("axis", [ V (_, Array (_, dimensions)); N axis ]) as value
      when Z.sign axis >= 0 && Z.lt axis (Z.of_int (List.length dimensions)) ->
        atom value Syntax.Nat
    | Op ((("max" | "min") as operation), [ a; b ]) ->
        let a = encode a and b = encode b in
        "(ite ("
        ^ (if operation = "max" then ">=" else "<=")
        ^ " " ^ a ^ " " ^ b ^ ") " ^ a ^ " " ^ b ^ ")"
    | Op ("toInteger", [ value ]) -> (
        match expression_type value with
        | Some (Scalar Syntax.Bool) -> "(ite " ^ encode value ^ " 1 0)"
        | Some (Scalar (Syntax.Nat | I64 | Integer)) -> encode value
        | _ -> raise Unsupported)
    | Op ("size", [ V (id, Array (_, [ Symbol (symbol, _) ])) ]) -> (
        match
          List.find_map
            (function
              | Op ("dimension", [ (V (id, _) as value); Op (_, []) ]) when id = symbol ->
                  Some value
              | _ -> None)
            context
        with
        | Some value -> encode value
        | None ->
            let name = "len_" ^ variable id in
            add name (Scalar Syntax.Nat);
            name)
    | Op ("viewLength", [ V (id, Slice _) ]) ->
        let name = "viewlen_" ^ variable id in
        add name (Scalar Syntax.Nat);
        name
    | Op ("size", [ V (id, Array (_, [ _ ])) ]) ->
        let name = "len_" ^ variable id in
        add name (Scalar Syntax.Nat);
        name
    | Op ((("bufferLength" | "bufferCapacity") as operation), [ V (id, Buffer _) ]) ->
        let name = operation ^ "_" ^ variable id in
        add name (Scalar Syntax.Nat);
        name
    | Op ("size", [ value ]) -> (
        match expression_type value with
        | Some (Array (_, [ Symbol (uid, _) ]))
          when List.exists
                 (function Op ("dimension", [ V (id, _); _ ]) -> id = uid | _ -> false)
                 context ->
            encode (V (uid, Scalar Syntax.Nat))
        | Some (Array (_, [ _ ])) -> atom (Op ("size", [ value ])) Syntax.Nat
        | _ -> raise Unsupported)
    | Op (op, args) ->
        let op =
          match op with
          | "==" | "iff" -> "="
          | "!=" -> "distinct"
          | "and" | "or" | "not" | "+" | "-" | "<" | "<=" | ">" | ">=" -> op
          | "implies" -> "=>"
          | "if" -> "ite"
          | "*" when List.exists (function N _ -> true | _ -> false) args -> "*"
          | _ -> raise Unsupported
        in
        "(" ^ op ^ " " ^ String.concat " " (List.map encode args) ^ ")"
    | _ -> raise Unsupported
  in
  try
    let goal = encode (normalize goal) in
    let original_count = List.length context in
    let context =
      List.filter_map (fun x -> try Some (encode (normalize x)) with Unsupported -> None) context
    in
    let decls =
      Hashtbl.fold
        (fun name ty acc ->
          let sort = if ty = Scalar Syntax.Bool then "Bool" else "Int" in
          let bound =
            match ty with
            | Scalar Syntax.Nat -> [ Printf.sprintf "(assert (>= %s 0))" name ]
            | Scalar Syntax.I64 ->
                [
                  Printf.sprintf
                    "(assert (and (>= %s (- 9223372036854775808)) (<= %s 9223372036854775807)))"
                    name name;
                ]
            | _ -> []
          in
          (Printf.sprintf "(declare-const %s %s)" name sort :: bound) @ acc)
        declarations []
    in
    let script =
      String.concat "\n"
        ([ "(set-logic QF_LIA)" ] @ decls
        @ List.map (fun c -> "(assert " ^ c ^ ")") context
        @ [ "(assert (not " ^ goal ^ "))"; "(check-sat)" ])
    in
    Some
      {
        answer = Smt.check script;
        omitted_assumptions = original_count - List.length context;
        abstract_values = List.length !atoms;
      }
  with Unsupported -> None

let smt context goal =
  match scalar_query context goal with
  | Some { answer = Smt.Unsat; _ } -> Some "trusted cvc5/QF_LIA"
  | _ -> None

let contains_unknown = exists_expression (function Unknown _ -> true | _ -> false)

let scalar_candidates goal =
  let rec collect value =
    let children =
      match value with
      | Op (("forall" | "exists" | "lambda"), _) -> []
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
        (function Op ("existential-evidence", [ _; index ]) -> Some index | _ -> None)
        context)

(* A true bounded existential supplies a valid position and its predicate.
   Witnesses stay inside this logical context and never become source values. *)
let existential_context context goal =
  let opened =
    List.filter_map
      (function Op ("existential-evidence", [ source; _ ]) -> Some source | _ -> None)
      context
  in
  let remaining = ref (max 0 (64 - List.length opened)) in
  let facts = ref context and opened = ref opened in
  let rec visit source =
    let source = normalize source in
    match source with
    | Op ("and", [ a; b ]) ->
        visit a;
        visit b
    | _ when !remaining = 0 || contains_unknown source || List.mem source !opened -> ()
    | _ -> (
        let existential =
          match source with
          | Op ("not", [ Op ("forall", [ binder; domain; body ]) ]) ->
              Op ("exists", [ binder; domain; Op ("not", [ body ]) ])
          | Op ("any", [ array ])
            when Option.is_some (array_shape array) && scalar_element array = Some Syntax.Bool ->
              quantify_cells "exists" array (fun index -> Op ("index", [ array; index ]))
          | value -> value
        in
        match existential with
        | Op ("exists", [ V (id, _); domain; body ]) -> (
            match array_shape domain with
            | Some [ length ] ->
                let index = fresh_symbol !facts goal (Scalar Syntax.Nat) in
                let value =
                  match domain with
                  | Op ("iota", _) -> index
                  | _ -> normalize (Op ("index", [ domain; index ]))
                in
                let predicate = normalize (substitute (IntMap.singleton id value) body) in
                decr remaining;
                opened := source :: !opened;
                facts :=
                  Op ("existential-evidence", [ source; index ])
                  :: normalize (range_condition index length)
                  :: predicate :: !facts;
                visit predicate
            | _ -> ())
        | _ -> ())
  in
  List.iter visit context;
  !facts

let instantiate_universals context goal =
  let rec observations = function
    | Op ("apply", _ :: _) as value -> value :: children value
    | value -> children value
  and children = function
    | Op (("forall" | "exists" | "lambda" | "sum-arm"), _) | Closure _ -> []
    | Gather (a, i) -> List.concat_map observations [ a; i ]
    | Op (_, args) -> List.concat_map observations args
    | _ -> []
  in
  let targets = observations (normalize goal) |> List.sort_uniq compare in
  let targeted = ref [] in
  let targeted_sources = ref [] in
  let rec visit_target binders guards = function
    | Op ("and", [ a; b ]) ->
        visit_target binders guards a;
        visit_target binders guards b
    | Op ("implies", [ condition; body ]) -> visit_target binders (condition :: guards) body
    | Op ("forall", [ (V (_, _) as binder); Op ("iota", [ length ]); body ]) ->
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
            | Op ("lambda", pattern), Op ("lambda", actual)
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
                    let guard = List.fold_right (fun a b -> Op ("and", [ a; b ])) guards (B true) in
                    let consequence =
                      if Option.is_some (rule context guard) || Option.is_some (smt context guard)
                      then conclusion
                      else Op ("implies", [ guard; conclusion ])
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
    | Op ("and", [ a; b ]) -> visit guards a @ visit guards b
    | Op ("implies", [ condition; body ]) -> visit (condition :: guards) body
    | Op ("all", [ array ])
      when Option.is_some (array_shape array) && scalar_element array = Some Syntax.Bool ->
        visit guards (forall_cells array (fun index -> Op ("index", [ array; index ])))
    | Op ("forall", [ V (id, _); domain; body ]) when !remaining > 0 ->
        let instances =
          match normalize domain with
          | Op ("vector", values) -> List.map (fun value -> (value, B true)) values
          | Op ("iota", [ length ]) ->
              List.map (fun value -> (value, range_condition value length)) candidates
          | domain
            when array_shape domain |> Option.fold ~none:false ~some:(fun ds -> List.length ds = 1)
            ->
              List.map
                (fun index ->
                  (Op ("index", [ domain; index ]), range_condition index (Op ("size", [ domain ]))))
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
            Op
              ( "implies",
                [ List.fold_right (fun a b -> Op ("and", [ a; b ])) guards (B true); fact ] );
          ]
  in
  List.sort_uniq compare
    (!targeted @ context
    @ List.map normalize
        (List.concat_map
           (fun fact -> if List.mem fact !targeted_sources then [] else visit [] fact)
           context))

let quantified_context context goal =
  let context = existential_context context goal in
  let context = instantiate_universals context goal in
  existential_context context goal

let extrema_context context goal =
  let rec depends_on bound = function
    | V (id, _) -> List.mem id bound
    | Gather (a, i) -> List.exists (depends_on bound) [ a; i ]
    | Op (_, args) -> List.exists (depends_on bound) args
    | _ -> false
  in
  let rec collect bound = function
    | Op (("lambda" | "sum-arm" | "extremum-evidence"), _) -> []
    | Op (("forall" | "exists"), [ V (id, _); domain; body ]) ->
        collect bound domain @ collect (id :: bound) body
    | Op (("minimum" | "maximum"), [ array ]) as extremum ->
        (if depends_on bound extremum then [] else [ extremum ]) @ collect bound array
    | Gather (a, i) -> List.concat_map (collect bound) [ a; i ]
    | Op (_, args) -> List.concat_map (collect bound) args
    | _ -> []
  in
  let extrema = List.sort_uniq compare (List.concat_map (collect []) (goal :: context)) in
  List.fold_left
    (fun context extremum ->
      let marker = Op ("extremum-evidence", [ extremum ]) in
      if List.mem marker context then context
      else
        let operation, array =
          match extremum with Op (operation, [ array ]) -> (operation, array) | _ -> assert false
        in
        match (array_shape array, scalar_element array) with
        | Some [ length ], Some (Syntax.Nat | I64 | Integer) ->
            let nonempty = normalize (Op (">", [ length; N Z.zero ])) in
            if Option.is_none (rule context nonempty) && Option.is_none (smt context nonempty) then
              context
            else
              let index =
                fresh_symbol context (Op ("extremum-goal", [ goal; extremum ])) (Scalar Syntax.Nat)
              in
              let selected = Op ("index", [ array; index ]) in
              marker
              :: Op
                   ( "forall",
                     [
                       index;
                       Op ("iota", [ length ]);
                       Op ((if operation = "minimum" then "<=" else ">="), [ extremum; selected ]);
                     ] )
              :: Op ("exists", [ index; Op ("iota", [ length ]); Op ("==", [ selected; extremum ]) ])
              :: context
        | _ -> context)
    context extrema

let ordering_formula context goal array =
  let left = fresh_symbol context goal (Scalar Syntax.Nat) in
  let right = fresh_symbol (left :: context) goal (Scalar Syntax.Nat) in
  let length = Op ("size", [ array ]) in
  let comparison = Op ("<=", [ Op ("index", [ array; left ]); Op ("index", [ array; right ]) ]) in
  let body = Op ("implies", [ Op ("<", [ left; right ]); comparison ]) in
  Op
    ( "forall",
      [ left; Op ("iota", [ length ]); Op ("forall", [ right; Op ("iota", [ length ]); body ]) ] )

let ordering_context context goal =
  let facts = List.concat_map conjunction_facts context in
  let rec ordered array =
    sorted array
    || List.mem (Op ("sorted", [ array ])) facts
    || match array with Op ("compress", [ _; source ]) -> ordered source | _ -> false
  in
  let rec collect = function
    | Op (("forall" | "exists" | "lambda" | "sum-arm" | "ordering-evidence"), _) -> []
    | value ->
        let children = match value with Op (_, args) -> List.concat_map collect args | _ -> [] in
        if
          match (array_shape value, scalar_element value) with
          | Some [ _ ], Some (Syntax.Nat | I64 | Integer) -> ordered value
          | _ -> false
        then value :: children
        else children
  in
  List.fold_left
    (fun context array ->
      let marker = Op ("ordering-evidence", [ array ]) in
      if List.mem marker context then context
      else marker :: ordering_formula context goal array :: context)
    context
    (List.sort_uniq compare (List.concat_map collect (goal :: context)))

(* A parent vector denotes a total function on its finite index set. A graph
   premise records a power of that function, rather than only idempotence. *)
let parent_vector_rule context goal =
  let facts = List.concat_map conjunction_facts context in
  let scalar goal =
    let goal = normalize goal in
    let context = instantiate_universals context goal in
    Option.is_some (rule context goal) || Option.is_some (smt context goal)
  in
  let size array = normalize (Op ("size", [ array ])) in
  let equal a b = scalar (Op ("==", [ a; b ])) in
  let nonnegative value = scalar (Op (">=", [ value; N Z.zero ])) in
  let vector value =
    (scalar_element value = Some Syntax.Nat
    ||
    match value with
    | Op ("vector", values) -> List.for_all (function N n -> Z.sign n >= 0 | _ -> false) values
    | _ -> false)
    && match array_shape value with Some [ _ ] -> true | _ -> false
  in
  let parents =
    let rec collect = function
      | Op ("ancestorAt", parent :: args) | Op ("ancestor", parent :: args) ->
          parent :: List.concat_map collect args
      | Gather (a, i) -> List.concat_map collect [ a; i ]
      | Op (_, args) -> List.concat_map collect args
      | _ -> []
    in
    List.sort_uniq compare (List.concat_map collect (goal :: facts))
  in
  let valid parent =
    let index = fresh_symbol context goal (Scalar Syntax.Nat) in
    let context = range_condition index (size parent) :: context in
    let goal = range_condition (Op ("index", [ parent; index ])) (size parent) in
    let rec prove = function
      | Op ("and", [ a; b ]) -> prove a && prove b
      | goal ->
          let goal = normalize goal in
          let context = instantiate_universals context goal in
          Option.is_some (rule context goal) || Option.is_some (smt context goal)
    in
    vector parent && prove goal
  in
  let solve parent =
    let summaries =
      List.filter_map
        (function
          | Op
              ( "forall",
                [
                  V (id, _);
                  Op ("iota", [ length ]);
                  Op
                    ( "==",
                      [
                        Op ("index", [ array; V (index, _) ]);
                        Op ("ancestorAt", [ source; V (start, _); steps ]);
                      ] );
                ] )
            when id = index && id = start && source = parent && vector array
                 && equal length (size array)
                 && equal length (size parent)
                 && nonnegative steps
                 && (not (contains_expression (V (id, Scalar Syntax.Nat)) steps))
                 && (not (contains_expression (V (id, Scalar Syntax.Nat)) parent))
                 && not (contains_expression (V (id, Scalar Syntax.Nat)) array) ->
              Some (array, steps)
          | _ -> None)
        facts
    in
    let rec path = function
      | Op ("ancestorAt", [ source; index; steps ]) when source = parent && nonnegative steps ->
          let start, previous, _ = path index in
          (start, normalize (Op ("+", [ previous; steps ])), true)
      | (Gather (array, index) | Op ("index", [ array; index ]))
        when array = parent || List.mem_assoc array summaries ->
          let steps = if array = parent then N Z.one else List.assoc array summaries in
          let start, previous, _ = path index in
          (start, normalize (Op ("+", [ previous; steps ])), true)
      | index -> (index, N Z.zero, false)
    in
    let in_range index = nonnegative index && scalar (Op ("<", [ index; size parent ])) in
    let forest_depths () =
      List.filter_map
        (function
          | Op
              ( "forall",
                [
                  (V (_, _) as index);
                  Op ("iota", [ length ]);
                  Op
                    ( "or",
                      [
                        Op ("==", [ Op ("index", [ source; same ]); other ]);
                        Op
                          ( "<",
                            [
                              Op ("index", [ depth; Op ("index", [ source2; same2 ]) ]);
                              Op ("index", [ depth2; same3 ]);
                            ] );
                      ] );
                ] ) ->
              if
                source = parent && source2 = parent && same = index && other = index
                && same2 = index && same3 = index && depth = depth2 && vector depth
                && (not (contains_expression index depth))
                && (not (contains_expression index parent))
                && equal length (size parent)
                && equal (size depth) (size parent)
              then Some depth
              else None
          | _ -> None)
        facts
    in
    let solved =
      match goal with
      | Op ("==", [ left; right ]) ->
          let start, steps, advanced = path left in
          let other, count, advanced2 = path right in
          (advanced || advanced2) && equal start other && in_range start
          && (equal steps count
             || forest_depths () <> []
                && scalar (Op (">=", [ steps; Op ("-", [ size parent; N Z.one ]) ]))
                && scalar (Op (">=", [ count; Op ("-", [ size parent; N Z.one ]) ])))
      | Op ("<", [ Op ("index", [ depth; endpoint ]); Op ("index", [ same; index ]) ])
        when depth = same && List.mem depth (forest_depths ()) ->
          let start, steps, _ = path endpoint in
          equal start index && in_range index
          && scalar (Op (">", [ steps; N Z.zero ]))
          && scalar (Op ("!=", [ Op ("index", [ parent; index ]); index ]))
      | Op ("<", [ endpoint; bound ]) ->
          let start, _, advanced = path endpoint in
          advanced && in_range start && scalar (Op ("<=", [ size parent; bound ]))
      | Op (">=", [ endpoint; N zero ]) when Z.equal zero Z.zero ->
          let start, _, advanced = path endpoint in
          advanced && in_range start
      | Op ("ancestor", [ source; index; endpoint ]) when source = parent ->
          let start, _, _ = path endpoint in
          equal start index && in_range index
      | _ -> false
    in
    solved && valid parent
  in
  let commutes left right =
    match (left, right) with
    | ( Op ("index", [ rename; Op ("ancestorAt", [ parent; start; steps ]) ]),
        Op ("ancestorAt", [ renamed; Op ("index", [ same; other ]); count ]) )
      when rename = same && equal start other && equal steps count && nonnegative steps
           && vector rename
           && equal (size rename) (size parent)
           && nonnegative start
           && scalar (Op ("<", [ start; size parent ])) ->
        let point = fresh_symbol context goal (Scalar Syntax.Nat) in
        let assumptions = range_condition point (size parent) :: context in
        let target_bound = Op ("<", [ Op ("index", [ rename; point ]); size renamed ]) in
        let bounded =
          let target_bound = normalize target_bound in
          let assumptions = instantiate_universals assumptions target_bound in
          Option.is_some (rule assumptions target_bound)
          || Option.is_some (smt assumptions target_bound)
        in
        let graph =
          List.exists
            (function
              | Op
                  ( "forall",
                    [
                      (V (_, _) as index);
                      Op ("iota", [ length ]);
                      Op
                        ( "==",
                          [
                            Op ("index", [ next; Op ("index", [ mapping; same ]) ]);
                            Op ("index", [ mapping2; Op ("index", [ previous; same2 ]) ]);
                          ] );
                    ] ) ->
                  next = renamed && mapping = rename && mapping2 = rename && previous = parent
                  && same = index && same2 = index
                  && equal length (size parent)
                  && not (List.exists (contains_expression index) [ parent; renamed; rename ])
              | _ -> false)
            facts
        in
        bounded && graph && valid parent && valid renamed
    | _ -> false
  in
  let renamed =
    match goal with Op ("==", [ a; b ]) -> commutes a b || commutes b a | _ -> false
  in
  if renamed || List.exists solve parents then Some "parent vector powers and finite forest bound"
  else None

let selection_context context goal =
  let scalar proposition =
    let proposition = normalize proposition in
    Option.is_some (rule context proposition) || Option.is_some (smt context proposition)
  in
  let rec collect = function
    | Op (("forall" | "exists" | "lambda" | "sum-arm"), _) -> []
    | Op ("compress", [ mask; data ]) as selected ->
        let bounds =
          match (array_shape mask, array_shape data) with
          | Some [ m ], Some [ n ]
            when scalar_element mask = Some Syntax.Bool
                 && scalar (Op ("==", [ m; n ]))
                 &&
                 match normalize n with
                 | N value -> Z.sign value >= 0
                 | V (_, Scalar Syntax.Nat) -> true
                 | _ -> scalar (Op (">=", [ n; N Z.zero ])) ->
              [ Op ("<=", [ Op ("size", [ selected ]); n ]) ]
          | _ -> []
        in
        bounds @ collect mask @ collect data
    | Gather (a, i) -> List.concat_map collect [ a; i ]
    | Op (_, args) -> List.concat_map collect args
    | _ -> []
  in
  let bounds = List.sort_uniq compare (List.concat_map collect (goal :: context)) in
  if bounds = [] then context else (Op ("selection-rules", []) :: bounds) @ context

let selection_prefix_rule context goal =
  let scalar proposition =
    let proposition = normalize proposition in
    Option.is_some (rule context proposition) || Option.is_some (smt context proposition)
  in
  let equal left right = scalar (Op ("==", [ left; right ])) in
  let prefix = function
    | Op ("compress", [ Op ("take", [ i; mask ]); Op ("take", [ j; data ]) ]) when i = j ->
        Some (i, mask, data)
    | _ -> None
  in
  let valid i mask data =
    scalar_element mask = Some Syntax.Bool
    &&
    match (array_shape mask, array_shape data) with
    | Some [ m ], Some [ n ] -> equal m n && scalar (range_condition i n)
    | _ -> false
  in
  let extension selected complete value =
    match (prefix selected, prefix complete) with
    | Some (i, mask, data), Some (next, other, source)
      when mask = other && data = source && valid i mask data
           && equal next (Op ("+", [ i; N Z.one ])) -> (
        let decision = normalize (Op ("index", [ mask; i ])) in
        match value with
        | Some value -> scalar decision && equal value (Op ("index", [ data; i ]))
        | None -> scalar (Op ("not", [ decision ])))
    | _ -> false
  in
  let complete selected full =
    match (prefix selected, full) with
    | Some (i, mask, data), Op ("compress", [ other; source ]) when mask = other && data = source
      -> (
        match (array_shape mask, array_shape data) with
        | Some [ m ], Some [ n ] -> scalar_element mask = Some Syntax.Bool && equal m n && equal i n
        | _ -> false)
    | _ -> false
  in
  let prove a b =
    let empty =
      match (a, b) with
      | Op ("compress", [ mask; data ]), Op ("vector", []) -> (
          scalar_element mask = Some Syntax.Bool
          &&
          match (array_shape mask, array_shape data) with
          | Some [ m ], Some [ n ] -> equal m (N Z.zero) && equal n (N Z.zero)
          | _ -> false)
      | _ -> false
    in
    empty || complete a b || extension a b None
    ||
    match a with
    | Op ("concat", [ selected; Op ("vector", [ value ]) ]) -> extension selected b (Some value)
    | _ -> false
  in
  match normalize goal with
  | Op ("==", [ a; b ]) when prove a b || prove b a -> Some "stable selection prefix"
  | _ -> None

let fold_boundary_context context goal =
  let rec has_fold = function
    | Op (("foldl" | "foldr" | "scanl" | "sum"), _) -> true
    | Gather (a, i) -> List.exists has_fold [ a; i ]
    | Op (_, args) -> List.exists has_fold args
    | _ -> false
  in
  let decisions = Hashtbl.create 8 in
  let equal cut array =
    let condition = Op ("==", [ cut; Op ("size", [ array ]) ]) in
    match Hashtbl.find_opt decisions condition with
    | Some valid -> valid
    | None ->
        let valid = Option.is_some (smt context condition) in
        Hashtbl.add decisions condition valid;
        valid
  in
  let rec rewrite = function
    | Op (("forall" | "exists" | "lambda" | "sum-arm"), _) as value -> value
    | Gather (a, i) -> normalize (Gather (rewrite a, rewrite i))
    | Op (name, args) -> (
        let args = List.map rewrite args in
        match (name, args) with
        | ("take" | "drop"), [ cut; array ]
          when Option.is_some (array_shape array) && equal cut array ->
            if name = "take" then array else Op ("vector", [])
        | _ -> normalize (Op (name, args)))
    | value -> value
  in
  if List.exists has_fold (goal :: context) then (List.map rewrite context, rewrite goal)
  else (context, goal)

let callback_context context goal =
  (* Establish argument equalities before identifying two pure observations. *)
  let rec applications = function
    | Op ("apply", _ :: arguments) as value -> List.concat_map applications arguments @ [ value ]
    | Op (("forall" | "exists" | "lambda"), _) | Closure _ -> []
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
    | Op ("apply", _) -> true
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
      | Op ("tuple", xs), Op ("tuple", ys) when List.length xs = List.length ys ->
          List.for_all2 (equal substitutions) xs ys
      | _ -> (
          let key = (left, right, substitutions) in
          match Hashtbl.find_opt equalities key with
          | Some answer -> answer
          | None ->
              let answer =
                Option.is_some
                  (smt
                     (List.map (replace substitutions) arithmetic_context)
                     (Op ("==", [ left; right ])))
                || Option.is_some
                     (smt (List.map (replace substitutions) context) (Op ("==", [ left; right ])))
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
          | Op ("apply", callback :: arguments) ->
              List.find_opt
                (function
                  | Op ("apply", other :: actuals)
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
  | Some (Record (name, _, _, fields)) -> Some (name, List.length fields)
  | Some (Product fields) -> Some ("tuple", List.length fields)
  | _ -> (
      match value with
      | Op (name, fields) when name = "tuple" -> Some (name, List.length fields)
      | Op (name, fields) when String.starts_with ~prefix:"record:" name ->
          Some (String.sub name 7 (String.length name - 7), List.length fields)
      | _ -> None)

let structural_field_count left right =
  match (structural_layout left, structural_layout right) with
  | Some a, Some b when a = b -> Some (snd a)
  | Some _, Some _ -> None
  | Some (_, count), None | None, Some (_, count) -> Some count
  | None, None -> None

let structural_context context =
  let rec fields = function
    | Op ("implies", [ guard; fact ]) ->
        List.map (fun consequence -> Op ("implies", [ guard; consequence ])) (fields fact)
    | Op ("and", [ left; right ]) -> fields left @ fields right
    | Op ("==", [ left; right ]) -> (
        match structural_field_count left right with
        | Some count ->
            List.init count (fun index ->
                normalize
                  (Op
                     ( "==",
                       [
                         Op ("projection", [ left; N (Z.of_int index) ]);
                         Op ("projection", [ right; N (Z.of_int index) ]);
                       ] )))
        | None -> [])
    | _ -> []
  in
  let fields = List.concat_map fields context in
  if fields = [] then context
  else List.sort_uniq compare ((Op ("value-structure-rules", []) :: fields) @ context)

let rec establish context goal =
  if match goal with Op (("forall" | "exists"), [ _; Op ("vector", []); _ ]) -> true | _ -> false
  then match goal with Op ("forall", _) -> Some "empty bounded forall" | _ -> None
  else if contains_unknown goal then None
  else if List.exists has_application (goal :: context) && Option.is_some (rule context goal) then
    rule context goal
  else if
    List.exists has_application (goal :: context)
    &&
    match normalize goal with Op ("forall", [ V _; Op ("iota", [ _ ]); _ ]) -> true | _ -> false
  then
    let binder, length, body =
      match normalize goal with
      | Op ("forall", [ V (id, typ); Op ("iota", [ length ]); body ]) -> ((id, typ), length, body)
      | _ -> assert false
    in
    let id, typ = binder in
    let index = fresh_symbol context goal typ in
    if
      Option.is_some
        (establish
           (range_condition index length :: context)
           (substitute (IntMap.singleton id index) body))
    then Some "bounded forall"
    else None
  else if
    (not (has_application goal))
    && List.exists has_application context
    && Option.is_some (smt context goal)
  then smt context goal
  else
    let context = List.filter (fun fact -> not (contains_unknown fact)) context in
    let context, goal = array_context context goal in
    let context, goal = fold_boundary_context context goal in
    let context = extrema_context context goal in
    let context = ordering_context context goal in
    let context = selection_context context goal in
    let context = quantified_context context goal in
    let context, goal = array_context context goal in
    let context = structural_context context in
    let immediate =
      match rule context goal with
      | Some _ as solved -> solved
      | None when List.exists has_application (goal :: context) -> smt context goal
      | None -> None
    in
    let context, goal =
      if Option.is_some immediate then (context, goal)
      else
        match normalize goal with
        | Op (("forall" | "exists" | "and" | "or" | "implies" | "iff" | "defined"), _) ->
            (context, goal)
        | _ -> callback_context context goal
    in
    match match immediate with Some _ -> immediate | None -> rule context goal with
    | Some rule -> Some rule
    | None when Option.is_some (selection_prefix_rule context goal) ->
        Some "stable selection prefix"
    | None when Option.is_some (parent_vector_rule context (normalize goal)) ->
        Some "parent vector powers and finite forest bound"
    | None -> (
        match List.find_map first_match (List.map normalize (goal :: context)) with
        | Some selected ->
            if
              List.for_all
                (fun (goal, context) ->
                  List.exists (fun condition -> normalize condition = B false) context
                  || Option.is_some (establish context goal))
                (match_cases (List.map normalize context) (normalize goal) selected)
            then Some "exhaustive match cases"
            else None
        | None -> (
            match normalize goal with
            | Op ("defined", [ Op ("apply", _) ]) ->
                let admitted context goal =
                  let rec guarded guards = function
                    | Op ("implies", [ premise; conclusion ]) ->
                        guarded (premise :: guards) conclusion
                    | conclusion ->
                        alpha_normalize conclusion = alpha_normalize goal
                        && List.for_all
                             (fun guard -> Option.is_some (establish context guard))
                             guards
                  in
                  List.exists (guarded []) context
                in
                if admitted context goal then Some "guarded callback domain"
                else
                  let context, goal = callback_context context goal in
                  if admitted context goal then Some "guarded callback domain" else None
            | Op ("sorted", [ array ])
              when match (array_shape array, scalar_element array) with
                   | Some [ _ ], Some (Syntax.Nat | I64 | Integer) -> true
                   | _ -> false -> (
                match array with
                | Op ("compress", [ _; source ])
                  when Option.is_some (establish context (Op ("sorted", [ source ]))) ->
                    Some "sorted stable subsequence"
                | _ -> establish context (ordering_formula context goal array))
            | Op ((("forall" | "exists") as quantifier), [ V (id, typ); domain; body ]) ->
                let prove value assumptions =
                  let predicate = substitute (IntMap.singleton id value) body in
                  Option.is_some (establish (assumptions @ context) predicate)
                in
                let solved =
                  match normalize domain with
                  | Op ("vector", values) ->
                      (if quantifier = "forall" then List.for_all else List.exists)
                        (fun value -> prove value [])
                        values
                  | Op ("iota", [ N length ]) when Z.equal length Z.zero -> quantifier = "forall"
                  | Op ("iota", [ length ]) when quantifier = "forall" ->
                      let index = fresh_symbol context goal typ in
                      prove index [ range_condition index length ]
                  | Op ("iota", [ length ]) ->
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
                      let length = Op ("size", [ domain ]) in
                      if quantifier = "forall" then
                        let index = fresh_symbol context goal (Scalar Syntax.Nat) in
                        prove
                          (normalize (Op ("index", [ domain; index ])))
                          [ range_condition index length ]
                      else
                        List.exists
                          (fun index ->
                            Option.is_some (establish context (range_condition index length))
                            && prove (normalize (Op ("index", [ domain; index ]))) [])
                          (witness_candidates context goal)
                  | _ -> false
                in
                if solved then Some ("bounded " ^ quantifier) else None
            | Op ("not", [ Op ((("forall" | "exists") as quantifier), [ binder; domain; body ]) ])
              ->
                establish context
                  (Op
                     ( (if quantifier = "forall" then "exists" else "forall"),
                       [ binder; domain; Op ("not", [ body ]) ] ))
            | Op ((("all" | "any") as quantifier), [ array ]) -> (
                match (array_shape array, scalar_element array) with
                | Some _, Some Syntax.Bool ->
                    establish context
                      (quantify_cells
                         (if quantifier = "all" then "forall" else "exists")
                         array
                         (fun index -> Op ("index", [ array; index ])))
                | _ -> None)
            | Op ("and", [ a; b ])
              when Option.is_some (establish context a) && Option.is_some (establish context b) ->
                Some "conjunction"
            | Op ("implies", [ a; _ ]) when Option.is_some (establish context (Op ("not", [ a ])))
              ->
                Some "vacuous implication"
            | Op ("implies", [ a; b ]) -> establish (a :: context) b
            | Op ("iff", [ a; b ])
              when Option.is_some (establish (a :: context) b)
                   && Option.is_some (establish (b :: context) a) ->
                Some "logical equivalence"
            | Op ("or", [ a; b ])
              when Option.is_some (establish context a) || Option.is_some (establish context b) ->
                Some "disjunction"
            | Op ("sameShape", [ a; b ]) -> (
                match (array_shape a, array_shape b) with
                | Some left, Some right
                  when List.length left = List.length right
                       && List.for_all2
                            (fun x y -> Option.is_some (establish context (Op ("==", [ x; y ]))))
                            left right ->
                    Some "array shape equality"
                | _ -> None)
            | Op ("==", [ Op ("index", [ a; i ]); Op ("index", [ b; j ]) ])
              when a = b
                   && Option.is_some (array_shape a)
                   && array_shape i = None
                   && array_shape j = None ->
                if Option.is_some (establish context (Op ("==", [ i; j ]))) then
                  Some "array coordinate congruence"
                else smt context goal
            | Op
                ( "==",
                  [
                    Op ("if", [ Op ("==", [ i; j ]); _; Op ("index", [ x; k ]) ]);
                    Op ("index", [ y; l ]);
                  ] )
              when x = y && k = l && Option.is_some (smt context (Op ("!=", [ i; j ]))) ->
                Some "single-element update frame"
            | Op ("==", [ Op ("writeRange", [ contents; length; B true; _ ]); original ])
              when contents = original
                   && Option.is_some (establish context (Op ("==", [ length; N Z.zero ]))) ->
                Some "empty prefix frame"
            | Op
                ( "==",
                  [
                    Op
                      ( "segment",
                        [ Op ("segmentReplace", [ contents; start; length; _ ]); offset; extent ] );
                    original;
                  ] )
              when original = normalize (Op ("segment", [ contents; offset; extent ]))
                   && Option.is_some
                        (establish context
                           (Op
                              ( "or",
                                [
                                  Op ("<=", [ Op ("+", [ start; length ]); offset ]);
                                  Op ("<=", [ Op ("+", [ offset; extent ]); start ]);
                                ] ))) ->
                Some "borrowed interval frame"
            | Op ("==", [ Op ("index", [ Op ("update", [ x; i; _ ]); j ]); Op ("index", [ y; k ]) ])
              when x = y && j = k && Option.is_some (smt context (Op ("!=", [ i; j ]))) ->
                Some "single-element update frame"
            | Op
                ( "==",
                  [
                    Op ("index", [ Op ("scatter", [ x; indices; _ ]); coordinate ]);
                    Op ("index", [ y; same ]);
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
                    Some "scatter coordinate frame"
                | _ -> None)
            | Op
                ( "==",
                  [
                    Op ("+", [ s; Op ("max", [ N z; Op ("index", [ x; i ]) ]) ]);
                    Op
                      ("sum", [ Op ("max", [ N zero; Op ("take", [ Op ("+", [ j; N one ]); y ]) ]) ]);
                  ] )
              when x = y && i = j && Z.equal z Z.zero && Z.equal zero Z.zero && Z.equal one Z.one
                   && match x with V (_, Array (Scalar Syntax.Integer, _)) -> true | _ -> false ->
                let prefix =
                  Op ("==", [ s; Op ("sum", [ Op ("max", [ N Z.zero; Op ("take", [ i; x ]) ]) ]) ])
                in
                if
                  List.mem prefix context
                  && Option.is_some (smt context (Op ("<", [ i; Op ("size", [ x ]) ])))
                then Some "exact integer positive-prefix extension"
                else None
            | Op ("==", [ s; Op ("sum", [ Op ("max", [ N zero; x ]) ]) ]) when Z.equal zero Z.zero
              -> (
                let candidate =
                  List.find_map
                    (function
                      | Op ("==", [ t; Op ("sum", [ Op ("max", [ N z; Op ("take", [ i; y ]) ]) ]) ])
                        when s = t && x = y && Z.equal z Z.zero ->
                          Some i
                      | _ -> None)
                    context
                in
                match candidate with
                | Some i when Option.is_some (smt context (Op ("==", [ i; Op ("size", [ x ]) ]))) ->
                    Some "complete prefix"
                | _ -> smt context goal)
            | Op ("==", [ a; b ])
              when match (a, b) with
                   | ( Op ("concat", [ Op ("take", [ k; xs ]); Op ("vector", [ _ ]) ]),
                       Op ("take", [ Op ("+", [ other; N one ]); zs ]) ) ->
                       k = other && xs = zs && Z.equal one Z.one
                   | _ -> false ->
                let k, xs, element =
                  match a with
                  | Op ("concat", [ Op ("take", [ k; xs ]); Op ("vector", [ element ]) ]) ->
                      (k, xs, element)
                  | _ -> assert false
                in
                if
                  Option.is_some (establish context (range_condition k (Op ("size", [ xs ]))))
                  && Option.is_some
                       (establish context (Op ("==", [ element; Op ("index", [ xs; k ]) ])))
                then Some "array prefix extension"
                else None
            | Op ("==", [ a; b ]) when Option.is_some (structural_field_count a b) ->
                let count = Option.get (structural_field_count a b) in
                if
                  List.for_all
                    (fun index ->
                      Option.is_some
                        (establish context
                           (Op
                              ( "==",
                                [
                                  Op ("projection", [ a; N (Z.of_int index) ]);
                                  Op ("projection", [ b; N (Z.of_int index) ]);
                                ] ))))
                    (List.init count Fun.id)
                then Some "structural value extensionality"
                else None
            | Op ("==", [ a; b ])
              when Option.is_some (array_shape a) && Option.is_some (array_shape b) ->
                let left = Option.get (array_shape a) and right = Option.get (array_shape b) in
                if
                  List.length left <> List.length right
                  || not
                       (List.for_all2
                          (fun x y -> Option.is_some (establish context (Op ("==", [ x; y ]))))
                          left right)
                then None
                else
                  let coordinates = fresh_coordinates context goal left in
                  let assumptions = List.rev_map2 range_condition coordinates left in
                  let index = coordinate_value coordinates in
                  if
                    Option.is_some
                      (establish (assumptions @ context)
                         (Op ("==", [ Op ("index", [ a; index ]); Op ("index", [ b; index ]) ])))
                  then Some "array extensionality"
                  else None
            | _ -> smt context goal))

let find_function p name = List.find (fun f -> f.source.name = name) (Core.functions p)

let call_substitution p call =
  let callee = find_function p call.callee in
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

let inline_calls p ~caller subject =
  let origins = (Core.syntax p).module_origins in
  let same_module name =
    origins = [] || List.assoc_opt caller origins = List.assoc_opt name origins
  in
  let rec expand path = function
    | Closure (source, body) -> Closure (source, expand path body)
    | Op (name, Op ("callsite", [ N site ]) :: args) when String.starts_with ~prefix:"call:" name
      -> (
        let name = String.sub name 5 (String.length name - 5) in
        let args = List.map (expand path) args in
        let fn = find_function p name in
        let residual = Op ("call:" ^ name, Op ("callsite", [ N site ]) :: args) in
        if fn.source.effects <> [] then Unknown (Z.to_int site)
        else if List.mem name path || fn.requires <> [] || not (same_module name) then residual
        else
          let env =
            List.fold_left2 (fun env b a -> IntMap.add b.uid a env) IntMap.empty fn.parameters args
          in
          let env =
            List.fold_left
              (fun env dimension ->
                match dimension_argument dimension.uid fn.parameters args with
                | Some argument -> IntMap.add dimension.uid argument env
                | None -> env)
              env fn.dimensions
          in
          let rec summarize env = function
            | [ { operation = Return term; _ } ] -> Some (substitute env (expression_of_term term))
            | { operation = Bind (b, term); _ } :: rest ->
                summarize (IntMap.add b.uid (substitute env (expression_of_term term)) env) rest
            | _ -> None
          and expression_of_term term = expression term in
          match
            if List.for_all (fun dimension -> IntMap.mem dimension.uid env) fn.dimensions then
              summarize env fn.body
            else None
          with
          | Some body when not (contains_unknown body) -> expand (name :: path) body
          | Some _ -> Unknown (-1)
          | None -> residual)
    | Gather (a, i) -> Gather (expand path a, expand path i)
    | Op (name, args) -> Op (name, List.map (expand path) args)
    | value -> value
  in
  expand [] subject

let make_evidence subject goal assumptions proposition solved =
  let structural =
    exists_expression (function
      | V
          ( _,
            (Record _ | Product _ | Array ((Record _ | Product _ | Array _ | Sum _ | Result _), _))
          ) ->
          true
      | Op (name, _) ->
          name = "tuple" || name = "value-structure-rules"
          || String.starts_with ~prefix:"record:" name
      | _ -> false)
  in
  let structural_dependencies =
    if Option.is_some solved && List.exists structural (proposition :: assumptions) then
      [ "trusted value structure and array extensionality rules" ]
    else []
  in
  let extrema_assumptions = extrema_context assumptions proposition in
  let extremum =
    exists_expression (function Op (("minimum" | "maximum"), _) -> true | _ -> false)
  in
  let extrema_dependencies =
    if Option.is_some solved && List.exists extremum (proposition :: assumptions) then
      [ "trusted finite extrema rules"; "proof rules"; "VC encoder"; "cvc5" ]
    else []
  in
  let assumptions = extrema_assumptions in
  let assumptions = ordering_context assumptions proposition in
  let fold =
    exists_expression (function Op (("foldl" | "foldr" | "scanl"), _) -> true | _ -> false)
  in
  let fold_dependencies =
    if Option.is_some solved && List.exists fold (proposition :: assumptions) then
      [ "trusted ordered fold and scan rules" ]
    else []
  in
  let existential =
    exists_expression (function
      | Op (("exists" | "any"), _) | Op ("not", [ Op ("forall", _) ]) -> true
      | _ -> false)
  in
  let existential_assumptions =
    if List.exists existential assumptions then
      let context, goal = array_context assumptions proposition in
      quantified_context context goal
    else assumptions
  in
  let existential_dependencies =
    if
      Option.is_some solved
      && List.exists
           (function Op ("existential-evidence", _) -> true | _ -> false)
           existential_assumptions
    then
      [
        "trusted bounded existential elimination";
        "proof rules";
        "primitive contracts";
        "VC encoder";
        "cvc5";
      ]
    else []
  in
  let assumptions = existential_assumptions in
  let equality_dependencies =
    if Option.is_some solved then
      let context, _ = array_context assumptions proposition in
      if List.mem (Op ("array-equality-rules", [])) context then [ "trusted array equality rules" ]
      else []
    else []
  in
  let ancestry =
    exists_expression (function Op (("ancestorAt" | "ancestor"), _) -> true | _ -> false)
  in
  let selection = exists_expression (function Op ("compress", _) -> true | _ -> false) in
  let ordering_dependencies =
    let ordering =
      exists_expression (function
        | Op (("sorted" | "grade" | "ordering-evidence"), _) -> true
        | _ -> false)
    in
    if Option.is_some solved then
      let enriched = ordering_context assumptions proposition in
      if enriched <> assumptions || List.exists ordering (proposition :: assumptions) then
        [
          "trusted finite ordering rules";
          "proof rules";
          "primitive contracts";
          "VC encoder";
          "cvc5";
        ]
      else []
    else []
  in
  let tabulation = exists_expression (function Op ("tabulate", _) -> true | _ -> false) in
  let tabulation_dependencies =
    if Option.is_some solved && List.exists tabulation (proposition :: assumptions) then
      [
        "trusted fixed-rank tabulation rules";
        "proof rules";
        "primitive contracts";
        "VC encoder";
        "cvc5";
      ]
    else []
  in
  {
    subject;
    goal;
    assumptions;
    proposition;
    status = (if Option.is_some solved then "proved" else "unproved");
    rule = Option.value solved ~default:"remaining mathematical obligation";
    dependencies =
      (structural_dependencies @ tabulation_dependencies @ ordering_dependencies
     @ extrema_dependencies @ fold_dependencies @ existential_dependencies @ equality_dependencies
      @ (if solved = Some "array induction" then [ "trusted vector induction" ] else [])
      @ (if Option.is_some solved && List.exists has_reverse (proposition :: assumptions) then
           [ "trusted vector reversal rules" ]
         else [])
      @ (if Option.is_some solved && List.exists selection (proposition :: assumptions) then
           [ "trusted stable selection rules" ]
         else [])
      @ (if Option.is_some solved && List.exists ancestry (proposition :: assumptions) then
           [ "trusted parent vector model and finite forest rules" ]
         else [])
      @ List.filter_map
          (function
            | Op ("loop-frame", []) -> Some "trusted SCI loop frame"
            | Op ("buffer-state-rules", []) -> Some "trusted buffer state rules"
            | Op ("array-equality-rules", []) -> Some "trusted array equality rules"
            | Op ("selection-rules", []) -> Some "trusted stable selection rules"
            | Op ("proof-dependency", [ Op (name, []) ]) -> Some name
            | Op ("rank-lifting-rules", []) -> Some "trusted rank cell rules"
            | Op ("axis-permutation-rules", []) -> Some "trusted finite axis permutation rules"
            | Op ("reshape-rules", []) -> Some "trusted row-major reshape rules"
            | Op ("reverse-rules", []) -> Some "trusted vector reversal rules"
            | Op ("callback-rules", []) -> Some "trusted pure callback rules"
            | Op (name, []) when String.starts_with ~prefix:"theorem:" name -> Some name
            | Op (name, []) when String.starts_with ~prefix:"contract:" name -> Some name
            | _ -> None)
          assumptions
      @
      match solved with
      | Some "trusted cvc5/QF_LIA" -> [ "VC encoder"; "cvc5" ]
      | Some
          ( "single-element update frame" | "scatter coordinate frame" | "borrowed interval frame"
          | "empty prefix frame" | "disjunction" | "logical equivalence"
          | "exact integer positive-prefix extension" | "complete prefix" | "array extensionality"
          | "bounded forall" | "bounded exists" | "natural induction" | "array induction"
          | "induction hypothesis" | "exhaustive match cases" | "array prefix extension"
          | "stable selection prefix" | "inconsistent induction premises"
          | "parent vector powers and finite forest bound" | "array coordinate congruence"
          | "vacuous implication" | "guarded callback domain" | "structural value extensionality" )
        ->
          [ "proof rules"; "primitive contracts"; "VC encoder"; "cvc5" ]
      | Some _ -> [ "proof rules"; "primitive contracts" ]
      | None -> []);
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
                dimensions env typ (Op ("projection", [ value; N (Z.of_int index) ]))))
          (Some env)
          (List.mapi (fun i t -> (i, t)) fields)
    | Record (_, _, _, fields) ->
        List.fold_left
          (fun env (index, (_, typ)) ->
            Option.bind env (fun env ->
                dimensions env typ (Op ("projection", [ value; N (Z.of_int index) ]))))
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
    let pending () = [ Op ("value-shape", [ value ]) ] in
    let project index = normalize (Op ("projection", [ value; N (Z.of_int index) ])) in
    match (expected, actual) with
    | Array (wanted, dimensions), Array (element, axes) -> (
        match array_shape value with
        | Some shape when List.length shape = List.length dimensions ->
            let extents =
              List.filter_map
                (fun (dimension, extent) ->
                  match dimension with
                  | Dynamic _ -> None
                  | Known n -> Some (Op ("==", [ N n; extent ]))
                  | Symbol (uid, _) ->
                      Some (Op ("==", [ substitute env (V (uid, Scalar Syntax.Nat)); extent ])))
                (List.combine dimensions shape)
            in
            if needs_shape_check wanted element then
              let reserved = IntMap.bindings env |> List.map snd in
              let indices = fresh_coordinates reserved value shape in
              let contents = normalize (Op ("index", [ value; coordinate_value indices ])) in
              let domains = value_shape_goals env wanted element contents in
              extents @ List.map (bind_coordinates "forall" indices shape) domains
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
    | Result (yes, no), Result (actual_yes, actual_no) -> (
        match normalize value with
        | Op ("Ok", [ payload ]) -> value_shape_goals env yes actual_yes payload
        | Op ("Err", [ payload ]) -> value_shape_goals env no actual_no payload
        | _ -> pending ())
    | Sum (_, _, wanted), Sum (_, _, variants) -> (
        match normalize value with
        | Op ("variant", [ _; Op (tag, []); payload ]) ->
            value_shape_goals env
              (Option.get (List.assoc tag wanted))
              (Option.get (List.assoc tag variants))
              payload
        | Op ("variant", [ _; _ ]) -> []
        | _ -> pending ())
    | _ -> pending ()

let rec domain_goals ?(translate = expression) ?entry_translate env context t =
  let expression = translate in
  let entry_translate = Option.value entry_translate ~default:translate in
  let value = substitute env (expression t) in
  if List.mem (Op ("defined", [ value ])) context then []
  else
    let domains x = domain_goals ~translate ~entry_translate env context x in
    let shape_domains a b =
      match (a.typ, b.typ) with
      | Array (_, ds), Array (_, es) when ds <> es ->
          [ Op ("sameShape", [ substitute env (expression a); substitute env (expression b) ]) ]
      | _ -> []
    in
    let arithmetic () =
      match Core.element t.typ with
      | Some Syntax.I64 -> (
          match t.typ with
          | Scalar _ ->
              [
                Op (">=", [ value; N (Z.of_string "-9223372036854775808") ]);
                Op ("<=", [ value; N (Z.of_string "9223372036854775807") ]);
              ]
          | _ ->
              [
                forall_cells value (fun index ->
                    let element = Op ("index", [ value; index ]) in
                    Op
                      ( "and",
                        [
                          Op (">=", [ element; N (Z.of_string "-9223372036854775808") ]);
                          Op ("<=", [ element; N (Z.of_string "9223372036854775807") ]);
                        ] ));
              ])
      | Some Syntax.Nat -> (
          match t.typ with
          | Scalar _ -> [ Op (">=", [ value; N Z.zero ]) ]
          | _ ->
              [
                forall_cells value (fun index ->
                    Op (">=", [ Op ("index", [ value; index ]); N Z.zero ]));
              ])
      | _ -> []
    in
    match t.node with
    | Number _ | StringLiteral _ | Boolean _ | Variable _ | Lambda _ -> []
    | Quantify (quantifier, binder, domain, predicate) -> (
        let domain_value = normalize (substitute env (expression domain)) in
        let body_value env = substitute env (expression predicate) in
        let continue predicate =
          if quantifier = "forall" then predicate else Op ("not", [ predicate ])
        in
        let predicate_domains env context =
          domain_goals ~translate ~entry_translate env context predicate
        in
        domains domain
        @
        match explicit_elements domain_value with
        | Some values ->
            let rec prefix context conditions = function
              | [] -> []
              | value :: rest ->
                  let env = IntMap.add binder.uid value env in
                  let condition =
                    List.fold_right (fun a b -> Op ("and", [ a; b ])) conditions (B true)
                  in
                  let goals =
                    List.map
                      (fun goal -> Op ("implies", [ condition; goal ]))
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
            let item at = normalize (Op ("index", [ domain_value; at ])) in
            let earlier_env = IntMap.add binder.uid (item earlier) env in
            let prefix =
              Op ("forall", [ earlier; Op ("iota", [ index ]); continue (body_value earlier_env) ])
            in
            let env = IntMap.add binder.uid (item index) env in
            let length = normalize (Op ("size", [ domain_value ])) in
            let context = prefix :: range_condition index length :: context in
            List.map
              (fun goal ->
                Op
                  ( "forall",
                    [
                      V (index_id, Scalar Syntax.Nat);
                      Op ("iota", [ length ]);
                      Op ("implies", [ prefix; goal ]);
                    ] ))
              (predicate_domains env context))
    | Primitive ("values", [ view ]) -> domains view
    | Primitive (("rankValue" | "rankCallback"), [ callback ]) -> domains callback
    | Primitive ("apply", callback :: arguments) ->
        domains callback @ List.concat_map domains arguments
        @ callback_domain_goals ~entry_translate env context
            (substitute env (expression callback))
            (List.map
               (fun argument -> (argument.typ, substitute env (expression argument)))
               arguments)
            t.typ
    | Primitive ("viewAt", [ view; index ]) ->
        domains view @ domains index
        @ [
            Op (">=", [ substitute env (expression index); N Z.zero ]);
            Op
              ( "<",
                [
                  substitute env (expression index);
                  Op ("viewLength", [ substitute env (expression view) ]);
                ] );
          ]
    | Primitive ("independent", _) -> []
    | Variant (name, payload) -> (
        let variants = match t.typ with Sum (_, _, vs) -> vs | _ -> assert false in
        List.concat_map domains (Option.to_list payload)
        @
        match (List.assoc name variants, payload) with
        | Some expected, Some actual when needs_shape_check expected actual.typ ->
            value_shape_goals env expected actual.typ (substitute env (expression actual))
        | _ -> [])
    | MatchSum _ | MatchResult _ -> (
        let x, nominal, arms =
          match t.node with
          | MatchSum (x, arms) ->
              let name = match x.typ with Sum (n, _, _) -> n | _ -> assert false in
              (x, Some name, arms)
          | MatchResult (x, a, yes, b, no) -> (x, None, [ ("Ok", Some a, yes); ("Err", Some b, no) ])
          | _ -> assert false
        in
        let subject = normalize (substitute env (expression x)) in
        domains x
        @
        match known_constructor context nominal subject with
        | Some (tag, payload) ->
            let _, binder, body = List.find (fun (n, _, _) -> n = tag) arms in
            let env =
              match (binder, payload) with Some b, [ v ] -> IntMap.add b.uid v env | _ -> env
            in
            domain_goals ~translate ~entry_translate env context body
        | None ->
            List.concat_map
              (fun (tag, _, body) ->
                List.map
                  (fun domain ->
                    let arm_expressions =
                      List.map
                        (fun (name, binder, _) ->
                          Op
                            ( "sum-arm",
                              Op (name, [])
                              :: List.map
                                   (fun (b : binding) -> V (b.uid, b.typ))
                                   (Option.to_list binder)
                              @ [ (if name = tag then domain else B true) ] ))
                        arms
                    in
                    match nominal with
                    | Some name -> Op ("match-sum", Op (name, []) :: subject :: arm_expressions)
                    | None -> Op ("match-result", subject :: arm_expressions))
                  (domain_goals ~translate ~entry_translate env context body))
              arms)
    | Vector xs ->
        List.concat_map domains xs
        @
        let element = Option.get (Core.array_element t.typ) in
        List.concat_map
          (fun x -> value_shape_goals env element x.typ (substitute env (expression x)))
          xs
    | Tuple xs -> List.concat_map domains xs
    | RecordLiteral (_, fields) ->
        List.concat_map (fun (_, x) -> domains x) fields
        @
        let declared = match t.typ with Record (_, _, _, ts) -> ts | _ -> assert false in
        List.concat_map
          (fun (name, x) ->
            value_shape_goals env (List.assoc name declared) x.typ (substitute env (expression x)))
          fields
    | Constructor (ok, x) ->
        domains x
        @
        let expected =
          match t.typ with Result (a, b) -> if ok then a else b | _ -> assert false
        in
        value_shape_goals env expected x.typ (substitute env (expression x))
    | Projection (x, _) -> domains x
    | Unary ("-", x) -> domains x @ arithmetic ()
    | Unary (_, x) -> domains x
    | Old x -> domain_goals ~translate:entry_translate ~entry_translate env context x
    | Binary (("and" | "implies"), a, b) ->
        let condition = substitute env (expression a) in
        domains a
        @ List.map
            (fun goal -> Op ("implies", [ condition; goal ]))
            (domain_goals ~translate ~entry_translate env (condition :: context) b)
    | Binary ("or", a, b) ->
        let condition = Op ("not", [ substitute env (expression a) ]) in
        domains a
        @ List.map
            (fun goal -> Op ("implies", [ condition; goal ]))
            (domain_goals ~translate ~entry_translate env (condition :: context) b)
    | Binary (("+" | "-" | "*"), a, b) -> domains a @ domains b @ shape_domains a b @ arithmetic ()
    | Binary ("/", a, b) ->
        domains a @ domains b
        @ [ Op ("!=", [ substitute env (expression b); N Z.zero ]) ]
        @ arithmetic ()
    | Binary (("==" | "!="), a, b) -> domains a @ domains b
    | Binary (_, a, b) -> domains a @ domains b @ shape_domains a b
    | Conditional (c, a, b) ->
        let condition = substitute env (expression c) in
        domains c
        @ List.map
            (fun goal -> Op ("implies", [ condition; goal ]))
            (domain_goals ~translate ~entry_translate env (condition :: context) a)
        @ List.map
            (fun goal -> Op ("implies", [ Op ("not", [ condition ]); goal ]))
            (domain_goals ~translate ~entry_translate env (Op ("not", [ condition ]) :: context) b)
    | Index (x, i) -> (
        domains x @ domains i
        @
        let array = substitute env (expression x) and index = substitute env (expression i) in
        let bound n = range_condition n (Op ("size", [ array ])) in
        let extents value dimensions =
          match array_shape value with
          | Some shape when List.length shape = List.length dimensions -> shape
          | _ ->
              List.mapi
                (fun axis -> function
                  | Known n -> N n
                  | Symbol (uid, _) -> substitute env (V (uid, Scalar Syntax.Nat))
                  | Dynamic _ -> Op ("axis", [ value; N (Z.of_int axis) ]))
                dimensions
        in
        match (source_sort t).access with
        | Some Scalar_index ->
            [ Op (">=", [ index; N Z.zero ]); Op ("<", [ index; Op ("size", [ array ]) ]) ]
        | Some (Coordinate rank) -> (
            match coordinate_components rank (normalize index) with
            | Some coordinates ->
                List.concat
                  (List.map2
                     (fun coordinate extent ->
                       [ Op (">=", [ coordinate; N Z.zero ]); Op ("<", [ coordinate; extent ]) ])
                     coordinates
                     (extents array (Core.dimensions_of x.typ)))
            | None -> [ Op ("defined", [ value ]) ])
        | Some (Index_array dimensions) ->
            [
              quantify_shape ~reserved:(array :: context) "forall" index (extents index dimensions)
                (fun coordinate -> bound (Op ("index", [ index; coordinate ])));
            ]
        | None -> assert false)
    | Primitive (("ancestorAt" | "ancestor"), [ parent; index; last ]) ->
        let parent_value = substitute env (expression parent) in
        domains parent @ domains index @ domains last
        @ [
            valid_parents parent_value;
            range_condition (substitute env (expression index)) (Op ("size", [ parent_value ]));
          ]
        @
        if match t.node with Primitive ("ancestor", _) -> true | _ -> false then
          [ range_condition (substitute env (expression last)) (Op ("size", [ parent_value ])) ]
        else []
    | Primitive (("sum" | "product" | "sums"), xs) ->
        List.concat_map domains xs
        @ if Core.element t.typ = Some Syntax.I64 then [ Op ("defined", [ value ]) ] else []
    | Primitive (("minimum" | "maximum"), [ x ]) ->
        domains x @ [ Op (">", [ Op ("size", [ substitute env (expression x) ]); N Z.zero ]) ]
    | Primitive ("reshape", [ ({ node = Vector dimensions; _ } as shape); input ]) ->
        domains shape @ domains input
        @ [
            Op
              ( "==",
                [
                  product
                    (List.map (fun dimension -> substitute env (expression dimension)) dimensions);
                  Op ("size", [ substitute env (expression input) ]);
                ] );
          ]
    | Primitive (("take" | "drop"), [ k; x ]) ->
        domains k @ domains x
        @ [
            Op (">=", [ substitute env (expression k); N Z.zero ]);
            Op
              ( "<=",
                [ substitute env (expression k); Op ("size", [ substitute env (expression x) ]) ] );
          ]
    | Primitive ("compress", [ mask; x ]) -> domains mask @ domains x @ shape_domains mask x
    | Primitive (("rankOf" | "shape"), [ x ]) -> domains x
    | Rank ([ rank ], callback, [ x ])
      when match rank_callback (substitute env (expression callback)) with
           | Op ("lambda", [ V (id, _); V (other, _) ]) -> id = other
           | _ -> false -> (
        match rank_callback (substitute env (expression callback)) with
        | Op ("lambda", [ V (id, parameter); V (other, _) ])
          when id = other
               &&
               match callback.typ with
               | Function ([ declared ], result) -> declared = parameter && result = parameter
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
                  if needs_shape_check parameter element then [ Op ("defined", [ value ]) ] else []
              | Array (_, cell), Array (_, ds) when List.length cell <= List.length ds ->
                  let actual =
                    List.filteri (fun i _ -> i >= List.length ds - List.length cell) ds
                  in
                  List.filter_map
                    (fun (wanted, actual) ->
                      match wanted with
                      | Dynamic _ -> None
                      | _ when wanted = actual -> None
                      | _ -> Some (Op ("==", [ dimension wanted; dimension actual ])))
                    (List.combine cell actual)
              | _ -> [ Op ("rankCellShape", [ value ]) ]
            in
            domains callback @ domains x @ cell_domains
        | _ -> [ Op ("defined", [ value ]) ])
    | Rank (ranks, callback, arguments) -> (
        match callback.typ with
        | Function (parameters, result) when rank_value_type result -> (
            let arrays =
              List.map (fun argument -> substitute env (expression argument)) arguments
            in
            match rank_cells ~context ~goal:value ranks arrays with
            | None -> [ Op ("defined", [ value ]) ]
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
                             List.map2 (fun left right -> Op ("==", [ left; right ])) own frame
                           else [ Op ("rankFrameShape", [ value ]) ]
                         in
                         let cell_goals =
                           match parameter with
                           | Array (_, expected)
                             when List.length expected = List.length cell && cell <> [] ->
                               List.filter_map
                                 (fun (expected, actual) ->
                                   match expected with
                                   | Dynamic _ -> None
                                   | _ -> Some (Op ("==", [ dimension expected; actual ])))
                                 (List.combine expected cell)
                           | _ when cell = [] -> []
                           | _ -> [ Op ("rankCellShape", [ value ]) ]
                         in
                         frame_goals @ cell_goals)
                       parameters cells)
                in
                let actuals =
                  List.map2
                    (fun (argument : term) rank ->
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
                  callback_domain_goals ~entry_translate env (assumptions @ context)
                    (substitute env (expression callback))
                    (List.combine actuals contents) result
                in
                domains callback @ List.concat_map domains arguments @ shape_domains
                @ List.map (bind_coordinates "forall" indices frame) callback_domains)
        | _ -> [ Op ("defined", [ value ]) ])
    | Primitive ("update", [ x; i; v ]) -> (
        domains x @ domains i @ domains v
        @ (if needs_shape_check (Option.get (Core.array_element x.typ)) v.typ then
             [ Op ("defined", [ value ]) ]
           else [])
        @
        match (x.typ, i.typ) with
        | Array (_, [ _ ]), Scalar _ ->
            [
              Op (">=", [ substitute env (expression i); N Z.zero ]);
              Op
                ( "<",
                  [ substitute env (expression i); Op ("size", [ substitute env (expression x) ]) ]
                );
            ]
        | _ -> [ Op ("defined", [ value ]) ])
    | Primitive ("scatter", [ x; indices; replacements ]) ->
        let operands = domains x @ domains indices @ domains replacements in
        let rank = List.length (Core.dimensions_of x.typ) in
        let shape =
          List.mapi
            (fun axis d ->
              match d with
              | Known n -> N n
              | Symbol (uid, _) -> substitute env (V (uid, Scalar Syntax.Nat))
              | Dynamic _ ->
                  Op
                    ("index", [ Op ("shape", [ substitute env (expression x) ]); N (Z.of_int axis) ]))
            (Core.dimensions_of x.typ)
        in
        let shape_goal =
          if Core.dimensions_of indices.typ = Core.dimensions_of replacements.typ then []
          else
            [
              Op
                ( "sameShape",
                  [ substitute env (expression indices); substitute env (expression replacements) ]
                );
            ]
        in
        let element_goal =
          if
            needs_shape_check
              (Option.get (Core.array_element x.typ))
              (Option.get (Core.array_element replacements.typ))
          then [ Op ("defined", [ value ]) ]
          else []
        in
        let coordinate_goals =
          match explicit_elements (normalize (substitute env (expression indices))) with
          | None -> [ Op ("scatterCoordinates", [ value ]) ]
          | Some coordinates ->
              let bounds =
                List.concat_map
                  (fun coordinate ->
                    match coordinate_components rank coordinate with
                    | Some xs ->
                        List.concat
                          (List.map2
                             (fun x extent ->
                               [ Op (">=", [ x; N Z.zero ]); Op ("<", [ x; extent ]) ])
                             xs shape)
                    | None -> [ Op ("scatterCoordinate", [ coordinate ]) ])
                  coordinates
              in
              let rec distinct = function
                | [] -> []
                | a :: rest ->
                    List.map
                      (fun b ->
                        Option.value (coordinate_separation rank a b)
                          ~default:(Op ("scatterDistinct", [ a; b ])))
                      rest
                    @ distinct rest
              in
              bounds @ distinct coordinates
        in
        operands @ shape_goal @ element_goal @ coordinate_goals
    | Primitive ("select", [ mask; yes; no ]) ->
        domains mask @ domains yes @ domains no @ shape_domains yes no @ shape_domains mask yes
        @ shape_domains mask no
    | Primitive ("tabulate", [ ({ node = Vector lengths; _ } as shape); callback ]) ->
        let extents = List.map (fun length -> substitute env (expression length)) lengths in
        let indices = fresh_coordinates context value extents in
        let coordinate = coordinate_value indices in
        let assumptions = List.map2 range_condition indices extents in
        domains shape @ domains callback
        @ List.map
            (bind_coordinates "forall" indices extents)
            (callback_domain_goals ~entry_translate env (assumptions @ context)
               (substitute env (expression callback))
               [ (coordinate_type (List.length extents), coordinate) ]
               (Option.get (Core.array_element t.typ)))
    | Primitive ("iota", [ n ]) -> domains n
    | Primitive ((("foldl" | "foldr" | "scanl") as operation), [ callback; seed; array ]) ->
        let callback_value = substitute env (expression callback) in
        let initial = substitute env (expression seed) in
        let array_value = substitute env (expression array) in
        let step accumulator_value element context =
          let accumulator = (seed.typ, accumulator_value)
          and item = (Option.get (Core.array_element array.typ), element) in
          let arguments =
            if operation = "foldr" then [ item; accumulator ] else [ accumulator; item ]
          in
          ( callback_domain_goals ~entry_translate env context callback_value arguments seed.typ,
            Op ("apply", callback_value :: List.map snd arguments) )
        in
        let checks =
          match explicit_elements (normalize array_value) with
          | Some values when List.length values <= fold_unroll_limit operation callback_value ->
              let order = if operation = "foldr" then List.rev values else values in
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
              let length = Op ("size", [ array_value ]) in
              let acc =
                if operation = "foldr" then
                  Op
                    ( "foldr",
                      [
                        callback_value;
                        initial;
                        Op ("drop", [ Op ("+", [ index; N Z.one ]); array_value ]);
                      ] )
                else Op ("foldl", [ callback_value; initial; Op ("take", [ index; array_value ]) ])
              in
              let goals, _ =
                step acc
                  (Op ("index", [ array_value; index ]))
                  (range_condition index length :: context)
              in
              List.map (fun goal -> Op ("forall", [ index; Op ("iota", [ length ]); goal ])) goals
        in
        domains callback @ domains seed @ domains array @ checks
    | Primitive ("map", [ { node = Lambda ([ binder ], body); _ }; array ]) ->
        let index = fresh_symbol context value (Scalar Syntax.Nat) in
        let length = Op ("size", [ substitute env (expression array) ]) in
        let element = Op ("index", [ substitute env (expression array); index ]) in
        let body_env = IntMap.add binder.uid element env in
        domains array
        @ List.map
            (fun goal -> Op ("forall", [ index; Op ("iota", [ length ]); goal ]))
            (domain_goals ~translate ~entry_translate body_env
               (range_condition index length :: context)
               body
            @ value_shape_goals body_env binder.typ
                (Option.get (Core.array_element array.typ))
                element
            @ value_shape_goals body_env
                (Option.get (Core.array_element t.typ))
                body.typ
                (substitute body_env (expression body)))
    | Primitive ("concat", [ a; b ]) ->
        domains a @ domains b
        @
        if
          needs_shape_check
            (Option.get (Core.array_element a.typ))
            (Option.get (Core.array_element b.typ))
        then [ Op ("defined", [ value ]) ]
        else []
    | Primitive (("max" | "min" | "eq" | "boolAnd" | "boolOr"), [ a; b ]) ->
        domains a @ domains b @ shape_domains a b
    | Primitive (("add" | "sub" | "mul"), [ a; b ]) ->
        domains a @ domains b @ shape_domains a b @ arithmetic ()
    | Primitive
        ( ( "size" | "viewLength" | "bufferLength" | "bufferCapacity" | "bufferValues" | "all"
          | "any" | "sort" | "grade" | "reverse" | "sorted" | "toInteger" | "transpose"
          | "permuteAxes" ),
          xs ) ->
        List.concat_map domains xs
    | Primitive _ | Call _ | Perform _ | Handle _ -> [ Op ("defined", [ value ]) ]

and callback_domain_goals ~entry_translate env context callback arguments result_type =
  let callback = callable_value callback in
  let application = Op ("apply", callback :: List.map snd arguments) in
  let shape expected (actual, value) = value_shape_goals env expected actual (normalize value) in
  match callback with
  | Closure ({ node = Lambda (parameters, body); _ }, Op ("lambda", closed))
    when List.length closed = List.length parameters + 1 -> (
      let closed_body = List.hd (List.rev closed) in
      match closure_environment (expression_with (fun _ -> None) body) closed_body with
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
          @ domain_goals
              ~translate:(expression_with (fun _ -> None))
              ~entry_translate body_env context body
          @ value_shape_goals body_env result_type body.typ
              (normalize (substitute body_env (expression_with (fun _ -> None) body)))
      | None -> [ Op ("defined", [ application ]) ])
  | _ -> (
      match expression_type callback with
      | Some (Function (parameters, result)) ->
          List.concat (List.map2 shape parameters arguments)
          @ [ Op ("defined", [ application ]) ]
          @ value_shape_goals env result_type result (normalize application)
      | _ -> [ Op ("defined", [ application ]) ])

type established_theorem = {
  declaration : Syntax.theorem;
  formula : expression;
  parameters : binding list;
  dimensions : binding list;
  dependencies : string list;
}

let same_formula a b = alpha_normalize a = alpha_normalize b

let rec map_expression_types typ = function
  | V (id, t) -> V (id, typ t)
  | Closure (source, body) -> Closure (source, map_expression_types typ body)
  | Gather (a, i) -> Gather (map_expression_types typ a, map_expression_types typ i)
  | Op (name, args) -> Op (name, List.map (map_expression_types typ) args)
  | value -> value

let rec canonical_match_order = function
  | Closure (source, body) -> Closure (source, canonical_match_order body)
  | Op ("match-sum", nominal :: subject :: arms) ->
      Op ("match-sum", nominal :: canonical_match_order subject :: ordered_arms arms)
  | Op ("match-result", subject :: arms) ->
      Op ("match-result", canonical_match_order subject :: ordered_arms arms)
  | Gather (a, i) -> Gather (canonical_match_order a, canonical_match_order i)
  | Op (name, args) -> Op (name, List.map canonical_match_order args)
  | value -> value

and ordered_arms arms =
  let tag = function Op ("sum-arm", tag :: _) -> tag | _ -> assert false in
  List.sort (fun a b -> compare (tag a) (tag b)) (List.map canonical_match_order arms)

let freshen_proof_binders context goal formula =
  let next =
    match fresh_symbol context (Op ("proof", [ goal; formula ])) (Scalar Syntax.Nat) with
    | V (id, _) -> ref id
    | _ -> assert false
  in
  let rec rewrite env = function
    | Closure (source, body) -> Closure (source, rewrite env body)
    | V (id, _) as value -> Option.value (IntMap.find_opt id env) ~default:value
    | Op ((("forall" | "exists") as name), [ V (id, typ); domain; body ]) ->
        let binder = V (!next, typ) in
        decr next;
        Op (name, [ binder; rewrite env domain; rewrite (IntMap.add id binder env) body ])
    | Op ("lambda", arguments) ->
        let rec bind env = function
          | [ body ] -> [ rewrite env body ]
          | V (id, typ) :: rest ->
              let binder = V (!next, typ) in
              decr next;
              binder :: bind (IntMap.add id binder env) rest
          | _ -> assert false
        in
        Op ("lambda", bind env arguments)
    | Op ("sum-arm", [ tag; V (id, typ); body ]) ->
        let binder = V (!next, typ) in
        decr next;
        Op ("sum-arm", [ tag; binder; rewrite (IntMap.add id binder env) body ])
    | Gather (a, i) -> Gather (rewrite env a, rewrite env i)
    | Op (name, args) -> Op (name, List.map (rewrite env) args)
    | value -> value
  in
  rewrite IntMap.empty formula

let apply_theorem ~established ~context ~value ~domains ~application (r : Syntax.proof_reference)
    goal =
  match List.find_opt (fun lemma -> lemma.declaration.theorem_name = r.lemma) established with
  | None -> None
  | Some lemma -> (
      let lemma = { lemma with formula = freshen_proof_binders context goal lemma.formula } in
      let rec apply premises formula =
        if same_formula formula goal then
          if List.for_all (fun premise -> Option.is_some (establish context premise)) premises then
            Some (formula, premises)
          else None
        else
          match normalize formula with
          | Op ("implies", [ premise; result ]) -> apply (premises @ [ premise ]) result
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
                      | Dynamic _ -> Op ("index", [ Op ("shape", [ value ]); N (Z.of_int axis) ])
                    in
                    Op
                      ( "==",
                        [ expected; Op ("index", [ Op ("shape", [ value ]); N (Z.of_int axis) ]) ]
                      ))
                  dimensions
            | Product wanted, Product actual when List.length wanted = List.length actual ->
                List.concat
                  (List.mapi
                     (fun index expected ->
                       shape_domains expected (List.nth actual index)
                         (Op ("projection", [ value; N (Z.of_int index) ])))
                     wanted)
            | Record (_, _, _, wanted), Record (_, _, _, actual) ->
                List.concat
                  (List.mapi
                     (fun index (_, expected) ->
                       shape_domains expected
                         (snd (List.nth actual index))
                         (Op ("projection", [ value; N (Z.of_int index) ])))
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
            | Function (ps, r), Function (qs, s) when List.length ps = List.length qs ->
                List.for_all2 matching_type ps qs && matching_type r s
            | Result (a, b), Result (x, y) -> matching_type a x && matching_type b y
            | Ranked (rs, t), Ranked (ss, u) when rs = ss -> matching_type t u
            | a, b -> a = b
          in
          let rec matching bound env pattern actual =
            match (pattern, actual) with
            | V (id, _), V (other, _) when List.mem_assoc id bound ->
                if List.assoc id bound = other then Some env else None
            | V (id, _), actual when List.mem id ids -> (
                match IntMap.find_opt id env with
                | Some before when normalize before <> normalize actual -> None
                | Some _ -> Some env
                | None -> Some (IntMap.add id actual env))
            | V (id, _), V (other, _) when id = other -> Some env
            | N a, N b when Z.equal a b -> Some env
            | B a, B b when a = b -> Some env
            | ( Op ((("forall" | "exists") as name), [ V (id, typ); domain; body ]),
                Op (other, [ V (uid, actual_typ); actual_domain; actual_body ]) )
              when name = other && matching_type typ actual_typ ->
                Option.bind (matching bound env domain actual_domain) (fun env ->
                    matching ((id, uid) :: bound) env body actual_body)
            | ( Op ("sum-arm", [ tag; V (id, typ); body ]),
                Op ("sum-arm", [ other; V (uid, actual_typ); actual_body ]) )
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
          let rec attempts formula =
            types := [];
            let here =
              Option.bind
                (matching [] IntMap.empty (canonical_match_order formula)
                   (canonical_match_order goal))
                (fun env ->
                  let values =
                    List.map (fun (b : binding) -> IntMap.find_opt b.uid env) lemma.parameters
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
                             | Array _ | Product _ | Record _ | Sum _ | Result _ | Function _
                             | Ranked _ ->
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
                      && List.length type_variables = List.length lemma.declaration.type_parameters
                      && List.for_all (fun uid -> List.mem_assoc uid !types) type_variables
                      && List.for_all2
                           (fun (b : binding) actual -> valid_type (instantiate b.typ) actual)
                           lemma.parameters values
                      && List.for_all (fun (b : binding) -> IntMap.mem b.uid env) lemma.dimensions
                    then finish instantiate env
                    else None)
            in
            match here with
            | Some _ -> here
            | None -> (
                match formula with
                | Op ("implies", [ _; conclusion ]) -> attempts conclusion
                | _ -> None)
          in
          attempts lemma.formula)

let structured_goals ~(syntax : Syntax.program) ~established ~subject ~span ~typed ~witness
    ~application ~parameters ~dimensions ~bindings ~generalized ~reserved ~translate
    ~entry_translate ~initial_context ~proposition commands =
  let conclusions = ref []
  and context = ref initial_context
  and pending = ref (translate proposition) in
  let proof_env = ref IntMap.empty in
  let value term = substitute !proof_env (translate term) in
  let entry_value term = substitute !proof_env (entry_translate term) in
  let domains term =
    domain_goals ~translate:value ~entry_translate:entry_value IntMap.empty !context term
  in
  let add label assumptions proposition solved dependencies =
    let evidence = make_evidence subject label assumptions proposition solved in
    let evidence =
      { evidence with dependencies = List.sort_uniq compare (dependencies @ evidence.dependencies) }
    in
    conclusions := evidence :: !conclusions;
    evidence.status = "proved"
  in
  let domain label claim =
    List.map (fun goal -> add label !context goal (establish !context goal) []) (domains claim)
    |> List.for_all Fun.id
  in
  ignore (domain "theorem expression domain" proposition);
  let instantiate (r : Syntax.proof_reference) goal =
    let application = application r in
    apply_theorem ~established ~context:!context ~value ~domains ~application r goal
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
              Some ("theorem application: " ^ r.lemma),
              ("theorem:" ^ r.lemma) :: dependencies )
        | None -> (!context, None, [])
      else
        ( !context,
          (if r.lemma = "induction" then
             if
               not
                 (List.exists
                    (function Op ("induction-hypothesis", _) -> true | _ -> false)
                    !context)
             then None
             else if
               List.exists
                 (function
                   | Op ("induction-hypothesis", [ hypothesis ]) ->
                       let rec apply = function
                         | hypothesis when same_formula hypothesis goal -> true
                         | Op ("implies", [ premise; body ])
                           when Option.is_some (establish !context premise) ->
                             apply body
                         | _ -> false
                       in
                       apply hypothesis
                   | _ -> false)
                 !context
             then Some "induction hypothesis"
             else establish !context goal
           else if List.mem r.lemma Elaborate.builtin_proof_rules then establish !context goal
           else None),
          [] )
    in
    let proved = add label assumptions goal solved dependencies in
    domains && proved
  in
  let rec run commands =
    List.iter
      (function
        | Syntax.Assume claim -> (
            let claim = typed claim in
            match normalize !pending with
            | Op ("implies", [ antecedent; consequent ]) when same_formula (value claim) antecedent
              ->
                let valid = domain "assumption expression domain" claim in
                ignore
                  (add "assume implication premise" !context
                     (Op ("==", [ value claim; antecedent ]))
                     (Some "implication introduction") []);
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
              then context := Op ("theorem:" ^ r.lemma, []) :: !context)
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
                 (if closed then Some "scoped proof completion" else None)
                 []);
            let valid =
              defined && closed
              && List.for_all
                   (fun (e : evidence) -> e.status = "proved")
                   (List.filteri
                      (fun index _ -> index < List.length !conclusions - count)
                      !conclusions)
            in
            context := if valid then value claim :: before else before;
            pending := goal;
            proof_env := env
        | Syntax.Show (claim, r) ->
            let claim = typed claim in
            let matches = same_formula (value claim) !pending in
            ignore
              (add "show matches the current goal" !context (B matches)
                 (if matches then Some "goal identity" else None)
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
            let matches = homogeneous && same_formula endpoint !pending in
            ignore
              (add "calc endpoints match the theorem" !context (B matches)
                 (if matches then Some "homogeneous chain endpoints" else None)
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
                   (if closed then Some "case elimination" else None)
                   []);
              closed
            in
            let yes = branch (value condition) yes in
            context := before;
            pending := goal;
            proof_env := env;
            let no = branch (Op ("not", [ value condition ])) no in
            context := before;
            proof_env := env;
            pending := if defined && yes && no then B true else goal
        | Syntax.Witness source -> (
            match normalize !pending with
            | Op ("exists", [ V (id, typ); range; body ]) ->
                let term = witness source typ in
                let defined = domain "witness expression domain" term in
                let witness = value term in
                let member =
                  match normalize range with
                  | Op ("iota", [ length ]) -> range_condition witness length
                  | Op ("vector", items) ->
                      List.fold_right
                        (fun item rest -> Op ("or", [ Op ("==", [ witness; item ]); rest ]))
                        items (B false)
                  | range ->
                      let index = fresh_symbol (reserved @ !context) !pending (Scalar Syntax.Nat) in
                      Op
                        ( "exists",
                          [
                            index;
                            Op ("iota", [ Op ("size", [ range ]) ]);
                            Op ("==", [ Op ("index", [ range; index ]); witness ]);
                          ] )
                in
                let valid =
                  add "existential witness membership" !context member (establish !context member)
                    []
                in
                if defined && valid then pending := substitute (IntMap.singleton id witness) body
            | _ -> ignore (add "witness needs an existential goal" !context (B false) None []))
        | Syntax.Induct (name, zero, successor, _) ->
            let parameter = List.find (fun (b : binding) -> b.name = name) parameters in
            let dependent_type typ =
              let found = ref false in
              ignore
                (Core.map_dimensions
                   (function
                     | Symbol (id, _) as d ->
                         if id = parameter.uid then found := true;
                         d
                     | d -> d)
                   typ);
              !found
            in
            if
              (not (generalized parameter))
              || IntMap.mem parameter.uid !proof_env
              || List.exists
                   (fun (b : binding) -> b.uid <> parameter.uid && dependent_type b.typ)
                   bindings
            then
              ignore
                (add "induction needs a generalized Nat parameter and independent parameter types"
                   !context (B false) None [])
            else
              let index =
                fresh_symbol
                  (reserved @ List.map snd (IntMap.bindings !proof_env) @ !context)
                  !pending (Scalar Syntax.Nat)
              in
              induction ~name ~rule:"natural induction" ~variables:[ parameter.uid ]
                ~base:(IntMap.singleton parameter.uid (N Z.zero))
                ~predecessor:(IntMap.singleton parameter.uid index)
                ~step:(IntMap.singleton parameter.uid (Op ("+", [ index; N Z.one ])))
                ~step_facts:[] ~base_label:"zero" ~step_label:"successor" zero successor
        | Syntax.ArrayInduct (names, empty, append, _) ->
            let subjects =
              List.map (fun name -> List.find (fun (b : binding) -> b.name = name) parameters) names
            in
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
                      (fun (b : binding) ->
                        (not (List.mem b.uid variables)) && dependent_type b.typ)
                      bindings)
            in
            if not valid then
              ignore
                (add
                   "array induction needs generalized vector families and independent binding types"
                   !context (B false) None [])
            else
              let sizes =
                List.map
                  (fun (parameter : binding) ->
                    normalize (Op ("size", [ V (parameter.uid, parameter.typ) ])))
                  subjects
              in
              let synchronized =
                match sizes with
                | [] -> assert false
                | size :: rest ->
                    List.map
                      (fun other ->
                        let goal = Op ("==", [ size; other ]) in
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
                let dimension_fact = Op ("dimension", [ length; Op ("$prefix", []) ]) in
                induction ~name:(String.concat ", " names) ~rule:"array induction" ~variables
                  ~base:(mapping (N Z.zero) (fun _ _ -> Op ("vector", [])))
                  ~predecessor:(mapping length (fun prefix _ -> prefix))
                  ~step:
                    (mapping
                       (Op ("+", [ length; N Z.one ]))
                       (fun prefix last -> Op ("concat", [ prefix; Op ("vector", [ last ]) ])))
                  ~step_facts:[ dimension_fact ] ~base_label:"empty" ~step_label:"append" empty
                  append)
      commands
  and induction ~name ~rule ~variables ~base ~predecessor ~step ~step_facts ~base_label ~step_label
      base_commands step_commands =
    let rec contains_variables = function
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
          && match fact with Op (("induction-hypothesis" | "dimension"), _) -> false | _ -> true)
        before
    in
    let predicate =
      List.fold_right (fun premise body -> Op ("implies", [ premise; body ])) premises goal
    in
    let branch replacement assumptions commands label =
      proof_env := IntMap.union (fun _ replacement _ -> Some replacement) replacement env;
      context := assumptions @ List.map (substitute replacement) before;
      pending := substitute replacement goal;
      let impossible =
        List.exists (fun premise -> normalize premise = B false) !context
        || Option.is_some (establish !context (B false))
      in
      if impossible then (
        ignore
          (add "induction branch excluded by premises" !context (B false)
             (Some "inconsistent induction premises") []);
        pending := B true)
      else run commands;
      let closed = normalize !pending = B true in
      ignore (add label !context (B closed) (if closed then Some rule else None) []);
      closed
    in
    let base_closed = branch base [] base_commands ("induction " ^ base_label ^ " case") in
    context := before;
    pending := goal;
    proof_env := env;
    let hypothesis = substitute predecessor predicate in
    let step_closed =
      branch step
        (hypothesis :: Op ("induction-hypothesis", [ hypothesis ]) :: step_facts)
        step_commands
        ("induction " ^ step_label ^ " case")
    in
    context := before;
    proof_env := env;
    let valid =
      add ("induction on " ^ name)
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
       (if normalize !pending = B true then Some "structured proof completion" else None)
       []);
  List.rev !conclusions

let theorem_goals p ~established (theorem : Syntax.theorem) =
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
  let owner =
    List.find
      (fun fn ->
        List.exists
          (fun statement ->
            match statement.operation with Return term -> term.id = proposition.id | _ -> false)
          fn.body)
      (Core.functions environment)
  in
  let dimension_facts =
    List.map
      (fun (b : binding) -> Op ("dimension", [ V (b.uid, b.typ); Op (b.name, []) ]))
      owner.dimensions
    @ (if has_rank (expression proposition) then [ Op ("rank-lifting-rules", []) ] else [])
    @ (if has_axis_permutation (expression proposition) then [ Op ("axis-permutation-rules", []) ]
       else [])
    @ (if has_reshape (expression proposition) then [ Op ("reshape-rules", []) ] else [])
    @ (if has_reverse (expression proposition) then [ Op ("reverse-rules", []) ] else [])
    @ if has_callback (expression proposition) then [ Op ("callback-rules", []) ] else []
  in
  let translate term = expression term in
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
  let goals =
    structured_goals ~syntax ~established ~subject:theorem.theorem_name ~span:theorem.span ~typed
      ~witness ~application ~parameters:owner.parameters ~dimensions:owner.dimensions
      ~bindings:owner.parameters
      ~generalized:(fun _ -> true)
      ~reserved:[] ~translate ~entry_translate:translate ~initial_context:dimension_facts
      ~proposition theorem.proof
  in
  let exported =
    if List.for_all (fun evidence -> evidence.status = "proved") goals then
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
          formula = expression formula;
          parameters = owner.parameters;
          dimensions = owner.dimensions;
          dependencies =
            List.sort_uniq compare (List.concat_map (fun (e : evidence) -> e.dependencies) goals);
        }
    else None
  in
  (goals, exported)

let prove_theorems p =
  let established = ref [] and checked = Hashtbl.create 16 and visiting = Hashtbl.create 16 in
  let theorems = (Core.syntax p).theorems in
  let rec references commands =
    List.concat_map
      (function
        | Syntax.Have (_, reference) | Syntax.Show (_, reference) -> [ reference ]
        | Syntax.Calc (_, steps) ->
            List.map (fun (step : Syntax.proof_step) -> step.reference) steps
        | Syntax.Subproof (_, body) -> references body
        | Syntax.Cases (_, yes, no)
        | Syntax.Induct (_, yes, no, _)
        | Syntax.ArrayInduct (_, yes, no, _) ->
            references yes @ references no
        | Syntax.Assume _ | Syntax.Witness _ -> [])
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
      let goals, exported = theorem_goals p ~established:!established theorem in
      Option.iter (fun theorem -> established := theorem :: !established) exported;
      Hashtbl.remove visiting theorem.theorem_name;
      Hashtbl.add checked theorem.theorem_name ();
      dependencies @ goals)
  in
  let goals = List.concat_map verify theorems in
  (goals, !established)

let prove_function ?(termination = false) ?(contracts = []) ?(on_call = fun _ _ -> ())
    ?(on_proof = fun _ _ -> ()) ?(theorems = []) p (fn : Core.function_decl) =
  let goals = ref [] and fresh = ref (-1) in
  let proof_results = ref [] and call_results = ref [] in
  let loop_checks = Hashtbl.create 8 in
  let induction_dependencies context =
    List.filter_map
      (function Op ("loop-induction", [ N id ]) -> Some (Z.to_int id) | _ -> None)
      context
  in
  let rec valid_inductions visited =
    List.for_all (fun id ->
        if List.mem id visited then true
        else
          let valid, dependencies = Hashtbl.find loop_checks id in
          valid && valid_inductions (id :: visited) dependencies)
  in
  let record_call term context valid =
    call_results := (term, induction_dependencies context, valid) :: !call_results
  in
  let fresh_value typ =
    let id = !fresh in
    decr fresh;
    V (id, typ)
  in
  let initial_env =
    List.fold_left
      (fun env (b : binding) ->
        match b.typ with
        | Buffer scalar ->
            let capacity = fresh_value (Scalar Syntax.Nat) in
            let contents = fresh_value (Array (Scalar scalar, [ Dynamic b.uid ])) in
            IntMap.add b.uid (Op ("buffer-state", [ capacity; contents ])) env
        | Slice (scalar, _, _) ->
            let contents = fresh_value (Array (Scalar scalar, [ Dynamic b.uid ])) in
            let root = !fresh in
            decr fresh;
            let length = Op ("size", [ contents ]) in
            IntMap.add b.uid
              (Op ("view-state", [ N (Z.of_int root); N Z.zero; length ]))
              (IntMap.add root (Op ("buffer-state", [ length; contents ])) env)
        | _ -> env)
      IntMap.empty fn.parameters
  in
  let logical env value = logical_expression ~entry:initial_env env value in
  let logical_raw env value = logical_expression ~reduce:false ~entry:initial_env env value in
  let initial_context =
    (* Call admission establishes these required application domains at entry. *)
    List.map (fun t -> logical initial_env (expression t)) fn.requires
    @ (if block_has_rank fn.body || List.exists (fun term -> has_rank (expression term)) fn.ensures
       then [ Op ("rank-lifting-rules", []) ]
       else [])
    @ (if
         block_has_expression has_axis_permutation fn.body
         || List.exists
              (fun term -> has_axis_permutation (expression term))
              (fn.requires @ fn.ensures)
       then [ Op ("axis-permutation-rules", []) ]
       else [])
    @ (if
         block_has_expression has_reshape fn.body
         || List.exists (fun term -> has_reshape (expression term)) (fn.requires @ fn.ensures)
       then [ Op ("reshape-rules", []) ]
       else [])
    @ (if
         block_has_expression has_callback fn.body
         || List.exists
              (fun term -> has_callback (expression term))
              (fn.requires @ fn.ensures @ List.map snd fn.failures)
       then [ Op ("callback-rules", []) ]
       else [])
    @ (if
         block_has_expression has_reverse fn.body
         || List.exists
              (fun term -> has_reverse (expression term))
              (fn.requires @ fn.ensures @ List.map snd fn.failures)
       then [ Op ("reverse-rules", []) ]
       else [])
    @ (if IntMap.is_empty initial_env then [] else [ Op ("buffer-state-rules", []) ])
    @ List.filter_map
        (fun (b : binding) ->
          match b.typ with
          | Buffer _ ->
              Some
                (logical initial_env
                   (Op
                      ( "<=",
                        [
                          Op ("bufferLength", [ V (b.uid, b.typ) ]);
                          Op ("bufferCapacity", [ V (b.uid, b.typ) ]);
                        ] )))
          | _ -> None)
        fn.parameters
    @ List.map (fun b -> Op ("dimension", [ V (b.uid, b.typ); Op (b.name, []) ])) fn.dimensions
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
  let emit_result label context proposition =
    let proposition = inline_calls p ~caller:fn.source.name proposition in
    let solved = establish context proposition in
    goals := make_evidence fn.source.name label context proposition solved :: !goals;
    Option.is_some solved
  in
  let emit label context proposition = ignore (emit_result label context proposition) in
  let emit_term ?(prefix = "") env context goal =
    let translate t = logical_raw env (expression t) in
    let entry_translate t = logical_raw initial_env (expression t) in
    List.iter
      (emit (prefix ^ "domain of " ^ Core.term_string goal) context)
      (domain_goals ~translate ~entry_translate IntMap.empty context goal);
    emit (prefix ^ Core.term_string goal) context (logical env (expression goal))
  in
  let check_invariants env context invariants =
    let before = !goals in
    List.iter (emit_term env context) invariants;
    let rec valid entries =
      entries == before
      ||
      match entries with goal :: rest -> goal.status = "proved" && valid rest | [] -> assert false
    in
    valid !goals
  in
  (* The checked borrow paths identify the writable root of a view.
     An unmodelled handler may modify a root that is absent from its operands. *)
  let union_writes left right =
    match (left, right) with Some left, Some right -> Some (IntSet.union left right) | _ -> None
  in
  let no_writes = Some IntSet.empty in
  let resource_root (b : binding) =
    match b.typ with Buffer _ -> Some b.uid | Slice (_, root, _) -> Some root | _ -> None
  in
  let writes_arguments arguments =
    Some
      (IntSet.of_list
         (List.filter_map
            (fun t -> match t.node with Variable b -> resource_root b | _ -> None)
            arguments))
  in
  let rec term_writes field t =
    let descendants ts =
      List.fold_left (fun roots term -> union_writes roots (term_writes field term)) no_writes ts
    in
    match t.node with
    | Call (name, args) ->
        let callee = find_function p name in
        if
          List.exists
            (fun b -> List.mem b.name callee.source.effects && Core.resumable_effect b.typ)
            callee.instances
        then None
        else union_writes (writes_arguments args) (descendants args)
    | Perform _ -> None
    | Primitive (("fill" | "viewWrite" | "tryAppend" | "bufferTruncate"), args)
      when field = `Contents ->
        union_writes (writes_arguments args) (descendants args)
    | Primitive ("bufferReserve", args) when field = `Capacity ->
        union_writes (writes_arguments args) (descendants args)
    | Lambda _ | Old _ -> no_writes
    | _ -> descendants (Core.children t)
  in
  let rec block_writes field body =
    let term_writes = term_writes field and block_writes = block_writes field in
    List.fold_left
      (fun roots s ->
        let writes =
          match s.operation with
          | Have _ | HaveBlock _ -> no_writes
          | Bind (_, x) | Set (_, x) | Assert x | Return x | Eval x | Unpack (_, _, x) ->
              term_writes x
          | Branch (c, a, b) ->
              union_writes (term_writes c) (union_writes (block_writes a) (block_writes b))
          | Loop (c, _, _, b) | BufferScope (_, c, b) | Borrow (_, c, _, _, b) ->
              union_writes (term_writes c) (block_writes b)
          | BufferView (_, _, b) | Region (_, b) -> block_writes b
        in
        union_writes roots writes)
      no_writes body
  in
  let rec assigned body =
    List.concat_map
      (fun s ->
        match s.operation with
        | Set (b, _) -> [ b ]
        | Borrow (({ typ = Array _; _ } as b), _, _, _, body) -> b :: assigned body
        | Borrow (_, _, _, _, body) | BufferView (_, _, body) -> assigned body
        | Branch (_, a, b) -> assigned a @ assigned b
        | Loop (_, _, _, b) | Region (_, b) | BufferScope (_, _, b) -> assigned b
        | _ -> [])
      body
  in
  let havoc env bindings =
    List.fold_left
      (fun env b ->
        let id = !fresh in
        decr fresh;
        IntMap.add b.uid (V (id, b.typ)) env)
      env bindings
  in
  let forget_buffers ?contents_written ?capacity_written env =
    IntMap.mapi
      (fun key value ->
        let is_buffer =
          match value with Op ("buffer-state", _) | V (_, Buffer _) -> true | _ -> false
        in
        let written = Option.fold ~none:true ~some:(IntSet.mem key) in
        if (not is_buffer) || not (written contents_written || written capacity_written) then value
        else
          let capacity, contents, scalar =
            match value with
            | V (_, Buffer scalar) ->
                (Op ("bufferCapacity", [ value ]), Op ("bufferValues", [ value ]), scalar)
            | Op ("buffer-state", [ capacity; contents ]) ->
                (capacity, contents, Option.value (scalar_element contents) ~default:Syntax.Unit)
            | _ -> assert false
          in
          let unknown = fresh_value (Buffer scalar) in
          if written contents_written && written capacity_written then unknown
          else
            let capacity =
              if written capacity_written then Op ("bufferCapacity", [ unknown ]) else capacity
            in
            let contents =
              if written contents_written then Op ("bufferValues", [ unknown ]) else contents
            in
            Op ("buffer-state", [ capacity; contents ]))
      env
  in
  let buffer_facts env =
    IntMap.fold
      (fun _ value facts ->
        match value with
        | Op ("buffer-state", [ capacity; contents ]) ->
            Op ("<=", [ Op ("size", [ contents ]); capacity ]) :: facts
        | V (_, Buffer _) ->
            Op ("<=", [ Op ("bufferLength", [ value ]); Op ("bufferCapacity", [ value ]) ]) :: facts
        | _ -> facts)
      env []
  in
  let view_state env (view : binding) =
    match IntMap.find_opt view.uid env with
    | Some (Op ("view-state", [ N root; offset; length ])) -> (
        let root = Z.to_int root in
        match IntMap.find_opt root env with
        | Some (Op ("buffer-state", [ capacity; contents ])) ->
            Some (root, capacity, contents, offset, length)
        | Some state ->
            Some
              ( root,
                Op ("bufferCapacity", [ state ]),
                Op ("bufferValues", [ state ]),
                offset,
                length )
        | None -> None)
    | _ -> None
  in
  let root_aliases = Hashtbl.create 8 in
  let forget_loop_buffers env condition body =
    let roots field =
      let roots = union_writes (term_writes field condition) (block_writes field body) in
      Option.map
        (fun roots ->
          IntSet.fold
            (fun key roots ->
              match IntMap.find_opt key env with
              | Some (Op ("view-state", [ N root; _; _ ])) -> IntSet.add (Z.to_int root) roots
              | _ ->
                  let aliases = Option.value (Hashtbl.find_opt root_aliases key) ~default:[] in
                  List.fold_left
                    (fun roots alias -> IntSet.add alias roots)
                    (IntSet.add key roots) aliases)
            roots IntSet.empty)
        roots
    in
    forget_buffers ?contents_written:(roots `Contents) ?capacity_written:(roots `Capacity) env
  in
  let snapshot env (argument : term) value =
    match (argument.node, argument.typ) with
    | Variable view, Slice _ -> (
        match view_state env view with
        | Some (_, _, contents, offset, length) ->
            Op ("view-value", [ normalize (Op ("segment", [ contents; offset; length ])) ])
        | None -> value)
    | Variable buffer, Buffer _ -> Option.value (IntMap.find_opt buffer.uid env) ~default:value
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
  let failure_exit env context payload_type payload =
    List.iter
      (fun ((error : binding), condition) ->
        if Core.same_failure_type error.typ payload_type then
          emit_term
            ~prefix:("fails " ^ error.name ^ ": ")
            (IntMap.add error.uid payload env)
            context condition)
      fn.failures
  in
  let rec unreachable context (term : term) =
    (match term.node with Call _ -> record_call term context true | _ -> ());
    List.iter (unreachable context) (Core.children term)
  in
  let call ~request env context (t : term) name arguments values finish =
    let callee = find_function p name in
    (* Resource observations occur after all operands have completed. *)
    let before = instantiate callee (List.map2 (snapshot env) arguments values) in
    let translate goal = contract_expression ~reduce:false ~entry:before before (expression goal) in
    let preconditions =
      List.concat_map
        (fun goal -> domain_goals ~translate IntMap.empty context goal @ [ translate goal ])
        callee.requires
    in
    let has_resources =
      List.exists
        (fun (b : binding) -> match b.typ with Buffer _ | Slice _ -> true | _ -> false)
        callee.parameters
    in
    let results = List.map (emit_result ("call precondition: " ^ name) context) preconditions in
    record_call t (if preconditions = [] then [] else context) (List.for_all Fun.id results);
    let first_post_id = !fresh in
    let abortive_effect name =
      List.exists
        (fun (instance : binding) -> instance.name = name && Core.abortive_effect instance.typ)
        callee.instances
    in
    let after =
      if List.for_all abortive_effect callee.source.effects then env else forget_buffers env
    in
    let after, facts =
      List.fold_left
        (fun (after, facts) (argument : term) ->
          match (argument.node, argument.typ) with
          | Variable buffer, Buffer scalar ->
              let contents = fresh_value (Array (Scalar scalar, [ Dynamic buffer.uid ])) in
              let capacity = fresh_value (Scalar Syntax.Nat) in
              (IntMap.add buffer.uid (Op ("buffer-state", [ capacity; contents ])) after, facts)
          | Variable view, Slice (scalar, _, _) -> (
              match view_state after view with
              | Some (root, capacity, contents, offset, length) ->
                  let replacement = fresh_value (Array (Scalar scalar, [ Dynamic view.uid ])) in
                  ( IntMap.add root
                      (Op
                         ( "buffer-state",
                           [
                             capacity;
                             Op ("segmentReplace", [ contents; offset; length; replacement ]);
                           ] ))
                      after,
                    Op ("==", [ Op ("size", [ replacement ]); length ]) :: facts )
              | None -> (after, facts))
          | _ -> (after, facts))
        (after, []) arguments
    in
    let result =
      if has_resources || (List.mem name contracts && callee.ensures <> []) then
        if t.typ = Scalar Syntax.Unit then Op ("tuple", []) else fresh_value t.typ
      else normalize (Op ("call:" ^ name, Op ("callsite", [ N (Z.of_int t.id) ]) :: values))
    in
    let instantiated = instantiate callee (List.map2 (snapshot after) arguments values) in
    let instantiated = IntMap.add callee.result.uid result instantiated in
    let instantiated =
      match callee.witness with
      | Some b -> IntMap.add b.uid (Op ("size", [ result ])) instantiated
      | None -> instantiated
    in
    let postconditions =
      if List.mem name contracts then
        Op ("contract:" ^ name, [])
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
      let contains id = exists_expression (function V (other, _) -> id = other | _ -> false) in
      let rec equalities = function
        | Op ("and", [ a; b ]) -> equalities a @ equalities b
        | Op ("==", [ a; b ]) -> [ (a, b) ]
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
            (fun (operation, payload_type, response) ->
              match response with
              | Abort ->
                  let actual_payload =
                    fst (Option.get (Core.effect_signature actual.typ operation))
                  in
                  let payload = fresh_value actual_payload in
                  let instantiated =
                    instantiate callee (List.map2 (snapshot after) arguments values)
                  in
                  let conditions =
                    if List.mem name contracts then
                      List.filter_map
                        (fun ((error : binding), condition) ->
                          if Core.same_failure_type error.typ payload_type then
                            let translate goal =
                              contract_expression ~reduce:false ~entry:before
                                (IntMap.add error.uid payload instantiated)
                                (expression goal)
                            in
                            let entry_translate goal =
                              contract_expression ~reduce:false ~entry:before before
                                (expression goal)
                            in
                            Some
                              ((if has_application (expression condition) then
                                  domain_goals ~translate ~entry_translate IntMap.empty context
                                    condition
                                else [])
                              @ [
                                  contract_expression ~entry:before
                                    (IntMap.add error.uid payload instantiated)
                                    (expression condition);
                                ])
                          else None)
                        callee.failures
                      |> List.concat
                    else []
                  in
                  let resolve = resolve_post conditions in
                  let failure_context =
                    List.map resolve (conditions @ facts)
                    @ context
                    @ if List.mem name contracts then [ Op ("contract:" ^ name, []) ] else []
                  in
                  if
                    not
                      (List.exists (fun condition -> normalize condition = B false) failure_context)
                  then
                    request (IntMap.map resolve after) failure_context actual operation
                      [ resolve payload ]
                      (fun _ _ _ -> assert false)
              | Tail_once _ ->
                  let request_type =
                    fst (Option.get (Core.effect_signature actual.typ operation))
                  in
                  request after context actual operation
                    (if request_type = Core.unit then [] else [ fresh_value request_type ])
                    (fun _ _ _ -> ()))
            (Core.effect_operations formal.typ))
      callee.instances (Core.call_instances p t)
  in
  let rec evaluate ?(verify = false) ?(handlers = []) env context (t : term) finish =
    let context = buffer_facts env @ context in
    let source_value = logical_raw env (expression t) in
    let done_ env context value =
      finish env
        (Op ("defined", [ source_value ]) :: Op ("defined", [ value ]) :: context)
        (match t.typ with
        | Function _ | Ranked _ -> value
        | _ -> if stores_callable t.typ && has_closure value then value else normalize value)
    in
    let recurse = evaluate ~verify ~handlers in
    let request env context (instance : binding) operation arguments finish =
      match List.assoc_opt (instance.uid, operation) handlers with
      | Some handler -> handler env context arguments finish
      | None -> (
          match Core.effect_signature instance.typ operation with
          | Some (payload_type, Abort) ->
              failure_exit env context payload_type
                (match arguments with [] -> Op ("tuple", []) | [ p ] -> p | _ -> assert false)
          | Some (_, Tail_once response) ->
              finish (forget_buffers env) context (fresh_value response)
          | _ -> finish (forget_buffers env) context (Unknown t.id))
    in
    match t.node with
    | Conditional (c, a, b) ->
        recurse env context c (fun env context condition ->
            choose env context condition
              (fun env context -> recurse env context a finish)
              (fun env context -> recurse env context b finish))
    | Binary ((("and" | "or" | "implies") as op), a, b) ->
        recurse env context a (fun env context condition ->
            let yes env context =
              if op = "or" then done_ env context (B true) else recurse env context b finish
            in
            let no env context =
              if op = "or" then recurse env context b finish
              else done_ env context (B (op = "implies"))
            in
            choose env context condition yes no)
    | Primitive ("tryAppend", [ { node = Variable buffer; _ }; values ]) ->
        recurse env context values (fun env context values ->
            let state =
              Option.value (IntMap.find_opt buffer.uid env) ~default:(V (buffer.uid, buffer.typ))
            in
            let capacity, contents =
              match normalize state with
              | Op ("buffer-state", [ capacity; contents ]) -> (capacity, contents)
              | state -> (Op ("bufferCapacity", [ state ]), Op ("bufferValues", [ state ]))
            in
            let fits =
              Op
                ( "<=",
                  [ Op ("+", [ Op ("size", [ contents ]); Op ("size", [ values ]) ]); capacity ] )
            in
            choose env context fits
              (fun env context ->
                let state =
                  Op ("buffer-state", [ capacity; Op ("concat", [ contents; values ]) ])
                in
                done_ (IntMap.add buffer.uid state env) context (B true))
              (fun env context -> done_ env context (B false)))
    | Primitive ("bufferReserve", [ { node = Variable buffer; _ }; capacity ]) ->
        recurse env context capacity (fun env context requested ->
            let state =
              Option.value (IntMap.find_opt buffer.uid env) ~default:(V (buffer.uid, buffer.typ))
            in
            let capacity, contents =
              match normalize state with
              | Op ("buffer-state", [ capacity; contents ]) -> (capacity, contents)
              | state -> (Op ("bufferCapacity", [ state ]), Op ("bufferValues", [ state ]))
            in
            choose env context
              (Op (">", [ requested; capacity ]))
              (fun env context ->
                done_
                  (IntMap.add buffer.uid (Op ("buffer-state", [ requested; contents ])) env)
                  context
                  (Op ("tuple", [])))
              (fun env context -> done_ env context (Op ("tuple", []))))
    | Primitive ("bufferTruncate", [ { node = Variable buffer; _ }; length ]) ->
        recurse env context length (fun env context length ->
            let state =
              Option.value (IntMap.find_opt buffer.uid env) ~default:(V (buffer.uid, buffer.typ))
            in
            let capacity, contents =
              match normalize state with
              | Op ("buffer-state", [ capacity; contents ]) -> (capacity, contents)
              | state -> (Op ("bufferCapacity", [ state ]), Op ("bufferValues", [ state ]))
            in
            let valid =
              Op
                ( "and",
                  [
                    Op (">=", [ length; N Z.zero ]); Op ("<=", [ length; Op ("size", [ contents ]) ]);
                  ] )
            in
            if verify then emit "buffer truncate boundary" context valid;
            choose env context valid
              (fun env context ->
                let state = Op ("buffer-state", [ capacity; Op ("take", [ length; contents ]) ]) in
                done_ (IntMap.add buffer.uid state env) context (Op ("tuple", [])))
              (fun _ _ -> ()))
    | Primitive
        ( (("values" | "viewLength" | "viewAt" | "viewWrite" | "fill") as operation),
          { node = Variable view; _ } :: arguments )
      when Option.is_some (view_state env view) ->
        let rec operands env context values = function
          | argument :: rest ->
              recurse env context argument (fun env context value ->
                  operands env context (values @ [ value ]) rest)
          | [] -> (
              match view_state env view with
              | Some (root, capacity, contents, offset, length) -> (
                  let observed = Op ("segment", [ contents; offset; length ]) in
                  let update replacement =
                    done_
                      (IntMap.add root (Op ("buffer-state", [ capacity; replacement ])) env)
                      context
                      (Op ("tuple", []))
                  in
                  match (operation, values) with
                  | "viewLength", [] -> done_ env context length
                  | "values", [] -> done_ env context observed
                  | "viewAt", [ index ] ->
                      if verify then (
                        emit "view index nonnegative" context (Op (">=", [ index; N Z.zero ]));
                        emit "view index upper bound" context (Op ("<", [ index; length ])));
                      done_ env context (Op ("index", [ contents; Op ("+", [ offset; index ]) ]))
                  | "fill", [ value ] ->
                      update (Op ("segmentFill", [ contents; offset; length; value ]))
                  | "viewWrite", [ index; value ] ->
                      if verify then (
                        emit "view index nonnegative" context (Op (">=", [ index; N Z.zero ]));
                        emit "view index upper bound" context (Op ("<", [ index; length ])));
                      update (Op ("segmentWrite", [ contents; Op ("+", [ offset; index ]); value ]))
                  | _ -> assert false)
              | None -> done_ (forget_buffers env) context (Unknown t.id))
        in
        operands env context [] arguments
    | Lambda _ -> done_ env context (logical_raw env (expression t))
    | Number _ | Boolean _ | StringLiteral _ | Variable _ ->
        done_ env context
          (match t.typ with
          | Function _ | Ranked _ -> logical_raw env (expression t)
          | _ -> logical env (expression t))
    | Call (name, arguments) ->
        let rec operands env context values = function
          | [] ->
              call ~request env context t name arguments (List.rev values) (fun env context value ->
                  done_ env context value)
          | argument :: rest ->
              recurse env context argument (fun env context value ->
                  operands env context (value :: values) rest)
        in
        operands env context [] arguments
    | Perform (instance, operation, arguments) ->
        let rec operands env context values = function
          | [] -> request env context instance operation (List.rev values) done_
          | argument :: rest ->
              recurse env context argument (fun env context value ->
                  operands env context (value :: values) rest)
        in
        operands env context [] arguments
    | Handle (instance, body, result, returned, clauses) ->
        let installed =
          List.map
            (fun (operation, argument, clause) ->
              let handler env context arguments resume =
                let env =
                  match (argument, arguments) with
                  | Some binder, [ payload ] -> IntMap.add binder.uid payload env
                  | Some binder, [] -> IntMap.add binder.uid (Op ("tuple", [])) env
                  | None, [] -> env
                  | None, [ _ ]
                    when fst (Option.get (Core.effect_signature instance.typ operation)) = Core.unit
                    ->
                      env
                  | _ -> assert false
                in
                evaluate ~verify ~handlers env context clause (fun env context value ->
                    if snd (Option.get (Core.effect_signature instance.typ operation)) = Abort then
                      done_ env context value
                    else resume env context value)
              in
              ((instance.uid, operation), handler))
            clauses
        in
        evaluate ~verify ~handlers:(installed @ handlers) env context body (fun env context value ->
            evaluate ~verify ~handlers (IntMap.add result.uid value env) context returned done_)
    | MatchSum _ | MatchResult _ ->
        let subject, nominal, arms =
          match t.node with
          | MatchSum (x, arms) ->
              let name = match x.typ with Sum (n, _, _) -> n | _ -> assert false in
              (x, Some name, arms)
          | MatchResult (x, a, yes, b, no) -> (x, None, [ ("Ok", Some a, yes); ("Err", Some b, no) ])
          | _ -> assert false
        in
        recurse env context subject (fun env context value ->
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
                Op ("==", [ value; representation ])
                :: List.map
                     (fun condition -> normalize (rewrite_value value representation condition))
                     context
              in
              recurse env context body done_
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
    | Quantify _ when Core.term_has_effects t ->
        if fn.failures <> [] || handlers <> [] then
          emit "failure paths through this expression require a protocol" context (B false);
        done_ (forget_buffers env) context (Unknown t.id)
    | _ ->
        let children = match t.node with Quantify _ -> [] | _ -> Core.children t in
        let rec operands env context replacements = function
          | [] ->
              let translated = expression_with (fun t -> List.assoc_opt t.id replacements) t in
              let value =
                match t.typ with
                | Function _ | Ranked _ -> logical_raw env translated
                | _ -> logical env translated
              in
              if verify then
                List.iter
                  (emit ("domain of " ^ Core.term_string t) context)
                  (domain_goals
                     ~translate:(fun t -> logical_raw env (expression t))
                     ~entry_translate:(fun t -> logical_raw initial_env (expression t))
                     IntMap.empty context t);
              let env =
                match t.node with
                | Quantify _ when not (Core.term_has_effects t) -> env
                | Call _ | Rank _ | MatchSum _ | MatchResult _ | Quantify _
                | Primitive
                    ( ( "fill" | "viewWrite" | "apply" | "foldl" | "foldr" | "scanl" | "map"
                      | "tabulate" ),
                      _ ) ->
                    forget_buffers env
                | _ -> env
              in
              done_ env context value
          | child :: rest ->
              recurse env context child (fun env context value ->
                  operands env context ((child.id, value) :: replacements) rest)
        in
        operands env context [] children
  and choose env context condition yes no =
    let condition = normalize condition in
    let negative = Op ("not", [ condition ]) in
    match (establish context condition, establish context negative) with
    | Some _, _ -> yes env (condition :: context)
    | _, Some _ -> no env (negative :: context)
    | _ ->
        yes env (condition :: context);
        no env (negative :: context)
  in
  let rec walk env context stmts finish =
    match stmts with
    | [] -> finish env context
    | s :: rest -> (
        match s.operation with
        | Have (claim, reference, application) ->
            let value term = logical_raw env (expression term) in
            let domains term =
              domain_goals ~translate:value
                ~entry_translate:(fun term -> logical_raw initial_env (expression term))
                IntMap.empty context term
            in
            let domain_goals = domains claim in
            List.iter (emit "have expression domain" context) domain_goals;
            let goal = value claim in
            let user =
              List.exists
                (fun (t : Syntax.theorem) -> t.theorem_name = reference.lemma)
                (Core.syntax p).theorems
            in
            let solved, assumptions =
              if user then
                match
                  apply_theorem ~established:theorems ~context ~value ~domains ~application
                    reference goal
                with
                | Some (formula, premises, dependencies) ->
                    ( Some ("theorem application: " ^ reference.lemma),
                      (formula :: premises)
                      @ List.map
                          (fun name -> Op ("proof-dependency", [ Op (name, []) ]))
                          (("theorem:" ^ reference.lemma) :: dependencies)
                      @ context )
                | None -> (None, context)
              else (establish context goal, context)
            in
            let evidence =
              make_evidence fn.source.name ("have by " ^ reference.lemma) assumptions goal solved
            in
            goals := evidence :: !goals;
            let valid =
              Option.is_some solved
              && List.for_all (fun goal -> Option.is_some (establish context goal)) domain_goals
            in
            proof_results := (claim, induction_dependencies context, valid) :: !proof_results;
            let context = if valid then normalize goal :: assumptions else context in
            walk env context rest finish
        | HaveBlock (claim, proof) ->
            let translate term = logical_raw env (expression term) in
            let entry_translate term = logical_raw initial_env (expression term) in
            let typed source = List.assoc source proof.formulas in
            let witness source typ =
              snd
                (List.find
                   (fun (expression, term) -> expression = source && term.typ = typ)
                   proof.formulas)
            in
            let generalized (parameter : binding) = not (IntMap.mem parameter.uid env) in
            let evidence =
              structured_goals ~syntax:(Core.syntax p) ~established:theorems ~subject:fn.source.name
                ~span:s.span ~typed ~witness
                ~application:(fun r -> List.assoc_opt r proof.applications)
                ~parameters:fn.parameters ~dimensions:fn.dimensions ~bindings:proof.bindings
                ~generalized
                ~reserved:
                  (List.map snd (IntMap.bindings env)
                  @ List.map (fun (_, term) -> translate term) proof.formulas)
                ~translate ~entry_translate ~initial_context:context ~proposition:claim
                proof.commands
            in
            let valid = List.for_all (fun (e : evidence) -> e.status = "proved") evidence in
            goals := List.rev_append evidence !goals;
            proof_results := (claim, induction_dependencies context, valid) :: !proof_results;
            let context =
              if valid then
                let dependencies =
                  List.sort_uniq compare
                    (List.concat_map (fun (e : evidence) -> e.dependencies) evidence)
                in
                normalize (translate claim)
                :: List.map (fun name -> Op ("proof-dependency", [ Op (name, []) ])) dependencies
                @ context
              else context
            in
            walk env context rest finish
        | Bind (b, x) ->
            evaluate env context x (fun env context value ->
                walk (IntMap.add b.uid value env) context rest finish)
        | Unpack (witness, b, x) ->
            evaluate env context x (fun env context value ->
                walk
                  (IntMap.add witness.uid (Op ("size", [ value ])) (IntMap.add b.uid value env))
                  context rest finish)
        | Set (b, x) ->
            evaluate env context x (fun env context value ->
                walk (IntMap.add b.uid value env) context rest finish)
        | Assert x ->
            evaluate ~verify:true env context x (fun env context value ->
                emit (Core.term_string x) context value;
                (* Runtime assertions are checked on the success edge. *)
                walk env (value :: context) rest finish)
        | Return value ->
            evaluate env context value (fun env context result ->
                let value = result in
                let context = Op ("defined", [ value ]) :: context in
                let env = IntMap.add fn.result.uid value env in
                let env =
                  match fn.witness with
                  | Some b -> IntMap.add b.uid (Op ("size", [ value ])) env
                  | None -> env
                in
                List.iter (emit_term env context) fn.ensures)
        | Branch (c, a, b) ->
            evaluate env context c (fun env context condition ->
                choose env context condition
                  (fun env context -> walk env context (a @ rest) finish)
                  (fun env context -> walk env context (b @ rest) finish))
        | Region (_, body) -> walk env context (body @ rest) finish
        | BufferScope (buffer, capacity, body) ->
            evaluate env context capacity (fun env context capacity ->
                walk
                  (IntMap.add buffer.uid (Op ("buffer-state", [ capacity; Op ("vector", []) ])) env)
                  (Op ("buffer-state-rules", []) :: context)
                  body
                  (fun env context -> walk (IntMap.remove buffer.uid env) context rest finish))
        | BufferView (parent, view, body) -> (
            match IntMap.find_opt parent.uid env with
            | Some (Op ("buffer-state", [ _; contents ])) ->
                let view_value =
                  Op
                    ( "view-state",
                      [ N (Z.of_int parent.uid); N Z.zero; normalize (Op ("size", [ contents ])) ]
                    )
                in
                walk (IntMap.add view.uid view_value env) context body (fun after context ->
                    walk (IntMap.remove view.uid after) context rest finish)
            | _ ->
                walk env initial_context body (fun after _ ->
                    walk (havoc after [ parent ]) initial_context rest finish))
        | Loop (condition, invariants, decrease, body) ->
            let established = ref (check_invariants env context invariants) in
            let dependencies = ref (induction_dependencies context) in
            let induction =
              match invariants with
              | [] -> []
              | _ ->
                  let id = !fresh in
                  decr fresh;
                  [ Op ("loop-induction", [ N (Z.of_int id) ]) ]
            in
            let env = forget_loop_buffers (havoc env (assigned body)) condition body in
            let invs = List.map (fun inv -> logical_raw env (expression inv)) invariants in
            let frame = if IntMap.is_empty env then [] else [ Op ("loop-frame", []) ] in
            let loop_context = induction @ invs @ frame @ context in
            let old_decrease = Option.map (fun d -> logical_raw env (expression d)) decrease in
            evaluate ~verify:(fn.source.total || termination) env loop_context condition
              (fun env loop_context condition ->
                let active = condition :: loop_context in
                (if fn.source.total || termination then
                   match old_decrease with
                   | Some d -> emit "nonnegative loop measure" active (Op (">=", [ d; N Z.zero ]))
                   | None -> emit "loop needs a decreasing measure" [] (B false));
                walk env active body (fun after body_context ->
                    let preserved = check_invariants after body_context invariants in
                    established := !established && preserved;
                    dependencies := induction_dependencies body_context @ !dependencies;
                    if fn.source.total || termination then
                      Option.iter
                        (fun old ->
                          let next = logical_raw after (expression (Option.get decrease)) in
                          emit "strictly decreasing loop measure" body_context
                            (Op ("<", [ next; old ])))
                        old_decrease);
                walk env (Op ("not", [ condition ]) :: loop_context) rest finish);
            List.iter
              (function
                | Op ("loop-induction", [ N id ]) ->
                    Hashtbl.add loop_checks (Z.to_int id)
                      (!established, List.sort_uniq Int.compare !dependencies)
                | _ -> assert false)
              induction
        | Borrow (parent, cut, left, right, body)
          when match parent.typ with Array _ -> true | _ -> false ->
            evaluate env context cut (fun env context cut ->
                let contents = logical env (V (parent.uid, parent.typ)) in
                let length = normalize (Op ("size", [ contents ])) in
                let root = !fresh in
                decr fresh;
                let aliases = Option.value (Hashtbl.find_opt root_aliases parent.uid) ~default:[] in
                Hashtbl.replace root_aliases parent.uid (root :: aliases);
                let view offset length = Op ("view-state", [ N (Z.of_int root); offset; length ]) in
                let env =
                  IntMap.add root (Op ("buffer-state", [ length; contents ])) env
                  |> IntMap.add left.uid (view (N Z.zero) cut)
                  |> IntMap.add right.uid (view cut (Op ("-", [ length; cut ])))
                in
                walk env
                  (Op ("buffer-state-rules", []) :: Op ("<=", [ cut; length ]) :: context)
                  body
                  (fun after context ->
                    let contents =
                      logical after (Op ("bufferValues", [ V (root, Buffer Syntax.Unit) ]))
                    in
                    let env =
                      IntMap.remove root after |> IntMap.remove left.uid |> IntMap.remove right.uid
                      |> IntMap.add parent.uid contents
                    in
                    walk env context rest finish))
        | Borrow (parent, cut, left, right, body)
          when match parent.typ with
               | Buffer _ -> true
               | _ -> Option.is_some (view_state env parent) ->
            evaluate env context cut (fun env context cut ->
                let root, offset, length =
                  match view_state env parent with
                  | Some (root, _, _, offset, length) -> (root, offset, length)
                  | None ->
                      let state = IntMap.find parent.uid env in
                      (parent.uid, N Z.zero, normalize (Op ("bufferLength", [ state ])))
                in
                let view offset length = Op ("view-state", [ N (Z.of_int root); offset; length ]) in
                let env =
                  IntMap.add left.uid (view offset cut)
                    (IntMap.add right.uid
                       (view (Op ("+", [ offset; cut ])) (Op ("-", [ length; cut ])))
                       env)
                in
                let context = Op ("<=", [ cut; length ]) :: context in
                walk env context body (fun after context ->
                    walk
                      (IntMap.remove left.uid (IntMap.remove right.uid after))
                      context rest finish))
        | Borrow (parent, _, _, _, body) ->
            walk (forget_buffers env) initial_context body (fun after _ ->
                walk (havoc after [ parent ]) initial_context rest finish)
        | Eval x -> evaluate env context x (fun env context _ -> walk env context rest finish))
  in
  walk initial_env initial_context fn.body (fun env context ->
      if fn.result.typ = Scalar Syntax.Unit then
        let env = IntMap.add fn.result.uid (Op ("tuple", [])) env in
        List.iter (emit_term env context) fn.ensures);
  List.iter
    (fun (claim, dependencies, valid) -> on_proof claim (valid && valid_inductions [] dependencies))
    !proof_results;
  List.iter
    (fun (term, dependencies, valid) -> on_call term (valid && valid_inductions [] dependencies))
    !call_results;
  List.rev !goals

let run_with_calls p =
  let calls = ref [] and proofs = ref [] in
  let theorem_goals, theorems = prove_theorems p in
  let functions = Core.functions p in
  let rec reachable visited name =
    if List.mem name visited then visited
    else
      List.fold_left
        (fun visited (call : Core.call_obligation) ->
          if call.caller = name then reachable visited call.callee else visited)
        (name :: visited) (Core.calls p)
  in
  let total_dependencies =
    List.fold_left
      (fun visited fn -> if fn.source.total then reachable visited fn.source.name else visited)
      [] functions
  in
  let rec terminating path name =
    let fn = find_function p name in
    let abortive_effect name =
      List.exists
        (fun (instance : binding) -> instance.name = name && Core.abortive_effect instance.typ)
        fn.instances
    in
    (not (List.mem name path))
    && List.for_all abortive_effect fn.source.effects
    && finite_block (name :: path) fn.body
  and finite_callback path = function
    | { node = Lambda (_, body); _ } -> finite_term path body
    | _ -> false
  and finite_term path term =
    let finite = finite_term path in
    match term.node with
    | Lambda _ -> true
    | Call (name, args) -> List.for_all finite args && terminating path name
    | Rank (_, f, args) -> List.for_all finite args && finite_callback path f
    | Primitive (("apply" | "rank" | "map" | "foldl" | "foldr" | "scanl"), callback :: args) ->
        List.for_all finite args && finite_callback path callback
    | Primitive ("tabulate", [ shape; callback ]) -> finite shape && finite_callback path callback
    | _ -> List.for_all finite (Core.children term)
  and finite_block path body =
    List.for_all
      (fun statement ->
        match statement.operation with
        | Have _ | HaveBlock _ -> true
        | Bind (_, x) | Set (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) ->
            finite_term path x
        | Branch (c, a, b) -> finite_term path c && finite_block path a && finite_block path b
        | Loop (c, _, _, body) -> finite_term path c && finite_block path body
        | Borrow (_, cut, _, _, body) | BufferScope (_, cut, body) ->
            finite_term path cut && finite_block path body
        | Region (_, body) | BufferView (_, _, body) -> finite_block path body)
      body
  in
  let checked = Hashtbl.create 16 and visiting = Hashtbl.create 16 in
  let contracts = ref [] in
  let rec verify fn =
    if Hashtbl.mem checked fn.source.name || Hashtbl.mem visiting fn.source.name then []
    else (
      Hashtbl.add visiting fn.source.name ();
      let dependencies =
        List.concat_map
          (fun (edge : Core.call_obligation) ->
            if edge.caller = fn.source.name then verify (find_function p edge.callee) else [])
          (Core.calls p)
      in
      let goals =
        prove_function
          ~termination:(List.mem fn.source.name total_dependencies)
          ~on_call:(fun (term : term) valid -> calls := (term.id, valid) :: !calls)
          ~on_proof:(fun (claim : term) valid -> proofs := (claim.id, valid) :: !proofs)
          ~theorems ~contracts:!contracts p fn
      in
      let goals =
        if fn.source.total then
          goals
          @ [
              make_evidence fn.source.name "call graph termination" []
                (B (terminating [] fn.source.name))
                (if terminating [] fn.source.name then
                   Some "finite primitives, loop measures, established callback termination"
                 else None);
            ]
        else goals
      in
      Hashtbl.remove visiting fn.source.name;
      Hashtbl.add checked fn.source.name ();
      if List.for_all (fun goal -> goal.status = "proved") goals then
        contracts := fn.source.name :: !contracts;
      dependencies @ goals)
  in
  let goals = List.concat_map verify functions in
  ({ goals = goals @ theorem_goals; sorts = source_sorts p }, !calls, !proofs)

let run p =
  Smt.with_cache (fun () ->
      let report, _, _ = run_with_calls p in
      report)

(* The admission token has no public constructor. Only this module can join
   path evidence to a checked program. Source positions are diagnostic data. *)
module Admission : sig
  type t

  val check : Core.t -> t * report Lazy.t
  val checked : t -> Core.t
end = struct
  type t = Admitted of Core.t

  let checked (Admitted p) = p

  let check p =
    let verification = lazy (Smt.with_cache (fun () -> run_with_calls p)) in
    let results id outcomes =
      List.filter_map (fun (site, valid) -> if site = id then Some valid else None) outcomes
    in
    let proof (obligation : Core.proof_obligation) =
      let _, _, proofs = Lazy.force verification in
      match results obligation.claim.id proofs with
      | first :: rest when first && List.for_all Fun.id rest -> ()
      | _ -> Diagnostic.error obligation.at "have claim is unproved; execution rejected"
    in
    let call (obligation : Core.call_obligation) =
      let _, calls, _ = Lazy.force verification in
      let established =
        match results obligation.call_id calls with
        | first :: rest -> first && List.for_all Fun.id rest
        | [] ->
            (* Calls inside closures and quantifiers may have no symbolic execution
               path. Require a direct proof in the lexical context in that case. *)
            let callee, env = call_substitution p obligation in
            let context = List.map expression obligation.context in
            if
              List.exists
                (fun (b : binding) -> match b.typ with Buffer _ | Slice _ -> true | _ -> false)
                callee.parameters
            then callee.requires = [] || List.exists (fun fact -> normalize fact = B false) context
            else
              let translate term =
                contract_expression ~reduce:false ~entry:env env (expression term)
              in
              List.for_all
                (fun term ->
                  List.for_all
                    (fun goal -> Option.is_some (establish context goal))
                    (domain_goals ~translate IntMap.empty context term @ [ translate term ]))
                callee.requires
      in
      if not established then
        Diagnostic.error obligation.at "call to %s has an unproved precondition; execution rejected"
          obligation.callee
    in
    let safety (goal : Core.safety_obligation) =
      let fn = find_function p goal.caller in
      let dimensions =
        List.map (fun b -> Op ("dimension", [ V (b.uid, b.typ); Op (b.name, []) ])) fn.dimensions
      in
      let context = dimensions @ List.map expression goal.context in
      if Option.is_none (establish context (expression goal.proposition)) then
        Diagnostic.error goal.at "%s is unproved; execution rejected" goal.reason
    in
    List.iter proof (Core.proofs p);
    List.iter call (Core.calls p);
    List.iter safety (Core.obligations p);
    ( Admitted p,
      lazy
        (let report, _, _ = Lazy.force verification in
         report) )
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
  | Op (name, args) -> `List (`String name :: List.map expression_json args)

let success report = List.for_all (fun goal -> goal.status = "proved") report.goals
let rules_version = "l-rules-60"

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

let admitted_json admitted report =
  let p = Admission.checked admitted in
  let open Yojson.Basic.Util in
  ignore (fun x -> to_string x);
  `Assoc
    [
      ("schema_version", `Int 1);
      ("rules_version", `String rules_version);
      ("source_sorts", `List (List.map sort_json (IntMap.bindings report.sorts)));
      ( "theorem_interfaces",
        `List
          (List.map
             (fun (t : Syntax.theorem) ->
               `Assoc
                 [
                   ("name", `String t.theorem_name);
                   ("type_parameters", `List (List.map (fun n -> `String n) t.type_parameters));
                   ("dimensions", `List (List.map (fun n -> `String n) t.dimensions));
                 ])
             (Core.syntax p).theorems) );
      ( "effect_interfaces",
        `List
          (List.map
             (fun (d : Syntax.effect_decl) ->
               `Assoc
                 [
                   ("family", `String d.effect_name);
                   ("type_parameters", `List (List.map (fun name -> `String name) d.parameters));
                   ( "operations",
                     `List
                       (List.map
                          (fun (op : Syntax.effect_operation) ->
                            `Assoc
                              [
                                ("operation", `String op.operation);
                                ( "protocol",
                                  `String
                                    (if Option.is_none op.response then "never" else "tail_once") );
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
      ( "failure_contracts",
        `List
          (List.concat_map
             (fun (fn : Core.function_decl) ->
               List.map
                 (fun ((binder : binding), condition) ->
                   `Assoc
                     [
                       ("function", `String fn.source.name);
                       ("binder", `String binder.name);
                       ("payload", `String (Core.type_name binder.typ));
                       ("condition", expression_json (expression condition));
                     ])
                 fn.failures)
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
                         ("caller", `String goal.caller);
                         ("claim", `String (Core.term_string goal.proposition));
                         ("status", `String "established");
                       ])
                   (Core.obligations p)
                @ List.map
                    (fun (goal : Core.call_obligation) ->
                      `Assoc
                        [
                          ("kind", `String "call preconditions");
                          ("caller", `String goal.caller);
                          ("callee", `String goal.callee);
                          ("status", `String "established");
                        ])
                    (Core.calls p)
                @ List.map
                    (fun (goal : Core.proof_obligation) ->
                      `Assoc
                        [
                          ("kind", `String "erased have claim");
                          ("caller", `String goal.caller);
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
               `Assoc
                 [
                   ("subject", `String e.subject);
                   ("goal", `String e.goal);
                   ("status", `String e.status);
                   ("rule", `String e.rule);
                   ("assumptions", `List (List.map expression_json e.assumptions));
                   ("proposition", expression_json e.proposition);
                   ("dependencies", `List (List.map (fun d -> `String d) e.dependencies));
                 ])
             report.goals) );
    ]

let json p report = admitted_json (admit p) report

let replay p recorded =
  match Admission.check p with
  | admitted, report ->
      let current = Lazy.force report in
      success current && admitted_json admitted current = recorded
  | exception Diagnostic.Error _ -> false
