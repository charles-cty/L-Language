open Core
module IntMap = Map.Make (Int)

type value =
  | Num of Syntax.scalar * Z.t
  | Bool of bool
  | Unit
  | Vector of value array
  | Tuple of value list
  | Record of string * (string * value) list
  | OpaqueRecord of string * (string * value) list
  | VariantValue of string * string * value option
  | OpaqueVariantValue of string * string * value option
  | Matrix of int list * value array
  | ResultValue of bool * value
  | Text of string
  | Closure of binding list * Cbpv.computation * environment
  | Slice of slice
  | Buffer of buffer
  | Instance of int
  | Continuation of { mutable consumed : bool; invoke : value -> bool -> (value -> step) -> step }

and step = Done of value | More of Diagnostic.span * (unit -> step)
and environment = value ref IntMap.t
and slice = { storage : value array; lo : int; hi : int; resource : int; mutable active : bool }

and buffer = {
  mutable data : value array;
  mutable used : int;
  mutable active : bool;
  mutable borrowed : bool;
}

type limits = { steps : int; elements : int }

let default_limits = { steps = 1_000_000; elements = 1_000_000 }

type failure = { at : Diagnostic.span; message : string }

exception Failure of failure

let fail at message = raise (Failure { at; message })
let more at next = More (at, next)

type cleanup = { action : unit -> unit; mutable live : bool }
type parked = { instance : int; owned : cleanup list }

type handler = {
  instance : int;
  operations : (string * typ * resumption) list;
  env : environment;
  old : environment;
  clauses : (string * binding option * Cbpv.computation) list;
  outer : handler list;
  mutable finish : value -> step;
  cleanups : cleanup list;
}

type state = {
  program : Core.t;
  normalized : Cbpv.t;
  tail_resumes : int list;
  limits : limits;
  mutable steps : int;
  mutable allocated : int;
  mutable handlers : handler list;
  mutable next_instance : int;
  mutable parked : parked list;
  mutable cleanups : cleanup list;
}

let release cleanup =
  if cleanup.live then (
    cleanup.live <- false;
    cleanup.action ())

let abandon_parked state suspended target =
  let rec abandoned = function
    | [] -> []
    | (h : handler) :: _ when h.instance = target -> []
    | h :: rest -> h.instance :: abandoned rest
  in
  let ids = abandoned suspended in
  let dropped, live = List.partition (fun (p : parked) -> List.mem p.instance ids) state.parked in
  state.parked <- live;
  List.iter (fun (p : parked) -> List.iter release p.owned) dropped

let unwind state target =
  while state.cleanups != target do
    match state.cleanups with
    | cleanup :: rest ->
        state.cleanups <- rest;
        release cleanup
    | [] -> invalid_arg "effect cleanup boundary is no longer active"
  done

let number at = function Num (_, n) -> n | _ -> fail at "expected numeric value"
let boolean at = function Bool b -> b | _ -> fail at "expected Bool"
let vector at = function Vector xs -> xs | _ -> fail at "expected vector"

let buffer at = function
  | Buffer b when b.active && not b.borrowed -> b
  | Buffer b when b.active -> fail at "BorrowConflict: buffer permission is suspended"
  | _ -> fail at "expired buffer permission"

let path_value at = function
  | Text path when not (String.contains path '\000') -> path
  | Text _ -> fail at "DomainError: path contains NUL"
  | _ -> fail at "expected String path"

let array_parts at = function
  | Vector xs -> ([ Array.length xs ], xs)
  | Matrix (shape, xs) -> (shape, xs)
  | _ -> fail at "expected array"

let array_value shape xs = match shape with [ _ ] -> Vector xs | _ -> Matrix (shape, xs)

let index_offset at shape index =
  let coordinates =
    match (shape, index) with
    | [ _ ], Num _ -> [ index ]
    | [], Unit -> []
    | ds, Tuple coordinates when List.length ds = List.length coordinates -> coordinates
    | _ -> fail at "BoundsError"
  in
  List.fold_left2
    (fun offset dimension coordinate ->
      let n = number at coordinate in
      if Z.sign n < 0 || Z.geq n (Z.of_int dimension) then fail at "BoundsError";
      (offset * dimension) + Z.to_int n)
    0 shape coordinates

let checked at scalar n =
  if scalar = Syntax.I64 && not (Z.fits_int64 n) then fail at "Overflow";
  if scalar = Syntax.Nat && Z.sign n < 0 then fail at "DomainError: negative Nat";
  Num (scalar, n)

let count at n =
  if Z.sign n < 0 || not (Z.fits_int n) then fail at "ResourceExhausted: size is not representable";
  Z.to_int n

let allocate state at n =
  if n < 0 || n > state.limits.elements - state.allocated then
    fail at "ResourceExhausted: element budget";
  state.allocated <- state.allocated + n

let rec equal a b =
  match (a, b) with
  | ( (VariantValue (n, c, x) | OpaqueVariantValue (n, c, x)),
      (VariantValue (m, d, y) | OpaqueVariantValue (m, d, y)) ) -> (
      n = m && c = d
      && match (x, y) with Some x, Some y -> equal x y | None, None -> true | _ -> false)
  | Num (s, x), Num (t, y) -> s = t && Z.equal x y
  | Bool x, Bool y -> x = y
  | Unit, Unit -> true
  | Vector xs, Vector ys -> Array.length xs = Array.length ys && Array.for_all2 equal xs ys
  | Matrix (s, xs), Matrix (t, ys) ->
      s = t && Array.length xs = Array.length ys && Array.for_all2 equal xs ys
  | Tuple xs, Tuple ys -> List.length xs = List.length ys && List.for_all2 equal xs ys
  | (Record (n, xs) | OpaqueRecord (n, xs)), (Record (m, ys) | OpaqueRecord (m, ys)) ->
      n = m
      && List.map fst xs = List.map fst ys
      && List.for_all2 (fun (_, x) (_, y) -> equal x y) xs ys
  | ResultValue (a, x), ResultValue (b, y) -> a = b && equal x y
  | Text a, Text b -> a = b
  | _ -> false

let rec display = function
  | OpaqueRecord (name, _) -> name ^ "{...}"
  | OpaqueVariantValue (name, _, _) -> name ^ "{...}"
  | Instance _ -> "<effect instance>"
  | Continuation _ -> "<affine continuation>"
  | VariantValue (_, name, payload) -> (
      match payload with None -> name | Some v -> name ^ "(" ^ display v ^ ")")
  | Num (_, n) -> Z.to_string n
  | Bool b -> string_of_bool b
  | Unit -> "()"
  | Vector xs -> "[" ^ String.concat "," (Array.to_list (Array.map display xs)) ^ "]"
  | Matrix (shape, xs) ->
      "reshape(["
      ^ String.concat "," (List.map string_of_int shape)
      ^ "]," ^ display (Vector xs) ^ ")"
  | Tuple xs -> "(" ^ String.concat "," (List.map display xs) ^ ")"
  | Record (name, fields) ->
      name ^ "{" ^ String.concat "," (List.map (fun (n, v) -> n ^ "=" ^ display v) fields) ^ "}"
  | Text value -> Yojson.Basic.to_string (`String value)
  | ResultValue (ok, value) -> (if ok then "Ok(" else "Err(") ^ display value ^ ")"
  | Closure _ -> "<function>"
  | Slice _ -> "<borrowed slice>"
  | Buffer _ -> "<scoped buffer>"

let scalar_binary at (op : Operator.lifted) a b =
  match (a, b) with
  | Unit, Unit when op = `Eq -> Bool true
  | Text a, Text b when op = `Eq -> Bool (a = b)
  | Num (s, x), Num (t, y) when s = t -> (
      match op with
      | `Plus | `Add -> checked at s (Z.add x y)
      | `Minus | `Sub -> checked at s (Z.sub x y)
      | `Times | `Mul -> checked at s (Z.mul x y)
      | `Divide ->
          if Z.equal y Z.zero then fail at "DivisionByZero";
          checked at s (Z.div x y)
      | `Max -> checked at s (Z.max x y)
      | `Min -> checked at s (Z.min x y)
      | `Lt -> Bool (Z.lt x y)
      | `Le -> Bool (Z.leq x y)
      | `Gt -> Bool (Z.gt x y)
      | `Ge -> Bool (Z.geq x y)
      | `Eq -> Bool (Z.equal x y)
      | _ -> fail at ("unsupported numeric operator " ^ Operator.name op))
  | Bool x, Bool y -> (
      match op with
      | `BoolAnd -> Bool (x && y)
      | `BoolOr -> Bool (x || y)
      | `Eq -> Bool (x = y)
      | _ -> fail at "invalid Bool operator")
  | _ -> fail at "operand type mismatch"

let lift state at op a b =
  match (a, b) with
  | (Matrix _ as a), (Matrix _ as b) ->
      let sa, xs = array_parts at a and sb, ys = array_parts at b in
      if sa <> sb then fail at "ShapeMismatch";
      allocate state at (Array.length xs);
      array_value sa (Array.map2 (scalar_binary at op) xs ys)
  | Matrix (shape, xs), b when match b with Num _ | Bool _ -> true | _ -> false ->
      allocate state at (Array.length xs);
      array_value shape (Array.map (fun a -> scalar_binary at op a b) xs)
  | a, Matrix (shape, ys) when match a with Num _ | Bool _ -> true | _ -> false ->
      allocate state at (Array.length ys);
      array_value shape (Array.map (scalar_binary at op a) ys)
  | Vector xs, Vector ys ->
      if Array.length xs <> Array.length ys then fail at "ShapeMismatch";
      allocate state at (Array.length xs);
      Vector (Array.map2 (scalar_binary at op) xs ys)
  | Vector xs, b ->
      allocate state at (Array.length xs);
      Vector (Array.map (fun a -> scalar_binary at op a b) xs)
  | a, Vector ys ->
      allocate state at (Array.length ys);
      Vector (Array.map (scalar_binary at op a) ys)
  | _ -> scalar_binary at op a b

let rec validate at dims typ value =
  match (typ, value) with
  | Core.Slice (s, _, _), Slice view when view.active ->
      for index = view.lo to view.hi - 1 do
        validate at dims (Scalar s) view.storage.(index)
      done
  | Core.Buffer s, Buffer owned when owned.active && not owned.borrowed ->
      for index = 0 to owned.used - 1 do
        validate at dims (Scalar s) owned.data.(index)
      done
  | TypeParameter _, _ -> ()
  | Capability _, Instance _ -> ()
  | Sum (n, _, variants), (VariantValue (m, name, payload) | OpaqueVariantValue (m, name, payload))
    when n = m -> (
      match (List.assoc_opt name variants, payload) with
      | Some (Some t), Some v -> validate at dims t v
      | Some None, None -> ()
      | _ -> fail at "invalid sum payload")
  | Scalar s, Num (t, n) when s = t -> ignore (checked at s n)
  | Scalar Syntax.Bool, Bool _ | Scalar Syntax.Unit, Unit -> ()
  | Array (s, [ d ]), Vector xs ->
      let length =
        match d with
        | Known n -> Some n
        | Symbol (id, _) -> List.assoc_opt id dims
        | Dynamic _ -> None
      in
      Option.iter
        (fun n -> if not (Z.equal n (Z.of_int (Array.length xs))) then fail at "ShapeMismatch")
        length;
      Array.iter (validate at dims s) xs
  | Array (s, ds), Matrix (shape, xs) when List.length ds = List.length shape ->
      List.iter2
        (fun d actual ->
          let expected =
            match d with
            | Known n -> Some n
            | Symbol (id, _) -> List.assoc_opt id dims
            | Dynamic _ -> None
          in
          Option.iter
            (fun n -> if not (Z.equal n (Z.of_int actual)) then fail at "ShapeMismatch")
            expected)
        ds shape;
      Array.iter (validate at dims s) xs
  | Product ts, Tuple vs when List.length ts = List.length vs -> List.iter2 (validate at dims) ts vs
  | Core.Record (n, _, _, fields), (Record (m, vs) | OpaqueRecord (m, vs))
    when n = m && List.map fst fields = List.map fst vs ->
      List.iter2 (fun (_, t) (_, v) -> validate at dims t v) fields vs
  | Function _, Closure _ -> ()
  | Ranked _, Closure _ -> ()
  | Result (a, b), ResultValue (ok, value) -> validate at dims (if ok then a else b) value
  | Scalar Syntax.String, Text _ -> ()
  | _ -> fail at ("value does not inhabit " ^ Core.type_name typ)

let lookup env at b =
  match IntMap.find_opt b.uid env with
  | Some cell -> !cell
  | None -> fail at ("uninitialized " ^ b.name)

let bind env b value = IntMap.add b.uid (ref value) env
let snapshot env = IntMap.map (fun cell -> ref !cell) env

let validate_local env at typ value =
  let rec dimensions = function
    | Array (element, ds) ->
        dimensions element
        @ List.filter_map
            (function
              | Symbol (id, _) -> (
                  match IntMap.find_opt id env with
                  | Some cell -> Some (id, number at !cell)
                  | None -> fail at "missing shape witness")
              | _ -> None)
            ds
    | Result (a, b) -> dimensions a @ dimensions b
    | Product ts -> List.concat_map dimensions ts
    | Core.Record (_, args, ds, fields) ->
        dimensions (Product (Array (unit, ds) :: args))
        @ List.concat_map (fun (_, t) -> dimensions t) fields
    | Sum (_, args, variants) -> List.concat_map dimensions (args @ List.filter_map snd variants)
    | _ -> []
  in
  validate at (dimensions typ) typ value

exception Io_error

(* Only host I/O errors enter the recoverable result. Domain and resource
   failures retain their own execution paths. Each handle is scoped here. *)
let file_operation state at operation args =
  let action () =
    match (operation, args) with
    | (`Read | `TryRead), [ path ] ->
        let channel = open_in_bin (path_value at path) in
        Fun.protect
          ~finally:(fun () -> close_in_noerr channel)
          (fun () ->
            if (Unix.fstat (Unix.descr_of_in_channel channel)).Unix.st_kind <> Unix.S_REG then
              raise Io_error;
            let length = in_channel_length channel in
            allocate state at length;
            let bytes = really_input_string channel length in
            let result =
              Vector (Array.init length (fun i -> Num (Syntax.Nat, Z.of_int (Char.code bytes.[i]))))
            in
            close_in channel;
            result)
    | (`Write | `TryWrite), [ path; bytes ] ->
        let path = path_value at path in
        let bytes = vector at bytes in
        Array.iter
          (fun byte ->
            let n = number at byte in
            if Z.sign n < 0 || Z.gt n (Z.of_int 255) then fail at "DomainError: byte outside 0..255")
          bytes;
        let channel = open_out_bin path in
        Fun.protect
          ~finally:(fun () -> close_out_noerr channel)
          (fun () ->
            Array.iter
              (fun byte -> output_char channel (Char.chr (Z.to_int (number at byte))))
              bytes;
            close_out channel);
        Unit
    | _ -> fail at "invalid file protocol"
  in
  try Ok (action ()) with Sys_error _ | End_of_file | Unix.Unix_error _ | Io_error -> Error ()

let eval_value env at (v : Cbpv.value) =
  match v.form with
  | Number n -> checked at (Option.get (element v.typ)) n
  | Boolean b -> Bool b
  | Unit -> Unit
  | Variable b -> lookup env at b
  | Temporary id -> !(IntMap.find id env)
  | Thunk (params, body) -> Closure (params, body, snapshot env)

let rec result_guard = function
  | Array _ | Bottom -> true
  | Product ts -> List.exists result_guard ts
  | Core.Record (_, _, _, fields) -> List.exists (fun (_, t) -> result_guard t) fields
  | Sum (_, _, variants) ->
      List.exists (fun (_, t) -> Option.fold ~none:false ~some:result_guard t) variants
  | Result (a, b) -> result_guard a || result_guard b
  | _ -> false

type tail_build =
  | ConcatBuild of value array * bool
  | DeferredConcatBuild of value array * bool
  | ValueBuild of int * (value -> value)

type tail_context = {
  finish_tail : value -> step;
  mutable tail_checks : (Diagnostic.span * typ) list;
  mutable tail_cleanup : cleanup list option;
  mutable tail_builds : (Diagnostic.span * tail_build * (Diagnostic.span * typ) list) list;
}

let tail_context finish_tail =
  { finish_tail; tail_checks = []; tail_builds = []; tail_cleanup = None }

let add_tail_check context env at typ =
  if result_guard typ then
    let typ =
      map_dimensions
        (function
          | Symbol (uid, _) as d -> (
              match IntMap.find_opt uid env with Some v -> Known (number at !v) | None -> d)
          | d -> d)
        typ
    in
    let schema t = map_dimensions (fun _ -> Dynamic 0) t in
    let rec merge = function
      | [] -> [ (at, typ) ]
      | (site, previous) :: rest when schema previous = schema typ ->
          let dimensions = ref [] in
          ignore
            (map_dimensions
               (fun d ->
                 dimensions := d :: !dimensions;
                 d)
               typ);
          dimensions := List.rev !dimensions;
          let merged =
            map_dimensions
              (fun d ->
                let other = List.hd !dimensions in
                dimensions := List.tl !dimensions;
                match (d, other) with
                | Dynamic _, d | d, Dynamic _ -> d
                | Known a, Known b when not (Z.equal a b) -> Known Z.minus_one
                | _ -> d)
              previous
          in
          (site, merged) :: rest
      | x :: rest -> x :: merge rest
    in
    context.tail_checks <- merge context.tail_checks

let finish_tail state context value =
  let check checks value = List.iter (fun (at, typ) -> validate at [] typ value) checks in
  check context.tail_checks value;
  let rec build value = function
    | [] ->
        Option.iter (unwind state) context.tail_cleanup;
        context.finish_tail value
    | (at, constructor, checks) :: rest ->
        let value =
          match constructor with
          | (ConcatBuild (part, suffix) | DeferredConcatBuild (part, suffix)) as builder ->
              (match builder with
              | DeferredConcatBuild _ -> allocate state at (Array.length part)
              | _ -> ());
              let child = vector at value in
              allocate state at (Array.length part + Array.length child);
              Vector (if suffix then Array.append child part else Array.append part child)
          | ValueBuild (count, build) ->
              let value = build value in
              allocate state at count;
              value
        in
        check checks value;
        build value rest
  in
  build value context.tail_builds

let tail_constructor state env at id typ instruction =
  let shape values build =
    let holes =
      List.fold_left
        (fun count (v : Cbpv.value) ->
          match v.form with Temporary n when n = id -> count + 1 | _ -> count)
        0 values
    in
    let available (v : Cbpv.value) =
      match v.form with Temporary n -> n = id || IntMap.mem n env | Thunk _ -> false | _ -> true
    in
    if holes <> 1 || not (List.for_all available values) then None
    else
      let parts =
        List.map
          (fun (v : Cbpv.value) ->
            match v.form with Temporary n when n = id -> None | _ -> Some (eval_value env at v))
          values
      in
      Some
        (ValueBuild
           ( List.length values,
             fun child ->
               let value = build (List.map (function None -> child | Some v -> v) parts) in
               (match instruction with
               | Cbpv.Vector _ | Record _ | Variant _ -> validate_local env at typ value
               | _ -> ());
               value ))
  in
  match instruction with
  | Cbpv.Vector values -> shape values (fun values -> Vector (Array.of_list values))
  | Tuple values -> shape values (fun values -> Tuple values)
  | Record (name, fields) ->
      let opaque =
        List.exists
          (fun (r : Syntax.record_decl) -> r.record_name = name && r.opaque_)
          (Core.syntax state.program).records
      in
      let names = List.map fst fields in
      shape (List.map snd fields) (fun values ->
          let fields = List.combine names values in
          let declared =
            match typ with Core.Record (_, _, _, fields) -> fields | _ -> assert false
          in
          let fields = List.map (fun (name, _) -> (name, List.assoc name fields)) declared in
          if opaque then OpaqueRecord (name, fields) else Record (name, fields))
  | Constructor (ok, payload) ->
      shape [ payload ] (function [ value ] -> ResultValue (ok, value) | _ -> assert false)
  | Variant (name, Some payload) ->
      let family = match typ with Sum (name, _, _) -> name | _ -> assert false in
      let opaque =
        List.exists
          (fun (s : Syntax.sum_decl) -> s.sum_name = family && s.opaque_)
          (Core.syntax state.program).sums
      in
      shape [ payload ] (function
        | [ value ] ->
            if opaque then OpaqueVariantValue (family, name, Some value)
            else VariantValue (family, name, Some value)
        | _ -> assert false)
  | _ -> None

let rec tail_constructors state env id (body : Cbpv.computation) =
  let make instruction typ = tail_constructor state env body.span id typ instruction in
  match body.operation with
  | Execute instruction -> Option.map (fun c -> [ (body.span, c) ]) (make instruction body.typ)
  | Bind (next, { operation = Execute instruction; typ; _ }, rest) -> (
      match (make instruction typ, tail_constructors state env next rest) with
      | Some c, Some rest -> Some ((body.span, c) :: rest)
      | _ -> None)
  | Return { form = Temporary n; _ } when n = id -> Some []
  | _ -> None

let rec eval state env old (t : term) continuation =
  compute state env old (Cbpv.find state.normalized t) continuation

and compute state env old (c : Cbpv.computation) continuation =
  let k value = more c.span (fun () -> continuation value) in
  more c.span (fun () ->
      let at = c.span in
      let value = eval_value env at in
      match c.operation with
      | MatchSum (x, arms) -> (
          match value x with
          | VariantValue (_, name, payload) | OpaqueVariantValue (_, name, payload) ->
              let _, binder, body = List.find (fun (n, _, _) -> n = name) arms in
              let env =
                match (binder, payload) with
                | Some b, Some v -> bind env b v
                | None, None -> env
                | _ -> fail at "invalid sum pattern"
              in
              compute state env old body k
          | _ -> fail at "match requires a sum")
      | Return v -> k (value v)
      | Bind (id, producer, body) ->
          compute state env old producer (fun v ->
              compute state (IntMap.add id (ref v) env) old body k)
      | Case (_, condition, yes, no) ->
          compute state env old (if boolean at (value condition) then yes else no) k
      | MatchResult (x, ok, yes, err, no) -> (
          match value x with
          | ResultValue (true, v) -> compute state (bind env ok v) old yes k
          | ResultValue (false, v) -> compute state (bind env err v) old no k
          | _ -> fail at "match requires a Result")
      | ResumeScope (_, body) -> compute state env old body k
      | Snapshot body -> compute state old old body k
      | Block body ->
          block state env old at body
            (fun v ->
              validate_local env at c.typ v;
              k v)
            (fun () -> k Unit)
      | Handle (instance, body, result, returned, clauses) ->
          let identity = state.next_instance in
          state.next_instance <- identity + 1;
          let outer = state.handlers in
          let handler =
            {
              instance = identity;
              operations = Core.effect_operations instance.typ;
              env;
              old;
              clauses;
              outer;
              finish = k;
              cleanups = state.cleanups;
            }
          in
          state.handlers <- handler :: outer;
          compute state (bind env instance (Instance identity)) old body (fun v ->
              state.handlers <- outer;
              compute state (bind env result v) old returned (fun v -> handler.finish v))
      | Quantify (q, b, domain, body) ->
          let xs = vector at (value domain) in
          let rec loop i =
            more at (fun () ->
                if i = Array.length xs then k (Bool (q = `Forall))
                else
                  compute state
                    (bind env b xs.(i))
                    old body
                    (fun v ->
                      let yes = boolean at v in
                      if (q = `Forall && not yes) || (q = `Exists && yes) then k (Bool yes)
                      else loop (i + 1)))
          in
          loop 0
      | Execute instruction -> execute state env c instruction k)

and execute state env (c : Cbpv.computation) instruction k =
  let at = c.span in
  let value = eval_value env at in
  let values vs = List.map value vs in
  match instruction with
  | Cbpv.Variant (name, payload) ->
      let payload = Option.map value payload in
      let type_name = match c.typ with Sum (n, _, _) -> n | _ -> assert false in
      let opaque =
        List.exists
          (fun (d : Syntax.sum_decl) -> d.sum_name = type_name && d.opaque_)
          (Core.syntax state.program).sums
      in
      let v =
        if opaque then OpaqueVariantValue (type_name, name, payload)
        else VariantValue (type_name, name, payload)
      in
      validate_local env at c.typ v;
      allocate state at (if Option.is_some payload then 1 else 0);
      k v
  | Cbpv.Read b -> k (lookup env at b)
  | Text text ->
      allocate state at (String.length text);
      k (Text text)
  | Vector vs ->
      let vs = values vs in
      let value = Vector (Array.of_list vs) in
      validate_local env at c.typ value;
      allocate state at (List.length vs);
      k value
  | Tuple vs ->
      let vs = values vs in
      allocate state at (List.length vs);
      k (Tuple vs)
  | Cbpv.Record (name, fields) ->
      let fields = List.map (fun (n, v) -> (n, value v)) fields in
      let declared = match c.typ with Core.Record (_, _, _, types) -> types | _ -> assert false in
      let fields = List.map (fun (n, _) -> (n, List.assoc n fields)) declared in
      let opaque =
        List.exists
          (fun (r : Syntax.record_decl) -> r.record_name = name && r.opaque_)
          (Core.syntax state.program).records
      in
      let record = if opaque then OpaqueRecord (name, fields) else Record (name, fields) in
      validate_local env at c.typ record;
      allocate state at (List.length fields);
      k record
  | Constructor (ok, v) ->
      let v = value v in
      allocate state at 1;
      k (ResultValue (ok, v))
  | Projection (v, index) -> (
      match value v with
      | Tuple xs when index < List.length xs -> k (List.nth xs index)
      | (Record (_, fields) | OpaqueRecord (_, fields)) when index < List.length fields ->
          k (snd (List.nth fields index))
      | _ -> fail at "invalid product projection")
  | Resume (binder, argument) -> (
      match lookup env at binder with
      | Continuation continuation ->
          if continuation.consumed then fail at "ContinuationAlreadyResumed";
          continuation.consumed <- true;
          continuation.invoke (value argument) (List.mem c.source state.tail_resumes) k
      | _ -> fail at "invalid affine continuation")
  | Perform (_, External_file operation, args) -> (
      let args = values args in
      let outcome = file_operation state at operation args in
      let recoverable = Operator.recoverable operation in
      match (outcome, recoverable) with
      | Ok v, false -> k v
      | Error (), false -> fail at "IoError"
      | Ok v, true ->
          allocate state at 1;
          k (ResultValue (true, v))
      | Error (), true ->
          allocate state at 7;
          let error = Text "IoError" in
          allocate state at 1;
          k (ResultValue (false, error)))
  | Perform (instance, Scoped { ordinal; request; protocol }, args) -> (
      let args = values args in
      let identity =
        match lookup env at instance with
        | Instance id -> id
        | _ -> fail at "invalid effect instance"
      in
      let handler =
        match List.find_opt (fun h -> h.instance = identity) state.handlers with
        | Some h -> h
        | None -> fail at "UnhandledEffect"
      in
      let suspended = state.handlers in
      state.handlers <- handler.outer;
      let name, handler_request, handler_response = List.nth handler.operations ordinal in
      let _, argument, clause = List.find (fun (op, _, _) -> op = name) handler.clauses in
      let payload = match args with [] -> Unit | [ v ] -> v | _ -> assert false in
      validate_local env at request payload;
      let clause_env =
        match argument with None -> handler.env | Some b -> bind handler.env b payload
      in
      let run_clause finish =
        validate_local handler.env at handler_request payload;
        compute state clause_env handler.old clause finish
      in
      match (protocol, handler_response) with
      | Once _, Once handler_response -> (
          match Cbpv.tail_response clause with
          | Some response ->
              validate_local handler.env at handler_request payload;
              compute state clause_env handler.old response (fun value ->
                  validate_local handler.env at handler_response value;
                  validate_local env at c.typ value;
                  state.handlers <- suspended;
                  k value)
          | None ->
              let binder, body =
                match clause.operation with
                | ResumeScope (binder, body) -> (binder, body)
                | _ -> fail at "missing affine continuation scope"
              in
              let finish = handler.finish in
              let captured_cleanups = state.cleanups in
              let resumed = ref false in
              let continuation =
                Continuation
                  {
                    consumed = false;
                    invoke =
                      (fun response tail after ->
                        resumed := true;
                        validate_local handler.env at handler_response response;
                        validate_local env at c.typ response;
                        if tail then (
                          unwind state captured_cleanups;
                          state.handlers <- suspended;
                          handler.finish <- finish;
                          k response)
                        else
                          let clause_handlers = state.handlers in
                          let rec prefix = function
                            | xs when xs == captured_cleanups -> []
                            | cleanup :: rest -> cleanup :: prefix rest
                            | [] -> fail at "invalid continuation cleanup boundary"
                          in
                          let clause_cleanups = state.cleanups in
                          let parked =
                            { instance = handler.instance; owned = prefix clause_cleanups }
                          in
                          state.parked <- parked :: state.parked;
                          state.cleanups <- captured_cleanups;
                          handler.finish <-
                            (fun result ->
                              state.parked <- List.filter (fun p -> p != parked) state.parked;
                              state.handlers <- clause_handlers;
                              state.cleanups <- clause_cleanups;
                              handler.finish <- finish;
                              after result);
                          state.handlers <- suspended;
                          k response);
                  }
              in
              validate_local handler.env at handler_request payload;
              compute state (bind clause_env binder continuation) handler.old body (fun result ->
                  if not !resumed then abandon_parked state suspended handler.instance;
                  unwind state handler.cleanups;
                  state.handlers <- handler.outer;
                  handler.finish <- finish;
                  finish result))
      | Abort, Abort ->
          abandon_parked state suspended handler.instance;
          unwind state handler.cleanups;
          run_clause handler.finish
      | _ -> fail at "effect resumption protocol mismatch")
  | Unary (op, x) -> (
      let value = value x in
      let one = function
        | Num (s, n) when op = `Minus -> checked at s (Z.neg n)
        | Bool b when op = `Not -> Bool (not b)
        | _ -> fail at "invalid unary operation"
      in
      match value with
      | Vector xs ->
          allocate state at (Array.length xs);
          k (Vector (Array.map one xs))
      | Matrix (shape, xs) ->
          allocate state at (Array.length xs);
          k (Matrix (shape, Array.map one xs))
      | _ -> k (one value))
  | Binary (op, a, b) ->
      let a = value a and b = value b in
      k
        (match op with
        | `Equal -> Bool (equal a b)
        | `NotEqual -> Bool (not (equal a b))
        | `Iff -> Bool (boolean at a = boolean at b)
        | #Operator.numeric as op -> lift state at (op :> Operator.lifted) a b)
  | Index (x, i) -> (
      let x = value x and i = value i in
      match (x, i) with
      | Matrix (shape, xs), Tuple indices when List.length shape = List.length indices ->
          let offset =
            List.fold_left2
              (fun offset dimension index ->
                let index = number at index in
                if Z.sign index < 0 || Z.geq index (Z.of_int dimension) then fail at "BoundsError";
                (offset * dimension) + Z.to_int index)
              0 shape indices
          in
          k xs.(offset)
      | Matrix ([], xs), Unit -> k xs.(0)
      | _ -> (
          let xs = vector at x in
          let get i =
            let n = number at i in
            if Z.sign n < 0 || Z.geq n (Z.of_int (Array.length xs)) then fail at "BoundsError";
            xs.(Z.to_int n)
          in
          match i with
          | Vector indices | Matrix (_, indices) ->
              let shape, _ = array_parts at i in
              allocate state at (Array.length indices);
              k (array_value shape (Array.map get indices))
          | _ -> k (get i)))
  | Rank (ranks, callback, arguments) ->
      let parameters, result =
        match callback.typ with Function (ps, r, _) -> (ps, r) | _ -> assert false
      in
      rank_apply state env at ranks parameters result (value callback) (values arguments) k
  | Primitive (`Apply, callback :: arguments) ->
      let fn = value callback and arguments = values arguments in
      let parameters, result =
        match callback.typ with Function (ps, r, _) -> (ps, r) | _ -> assert false
      in
      List.iter2 (validate_local env at) parameters arguments;
      apply state at fn arguments (fun v ->
          validate_local env at result v;
          k v)
  | Primitive ((`RankValue | `RankCallback), [ callback ]) -> k (value callback)
  | Primitive (name, args) -> primitive state env at c.typ name (values args) k
  | Call (name, instances, types, args) ->
      let args = values args in
      List.iter2 (validate_local env at) types args;
      invoke
        ~instances:(List.map (lookup env at) instances)
        state at
        (Core.function_by_id state.program name)
        args
        (fun v ->
          validate_local env at c.typ v;
          k v)

and compute_tail ?tail state env old (c : Cbpv.computation) k =
  let tail = Option.value tail ~default:(tail_context k) in
  let finish value = finish_tail state tail value in
  more c.span (fun () ->
      match c.operation with
      | Bind
          ( id,
            producer,
            {
              operation =
                Bind
                  ( piece,
                    { operation = Execute (Vector values); _ },
                    { operation = Execute (Primitive (`Concat, [ left; right ])); _ } );
              _;
            } )
        when (match (left.form, right.form) with
             | Temporary a, Temporary b -> a = id && b = piece
             | _ -> false)
             && List.for_all
                  (fun (v : Cbpv.value) ->
                    match v.form with
                    | Temporary n -> n <> id && IntMap.mem n env
                    | Thunk _ -> false
                    | _ -> true)
                  values ->
          let part = Array.of_list (List.map (eval_value env c.span) values) in
          tail.tail_builds <-
            (c.span, DeferredConcatBuild (part, true), tail.tail_checks) :: tail.tail_builds;
          tail.tail_checks <- [];
          compute_tail ~tail state env old producer finish
      | Bind (id, producer, { operation = Execute (Primitive (`Concat, [ left; right ])); _ })
        when match (left.form, right.form) with
             | Temporary a, Temporary b -> a = id <> (b = id)
             | Temporary n, _ | _, Temporary n -> n = id
             | _ -> false ->
          let suffix, part =
            match (left.form, right.form) with
            | _, Temporary n when n = id -> (false, left)
            | Temporary n, _ when n = id -> (true, right)
            | _ -> assert false
          in
          (* The other operand must already be a value at the call boundary. *)
          let part = vector c.span (eval_value env c.span part) in
          tail.tail_builds <-
            (c.span, ConcatBuild (part, suffix), tail.tail_checks) :: tail.tail_builds;
          tail.tail_checks <- [];
          compute_tail ~tail state env old producer finish
      | Bind (id, producer, { operation = Return { form = Temporary n; _ }; _ }) when id = n ->
          compute_tail ~tail state env old producer finish
      | Bind (id, producer, body) -> (
          match tail_constructors state env id body with
          | Some constructors when constructors <> [] ->
              let rec stages = function
                | [] -> []
                | [ (at, c) ] -> [ (at, c, tail.tail_checks) ]
                | (at, c) :: rest -> (at, c, []) :: stages rest
              in
              tail.tail_builds <- stages constructors @ tail.tail_builds;
              tail.tail_checks <- [];
              compute_tail ~tail state env old producer finish
          | _ ->
              compute state env old producer (fun value ->
                  compute_tail ~tail state (IntMap.add id (ref value) env) old body finish))
      | Case (_, condition, yes, no) ->
          compute_tail ~tail state env old
            (if boolean c.span (eval_value env c.span condition) then yes else no)
            finish
      | MatchResult (x, yes_b, yes, no_b, no) -> (
          match eval_value env c.span x with
          | ResultValue (true, v) -> compute_tail ~tail state (bind env yes_b v) old yes finish
          | ResultValue (false, v) -> compute_tail ~tail state (bind env no_b v) old no finish
          | _ -> fail c.span "match requires a Result")
      | MatchSum (x, arms) -> (
          match eval_value env c.span x with
          | VariantValue (_, name, payload) | OpaqueVariantValue (_, name, payload) ->
              let _, binder, body = List.find (fun (n, _, _) -> n = name) arms in
              let env =
                match (binder, payload) with
                | Some b, Some v -> bind env b v
                | None, None -> env
                | _ -> fail c.span "invalid sum pattern"
              in
              compute_tail ~tail state env old body finish
          | _ -> fail c.span "match requires a sum")
      | Execute (Call (symbol, instances, types, args)) ->
          add_tail_check tail env c.span c.typ;
          let args = List.map (eval_value env c.span) args in
          List.iter2 (validate_local env c.span) types args;
          invoke ~tail
            ~instances:(List.map (lookup env c.span) instances)
            state c.span
            (Core.function_by_id state.program symbol)
            args finish
      | Execute (Primitive (`Apply, callback :: args)) ->
          add_tail_check tail env c.span c.typ;
          apply ~tail state c.span (eval_value env c.span callback)
            (List.map (eval_value env c.span) args)
            finish
      | Block body ->
          add_tail_check tail env c.span c.typ;
          block ~tail state env old c.span body finish (fun () -> finish Unit)
      | _ -> compute state env old c finish)

and apply ?tail state at fn args k =
  match fn with
  | Closure (params, body, env) when List.length params = List.length args ->
      List.iter2 (fun (b : binding) v -> validate_local env at b.typ v) params args;
      let env = List.fold_left2 bind env params args in
      compute_tail ?tail state env (snapshot env) body k
  | _ -> fail at "invalid function application"

and rank_apply state env at ranks parameters result_type callback arguments k =
  let product dimensions =
    count at (List.fold_left (fun n d -> Z.mul n (Z.of_int d)) Z.one dimensions)
  in
  let split rank shape =
    if rank > List.length shape then fail at "ShapeMismatch";
    ( List.filteri (fun i _ -> i < List.length shape - rank) shape,
      List.filteri (fun i _ -> i >= List.length shape - rank) shape )
  in
  let dimensions ds =
    List.map
      (function
        | Known n -> count at n
        | Symbol (uid, _) -> count at (number at !(IntMap.find uid env))
        | Dynamic _ -> fail at "rank callback result shape is not uniform")
      ds
  in
  let inputs =
    List.map2
      (fun (rank, parameter) argument ->
        let shape =
          match argument with Vector _ | Matrix _ -> fst (array_parts at argument) | _ -> []
        in
        let frame, cell = split rank shape in
        (match (rank, parameter) with
        | 0, _ -> ()
        | _, Array (_, ds) ->
            List.iter2
              (fun d actual ->
                match d with
                | Dynamic _ -> ()
                | _ -> if [ actual ] <> dimensions [ d ] then fail at "ShapeMismatch")
              ds cell
        | _ -> ());
        (argument, rank, frame, cell))
      (List.combine ranks parameters) arguments
  in
  let frame =
    List.fold_left
      (fun frame (_, _, next, _) ->
        if next = [] then frame
        else if frame = [] then next
        else if frame = next then frame
        else fail at "ShapeMismatch")
      [] inputs
  in
  let frames = product frame in
  let scalar, cell_shape =
    match result_type with
    | Scalar _ -> (true, [])
    | Array (_, ds) -> (false, dimensions ds)
    | _ -> (true, [])
  in
  let output_shape = frame @ cell_shape in
  let direct = frame = [] && scalar in
  let output_size = if direct then 0 else product output_shape in
  if not direct then allocate state at output_size;
  let output = Array.make output_size Unit in
  let cell_arguments index =
    List.map
      (fun (argument, rank, own_frame, cell) ->
        let index = if own_frame = [] then 0 else index in
        match argument with
        | Vector _ | Matrix _ ->
            let _, elements = array_parts at argument in
            if rank = 0 then elements.(index)
            else
              let size = product cell in
              array_value cell (Array.sub elements (index * size) size)
        | _ -> argument)
      inputs
  in
  let rec loop index =
    more at (fun () ->
        if index = frames then k (array_value output_shape output)
        else
          apply state at callback (cell_arguments index) (fun result ->
              validate_local env at result_type result;
              if direct then k result
              else (
                (if scalar then output.(index) <- result
                 else
                   let shape, elements = array_parts at result in
                   if shape <> cell_shape then fail at "ShapeMismatch";
                   Array.blit elements 0 output
                     (index * Array.length elements)
                     (Array.length elements));
                loop (index + 1))))
  in
  loop 0

and primitive state env at typ name args k =
  let array_result xs =
    allocate state at (Array.length xs);
    k (Vector xs)
  in
  let reduction op seed xs right =
    let acc = ref seed in
    if right then
      for i = Array.length xs - 1 downto 0 do
        acc := scalar_binary at op xs.(i) !acc
      done
    else Array.iter (fun x -> acc := scalar_binary at op !acc x) xs;
    !acc
  in
  (* A callback applied once per element of a result of known size. *)
  let collect callback size argument finish =
    allocate state at size;
    let output = Array.make size Unit in
    let rec loop i =
      more at (fun () ->
          if i = size then k (finish output)
          else
            apply state at callback
              [ argument i ]
              (fun value ->
                validate_local env at (Option.get (Core.array_element typ)) value;
                output.(i) <- value;
                loop (i + 1)))
    in
    loop 0
  in
  match (name, args) with
  | `RankOf, [ x ] ->
      let shape, _ = array_parts at x in
      k (Num (Syntax.Nat, Z.of_int (List.length shape)))
  | `Update, [ x; index; value ] ->
      validate_local env at (Option.get (Core.array_element typ)) value;
      let shape, elements = array_parts at x in
      let offset = index_offset at shape index in
      allocate state at (Array.length elements);
      let output = Array.copy elements in
      output.(offset) <- value;
      k (array_value shape output)
  | `Scatter, [ original; coordinates; replacements ] ->
      let shape, xs = array_parts at original in
      let index_shape, indices = array_parts at coordinates in
      let value_shape, values = array_parts at replacements in
      Array.iter (validate_local env at (Option.get (Core.array_element typ))) values;
      if index_shape <> value_shape then fail at "ShapeMismatch";
      let seen = Hashtbl.create (Array.length indices) in
      let offsets = Array.map (index_offset at shape) indices in
      Array.iter
        (fun n ->
          if Hashtbl.mem seen n then fail at "DomainError: duplicate scatter index";
          Hashtbl.add seen n ())
        offsets;
      allocate state at (Array.length xs);
      let output = Array.copy xs in
      Array.iteri (fun i offset -> output.(offset) <- values.(i)) offsets;
      k (array_value shape output)
  | `Select, [ mask; yes; no ] -> (
      let shape =
        List.fold_left
          (fun shape value ->
            match value with
            | Vector _ | Matrix _ -> (
                let ds, _ = array_parts at value in
                match shape with
                | None -> Some ds
                | Some before when before = ds -> shape
                | Some _ -> fail at "ShapeMismatch")
            | _ -> shape)
          None [ mask; yes; no ]
      in
      let get value i = match value with Vector xs | Matrix (_, xs) -> xs.(i) | _ -> value in
      match shape with
      | None -> k (if boolean at mask then yes else no)
      | Some shape ->
          let _, elements =
            List.find_map
              (function (Vector _ | Matrix _) as x -> Some (array_parts at x) | _ -> None)
              [ mask; yes; no ]
            |> Option.get
          in
          allocate state at (Array.length elements);
          k
            (array_value shape
               (Array.init (Array.length elements) (fun i ->
                    if boolean at (get mask i) then get yes i else get no i))))
  | `Tabulate, [ Vector dimensions; callback ] ->
      let shape = Array.to_list (Array.map (fun n -> count at (number at n)) dimensions) in
      let size = count at (List.fold_left (fun n d -> Z.mul n (Z.of_int d)) Z.one shape) in
      let coordinate linear =
        let remaining = ref linear in
        let coordinates =
          List.rev
            (List.map
               (fun dimension ->
                 let n = !remaining mod dimension in
                 remaining := !remaining / dimension;
                 Num (Syntax.Nat, Z.of_int n))
               (List.rev shape))
        in
        match coordinates with
        | [] -> Unit
        | [ n ] -> n
        | xs ->
            allocate state at (List.length xs);
            Tuple xs
      in
      collect callback size coordinate (fun output -> array_value shape output)
  | `TryAppend, [ owned; Vector values ] ->
      let b = buffer at owned in
      if Array.length values > Array.length b.data - b.used then k (Bool false)
      else (
        Array.blit values 0 b.data b.used (Array.length values);
        b.used <- b.used + Array.length values;
        k (Bool true))
  | `BufferReserve, [ owned; amount ] ->
      let b = buffer at owned in
      let capacity = count at (number at amount) in
      if capacity > Array.length b.data then (
        allocate state at capacity;
        let data = Array.make capacity Unit in
        Array.blit b.data 0 data 0 b.used;
        b.data <- data);
      k Unit
  | `BufferTruncate, [ owned; amount ] ->
      let b = buffer at owned in
      let length = number at amount in
      if Z.sign length < 0 || Z.gt length (Z.of_int b.used) then fail at "BoundsError";
      let length = Z.to_int length in
      b.used <- length;
      k Unit
  | `BufferLength, [ owned ] -> k (Num (Syntax.Nat, Z.of_int (buffer at owned).used))
  | `BufferCapacity, [ owned ] ->
      k (Num (Syntax.Nat, Z.of_int (Array.length (buffer at owned).data)))
  | `BufferValues, [ owned ] ->
      let b = buffer at owned in
      array_result (Array.sub b.data 0 b.used)
  | `Transpose, [ value ] ->
      let shape, _ = array_parts at value in
      let order = List.rev (List.init (List.length shape) Fun.id) in
      permute_array state at value order k
  | `PermuteAxes, [ Vector axes; value ] ->
      let order = Array.to_list (Array.map (fun axis -> count at (number at axis)) axes) in
      permute_array state at value order k
  | `Reshape, [ Vector dimensions; value ] ->
      let xs = vector at value in
      let shape = Array.to_list (Array.map (fun n -> count at (number at n)) dimensions) in
      let size =
        List.fold_left (fun product dimension -> Z.mul product (Z.of_int dimension)) Z.one shape
      in
      if not (Z.equal size (Z.of_int (Array.length xs))) then fail at "ShapeMismatch";
      allocate state at (Array.length xs);
      k (array_value shape (Array.copy xs))
  | `Shape, [ value ] ->
      let shape, _ = array_parts at value in
      array_result (Array.of_list (List.map (fun n -> Num (Syntax.Nat, Z.of_int n)) shape))
  | `Fill, [ Slice view; value ] ->
      if not view.active then fail at "expired borrowed permission";
      for i = view.lo to view.hi - 1 do
        view.storage.(i) <- value
      done;
      k Unit
  | (`ViewAt | `ViewWrite), Slice view :: index :: rest ->
      if not view.active then fail at "expired borrowed permission";
      let n = number at index in
      if Z.sign n < 0 || Z.geq n (Z.of_int (view.hi - view.lo)) then fail at "BoundsError";
      let index = view.lo + Z.to_int n in
      if name = `ViewAt then k view.storage.(index)
      else (
        view.storage.(index) <- List.hd rest;
        k Unit)
  | `Values, [ Slice view ] ->
      if not view.active then fail at "expired borrowed permission";
      array_result (Array.sub view.storage view.lo (view.hi - view.lo))
  | `ViewLength, [ Slice view ] ->
      if not view.active then fail at "expired borrowed permission";
      k (Num (Syntax.Nat, Z.of_int (view.hi - view.lo)))
  | `Independent, [ Slice a; Slice b ] ->
      k (Bool (a.active && b.active && a.resource = b.resource && (a.hi <= b.lo || b.hi <= a.lo)))
  | `Apply, f :: args -> apply state at f args k
  | (#Operator.pointwise_builtin as name), [ a; b ] ->
      k (lift state at (name :> Operator.lifted) a b)
  | `Size, [ value ] ->
      let _, xs = array_parts at value in
      k (Num (Syntax.Nat, Z.of_int (Array.length xs)))
  | `Iota, [ Num (_, n) ] ->
      let n = count at n in
      allocate state at n;
      k (Vector (Array.init n (fun i -> Num (Syntax.Nat, Z.of_int i))))
  | `ToInteger, [ x ] -> (
      let convert = function
        | Num (_, n) -> Num (Syntax.Integer, n)
        | Bool b -> Num (Syntax.Integer, if b then Z.one else Z.zero)
        | _ -> fail at "conversion domain"
      in
      match x with
      | Vector xs -> array_result (Array.map convert xs)
      | Matrix (shape, xs) ->
          allocate state at (Array.length xs);
          k (Matrix (shape, Array.map convert xs))
      | _ -> k (convert x))
  | `BoolNot, [ x ] -> (
      match x with
      | Matrix (shape, xs) ->
          allocate state at (Array.length xs);
          k (Matrix (shape, Array.map (fun x -> Bool (not (boolean at x))) xs))
      | Vector xs -> array_result (Array.map (fun x -> Bool (not (boolean at x))) xs)
      | _ -> k (Bool (not (boolean at x))))
  | (`Sum | `Product), [ Vector xs ] ->
      let s = Option.get (element typ) in
      k
        (reduction
           (if name = `Sum then `Plus else `Times)
           (Num (s, if name = `Sum then Z.zero else Z.one))
           xs true)
  | (`All | `Any), [ Vector xs ] ->
      k (Bool (if name = `All then Array.for_all (boolean at) xs else Array.exists (boolean at) xs))
  | (`Minimum | `Maximum), [ Vector xs ] ->
      if Array.length xs = 0 then fail at "DomainError: empty extremum";
      k (Array.fold_left (scalar_binary at (if name = `Minimum then `Min else `Max)) xs.(0) xs)
  | `Reverse, [ Vector xs ] ->
      array_result (Array.init (Array.length xs) (fun i -> xs.(Array.length xs - 1 - i)))
  | (`Grade | `Sort), [ Vector xs ] ->
      allocate state at (Array.length xs);
      let pairs = Array.mapi (fun i x -> (i, x)) xs in
      Array.stable_sort (fun (_, a) (_, b) -> Z.compare (number at a) (number at b)) pairs;
      k
        (Vector
           (Array.map
              (fun (i, x) -> if name = `Grade then Num (Syntax.Nat, Z.of_int i) else x)
              pairs))
  | (`AncestorAt | `Ancestor), [ Vector parent; Num (_, start); Num (_, last) ] ->
      let length = Z.of_int (Array.length parent) in
      let valid index = Z.sign index >= 0 && Z.lt index length in
      let rec validate i =
        more at (fun () ->
            if i = Array.length parent then
              traverse start (if name = `Ancestor then length else last)
            else if valid (number at parent.(i)) then validate (i + 1)
            else fail at "BoundsError")
      and traverse current remaining =
        more at (fun () ->
            if name = `Ancestor && Z.equal current last then k (Bool true)
            else if Z.equal remaining Z.zero then
              k (if name = `Ancestor then Bool false else Num (Syntax.Nat, current))
            else traverse (number at parent.(Z.to_int current)) (Z.pred remaining))
      in
      if (not (valid start)) || Z.sign last < 0 || (name = `Ancestor && not (valid last)) then
        fail at "BoundsError";
      validate 0
  | `Sorted, [ Vector xs ] ->
      let good = ref true in
      for i = 1 to Array.length xs - 1 do
        if Z.gt (number at xs.(i - 1)) (number at xs.(i)) then good := false
      done;
      k (Bool !good)
  | `Compress, [ Vector mask; Vector xs ] ->
      if Array.length mask <> Array.length xs then fail at "ShapeMismatch";
      let selected = ref [] in
      Array.iteri (fun i m -> if boolean at m then selected := xs.(i) :: !selected) mask;
      array_result (Array.of_list (List.rev !selected))
  | (`Take | `Drop), [ Num (_, n); Vector xs ] ->
      if Z.sign n < 0 || Z.gt n (Z.of_int (Array.length xs)) then fail at "BoundsError";
      let n = Z.to_int n in
      array_result (if name = `Take then Array.sub xs 0 n else Array.sub xs n (Array.length xs - n))
  | `Concat, [ Vector xs; Vector ys ] ->
      if Array.length xs > state.limits.elements - Array.length ys then
        fail at "ResourceExhausted: concat size";
      allocate state at (Array.length xs + Array.length ys);
      k (Vector (Array.append xs ys))
  | `Map, [ fn; Vector xs ] ->
      collect fn (Array.length xs) (fun i -> xs.(i)) (fun output -> Vector output)
  | (`Foldl | `Foldr | `Scanl), [ fn; seed; Vector xs ] ->
      let n = Array.length xs in
      if name = `Scanl then allocate state at (n + 1);
      let output = if name = `Scanl then Array.make (n + 1) seed else [||] in
      let rec loop i acc =
        more at (fun () ->
            if i = n then k (if name = `Scanl then Vector output else acc)
            else
              let args = if name = `Foldr then [ xs.(n - 1 - i); acc ] else [ acc; xs.(i) ] in
              apply state at fn args (fun value ->
                  validate_local env at
                    (if name = `Scanl then Option.get (Core.array_element typ) else typ)
                    value;
                  if name = `Scanl then output.(i + 1) <- value;
                  loop (i + 1) value))
      in
      loop 0 seed
  | `Sums, [ Vector xs ] ->
      allocate state at (Array.length xs);
      let s = Option.get (element typ) in
      k
        (Vector
           (Array.init (Array.length xs) (fun i ->
                reduction `Plus (Num (s, Z.zero)) (Array.sub xs 0 (i + 1)) true)))
  | _ -> fail at ("unsupported runtime primitive " ^ Operator.name name)

and permute_array state at value order k =
  let shape, elements = array_parts at value in
  let rank = List.length shape in
  if List.sort compare order <> List.init rank Fun.id then fail at "ShapeMismatch";
  let source_shape = Array.of_list shape in
  let output_shape = List.map (List.nth shape) order in
  let axes = Array.of_list order and dimensions = Array.of_list output_shape in
  allocate state at (Array.length elements);
  let output =
    Array.init (Array.length elements) (fun index ->
        let remaining = ref index and coordinates = Array.make rank 0 in
        for axis = rank - 1 downto 0 do
          coordinates.(axes.(axis)) <- !remaining mod dimensions.(axis);
          remaining := !remaining / dimensions.(axis)
        done;
        let offset = ref 0 in
        for axis = 0 to rank - 1 do
          offset := (!offset * source_shape.(axis)) + coordinates.(axis)
        done;
        elements.(!offset))
  in
  k (array_value output_shape output)

and block ?tail state env old at stmts k finish =
  let rec executable (xs : Cbpv.statement list) =
    match xs with
    | { operation = Have _ | HaveBlock _; _ } :: rest -> executable rest
    | statements -> statements
  in
  let stmts = executable stmts in
  more
    (match stmts with [] -> at | statement :: _ -> statement.span)
    (fun () ->
      match stmts with
      | [] -> finish ()
      | statement :: rest -> (
          let next env = block ?tail state env old statement.span rest k finish in
          match statement.operation with
          | Bind (b, x) ->
              compute state env old x (fun v ->
                  validate_local env statement.span b.typ v;
                  next (bind env b v))
          | Unpack (witness, b, x) ->
              compute state env old x (fun v ->
                  let xs = vector statement.span v in
                  next (bind (bind env witness (Num (Syntax.Nat, Z.of_int (Array.length xs)))) b v))
          | Set (b, x) ->
              compute state env old x (fun v ->
                  let cell = IntMap.find b.uid env in
                  validate_local env statement.span b.typ v;
                  (match (!cell, v) with
                  | Vector before, Vector after when Array.length before <> Array.length after ->
                      fail statement.span "ShapeMismatch"
                  | _ -> ());
                  cell := v;
                  next env)
          | Return x -> compute_tail ?tail state env old x k
          | Assert x ->
              compute state env old x (fun v ->
                  if not (boolean statement.span v) then fail statement.span "AssertionFailed";
                  next env)
          | Have _ | HaveBlock _ -> next env
          | Eval x -> compute state env old x (fun _ -> next env)
          | Branch (c, a, b) ->
              compute state env old c (fun c ->
                  block ?tail state env old statement.span
                    (if boolean statement.span c then a else b)
                    k
                    (fun () -> next env))
          | Loop (c, _, _, body) ->
              let rec loop () =
                more c.span (fun () ->
                    compute state env old c (fun c ->
                        if boolean statement.span c then
                          block state env old statement.span body k loop
                        else next env))
              in
              loop ()
          | Region (_, body) -> block ?tail state env old statement.span body k (fun () -> next env)
          | BufferScope (b, capacity, body) ->
              compute state env old capacity (fun capacity ->
                  let capacity = count statement.span (number statement.span capacity) in
                  allocate state statement.span capacity;
                  let owned =
                    { data = Array.make capacity Unit; used = 0; active = true; borrowed = false }
                  in
                  let release () = owned.active <- false in
                  let outer = state.cleanups in
                  state.cleanups <- { action = release; live = true } :: outer;
                  let tail = Option.value tail ~default:(tail_context k) in
                  if tail.tail_cleanup = None then tail.tail_cleanup <- Some outer;
                  block ~tail state (bind env b (Buffer owned)) old statement.span body
                    (fun value -> finish_tail state tail value)
                    (fun () ->
                      unwind state outer;
                      next env))
          | BufferView (parent, view, body) ->
              let owned = buffer statement.span (lookup env statement.span parent) in
              let borrowed =
                {
                  storage = owned.data;
                  lo = 0;
                  hi = owned.used;
                  resource = parent.uid;
                  active = true;
                }
              in
              let restore () =
                borrowed.active <- false;
                owned.borrowed <- false
              in
              let outer = state.cleanups in
              state.cleanups <- { action = restore; live = true } :: outer;
              owned.borrowed <- true;
              let tail = Option.value tail ~default:(tail_context k) in
              if tail.tail_cleanup = None then tail.tail_cleanup <- Some outer;
              block ~tail state (bind env view (Slice borrowed)) old statement.span body
                (fun value -> finish_tail state tail value)
                (fun () ->
                  unwind state outer;
                  next env)
          | Borrow (parent, cut, left, right, body) ->
              compute state env old cut (fun cut ->
                  let boundary = number statement.span cut in
                  let check length =
                    if Z.sign boundary < 0 || Z.gt boundary (Z.of_int length) then
                      fail statement.span "BoundsError"
                  in
                  let storage, lo, hi, resource, publish, suspend =
                    match lookup env statement.span parent with
                    | Slice view when view.active ->
                        ( view.storage,
                          view.lo,
                          view.hi,
                          view.resource,
                          (fun () -> view.active <- true),
                          fun () -> view.active <- false )
                    | Buffer owned when owned.active && not owned.borrowed ->
                        ( owned.data,
                          0,
                          owned.used,
                          parent.uid,
                          (fun () -> owned.borrowed <- false),
                          fun () -> owned.borrowed <- true )
                    | Vector xs ->
                        check (Array.length xs);
                        allocate state statement.span (Array.length xs);
                        let storage = Array.copy xs in
                        ( storage,
                          0,
                          Array.length xs,
                          parent.uid,
                          (fun () -> IntMap.find parent.uid env := Vector storage),
                          fun () -> () )
                    | _ -> fail statement.span "expired borrowed permission"
                  in
                  check (hi - lo);
                  let n = Z.to_int boundary in
                  let a = { storage; lo; hi = lo + n; resource; active = true } in
                  let b = { storage; lo = lo + n; hi; resource; active = true } in
                  let child_env = bind (bind env left (Slice a)) right (Slice b) in
                  let restore () =
                    a.active <- false;
                    b.active <- false;
                    publish ()
                  in
                  let outer = state.cleanups in
                  state.cleanups <- { action = restore; live = true } :: outer;
                  suspend ();
                  let tail = Option.value tail ~default:(tail_context k) in
                  if tail.tail_cleanup = None then tail.tail_cleanup <- Some outer;
                  block ~tail state child_env old statement.span body
                    (fun value -> finish_tail state tail value)
                    (fun () ->
                      unwind state outer;
                      next env))))

and invoke ?tail ?(instances = []) ?(external_entry = false) state at (fn : Core.function_decl) args
    k =
  more at (fun () ->
      if List.length args <> List.length fn.parameters then fail at "entry argument count mismatch";
      if List.length instances <> List.length fn.instances then
        fail at "entry requires effect instances";
      let borrowed =
        List.filter_map
          (fun ((parameter : binding), value) ->
            match parameter.typ with Slice _ | Buffer _ -> Some value | _ -> None)
          (List.combine fn.parameters args)
      in
      let overlap a b =
        match (a, b) with
        | Buffer x, Buffer y -> x == y
        | Slice x, Slice y -> x == y || (x.storage == y.storage && x.lo < y.hi && y.lo < x.hi)
        | Buffer x, Slice y | Slice y, Buffer x -> x.data == y.storage
        | _ -> false
      in
      let rec separate = function
        | [] -> ()
        | x :: rest ->
            if List.exists (overlap x) rest then
              fail at "BorrowConflict: overlapping call arguments";
            separate rest
      in
      separate borrowed;
      let dims = ref [] in
      let rec discover typ v =
        match (typ, v) with
        | Array (_, ds), _ ->
            let shape, _ = array_parts at v in
            if List.length ds <> List.length shape then fail at "ShapeMismatch";
            List.iter2
              (fun d actual ->
                match d with
                | Symbol (id, _) -> (
                    let n = Z.of_int actual in
                    match List.assoc_opt id !dims with
                    | Some previous when previous <> n -> fail at "ShapeMismatch"
                    | _ -> dims := (id, n) :: !dims)
                | _ -> ())
              ds shape
        | Product ts, Tuple vs -> List.iter2 discover ts vs
        | Core.Record (_, _, _, fields), (Record (_, values) | OpaqueRecord (_, values)) ->
            List.iter2 (fun (_, t) (_, v) -> discover t v) fields values
        | Result (a, b), ResultValue (ok, v) -> discover (if ok then a else b) v
        | ( Sum (_, _, variants),
            (VariantValue (_, name, payload) | OpaqueVariantValue (_, name, payload)) ) -> (
            match (List.assoc name variants, payload) with
            | Some t, Some v -> discover t v
            | _ -> ())
        | _ -> ()
      in
      List.iter2 (fun (p : binding) v -> discover p.typ v) fn.parameters args;
      List.iter2 (fun (p : binding) v -> validate at !dims p.typ v) fn.parameters args;
      let env = List.fold_left2 bind IntMap.empty fn.parameters args in
      let env = List.fold_left2 bind env fn.instances instances in
      let env =
        List.fold_left
          (fun env (b : binding) -> bind env b (Num (Syntax.Nat, List.assoc b.uid !dims)))
          env fn.dimensions
      in
      let old = snapshot env in
      let rec preconditions = function
        | [] ->
            let tail = Option.value tail ~default:(tail_context k) in
            let result_type =
              match fn.witness with
              | None -> fn.result.typ
              | Some witness ->
                  map_dimensions
                    (function Symbol (uid, _) when uid = witness.uid -> Dynamic uid | d -> d)
                    fn.result.typ
            in
            add_tail_check tail env fn.source.span result_type;
            let finish value = finish_tail state tail value in
            block ~tail state env old fn.source.span (Cbpv.body state.normalized fn.symbol) finish
              (fun () -> finish Unit)
        | condition :: rest ->
            eval state env old condition (fun v ->
                if not (boolean at v) then fail at "PreconditionFailed";
                preconditions rest)
      in
      preconditions (if external_entry then fn.requires else []))

let drive state step =
  let rec loop = function
    | Done value -> value
    | More (at, next) ->
        if state.steps >= state.limits.steps then
          fail at
            (Printf.sprintf "ResourceExhausted: step budget (limit %d)%s" state.limits.steps
               (Core.function_at state.program at));
        state.steps <- state.steps + 1;
        loop (next ())
  in
  loop step

let run ?(limits = default_limits) admitted ~entry arguments =
  if List.mem entry (Core.syntax (Prove.Admission.closed admitted)).models then
    Diagnostic.error Diagnostic.nowhere "model function cannot be an entry";
  let state =
    {
      program = Prove.Admission.closed admitted;
      normalized = Cbpv.normalize (Prove.Admission.checked admitted);
      tail_resumes =
        (let program = Prove.Admission.checked admitted in
         let normalized = Cbpv.normalize program in
         Cbpv.tail_resumptions
           (List.concat_map
              (fun (fn : Core.function_decl) -> Cbpv.block_roots (Cbpv.body normalized fn.symbol))
              (Core.functions program)));
      limits;
      steps = 0;
      allocated = 0;
      handlers = [];
      next_instance = 0;
      parked = [];
      cleanups = [];
    }
  in
  try
    Ok
      (Fun.protect
         ~finally:(fun () -> unwind state [])
         (fun () ->
           let fn =
             match
               List.find_opt (fun f -> f.source.name = entry) (Core.functions state.program)
             with
             | Some fn -> fn
             | None -> fail Diagnostic.nowhere ("unknown entry " ^ entry)
           in
           drive state
             (invoke ~external_entry:true state fn.source.span fn arguments (fun value ->
                  Done value))))
  with
  | Failure failure -> Error failure
  | Out_of_memory ->
      Error { at = Diagnostic.nowhere; message = "ResourceExhausted: host allocation" }
