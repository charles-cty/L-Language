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
  | Text of string
  | Closure of binding list * Cbpv.computation * environment
  | Slice of slice
  | Buffer of buffer
  | Instance of int
  | Continuation of token
  | StoreValue of pool
  | Reference of reference

and reference = {
  get : unit -> value;
  put : value -> unit;
  writable : bool;
  identity : int;
  route : string list;
  mutable live : bool;
}

and pool = { items : value Queue.t; mutable detached : token list }

and token = {
  mutable consumed : bool;
  mutable target : (pool * value) option;
  mutable owner : pool option;
  discard : unit -> unit;
  wake : value -> (value -> step) -> step;
  mutable invoke : value -> bool -> (value -> step) -> step;
}

and step = Done of value | More of Diagnostic.span * (unit -> step)
and environment = value Storage.slot IntMap.t
and slice = value Storage.interval
and buffer = value Storage.allocation

type limits = { steps : int; elements : int }

let default_limits = { steps = 1_000_000; elements = 1_000_000 }

type failure = { at : Diagnostic.span; message : string }

exception Failure of failure

let fail at message = raise (Failure { at; message })
let more at next = More (at, next)

type cleanup = { action : unit -> unit; mutable live : bool; mutable parent : cleanup option }
type parked = { instance : int; owned : cleanup list }

type handler = {
  instance : int;
  operations : (string * typ * resumption) list;
  env : environment;
  old : environment;
  clauses : (string * binding option * Cbpv.computation) list;
  outer : handler list;
  mutable finish : value -> step;
  cleanups : cleanup option;
}

type state = {
  program : Cbpv.t;
  tail_resumes : int list;
  limits : limits;
  mutable steps : int;
  mutable allocated : int;
  mutable handlers : handler list;
  mutable next_instance : int;
  mutable parked : parked list;
  mutable cleanups : cleanup option;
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
    | Some cleanup ->
        state.cleanups <- cleanup.parent;
        release cleanup
    | None -> invalid_arg "effect cleanup boundary is no longer active"
  done

(* A suspended segment can be held by an affine closure or aggregate. *)
let rec iter_tokens f = function
  | Continuation k -> f k
  | Closure (_, _, env) -> IntMap.iter (fun _ v -> iter_tokens f (Storage.read v)) env
  | Tuple xs -> List.iter (iter_tokens f) xs
  | Vector xs | Matrix (_, xs) -> Array.iter (iter_tokens f) xs
  | Record (_, xs) | OpaqueRecord (_, xs) -> List.iter (fun (_, v) -> iter_tokens f v) xs
  | VariantValue (_, _, v) | OpaqueVariantValue (_, _, v) -> Option.iter (iter_tokens f) v
  | _ -> ()

let take_token at token =
  match token.owner with
  | Some q when not token.consumed ->
      q.detached <- List.filter (fun other -> other != token) q.detached;
      token.owner <- None
  | _ -> fail at "ContinuationAlreadyResumed"

let number at = function Num (_, n) -> n | _ -> fail at "expected numeric value"
let boolean at = function Bool b -> b | _ -> fail at "expected Bool"
let vector at = function Vector xs -> xs | _ -> fail at "expected vector"

let buffer at = function
  | Buffer b when b.active && not b.borrowed -> b
  | Buffer b when b.active -> fail at "BorrowConflict: buffer permission is suspended"
  | _ -> fail at "expired buffer permission"

let reference at = function Reference r when r.live -> r | _ -> fail at "expired reference"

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

let focus_reference at source path writable root route =
  let steps = match path with Tuple steps -> steps | Unit -> [] | _ -> assert false in
  let current = ref source in
  List.iter
    (fun step ->
      let field, index =
        match step with Tuple [ Bool field; index ] -> (field, index) | _ -> assert false
      in
      let previous = !current in
      let read () =
        let value = previous.get () in
        if field then
          match value with
          | Tuple xs -> List.nth xs (count at (number at index))
          | Record (_, xs) | OpaqueRecord (_, xs) -> snd (List.nth xs (count at (number at index)))
          | _ -> fail at "invalid field reference"
        else
          let shape, xs = array_parts at value in
          xs.(index_offset at shape index)
      in
      let put replacement =
        let value = previous.get () in
        let next =
          if field then
            let i = count at (number at index) in
            match value with
            | Tuple xs -> Tuple (List.mapi (fun j x -> if i = j then replacement else x) xs)
            | Record (n, xs) ->
                Record (n, List.mapi (fun j (n, x) -> (n, if i = j then replacement else x)) xs)
            | OpaqueRecord (n, xs) ->
                OpaqueRecord
                  (n, List.mapi (fun j (n, x) -> (n, if i = j then replacement else x)) xs)
            | _ -> fail at "invalid field reference"
          else
            let shape, xs = array_parts at value in
            let i = index_offset at shape index in
            let xs = Array.copy xs in
            xs.(i) <- replacement;
            array_value shape xs
        in
        previous.put next
      in
      ignore (read ());
      current := { get = read; put; writable; identity = root; route; live = true })
    steps;
  { !current with writable; identity = root; route; live = true }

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
  | Text a, Text b -> a = b
  | _ -> false

let rec display = function
  | OpaqueRecord (name, _) -> name ^ "{...}"
  | OpaqueVariantValue (name, _, _) -> name ^ "{...}"
  | Instance _ -> "<effect instance>"
  | Continuation _ -> "<affine continuation>"
  | StoreValue _ -> "<store>"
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
  | Closure _ -> "<function>"
  | Slice _ -> "<borrowed slice>"
  | Buffer _ -> "<scoped buffer>"
  | Reference _ -> "<borrowed reference>"

let scalar_binary at (op : Operator.lifted) a b =
  match (a, b) with
  | Num (s, x), Num (t, y) when s = t -> (
      match op with
      | `Plus -> checked at s (Z.add x y)
      | `Minus -> checked at s (Z.sub x y)
      | `Times -> checked at s (Z.mul x y)
      | `Divide ->
          if Z.equal y Z.zero then fail at "DivisionByZero";
          checked at s (Z.div x y)
      | `Lt -> Bool (Z.lt x y)
      | `Le -> Bool (Z.leq x y)
      | `Gt -> Bool (Z.gt x y)
      | `Ge -> Bool (Z.geq x y))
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

let check_borrowed_arguments at parameters args =
  let borrowed =
    List.filter_map
      (fun ((parameter : binding), value) ->
        match (parameter.typ, value) with
        | Storage (_, Cell (false, _, _)), Reference r ->
            Some (Reference { r with writable = false })
        | Storage _, _ -> Some value
        | _ -> None)
      (List.combine parameters args)
  in
  let overlap a b =
    match (a, b) with
    | Buffer x, Buffer y -> x == y
    | Slice x, Slice y -> x == y || (x.storage == y.storage && x.lo < y.hi && y.lo < x.hi)
    | Buffer x, Slice y | Slice y, Buffer x -> x.data == y.storage
    | Reference x, Reference y ->
        (x.writable || y.writable) && x.identity = y.identity
        && not (Storage.separate_cells x.route y.route)
    | _ -> false
  in
  let rec separate = function
    | [] -> ()
    | x :: rest ->
        if List.exists (overlap x) rest then fail at "BorrowConflict: overlapping call arguments";
        separate rest
  in
  separate borrowed

let rec validate at dims typ value =
  match (typ, value) with
  | Core.Storage (t, Cell (mut, _, _)), Reference r when r.live && ((not mut) || r.writable) ->
      validate at dims t (r.get ())
  | Core.Storage (s, Interval _), Slice view when view.active ->
      for index = view.lo to view.hi - 1 do
        validate at dims s view.storage.(index)
      done
  | Core.Storage (s, Owner), Buffer owned when owned.active && not owned.borrowed ->
      for index = 0 to owned.used - 1 do
        validate at dims s owned.data.(index)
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
  | Function _, Closure _
  | AffineFunction _, (Continuation _ | Closure _)
  | Capability (Store _), StoreValue _ ->
      ()
  | Ranked _, Closure _ -> ()
  | Scalar Syntax.String, Text _ -> ()
  | _ -> fail at ("value does not inhabit " ^ Core.type_name typ)

let lookup env at b =
  if b.uid < 0 then Unit
  else
    match IntMap.find_opt b.uid env with
    | Some cell -> Storage.read cell
    | None -> fail at ("uninitialized " ^ b.name)

let bind env b value =
  IntMap.add b.uid (if b.mutable_ then Storage.location value else Storage.Value value) env

let snapshot env =
  IntMap.map
    (fun cell ->
      let value =
        match Storage.read cell with
        | Reference r ->
            let value = r.get () in
            Reference { r with get = (fun () -> value) }
        | value -> value
      in
      Storage.Value value)
    env

let validate_local env at typ value =
  let rec dimensions = function
    | Array (element, ds) ->
        dimensions element
        @ List.filter_map
            (function
              | Symbol (id, _) -> (
                  match IntMap.find_opt id env with
                  | Some cell -> Some (id, number at (Storage.read cell))
                  | None -> fail at "missing shape witness")
              | _ -> None)
            ds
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
  | Temporary id -> Storage.read (IntMap.find id env)
  | Thunk (params, body) ->
      let captures =
        List.fold_left
          (fun captures (uid, _) ->
            let slot = IntMap.find uid env in
            IntMap.add uid (Storage.Value (Storage.read slot)) captures)
          IntMap.empty (Cbpv.captures params body)
      in
      Closure (params, body, captures)

let rec result_guard = function
  | Array _ | Bottom -> true
  | Product ts -> List.exists result_guard ts
  | Core.Record (_, _, _, fields) -> List.exists (fun (_, t) -> result_guard t) fields
  | Sum (_, _, variants) ->
      List.exists (fun (_, t) -> Option.fold ~none:false ~some:result_guard t) variants
  | _ -> false

type tail_build =
  | ConcatBuild of value array * bool
  | DeferredConcatBuild of value array * bool
  | ValueBuild of int * (value -> value)

type tail_context = {
  finish_tail : value -> step;
  mutable tail_checks : (Diagnostic.span * typ) list;
  mutable tail_cleanup : cleanup option option;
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
              match IntMap.find_opt uid env with
              | Some v -> Known (number at (Storage.read v))
              | None -> d)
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
          (Cbpv.syntax state.program).records
      in
      let names = List.map fst fields in
      shape (List.map snd fields) (fun values ->
          let fields = List.combine names values in
          let declared =
            match typ with Core.Record (_, _, _, fields) -> fields | _ -> assert false
          in
          let fields = List.map (fun (name, _) -> (name, List.assoc name fields)) declared in
          if opaque then OpaqueRecord (name, fields) else Record (name, fields))
  | Variant (name, Some payload) ->
      let family = match typ with Sum (name, _, _) -> name | _ -> assert false in
      let opaque =
        List.exists
          (fun (s : Syntax.sum_decl) -> s.sum_name = family && s.opaque_)
          (Cbpv.syntax state.program).sums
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
  | Execute instruction ->
      Option.map (fun c -> [ (body.span, c) ]) (make instruction (Cbpv.result_type body))
  | Bind (next, ({ operation = Execute instruction; _ } as next_c), rest) -> (
      match (make instruction (Cbpv.result_type next_c), tail_constructors state env next rest) with
      | Some c, Some rest -> Some ((body.span, c) :: rest)
      | _ -> None)
  | Return { form = Temporary n; _ } when n = id -> Some []
  | _ -> None

let rec compute state env old (c : Cbpv.computation) continuation =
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
              compute state (IntMap.add id (Storage.Value v) env) old body k)
      | Case (_, condition, yes, no) ->
          compute state env old (if boolean at (value condition) then yes else no) k
      | ResumeScope (_, _, body) -> compute state env old body k
      | Snapshot body -> compute state old old body k
      | Block body ->
          block state env old at body
            (fun v ->
              validate_local env at (Cbpv.result_type c) v;
              k v)
            (fun () -> k Unit)
      | Handle (instance, body, result, returned, clauses) ->
          let identity = state.next_instance in
          state.next_instance <- identity + 1;
          let outer = state.handlers in
          (* The bottom link of a movable segment follows its current
             resumer. An abort through an outer effect unwinds both segments. *)
          let finish =
            if List.exists (fun (_, _, clause) -> Cbpv.transfers clause) clauses then (
              let link = { action = ignore; live = true; parent = state.cleanups } in
              state.cleanups <- Some link;
              fun v ->
                state.cleanups <- link.parent;
                link.parent <- None;
                k v)
            else k
          in
          let handler =
            {
              instance = identity;
              operations = Core.effect_operations instance.typ;
              env;
              old;
              clauses;
              outer;
              finish;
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
      let type_name = match Cbpv.result_type c with Sum (n, _, _) -> n | _ -> assert false in
      let opaque =
        List.exists
          (fun (d : Syntax.sum_decl) -> d.sum_name = type_name && d.opaque_)
          (Cbpv.syntax state.program).sums
      in
      let v =
        if opaque then OpaqueVariantValue (type_name, name, payload)
        else VariantValue (type_name, name, payload)
      in
      validate_local env at (Cbpv.result_type c) v;
      allocate state at (if Option.is_some payload then 1 else 0);
      k v
  | Cbpv.Read b -> k (lookup env at b)
  | Text text ->
      allocate state at (String.length text);
      k (Text text)
  | Vector vs ->
      let vs = values vs in
      let value = Vector (Array.of_list vs) in
      validate_local env at (Cbpv.result_type c) value;
      allocate state at (List.length vs);
      k value
  | Tuple vs ->
      let vs = values vs in
      allocate state at (List.length vs);
      k (Tuple vs)
  | Cbpv.Record (name, fields) ->
      let fields = List.map (fun (n, v) -> (n, value v)) fields in
      let declared =
        match Cbpv.result_type c with Core.Record (_, _, _, types) -> types | _ -> assert false
      in
      let fields = List.map (fun (n, _) -> (n, List.assoc n fields)) declared in
      let opaque =
        List.exists
          (fun (r : Syntax.record_decl) -> r.record_name = name && r.opaque_)
          (Cbpv.syntax state.program).records
      in
      let record = if opaque then OpaqueRecord (name, fields) else Record (name, fields) in
      validate_local env at (Cbpv.result_type c) record;
      allocate state at (List.length fields);
      k record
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
  | Perform (instance, dispatch, args) -> (
      let ordinal, request, protocol, adapter = Cbpv.protocol instance dispatch in
      let args = values args in
      match lookup env at instance with
      | Unit -> (
          let operation = Option.get adapter in
          let args =
            match (dispatch, request, args) with
            | Scoped _, Product _, [ Tuple fields ] -> fields
            | _ -> args
          in
          let outcome = file_operation state at operation.Host.implementation args in
          let recoverable = Host.recoverable operation in
          match (outcome, recoverable) with
          | Ok v, false -> k v
          | Error (), false -> fail at "IoError"
          | Ok v, true ->
              allocate state at 1;
              k (VariantValue ("Result", "Ok", Some v))
          | Error (), true ->
              allocate state at 7;
              let error = Text "IoError" in
              allocate state at 1;
              k (VariantValue ("Result", "Err", Some error)))
      | Instance identity -> (
          let args =
            match (dispatch, request) with
            | External _, Product _ ->
                allocate state at (List.length args);
                [ Tuple args ]
            | _ -> args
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
                      validate_local env at (Cbpv.result_type c) value;
                      state.handlers <- suspended;
                      k value)
              | None ->
                  let binder, body =
                    match clause.operation with
                    | ResumeScope (binder, _, body) -> (binder, body)
                    | _ -> fail at "missing affine continuation scope"
                  in
                  let finish = handler.finish in
                  let captured_cleanups = state.cleanups in
                  let resumed = ref false in
                  let token =
                    {
                      consumed = false;
                      target = None;
                      owner = None;
                      discard =
                        (fun () ->
                          abandon_parked state suspended handler.instance;
                          let rec release_prefix = function
                            | rest when rest == handler.cleanups -> ()
                            | Some c ->
                                release c;
                                release_prefix c.parent
                            | None -> fail at "invalid detached cleanup boundary"
                          in
                          release_prefix captured_cleanups);
                      wake =
                        (fun response after ->
                          validate_local handler.env at handler_response response;
                          validate_local env at (Cbpv.result_type c) response;
                          let destination = state.cleanups and active = state.handlers in
                          let link = Option.get handler.cleanups in
                          link.parent <- destination;
                          handler.finish <-
                            (fun result ->
                              link.parent <- None;
                              state.handlers <- active;
                              state.cleanups <- destination;
                              after result);
                          state.handlers <- suspended;
                          state.cleanups <- captured_cleanups;
                          k response);
                      invoke =
                        (fun response tail after ->
                          resumed := true;
                          validate_local handler.env at handler_response response;
                          validate_local env at (Cbpv.result_type c) response;
                          if tail then (
                            unwind state captured_cleanups;
                            state.handlers <- suspended;
                            handler.finish <- finish;
                            k response)
                          else
                            let clause_handlers = state.handlers in
                            let rec prefix = function
                              | xs when xs == captured_cleanups -> []
                              | Some cleanup -> cleanup :: prefix cleanup.parent
                              | None -> fail at "invalid continuation cleanup boundary"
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
                  compute state (bind clause_env binder (Continuation token)) handler.old body
                    (fun result ->
                      (match token.target with
                      | None ->
                          if not !resumed then abandon_parked state suspended handler.instance;
                          unwind state handler.cleanups;
                          handler.finish <- finish
                      | Some (q, item) ->
                          unwind state captured_cleanups;
                          state.cleanups <- handler.cleanups;
                          handler.finish <- (fun _ -> fail at "inactive handler boundary");
                          (* The direct return path retains the previous resumer. *)
                          token.invoke <- (fun _ _ _ -> fail at "detached continuation");
                          token.target <- None;
                          token.owner <- Some q;
                          q.detached <- token :: q.detached;
                          Queue.add item q.items);
                      state.handlers <- handler.outer;
                      finish result))
          | Abort, Abort ->
              abandon_parked state suspended handler.instance;
              unwind state handler.cleanups;
              run_clause handler.finish
          | _ -> fail at "effect resumption protocol mismatch")
      | _ -> fail at "invalid effect instance")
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
        match callback.typ with
        | AffineFunction (ps, r, _) | Function (ps, r, _) -> (ps, r)
        | _ -> assert false
      in
      rank_apply state env at ranks parameters result (value callback) (values arguments) k
  | Force (callback, arguments) ->
      let fn = value callback and arguments = values arguments in
      let parameters, result =
        match callback.typ with
        | AffineFunction (ps, r, _) | Function (ps, r, _) -> (ps, r)
        | _ -> assert false
      in
      List.iter2 (validate_local env at) parameters arguments;
      apply state at fn arguments (fun v ->
          validate_local env at result v;
          k v)
  | Primitive ((`RankValue | `RankCallback), [ callback ]) -> k (value callback)
  | Access (definition, args) ->
      let target, args = match values args with x :: xs -> (x, xs) | [] -> assert false in
      let owner () = buffer at target in
      let interval () =
        match target with
        | Slice v when v.active -> v
        | Buffer _ -> Storage.prefix 0 (owner ())
        | _ -> fail at "expired borrowed permission"
      in
      let arg () = List.hd args in
      let amount () = number at (arg ()) in
      let index v =
        let n = amount () in
        if Z.sign n < 0 || Z.geq n (Z.of_int (Storage.extent v)) then fail at "BoundsError";
        v.lo + Z.to_int n
      in
      let test = function
        | Storage.Fits ->
            let a = owner () in
            Array.length (vector at (arg ())) <= Array.length a.data - a.used
        | Larger -> count at (amount ()) > Array.length (owner ()).data
        | Initialized -> Z.sign (amount ()) >= 0 && Z.leq (amount ()) (Z.of_int (owner ()).used)
      in
      let change () = function
        | Storage.Initialize -> Storage.initialize (owner ()) (vector at (arg ()))
        | Reallocate ->
            Storage.reallocate (owner ())
              ~allocate:(fun n ->
                allocate state at n;
                Array.make n Unit)
              (count at (amount ()))
        | Forget -> Storage.forget (owner ()) (Z.to_int (amount ()))
        | Broadcast -> Storage.broadcast (interval ()) (arg ())
        | Store ->
            let v = interval () in
            v.storage.(index v) <- List.nth args 1
      in
      let nat n = Num (Syntax.Nat, Z.of_int n) in
      let finish () = function
        | Storage.Unit -> k Unit
        | Flag b -> k (Bool b)
        | Extent -> k (nat (Storage.extent (interval ())))
        | Capacity -> k (nat (Array.length (owner ()).data))
        | Load ->
            let v = interval () in
            k v.storage.(index v)
        | Snapshot ->
            let v = interval () in
            allocate state at (Storage.extent v);
            k (Vector (Storage.snapshot v))
        | Separate -> (
            match (interval (), arg ()) with
            | a, Slice b ->
                k (Bool (b.active && a.resource = b.resource && (a.hi <= b.lo || b.hi <= a.lo)))
            | _ -> assert false)
      in
      Storage.run
        ~branch:(fun () guard yes no -> if test guard then yes () else no ())
        ~check:(fun () guard next ->
          if not (test guard) then fail at "BoundsError";
          next ())
        ~change ~finish () definition.program
  | Construct (definition, args) ->
      construct state env at (Cbpv.result_type c) (Array_plan.bind definition (values args)) k
  | Primitive (`RefBorrow, [ { form = Variable b; _ }; path ]) ->
      let slot = IntMap.find b.uid env in
      let writable, root, route =
        match Cbpv.result_type c with
        | Storage (_, Cell (mut, root, path)) -> (mut, root, path)
        | _ -> assert false
      in
      let source =
        match Storage.read slot with
        | Reference r -> r
        | _ ->
            {
              get = (fun () -> Storage.read slot);
              put = (fun v -> Storage.write slot v);
              writable;
              identity = root;
              route = [];
              live = true;
            }
      in
      k (Reference (focus_reference at source (value path) writable root route))
  | Primitive (`StorePush, [ ({ typ = Capability (Store item); _ } as q); v ]) ->
      let x = value v in
      validate_local env at item x;
      primitive state env at (Cbpv.result_type c) `StorePush [ value q; x ] k
  | Primitive (name, args) -> primitive state env at (Cbpv.result_type c) name (values args) k
  | Call (name, instances, types, args) ->
      let args = values args in
      List.iter2 (validate_local env at) types args;
      invoke
        ~instances:(List.map (lookup env at) instances)
        state at
        (Cbpv.function_by_id state.program name)
        args
        (fun v ->
          validate_local env at (Cbpv.result_type c) v;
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
                    { operation = Execute (Construct (definition, [ left; right ])); _ } );
              _;
            } )
        when Array_plan.append definition
             && (match (left.form, right.form) with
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
      | Bind (id, producer, { operation = Execute (Construct (definition, [ left; right ])); _ })
        when Array_plan.append definition
             &&
             match (left.form, right.form) with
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
                  compute_tail ~tail state (IntMap.add id (Storage.Value value) env) old body finish)
          )
      | Case (_, condition, yes, no) ->
          compute_tail ~tail state env old
            (if boolean c.span (eval_value env c.span condition) then yes else no)
            finish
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
          add_tail_check tail env c.span (Cbpv.result_type c);
          let args = List.map (eval_value env c.span) args in
          List.iter2 (validate_local env c.span) types args;
          invoke ~tail
            ~instances:(List.map (lookup env c.span) instances)
            state c.span
            (Cbpv.function_by_id state.program symbol)
            args finish
      | Execute (Force (callback, args)) ->
          add_tail_check tail env c.span (Cbpv.result_type c);
          apply ~tail state c.span (eval_value env c.span callback)
            (List.map (eval_value env c.span) args)
            finish
      | Block body ->
          add_tail_check tail env c.span (Cbpv.result_type c);
          block ~tail state env old c.span body finish (fun () -> finish Unit)
      | _ -> compute state env old c finish)

and apply ?tail state at fn args k =
  match fn with
  | Closure (params, body, env) when List.length params = List.length args ->
      check_borrowed_arguments at params args;
      List.iter2 (fun (b : binding) v -> validate_local env at b.typ v) params args;
      let env = List.fold_left2 bind env params args in
      compute_tail ?tail state env (snapshot env) body k
  | Continuation token when List.length args = 1 -> (
      if token.consumed || token.target <> None then fail at "ContinuationAlreadyResumed";
      let response = List.hd args in
      match token.owner with
      | Some _ ->
          take_token at token;
          token.consumed <- true;
          token.wake response k
      | None ->
          token.consumed <- true;
          token.invoke response false k)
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
        | Symbol (uid, _) -> count at (number at (Storage.read (IntMap.find uid env)))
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

and construct state env at typ (plan : value Array_plan.plan) k =
  let charge = allocate state at in
  match plan with
  | Spans pieces ->
      let cut value n =
        let i = number at value in
        if Z.sign i < 0 || Z.gt i (Z.of_int n) then fail at "BoundsError";
        Z.to_int i
      in
      k
        (Vector
           (Array_plan.spans ~vector:(vector at) ~cut ~limit:state.limits.elements
              ~overflow:(fun () -> fail at "ResourceExhausted: concat size")
              ~allocate:charge ~empty:Unit pieces))
  | Overlay (kind, original, indices, values) ->
      let shape, data = array_parts at original in
      let validate = validate_local env at (Option.get (Core.array_element typ)) in
      let indices, values =
        match kind with
        | Singleton ->
            validate values;
            ([| indices |], [| values |])
        | Batch ->
            let is, indices = array_parts at indices and vs, values = array_parts at values in
            Array.iter validate values;
            if is <> vs then fail at "ShapeMismatch";
            (indices, values)
      in
      k
        (array_value shape
           (Array_plan.overlay ~offset:(index_offset at shape)
              ~duplicate:(fun () -> fail at "DomainError: duplicate scatter index")
              ~allocate:charge ~batch:(kind = Batch) data indices values))
  | Axes (order, x) ->
      let shape, elements = array_parts at x in
      let order =
        match order with
        | None -> List.rev (List.init (List.length shape) Fun.id)
        | Some axes ->
            Array.to_list (Array.map (fun axis -> count at (number at axis)) (vector at axes))
      in
      let shape, output =
        Array_plan.reindex
          ~invalid:(fun () -> fail at "ShapeMismatch")
          ~allocate:charge shape elements order
      in
      k (array_value shape output)
  | Filter (mask, x) ->
      let mask = vector at mask and xs = vector at x in
      if Array.length mask <> Array.length xs then fail at "ShapeMismatch";
      let selected = ref [] in
      Array.iteri (fun i m -> if boolean at m then selected := xs.(i) :: !selected) mask;
      charge (List.length !selected);
      k (Vector (Array.of_list (List.rev !selected)))

and primitive state env at typ name args k =
  let array_result xs =
    allocate state at (Array.length xs);
    k (Vector xs)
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
  | `RefRead, [ r ] -> k ((reference at r).get ())
  | `RefWrite, [ r; value ] ->
      let r = reference at r in
      if not r.writable then fail at "write through read-only reference";
      (match (r.get (), value) with
      | ((Vector _ | Matrix _) as old), ((Vector _ | Matrix _) as value) ->
          if fst (array_parts at old) <> fst (array_parts at value) then fail at "ShapeMismatch"
      | _ -> ());
      r.put value;
      k Unit
  | `StorePush, [ StoreValue q; v ] ->
      allocate state at 1;
      let pending = ref false in
      iter_tokens
        (fun token ->
          match token.owner with
          | Some owner -> if owner != q then fail at "invalid continuation owner"
          | None ->
              if !pending || token.target <> None || token.consumed then
                fail at "ContinuationAlreadyResumed";
              pending := true;
              token.target <- Some (q, v))
        v;
      if not !pending then Queue.add v q.items;
      k Unit
  | `StoreSize, [ StoreValue q ] -> k (Num (Nat, Z.of_int (Queue.length q.items)))
  | `StoreTake, [ StoreValue q; i ] ->
      let index = count at (number at i) in
      if index >= Queue.length q.items then fail at "BoundsError: store index";
      let prefix = Queue.create () in
      for _ = 1 to index do
        Queue.add (Queue.take q.items) prefix
      done;
      let v = Queue.take q.items in
      if index <> 0 then (
        Queue.transfer q.items prefix;
        Queue.transfer prefix q.items);
      k v
  | `DropOwned, [ v ] ->
      iter_tokens
        (fun token ->
          take_token at token;
          token.consumed <- true;
          token.discard ())
        v;
      k Unit
  | `RankOf, [ x ] ->
      let shape, _ = array_parts at x in
      k (Num (Syntax.Nat, Z.of_int (List.length shape)))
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
  | `Apply, f :: args -> apply state at f args k
  | `Size, [ value ] ->
      let _, xs = array_parts at value in
      k (Num (Syntax.Nat, Z.of_int (Array.length xs)))
  | `Iota, [ Num (_, n) ] ->
      let n = count at n in
      allocate state at n;
      k (Vector (Array.init n (fun i -> Num (Syntax.Nat, Z.of_int i))))
  | `CheckedNat, [ x ] -> k (checked at Syntax.Nat (number at x))
  | `ToInteger, [ Bool x ] -> k (Num (Syntax.Integer, if x then Z.one else Z.zero))
  | `ToInteger, [ Num (_, n) ] -> k (Num (Syntax.Integer, n))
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
  | _ -> fail at ("unsupported runtime primitive " ^ Operator.name name)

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
          let scoped inner body action =
            let outer = state.cleanups in
            state.cleanups <- Some { action; live = true; parent = outer };
            let tail = Option.value tail ~default:(tail_context k) in
            if tail.tail_cleanup = None then tail.tail_cleanup <- Some outer;
            block ~tail state inner old statement.span body
              (fun value -> finish_tail state tail value)
              (fun () ->
                unwind state outer;
                next env)
          in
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
                  (match (Storage.read cell, v) with
                  | Vector before, Vector after when Array.length before <> Array.length after ->
                      fail statement.span "ShapeMismatch"
                  | _ -> ());
                  Storage.write cell v;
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
          | Region (({ typ = Capability (Store _); _ } as b), None, body) ->
              let q = { items = Queue.create (); detached = [] } in
              scoped (bind env b (StoreValue q)) body (fun () ->
                  List.iter (fun token -> token.discard ()) q.detached)
          | Region (_, None, body) ->
              block ?tail state env old statement.span body k (fun () -> next env)
          | Region (b, Some capacity, body) ->
              compute state env old capacity (fun capacity ->
                  let capacity = count statement.span (number statement.span capacity) in
                  allocate state statement.span capacity;
                  let owned = Storage.allocate capacity Unit in
                  scoped (bind env b (Buffer owned)) body (fun () -> owned.active <- false))
          | Lend (parent, Storage.Focus (path, view), body) ->
              compute state env old path (fun path ->
                  let slot = IntMap.find parent.uid env in
                  let writable, root, route =
                    match view.typ with
                    | Storage (_, Cell (mut, root, path)) -> (mut, root, path)
                    | _ -> assert false
                  in
                  let source =
                    match Storage.read slot with
                    | Reference r -> r
                    | _ ->
                        {
                          get = (fun () -> Storage.read slot);
                          put = (fun v -> Storage.write slot v);
                          writable = parent.mutable_;
                          identity = root;
                          route = [];
                          live = true;
                        }
                  in
                  let r = focus_reference statement.span source path writable root route in
                  scoped (bind env view (Reference r)) body (fun () -> r.live <- false))
          | Lend (parent, partition, body) -> (
              let lend boundary =
                let check length =
                  if Z.sign boundary < 0 || Z.gt boundary (Z.of_int length) then
                    fail statement.span "BoundsError"
                in
                let range, publish, suspend =
                  match lookup env statement.span parent with
                  | Slice view when view.active ->
                      ( { view with active = true },
                        (fun () -> view.active <- true),
                        fun () -> view.active <- false )
                  | Buffer owned when owned.active && not owned.borrowed ->
                      ( Storage.prefix parent.uid owned,
                        (fun () -> owned.borrowed <- false),
                        fun () -> owned.borrowed <- true )
                  | Vector xs ->
                      check (Array.length xs);
                      allocate state statement.span (Array.length xs);
                      let storage = Array.copy xs in
                      ( {
                          Storage.storage;
                          lo = 0;
                          hi = Array.length xs;
                          resource = parent.uid;
                          active = true;
                        },
                        (fun () -> Storage.write (IntMap.find parent.uid env) (Vector storage)),
                        fun () -> () )
                  | _ -> fail statement.span "expired borrowed permission"
                in
                check (Storage.extent range);
                let parts =
                  Storage.partition range
                    (match partition with
                    | Whole b -> Whole b
                    | Focus _ -> assert false
                    | Split (_, a, b) -> Split (Z.to_int boundary, a, b))
                in
                let child_env = List.fold_left (fun env (b, v) -> bind env b (Slice v)) env parts in
                let restore () =
                  List.iter (fun (_, (v : slice)) -> v.active <- false) parts;
                  publish ()
                in
                suspend ();
                scoped child_env body restore
              in
              match partition with
              | Whole _ -> lend Z.zero
              | Focus _ -> assert false
              | Split (cut, _, _) ->
                  compute state env old cut (fun cut -> lend (number statement.span cut)))))

and invoke ?tail ?(instances = []) ?(external_entry = false) state at (fn : Cbpv.function_decl) args
    k =
  more at (fun () ->
      if List.length args <> List.length fn.parameters then fail at "entry argument count mismatch";
      let instances =
        if external_entry && fn.source.instances = [] then List.map (fun _ -> Unit) fn.instances
        else instances
      in
      if List.length instances <> List.length fn.instances then
        fail at "entry requires effect instances";
      check_borrowed_arguments at fn.parameters args;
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
        | Storage (t, Cell _), Reference r -> discover t (r.get ())
        | Product ts, Tuple vs -> List.iter2 discover ts vs
        | Core.Record (_, _, _, fields), (Record (_, values) | OpaqueRecord (_, values)) ->
            List.iter2 (fun (_, t) (_, v) -> discover t v) fields values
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
            block ~tail state env old fn.source.span fn.body finish (fun () -> finish Unit)
        | condition :: rest ->
            compute state env old condition (fun v ->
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
               (Cbpv.function_at state.program at));
        state.steps <- state.steps + 1;
        loop (next ())
  in
  loop step

let run ?(limits = default_limits) admitted ~entry arguments =
  let program = Prove.Admission.executable admitted in
  if List.mem entry (Cbpv.syntax program).models then
    Diagnostic.error Diagnostic.nowhere "model function cannot be an entry";
  let state =
    {
      program;
      tail_resumes =
        Cbpv.tail_resumptions
          (List.concat_map
             (fun (fn : Cbpv.function_decl) -> Cbpv.block_roots fn.body)
             (Cbpv.functions program));
      limits;
      steps = 0;
      allocated = 0;
      handlers = [];
      next_instance = 0;
      parked = [];
      cleanups = None;
    }
  in
  try
    Ok
      (Fun.protect
         ~finally:(fun () -> unwind state None)
         (fun () ->
           let fn =
             match
               List.find_opt
                 (fun (f : Cbpv.function_decl) -> f.source.name = entry)
                 (Cbpv.functions state.program)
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
