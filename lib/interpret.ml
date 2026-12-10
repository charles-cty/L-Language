open Core
module IntMap = Map.Make (Int)

type value =
  | Num of Syntax.scalar * Z.t
  | Bool of bool
  | Unit
  | Vector of value array
  | Tuple of value list
  | Matrix of int list * value array
  | ResultValue of bool * value
  | Text of string
  | Closure of binding list * term * environment
  | Slice of slice

and environment = value ref IntMap.t
and slice = { storage : value array; lo : int; hi : int; resource : int; mutable active : bool }

type limits = { steps : int; elements : int }

let default_limits = { steps = 1_000_000; elements = 1_000_000 }

type failure = { at : Diagnostic.span; message : string }

exception Failure of failure

let fail at message = raise (Failure { at; message })

type step = Done of value | More of (unit -> step)

type handler = {
  instance : int;
  kind : string;
  env : environment;
  old : environment;
  argument : binding option;
  clause : term;
  outer : handler list;
  finish : value -> step;
}

type state = {
  program : Core.t;
  limits : limits;
  mutable steps : int;
  mutable allocated : int;
  mutable handlers : handler list;
}

let number at = function Num (_, n) -> n | _ -> fail at "expected numeric value"
let boolean at = function Bool b -> b | _ -> fail at "expected Bool"
let vector at = function Vector xs -> xs | _ -> fail at "expected vector"

let path_value at = function
  | Text path when not (String.contains path '\000') -> path
  | Text _ -> fail at "DomainError: path contains NUL"
  | _ -> fail at "expected String path"

let array_parts at = function
  | Vector xs -> ([ Array.length xs ], xs)
  | Matrix (shape, xs) -> (shape, xs)
  | _ -> fail at "expected array"

let array_value shape xs = match shape with [ _ ] -> Vector xs | _ -> Matrix (shape, xs)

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
  | Num (s, x), Num (t, y) -> s = t && Z.equal x y
  | Bool x, Bool y -> x = y
  | Unit, Unit -> true
  | Vector xs, Vector ys -> Array.length xs = Array.length ys && Array.for_all2 equal xs ys
  | Matrix (s, xs), Matrix (t, ys) ->
      s = t && Array.length xs = Array.length ys && Array.for_all2 equal xs ys
  | Tuple xs, Tuple ys -> List.length xs = List.length ys && List.for_all2 equal xs ys
  | ResultValue (a, x), ResultValue (b, y) -> a = b && equal x y
  | Text a, Text b -> a = b
  | _ -> false

let rec display = function
  | Num (_, n) -> Z.to_string n
  | Bool b -> string_of_bool b
  | Unit -> "()"
  | Vector xs -> "[" ^ String.concat "," (Array.to_list (Array.map display xs)) ^ "]"
  | Matrix (shape, xs) ->
      "reshape(["
      ^ String.concat "," (List.map string_of_int shape)
      ^ "]," ^ display (Vector xs) ^ ")"
  | Tuple xs -> "(" ^ String.concat "," (List.map display xs) ^ ")"
  | Text value -> Yojson.Basic.to_string (`String value)
  | ResultValue (ok, value) -> (if ok then "Ok(" else "Err(") ^ display value ^ ")"
  | Closure _ -> "<function>"
  | Slice _ -> "<borrowed slice>"

let scalar_binary at op a b =
  match (a, b) with
  | Unit, Unit when op = "eq" -> Bool true
  | Text a, Text b when op = "eq" -> Bool (a = b)
  | Num (s, x), Num (t, y) when s = t -> (
      match op with
      | "+" | "add" -> checked at s (Z.add x y)
      | "-" | "sub" -> checked at s (Z.sub x y)
      | "*" | "mul" -> checked at s (Z.mul x y)
      | "/" ->
          if Z.equal y Z.zero then fail at "DivisionByZero";
          checked at s (Z.div x y)
      | "max" -> checked at s (Z.max x y)
      | "min" -> checked at s (Z.min x y)
      | "<" -> Bool (Z.lt x y)
      | "<=" -> Bool (Z.leq x y)
      | ">" -> Bool (Z.gt x y)
      | ">=" -> Bool (Z.geq x y)
      | "eq" -> Bool (Z.equal x y)
      | _ -> fail at ("unsupported numeric operator " ^ op))
  | Bool x, Bool y -> (
      match op with
      | "boolAnd" -> Bool (x && y)
      | "boolOr" -> Bool (x || y)
      | "eq" -> Bool (x = y)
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
      Array.iter (validate at dims (Scalar s)) xs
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
      Array.iter (validate at dims (Scalar s)) xs
  | Product ts, Tuple vs when List.length ts = List.length vs -> List.iter2 (validate at dims) ts vs
  | Function _, Closure _ -> ()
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
  let dims =
    match typ with
    | Array (_, ds) ->
        List.filter_map
          (function
            | Symbol (id, _) -> (
                match IntMap.find_opt id env with
                | Some cell -> Some (id, number at !cell)
                | None -> fail at "missing shape witness")
            | _ -> None)
          ds
    | _ -> []
  in
  validate at dims typ value

let rec eval state env old (t : term) continuation =
  let k value = More (fun () -> continuation value) in
  More
    (fun () ->
      let at = t.span in
      match t.node with
      | Number n -> k (checked at (Option.get (element t.typ)) n)
      | StringLiteral value ->
          allocate state at (String.length value);
          k (Text value)
      | Boolean b -> k (Bool b)
      | Variable b -> k (lookup env at b)
      | Vector xs ->
          eval_list state env old xs (fun values ->
              allocate state at (List.length values);
              k (Vector (Array.of_list values)))
      | Tuple [] -> k Unit
      | Tuple xs ->
          eval_list state env old xs (fun values ->
              allocate state at (List.length values);
              k (Tuple values))
      | Constructor (ok, payload) ->
          eval state env old payload (fun value ->
              allocate state at 1;
              k (ResultValue (ok, value)))
      | Projection (x, index) ->
          eval state env old x (fun value ->
              match value with
              | Tuple xs when index < List.length xs -> k (List.nth xs index)
              | _ -> fail at "invalid product projection")
      | MatchResult (x, ok, yes, err, no) ->
          eval state env old x (fun value ->
              match value with
              | ResultValue (true, value) -> eval state (bind env ok value) old yes k
              | ResultValue (false, value) -> eval state (bind env err value) old no k
              | _ -> fail at "match requires a Result")
      | Old x -> eval state old old x k
      | Handle (instance, body, result, returned, argument, clause) ->
          let outer = state.handlers in
          let kind = match instance.typ with Capability (kind, _) -> kind | _ -> assert false in
          let handler =
            { instance = instance.uid; kind; env; old; argument; clause; outer; finish = k }
          in
          state.handlers <- handler :: outer;
          eval state env old body (fun value ->
              state.handlers <- outer;
              eval state (bind env result value) old returned k)
      | Perform (instance, operation, args) ->
          eval_list state env old args (fun args ->
              if instance.uid = -1 then
                try
                  match (operation, args) with
                  | "read", [ path ] ->
                      let path = path_value at path in
                      let channel = open_in_bin path in
                      let value =
                        Fun.protect
                          ~finally:(fun () -> close_in_noerr channel)
                          (fun () ->
                            if
                              (Unix.fstat (Unix.descr_of_in_channel channel)).Unix.st_kind
                              <> Unix.S_REG
                            then fail at "IoError";
                            let length = in_channel_length channel in
                            allocate state at length;
                            let bytes = really_input_string channel length in
                            let result =
                              Vector
                                (Array.init length (fun i ->
                                     Num (Syntax.Nat, Z.of_int (Char.code bytes.[i]))))
                            in
                            close_in channel;
                            result)
                      in
                      k value
                  | "write", [ path; bytes ] ->
                      let path = path_value at path and bytes = vector at bytes in
                      Array.iter
                        (fun byte ->
                          let n = number at byte in
                          if Z.sign n < 0 || Z.gt n (Z.of_int 255) then
                            fail at "DomainError: byte outside 0..255")
                        bytes;
                      let channel = open_out_bin path in
                      Fun.protect
                        ~finally:(fun () -> close_out_noerr channel)
                        (fun () ->
                          Array.iter
                            (fun byte -> output_char channel (Char.chr (Z.to_int (number at byte))))
                            bytes;
                          close_out channel);
                      k Unit
                  | _ -> fail at "invalid file protocol"
                with Sys_error _ | End_of_file -> fail at "IoError"
              else
                let handler =
                  match List.find_opt (fun h -> h.instance = instance.uid) state.handlers with
                  | Some h -> h
                  | None -> fail at "UnhandledEffect"
                in
                let suspended = state.handlers in
                state.handlers <- handler.outer;
                if operation = "get" then
                  eval state handler.env handler.old handler.clause (fun value ->
                      state.handlers <- suspended;
                      k value)
                else
                  let clause_env =
                    match (handler.argument, args) with
                    | Some b, [ value ] -> bind handler.env b value
                    | _ -> fail at "invalid failure payload"
                  in
                  eval state clause_env handler.old handler.clause handler.finish)
      | Unary (op, x) ->
          eval state env old x (fun value ->
              let one = function
                | Num (s, n) when op = "-" -> checked at s (Z.neg n)
                | Bool b when op = "not" || op = "boolNot" -> Bool (not b)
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
      | Binary (op, a, b) when List.mem op [ "and"; "or"; "implies" ] ->
          eval state env old a (fun value ->
              let a = boolean at value in
              if (op = "and" && not a) || (op = "or" && a) || (op = "implies" && not a) then
                k (Bool (if op = "and" then false else true))
              else eval state env old b k)
      | Binary (op, a, b) ->
          eval state env old a (fun a ->
              eval state env old b (fun b ->
                  k
                    (if op = "==" then Bool (equal a b)
                     else if op = "!=" then Bool (not (equal a b))
                     else if op = "iff" then Bool (boolean at a = boolean at b)
                     else lift state at op a b)))
      | Conditional (c, a, b) ->
          eval state env old c (fun c -> eval state env old (if boolean at c then a else b) k)
      | Index (x, i) ->
          eval state env old x (fun x ->
              eval state env old i (fun i ->
                  match (x, i) with
                  | Matrix (shape, xs), Tuple indices when List.length shape = List.length indices
                    ->
                      let offset =
                        List.fold_left2
                          (fun offset dimension index ->
                            let index = number at index in
                            if Z.sign index < 0 || Z.geq index (Z.of_int dimension) then
                              fail at "BoundsError";
                            (offset * dimension) + Z.to_int index)
                          0 shape indices
                      in
                      k xs.(offset)
                  | Matrix ([], xs), Unit -> k xs.(0)
                  | _ -> (
                      let xs = vector at x in
                      let get i =
                        let n = number at i in
                        if Z.sign n < 0 || Z.geq n (Z.of_int (Array.length xs)) then
                          fail at "BoundsError";
                        xs.(Z.to_int n)
                      in
                      match i with
                      | Vector indices ->
                          allocate state at (Array.length indices);
                          k (Vector (Array.map get indices))
                      | _ -> k (get i))))
      | Lambda (params, body) -> k (Closure (params, body, snapshot env))
      | Primitive (name, args) ->
          eval_list state env old args (fun args -> primitive state at t.typ name args k)
      | Call (name, args) -> eval_list state env old args (fun args -> invoke state at name args k)
      | Quantify (q, b, domain, body) ->
          eval state env old domain (fun domain ->
              let xs = vector at domain in
              let rec loop i =
                More
                  (fun () ->
                    if i = Array.length xs then k (Bool (q = "forall"))
                    else
                      eval state
                        (bind env b xs.(i))
                        old body
                        (fun v ->
                          let yes = boolean at v in
                          if (q = "forall" && not yes) || (q = "exists" && yes) then k (Bool yes)
                          else loop (i + 1)))
              in
              loop 0))

and eval_list state env old xs continuation =
  let k values = More (fun () -> continuation values) in
  match xs with
  | [] -> More (fun () -> k [])
  | x :: rest ->
      eval state env old x (fun v -> eval_list state env old rest (fun vs -> k (v :: vs)))

and apply state at fn args k =
  match fn with
  | Closure (params, body, env) when List.length params = List.length args ->
      List.iter2 (fun (b : binding) v -> validate_local env at b.typ v) params args;
      let env = List.fold_left2 bind env params args in
      eval state env (snapshot env) body k
  | _ -> fail at "invalid function application"

and primitive state at typ name args k =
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
  match (name, args) with
  | "transpose", [ value ] ->
      let shape, _ = array_parts at value in
      let order = List.rev (List.init (List.length shape) Fun.id) in
      permute_array state at value order k
  | "permuteAxes", [ Vector axes; value ] ->
      let order = Array.to_list (Array.map (fun axis -> count at (number at axis)) axes) in
      permute_array state at value order k
  | "reshape", [ Vector dimensions; value ] ->
      let xs = vector at value in
      let shape = Array.to_list (Array.map (fun n -> count at (number at n)) dimensions) in
      let size =
        List.fold_left (fun product dimension -> Z.mul product (Z.of_int dimension)) Z.one shape
      in
      if not (Z.equal size (Z.of_int (Array.length xs))) then fail at "ShapeMismatch";
      allocate state at (Array.length xs);
      k (array_value shape (Array.copy xs))
  | "shape", [ value ] ->
      let shape, _ = array_parts at value in
      array_result (Array.of_list (List.map (fun n -> Num (Syntax.Nat, Z.of_int n)) shape))
  | "rowSum", [ value ] ->
      let shape, xs = array_parts at value in
      let reversed = List.rev shape in
      let width = List.hd reversed and frame = List.rev (List.tl reversed) in
      let s = Option.get (element typ) in
      if frame = [] then k (reduction "+" (Num (s, Z.zero)) xs true)
      else
        let count = count at (List.fold_left (fun n d -> Z.mul n (Z.of_int d)) Z.one frame) in
        allocate state at count;
        let results =
          Array.init count (fun row ->
              reduction "+" (Num (s, Z.zero)) (Array.sub xs (row * width) width) true)
        in
        k (array_value frame results)
  | "fill", [ Slice view; value ] ->
      if not view.active then fail at "expired borrowed permission";
      for i = view.lo to view.hi - 1 do
        view.storage.(i) <- value
      done;
      k Unit
  | "values", [ Slice view ] ->
      if not view.active then fail at "expired borrowed permission";
      array_result (Array.sub view.storage view.lo (view.hi - view.lo))
  | "independent", [ Slice a; Slice b ] ->
      k (Bool (a.active && b.active && a.resource = b.resource && (a.hi <= b.lo || b.hi <= a.lo)))
  | "apply", f :: args -> apply state at f args k
  | ("max" | "min" | "add" | "sub" | "mul" | "eq" | "boolAnd" | "boolOr"), [ a; b ] ->
      k (lift state at name a b)
  | ("size" | "length"), [ value ] ->
      let _, xs = array_parts at value in
      k (Num (Syntax.Nat, Z.of_int (Array.length xs)))
  | "iota", [ Num (_, n) ] ->
      let n = count at n in
      allocate state at n;
      k (Vector (Array.init n (fun i -> Num (Syntax.Nat, Z.of_int i))))
  | "toInteger", [ x ] -> (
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
  | "boolNot", [ x ] -> (
      match x with
      | Matrix (shape, xs) ->
          allocate state at (Array.length xs);
          k (Matrix (shape, Array.map (fun x -> Bool (not (boolean at x))) xs))
      | Vector xs -> array_result (Array.map (fun x -> Bool (not (boolean at x))) xs)
      | _ -> k (Bool (not (boolean at x))))
  | ("sum" | "product"), [ Vector xs ] ->
      let s = Option.get (element typ) in
      k
        (reduction
           (if name = "sum" then "+" else "*")
           (Num (s, if name = "sum" then Z.zero else Z.one))
           xs true)
  | ("all" | "any"), [ Vector xs ] ->
      k
        (Bool (if name = "all" then Array.for_all (boolean at) xs else Array.exists (boolean at) xs))
  | ("minimum" | "maximum"), [ Vector xs ] ->
      if Array.length xs = 0 then fail at "DomainError: empty extremum";
      k (Array.fold_left (scalar_binary at (if name = "minimum" then "min" else "max")) xs.(0) xs)
  | "reverse", [ Vector xs ] ->
      array_result (Array.init (Array.length xs) (fun i -> xs.(Array.length xs - 1 - i)))
  | ("grade" | "sort"), [ Vector xs ] ->
      allocate state at (Array.length xs);
      let pairs = Array.mapi (fun i x -> (i, x)) xs in
      Array.stable_sort (fun (_, a) (_, b) -> Z.compare (number at a) (number at b)) pairs;
      k
        (Vector
           (Array.map
              (fun (i, x) -> if name = "grade" then Num (Syntax.Nat, Z.of_int i) else x)
              pairs))
  | "sorted", [ Vector xs ] ->
      let good = ref true in
      for i = 1 to Array.length xs - 1 do
        if Z.gt (number at xs.(i - 1)) (number at xs.(i)) then good := false
      done;
      k (Bool !good)
  | "compress", [ Vector mask; Vector xs ] ->
      if Array.length mask <> Array.length xs then fail at "ShapeMismatch";
      let selected = ref [] in
      Array.iteri (fun i m -> if boolean at m then selected := xs.(i) :: !selected) mask;
      array_result (Array.of_list (List.rev !selected))
  | ("take" | "drop"), [ Num (_, n); Vector xs ] ->
      if Z.sign n < 0 || Z.gt n (Z.of_int (Array.length xs)) then fail at "BoundsError";
      let n = Z.to_int n in
      array_result
        (if name = "take" then Array.sub xs 0 n else Array.sub xs n (Array.length xs - n))
  | "concat", [ Vector xs; Vector ys ] ->
      if Array.length xs > state.limits.elements - Array.length ys then
        fail at "ResourceExhausted: concat size";
      allocate state at (Array.length xs + Array.length ys);
      k (Vector (Array.append xs ys))
  | "map", [ fn; Vector xs ] ->
      allocate state at (Array.length xs);
      let output = Array.make (Array.length xs) Unit in
      let rec loop i =
        More
          (fun () ->
            if i = Array.length xs then k (Vector output)
            else
              apply state at fn
                [ xs.(i) ]
                (fun value ->
                  output.(i) <- value;
                  loop (i + 1)))
      in
      loop 0
  | ("foldl" | "foldr" | "scanl"), [ fn; seed; Vector xs ] ->
      let n = Array.length xs in
      if name = "scanl" then allocate state at (n + 1);
      let output = if name = "scanl" then Array.make (n + 1) seed else [||] in
      let rec loop i acc =
        More
          (fun () ->
            if i = n then k (if name = "scanl" then Vector output else acc)
            else
              let args = if name = "foldr" then [ xs.(n - 1 - i); acc ] else [ acc; xs.(i) ] in
              apply state at fn args (fun value ->
                  if name = "scanl" then output.(i + 1) <- value;
                  loop (i + 1) value))
      in
      loop 0 seed
  | "sums", [ Vector xs ] ->
      allocate state at (Array.length xs);
      let s = Option.get (element typ) in
      k
        (Vector
           (Array.init (Array.length xs) (fun i ->
                reduction "+" (Num (s, Z.zero)) (Array.sub xs 0 (i + 1)) true)))
  | _ -> fail at ("unsupported runtime primitive " ^ name)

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

and block state env old stmts k finish =
  More
    (fun () ->
      match stmts with
      | [] -> finish ()
      | statement :: rest -> (
          let next env = block state env old rest k finish in
          match statement.operation with
          | Bind (b, x) ->
              eval state env old x (fun v ->
                  validate_local env statement.span b.typ v;
                  next (bind env b v))
          | Unpack (witness, b, x) ->
              eval state env old x (fun v ->
                  let xs = vector statement.span v in
                  next (bind (bind env witness (Num (Syntax.Nat, Z.of_int (Array.length xs)))) b v))
          | Set (b, x) ->
              eval state env old x (fun v ->
                  let cell = IntMap.find b.uid env in
                  validate_local env statement.span b.typ v;
                  (match (!cell, v) with
                  | Vector before, Vector after when Array.length before <> Array.length after ->
                      fail statement.span "ShapeMismatch"
                  | _ -> ());
                  cell := v;
                  next env)
          | Return x -> eval state env old x k
          | Assert x ->
              eval state env old x (fun v ->
                  if not (boolean statement.span v) then fail statement.span "AssertionFailed";
                  next env)
          | Eval x -> eval state env old x (fun _ -> next env)
          | Branch (c, a, b) ->
              eval state env old c (fun c ->
                  block state env old
                    (if boolean statement.span c then a else b)
                    k
                    (fun () -> next env))
          | Loop (c, _, _, body) ->
              let rec loop () =
                More
                  (fun () ->
                    eval state env old c (fun c ->
                        if boolean statement.span c then block state env old body k loop
                        else next env))
              in
              loop ()
          | Borrow (parent, cut, left, right, body) ->
              eval state env old cut (fun cut ->
                  let xs = vector statement.span (lookup env statement.span parent) in
                  let n = count statement.span (number statement.span cut) in
                  if n > Array.length xs then fail statement.span "BoundsError";
                  allocate state statement.span (Array.length xs);
                  let storage = Array.copy xs in
                  let a = { storage; lo = 0; hi = n; resource = parent.uid; active = true } in
                  let b =
                    { storage; lo = n; hi = Array.length xs; resource = parent.uid; active = true }
                  in
                  let child_env = bind (bind env left (Slice a)) right (Slice b) in
                  let restore () =
                    a.active <- false;
                    b.active <- false;
                    IntMap.find parent.uid env := Vector storage
                  in
                  block state child_env old body
                    (fun value ->
                      restore ();
                      k value)
                    (fun () ->
                      restore ();
                      next env))))

and invoke state at name args k =
  More
    (fun () ->
      let fn =
        match List.find_opt (fun f -> f.source.name = name) (Core.functions state.program) with
        | Some f -> f
        | None -> fail at ("unknown entry " ^ name)
      in
      if List.length args <> List.length fn.parameters then fail at "entry argument count mismatch";
      let dims = ref [] in
      List.iter2
        (fun (p : binding) v ->
          match p.typ with
          | Array (_, ds) ->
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
          | _ -> ())
        fn.parameters args;
      List.iter2 (fun (p : binding) v -> validate at !dims p.typ v) fn.parameters args;
      let env = List.fold_left2 bind IntMap.empty fn.parameters args in
      let env =
        List.fold_left
          (fun env (b : binding) -> bind env b (Num (Syntax.Nat, List.assoc b.uid !dims)))
          env fn.dimensions
      in
      let old = snapshot env in
      let rec preconditions = function
        | [] ->
            block state env old fn.body
              (fun value ->
                let result_dims =
                  match (fn.witness, value) with
                  | Some b, Vector xs -> (b.uid, Z.of_int (Array.length xs)) :: !dims
                  | _ -> !dims
                in
                validate fn.source.span result_dims fn.result.typ value;
                k value)
              (fun () -> k Unit)
        | condition :: rest ->
            eval state env old condition (fun v ->
                if not (boolean at v) then fail at "PreconditionFailed";
                preconditions rest)
      in
      preconditions fn.requires)

let drive state step =
  let rec loop = function
    | Done value -> value
    | More next ->
        if state.steps >= state.limits.steps then
          fail Diagnostic.nowhere "ResourceExhausted: step budget";
        state.steps <- state.steps + 1;
        loop (next ())
  in
  loop step

let run ?(limits = default_limits) admitted ~entry arguments =
  let state =
    { program = Core.checked admitted; limits; steps = 0; allocated = 0; handlers = [] }
  in
  try
    Ok (drive state (invoke state Diagnostic.nowhere entry arguments (fun value -> Done value)))
  with
  | Failure failure -> Error failure
  | Out_of_memory ->
      Error { at = Diagnostic.nowhere; message = "ResourceExhausted: host allocation" }

let eval_closed ?(limits = default_limits) admitted term =
  let state =
    { program = Core.checked admitted; limits; steps = 0; allocated = 0; handlers = [] }
  in
  try Ok (drive state (eval state IntMap.empty IntMap.empty term (fun value -> Done value)))
  with Failure failure -> Error failure
