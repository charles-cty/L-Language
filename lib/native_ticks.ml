open Lower

(* Move ticks across scalar declarations only. These expressions cannot fail,
   allocate, access the runtime context, or change a source location. The slow
   path keeps every tick and its exact failure location. *)
let simplify_function (fn : fn) =
  let rec total = function
    | Int _ | Text _ -> true
    | Id n -> n <> "ctx"
    | Field (Id n, "number") -> n <> "ctx"
    | Binary ((`Equal | `Lt | `Gt), a, b) -> total a && total b
    | Not x -> total x
    | Call ("l_bool", [ x ]) -> total x
    | Call ("l_unit", []) -> true
    | _ -> false
  in
  let tick = function Eval (Call ("l_tick_at", [ Id "ctx"; Text _ ])) -> true | _ -> false in
  let movable = function
    | Declare (("int64_t" | "size_t" | "bool" | "LValue"), _, Some x) -> total x
    | _ -> false
  in
  let flush pending =
    let ticks = List.filter tick pending in
    match List.rev ticks with
    | Eval (Call ("l_tick_at", [ context; last ])) :: _ when List.length ticks > 1 ->
        If (Not (Call ("l_try_ticks", [ context; int (List.length ticks); last ])), ticks, [])
        :: List.filter (fun s -> not (tick s)) pending
    | _ -> pending
  in
  let rec block pending = function
    | s :: rest when tick s || movable s -> block (s :: pending) rest
    | s :: rest -> flush (List.rev pending) @ (statement s :: block [] rest)
    | [] -> flush (List.rev pending)
  and statement = function
    | If (c, a, b) -> If (c, block [] a, block [] b)
    | While (c, body) -> While (c, block [] body)
    | For (i, n, body) -> For (i, n, block [] body)
    | Scope body -> Scope (block [] body)
    | s -> s
  in
  { fn with body = block [] fn.body }
