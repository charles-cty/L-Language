type path = (int * bool) list
(** Static authority is relative to the generative identity of a binding. A fork is a proof of
    separation only inside the same tree. *)

type authority = Owner | Interval of int * path | Cell of bool * int * string list

let rec separate a b =
  match (a, b) with
  | (fork, x) :: xs, (other, y) :: ys when fork = other -> x <> y || separate xs ys
  | _ -> false

let address uid = function
  | Owner -> (uid, [])
  | Interval (root, path) -> (root, path)
  | Cell (_, root, _) -> (root, [])

let rec separate_cells a b =
  match (a, b) with
  | x :: xs, y :: ys when x = y -> separate_cells xs ys
  | x :: _, y :: _ -> not (String.starts_with ~prefix:"?" x || String.starts_with ~prefix:"?" y)
  | _ -> false

let disjoint (root, path) (other, rest) = root <> other || separate path rest

(** Small programs over an initialized prefix and its exclusive subranges. Conditions and writes
    refer to the already evaluated operands. *)
type guard = Fits | Larger | Initialized

type change = Initialize | Reallocate | Forget | Store | Broadcast
type answer = Unit | Flag of bool | Extent | Capacity | Snapshot | Load | Separate

type program =
  | Return of answer
  | Change of change * answer
  | If of guard * program * program
  | Check of guard * program

let rec writes field = function
  | Return _ -> false
  | Change (Reallocate, _) -> field = `Capacity
  | Change _ -> field = `Contents
  | If (_, a, b) -> writes field a || writes field b
  | Check (_, body) -> writes field body

(** All backends, including symbolic execution, use the same branch and publication order. The
    backend must implement each change atomically. *)
let rec run ~branch ~check ~change ~finish state =
  let run = run ~branch ~check ~change ~finish in
  function
  | Return result -> finish state result
  | Change (edit, result) -> finish (change state edit) result
  | If (test, yes, no) -> branch state test (fun state -> run state yes) (fun state -> run state no)
  | Check (test, next) -> check state test (fun state -> run state next)

type 'a allocation = {
  mutable data : 'a array;
  mutable used : int;
  mutable active : bool;
  mutable borrowed : bool;
}

type 'a interval = { storage : 'a array; lo : int; hi : int; resource : int; mutable active : bool }

let allocate capacity empty =
  { data = Array.make capacity empty; used = 0; active = true; borrowed = false }

let extent (v : 'a interval) = v.hi - v.lo
let prefix id a = { storage = a.data; lo = 0; hi = a.used; resource = id; active = true }

let split (v : 'a interval) n =
  if n < 0 || n > extent v then invalid_arg "invalid storage partition";
  ({ v with hi = v.lo + n }, { v with lo = v.lo + n })

let initialize a values =
  let n = Array.length values in
  Array.blit values 0 a.data a.used n;
  a.used <- a.used + n

let reallocate a ~allocate capacity =
  let next = allocate capacity in
  Array.blit a.data 0 next 0 a.used;
  a.data <- next

let forget a n =
  if n < 0 || n > a.used then invalid_arg "invalid initialization frontier";
  a.used <- n

let snapshot (v : 'a interval) = Array.sub v.storage v.lo (extent v)
let broadcast (v : 'a interval) x = Array.fill v.storage v.lo (extent v) x

(** A region-local location is the singleton specialization. Immutable environment slots have no
    storage identity or write authority. *)
type 'a slot = Value of 'a | Location of 'a allocation

let location x = Location { data = [| x |]; used = 1; active = true; borrowed = false }
let read = function Value x -> x | Location a -> a.data.(0)

let write slot x =
  match slot with
  | Location a when a.active && not a.borrowed -> a.data.(0) <- x
  | _ -> invalid_arg "write without exclusive authority"

type ('a, 'b) partition = Whole of 'b | Split of 'a * 'b * 'b | Focus of 'a * 'b

let partition v = function
  | Whole b -> [ (b, v) ]
  | Focus _ -> invalid_arg "a value reference requires a location"
  | Split (cut, l, r) ->
      let a, b = split v cut in
      [ (l, a); (r, b) ]
