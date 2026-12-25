type comparison = [ `Lt | `Le | `Gt | `Ge ]
(** Closed operator families shared by source syntax, checked Core and execution. Names are
    interpreted once at the source boundary. *)

type numeric = [ comparison | `Plus | `Minus | `Times | `Divide ]
type eager = [ numeric | `Equal | `NotEqual | `Iff ]
type binary = [ eager | `And | `Or | `Implies ]
type lifted = numeric
type unary = [ `Minus | `Not ]
type quantifier = [ `Exists | `Forall ]

type builtin =
  [ `BufferCapacity
  | `BufferLength
  | `BufferReserve
  | `BufferTruncate
  | `BufferValues
  | `Compress
  | `Concat
  | `Drop
  | `Fill
  | `Foldl
  | `Foldr
  | `Independent
  | `Iota
  | `PermuteAxes
  | `Rank
  | `RankOf
  | `Reshape
  | `Scanl
  | `Scatter
  | `Shape
  | `Size
  | `Tabulate
  | `Take
  | `Transpose
  | `TryAppend
  | `Update
  | `Values
  | `ViewLength
  | `ViewWrite ]

type primitive =
  [ builtin
  | `ToInteger
  | `CheckedNat
  | `Apply
  | `RankValue
  | `RankCallback
  | `ViewAt
  | `StorePush
  | `StoreTake
  | `StoreSize
  | `DropOwned
  | `RefRead
  | `RefWrite
  | `RefBorrow ]
(* References are internal operations. Source uses ordinary reads and writes. *)

type t = [ binary | unary | quantifier | primitive ]

type descriptor = {
  spelling : string;
  arity : int;
  callback : bool;  (** The name may stand in function position, as in [map(sum, xs)]. *)
}
(** Everything the passes need to know about a builtin beyond its type. The table below is the
    single place to add a primitive: the checker reads [arity], the source boundary reads [spelling]
    and [callback]. Each backend still supplies its own rule, because a type rule, an evaluation and
    a C call are genuinely different things. *)

let describe : builtin -> descriptor = function
  | `BufferCapacity -> { spelling = "bufferCapacity"; arity = 1; callback = false }
  | `BufferLength -> { spelling = "bufferLength"; arity = 1; callback = false }
  | `BufferReserve -> { spelling = "bufferReserve"; arity = 2; callback = false }
  | `BufferTruncate -> { spelling = "bufferTruncate"; arity = 2; callback = false }
  | `BufferValues -> { spelling = "bufferValues"; arity = 1; callback = false }
  | `Compress -> { spelling = "compress"; arity = 2; callback = false }
  | `Concat -> { spelling = "concat"; arity = 2; callback = false }
  | `Drop -> { spelling = "drop"; arity = 2; callback = false }
  | `Fill -> { spelling = "fill"; arity = 2; callback = false }
  | `Foldl -> { spelling = "foldl"; arity = 3; callback = false }
  | `Foldr -> { spelling = "foldr"; arity = 3; callback = false }
  | `Independent -> { spelling = "independent"; arity = 2; callback = false }
  | `Iota -> { spelling = "iota"; arity = 1; callback = false }
  | `PermuteAxes -> { spelling = "permuteAxes"; arity = 2; callback = false }
  | `Rank -> { spelling = "rank"; arity = 2; callback = false }
  | `RankOf -> { spelling = "rankOf"; arity = 1; callback = true }
  | `Reshape -> { spelling = "reshape"; arity = 2; callback = false }
  | `Scanl -> { spelling = "scanl"; arity = 3; callback = false }
  | `Scatter -> { spelling = "scatter"; arity = 3; callback = false }
  | `Shape -> { spelling = "shape"; arity = 1; callback = true }
  | `Size -> { spelling = "size"; arity = 1; callback = true }
  | `Tabulate -> { spelling = "tabulate"; arity = 2; callback = false }
  | `Take -> { spelling = "take"; arity = 2; callback = false }
  | `Transpose -> { spelling = "transpose"; arity = 1; callback = true }
  | `TryAppend -> { spelling = "tryAppend"; arity = 2; callback = false }
  | `Update -> { spelling = "update"; arity = 3; callback = false }
  | `Values -> { spelling = "values"; arity = 1; callback = false }
  | `ViewLength -> { spelling = "viewLength"; arity = 1; callback = false }
  | `ViewWrite -> { spelling = "viewWrite"; arity = 3; callback = false }

let binary_of_token : string -> binary option = function
  | "<" -> Some `Lt
  | "<=" -> Some `Le
  | ">" -> Some `Gt
  | ">=" -> Some `Ge
  | "+" -> Some `Plus
  | "-" -> Some `Minus
  | "*" -> Some `Times
  | "/" -> Some `Divide
  | "==" -> Some `Equal
  | "!=" -> Some `NotEqual
  | "and" -> Some `And
  | "or" -> Some `Or
  | "implies" -> Some `Implies
  | "iff" -> Some `Iff
  | _ -> None

let name : [< t ] -> string = function
  | #builtin as builtin -> (describe builtin).spelling
  | `ToInteger -> "toInteger"
  | `Lt -> "<"
  | `Le -> "<="
  | `Gt -> ">"
  | `Ge -> ">="
  | `Plus -> "+"
  | `Minus -> "-"
  | `Times -> "*"
  | `Divide -> "/"
  | `Equal -> "=="
  | `NotEqual -> "!="
  | `And -> "and"
  | `Or -> "or"
  | `Implies -> "implies"
  | `Iff -> "iff"
  | `Not -> "not"
  | `Exists -> "exists"
  | `Forall -> "forall"
  | `CheckedNat -> "$nat"
  | `Apply -> "apply"
  | `RankValue -> "rankValue"
  | `RankCallback -> "rankCallback"
  | `ViewAt -> "viewAt"
  | `StorePush -> "storePush"
  | `StoreTake -> "storeTake"
  | `StoreSize -> "storeSize"
  | `DropOwned -> "drop"
  | `RefBorrow -> "$borrow"
  | `RefRead -> "$read"
  | `RefWrite -> "$write"

(* Every builtin reachable from source spelling. *)
let builtins : builtin list =
  [
    `BufferCapacity;
    `BufferLength;
    `BufferReserve;
    `BufferTruncate;
    `BufferValues;
    `Compress;
    `Concat;
    `Drop;
    `Fill;
    `Foldl;
    `Foldr;
    `Independent;
    `Iota;
    `PermuteAxes;
    `Rank;
    `RankOf;
    `Reshape;
    `Scanl;
    `Scatter;
    `Shape;
    `Size;
    `Tabulate;
    `Take;
    `Transpose;
    `TryAppend;
    `Update;
    `Values;
    `ViewLength;
    `ViewWrite;
  ]

let builtin_of_name spelling =
  List.find_opt (fun builtin -> (describe builtin).spelling = spelling) builtins

let is_callback name =
  match builtin_of_name name with Some builtin -> (describe builtin).callback | None -> false
