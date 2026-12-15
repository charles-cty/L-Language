type comparison = [ `Lt | `Le | `Gt | `Ge ]
(** Closed operator families shared by source syntax, checked Core and execution. Names are
    interpreted once at the source boundary. *)

type numeric = [ comparison | `Plus | `Minus | `Times | `Divide ]
type eager = [ numeric | `Equal | `NotEqual | `Iff ]
type binary = [ eager | `And | `Or | `Implies ]
type pointwise_builtin = [ `Max | `Min | `Add | `Sub | `Mul | `Eq | `BoolAnd | `BoolOr ]
type lifted = [ numeric | pointwise_builtin ]
type unary = [ `Minus | `Not ]
type quantifier = [ `Exists | `Forall ]

type builtin =
  [ pointwise_builtin
  | `All
  | `Ancestor
  | `AncestorAt
  | `Any
  | `BoolNot
  | `BufferCapacity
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
  | `Grade
  | `Independent
  | `Iota
  | `Map
  | `Maximum
  | `Minimum
  | `PermuteAxes
  | `Product
  | `Rank
  | `RankOf
  | `Reshape
  | `Reverse
  | `Scanl
  | `Scatter
  | `Select
  | `Shape
  | `Size
  | `Sort
  | `Sorted
  | `Sum
  | `Sums
  | `Tabulate
  | `Take
  | `ToInteger
  | `Transpose
  | `TryAppend
  | `Update
  | `Values
  | `ViewLength
  | `ViewWrite ]

type primitive = [ builtin | `Apply | `RankValue | `RankCallback | `ViewAt ]
type t = [ binary | unary | quantifier | primitive ]

(** Everything the passes need to know about a builtin beyond its type. The table below is
    the single place to add a primitive: the checker reads [arity] and [total], the source
    boundary reads [spelling] and [callback]. Each backend still supplies its own rule,
    because a type rule, an evaluation and a C call are genuinely different things. *)
type descriptor = {
  spelling : string;
  arity : int;
  callback : bool;
      (** The name may stand in function position, as in [map(sum, xs)]. *)
  total : bool;
      (** Observed values and a bounded result, so a [map] callback may use it. *)
}

let describe : builtin -> descriptor = function
  | `Add -> { spelling = "add"; arity = 2; callback = true; total = false }
  | `All -> { spelling = "all"; arity = 1; callback = true; total = false }
  | `Ancestor -> { spelling = "ancestor"; arity = 3; callback = false; total = false }
  | `AncestorAt -> { spelling = "ancestorAt"; arity = 3; callback = false; total = false }
  | `Any -> { spelling = "any"; arity = 1; callback = true; total = false }
  | `BoolAnd -> { spelling = "boolAnd"; arity = 2; callback = true; total = true }
  | `BoolNot -> { spelling = "boolNot"; arity = 1; callback = true; total = true }
  | `BoolOr -> { spelling = "boolOr"; arity = 2; callback = true; total = true }
  | `BufferCapacity -> { spelling = "bufferCapacity"; arity = 1; callback = false; total = false }
  | `BufferLength -> { spelling = "bufferLength"; arity = 1; callback = false; total = false }
  | `BufferReserve -> { spelling = "bufferReserve"; arity = 2; callback = false; total = false }
  | `BufferTruncate -> { spelling = "bufferTruncate"; arity = 2; callback = false; total = false }
  | `BufferValues -> { spelling = "bufferValues"; arity = 1; callback = false; total = false }
  | `Compress -> { spelling = "compress"; arity = 2; callback = false; total = false }
  | `Concat -> { spelling = "concat"; arity = 2; callback = false; total = false }
  | `Drop -> { spelling = "drop"; arity = 2; callback = false; total = false }
  | `Eq -> { spelling = "eq"; arity = 2; callback = true; total = true }
  | `Fill -> { spelling = "fill"; arity = 2; callback = false; total = false }
  | `Foldl -> { spelling = "foldl"; arity = 3; callback = false; total = false }
  | `Foldr -> { spelling = "foldr"; arity = 3; callback = false; total = false }
  | `Grade -> { spelling = "grade"; arity = 1; callback = true; total = false }
  | `Independent -> { spelling = "independent"; arity = 2; callback = false; total = false }
  | `Iota -> { spelling = "iota"; arity = 1; callback = false; total = false }
  | `Map -> { spelling = "map"; arity = 2; callback = false; total = false }
  | `Max -> { spelling = "max"; arity = 2; callback = true; total = true }
  | `Maximum -> { spelling = "maximum"; arity = 1; callback = true; total = false }
  | `Min -> { spelling = "min"; arity = 2; callback = true; total = true }
  | `Minimum -> { spelling = "minimum"; arity = 1; callback = true; total = false }
  | `Mul -> { spelling = "mul"; arity = 2; callback = true; total = false }
  | `PermuteAxes -> { spelling = "permuteAxes"; arity = 2; callback = false; total = false }
  | `Product -> { spelling = "product"; arity = 1; callback = true; total = false }
  | `Rank -> { spelling = "rank"; arity = 2; callback = false; total = false }
  | `RankOf -> { spelling = "rankOf"; arity = 1; callback = true; total = true }
  | `Reshape -> { spelling = "reshape"; arity = 2; callback = false; total = false }
  | `Reverse -> { spelling = "reverse"; arity = 1; callback = true; total = false }
  | `Scanl -> { spelling = "scanl"; arity = 3; callback = false; total = false }
  | `Scatter -> { spelling = "scatter"; arity = 3; callback = false; total = false }
  | `Select -> { spelling = "select"; arity = 3; callback = false; total = false }
  | `Shape -> { spelling = "shape"; arity = 1; callback = true; total = true }
  | `Size -> { spelling = "size"; arity = 1; callback = true; total = true }
  | `Sort -> { spelling = "sort"; arity = 1; callback = true; total = false }
  | `Sorted -> { spelling = "sorted"; arity = 1; callback = true; total = false }
  | `Sub -> { spelling = "sub"; arity = 2; callback = true; total = false }
  | `Sum -> { spelling = "sum"; arity = 1; callback = true; total = false }
  | `Sums -> { spelling = "sums"; arity = 1; callback = false; total = false }
  | `Tabulate -> { spelling = "tabulate"; arity = 2; callback = false; total = false }
  | `Take -> { spelling = "take"; arity = 2; callback = false; total = false }
  | `ToInteger -> { spelling = "toInteger"; arity = 1; callback = true; total = true }
  | `Transpose -> { spelling = "transpose"; arity = 1; callback = true; total = false }
  | `TryAppend -> { spelling = "tryAppend"; arity = 2; callback = false; total = false }
  | `Update -> { spelling = "update"; arity = 3; callback = false; total = false }
  | `Values -> { spelling = "values"; arity = 1; callback = false; total = false }
  | `ViewLength -> { spelling = "viewLength"; arity = 1; callback = false; total = false }
  | `ViewWrite -> { spelling = "viewWrite"; arity = 3; callback = false; total = false }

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
  | `Apply -> "apply"
  | `RankValue -> "rankValue"
  | `RankCallback -> "rankCallback"
  | `ViewAt -> "viewAt"

(* Every builtin reachable from source spelling. *)
let builtins : builtin list =
  [
    `Add; `All; `Ancestor; `AncestorAt; `Any; `BoolAnd;
    `BoolNot; `BoolOr; `BufferCapacity; `BufferLength; `BufferReserve; `BufferTruncate;
    `BufferValues; `Compress; `Concat; `Drop; `Eq; `Fill;
    `Foldl; `Foldr; `Grade; `Independent; `Iota; `Map;
    `Max; `Maximum; `Min; `Minimum; `Mul; `PermuteAxes;
    `Product; `Rank; `RankOf; `Reshape; `Reverse; `Scanl;
    `Scatter; `Select; `Shape; `Size; `Sort; `Sorted;
    `Sub; `Sum; `Sums; `Tabulate; `Take; `ToInteger;
    `Transpose; `TryAppend; `Update; `Values; `ViewLength; `ViewWrite;
  ]

(* [length] is the historical spelling of [size] and the only alias. *)
let builtin_of_name spelling =
  if spelling = "length" then Some `Size
  else List.find_opt (fun builtin -> (describe builtin).spelling = spelling) builtins

let is_callback name =
  match builtin_of_name name with Some builtin -> (describe builtin).callback | None -> false

let total_primitive : primitive -> bool = function
  | #builtin as builtin -> (describe builtin).total
  | _ -> false

type file = [ `Read | `Write | `TryRead | `TryWrite ]

let file_of_name : string -> file option = function
  | "read" -> Some `Read
  | "write" -> Some `Write
  | "tryRead" -> Some `TryRead
  | "tryWrite" -> Some `TryWrite
  | _ -> None

let file_name : file -> string = function
  | `Read -> "read"
  | `Write -> "write"
  | `TryRead -> "tryRead"
  | `TryWrite -> "tryWrite"

let recoverable : file -> bool = function `TryRead | `TryWrite -> true | `Read | `Write -> false
