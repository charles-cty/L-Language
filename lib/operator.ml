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
  | `Add -> "add"
  | `All -> "all"
  | `Ancestor -> "ancestor"
  | `AncestorAt -> "ancestorAt"
  | `Any -> "any"
  | `BoolAnd -> "boolAnd"
  | `BoolNot -> "boolNot"
  | `BoolOr -> "boolOr"
  | `BufferCapacity -> "bufferCapacity"
  | `BufferLength -> "bufferLength"
  | `BufferReserve -> "bufferReserve"
  | `BufferTruncate -> "bufferTruncate"
  | `BufferValues -> "bufferValues"
  | `Compress -> "compress"
  | `Concat -> "concat"
  | `Drop -> "drop"
  | `Eq -> "eq"
  | `Fill -> "fill"
  | `Foldl -> "foldl"
  | `Foldr -> "foldr"
  | `Grade -> "grade"
  | `Independent -> "independent"
  | `Iota -> "iota"
  | `Map -> "map"
  | `Max -> "max"
  | `Maximum -> "maximum"
  | `Min -> "min"
  | `Minimum -> "minimum"
  | `Mul -> "mul"
  | `PermuteAxes -> "permuteAxes"
  | `Product -> "product"
  | `Rank -> "rank"
  | `RankOf -> "rankOf"
  | `Reshape -> "reshape"
  | `Reverse -> "reverse"
  | `Scanl -> "scanl"
  | `Scatter -> "scatter"
  | `Select -> "select"
  | `Shape -> "shape"
  | `Size -> "size"
  | `Sort -> "sort"
  | `Sorted -> "sorted"
  | `Sub -> "sub"
  | `Sum -> "sum"
  | `Sums -> "sums"
  | `Tabulate -> "tabulate"
  | `Take -> "take"
  | `ToInteger -> "toInteger"
  | `Transpose -> "transpose"
  | `TryAppend -> "tryAppend"
  | `Update -> "update"
  | `Values -> "values"
  | `ViewLength -> "viewLength"
  | `ViewWrite -> "viewWrite"
  | `Apply -> "apply"
  | `RankValue -> "rankValue"
  | `RankCallback -> "rankCallback"
  | `ViewAt -> "viewAt"

(* Every builtin reachable from source spelling. [name] gives the spelling. *)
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

let builtin_of_name spelling =
  if spelling = "length" then Some `Size
  else List.find_opt (fun builtin -> name builtin = spelling) builtins

let is_callback name =
  match builtin_of_name name with
  | Some
      ( `Add | `Sub | `Mul | `Max | `Min | `ToInteger | `Sum | `Product | `All | `Any | `Minimum
      | `Maximum | `Size | `Shape | `RankOf | `Sort | `Grade | `Sorted | `Reverse | `Transpose
      | `BoolNot | `Eq | `BoolAnd | `BoolOr ) ->
      true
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
