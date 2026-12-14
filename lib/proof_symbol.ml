type lifting = [ `Array_scalar | `Scalar_array | `Array_array ]
(** Logical heads distinct from source spellings and user names. *)

let lifting_name : lifting -> string = function
  | `Array_scalar -> "array-scalar"
  | `Scalar_array -> "scalar-array"
  | `Array_array -> "array-array"

type t =
  [ Operator.t
  | `ArrayCellEvidence
  | `ArrayEqualityRules
  | `Axis
  | `AxisPermutationRules
  | `Bound
  | `BufferState
  | `BufferStateRules
  | `CallbackRules
  | `CellRanks
  | `Defined
  | `Dimension
  | `ExistentialEvidence
  | `ExtremumEvidence
  | `ExtremumGoal
  | `If
  | `Index
  | `InductionHypothesis
  | `Lambda
  | `LoopFrame
  | `LoopInduction
  | `MatchResult
  | `MatchSum
  | `Old
  | `OrderingEvidence
  | `Projection
  | `Proof
  | `RankLiftingRules
  | `RankCellShape
  | `RankFrameShape
  | `ReshapeRules
  | `ReverseRules
  | `SameShape
  | `ScatterCoordinate
  | `ScatterCoordinates
  | `ScatterDistinct
  | `Segment
  | `SegmentFill
  | `SegmentReplace
  | `SegmentWrite
  | `SelectionIndex
  | `SelectionRules
  | `SumArm
  | `Tuple
  | `ValueShape
  | `ValueStructureRules
  | `Variant
  | `Vector
  | `ViewState
  | `ViewValue
  | `WriteRange
  | `Ok
  | `Err
  | `Pointwise of Operator.comparison * lifting
  | `Text of string
  | `Record of string
  | `Nominal of string
  | `Constructor of string
  | `Call of Core.function_id * int * Core.typ list
  | `Parameter of Core.typ
  | `Contract of Core.function_id
  | `Theorem of string
  | `Dependency of string ]

let name : t -> string = function
  | #Operator.t as op -> Operator.name op
  | `ArrayCellEvidence -> "array-cell-evidence"
  | `ArrayEqualityRules -> "array-equality-rules"
  | `Axis -> "axis"
  | `AxisPermutationRules -> "axis-permutation-rules"
  | `Bound -> "bound"
  | `BufferState -> "buffer-state"
  | `BufferStateRules -> "buffer-state-rules"
  | `CallbackRules -> "callback-rules"
  | `CellRanks -> "cell-ranks"
  | `Defined -> "defined"
  | `Dimension -> "dimension"
  | `ExistentialEvidence -> "existential-evidence"
  | `ExtremumEvidence -> "extremum-evidence"
  | `ExtremumGoal -> "extremum-goal"
  | `If -> "if"
  | `Index -> "index"
  | `InductionHypothesis -> "induction-hypothesis"
  | `Lambda -> "lambda"
  | `LoopFrame -> "loop-frame"
  | `LoopInduction -> "loop-induction"
  | `MatchResult -> "match-result"
  | `MatchSum -> "match-sum"
  | `Old -> "old"
  | `OrderingEvidence -> "ordering-evidence"
  | `Projection -> "projection"
  | `Proof -> "proof"
  | `RankLiftingRules -> "rank-lifting-rules"
  | `RankCellShape -> "rankCellShape"
  | `RankFrameShape -> "rankFrameShape"
  | `ReshapeRules -> "reshape-rules"
  | `ReverseRules -> "reverse-rules"
  | `SameShape -> "sameShape"
  | `ScatterCoordinate -> "scatterCoordinate"
  | `ScatterCoordinates -> "scatterCoordinates"
  | `ScatterDistinct -> "scatterDistinct"
  | `Segment -> "segment"
  | `SegmentFill -> "segmentFill"
  | `SegmentReplace -> "segmentReplace"
  | `SegmentWrite -> "segmentWrite"
  | `SelectionIndex -> "selection-index"
  | `SelectionRules -> "selection-rules"
  | `SumArm -> "sum-arm"
  | `Tuple -> "tuple"
  | `ValueShape -> "value-shape"
  | `ValueStructureRules -> "value-structure-rules"
  | `Variant -> "variant"
  | `Vector -> "vector"
  | `ViewState -> "view-state"
  | `ViewValue -> "view-value"
  | `WriteRange -> "writeRange"
  | `Ok -> "Ok"
  | `Err -> "Err"
  | `Pointwise (op, lifting) ->
      Printf.sprintf "pointwise:%s:%s" (lifting_name lifting) (Operator.name op)
  | `Text s -> "string:" ^ s
  | `Record s -> "record:" ^ s
  | `Nominal s -> "type:" ^ s
  | `Constructor s -> "constructor:" ^ s
  | `Call (name, site, types) ->
      if site >= 0 then Printf.sprintf "call:%s:%d" name.spelling site
      else
        Printf.sprintf "observe:%s:%s" name.spelling
          (String.concat ";" (List.map Core.type_name types))
  | `Parameter typ -> "parameter:" ^ Core.type_name typ
  | `Contract s -> "contract:" ^ s.spelling
  | `Theorem s -> "theorem:" ^ s
  | `Dependency s -> s
