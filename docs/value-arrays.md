# Arrays of value types

`Array[T,d0,...]` declares a fixed-rank array. The first argument is the element
type and each remaining argument is an axis length. `Array[T]` has rank zero
and contains one element. `Array[T,0]` is a vector with no elements.

Dimensions use nonnegative constants or stable `Nat` bindings. In
`fun copy[T,n:Nat](xs:Array[T,n]) => (r:Array[T,n])`, the argument supplies `n`
and the result has the same length. A function that determines a length during
execution can declare `=> exists k:Nat. (r:Array[T,k])`. `Bytes` denotes a `Nat`
vector of runtime length.

The element type can be a scalar, string, product, record, generic sum, Result,
pure function, or another array:

```text
record Point do x:I64,y:I64 end
type Option[A] = None | Some(A)

fun main() => (result:Array[Option[Point],3]) do
    return [Some(Point{x=3,y=7}),None,Some(Point{x=11,y=13})]
end
```

Literals execute elements from left to right. An annotation, parameter, field,
or return type supplies expected element types to nested constructors. Empty
literals need that context. A nonempty literal without a context uses its first
element's type and checks the remaining elements against it.

## Operations

Indexing and gather preserve element types. Multidimensional indexing uses a
coordinate product; rank-zero indexing uses unit. The following operations
also preserve general element values: reshape, transpose, axis permutation,
reverse, stable compression, take/drop, concatenation, update, and vector-index
scatter. Numeric ordering and arithmetic remain restricted to their scalar
domains. Structural equality requires comparable element types; arrays of
functions have no equality operation.

`map` can consume and produce structured values. Its existing pure-total
callback check remains in force. Construction shape obligations must follow
from the callback's declared input types. `tabulate` can produce structured
values and keeps its checked sequential callback semantics. Both receive a
result element context from the surrounding array type. Fold accumulators and
`scanl` results can also use value types. Callback argument and result shape
guards apply to each executed iteration.

```text
let points:Array[Point,2]=[Point{x=3,y=7},Point{x=11,y=13}]
let values=map(fun(point:Point)=>point.y,points)
let changed=update(points,0,Point{x=17,y=19})
```

The checked Core now has `Array` of an element type and dimensions. It has no
separate scalar-array type. Both backends use this representation. Generic sum
substitution, module interfaces, CLI adapters, and captured type dimensions
recurse through array elements.

## Nested arrays and cell rank

`Array[Array[Nat,2],3]` contains three array values. `Array[Nat,3,2]` contains six Nat
elements in one rank-two array. Their shapes and indexing operations differ.
An explicit context such as `Array[Bytes,2]` can hold Nat vectors with different
runtime lengths. Their dynamic lengths remain checked when passed to a
fixed-shape interface.

Rank zero passes one element value to a callback, including when that element
is itself an array:

```text
let rows:Array[Array[Nat,2],2]=[[3,7],[11,13]]
let lengths=rank(fun(row:Array[Nat,2])=>size(row),0)(rows)
let matrix=rank(fun(row:Array[Nat,2])=>row,0)(rows)
```

`lengths` is `[2,2]`. `matrix` has type `Array[Nat,2,2]`: rank lifting appends the
callback result's cell axes to its frame. The normalized execution Core retains
the explicit cell ranks. Callback parameter types alone cannot distinguish an
array-valued element from a positive-rank cell. An empty frame still supplies
the result element type and shape without callback calls.

## Shapes and storage

The interpreter and native backend check outer axes and each contained value's
declared shapes. An empty array performs no element access. Native shape loops
use the checked flattened element count and retain zero-sized-array rules.
Result and sum elements check only active payloads. Function elements retain
their shape guards when called.

Function and record dimension binders still need an array-shape witness outside
optional payloads and array elements. A separate parameter can supply a shared
dimension for nested arrays. This permits calls with empty outer arrays while
preserving a usable dimension value. Element types participate in call
substitution, but their runtime contents are not the sole source of a binder.

Arrays have value semantics. Updates preserve earlier snapshots. A region or
function result promotes every contained value into its destination arena,
including nested shapes and closure captures. Native copies retain their
checked depth limit. Construction initializes every published element, and
allocation failure follows normal arena cleanup. The logical budget charges
the outer slots plus allocations from each element expression.

SCI rejects permissions stored in arrays. Split borrows and scoped buffers
currently accept scalar-element arrays; general resource containers still need
their ownership rules. Recursive ADTs remain open. [Coordinate scatter](scatter.md)
now accepts unit, Nat, and product-coordinate collections of arbitrary fixed rank.

## Proofs and tests

Array literals retain evaluation and element-shape obligations in contract
expressions. Projection of known record arrays reduces through the existing
gather and field rules. Scalar indexing into an array of arrays keeps the
element's length; the vector-gather length rule requires an array index. Rank
identity rules retain explicit cell ranks, so lifting an array-valued element
cannot silently equate nested and flattened arrays.

[Value-array extensionality](value-array-proofs.md) now checks outer shapes
and recursively proves comparable record, product, Result/sum, and nested array
elements equal. Record-map laws and field observations use these finite rules.

Reports use [the current rules](implementation-status.md#proof-rules). Replay reruns the trusted verifier and checks the source
artifact and rule version. General ADT-array induction remains open. Lean/Rocq
semantic mechanization remains deferred.

Run [value_arrays.l](../examples/value_arrays.l) from the repository root:

```sh
dune exec lc -- run examples/value_arrays.l
dune exec lc -- build examples/value_arrays.l --sanitize -o _build/value-arrays
_build/value-arrays
```

[value_arrays.ml](../tests/value_arrays.ml) compares both backends, checks
evaluation order, nested shapes, empty and rank-zero arrays, rank boundaries,
closures, regions, immutable snapshots, allocation boundaries, module and CLI
types, proof replay, and independent structured update/filter/index models.
Native cases use ASan and UBSan.
