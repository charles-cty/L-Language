# Coordinate scatter

`scatter(input,indices,values)` returns an array with selected elements replaced.
The result retains the input's rank, dimensions, and element type. All inputs
have value semantics. No mutable permission is created.

```text
let matrix=reshape([2,3],[3,7,11,13,17,19])
let result=scatter(matrix,[(1,0),(0,2)],[23,29])
```

The result is `reshape([2,3],[3,7,29,23,17,19])`. Both axes matter. `(1,0)`
selects the first element of the second row; `(0,2)` selects the last element
of the first row. A coordinate that crosses an axis bound fails even when its
unchecked linear offset would point inside the array.

## Index and replacement shapes

The input rank fixes the coordinate type:

| Input rank | Coordinate type | Example |
|---|---|---|
| Zero | `()` | `()` |
| One | Nat | `2` |
| Two or more | Product of Nat values, one per axis | `(1,0)` |

`indices` is an array of these coordinates. Its rank and dimensions describe
the collection of updates. `values` has exactly the same collection shape and
the input's element type. These collection axes are independent of the target
axes. Collection elements are paired in row-major order.

```text
let coordinates:Array[(Nat,Nat),2,1]=reshape([2,1],[(0,2),(1,0)])
let replacements:Array[I64,2,1]=reshape([2,1],[7,11])
let result=scatter(reshape([2,3],[1,2,3,4,5,6]),coordinates,replacements)
```

The result is `reshape([2,3],[1,2,7,11,5,6])`. Equal element counts do not
establish collection-shape equality: `[2,1]` and `[1,2]` differ. Empty collection
shapes also retain their axes, so `[0,2]` and `[0,3]` differ.

A rank-zero collection requests one update. A collection with a zero extent
requests none and returns an equal copied input. A rank-zero target contains
one element, so at most one distinct unit coordinate can select it. A target
with an empty axis accepts only an empty update collection.

## Checks and failure order

Arguments execute from left to right. Their own arithmetic, access, shape,
and allocation failures remain observable. After argument evaluation, scatter:

1. Checks each replacement's declared element shapes.
2. Checks the index and replacement collection shapes.
3. Checks every coordinate against every target axis.
4. Rejects duplicate target positions with `DomainError: duplicate scatter index`.
5. Allocates a result and copies input elements, then applies the replacements.

All coordinate bounds are checked before uniqueness. A later out-of-range
coordinate takes precedence over an earlier duplicate. No result allocation
occurs before these domain checks. Allocation-budget tests cover the last
failing and first successful result-allocation limits.

Native offset computation uses the same axis checks as `update`. Shape
constructors already check the target's dimension product; valid coordinate
accumulation stays within that product. The native uniqueness loop compares
checked row-major offsets and uses the execution step budget. Its current
comparison cost is quadratic in the update count. The interpreter uses a
checked offset table. Backend step counts can differ.

## Elements and lifetime

Replacements can be records, sums, products, nested arrays, and immutable
closures through [general value arrays](value-arrays.md). Each active payload
retains its shape guards. Replacing an array element cannot bypass the inner
array's fixed dimensions.

The result initially shares immutable values in the current arena. Publishing
it across a region or function boundary copies its elements and shape metadata
to the destination arena. Closure captures remain valid after the construction
region exits. Earlier snapshots retain the original values. Failed checks and
allocation follow the existing arena cleanup path.

## Proof rules

The verifier retains scatter's shape and element-domain obligations before it
uses a length, shape, selected-element, or frame rule. Explicit coordinate
collections generate per-axis bounds and pairwise separation obligations.
Distinct coordinates can differ on any axis. A zero-axis coordinate has no
component that could distinguish it from a second zero-axis coordinate.

For known collections, indexing the result at an updated coordinate gives its
corresponding replacement. A coordinate established distinct from every update retains
its original element. Symbolic coordinate separation can use scalar solver
facts on individual axes. Multidimensional and rank-zero specification accesses
have coordinate-domain checks. Shape rules do not make an invalid scatter
defined. General quantified scatter induction and arbitrary symbolic
collections remain open.

Reports use [the current rules](implementation-status.md#proof-rules). Replay checks the source artifact and rule version,
then reruns the trusted verifier. Runtime checks remain enabled. Lean/Rocq
semantic mechanization remains deferred.

Run [scatter.l](../examples/scatter.l) from the repository root:

```sh
dune exec lc -- run examples/scatter.l
dune exec lc -- prove examples/scatter.l
dune exec lc -- build examples/scatter.l --sanitize -o _build/scatter
_build/scatter
```

[scatter.ml](../tests/scatter.ml) checks target and collection ranks, asymmetric
coordinates, duplicate/bounds ordering, empty axes, structured payloads,
allocation limits, region and closure lifetimes, CLI adapters, proof domains,
replay, and independent matrix/collection-shape models. Native cases run under
ASan and UBSan.
