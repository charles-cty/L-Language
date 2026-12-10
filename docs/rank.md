# Cell and frame lifting

`rank(f,ranks)(arguments)` applies a pure callback to trailing cells. It uses
one nonnegative constant rank per argument. Unary calls use `rank(f,r)(x)`;
multiple arguments use a rank product, for example `rank(sub,(0,0))(x,y)`.
The parser resolves the ordinary `rank` binding before selecting this rule.
Local functions can shadow `rank` and the callback primitive names.

## Shape rule

For each argument, split its shape into a leading frame and r trailing cell
axes. Cell rank 0 passes an element value. A non-array argument has an empty frame
and cell rank 0. A rank-zero array also supplies one element value. Positive
cell ranks pass array values with exactly those trailing axes.

All nonempty frames must match. Empty frames replicate the same cell over the
common frame. Other broadcasting is explicit. Runtime frame equality checks
remain when source dimensions do not establish equality statically.

```text
let rows:I64[2,3]=reshape([2,3],[1,3,9,2,5,10])
let rowSums=rank(sum,1)(rows)
let shifted=rank(add,(1,0))(rows,rowSums)
```

`rowSums` is `[13,17]`. `shifted` is
`reshape([2,3],[14,16,22,19,22,27])`. The addition callback takes one vector
cell and one scalar cell for each row. In `rank(add,(1,1))(rows,[1,2,3])`, the
second argument has an empty frame and is reused for each row. Cells execute in
row-major frame order. Function position and arguments evaluate before the
lifting operation, from left to right.

The result frame is followed by the callback result's cell axes. Non-array results
have no result cell axes. With an empty frame shape, a non-array callback result
is a value of that type. An array result with shape `[]` remains a rank-zero array.
The execution Core retains explicit cell ranks. This distinguishes a nested
array element at cell rank zero from a positive-rank cell. See
[value arrays](value-arrays.md) for structured elements and nested-array examples.

The callback must have a uniform result shape available before execution.
Array result dimensions can be constants or immutable outer Nat bindings.
Input-dependent result lengths need an existential or segmented representation
and are rejected by this lifting rule. Explicit callback parameter shapes are
checked against the trailing axes, even when the frame has zero cells.

An empty frame extent means no callback calls. The result shape still comes
from its interface. `rank(reverse,1)` maps shape `[0,3]` to `[0,3]` without
calling reverse; it maps shape `[2,0]` to `[2,0]` through two empty vector cells.
`rank(sum,1)` on `[2,0]` gives two zero sums. With shape `[0,0]`, `rank(minimum,1)`
returns an empty vector without a callback. With shape `[1,0]`, it reports the
empty-extremum failure.

## Callback interfaces and execution

Callbacks can be explicit lambdas, named pure functions, supported standard
bindings, or pure function values. Named functions use their declared result
shape after dimension substitution. A named function's preconditions still
require admission evidence. External effects and mutable captures are rejected.
Runtime arithmetic, bounds, shape, and allocation failures remain observable.
Rank does not change the direction of a callback's reduction. In particular,
`sum` remains its checked right fold.

The interpreter uses the normalized callback body and its immutable captures.
It executes through the trampoline. The native backend accepts literal
callbacks, wrappers for named functions/standard operations, and pure closure
values through the [closure ABI](closures.md). Separately stored rank-polymorphic
derived functions still need further implementation. The current source form
applies the derived operation immediately, with fixed argument ranks at each call.

The dedicated row-sum Core/runtime path has been removed. `rank(sum,1)` uses
the same cell extraction, callback application, shape checks, and result
assembly as other callbacks.

## Storage and failures

The output allocation precedes callbacks. Input cells are read-only logical
subvalues; no mutable permission is issued. Native cell descriptors reference
valid input storage, and zero-length cells avoid pointer arithmetic on null.
Each native callback has a scratch arena. Its completed result is copied into
the output arena before scratch cleanup. This includes strings and owned array
metadata. A callback failure publishes no partial result and unwinds active
arenas.

The logical element budget charges output elements and all explicit callback
allocations. Input cell extraction and shape metadata are uncharged. Native
representation copies follow the destination-copy policy and can still fail
on physical allocation. Scalar results with no frame need no output-element
allocation. A zero-sized result cell can have a nonempty frame; every required
callback still executes. Frame size and output size each need a checked product.

## Evidence and tests

The relational projection exports callback targets and one abstract argument
per cell parameter. It preserves unknown effects for open higher-order
parameters and never enumerates runtime frames.

The trusted verifier supports rank identity value laws. Cell-shape obligations
remain separate from value simplification. A fixed cell width of 2 can use a
proved outer `n==2`; without that condition, the specification remains
unproved. Scalar identity over a rank-zero input produces a scalar and cannot
be equated with the original array. Reports use rule version `l-rules-16`.
General rank induction and callback behavioral contracts remain open.

[rank.ml](../tests/rank.ml) compares interpreter and sanitized native outcomes
with explicit expected values and failures. Independent matrix/vector models
cover sum, reversal, subtraction with empty-frame replication, nested rank, and
per-cell transposition. A native test limits address space to 64 MiB and requires
callback scratch reclamation across 128 large temporary allocations. Shape,
permission, domain, and old-rule replay checks remain in the broader suite.
These checks leave the frontend, shape elaboration, callback implementation,
copying, and cleanup lowering in the trusted implementation base.
