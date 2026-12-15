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
let rows:Array[I64,2,3]=reshape([2,3],[1,3,9,2,5,10])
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

[Structured result proofs](structured-rank.md) now connect literal record,
product, Result/sum, and structured-array callbacks with their cell/frame
equations and complete source domains.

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
values through the [closure ABI](closures.md). A derived value can also be saved,
passed, returned, captured, or stored in a value aggregate. Its cell interface is
fixed; each call supplies its own frame rank and extents.

## Stored derived values

`Ranked[callback_type,ranks]` specifies a derived value. It has one constant
nonnegative cell rank per callback parameter. Multiple interface ranks use
commas; construction uses a rank product:

```text
let subtract:Ranked[fn(I64, I64) -> I64,0,0]=rank(sub,(0,0))
let scalar=subtract(20,3)
let vector=subtract(20,[2,7,11])
let matrix=subtract(reshape([2,2],[9,13,17,23]),2)
let lengths:Ranked[fn(Bytes) -> Nat,1]=rank(size,1)
```

The same `subtract` value accepts scalar, vector, matrix, and higher-rank
frames. `Bytes` supplies a vector cell with a dynamic extent, so `lengths`
accepts different row widths on separate calls. Positive cell ranks need an
array parameter with exactly that many axes. Rank zero retains the parameter's
value type, including nested-array elements.

Typed lambdas and monomorphic named functions supply enough information to
infer the interface. Stored standard bindings and generic named functions need
an expected `Ranked` type. Immediate `rank(f,r)(args)` can instead infer the
callback interface from its arguments. Local declarations still shadow standard
names. `Ranked` is a reserved built-in type name.

Generic functions can accept and return `Ranked[fn(A) -> A,0]` values. Dimension
parameters can occur in cell interfaces when ordinary array parameters supply
their runtime witnesses. Modules check these interfaces with the same renamed
type/dimension binders as other generic interfaces. See
[ranked_values.l](../examples/ranked_values.l) for a returned closure and a
generic frame-shaped caller.

Construction evaluates the callback expression once and retains that immutable
closure. Calls evaluate the derived value and arguments from left to right,
then perform the ordinary cell/frame checks. The two backends reuse the closure
representation and existing rank execution. Region exit promotes captured
values through the ordinary closure copy rules. Construction adds no array
allocation beyond the callback expression's own allocations.

Frame ranks are polymorphic at each use. Cell ranks remain source constants.
Dynamic cell-rank arguments, quantified rank binders, and input-dependent result
lengths require further type and execution rules. An array-valued result needs
constant axes or stable Nat witnesses in the call's scope; a hidden dimension
inside a returned closure cannot supply that interface witness.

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

The trusted verifier supports literal callbacks with numeric or Boolean
scalar and array results and one or more arguments. It splits each argument
shape into frame and cell axes, represents the cell as a coordinate tabulation,
substitutes all cells simultaneously into the callback, and tabulates the
result over the frame. For an array result, its axes follow the
frame axes. The output coordinate splits into a frame coordinate and a
result-cell coordinate. An empty frame shape applies the callback once.
A zero frame extent applies it zero times. Rank-zero cells are
element values; a rank-zero array still has one element.

Array callback results retain shape obligations at every frame position.
Actual result axes must match the declared axes. Numeric and Boolean result
elements use pointwise rules. Products, records, sums, closures, and nested-array
result elements keep their existing conservative proof boundary.

[array_rank_proofs.l](../examples/array_rank_proofs.l) proves a per-row offset
transformation and imports the source theorem from
[array_rank_laws.l](../stdlib/array_rank_laws.l). Its output shape is `[m,n]`
and each coordinate is `input[i,j]+offset[i]`.

Every nonempty frame shape must agree, axis by axis. Empty frame shapes
replicate one scalar or whole cell over the selected common frame. They do not
add axes or permit singleton-axis broadcasting. Frame agreement and each
callback parameter's cell shape remain source domains, including when a frame
extent is zero. Distinct cell binders and the common frame binder retain fresh
identities.

[multi_rank_proofs.l](../examples/multi_rank_proofs.l) proves matrix subtraction
and row-sum-plus-offset equations. It also imports the checked vector difference
theorem from [multi_rank_laws.l](../stdlib/multi_rank_laws.l). Reversing operand
order changes subtraction, so scalar replication on either side is tested
separately. Three-argument callbacks use the same simultaneous substitution.

[row_totals.l](../examples/row_totals.l) now proves its complete per-row
specification:

```text
ensures forall i in iota(m).
    r[i]==sum(tabulate([n],fun(j:Nat)=>a[i,j]))
```

The source theorem in [rank_laws.l](../stdlib/rank_laws.l) exports the same
row-sum equation. [rank_proofs.l](../examples/rank_proofs.l) imports that theorem
and executes a row-width callback. No application loop invariant is required.

Callback domains are checked at every frame coordinate. A positive frame with
empty vector cells rejects `minimum`; an empty frame performs no minimum
calls. Cell-shape agreement is checked even when the frame is empty. I64 sums
retain ordered intermediate overflow obligations. Exact Integer equations
cannot discharge those obligations by cancellation. Stored callable values
retain their original bodies for domain checks, including intermediates that
normalize away in value equations.

Rank identity value laws remain supported. Cell-shape obligations
remain separate from value simplification. A fixed cell width of 2 can use a
proved outer `n==2`; without that condition, the specification remains
unproved. Scalar identity over a rank-zero input produces a scalar and cannot
be equated with the original array. Reports use [the current rules](implementation-status.md#proof-rules).
[Callback rank proofs](callback-rank.md) now use bounded higher-order behavior
contracts and structured cell results. Rank induction and general higher-order
termination remain open. Unsupported callbacks retain explicit obligations. Reports include
`trusted rank cell rules` across imported theorem and callee contracts.
Saved identity callbacks use the same value law when substitution establishes
their body and exact cell interface. Static claims retain cell-shape domains;
open higher-order callbacks retain unresolved domain and totality obligations.
Executable function postconditions describe successful returns under the
existing partial-correctness rules; runtime guards still check failing paths.

Multi-argument tests compare paired frames and scalar replication with
independent rectangular coordinate models. Mixed cell ranks are compared with
separate row sums. Tests also cover mismatched frames, fixed cell premises,
empty frames, rank-zero arrays, imported theorem dependencies, retained I64
intermediates, CLI admission, replay, and native ASan/UBSan failures.

Array-result tests compare row offsets, paired vector cells, and matrix cells
with independent rectangular coordinate models. They distinguish an empty
frame from an empty result cell. A nonempty frame still executes callbacks
whose results have zero elements, so eager operand failures remain observable
and require domain evidence in a static claim. Tests cover result shapes,
rank-zero result cells, Integer equations, I64 intermediate overflow, native
cleanup, module dependencies, CLI admission, and replay.

[rank.ml](../tests/rank.ml) compares interpreter and sanitized native outcomes
with explicit expected values and failures. Independent matrix/vector models
cover sum, reversal, subtraction with empty-frame replication, nested rank, and
per-cell transposition. A native test limits address space to 64 MiB and requires
callback scratch reclamation across 128 large temporary allocations. Shape,
permission, domain, and old-rule replay checks remain in the broader suite.
These checks leave the frontend, shape elaboration, callback implementation,
copying, and cleanup lowering in the trusted implementation base.

[ranked_values.ml](../tests/ranked_values.ml) adds stored interfaces, different
frame ranks, generic callers and modules, aggregate storage, capture lifetimes,
construction allocation counts, empty-frame guards, SCI rejection, and native
ASan/UBSan comparisons. Independent rectangular subtraction and reversal
models cover zero and nonzero extents with asymmetric operands.
A native case also runs 128 dynamic callbacks with large temporary arrays
under a 64 MiB address-space limit to check per-cell scratch reclamation.
