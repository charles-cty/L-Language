# Shared CBPV core

[Bidirectional checking](closures.md) produces a checked surface program.
[`Cbpv.normalize`](../lib/normal.ml) lowers it to an abstract `Cbpv.t` with
function signatures, blocks, contracts, loop annotations, proof commands and
obligations. The program keeps source syntax for theorem elaboration, module
metadata and certificate fingerprints. It retains no checked expression tree.

`Prove.Admission.check_normalized` accepts this program directly. The
interpreter, C backend, [verification condition generator](vcgen.md) and
`lc dump-core` use the same normalized blocks. The prover uses
`Cbpv.readback` to reconstruct a typed view for existing logical rules,
diagnostics and evidence. Readback follows a temporary to its producer.
Execution reads its already computed value. Standalone formulas use
`Cbpv.specification` with erased call metadata.

## Values and computations

Every computation has type `F A` for a value type `A`. A reusable function
has type `U(parameters, F result, effects)`. An [affine function](affine-values.md)
uses `U1` with the same parameters, result and effect row. Both use
`Force` for application. Direct
named calls retain their own `Call` instruction. The runtime representation
of data and function types is shared with the surface checker.

Values contain numbers, booleans, unit, immutable source bindings,
administrative temporaries, and function thunks. A thunk pairs parameters with
a computation body. The interpreter closes it over an immutable environment
snapshot. Application forces that body with arguments. The C backend lifts
escaping thunks into [native closures](closures.md), uses a finite dispatcher
for dynamic applications, and retains literal inlining for array combinators.
The verifier retains the normalized thunk in a symbolic closure. A direct
lambda application checks the body with actual argument values. The traversal
for termination and totality follows calls in forced literal thunks and
non-escaping immutable local lambdas. Creating a closure alone does not
force the body.

Computations contain `Return`, `Bind`, boolean `Case`, sum elimination,
bounded quantification, value-producing blocks, entry snapshots, scoped handlers,
`ResumeScope`, and atomic instructions. Instructions include mutable reads,
allocation, arithmetic, array primitives, direct calls, affine `Resume`, and
effect requests. Instruction arguments are values. The normalizer uses `Construct`
for [derived array operations](derived-arrays.md) and `Access` for container
operations. [Ordered reductions](derived-reductions.md) are library calls
with ordinary fold and quantifier bodies.
Rank instructions retain explicit cell ranks as static metadata. General array
elements can themselves be arrays, so a callback parameter type cannot supply
that metadata. No runtime array allocation is needed to retain it.
String, vector, product, record and sum construction can fail during
allocation. [Result](sums.md) uses ordinary `Variant` and `MatchSum`.

Scoped requests carry their operation ordinal, request type, and either
`Abort` or `Once response`. Validation checks the descriptor against the
instance declaration, the payload, and the computation result. The interpreter
and C lowering both use the checked ordinal. The runtime instance identifies
the installation. Aborting unwinds to that installation. Tail resumption
restores the suspended handlers after the response passes its shape checks.
Requests to the [default host instance](custom-effects.md#default-host-instance)
use `External` dispatch. The last operation binder names an affine
continuation. `ResumeScope` introduces its identity. An abortive clause has no
continuation parameter. The compiler can lower a direct `k(value)` to
`Resume` and optimize a tail call. An alias or a function taken from a
store uses ordinary `Force` dispatch. The checker records transfers into
stores separately from local uses of the binder. The native machine
detaches the delimited activation and its cleanup records on transfer, then
connects its return destination to the resumer. The [scheduler](async.md)
uses ordinary functions, effect requests, and store operations.

Normalization sequences operand computations from left to right with `Bind`.
It associates nested producer binds to the right. Each produced value is bound
before the next operand executes. Numbers and immutable references can occur
directly in operand positions. Boolean short-circuit operators become `Case`;
the unselected branch has no runtime work or allocation. Sum elimination and bounded
quantifiers also evaluate only the selected branch or required prefix.

A [value block](value-blocks.md) contains the same normalized statements as a
function body. It has a local result continuation. The verifier carries the
state across that continuation. Native lowering publishes the result before
running the cleanups for scopes the block exits.

For example, an expression with a mutable subtotal and index becomes:

```text
bind previous <- read subtotal;
bind index <- read i;
bind selected <- index(x,index);
bind positive <- max(0,selected);
+(previous,positive)
```

The interpreter stores administrative results in its environment and executes
each computation through the existing trampoline. Native lowering assigns a
fresh temporary to each bind occurrence. Programs requiring calls or general
resumptions use typed heap activation records with explicit program counters.
The dispatcher executes L calls without C recursion. Tail-call elimination
transfers the result destination and relocates live arguments before releasing
the caller when its control-flow pattern permits elimination. A live handler
installation retains its delimiter and captures. Constructor builders cover
supported return contexts; see [effect rows](effect-rows.md) for their limits.
Repeated inline handler clauses get
separate C temporary names. Handler installation, return clauses, and operation
clauses retain their checked instance identities and lexical scope. An abortive
operation discards its suspended continuation.

## Checks and evidence

The module interface exposes read-only variants and an abstract normalized
program. Normalization checks temporary scope and types, the separation of
mutable reads from values, thunk signatures, branch representations, aggregate
construction, and the supported handler protocols. Shape comparisons retain
the checked Core's runtime obligations. A dynamic shape can share an array
representation with a static shape; the required shape guard still executes.
An abortive computation has type `!` and can occur where no value returns.

Direct calls carry the instantiated formal types from checked Core. This keeps
concrete shape obligations at [generic function](generic-functions.md) calls
while the callee shares an erased implementation. Normalization checks type
structure independently of guarded dimensions. Both execution paths check the
instantiated operands before the call and its result after return. Capture
analysis includes the dimensions in this metadata, so a closure retains every
witness used by its call guards.

Calls also carry their explicit effect-instance bindings. The execution
backends pass these bindings separately from value arguments. Handler
installation binds fresh runtime evidence, and requests select that evidence.
See [effect instances](effect-instances.md) for cross-call failure cleanup.

A local mutable binding is a [storage location](../lib/storage.ml) with one
initialized element. The initializer runs once. `Read` observes element zero
and `Set` evaluates the right side before replacing it. A native slot can
implement the location. The verifier tracks it by binding identity. `Loop`
retains its condition, body, invariant and measure for [verification](vcgen.md).

`Region` scopes storage and `Lend` suspends the parent's access until the
borrow ends. [Buffer operations](buffers.md) use [container definitions](../lib/container.ml)
over the initialized prefix, capacity and permissions. A split lends disjoint
intervals, preserving their common owner. The native backend restores
permissions before releasing the owning [region](regions.md) on normal and
exceptional exits. See [buffer views](buffer-views.md) and
[borrowed functions](borrowed-arrows.md).

Domain checking walks the same computation forms. A bind checks its producer
before its body. An atomic instruction checks the values of its operands at
that step. A specification traverses both producers and instructions, with
guards for the chosen case and the evaluated prefix of a quantifier. The source
site on each value supplies its type and the location of a failed check.

Source IDs, types, and spans remain attached to computations. Administrative
temporaries use a separate negative ID range. Several administrative steps can
have the same source origin. Proof and analysis records continue to refer to
the checked source nodes. Execution still requires the admitted Core artifact.

Normalization and native lowering remain trusted compiler transformations.
Their structural checks do not establish semantic preservation. The tests
compare both execution paths with explicit expected results for evaluation
order, failure order, branch allocation, mutable reads, quantifier prefixes,
dynamic shapes, and handler scope. Existing array models, recursion tests, and
native sanitizers also exercise the normalized execution path.
