# Bounded quantifiers and pointwise array proofs

The verifier supports bounded `forall` and `exists`, scalar array
extensionality, and pointwise arithmetic. These rules use the existing source
syntax and keep all runtime checks.

```text
fun double[n:Nat](input:Array[Nat,n]) => (result:Array[Nat,n])
    ensures result==input+input
do
    return 2*input
end

fun clear(view:borrow MutSlice[Nat])
    ensures forall i in iota(viewLength(view)). view[i]==0
do
    fill(view,0)
end
```

## Bounded logical rules

For `forall i in iota(n). P(i)`, the verifier introduces a fresh index with
`0<=i` and `i<n`, then proves `P(i)`. It does not enumerate a runtime length.
For an ordinary vector domain, it introduces a valid position and substitutes
the corresponding element. Nested quantifiers retain distinct binding IDs.
Empty universal domains are true. An empty existential domain is false.

Literal vector domains use their declared elements. An existential over
`iota(n)` or a vector can use a scalar term already present in the goal as a
witness, including zero. The verifier checks witness membership and the
predicate. Unsupported witness searches remain unproved.

Universal assumptions can supply facts at positions used by the current goal.
For example, `forall i in iota(n). input[i]>=0` supports `input[index]>=0` when
`index<n`. Instances keep their range condition as an implication. This avoids
using a universal fact outside its domain. Instantiation has a fixed internal
bound and uses source terms; no trigger or solver quantifier is emitted.
`all` and `any` use the corresponding bounded rules for supported Bool arrays.

True existential assumptions also supply a fresh logical witness. For a
range domain, the witness is a Nat index with its lower and upper bounds.
For another vector domain, a fresh valid position selects an element.
The selected predicate enters the same local proof context. This proves,
for example, that `(exists value in input. value>7)` implies `size(input)>0`.
The witness can support a weaker existential goal and instantiate a universal
assumption at the same position.

Nested existential assumptions use distinct witnesses. A true `any(input)`
or `not forall value in input. P(value)` can supply the corresponding
existential premise. Conditional and disjunctive assumptions retain their
guards; a witness cannot establish either guard. Witnesses stay inside the
logical proof context. General quantifier elimination remains open. See
[existential proofs](existential-proofs.md) for the rules, state boundaries,
and validation.

The source evaluates quantifiers in vector order and stops at the first
decisive predicate. Domain verification retains this prefix condition. An
existential that succeeds at zero does not require a later division to be
defined. A division evaluated before that success still needs its domain.
An index used in a quantified predicate must be in range even when the
predicate compares that index expression with itself.

Quantifier bindings are logical values. They remain in scope inside
`old(view[i])`, while the resource observation uses the function entry state.
The binding cannot escape the quantifier. The parser distinguishes the dot
that starts a quantified predicate from a numeric product projection; use
parentheses for a projected domain, such as `((input,input).0)`.

## Comparison masks

For an array `x`, the expression `x<x` has the shape of `x`. Every element
is false. Two such masks of different shapes are unequal, even when both
have zero elements. The verifier records which operands are arrays when it
translates each comparison from Core. It applies scalar comparison rules
after it selects a coordinate or expands a literal vector.

To compare `0<x` and `x>0`, L compares their shapes and proves
`0<x[i]` equivalent to `x[i]>0` for an arbitrary valid position. The same
procedure handles other thresholds and `x>=1` on integers. Execution and
source domain checks keep the original operand order.
For `x=[-2,0,3]`, the strict filter selects `[3]` and the inclusive filter
selects `[0,3]`. Both sums equal `sum(max(0,x))` because zero contributes
nothing. Only the strict filter guarantees that every selected value is
positive. The checked [masked sum theorem](rewriting.md#standard-theory) accepts
any Boolean mask with the same length as the integer data.

The verifier also checks the operand type before it broadcasts a value
over a literal vector. For `x=[3,5]`, the first element of `x+[0,1]` is
`3` and the second element of `x+[1,0]` is `5`. Both operands contribute
one element at the selected index. If the verifier cannot determine which
operands to index, it leaves the read in the proof goal.

## Extensionality and scalar arithmetic

For an equality between supported scalar-element arrays, the verifier first
checks every shape axis. It then introduces one fresh valid coordinate per
axis and compares the selected elements. Rank-zero arrays use a unit
coordinate. Equal element counts do not establish equal shapes. Empty axes
make the element obligation vacuous, while shape equality remains required.

Selection rules cover scalar lifting, explicit lambda maps, updates,
transpose coordinates, initialized buffer segments, interval replacement,
prefix fills, concatenation, take, and drop. They reduce pointwise goals to
scalar expressions. Local simplification uses affine identities and integer
bounds. For residual [arithmetic queries](smt-certificates.md#query-construction),
cvc5 receives linear arithmetic, scalar Booleans and symbolic scalar reads. It receives no recursive array functions
or general quantified axioms. Unsupported fragments remain unproved.

`Integer` equations use exact arithmetic. `Nat` expressions retain
nonnegative-result obligations. Every relevant intermediate `I64` operation
must remain within its signed bounds. For example, an unconstrained
`Array[I64,n]` input cannot establish `input+input==2*input` as a defined
specification. Bounds such as `0<=input[i]<=10` can establish that equation.
Runtime resource exhaustion remains a separate possible failure.

The trusted rules can prove explicit map-composition equations and simple
array arithmetic in `calc` chains. See [array_laws.l](../stdlib/array_laws.l).
Every `calc` step checks the full expression domain, including its intermediate
operations. A defined endpoint cannot hide an undefined intermediate step.
These are mathematical equalities; execution performs no fusion or guard
elimination. Arbitrary array induction, nonlinear arithmetic, general callback
contracts, sorted-subsequence reasoning, and recursive proof rules need
further work.

## Contracts and evidence

Calls instantiate formal arguments simultaneously. This preserves recursive
calls such as `recurse(b,n-1)` without repeatedly substituting the caller's
`n`. Ordinary and borrowed call preconditions check the full expression
domain before admission. A scalar comparison that is mathematically true
cannot hide an out-of-range array observation. Development builds use the
same safety admission decision.

Only established callee contracts reach callers. Bounded postconditions can
describe a mutated slice and support a caller's snapshot proof. Unsupported
effectful quantifiers still invalidate state conservatively. Pure quantifier
observations preserve tracked resource state.

Reports use [the current rules](implementation-status.md#proof-rules) and retain `certificate_checked: false`. Bounded and
extensional rules report their rule, primitive, VC encoder, and scalar solver
dependencies. Replay checks source and rule versions and reruns the trusted
verifier. The frontend, domain translation, rewrites, solver, runtime,
lowering, and cleanup remain trusted. Lean/Rocq semantics remain deferred.

Run [pointwise_proofs.l](../examples/pointwise_proofs.l):

```sh
dune exec lc -- prove examples/pointwise_proofs.l --json _build/pointwise.json
dune exec lc -- replay examples/pointwise_proofs.l -o _build/pointwise.json
dune exec lc -- run examples/pointwise_proofs.l
dune exec lc -- build examples/pointwise_proofs.l --sanitize -o _build/pointwise
_build/pointwise
```

[pointwise.ml](../tests/pointwise.ml) checks quantified assumptions and goals,
existential witnesses, empty and nested domains, alpha-renaming, entry
snapshots, short-circuit domains, scalar and fixed-rank array equality,
strict and inclusive masks, mixed literal and symbolic vector arithmetic,
intermediate overflow, shape disagreement, recursive calls, admission through
all CLI modes, replay, and sanitized native execution. Structured inputs
compare doubling and quantifier results with independent host-language models.
