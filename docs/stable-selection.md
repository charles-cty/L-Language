# Exact stable selection through a buffer loop

[stable_selection.l](../examples/stable_selection.l) contains a buffer loop
and an array implementation with the same total function interface:

```text
total fun select[n:Nat](mask:Array[Bool,n],input:Array[I64,n])
    => exists k:Nat. (result:Array[I64,k])
    ensures k<=n
    ensures result==compress(mask,input)
```

The equality specifies all selected values, their order, and their
multiplicity. The function can return an empty array. Allocation, shape,
arithmetic, and execution-budget failures retain their existing runtime rules.

The loop stores its exact initialized prefix:

```text
invariant i<=n
invariant bufferValues(output)==compress(take(i,mask),take(i,input))
```

On a selected index, it appends `input[i]`. On an omitted index, it keeps the
buffer contents. The measure `n-i` establishes termination. Both functions
verify their complete result and length specifications.

## Proof of the prefix equations

For equal-length Boolean masks and vector data, let
`P(i)=compress(take(i,mask),take(i,input))`. The verifier supports:

- Empty masks and input select the empty vector.
- If `0<=i<n` and `mask[i]`, then `concat(P(i),[input[i]])==P(i+1)`.
- If `0<=i<n` and `not mask[i]`, then `P(i)==P(i+1)`.
- If `i==n`, then `P(i)==compress(mask,input)`.
- A defined selection has a nonnegative length bounded by its input length.

L expands a successor prefix into the preceding prefix and one element.
The append equation for `compress` then produces a conditional. The loop
branch establishes its test or its negation.
Source domain obligations still check both take bounds and mask/data shape
agreement. The [library theorem](../stdlib/rewrite.l) `selectionLength`
proves the length bound by simultaneous induction. Its application requires
matching vector shapes and a nonnegative extent. The witness mapping selected
positions to strictly increasing source indices remains primitive. Collection stops at quantifier and lambda binders; later proof steps
instantiate their scoped variables before they use the rules.

These rules extend the [buffer content rules](content-loops.md). Established
array equalities supply the current buffer contents and their length. The
selection bound then proves that a selected append fits in capacity `n`.
Normal branch assumptions supply the current mask decision. The loop frame keeps
the input arrays and capacity. Only the buffer contents need a fresh value.

The verifier preserves source domains and required runtime guards. It reports
`trusted stable selection rules` as a dependency when a proved goal or its
context uses selection. The rules and VC translation remain trusted compiler
code. Independent test models cover finite cases; Lean/Rocq mechanization
remains deferred.

## Result shape inference

`compress` receives the output's element type as a contextual hint. Its output
length is independent of the input length. Thus an `Array[I64,2]` result can select
two elements from a three-element literal, and an `Array[I64,0]` result can omit all
elements of a nonempty literal. The mask must still match the input shape;
the ordinary return guard checks the actual output extent.

## Evidence and execution

Reports use [the current rules](implementation-status.md#proof-rules). Replay rejects older rule versions and reruns the
trusted verifier.

```sh
dune exec lc -- prove examples/stable_selection.l --json _build/stable-selection.json
dune exec lc -- replay examples/stable_selection.l -o _build/stable-selection.json
dune exec lc -- build examples/stable_selection.l --sanitize -o _build/stable-selection
_build/stable-selection
```

The example prints `([-7,-7,5],[-7,-7,5])`.

[stable_selection.ml](../tests/stable_selection.ml) checks selected/omitted
prefix laws, complete and empty prefixes, wrong element and mask rejection,
missing branch/bound premises, malformed shapes, negative/quantified scope,
rule dependencies, replay, and both execution backends. Every Boolean mask up
to length seven is compared with a separate indexed-subsequence model over
asymmetric signed values. Native ASan/UBSan cases include duplicates, empty
results, and I64 extrema.

The [controlled comparison](../benchmarks/README.md) measures both forms under
identical signatures and contracts.
