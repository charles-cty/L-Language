# Content invariants for buffer construction

The verifier can prove loops that construct a Nat sequence or copy a scalar
vector one element at a time. The invariant records complete initialized
contents and a loop bound. The verifier preserves the capacity automatically.

```text
buffer output:Nat capacity n do
    var i:Nat=0
    while i<n
        invariant i<=n
        invariant bufferValues(output)==iota(i)
        decreases n-i
    do
        assert tryAppend(output,[i])
        i:=i+1
    end
    return bufferValues(output)
end
```

[content_loops.l](../examples/content_loops.l) includes a total sequence
constructor and a total scalar copy with the invariant
`bufferValues(output)==take(i,input)`. Both functions verify their exact result.
The [stable-selection rules](stable-selection.md) also verify a buffer loop
that conditionally appends elements under a Boolean mask.

## Array equality facts

An established array equality supplies equal extents on corresponding axes.
A content equality such as `bufferValues(output)==iota(i)` therefore gives
`bufferLength(output)==i`. Together with the loop bound and capacity, this
establishes the append-fit branch.

The verifier can substitute array variables, established call results, and
resource observations with array expressions from unconditional equalities.
It follows reversed and chained equalities, keeps each resource/state identity,
and rejects substitution cycles. Conjunctions supply their individual facts.
Implications, disjunctions, and unentered match branches do not supply
unconditional equalities.

When a scalar read needs an array equality, the verifier can instantiate its
pointwise consequence at valid coordinates. Each coordinate keeps its extent
guard. This connects a borrowed slice's current reads to an established
unchanged-contents invariant without restoring the old resource state.
Fresh indices remain separate from source and existing proof binders.

## Loop frames

At a loop head the verifier gives a fresh identity to each assigned local.
It follows each checked slice to its resource root. It computes the possible
writes to contents and capacity separately, including nested statements and
operand evaluation. Append, truncate, fill, and view writes preserve capacity.
Reserve preserves contents. A call can change both fields of any borrowed
root. An unknown resumable handler can affect resources outside its arguments,
so the analysis forgets both fields for all roots in that case.

Unchanged fields retain their entry values. A content invariant still relates
a changed prefix to the loop counter. Entry snapshots keep separate identities.
The verifier checks initialization and each normal back edge before it admits
a call or erased claim under the invariant. An abort abandons that continuation.
A failed invariant can still leave an earlier, independent claim admissible.

## Empty and successor rules

The trusted array rules include:

```text
iota(0) == []
concat(iota(i),[i]) == iota(i+1)
concat(take(i,input),[input[i]]) == take(i+1,input)
```

The prefix extension requires `0<=i<size(input)` and equality of the appended
value to the indexed element. This also supports a value read through an
unchanged borrowed slice. Source domain checking retains the take/index and
arithmetic obligations. A wrong element, skipped index, insufficient prefix
bound, or false initial contents leaves the proof unresolved.

At loop entry, preservation, and exit, the existing loop rules check the
invariants. The constructor's content equality supplies the output length.
Scalar arithmetic establishes the final index; array extensionality establishes
the final value. `total fun` also checks nonnegative and strictly decreasing
measures and the existing finite-call rules.

## Calls and execution

Established content contracts can be consumed through ordinary calls and
opaque module interfaces. Borrowed state contracts can use the same equalities
for appends, reserve, and exceptional Fail exits. Their precondition and
contract-export policies retain their existing checks. A failed preservation
obligation cannot authorize an erased `have` claim.

This extension adds verifier rules. Runtime arithmetic, initialization, bounds,
shape, allocation, ownership, and cleanup checks remain enabled. Buffer storage,
singleton arrays used by append, and returned snapshots keep their existing
element-budget charges. Proved successful-result behavior does not guarantee
that allocation succeeds. General array induction, arbitrary loop invariants,
and higher-order mutation protocols require further work.

## Evidence and tests

Reports use [the current rules](implementation-status.md#proof-rules). Array-equality consequences report
`trusted array equality rules`; prefix extension also reports its scalar
solver dependencies. Replay rejects older rule records and reruns the trusted
verifier. The frontend, equality substitution, pointwise consequences, loop
rules, solver, primitives, and backends remain trusted. Lean/Rocq mechanization
remains deferred.

```sh
dune exec lc -- prove examples/content_loops.l --json _build/content-loops.json
dune exec lc -- replay examples/content_loops.l -o _build/content-loops.json
dune exec lc -- run examples/content_loops.l
dune exec lc -- build examples/content_loops.l --sanitize -o _build/content-loops
_build/content-loops
```

[content_loops.ml](../tests/content_loops.ml) checks base and successor cases,
prefix copying, chained/reversed equalities, conditional fact rejection,
borrowed snapshots, wrong-step/element and bounds rejection, state freshness,
match paths, module contracts, replay, proof dependencies, erased claims, and
allocation boundaries. Native comparisons use ASan/UBSan. Independent sequence
and copy models cover zero, singleton, and asymmetric signed inputs.
