# Buffer truncation and capacity reuse

`bufferTruncate(buffer,length)` shrinks a live buffer's initialized prefix.
It returns `()` and retains the buffer's capacity and backing storage.

```text
buffer work:Nat capacity 4 do
    assert tryAppend(work,[3,7,11])
    let saved=bufferValues(work)
    bufferTruncate(work,0)
    assert tryAppend(work,[19,23])
    return (saved,bufferValues(work),bufferCapacity(work))
end
```

The result is `([3,7,11],[19,23],4)`. The old snapshot remains an immutable
value. The complete [buffer_reuse.l](../examples/buffer_reuse.l) example
also checks a borrowed function contract for prefix truncation.

## Boundary and publication rules

The target must be a live direct buffer binding. The requested length has
type Nat. The runtime checks it against the initialized length, then updates
the descriptor. Zero and the current length are valid. A larger request
gives a terminal `BoundsError` and leaves the descriptor and stored values
unchanged. The capacity is never reduced by this operation.

The buffer and length operands evaluate in source order before the boundary
check. Their effects and failures keep their existing behavior. If a length
calculation changes the buffer, the boundary check uses the resulting state.
An abortive request during that calculation skips the truncation. Effects
that have already run are not rolled back by a later boundary failure.

Discarded tail slots become private spare capacity. Source observations
cannot read or publish them. Appending writes every new element before it
increases the initialized length, so an old tail value cannot reappear.
Snapshot and view constructors use only the current initialized prefix.
Scalar buffer elements have no user destructor. Truncation does not clear
their private storage and releases no separate resource.

Both backends change the published length in constant work and perform no
array allocation or representation copy. The cumulative element budget
is unchanged. It does not refund prior allocations. Repeated sequences can
reuse one capacity, while temporary argument arrays can use lexical regions.
Reserve retains its existing owner-arena and growth behavior.

## SCI and state contracts

A live view or split suspends the parent buffer permission. Truncation,
including truncation to its current length, is rejected while that parent
is suspended. Returning all child permissions makes the buffer available
again. Scoped buffer permissions cannot escape or be copied into values.
Borrowed buffer parameters can use truncation under the same rules.

The successful symbolic transition is:

```text
(capacity,contents) -> (capacity,take(length,contents))
```

It is guarded by `length<=size(contents)`. The ordinary Nat domain supplies
the lower bound. An executable truncation keeps its runtime boundary check.
Assertions used as specifications also need an established boundary. The
operation is forbidden in specifications and ghost theorem arguments.

`old(bufferValues(b))` still denotes entry contents. A previously established
current-length or current-content claim does not become a claim about the
truncated state. Named call contracts can describe the retained prefix and
unchanged capacity. Loop invariants and decrease checks can use the new
length. Disjoint buffers keep their independent state. Failure clauses and
fixed handlers observe the state at the actual request.

The relational projection records truncation as a write. Calls substitute
the caller's resource in this summary. These facts retain the existing
analysis boundary and do not remove the runtime check.

## Validation and evidence

Reports use [the current rules](implementation-status.md#proof-rules) and the existing trusted buffer-state dependency.
Replay checks source and rule versions and reruns the trusted verifier.
Reports retain `certificate_checked: false`. The frontend, symbolic state,
runtime descriptor, code generation, allocation, and cleanup remain trusted.
Lean/Rocq semantics remain deferred.

[buffer_reuse.ml](../tests/buffer_reuse.ml) checks zero/current/over-length
boundaries, exact contents, snapshots, reappend after truncation, new views,
reserve and nested regions, SCI rejection, normal/failure contracts, stale
claims, loop measures, argument failure order, replay, CLI admission,
allocation-budget boundaries, and ASan/UBSan native execution. Independent
host models check structured operation sequences and descriptor identity.
A native run reuses 20,000 slots across 128 temporary regions under a 64 MiB
address-space limit. Souffle checks transitive resource-write substitution.

```sh
dune exec lc -- prove examples/buffer_reuse.l --json _build/buffer-reuse.json
dune exec lc -- replay examples/buffer_reuse.l -o _build/buffer-reuse.json
dune exec lc -- build examples/buffer_reuse.l --sanitize -o _build/buffer-reuse
_build/buffer-reuse
```
