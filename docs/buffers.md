# Scoped buffers

Buffers use the [downward borrow model](values-and-references.md). Their
additional state is capacity and initialized length.

A buffer owns private vector storage with separate capacity and initialized
length. It has one lexical resource binding. Its contents have the same scalar
element types as ordinary arrays: Bool, Nat, I64, or Integer. Integer remains an
interpreter type. The C backend rejects native Integer buffers.

```text
buffer output:I64 capacity 2 do
    assert tryAppend(output,[3,7])
    assert not tryAppend(output,[11])
    region work do
        bufferReserve(output,4)
        assert tryAppend(output,[11])
    end
    return bufferValues(output)
end
```

This block returns `[3,7,11]`. The full function is in
[buffers.l](../examples/buffers.l).

## Operations

| Operation | Behavior |
|---|---|
| `buffer b:A capacity n do ... end` | Allocate private capacity n with initialized length zero; release its arena on exit. |
| `tryAppend(b,x)` | Evaluate x, check remaining capacity, copy its elements, then increase initialized length. Return true on success. Return false without changing contents or length if capacity is insufficient. |
| `bufferReserve(b,n)` | Keep existing storage if n is at most capacity. Otherwise allocate n slots in the buffer's own arena, copy the initialized prefix, then replace its descriptor. |
| `bufferTruncate(b,n)` | Check `n<=bufferLength(b)`, then retain the first n initialized elements. Keep capacity and storage. Return `()`. |
| `bufferValues(b)` | Allocate an ordinary immutable vector containing exactly the initialized prefix. |
| `bufferLength(b)` | Return the initialized length. |
| `bufferCapacity(b)` | Return the current capacity. |

Capacity and length use Nat. Storage size and allocation checks execute before
use. `tryAppend` receives a vector of the buffer's element type. It validates
remaining capacity before writing any element. Scalar element copies cannot
run user cleanup or fail after that check. Ordinary argument evaluation can
still fail before the operation. A failed append leaves the previous published
state intact.

Reserve commits after allocation and copying. On allocation failure, its old
descriptor remains unchanged and terminal cleanup releases the buffer arena.
On success, the runtime publishes the new descriptor and releases the old
block. The peak during growth includes both blocks. Repeated small increases
can still copy the prefix many times and use up the cumulative element budget.
Reserve from a nested region uses the buffer's owning arena, so the replacement
remains live after the nested region exits. See [native storage](native-memory.md).

Truncation changes only the published length. A request above that length
fails with `BoundsError` before changing the descriptor. A request equal to
the length is valid. `bufferTruncate(b,0)` makes the capacity available for
another sequence. Later appends overwrite each newly initialized slot before
publishing it. Old tail bytes stay private and are not available through a
snapshot or a new view. The operation has constant work and allocates no
storage. See [buffer reuse](buffer-reuse.md).

## Permissions and publication

The resource binding cannot be aliased, stored in a product or Result, returned,
indexed, or captured by a closure. Operations require the direct scoped binding.
The source exposes no view into spare capacity. Buffer snapshots have ordinary
value semantics and remain valid after later appends, reserve, or buffer exit.
Assigning a snapshot to an outer mutable binding uses region value promotion.
Only initialized elements enter that copy.

[Buffer views](buffer-views.md) lend the initialized prefix through
`borrow bufferView(b) as view do ... end`. The buffer is suspended until the
view returns. Views can be split again with checked relative bounds. Reads,
writes, fills, and snapshots remain confined to the borrowed intervals.

The buffer scope has a private native arena. Normal completion, function return,
and terminal failure discharge that arena's cleanup. The interpreter tracks
capacity and initialized length in a private descriptor and retires its
permission on normal or returning scope exit; host storage is managed by GC.
The cumulative element budget charges initial capacity, newly reserved capacity,
argument vectors, and snapshots. Exit reclaims physical storage without
refunding the cumulative budget. Descriptor metadata follows the runtime's
existing uncharged metadata policy.

The relational projection records buffer ownership, region ancestry, reads,
and writes. [Buffer state verification](buffer-contracts.md) tracks capacity,
initialized contents, append branches, reserve, snapshots, view writes, and
loop invariants. [Borrowed parameters](borrowed-parameters.md) pass scoped
buffers and slices to named functions. [Borrowed state contracts](borrowed-contracts.md)
check current-state preconditions and propagate established normal postconditions
with entry snapshots. Linear element construction, recoverable reserve failure,
and ownership transfer remain further work.

## Validation

[buffers.ml](../tests/buffers.ml) compares independent expected outcomes with
interpreter and sanitized native executions at capacity and allocation-budget
boundaries. It checks rejection of copied or escaped permissions. Five hundred
structured sequences compare appends and growth against a separate list model,
including zero growth, repeated rejected appends, and mixed accepted/rejected
prefixes. A repeated-capacity allocation test runs under a 64 MiB native
address-space limit and requires reclamation on each buffer exit. Runtime
implementations and cleanup lowering remain trusted.
