# Lexical regions

Function bodies, value blocks and loop iterations have implicit lexical
regions. Native code evaluates each loop condition in a separate temporary
arena. It retains the Boolean result and clears that arena before the branch.
A loop releases iteration-local storage before its next iteration.
A block promotes its result to the surrounding region before exit.
`region name do ... end` gives a statement block a fresh allocation region.
The name identifies the region in Core and analysis output. Its use is limited
to region metadata. Bindings declared in the block leave scope at its end.
Statements can still read and update bindings from an enclosing scope.

```text
fun main() => (r:Array[I64,3]) do
    var result:Array[I64,3]=[1,2,3]
    region work do
        let temporary=[5,6,7]
        result:=temporary
        borrow splitMut(result,1) as (left,right) do
            fill(left,0)
        end
    end
    return result
end
```

The result is `[0,6,7]`. Assignment retains a value after `work` exits. The
borrow also updates storage that remains valid after that exit. The executable
example is [regions.l](../examples/regions.l).

## Storage transitions

The native backend opens a separate arena on entry. Allocation primitives and
callee results normally use that arena while the block is active. Normal block
exit closes it. A function return establishes ownership of the result in the
caller's destination, then closes all active local arenas in reverse order. A terminal
failure closes the active file handles and arenas through the runtime cleanup
list. Cleanup uses existing metadata and requires no new L allocation.

The backend records the owning arena of each mutable binding. Assignment from
a shorter region establishes ownership in the target arena before publication.
[Packed scalar vectors](native-memory.md) can use direct construction or
record transfer on return. Other promotions copy the data into the target
arena, including nested values, strings and shape metadata. Shape checks remain in
force. A failed promotion leaves the previous binding intact and triggers cleanup.

A split borrow allocates its replacement vector in the parent binding's arena.
Splits of an existing view and [buffer views](buffer-views.md) share initialized
storage and allocate no replacement vector. Ordered scope cleanup restores
their permissions before releasing the corresponding arenas.
The child permissions retain their lexical borrow scope. Returning them can
therefore restore the parent inside a shorter nested region without retaining
a pointer into released storage. Source permissions still cannot be copied,
returned, or captured by a closure.

The interpreter uses host-managed storage for owned values. Its region block
has the same binding scope and value behavior. An immutable closure snapshot
can retain owned values; its host representation keeps those values live.
Native closure conversion copies captured values into owned arena storage;
see [closures](closures.md). The source exposes no raw region reference or reset
operation.

## Scoped stores

`store q:T do ... end` creates an empty store with one owner. A direct
`borrow mut Store[T]` parameter gives a helper temporary access to the store.
The checker rejects overlapping arguments, closure capture, and escape
through ordinary return values.

| Expression | Effect |
|---|---|
| `storePush(q,value)` | Append an element. Ordinary values get store-owned storage. An affine argument transfers ownership. |
| `storeSize(q)` | Read the number of available elements. |
| `storeTake(q,i)` | Remove the element at zero-based index `i` and shift later indices down. An invalid index raises `BoundsError`. |

An owned `Store[T]` parameter consumes the caller's binding. A local
`let next=previous` transfers the same ownership. The checker rejects a
later read, write, borrow, or second transfer through the old binding.
A branch that returns early can consume a value that the other path still
needs. A loop cannot consume the same outer owner on a back edge.

A store can own other stores of ordinary data. The following program moves
a child across a lexical boundary. The native runtime relinks the child's
elements and their arenas. The move takes constant time.

```text
fun put[T](outer:borrow mut Store[Store[T]],child:Store[T]) do
    storePush(outer,child)
end

fun main() => (r:Bytes) do
    store table:Store[Bytes] do
        store q:Bytes do
            storePush(q,[7,8])
            put(table,q)
        end
        let child=storeTake(table,0)
        return storeTake(child,0)
    end
end
```

A store containing continuations stays in its original region. This keeps
the lifetime of captured effect instances fixed. An enclosing store also
retains cleanup responsibility for removed children until it exits.

[Queue](../stdlib/queue.l) implements FIFO order by removing index zero.
The same store operations support regular data and affine continuations.
A helper can take a continuation from the caller's borrowed store or
receive it as an [affine argument](affine-values.md). Calling the function
consumes it. Leaving the owning scope cancels all
remaining continuations, including tokens removed but left unused.
[Delayed resumption](async.md) describes how a suspended computation owns
its local regions and their cleanup actions.

## Budgets and evidence

The element budget counts cumulative logical allocation. Region exit reclaims
native storage and does not refund that budget. Representation copies use the
existing uncharged destination-copy policy; their physical allocation can
still fail safely. Replacing a private vector tree releases its old storage
unless the update reused it. Snapshots and ordinary aggregates can
retain storage until their arena exits. No peak-space bound is inferred.

Core, proof traversal, and relational facts preserve writes to outer bindings
across region exit. Loop summaries include writes inside regions. The analysis
records the fresh region and its lexical parent. These facts do not authorize
check removal or buffer reuse.

[regions.ml](../tests/regions.ml) compares interpreter and sanitized native
results for nested exits, outer assignments, aggregate copies, borrow return,
and failures. A separate native test runs repeated temporary allocations under
a 64 MiB address-space limit. The frontend, copies, arena operations, and
cleanup lowering remain trusted implementation components.
