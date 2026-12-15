# Lexical regions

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
callee results use that arena while the block is active. Normal block exit
closes it. A function return first copies the complete result to its caller's
destination, then closes all active local arenas in reverse order. A terminal
failure closes the active file handles and arenas through the runtime cleanup
list. Cleanup uses existing metadata and requires no new L allocation.

The backend records the owning arena of each mutable binding. Assignment from
a shorter local region to an outer binding copies the complete value into that
binding's arena before publication. Copying handles nested products, Result
payloads, strings, and array shape metadata. Shape checks remain in force. A
failed copy leaves the old binding value unpublished and triggers cleanup.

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

Regions are statement blocks. A handler expression operates inside its
enclosing statement region. Its abortive clause completes that expression;
the region remains active until the block exits. General handlers whose
continuations capture region blocks still require further implementation.

## Budgets and evidence

The element budget counts cumulative logical allocation. Region exit reclaims
native storage and does not refund that budget. Representation copies use the
existing uncharged destination-copy policy; their physical allocation can
still fail safely. Repeated publication into a long-lived outer arena can
retain old storage until that arena exits. No peak-space bound is inferred.

Core, proof traversal, and relational facts preserve writes to outer bindings
across region exit. Loop summaries include writes inside regions. The analysis
records the fresh region and its lexical parent. These facts do not authorize
check removal or buffer reuse.

[regions.ml](../tests/regions.ml) compares interpreter and sanitized native
results for nested exits, outer assignments, aggregate copies, borrow return,
and failures. A separate native test runs repeated temporary allocations under
a 64 MiB address-space limit. The frontend, copies, arena operations, and
cleanup lowering remain trusted implementation components.
