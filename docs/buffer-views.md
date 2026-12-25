# Buffer views and nested split borrows

Use `mutView` to borrow a complete mutable scalar vector, a buffer's initialized
prefix, or an existing exclusive slice:

```text
var xs:Array[Nat,3]=[3,7,11]
let saved=xs
borrow mutView(xs) as view do
    view[1]:=view[0]+10
end
```

After the borrow, `xs` is `[3,13,11]` and `saved` is `[3,7,11]`. A vector
borrow creates one private snapshot to preserve value semantics. A buffer
borrow or slice reborrow shares its existing storage. The whole view needs no
split point or empty sibling. Its name must differ from the parent name.
`bufferView` remains available for buffers.

`view[i]:=value` has the same checked operation as `viewWrite(view,i,value)`.
The target must be a direct exclusive slice binding. The index is evaluated
first, then the value, then the write checks its bounds. A failure in the value
therefore occurs before an out-of-range write is reported. Array and buffer
bindings need a view before an indexed write. Read indices are also checked.

See [mutable_view.l](../examples/mutable_view.l) for a complete program that
passes a whole view to a function.

A buffer can lend exclusive access to its initialized prefix:

```text
buffer output:Nat capacity 6 do
    assert tryAppend(output,[3,7,11,13])
    borrow bufferView(output) as prefix do
        borrow splitMutChecked(prefix,3) as (left,right) do
            borrow splitMutChecked(left,1) as (first,middle) do
                assert independent(first,right)
                fill(first,17)
                fill(middle,19)
                viewWrite(right,0,23)
            end
        end
    end
    return bufferValues(output)
end
```

The result is `[17,19,19,23]`. The capacity is six, but the view contains four
initialized elements. Spare capacity is never exposed. The full function is in
[buffer_views.l](../examples/buffer_views.l).

## Permissions and operations

| Construct | Behavior |
|---|---|
| `borrow mutView(parent) as view do ... end` | Suspend a mutable vector, buffer, or slice and lend its complete initialized interval. |
| `borrow bufferView(b) as view do ... end` | Suspend the buffer permission and lend its initialized prefix. |
| `borrow splitMutChecked(parent,k) as (left,right) do ... end` | Check `0 <= k <= length(parent)` at runtime, then lend the two half-open intervals. |
| `borrow splitMut(parent,k) as (left,right) do ... end` | Require the split bound at execution admission, then retain runtime checks. |
| `viewLength(view)` | Read the view's relative length without allocation. |
| `view[i]` | Check the relative index and read one scalar element. |
| `viewWrite(view,i,value)` | Evaluate the arguments, check the relative index, then write one scalar element. |
| `view[i]:=value` | Write through a direct slice binding with the same evaluation order and checks as `viewWrite`. |
| `fill(view,value)` | Write every element in the borrowed interval. |
| `values(view)` | Allocate an ordinary immutable snapshot of the interval. |

Checked splits accept an owned mutable scalar vector, an existing exclusive
view, or a scoped buffer. Splitting a buffer directly lends its initialized
prefix. Nested splits of views share the same storage. A split of an owned
array still creates the existing private snapshot to preserve array value
semantics. Its boundary check executes before snapshot allocation.

Both endpoints are valid: k=0 gives an empty left view, and k=n gives an empty
right view. A k greater than n fails with `BoundsError` before a child view is
formed. An empty view has length zero and cannot be indexed. Native empty
views use a null data pointer; their construction needs no pointer arithmetic.
Indexing uses relative offsets. The checked offset is added to the parent's
start only after it is in range.

The borrowed parent is suspended for the entire child scope. The checker
rejects its observations, mutation, append, reserve, and second borrow during
that scope. It also rejects copying a view, returning it, storing it in a value
aggregate, capturing it in an escaping closure, or using it after scope exit.
The parent becomes available again when the child permissions return.

`independent(a,b)` requires paths that diverge at the same split in one borrow
tree. A descendant of the left child remains separate from the right child.
Each split has a distinct static identity, so opposite directions from two
different splits do not establish separation. Different allocations and empty
overlapping paths are conservatively outside this rule.

## Lifetime and cleanup

Buffer views and view reborrows create descriptors without array allocation or
element-budget charge. `values(view)` charges its snapshot length. Snapshots
retain value semantics after view writes, buffer growth, and buffer exit.
Published snapshots use the existing region-promotion and result-copy rules.
Views contain only the scalar types already supported by buffers and mutable
array splits. Native Integer remains unsupported.

The interpreter retires child permissions and restores the parent on normal
completion, return, failure unwinding, and terminal failure. A buffer records
whether its permission is lent. The C backend uses an ordered cleanup list for
borrow restoration and arena release. Pending Fail requests execute the
abandoned scopes' actions before returning or entering a matching handler.
Cleanup restores a buffer before its owning arena is released. A Fail payload
is copied to the target handler before that cleanup can invalidate storage.

A scoped Reader clause can use an active view under the existing evidence
rules. Forwarded requests and Fail unwinding keep the borrow's lifetime.
[Borrowed function parameters](borrowed-parameters.md) pass exclusive
views to named helpers. Resource ownership transfer and escaping resource
closures remain open.

## Analysis and proofs

The relational projection records view regions, the root allocation, child
permissions, current-value versions, and element reads/writes. Nested disjoint
paths contribute `Disjoint` facts. Separate split generations retain possible
overlap. These facts remain conservative analysis results and do not authorize
check removal.

The original straight-line array split/fill proof rule remains available.
[Buffer state verification](buffer-contracts.md) models scoped append,
reserve, snapshots, and nested-view writes. Unsupported state claims stay
unproved. View lengths have a stable nonnegative scalar model, so zero and full-view
split bounds can be established without a buffer state contract.
Reports use [the current rules](vcgen.md#proof-rules); replay rejects earlier rule versions. Runtime
bounds and allocation checks remain enabled in development and normal builds.

Run these commands from the repository root:

```sh
dune exec lc -- run examples/buffer_views.l
dune exec lc -- build examples/buffer_views.l --sanitize -o _build/buffer-views
_build/buffer-views
```

The example's append and separation assertions pass the scoped state rules.
Development mode retains the same memory-safety checks when other functional
goals remain unresolved.

[mutable_views.ml](../tests/mutable_views.ml) checks whole borrows, indexed
writes, reborrows, snapshots, modules, failure order, proofs, and budgets.
[buffer_views.ml](../tests/buffer_views.ml) checks prefix/capacity separation,
empty and endpoint views, relative access, nested separation, suspension and
escape rejection, snapshots, regions, modules, Reader/Fail cleanup, budget and
failure order, replay, and Souffle facts. Structured randomized cases compare
two split boundaries against an independent array model. Sanitized native
cases check access and cleanup. A 64 MiB repeated-view test also requires
storage sharing without snapshot allocation.
