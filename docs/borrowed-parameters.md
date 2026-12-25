# Borrowed resource parameters

Named functions can receive exclusive slices and scoped buffers.

These storage parameters differ from a read-only [`borrow T`](affine-values.md)
parameter, which can observe ordinary values such as records and sums.
`Buffer[T]` and `MutSlice[T]` currently hold numeric or Bool elements. Whole
views and indexed writes apply to this sequence storage. General exclusive
borrows of arbitrary records and their mutable fields need further rules.

Pass a complete mutable vector through `borrow mutView(xs) as view do ... end`.
Inside that scope, use `rewrite(view,other)` when the two arguments have
disjoint permissions. A helper can write `view[i]:=value` or call `viewWrite`.
The [mutable-view example](../examples/mutable_view.l) uses a single borrowed
parameter to update every element.

```text
fun rewrite(left:borrow MutSlice[Nat],right:borrow MutSlice[Nat]) do
    fill(left,17)
    fill(right,19)
end

fun grow(output:borrow Buffer[Nat])
    requires bufferLength(output)<6
    ensures bufferValues(output)==concat(old(bufferValues(output)),[23])
do
    bufferReserve(output,6)
    assert tryAppend(output,[23])
end
```

The arguments must be direct resource bindings. The function receives permission
for the duration of the call. Its return restores that permission. A normal
value result can be a scalar observation or an immutable snapshot. The syntax
applies to direct parameters of named functions, lambdas and
[ordinary function arrows](borrowed-arrows.md). Resource permissions themselves
cannot occur in local value annotations, result types or aggregates. A function
value with borrowed parameters does not contain its future arguments’ permissions.

Elements are Bool, Nat, I64, or Integer. Integer remains executable only in the
interpreter. Native type checking also rejects Integer in an unused borrowed
parameter.

## Calls and interference

Operands evaluate in source order before the call starts. The checker then
requires each borrowed argument to identify a distinct resource or a disjoint
path in the same split tree. The same slice or buffer cannot fill two exclusive
parameters. A buffer and one of its live views cannot be passed together: the
view has already suspended the parent buffer. Descendants of one split can be
passed with a disjoint sibling.

The body can read, write, fill, snapshot, and split a slice. It can append,
reserve, snapshot, and borrow the initialized prefix of a buffer. Recursive
calls and forwarding use the same checks. Borrowed bindings remain permissions:
the body cannot copy them into another binding, store them in an aggregate,
return them, or capture them in an escaping closure. Resource transfer and
resource-bearing ordinary values require further rules.

Reader instances introduce a second route to a resource through their clause
captures. The checker includes these captures in call interference checks.
A clause that captures the same buffer or an overlapping view is rejected when
that resource is also borrowed by the call. A clause that uses a disjoint
sibling view is permitted. The capture scan follows nested Reader requests.
An unknown resumable-handler capture footprint is conservatively rejected for a borrowed
call. This includes forwarding a formal Reader instance together with a
borrowed argument. General footprint contracts remain open.

Fail instances can cross borrowed calls. Their clauses run after abandoned
callee scopes return their permissions. A failure clause can therefore use a
buffer restored by the discarded call. The existing cleanup order still applies:
restore local borrows before freeing their owner arenas, and copy a Fail
payload before unwinding its storage.

## Storage and runtime boundaries

The interpreter passes the existing resource descriptor. It validates active
permissions and element types at invocation. Its host entry path also rejects
overlapping slice arguments and duplicate exclusive buffer arguments. A slice
keeps its relative start/end offsets, so a callee cannot index outside its
borrowed interval.

The C backend passes descriptors as LValue parameters. A buffer descriptor
carries its owner arena. `bufferReserve` in a callee uses that owner, including
when called from a nested region or a scoped Reader clause. The replacement
survives callee scratch cleanup. The callee releases only the temporary storage
it acquired; its caller still owns the passed resource.

Returned snapshots use destination-arena copies. Allocation failure and
terminal failure retain the checked runtime cleanup paths. Call/copy depth,
native frame and stack limits, bounds, shape, arithmetic, and allocation guards
remain enabled. CLI entry adapters require ordinary values; a borrowed entry
must be called by L code with a valid owner.

## Interfaces, analysis, and verification

Module signatures compare the borrowed family and scalar type after parameter
renaming. Clients call exported functions with their own scoped resources.
An implementation cannot replace a Nat slice with an I64 slice or replace a
borrowed parameter with an ordinary value parameter.

The relational projection emits `BorrowedParameter(fn,ordinal,binding)`.
Call summaries substitute the actual resource at that ordinal. A forwarded
write therefore reaches the actual left view, while a read of a separate
right view keeps its footprint. Private resource sites retain their existing
function-relative summary identities. The facts remain conservative analysis
results and do not authorize guard removal.

Borrowed parameters support [state contracts](borrowed-contracts.md), including
entry snapshots with `old(...)`, current-state call preconditions, and
established normal postconditions. Calls create fresh passed-resource states
and preserve untouched resources and disjoint intervals. Unproved contracts
cannot preserve stale length/content facts. [Higher-order borrowed arrows](borrowed-arrows.md) share the access checks;
explicit resource/region/interval binders remain open. Permissions determine
the current parameter footprint.

Proof reports use [the current rules](vcgen.md#proof-rules) and replay through the trusted verifier. The
frontend interference checker, runtime descriptors, analysis rules, lowering,
cleanup, and primitive implementations remain trusted.

Run [borrowed_parameters.l](../examples/borrowed_parameters.l):

```sh
dune exec lc -- run examples/borrowed_parameters.l
dune exec lc -- build examples/borrowed_parameters.l --sanitize -o _build/borrowed-parameters
_build/borrowed-parameters
```

The length precondition and reserve operation inside `grow` establish room for
the append. See [borrowed_contracts.l](../examples/borrowed_contracts.l) for a
caller proof that also propagates exact contents and capacity preservation.

[borrowed_parameters.ml](../tests/borrowed_parameters.ml) checks disjoint and
overlapping calls, nested forwarding, recursion, region ownership, Fail
cleanup, Reader footprints, snapshots, native Integer rejection, allocation
boundaries, module renaming, CLI entry rejection, proof replay, stale-state
rejection, relational substitution, and independent relative-index models.
Native cases use ASan and UBSan.
