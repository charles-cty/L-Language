# Borrowed parameters in ordinary function values

Borrowed access is supported by ordinary arrows and lambdas:

```text
fun makeEditor() => (r:fn(borrow Buffer[Nat])->()) do
    return fun(b:borrow Buffer[Nat])=>do
        bufferReserve(b,4)
        bufferTruncate(b,0)
        assert tryAppend(b,[7,11])
    end
end

fun apply(edit:fn(borrow Buffer[Nat])->(),b:borrow Buffer[Nat]) do
    edit(b)
end
```

The returned function owns no buffer permission. Each invocation borrows its
caller's argument. The function can be returned, copied, stored in records and
sums, passed through generic functions, or exported through a module signature.
`borrow MutSlice[T]` works in the same positions.

Ordinary closures cannot retain a resource. A generic scalar element type
`A` can occur in `borrow Buffer[A]` and `borrow MutSlice[A]`. A borrowed
permission cannot become an ordinary result, record field or copied tuple.

## Scoped resource bindings

```text
buffer b:Nat capacity 2 do
    let borrow push=fun(x:Nat)=>tryAppend(b,[x])
    assert push(1)
    assert push(2)
    borrow splitMutChecked(b,1) as (left,right) do
        let borrow pair=(left,right)
        fill(pair.0,7)
        fill(pair.1,9)
    end
    return bufferValues(b)
end
```

The local function is lifted with hidden borrowed parameters. A call
checks the current permissions against explicit arguments, handler
footprints and suspended parents. The function cannot be copied into
an alias or returned. The pair is a nonallocating package of disjoint
permissions. Projections resolve to the original resource identities.
The package itself cannot be used as an ordinary value. A [borrowed
effect request](custom-effects.md#borrowed-requests) can temporarily
pass one permission to a handler. Examples and negative cases are in
[storage_protocols.ml](../tests/storage_protocols.ml).

## Calls and effects

Named and indirect calls share the resource-argument check. Each argument must
name an active resource binding. Exclusive arguments must denote distinct
resources or disjoint paths in one split tree. A parent remains suspended while
its views are live. Argument evaluation stays in source order.

Checks include callback effect rows and the captured resources of resumable
handlers. Unknown footprints remain rejected where they could overlap a borrowed
argument. An abortive handler executes after abandoned borrows are restored.
Effectful indirect calls inside a borrow check suspended parent permissions.
Rank lifting requires value parameters; it cannot bypass these checks by
regarding a resource as a rank-zero value.

An empty effect row does not make a borrowed arrow referentially transparent:
`fn(borrow Buffer[Nat])->() effects {}` can truncate its argument. The effect
row and access permission describe different dimensions of a call.

## Proofs and analysis

For a known lambda with an empty effect row, the verifier evaluates its body
under the actual resource states. Buffer updates return to the caller's binding;
slices refer to the caller's symbolic interval. Bounds, assertions, loop
obligations and totality checks remain active. This supports proofs of truncation
to zero and filling a known slice.

An unknown borrowed arrow carries no postcondition. The verifier creates fresh
states for its arguments using the same mechanism as named calls. Untouched
buffers and disjoint slice intervals retain their facts. Previous contents of a
passed resource cannot establish its current contents. Unknown termination or
failure behavior is not inferred from an empty effect row. Effectful calls
retain the existing conservative handler-state treatment.

The relational projection records borrowed lambda parameters in the same
`BorrowedParameter` relation as named functions. Indirect-call analysis can
substitute actual resources into a lambda's read/write footprint. Unknown
targets remain explicitly unknown.

## Runtime and tail calls

Both backends pass resource descriptors. The interpreter rejects duplicate and
overlapping exclusive arguments for named and closure calls. Native buffer
growth obtains the owning arena from the passed descriptor.

Native tail calls distinguish borrowed descriptors inside a closure argument
pack from ordinary values. Slices keep their original storage; locally owned
backing allocations move to the successor frame when required. Buffers retain
their owning arena. The machine invokes the typed closure entry directly for
borrowed arrows, preventing the general dispatcher from copying a slice as an
ordinary array. Arity checks remain active. Returned values use normal copying
and shape checks; resource permissions are never copied as return values.

[borrowed_arrows.ml](../tests/borrowed_arrows.ml) covers ordinary and generic
function values, module interfaces, aliases, mutable callbacks, frame preservation,
totality, stale-state rejection, effect cleanup, native tail-call storage,
ASan/UBSan and relational write substitution.
