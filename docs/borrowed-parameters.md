# Borrowed parameters

[Values and downward references](values-and-references.md) define the common
model: values are independent, references pass down, and owned results return
up. A parameter's access lasts for its call.

```text
fun increment(value:borrow mut Nat) do
    value:=value+1
end

fun main() => (result:Nat) do
    var value:Nat=3
    increment(value)
    return value
end
```

`borrow T` permits reading, including affine observations. `borrow mut T` permits reading and writing a
copyable value, including a record, product, sum, or array. Variables, fields,
product components, and array elements can be passed directly. An active
reference can be forwarded to another borrower. The result is an owned value.

## Containers

`borrow mut Buffer[T]` can append, reserve, truncate, and snapshot initialized
storage. `borrow mut MutSlice[T]` can read, write, fill, and split an interval.
Container permissions require an explicit `mut`, including `borrow mut Store[T]`.
Buffer and slice elements are Bool, Nat, I64, or Integer; native execution
supports the first three. Buffer growth retains the caller's owner arena.

## Calls

Operands complete in source order. Writable arguments must identify distinct
locations or established disjoint parts of one location. The checker also
checks captures reached through callbacks and resumable effect handlers.
An unknown footprint is rejected when it can overlap the call's arguments.
Abortive effects end abandoned borrows before the outer handler continues.

Named functions, lambdas, and ordinary function arrows use the same access
checks. A function value can describe a future borrowed argument without
owning that argument. See [borrowed function values](borrowed-arrows.md).

## Contracts and interfaces

Contracts describe current values and entry snapshots with `old(...)`.
Unknown writes invalidate the affected facts. Established contracts can retain
facts about untouched locations. See [borrowed contracts](borrowed-contracts.md).

Module interfaces retain the parameter's value type and access mode. CLI entry
adapters accept owned values; borrowed entries must be called from L code.
Analysis records borrowed parameters and their substituted read/write
footprints. Native execution retains runtime guards and ordered cleanup.

Tests: [value references](../tests/second_class_references.ml),
[resource parameters](../tests/borrowed_parameters.ml), and
[borrowed arrows](../tests/borrowed_arrows.ml).
