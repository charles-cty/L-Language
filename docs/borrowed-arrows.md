# Functions with borrowed parameters

The [downward reference rule](values-and-references.md) also applies to function
values. A function can accept a borrow on each call without retaining it.

```text
fun apply(edit:fn(borrow mut Nat)->(),value:borrow mut Nat) do
    edit(value)
end

fun main() => (result:Nat) do
    var value:Nat=3
    let increment=fun(x:borrow mut Nat)=>do x:=x+1 end
    apply(increment,value)
    return value
end
```

Such functions can be copied, returned, stored in records or sums, passed
through generic functions, and exported by a module. Their actual borrowed
arguments remain within each call. An escaping closure cannot capture an
active reference.

## Local helpers

Use `let borrow` for a helper that captures current permissions:

```text
borrow mut value as reference do
    let borrow increment=fun()=>do reference:=reference+1 end
    increment()
end
```

The helper stays within this scope. It cannot be copied into an ordinary
alias or returned. A local `let borrow pair=(left,right)` packages disjoint
container permissions for use in the same scope; it creates no owned result.

## Effects and verification

Calls check argument overlap, callback captures, and handler footprints.
An empty effect row still permits mutation of an explicitly borrowed argument.
Unknown callbacks supply no state postcondition. The verifier forgets facts
about affected locations and uses only established contracts afterward.

Both backends retain caller-owned storage through lower calls. Native frames
that own live value references stay alive during those calls. A stored or
detached continuation cannot retain an external reference. Details of
container state contracts are in [borrowed contracts](borrowed-contracts.md).

Tests: [value references](../tests/second_class_references.ml),
[borrowed arrows](../tests/borrowed_arrows.ml), and
[scoped resource helpers](../tests/storage_protocols.ml).
