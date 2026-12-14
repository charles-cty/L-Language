# Opaque record exports

`export opaque record` publishes a nominal type with its type and dimension
parameters. Its fields and constructor remain available only in its defining
module's implementation and private proofs.

```text
module Sealed

record Payload do amount:Nat end
export opaque record Counter do payload:Payload end

signature fn make(value:Nat) returns(result:Counter) end
signature fn read(counter:Counter) returns(result:Nat) end

fn make(value:Nat) returns(result:Counter) do
    return Counter{payload=Payload{amount=value}}
end

fn read(counter:Counter) returns(result:Nat) do
    return counter.payload.amount
end
```

A client names the type through an import alias and obtains values through
public functions:

```text
import "sealed.l" as S

fn main() returns(result:Nat) do
    let counter:S::Counter=S::make(19)
    return S::read(counter)
end
```

Private named types can occur inside an opaque representation. A transparent
public record still requires public field types. Opaque declarations require
a module header. The full example, including increment and a nested region, is
in [sealed.l](../examples/modules/sealed.l) and
[opaque_main.l](../examples/modules/opaque_main.l).

## Access and value semantics

Clients can bind, copy, pass, return, and capture opaque values. Arrays,
products, records, sums, and Result payloads can contain them. Clients can read
their own transparent container fields to obtain an opaque value, then pass it
to a public operation. Ordinary value promotion and closure copying preserve
the representation after scratch and region cleanup.

Clients cannot construct the opaque record, select its fields, or compare its
representation with `==`, `!=`, or lifted `eq`. The structural-equality check
recurses through aggregate types. Wrapping an opaque value in an array, product,
sum, or Result grants no equality permission. A module can publish a comparison
function with the semantics it chooses. Its own implementation can compare its
opaque representations.

Runtime result printing emits `Module::Type{...}`. It hides field names and
values, including when the record occurs inside another returned value. An empty
opaque record has the same printing rule. The interpreter records this property
on record values. The C runtime uses absent printable field metadata and keeps
the existing LValue layout. Deep copying preserves that metadata.

The checked Core, diagnostic dumps, native code, and trusted host APIs still
contain the representation required for execution. The feature enforces the L
source interface boundary. It supplies no process isolation or binary secrecy.

## Generic shapes and safety

Generic and dimensioned opaque records use the same application syntax as
transparent records:

```text
export opaque record Box[A,n:Nat] do data:Array[A,n] end
```

Every dimension still needs a stored array witness. Internal field traversal
recovers that witness at calls, including empty arrays. The dimension is part
of the public type application. It is available to a generic client function
that declares it; field access remains private. Opaque types keep nominal module
identity and explicit generic arguments, including unused type arguments.

Opacity grants no resource permissions. Records retain complete initialization,
recursive shape checks, allocation budgets, and destination-arena copying.
Capabilities, borrowed slices, and buffers cannot become record fields. Failure
cleanup and native call/copy/stack limits retain their existing rules.

## Specifications and proof scope

Public signature clauses and exported theorem statements cannot select opaque
fields or use structural equality on them, including statements in the defining
module. These statements can call exported observations such as `read`, subject
to the verifier's existing domain and function-proof rules.

Private implementation contracts, function-body claims, and private theorems
can use their defining module's representation. An exported theorem's proof may
also use private facts while its statement keeps the public boundary. The module
resolver records theorem origins. Proof elaboration preserves those origins
when it creates temporary checking functions. A client theorem receives its
own module scope and cannot inherit the library's field permissions.

Reports use [the current rules](implementation-status.md#proof-rules) and list `opaque_records`. Source fingerprints include
the declarations and module origins. Replay rejects earlier rule versions and
reruns the trusted verifier. Representation hiding, type checking, proof
translation, execution, and cleanup remain trusted compiler work. Independent
certificates and Lean/Rocq mechanization remain deferred.

```sh
dune exec lc -- prove examples/modules/opaque_main.l --json _build/opaque.json
dune exec lc -- replay examples/modules/opaque_main.l -o _build/opaque.json
dune exec lc -- build examples/modules/opaque_main.l --sanitize -o _build/opaque
_build/opaque
```

[opaque_records.ml](../tests/opaque_records.ml) checks public operations,
private nested representation types, generic dimension recovery, aggregate
storage, closure lifetime, private and imported proofs, masked output, rejected
constructor/field/equality access, public specification restrictions, CLI
adapters and execution policies, replay, and sanitized native execution.
Independent host values check constructor/observation roundtrips over distinct
contents. [Opaque sums](opaque-sums.md) provide the corresponding constructor,
match, and equality boundary for sum types. [Named signatures](modules.md)
also support abstract record types and private representation invariants.
The compiler still checks the complete source graph.
