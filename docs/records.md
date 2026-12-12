# Named records

Records give structured values a nominal type. The parser, checked Core,
normalized execution, interpreter, native backend, module loader, relational
projection, and proof rules support them.
Records also accept [type parameters](generic-records.md), including declarations
that mix types and Nat dimensions.

```text
record Point do x:I64,y:I64 end

fn copy(point:Point) returns (result:Point)
    ensures result.x==point.x
    ensures result.y==point.y
do
    return Point{y=point.y,x=point.x}
end

fn main() returns (result:I64) do
    let point=Point{x=3,y=7}
    return copy(point).y
end
```

Each constructor supplies every declared field once. Field order in a
constructor can differ from declaration order. Field expressions execute in
source order. The runtime then checks their shapes and allocates the record.
Storage, printing, equality, and field indices use declaration order. A failure
in a field expression stops construction and follows normal arena cleanup.
Empty records use `record Empty do end` and `Empty{}`.

Record names determine type identity. Two declarations with the same field
types have distinct types. The checker rejects missing, duplicate, unknown,
and incorrectly typed fields. Named access uses `point.x`; numeric projection
continues to select product components. Products and pure function fields pass
their expected types to nested literals and lambda results.

## Dimensions

```text
record Packet[n:Nat] do data:Nat[n],origin:I64 end

fn count[n:Nat](packet:Packet[n]) returns (result:Nat) do
    return n
end

fn main() returns (result:Nat) do
    let packet:Packet[3]=Packet{origin=7,data=[3,7,11]}
    return count(packet)
end
```

A dimensioned constructor needs an expected record type. An annotation,
function argument, record field, or return type supplies it. Thus
`count(Packet{data=[3,7,11],origin=7})` also works. The current constructor has
no explicit dimension-argument syntax. A constructor without this context is
rejected when its record declares dimensions.

Each record dimension must reach an array shape through stored record or
product fields. The same rule applies to function dimensions in parameter
types. Function signatures and optional Result branches cannot supply the only
witness. This rule makes dimension recovery possible at each call, including
when an array has an empty axis. Phantom dimensions are rejected.

Calls infer dimensions through nested records and products. Both backends check
all active array fields, including shared dimensions across arguments and
Result payloads. Dynamic arrays retain runtime shape checks at record
construction, binding, assignment, calls, and returns. A record cannot hide a
shape mismatch behind an unused field.

## Storage and SCI

Records have value semantics. Fields can contain scalars, strings, arrays,
products, records, Result values, and immutable closures. A record stores a
snapshot of a mutable array's current value. Later mutation of the source does
not change the stored value. A mutable record binding can be replaced with a
complete value. Individual field assignment is not implemented.

Borrow permissions, buffers, and effect instances cannot become record fields.
SCI checks and closure capture rules apply to the contained values. Native
promotion copies record contents into the destination arena, including arrays,
shape metadata, and closure captures. Record names and field labels use static
program metadata. Region exit and function return preserve those values.

The logical allocation budget charges one slot per record field, in addition
to each field expression's own allocations. Native storage allocation and
copy-depth limits remain checked. A failed construction publishes no record.

## Modules and verification

Use `export record Point do x:I64,y:I64 end` inside a module to publish a
concrete record definition. Clients use `Alias::Point` in types and constructors.
An exported function signature or record cannot expose a private record.
Imported nominal identities include their declaring module. Abstract record
exports remain open. [Generic records](generic-records.md) now support type
arguments and mixed dimension parameters. Records can
contain instantiated [generic sums](sums.md).

CLI argument adapters accept exported qualified constructors and preserve
explicit type and dimension arguments from Core return types. For a quantifier whose domain is a
record field, parenthesize the domain: `forall x in (packet.data). x>=0`.

Proof expressions retain nominal constructors and declaration-order fields.
Projection rules reduce known constructions. Scalar field projections can
enter the linear-arithmetic solver. Dimension contracts instantiate through
stored arrays. Contract expressions keep obligations for every evaluated field
and for shape checks, even when a later projection selects one field.
Function postconditions describe successful execution; runtime failures keep
their checked execution paths.

Reports use [the current rules](implementation-status.md#proof-rules). Replay checks the source artifact and reruns the trusted
verifier. Record declarations participate in source fingerprints. Recursive
record storage remains open. [Arrays of records](value-arrays.md) now execute
with recursive shape checks and value promotion.
Lean/Rocq semantic mechanization remains deferred.

[records.l](../examples/records.l) runs and builds from the repository root:

```sh
dune exec lc -- run examples/records.l
dune exec lc -- prove examples/records.l
dune exec lc -- build examples/records.l --sanitize -o _build/records
_build/records
```

[records.ml](../tests/records.ml) checks both execution backends, construction
order, shape and budget boundaries, zero-sized dimensions, nested values,
region and closure lifetime, module visibility, CLI adapters, proof replay,
and independent structured record models. Native cases use ASan and UBSan.
