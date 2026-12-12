# Generic records

Records can bind value-type parameters before their Nat dimensions:

```text
record Box[A] do value:A end
record Pair[A,B] do first:A,second:B end
record Block[A,n:Nat] do data:Array[A,n] end
```

`Block[Nat,3]` has a Nat vector field of length three. Type arguments can be
scalars, arrays, products, records, sums, Result values, or pure functions.
Nested applications such as `Box[Box[I64]]` and `Block[Option[I64],3]` use
the same named-type elaboration path as [generic sums](sums.md).

Each type binder has no annotation; each dimension binder uses `:Nat`. Type
binders must precede dimensions. Arguments use that same order. The checker
rejects wrong arity, a number in a type position, a type in a dimension
position, duplicate binders, unknown types, and built-in type shadowing.
Type binders are local to the record declaration.

## Constructors and context

A generic constructor needs an expected record type. An annotation, function
parameter, field, array element, product component, or return type supplies it:

```text
fn main() returns (result:Block[Box[I64],2]) do
    return Block{data=[Box{value=3},Box{value=7}]}
end
```

The constructor supplies every field once. Field expressions execute in source
order; storage and printing use declaration order. Nested constructor and
lambda result checks receive the instantiated field types. No explicit type
arguments are attached to a constructor expression in the current syntax.

Named functions can accept concrete generic records and bind their dimensions:

```text
fn copy[n:Nat](block:Block[Nat,n]) returns (result:Block[Nat,n])
    ensures result.data==block.data
do
    return block
end
```

The caller infers n through stored arrays, including nested record and product
fields. A dimension needs a witness for every possible instantiation of the
record. An optional sum payload, phantom argument, function signature, or array
element cannot provide the only witness. Thus a call can recover dimensions
even when the element array is empty. [Generic functions](generic-functions.md)
can bind both record element types and stored dimensions.

## Type identity

The checked record type stores the nominal name, all type arguments, all
dimension arguments, and instantiated fields. Its identity does not depend on
whether a field happens to use a parameter:

```text
record Marker[A] do end
```

`Marker[I64]` and `Marker[Nat]` are distinct types. Passing one to a parameter
of the other type or comparing them is rejected. `Marker[Box[I64]]` retains
the complete nested type argument despite having no fields.

Native storage erases static type arguments. Checked calls preserve nominal
and argument identity, and contained array shapes keep their runtime guards.
This uses the same execution discipline as generic sums. Function-typed fields
retain their argument/result shape guards when called.

## Lifetime and modules

Generic records use [record value semantics](records.md). Arrays, closure
captures, immutable snapshots, and active sum payloads survive region and
function return through destination-arena copies. Allocation failure publishes
no record and follows normal cleanup. The logical allocation budget charges
stored fields and field expressions; unused type parameters add no value slots.
SCI checks still reject stored permissions and mutable-location captures.

The module loader supports `export record Box[A] do value:A end` and mixed
type/dimension definitions. Clients use `Alias::Box[I64]` in types and
`Alias::Box{value=7}` in expressions. Type arguments resolve as types; dimension
arguments resolve as value binders. Interface dimension binders can be renamed
without changing concrete type arguments. A private type cannot appear in a
public argument, including an unused argument of `Marker[A]`.

CLI adapters recover record return types from explicit Core arguments. They
preserve nested generic arguments, dimension instances, and unused parameters.
The earlier field-based dimension reconstruction is no longer needed.

## Verification and current limits

Existing record field and equality rules apply after instantiation. Contract
expressions retain field evaluation and shape obligations. Structured proof
records include argument-aware type names. Reports use [the current rules](implementation-status.md#proof-rules), and
replay rejects earlier rule versions and changed declarations.

Recursive value storage, abstract exported representations,
and general generic behavioral contracts remain open. Runtime guards remain
enabled. Lean/Rocq semantic mechanization remains deferred.

Run [generic_records.l](../examples/generic_records.l) from the repository root:

```sh
dune exec lc -- run examples/generic_records.l
dune exec lc -- prove examples/generic_records.l
dune exec lc -- build examples/generic_records.l --sanitize -o _build/generic-records
_build/generic-records
```

[generic_records.ml](../tests/generic_records.ml) checks argument kinds, unused
parameter identity, nested applications, mixed dimensions, shape boundaries,
region and closure lifetimes, modules, CLI adapters, allocation limits,
proof replay, and independent field/index/dimension models. Native cases use
ASan and UBSan.
