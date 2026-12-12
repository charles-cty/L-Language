# Opaque sum exports

`export opaque type` publishes a nominal sum type and its type parameters.
The defining module keeps its constructors, matching, and representation
equality private. Public functions create and observe values:

```text
module Selection

record Payload do value:Nat end
export opaque type Choice = Empty | Selected(Payload)

signature fn make(value:Nat) returns(result:Choice) end
signature fn read(choice:Choice) returns(result:Nat) end

fn make(value:Nat) returns(result:Choice) do
    return Selected(Payload{value=value})
end

fn read(choice:Choice) returns(result:Nat) do
    return match choice with
        Empty=>0
        Selected(payload)=>payload.value
    end
end
```

A client imports the module and calls `S::read(S::make(19))`. It can name
`S::Choice`, store values in arrays and other aggregates, copy them, capture
them in immutable closures, and pass them as operation payloads. The public
type has the same nominal identity across those paths. Private named types
can occur in the representation. Transparent exported sums still require
public payload types. An opaque declaration requires a module header.

## Representation access

Imported constructors are absent from the public name table. Core checking
also requires the defining module for construction and matching, including
when a constructor shares the public type's name. Forwarding a value through
another module grants that module no representation access.

Structural `==` and `!=` require access to every opaque representation inside
the operand type. An array, product, record, Result, or transparent sum cannot
grant access to a wrapped opaque value. The defining module can publish its
own comparison function. Existing function and resource equality restrictions
still apply.

Public function contracts and exported theorem statements use public
observations. They cannot construct, match, or compare the hidden
representation, including in the defining module. Private implementation
contracts, function-body claims, private theorems, and exported theorem proofs
retain their module's representation access. The statement/proof distinction
uses the same origin rules as [opaque records](opaque-records.md).

## Generic values and storage

Generic declarations use the ordinary sum application rules:

```text
export opaque type Box[A] = Boxed(A)
```

The explicit arguments remain part of the type, including unused arguments.
Arguments can include arrays with dimensions. All existing active-payload
shape checks remain enabled on construction, binding, calls, and returns.
An inactive payload has no storage to inspect. A sum alone cannot supply a
function dimension witness; a separate array, product, or record parameter
must provide that witness.

Opaque sums keep value semantics and recursive initialization, permission,
allocation, copy-depth, and region rules. Abortive payload promotion and
closure copying preserve the value after scratch cleanup. Representation
fields cannot contain borrowed slices, buffers, or effect instances.

Result printing emits `Module::Type{...}` for every constructor, including
nullary constructors and sums with only one constructor. It hides the
constructor name and payload when nested in other values. The interpreter
marks these values explicitly. The C runtime retains nominal tags and payloads
and omits printable constructor metadata. Its existing value layout and deep
copy operations preserve that property.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules) and list `opaque_sums`. Source fingerprints include
the declaration and its module origins. Replay rejects older rule versions
and reruns the trusted verifier. These checks enforce the source interface;
Core dumps, generated code, and trusted host APIs retain the representation.
General abstract aliases, module invariants, independent certificates, and
Lean/Rocq mechanization remain further work or deferred work.

Run the [example](../examples/modules/opaque_sum_main.l):

```sh
dune exec lc -- prove examples/modules/opaque_sum_main.l --json _build/opaque-sum.json
dune exec lc -- replay examples/modules/opaque_sum_main.l -o _build/opaque-sum.json
dune exec lc -- build examples/modules/opaque_sum_main.l --sanitize -o _build/opaque-sum
_build/opaque-sum
```

It prints `(19,Choice::Selection{...},Choice::Selection{...})`.

[opaque_sums.ml](../tests/opaque_sums.ml) checks public observations, private
payload types, generic and inactive payloads, shape failures, zero-length
arrays, aggregate equality rejection, source and CLI access, shared type and
constructor names, public/private proof scope, transitive modules, closure and
failure lifetimes, masked output, replay, and sanitized native execution.
Structured host inputs compare construction and observation with independent
numeric values.
