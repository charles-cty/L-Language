# Generic sum types

`Result[A,E]` is the protected prelude sum `Ok(A) | Err(E)`, declared in
[`prelude.l`](../stdlib/prelude.l). It uses the same
checked type, constructors, matching, proof representation and runtime storage
as user sums; it has no separate Core/CBPV or runtime tag.

A sum declaration defines a nominal type and its constructors:

```text
type Option[A] = None | Some(A)
type Choice[A,B] = Neither | Left(A) | Right(B)
type Status = Idle | Failed(String) | Ready(Option[Array[I64,2]])
```

Type parameters stand for complete value types. Arguments can be scalars,
arrays, records, products, Result values, pure function types, and other sum
types. Repeated parameters refer to the same type. The checked type retains
all arguments, including a parameter that occurs in no payload. Thus
`Phantom[I64]` and `Phantom[Nat]` have distinct types even when both use the same
nullary constructor.

Generic constructors need an expected type from an annotation, argument,
record field, product component, or return type:

```text
fun unwrap(value:Option[I64]) => (result:I64) do
    return match value with
        None => 0
        Some(number) => number
    end
end

fun main() => (result:I64) do
    let value:Option[I64]=Some(7)
    return unwrap(value)
end
```

`unwrap(Some(7))` also supplies that context. The current compiler instantiates
each declared generic sum at its use sites. [Generic records](generic-records.md)
and [generic functions](generic-functions.md) also support type parameters.

## Constructors and matching

A bare constructor has no payload: `Idle`. A constructor with parentheses has
one payload: `Failed("reason")`. Multiple declared components form a product:
`type Pair = Pair(Nat,I64)` permits `Pair(3,7)`. Matching binds that product as
one value, so `Pair(values) => values.1` selects its second component. An empty
component list in a declaration denotes a unit payload. A payload constructor
can share its type's name.

Each match must contain each constructor exactly once. Arms can appear in any
order. A payload arm binds one immutable value; a nullary arm has no binder.
The checker rejects missing, duplicate, foreign, and incorrectly shaped
patterns. Nested matches express deeper patterns. Wildcards, guards, and
nested patterns are not implemented.

The scrutinee executes once. The runtime then checks its nominal tag and
executes the selected arm. It reads a payload only for a constructor that has
one. An unselected arm performs no computation or allocation. Constructor
arguments execute from left to right before payload shape checks and allocation.
`None` and `Some(())` are distinct values.

Structural equality compares nominal type identity, the constructor tag, and
its payload. A sum with a function or resource payload has no structural
equality operation. Constructor and type names must be unique within their
declaration namespaces. Local value bindings can shadow constructors.

## Shapes, regions, and SCI

Generic arrays retain their rank and dimensions. Construction, binding,
assignment, calls, returns, and indirect function applications keep shape
guards. Only the active payload needs a shape check. A `None` value causes no
payload access even when its type argument is a nonempty array type.

Dimension parameters still need a stored array witness through a parameter's
record or product fields. An optional sum payload cannot provide the only
witness. When a separate parameter supplies a dimension, the checker and both
backends enforce agreement with each active sum payload.

Sum values use the existing value-copy discipline. Regions promote their active
payload into the destination arena. Copies preserve nested array shape
metadata, record values, and immutable closure captures. Native constructors
retain static nominal and constructor labels. Borrow permissions, scoped
buffers, and effect instances cannot become payloads. Captured dimensions in
sum parameter and result types remain available after closure creation.

A payload constructor charges one logical slot, in addition to its payload's
own allocations. A nullary constructor charges zero slots. Payload evaluation,
shape checking, and allocation can fail. A failed construction publishes no
sum value and follows the existing arena cleanup path. Native copy-depth,
call-depth, and stack limits also apply to sums.

Recursive declarations are rejected, including recursion through records,
functions, arrays, and generic applications. Explicit recursive storage still
requires its representation and ownership rules. [Arrays of ADTs](value-arrays.md)
use the general array element representation.

## Modules, proofs, and execution

`export type Option[A] = None | Some(A)` publishes the concrete definition and
its constructors. Clients use `Alias::Option[I64]`, `Alias::Some(7)`, and
`Alias::None`. Pattern labels use the same qualification. Canonical identities
include the declaring module. Exported sum payloads and function signatures
must use public named types. CLI argument adapters accept exported
constructors and can return instantiated generic sums.

`export opaque type` publishes the nominal type while keeping constructors,
matching, and representation equality private. It permits private named
payload types and masks result printing. See [opaque sums](opaque-sums.md).

`Result` remains a protected prelude name with `Ok` and `Err` constructors. User
declarations cannot replace the type or these constructors. Its matches
use the same exhaustiveness checks and allow either arm order.

Proof expressions preserve nominal tags and payloads. Known constructors
reduce through matching and equality rules. Payload evaluation and shape
obligations remain visible in specifications, including when an arm discards
the payload. [Symbolic match proofs](match-proofs.md) split every constructor
case, retain active payload domains, and carry branch-local state and failure
exits. Function postconditions describe successful
execution. Reports use [the current rules](vcgen.md#proof-rules) and replay through the trusted
verifier.

The normalized Core has sum construction instructions and sum elimination
computations. The relational projection retains payload flow, match binders,
and captured type dimensions. It assigns node kind 22 to construction and 23
to matching. These facts support analysis and do not remove runtime guards.

Run [sums.l](../examples/sums.l) from the repository root:

```sh
dune exec lc -- run examples/sums.l
dune exec lc -- build examples/sums.l --sanitize -o _build/sums
_build/sums
```

[sums.ml](../tests/sums.ml) compares both execution backends, checks active
payload access, generic substitution, nominal identity, branch order,
allocation boundaries, region and closure lifetimes, module interfaces, CLI
adapters, proof domains, replay, and independent tag/payload models. Native
cases use ASan and UBSan.
