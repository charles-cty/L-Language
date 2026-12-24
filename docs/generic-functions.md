# Generic functions

Named functions can bind value types before their Nat dimensions:

```text
fun identity[A](value:A) => (result:A) do
    return value
end

fun first[A,n:Nat](values:Array[A,n]) => (result:A)
    requires n>0
do
    return values[0]
end
```

Each unannotated binder is a type parameter. Each `:Nat` binder is a dimension.
The checker rejects duplicate binders, type binders after dimensions, and
built-in type names used as binders. Dimensions need a stored array witness
in the parameters, as for ordinary dimension-parametric functions.

## Definition and call checking

The body is checked once with a distinct rigid type for each type binder.
An `A` value can be returned, passed to another generic function, captured in
an immutable closure, or stored in an array, product, record, or sum. The body
can index and reverse `Array[A,n]` because the array structure is known.
It cannot add, compare, index, or take the size of an arbitrary `A` value.
Declare [capability constraints](implicit-evidence.md) for overloaded operations,
or supply an explicit typed callback.

Use `T:Copy` when a function duplicates a value of type `T`. The checker
also infers this requirement from the body and propagates it through calls.
[Affine values](affine-values.md) can pass through unconstrained functions
such as `identity`. A parameter of type `borrow T` can observe a binding
without taking ownership.

Each direct call gets fresh inference variables. The declared result context
constrains them first. Arguments then contribute type information in source
order. A callback parameter can determine the numeric type of later literal
arguments.

```text
fun apply[A,B](f:fn(A) -> B,value:A) => (result:B) do
    return f(value)
end

fun main() => (result:Nat) do
    return apply(fun(x:Nat)=>x+1,7)
end
```

Calls infer types from nested arrays, products, records, sums, Result values,
and pure arrows. Result context also permits a parameter that appears only
in the result, such as `empty[A]() => (result:Array[A,0])`. An unresolved
parameter is an error. There is no explicit type-application syntax.

Unconstrained numeric literals use I64. An annotation supplies another type
when no argument or result context determines it. Generic record and sum
constructors still need their expected nominal type. Local bindings do not
generalize value-type parameters. Inferred lambdas can generalize their
[outer effect row](effect-rows.md#unifying-callback-rows).

## Named functions as values

A function name can appear wherever an arrow type is expected, including a
local annotation, callback argument, record field or return expression.

```text
fun identity[A](x:A) => (r:A) effects {} do return x end

fun apply[A,B](f:fn(A)->B,x:A) => (r:B) do return f(x) end

fun main() => (r:(Nat,Bool,Array[Nat,2])) do
    let f:fn(Nat)->Nat=identity
    let b=apply(identity,true)
    let xs:Array[Nat,2]=[3,7]
    return (apply(identity,42),b,map(f,xs))
end
```

The result is `(42,true,[3,7])`. In each call to `apply`, the signature of
`identity` equates the input and output types before the checker reaches
the second argument. The result context selects `Nat` for `42`. In the other
call, `true` selects `Bool`. If a named callback needs implicit methods, the
checker can finish selecting them after later arguments determine the target
type. Runtime argument evaluation stays left to right.

Each occurrence selects one instance. The binding `f` above accepts only
`Nat`. Writing `let f=identity` leaves the type argument unknown and is
rejected. A monomorphic name with a complete signature needs no annotation.
A local binding shadows an unqualified function name.

The checker builds a closure whose body calls the declaration with fresh
parameters. Creating the closure does not execute the function. The call
still needs evidence for its preconditions, and `map` still requires a
[total callback](closures.md#application-and-shapes). Array combinators
such as `rank(identity,0)` supply cell types. To pass explicit instance
arguments or adapt an exact effect row, write a lambda such as
`fun(x:Nat)=>query[service](x)`.

## Execution and safety

Both backends share one erased implementation per named generic function.
Core records the instantiated formal types at each call; normalized Core
preserves them. All operands execute from left to right before the call.
The caller checks instantiated argument shapes, and it checks the instantiated
result shape after return. The function body retains checks for its known
array and aggregate structure. Dynamic shape disagreement fails with
`ShapeMismatch`. Incompatible constant shapes are rejected during checking.

Values keep the existing destination-arena copy and region rules. Type
arguments add no logical allocation charge. Returned arrays, nested values,
and closure captures survive scratch and region cleanup. Allocation failure
uses the normal cleanup path. Type arguments cannot contain resource
permissions. Generic calls cannot carry a borrowed slice out of its SCI scope.

Native instantiations also pass the native type checks. `Integer` remains
available in the interpreter and rejected by the C backend. Native call-depth,
aggregate-copy, frame-size, and stack-envelope limits remain enabled.

## Contracts, modules, and evidence

Contracts are checked under the same rigid types as the body. Array dimensions
can support contracts such as `ensures result==n` for a function that returns
`size(values)`. An unconstrained parameter grants no numeric or equality operations.
Call preconditions require proof before execution admission. Callee
postconditions become available only after their obligations pass. Undefined
specification expressions keep their domain obligations.

Module signatures can rename type, dimension, parameter, and result binders:

```text
module Generic

signature fun identity[A](value:A) => (result:A) end

fun identity[B](input:B) => (output:B) do
    return input
end
```

Binder counts and instantiated interface structure must agree. Public types
must remain visible through the interface. Imported generic names support
direct calls, contextual function values, array callbacks and CLI argument adapters.

Proof reports use [the current rules](vcgen.md#proof-rules). Replay checks the source and rule version and
reruns the trusted verifier. General higher-order behavioral contracts,
local value-type generalization, resource polymorphism,
and general abstract type aliases remain open.

Run [generic_functions.l](../examples/generic_functions.l) from the repository
root:

```sh
dune exec lc -- run examples/generic_functions.l
dune exec lc -- prove examples/generic_functions.l
dune exec lc -- build examples/generic_functions.l --sanitize -o _build/generic-functions
_build/generic-functions
```

[generic_functions.ml](../tests/generic_functions.ml) checks rigid definition
typing, call inference, nested instantiation, dimension contracts, modules,
proof replay, region and closure lifetimes, SCI rejection, allocation
boundaries, native type restrictions, and independent structured value
models. Native execution uses ASan and UBSan.
