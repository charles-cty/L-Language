# Native closures and calls

Pure function values execute in both backends. They can be returned,
selected by a branch, stored in products or Result, captured by another closure,
and passed through a checked arrow-typed parameter. Source closures still reject
mutable captures and captured resource permissions. They can accept
[borrowed parameters](borrowed-arrows.md) without retaining those permissions. Effectful bodies use
[arrow effect rows](effect-rows.md); scoped instance captures cannot escape
their handler lifetime.

An [affine function](affine-values.md) has a type such as
`affine fn(Nat)->Nat`. Capturing a single-use value makes the closure
single-use. This includes a handler continuation. A reusable closure can
accept a single-use argument on each call.

Anonymous functions use `fun(x:T) => expression`. A local function type can
supply the parameter type, as in `let f:fn(Nat)->Nat=fun(x)=>x`. Array
combinators can also supply it from their input types. Borrowed parameters
still require annotations. Without a known parameter type, write it explicitly.
Later uses of a binding never determine its type. For a [named generic
function](generic-functions.md#named-functions-as-values), supply an arrow
context such as `let f:fn(Nat)->Nat=identity`. The checker uses the same
closure and direct-call checks as for a forwarding lambda.

Checking is bidirectional. An unannotated binding synthesizes its type from
the initializer. An annotation or declared result checks the expression
against that type. Named function signatures are fixed before checking bodies,
including for mutual recursion. Generic arguments are solved at each call.
Local value types stay monomorphic. An unannotated immutable lambda or its
direct alias can generalize the [outer effect row](effect-rows.md#unifying-callback-rows).
Each use instantiates that row independently while sharing the same closure.

[Pure callback contracts](callback-contracts.md) verify scalar and bounded
behavior premises for these values, including returned public interfaces.

```text
fun makeOffset(amount:I64) => (r:fn(I64) -> I64) do
    region work do
        return fun(value:I64)=>value-amount
    end
end

fun main() => (r:I64) do
    let subtract=makeOffset(7)
    return subtract(3)
end
```

The result is -4. `subtract` retains the captured value after both the local
region and `makeOffset` have exited. The executable
[closures example](../examples/closures.l) also passes that function to rank.

## Representation and lifetime

Native lowering lifts each needed lambda body into a C function. A closure
value contains a finite code number, its arity, and an immutable environment.
The compiler emits a dispatcher over those code numbers. Ordinary L code cannot
manufacture one. The closure ABI uses L values and arena destinations; it uses
no cast from data pointers to code pointers.

`Cbpv.captures` collects free source bindings and dimension witnesses needed by
parameter or result shape checks. It follows nested thunks and excludes local
parameters and administrative temporaries. Each code number identifies a lambda
body; repeated construction gives that body separate capture environments.

Construction copies captured values into the current arena. Copying handles
strings, multidimensional metadata, products, Result, and other closures.
A [packed array](native-memory.md) capture copies the scalar lanes into the
closure's arena. A subsequent update preserves the captured value.
Returning a closure copies its environment to the caller's destination before
scratch cleanup. Assigning it to an outer mutable binding uses ordinary region
promotion. Capture copies never preserve a pointer into released local storage.
The interpreter uses its immutable environment snapshot and host-managed values.

Capture descriptors, argument packs, and representation copies are uncharged
metadata under the current cumulative element-budget policy. Explicit source
arrays, strings, and callback allocations retain their charges. Physical native
allocation can still fail during closure construction or result copying. A
failed construction publishes no closure and unwinds existing arenas.

## Application and shapes

Application evaluates its function and arguments in source order. The runtime
checks arity. The caller checks its declared parameter shapes, and the lifted
body checks its actual parameter shapes after restoring captured witnesses.
Return values are checked against both applicable interfaces. A hidden fixed
shape cannot bypass a call through a dynamic array interface.

Result dimensions local to a lambda's parameters become dynamic dimensions in
its exposed function type. The body retains its actual witnesses and checks.
For example, `fun(n:Nat)=>iota(n)` returns a dynamic vector; `let unpack(k,x)=f(3)`
can open its length. The parameter's local binder never becomes an unbound name
in the caller. A closure returned from that body can retain n for its own checks.
This does not add a general dependent-function calculus.

A closure written `fun() => expression` has a zero-argument type `fn() -> A` and
is called as `f()`. A closure written `fun(x:()) => expression` has a
single-argument type `fn(()) -> A` and is called as `f(())`. A function that
returns another function can have a type such as `fn(I64) -> fn(I64) -> I64`.

Map, rank, tabulate, folds, and scanl can call nonliteral pure function values in the
native backend. Rank derives cell and result shapes from the declared callback
interface, then checks each actual result. Its callback scratch is still released
per frame cell. Fold accumulators retain their declared shape checks, including
the last step. Map tracks totality evidence through immutable aliases and
product/record projections. A mutable binding loses that evidence. Named
callbacks must have an empty effect row and definitions without preconditions
or instance parameters. Direct lambdas undergo a structural check.
Admission verifies the declared effects and their dependencies. An arrow
with `effects {}` carries termination and safety guarantees through parameters
and returned values.

A lambda in a buffer or slice scope may use immutable snapshots or unrelated
values. Capturing an outer resource,
a mutable location, or an effect with an overlapping/unknown resource footprint
remains rejected for ordinary closures. A [scoped borrowed
function](borrowed-arrows.md#scoped-resource-bindings) uses hidden resource
arguments and may only be invoked while the underlying access is valid.

## Stack and copy bounds

Native named calls, lifted bodies, and indirect dispatch execute through typed
heap activation records and a dispatch loop. Direct, mutual, and indirect tail
calls transfer their result destination and release the caller. Shape checks on
array and aggregate results are retained as merged pending guards. Borrow
cleanup records transfer with tail calls. A live handler delimiter retains
its owning installation until the handled computation and return clause exit.
The interpreter uses a trampoline and merges tail-result checks as well.

Builds retain an 8 KiB compiler-frame limit and a startup POSIX stack check.
The 2 MiB envelope includes a runtime reserve and platform margin; it is no
longer a bound on L call depth. Machine activations use checked allocations and
participate in fatal-error cleanup. Leaf lowering can still use the
[native slot pass](native-slots.md). Machine programs use typed frame fields.

Closure environments can nest dynamically even when their arrow type stays
unchanged. Native deep copies therefore check a 32-level value-nesting bound.
Exceeding it reports `ResourceExhausted: value nesting` and cleans up. This keeps
copy recursion within the stack reserve. It is an additional native resource
limit; the interpreter can complete a deeper chain under its own resources.
These limits establish safe failure, not source termination or a no-exhaustion
proof.

An arrow with no effect annotation permits `div` and `trap`. Use an arrow such
as `fn(Nat) -> Nat effects {}` to pass the callback's verified termination and
source-level safety guarantees to its caller. The verifier can also check a
literal callback through its body. Closure construction and invocation have
separate proof obligations. See the [verification rules](vcgen.md#proof-rules).

## Validation

[closures.ml](../tests/closures.ml) compares interpreted and sanitized native
results for nested returns, captured scalars/arrays/strings, region promotion,
borrow snapshots, products and Result, higher-order calls, dynamic result
dimensions, and callback failures. Independent host arithmetic checks repeated
environments constructed from the same lambda. Separate tests cover exact call
depth boundaries, mutual and indirect recursion, startup stack limits, dynamic
copy depth, and allocation failure.

The frontend, capture projection, closure conversion, dispatcher, shape checks,
deep copies, arena cleanup, compiler frame bound, and platform stack reserve
remain trusted implementation components. General higher-order behavioral contracts
and closures that capture mutable resources still need further rules.
A [saved continuation](async.md) keeps the lifetime of its owning store.
[Stored rank-derived values](rank.md) use the same
immutable closure representation, promotion, and cleanup rules.
