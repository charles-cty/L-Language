# Implicit modules and row constraints

A function declares the operations it needs. A call supplies their implementations
from its lexical scope. The checker fixes the declared interface before it checks
the body. Missing constraints and ambiguous choices are errors.

## A parameterized instance

```text
record Box[A] do value:A end

implicit module BoxAdd[A:Add] : Add[Box[A]] do
    fun add(x:Box[A],y:Box[A]) => (r:Box[A]) do
        return Box{value=x.value+y.value}
    end
end

fun twice[T:Add](x:T) => (r:T) do
    return x+x
end

fun main() => (r:Nat) do
    let x:Box[Nat]=Box{value=3}
    return twice(x).value
end
```

Here `twice` receives one method with type `fn(T,T)->T`. The call in
`main` supplies a closure for `BoxAdd` that invokes the module's method
with the prelude's `Nat` dictionary. The program returns 6. Use
`lc dump-core` to inspect the resulting thunks, calls and forces.

Write `[T:Add+Mul]` or `[T] ... where T:Add, T:Mul` to require both methods.
`T:!Add` requires absence from the type's capability row. A rigid type
parameter has an open row. Forwarding it to a function requiring `!Add`
needs a declared exclusion. A fully concrete type uses the closed inventory of
visible instance heads and prelude derivations at the call site. An ambiguous
head or one whose dependencies cannot be discharged never proves absence.
A lack constraint consumes no runtime argument.

## Declaring and selecting methods

```text
implicit signature Value[T] do
    fun value(x:T) => (r:Nat) end
end

implicit module Original : Value[Nat] do
    fun value(x:Nat) => (r:Nat) do return x end
end

implicit module Next : Value[Nat] do
    fun value(x:Nat) => (r:Nat) do return x+1 end
end

fun get[T:Value](x:T) => (r:Nat) do
    return Value.value(x)
end

fun main() => (r:Nat) do
    let n:Nat=7
    return get[Next](n)
end
```

Declare a capability before using its name as an inline constraint.
The signature has one type parameter and one or more pure method signatures.
Methods share the module's type and dimension parameters. The dictionary
passes methods in signature order. Method signatures currently exclude
contracts, independent generic binders and effect parameters.

In this example `get(n)` is ambiguous. `get[Next](n)` returns 8.
A bare literal in `get(7)` defaults to I64 because the result type
does not determine T. Candidate search cannot choose a type for it.
In a method call such as `Value.value(x)`, the argument in a T position
or a result context for T determines the target.

An ordinary implicit module is local to its unit. Use `export implicit
module` to expose an implementation to direct source imports. The compiler
checks implementations against the signature and rejects bare variable
heads. Dependencies come from parameters inside the head, so each recursive
request is smaller. Parameters denote fully applied types or Nat dimensions.
There are no user-defined higher-kinded parameters.

## Effect evidence

```text
fun ask[e:Effect]() => (r:Nat) effects {|e} where e:Reader[Nat] do
    return perform Reader.get()
end

fun main() => (r:Nat) do
    return handle cfg:Reader[Nat] in ask()
    with
        return x=>x
        get()=>resume(17)
    end
end
```

The constraint contributes a lower bound to e. The call passes the identity
of cfg. If several matching instances are visible, write `ask[cfg]()`.
An existing explicit instance parameter such as `cfg:Reader[Nat]` can
also be named in a constraint like `where e:cfg` or `where e:!cfg`.
The former requires that specific instance. The latter excludes its identity.
`e:!Reader[Nat]` excludes matching members of the family.

```text
fun safe[e:Effect](f:fn()->Nat effects {|e}) => (r:Nat)
    effects {|e} where e:!Reader[Nat]
do
    return f()
end
```

The checker discharges the exclusion after local row instantiation. An
unconstrained rigid tail cannot establish absence. The declared row remains
the permission boundary. Omitting `effects` still means pure. Existing
instance scoping, repeated effect layers and affine handler rules apply.

## Primitive implementations and verification

The [prelude](../stdlib/prelude.l) defines scalar instances and constrained
vector algorithms in L. It declares pointwise derivation and structural
equality on the applicable signatures. Named operations call the selected
dictionary methods. Scalar operator syntax uses core arithmetic and comparison
when it selects the standard scalar instance. Numeric conversions use the
prelude's scalar conversion primitives. Whole-value equality uses `Eq`.
Use `rank(eq,(0,0))(xs,ys)` for elementwise
equality. Array comparison operators preserve their frame. A composite
instance takes precedence over automatic derivation.

The prelude provides ordinary functions for named arithmetic, conversion,
Boolean operations, selection, and vector reductions. The
[Ordering module](../stdlib/ordering.l) provides `grade` and `sort`.
Functions with capability constraints accept explicit instances, such as
`add[Addition](x,y)` or `Ordering::sort[Descending](xs)`. Use `rank` for
scalar broadcasting and elementwise calls, such as `rank(max,(0,0))(0,xs)`.

The compiler checks prelude functions as ordinary L definitions. The
selected dictionary may use primitive arithmetic, comparison or conversion.
`min`, `max`, `minimum`, and `maximum` use the selected `Ord` instance.
`Ord` methods declare `effects {}`. The verifier checks this declaration
on each implementation.
Each prefix of `sums` uses a right fold. `grade` preserves the original order
of elements that compare equal. Execution charges the calls and allocations
in the library definitions.

The verifier sees user methods as calls. A method named `add` grants no
arithmetic laws. Proof search never participates in selecting an instance.
See the [execution and rejection tests](../tests/implicit_evidence.ml).
