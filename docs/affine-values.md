# Value semantics and affine functions

A binding of a copyable value can be used many times. Each use has value
semantics. An update to one variable leaves the other values unchanged.
For example, this function returns `([1,2,3],[42,2,3])`.

```text
fun main() => (r:(Bytes,Bytes)) do
    let a:Bytes=[1,2,3]
    var b=a
    b:=update(b,0,42)
    return (a,b)
end
```

The compiler can choose how to store the values. The `Copy` constraint
describes the permission to duplicate a value. It gives no cost guarantee.

## Single use

A function of type `affine fn(A)->B` can be called at most once. Calling it,
returning it, passing it by value, or storing it consumes the binding on that
path. You can also leave it unused. You can use the same binding in both
arms of an `if` when only one arm runs. A loop cannot consume an outer
binding on a path that can repeat. Each iteration can create a new binding.

```text
fun wrap[T](x:T) => (r:affine fn()->T) do
    let task=fun()=>x
    return task
end

fun main() => (r:Nat) do
    let f:affine fn()->Nat=fun()=>42
    let next=wrap(f)
    return next()()
end
```

A closure that captures an affine value is itself affine. An ordinary
`fn(A)->B` is reusable. A reusable function can be passed to a parameter
that needs only one call. The caller can still use its original binding.
A parameter or result type can be affine independently of the function.

Tuples, records, sums and arrays inherit the restrictions of their members
and type arguments. Extracting an affine field or element consumes the
aggregate. The checker tracks the whole binding. It permits observations
such as `size(xs)` before consuming an array. Mutable `var` bindings require
copyable values. Use a [store](regions.md) to hold a changing collection of
affine values.

## Generic functions and borrowing

```text
fun duplicate[T:Copy](x:T) => (r:(T,T)) do return (x,x) end
fun identity[T](x:T) => (r:T) do return x end
fun count[T,n:Nat](xs:borrow Array[T,n]) => (r:Nat) do return size(xs) end
```

The checker infers a `Copy` requirement when a function duplicates a generic
value. It propagates that requirement through generic calls. Declare the
bound on a separately compiled interface if the implementation needs it.
For example, `identity` accepts a single-use function. Passing the same
function to `duplicate` fails during type checking.

Named functions and lambdas can take a location as a read-only `borrow T`
argument. The owner can use it again after the call. An affine borrowed
value cannot be consumed, returned, or captured in an escaping closure.
[Values and downward references](values-and-references.md) define the shared
borrow model. `borrow mut T` permits mutation of copyable values, including
records and arrays. References stay within their call or inner block.

## Effect handlers

In `get(k)=>k(41)`, the last binder is a single-use function. Its argument
has the response type. Its result has the handler answer type. Its effect row
carries the ambient effects of the suspended computation. A clause can use
a local alias or pass the function to a helper. A closure such as
`fun()=>k(41)` owns the same right to continue.

A saved continuation and any closure that owns it must stay within the
lifetime of the enclosing store. The checker also checks the lifetimes of
captured effect instances. See [stackless tasks](async.md) for the storage
and protocol rules and [CBPV](cbpv.md) for the execution model.

[These tests](../tests/affine_values.ml) cover both execution backends
and rejected uses.
