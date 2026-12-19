# Sorted vectors and indexed order

The prelude defines `sorted` as a bounded pairwise comparison with the selected
`Ord` dictionary. With the standard numeric instances, the definition is equivalent to:

```text
forall i in iota(size(input)). forall j in iota(size(input)).
    i<j implies input[i]<=input[j]
```

This is a nondecreasing order. Equal values are permitted. The empty vector
and every singleton are sorted. The standard numeric instances cover Nat, I64, and Integer.

## Proof use

[ordering_laws.l](../stdlib/ordering_laws.l) exports the definition equivalence
and stable selection theorem. Both are checked source theorems.
[ordering.l](../examples/ordering.l) shows imported theorem use and indexed
observations. For example:

```text
fun orderedPair[n:Nat](input:Array[I64,n],left:Nat,right:Nat)
    requires sorted(input)
    requires left<right
    requires right<n
    ensures input[left]<=input[right]
do
end
```

The verifier unfolds the library definition and instantiates its bounded
quantifiers. Each comparison needs both indices in range and the strict
position relation.

A read from `compress(mask,input)` comes from a selected source position.
These source positions increase with their output positions. This property
lets a proof use the input's pairwise order to show that a stable selection
preserves order.

[ordering.l](../stdlib/ordering.l) exports `grade` and `sort`. Import the module
and call `Ordering::sort(xs)` to gather values in ascending order. The
`grade` contract gives `n` distinct indices in `0..n-1` and proves their
value order. The insertion loop preserves both properties. Its search moves
past an existing item only when the new item is strictly less, so equivalent
items keep their input order.

Both functions require `lawfulOrder(xs)`, the prelude predicate for a strict
weak order on the input values. The selected `Ord` instance must satisfy
asymmetry and transitivity of the relation `not (b<a)`. The standard numeric
instances satisfy both conditions by arithmetic. A generic caller can forward
`requires lawfulOrder(xs)` in its contract.

## State and domain boundaries

Ordering facts refer to current logical values. Reassigning an array or writing
through a borrowed slice does not establish order for its new contents.
`old(values(view))` continues to refer to the entry snapshot. Branch-local
premises and quantified binders keep their scopes. Lambdas and match arms are
checked when their local values enter a proof context.

Duplicates satisfy nondecreasing order. A proof of an indexed comparison
needs the index bounds and the order of the positions.

## Reports and validation

The verifier records checked source theorems and bounded quantifier proofs.
Replay checks the current proof rules and library source. The [ordering
tests](../tests/ordering.ml) compare execution against finite independent
models and exercise bounds, duplicates, stale state, and module proofs.
