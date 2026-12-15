# Sorted vectors and indexed order

The verifier connects `sorted(input)` to its finite numeric-vector definition:

```text
forall i in iota(size(input)). forall j in iota(size(input)).
    i<j implies input[i]<=input[j]
```

This is a nondecreasing order. Equal values are permitted. The empty vector
and every singleton are sorted. The rules support Nat, I64, and Integer
elements with the standard numeric order.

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

The verifier introduces two bounded logical indices for each established
sorted vector. Universal instantiation retains both membership conditions
and the strict position relation. The reverse direction proves the definition
with fresh bounded indices. The rules reuse the bounded quantifier engine
and its finite candidate limit.

A `sort` result is sorted. Each valid read from `compress(mask,input)`
has a source position determined by the mask and the output index.
The primitive semantics specify that the bit is true, the value comes
from that position, and source positions increase strictly with output
positions. Applying the input order at these positions proves that a
stable selection preserves order. This also works when the input order follows from an explicit quantified
precondition. Nested stable selections preserve order. Source mask/data shape
conditions remain separate obligations.

[positive_sorted.l](../examples/positive_sorted.l) now states both `sorted(r)`
and the explicit pairwise relation over its returned length. Grade/gather and
selection establish these clauses without a user loop invariant. Its result
equality still specifies exact values and multiplicities.

## State and domain boundaries

Ordering facts refer to current logical values. Reassigning an array or writing
through a borrowed slice does not establish order for its new contents.
`old(values(view))` continues to refer to the entry snapshot. Branch-local
premises and quantified binders keep their scopes. Lambdas and match arms are
checked when their local values enter a proof context.

The rules do not infer `input[i]<input[j]` from `i<j`: duplicates are valid.
They also do not compare arbitrary positions without their order premise.
Index domains and shape checks remain mandatory. A source function named
`sort` does not acquire the standard sort contract.

## Reports and validation

Reports use [the current rules](implementation-status.md#proof-rules). Ordering evidence records bounded comparison premises
when available and declares `trusted finite ordering rules`, primitive
contracts, the VC encoder, and cvc5. Dependencies survive imported theorem
applications. Replay rejects older versions and reruns the trusted verifier;
`certificate_checked` remains false. Souffle properties remain a separate
inspection analysis and do not supply unchecked assumptions to these rules.

Tests compare `sorted` and the explicit formula against an independent pair
model over all vectors up to length four from a signed three-value alphabet.
Every mask for those vectors is compared with independent sorting and
selection. Other tests check invalid order directions, duplicate values,
out-of-range indices, shape domains, stale state, nested proof scopes,
module dependencies, replay, CLI admission, and ASan/UBSan native execution.
