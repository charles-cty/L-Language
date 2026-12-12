# Axis permutation proofs

`permuteAxes(order,input)` requires a constant permutation of all input axes.
Output axis j names input axis `order[j]`. For shape `[a,b,c]`, order `[1,2,0]`
therefore gives shape `[b,c,a]`.

The verifier retains this shape and maps valid output coordinates back to the
input. For example:

```text
permuteAxes([1,2,0],input)[i,j,k] == input[k,i,j]
```

Index bounds are separate source domains. An out-of-range output coordinate
cannot be justified by rewriting it to an input coordinate. Arithmetic and
other operand failures also retain their domains. Required runtime guards
remain in both backends.

## Composition and inversion

Applying order q after order p gives order `p[q[j]]`. Each order is validated
as a permutation before the rule uses it. Identity permutations return equal
values. A permutation followed by its inverse is equal to the original array.
The three-cycle `[1,2,0]` has inverse `[2,0,1]`; applying that cycle twice
does not give the identity.

`transpose` reverses every axis. Its numeric proof model uses the reverse
permutation. The double-transpose rule remains available. Rank-zero order `[]`
and vector order `[0]` are identity permutations and preserve array identity.
Zero axes retain their positions in the output shape.

[axis_laws.l](../stdlib/axis_laws.l) exports checked inverse and transpose-order
theorems. [axis_proofs.l](../examples/axis_proofs.l) imports the inverse theorem
and proves the complete coordinate relation for a three-axis cycle. Its native
entry changes shape `[2,3,1]` to `[3,1,2]` and returns
`[3,13,7,17,11,19]` in row-major element order.

These are value equations. Normalization does not remove execution allocations
or runtime checks. Allocation-budget and failure behavior remain part of
execution; optimization would require separate evidence for those conditions.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules) and declare `trusted finite axis permutation rules`.
The marker follows source formulas and executable bodies, including identity
equations normalized before report construction. Imported theorem applications
retain transitive dependencies. Replay checks source/rule identity and reruns
the trusted verifier. `certificate_checked` remains false.

Tests cover all six three-axis permutations. An independent model moves each
input coordinate to its output position over axis lengths zero through three.
The tests separately derive inverses by position lookup and check source proof
results. Asymmetric dimensions, cyclic direction errors, each output-axis
boundary, duplicate/missing/nonconstant axes, arithmetic domains, rank zero,
module dependencies, CLI admission, replay, and ASan/UBSan execution are covered.
