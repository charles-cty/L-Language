# Finite extrema and prefix balances

`minimum(input)` and `maximum(input)` reduce a nonempty numeric vector. The
verifier supports `Nat`, `I64`, and `Integer` vectors. Each source use retains
the obligation `size(input)>0`. Empty input fails with `DomainError` at runtime.

For a nonempty vector, the trusted rules supply two facts for each extremum:

- Every valid element is at least the minimum and at most the maximum.
- Some valid position contains the extremum.

These facts establish indexed bounds, `minimum(input)<=maximum(input)`, and
equivalences between universal element bounds and scalar extrema bounds.
Witness positions remain logical values inside their proof context. Rules
under quantifiers preserve binding scope. An extremum that depends on a bound
variable becomes available when that variable enters the local proof context.

## Source laws

[extrema_laws.l](../stdlib/extrema_laws.l) exports checked theorems for indexed
bounds, nonnegative vectors, and scalar translations. For example:

```text
theorem allNonnegative[n:Nat](input:Array[Integer,n]):
    n>0 implies (all(input>=0) iff minimum(input)>=0)
proof
    assume n>0
    show all(input>=0) iff minimum(input)>=0 by arithmetic
end
```

For exact `Integer` arithmetic the [rewrite library](../stdlib/rewrite.l)
proves both orientations of the following translations from the attained
bounds above.

```text
minimum(offset+input) == offset+minimum(input)
maximum(input+offset) == offset+maximum(input)
```

The scalar may appear on either side. Literal vectors reduce to finite scalar
`min` or `max` expressions. Source domains are checked before a normalized
identity can admit execution. In particular, `I64` translations retain element
overflow checks, and `sums` retains every intermediate overflow check.

Proofs may need an explicit indexed claim to select a useful universal
instance. The verifier uses a bounded set of candidates; it does not search all
index expressions.

## Minimum opening balance

[balance.l](../examples/balance.l) includes the initial state in the prefix
vector:

```text
let prefixes = concat([0],sums(changes))
return -minimum(prefixes)
```

The initial zero makes the vector nonempty, including when `changes` is empty.
It also makes the result nonnegative. The example checks the exact returned
value and proves this theorem for arbitrary exact integer balances:

```text
all(balance+concat([0],sums(changes))>=0)
iff balance>=-minimum(concat([0],sums(changes)))
```

The total `applyChanges` function checks the same condition at entry. Its loop
maintains `current==opening+sum(take(i,changes))` and `current>=0`, with
`n-i` as the decreasing measure. An explicit indexed claim selects the next
prefix from the entry condition. At exit, `i==n` identifies the complete
prefix and establishes `balance==opening+sum(changes)`.

For `[-4,7,-5]`, the prefixes are `[0,-4,3,-2]` and the required opening is 4.
Opening with 3 fails on the first change; 4 and 5 succeed. Empty changes require
zero. This condition covers all prefix balances, including the initial one.
Machine arithmetic and resource obligations remain separate source domains.

The balance function uses `Integer` and runs in the interpreter. The native
[extrema example](../examples/extrema.l) uses `I64` values for execution and
erased `Integer` theorems for specification.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules) and declare `trusted finite extrema rules` when their
source formulas contain extrema. Imported theorem applications retain this
dependency. Replay checks source identity and the rule version and reruns the
trusted verifier. Reports retain `certificate_checked: false`.

The tests compare short vectors with a separate sorting model. A second model
finds the opening balance by searching nonnegative openings and executing each
update. The tests check the threshold and its two adjacent values, empty
inputs, nonempty premises, quantified scopes, stale resource states, checked
arithmetic domains, imported theorems, CLI admission, replay, and native
ASan/UBSan execution.
