# Finite extrema and prefix balances

`minimum(input)` and `maximum(input)` use the prelude's `Ord` instance to
fold a nonempty vector. The standard numeric instances cover `Nat`, `I64`,
and `Integer`. Each source use retains the obligation `size(input)>0`.

## Source laws

[ReductionLaws](../stdlib/reduction_laws.l) uses vector induction to prove
indexed bounds and universal bound equivalences for exact `Integer` vectors.
[ExtremaLaws](../stdlib/extrema_laws.l) derives attainment, related minimum and
maximum bounds, and translation laws from those theorems.

```text
minimum(offset+input) == offset+minimum(input)
maximum(offset+input) == offset+maximum(input)
```

Each translation requires a nonempty vector. Its proof applies the universal
bound in both directions. Literal vectors reduce to scalar comparisons through
the fold definition. `I64` arithmetic retains element overflow checks, and
`sums` retains intermediate overflow checks for each prefix.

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

Reports use [the current rules](vcgen.md#proof-rules) and record the checked source
theorems used by each proof. Replay checks source identity and the rule version and reruns the
trusted verifier. Reports retain `certificate_checked: false`.

The tests compare short vectors with a separate sorting model. A second model
finds the opening balance by searching nonnegative openings and executing each
update. The tests check the threshold and its two adjacent values, empty
inputs, nonempty premises, quantified scopes, stale resource states, checked
arithmetic domains, imported theorems, CLI admission, replay, and native
ASan/UBSan execution.
