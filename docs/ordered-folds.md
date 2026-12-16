# Ordered fold and scan proofs

The verifier supports finite literal folds, symbolic fold recurrence,
scan length and element rules, and ordered callback-domain obligations.
The operations keep their existing execution order:

| Operation | Callback arguments | Result |
|---|---|---|
| `foldl(f,seed,x)` | Accumulator, then next element; left to right | Final accumulator |
| `foldr(f,seed,x)` | Next element, then accumulator; right to left | Final accumulator |
| `scanl(f,seed,x)` | Same sequence as `foldl` | Initial seed followed by every accumulator |
| `sums(x)` | Right-fold sum of each nonempty prefix | One result per input element |

For example, `foldl(sub,0,[1,2])` is `-3`, `foldr(sub,0,[1,2])` is `-1`,
and `scanl(sub,0,[1,2])` is `[0,-1,-3]`. See
[ordered_folds.l](../examples/ordered_folds.l).

The seven standard scalar/prefix reductions share an [ordered fold definition](derived-reductions.md) across execution and intermediate-domain checking.
The [standard definition theorems](../stdlib/reduction_laws.l) relate them to ordinary folds.

## Recurrence and loop invariants

A literal callback retains its typed parameters and body. A named standard
operation such as `sub` uses its checked wrapper. The trusted mathematical
rules include:

```text
foldl(f,seed,[]) == seed
foldr(f,seed,[]) == seed
foldl(f,seed,concat(prefix,[last])) == f(foldl(f,seed,prefix),last)
foldr(f,seed,concat([first],suffix)) == f(first,foldr(f,seed,suffix))
foldl(f,seed,take(i+1,x)) == f(foldl(f,seed,take(i,x)),x[i])
```

Callback substitution is simultaneous. Source domains stay separate from
these value equations. A final loop bound that establishes `i==size(x)` can
replace `take(i,x)` by `x` in a fold context. The prefix equation supports
the explicit invariant `acc==foldl(f,seed,take(i,x))` and its initialization,
preservation, and exit checks. The
[ordered_fold_loop.l](../examples/ordered_fold_loop.l) example proves an
Integer subtraction loop. Integer execution uses the interpreter; the native
backend retains its existing Integer restriction.

Scalar residual folds become typed symbolic values for scalar reasoning.
Callback comparison respects parameter renaming and retains the identities
of captured values. Two callbacks that capture different values supply no
equality. [Callback fold rules](callback-folds.md) use finite behavior premises
for typed function parameters and original source domains for stored closures.
Callback applications with unresolved domains keep unresolved obligations.

## Scan observations

`scanl` has length `size(x)+1`. Element zero is the seed; element `i` is
`foldl(f,seed,take(i,x))` for a valid index. `sums` has length `size(x)` and
element `i` is `sum(take(i+1,x))`. Each observation retains its index domain
and the domains of the complete source scan. A final-element observation
cannot omit an earlier callback failure.

## Callback domains and overflow

For a short literal input, the verifier computes accumulator expressions
in the declared order and checks every callback body before the next step.
For symbolic inputs, it introduces a fresh valid position. A left-fold step
uses the fold of the earlier prefix as its accumulator; a right-fold step
uses the fold of the later suffix. The resulting bounded obligation checks
the callback domain at every step.

The checks include seed and input domains, Nat subtraction, division by
zero, each I64 arithmetic intermediate, and callback argument/result shapes.
An unsupported aggregate shape obligation remains unproved. An empty fold
executes no callback, but its seed and input still evaluate. Conditional
callback bodies retain their short-circuit domain rules.

[Structured fold rules](structured-folds.md) discharge recursive shape checks
per executed step, including dynamic inputs constrained by bounded premises.
The result type follows the initial value; callback parameter shapes apply
when the callback executes. Native inline scans check each result before storage.

For I64, `foldr(add,0,[9223372036854775807,1,-1])` is defined, while the
corresponding `foldl` overflows at its second step. Both have the same
mathematical final sum. This distinction remains part of the proof and
execution models. Scan observations also retain all earlier overflow checks.
These rules perform no reduction reassociation, fusion, or guard removal.

Literal expansion has fixed internal bounds on iteration count and estimated
expression size. A callback that duplicates its accumulator reaches the
size bound sooner. Larger inputs use the symbolic obligation. Unsupported proof
searches remain unproved; no source trigger or fuel is required.

## Evidence and validation

Reports use [the current rules](vcgen.md#proof-rules) and identify `trusted ordered fold and scan rules`.
Imported theorem applications retain their dependencies. Replay checks source
and rule versions and reruns the trusted verifier. Reports retain
`certificate_checked: false`. Callback substitution, recurrence, VC generation,
scalar solving, and execution backends remain trusted.

[ordered_folds.ml](../tests/ordered_folds.ml) checks operand direction,
literal and symbolic folds, alpha-renamed callbacks and immutable captures,
scan lengths/indices, prefix-loop invariants, arrays of structured values,
seed/input and callback failures, Nat and I64 boundaries, imported theorems,
CLI admission, replay, and ASan/UBSan native execution. An independent checked
integer model computes every step for structured boundary inputs, then compares
both proof outcomes and interpreted results.

```sh
dune exec lc -- prove examples/ordered_folds.l --json _build/ordered-folds.json
dune exec lc -- replay examples/ordered_folds.l -o _build/ordered-folds.json
dune exec lc -- build examples/ordered_folds.l --sanitize -o _build/ordered-folds
_build/ordered-folds
dune exec lc -- prove examples/ordered_fold_loop.l
dune exec lc -- run examples/ordered_fold_loop.l
```
