# Folds through pure callback contracts

`foldl`, `foldr`, and `scanl` can use a pure function parameter and its
established behavior premises. A finite input produces ordinary applications
in the declared order. Each application keeps its definition-domain obligation.

```text
fun left(callback:fn(Nat, Nat) -> Nat) => (result:Nat)
    requires callback(0,3)==7
    requires callback(7,11)==19
    ensures result==19
do
    return foldl(callback,0,[3,11])
end
```

The first premise defines the first accumulator. The second premise defines
the next step at that accumulator. For the same callback and seed, `scanl`
returns `[0,7,19]`. A right fold requires observations at `(11,0)` and then
`(3,firstResult)`. Reversing either argument order supplies a different premise.

[callback_folds.l](../stdlib/callback_folds.l) exports all three operations
through checked module signatures. The [example](../examples/callback_folds.l)
supplies captured closures and proves `(19,19,[0,7,19])` across the import.

## Values and source domains

Finite expansion accepts typed unknown callbacks, stored closures, aggregate
projections, and immediate closure factories. Unknown application results use
the callback's declared type. Existing application congruence can relate a
later call to a premise after an earlier result has established its arguments.
Different callback identities and argument orders stay separate.

The symbolic left-prefix and right-suffix equations also retain callback
applications. An unsupported behavior or domain premise remains unproved.
Literal expansion keeps the existing finite limits. Larger inputs use a
bounded per-step obligation with the preceding prefix or following suffix.
General higher-order termination remains open.

A known closure uses its original checked source body and captured environment
for domain checks. Mathematical cancellation cannot erase an eager operand,
an invalid index, an intermediate overflow, or a later callback failure.
Ordinary applications and folds share recursive argument/result shape checks,
including tuple fields and nested arrays. Unresolved payloads and shapes keep
explicit obligations.

An empty input calls no callback. The callback expression, seed, and input
still evaluate. Observing scan element zero retains the domains of every
executed callback, including later steps.

## Contract boundaries

A requirement can contain a fold or scan. Call admission checks its source
domains with the supplied closure before it supplies any behavior fact.
Function entry then receives the established requirement and its application
domains. A false result, later division by zero, hidden array shape, or I64
overflow rejects the call in every CLI execution mode.

An established normal or failure contract that contains a fold also exports
its established application domains. Entry snapshots use the existing
`old(...)` translation. A mutable callback replacement has a new symbolic
value and receives no behavior fact from the previous closure.

Execution order, runtime guards, allocation, and cleanup remain checked by
the existing backends. These rules add no fusion or check elimination.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules), `trusted pure callback rules`, and
`trusted ordered fold and scan rules`. Imported uses retain established
contract dependencies. Replay checks source and rule versions and reruns the
trusted verifier. `certificate_checked` remains false. Lean/Rocq semantics
remain deferred.

[Tests](../tests/callback_folds.ml) compare finite behavior tables with an
independent asymmetric affine model for left folds, right folds, and scans.
Each correct final value has an adjacent false case. A separate sequence model
checks signed seeds, captures, empty inputs, and complete execution results.
Other cases cover missing and reordered premises, partial existential domains,
stale callbacks, aggregate storage, nested shapes, source failures, imported
contracts, replay, CLI admission, and native ASan/UBSan execution.

```sh
dune exec lc -- prove examples/callback_folds.l --json _build/callback-folds.json
dune exec lc -- replay examples/callback_folds.l -o _build/callback-folds.json
dune exec lc -- build examples/callback_folds.l --sanitize -o _build/callback-folds
_build/callback-folds
```
