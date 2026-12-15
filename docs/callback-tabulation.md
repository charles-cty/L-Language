# Tabulation through callback contracts

`tabulate` can use a pure function parameter or a stored closure. A bounded
behavior premise supplies the result at each coordinate:

```text
fun collect[n:Nat](shape:Array[Nat,n],callback:fn(Nat) -> Nat) => (result:Array[Nat,n])
    requires forall i in iota(n). callback(i)==i+7
    ensures forall i in iota(n). result[i]==i+7
do
    return tabulate([n],callback)
end
```

The same rule accepts coordinate products for fixed higher ranks. In source
types, `fn((Nat, Nat)) -> Nat` has one product parameter and
`fn(Nat, Nat) -> Nat` has two Nat parameters. A callback for a matrix receives
one product coordinate.
[callback_grids.l](../stdlib/callback_grids.l) exposes both a direct product
callback and an explicit wrapper for a two-argument callback. The imported
[example](../examples/callback_tabulation.l) builds a two-by-three grid and
proves its complete coordinate contract.

## Coordinates, values, and domains

An element observation becomes an ordinary application of the callback to the
observed coordinate. Scalar, product, record, and nested-array results use the
existing scalar and structural proof rules. A typed array-valued application
keeps its result axes. Equal nested literal arrays expose their common shape;
field and nested element observations preserve selection through the outer
vector.

The verifier separately checks the callback at every executed coordinate.
Known closures retain their checked source body and captured values. Unknown
callbacks require established application domains. Recursive parameter/result
shapes use the same rules as direct applications and folds. An observation of
the first output still requires a later callback's arithmetic and index domains.

A zero axis produces no callback calls. Rank zero has one unit coordinate and
calls the callback once. The shape and callback expressions still evaluate in
both cases. Arithmetic, shape, allocation, bounds, and cleanup guards remain
enabled in both execution backends.

## Bounded premises

For a nested premise such as `forall i in iota(m). forall j in iota(n). P(i,j)`,
the verifier can match an actual callback observation against the bound
parameters. The resulting instance keeps every range condition and implication
guard. A dependent inner domain such as `iota(i)` uses the substituted outer
coordinate. A missing or false bound supplies no result fact.

Product-valued equality premises expose each field under the same guard.
Application congruence proves coordinate components separately and retains
callback identities and component order. Equal-array substitution preserves
the original `defined(application)` obligation. Value equality can describe
the result of an application only after the call's domain is established.

Requirements and established normal/failure conditions that contain tabulation
carry their application domains across the contract boundary. A supplied
closure with a later division by zero, overflow, or wrong result fails call
admission. A mutable callback replacement receives no fact about its previous
value. Ordinary arrow types still supply no general termination evidence.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules), `trusted pure callback rules`, and the applicable
fixed-rank tabulation and structural dependencies. Module calls retain their
established contract dependencies. Replay checks source and rule versions and
reruns the trusted verifier. `certificate_checked` remains false. Lean/Rocq
semantics remain deferred.

[Tests](../tests/callback_tabulation.ml) compare captured rectangular results
with an independent nested-loop model. A separate affine proof model checks
empty and nonempty matrices with correct and adjacent false results. Tests
also cover nested dependent bounds, coordinate order, aggregate storage,
returned closures, recursive results, empty axes, rank zero, partial domains,
stale callbacks, eager failures, CLI admission, replay, and native ASan/UBSan.

```sh
dune exec lc -- prove examples/callback_tabulation.l --json _build/callback-tabulation.json
dune exec lc -- replay examples/callback_tabulation.l -o _build/callback-tabulation.json
dune exec lc -- build examples/callback_tabulation.l --sanitize -o _build/callback-tabulation
_build/callback-tabulation
```
