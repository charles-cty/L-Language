# Rank through callback contracts

`rank` can use a pure function parameter and its bounded behavior contract.
The verifier constructs the cell at each frame coordinate, then uses the same
application rules as direct calls, folds, and tabulation.

```text
fun rows[m:Nat,n:Nat](input:Array[Nat,m,n],callback:fn(Array[Nat,n]) -> Nat)
    => (result:Array[Nat,m])
    requires forall i in iota(m).
        callback(tabulate([n],fun(j:Nat)=>input[i,j]))==n+7
    ensures forall i in iota(m). result[i]==n+7
do
    return rank(callback,1)(input)
end
```

[callback_rank.l](../stdlib/callback_rank.l) exports row and paired scalar
contracts. The imported [example](../examples/callback_rank.l) passes captured
closures and proves `([10,10],[7,11,15])`. A stored `rank(callback,0)` value and
a `Ranked[fn(Nat) -> Nat,0]` parameter can use the same behavior premises.

## Cell and frame rules

Each argument has its declared cell rank. Nonempty frames must agree. An
argument with no frame replicates over the common frame. Scalar and structured
results become one element at each frame coordinate. Array results append
their axes to the frame; nested arrays inside a record remain record fields.

The verifier checks frame agreement and declared cell axes before the bounded
callback obligations. These shape checks remain active when a frame extent is
zero. A callback declared `fn(Array[Nat,2]) -> Nat` therefore still needs width two for
an input `Array[Nat,0,n]`. A proved `n==2` can supply that condition.

Callback domains and recursive element/result shapes apply at every executed
frame position. Unknown callbacks require established application domains.
Known closures keep their original typed body and captured values. An empty
result array still executes its callback. A frame with a zero extent executes
no callback; a frame with no axes invokes it once.

The runtime retains all shape, arithmetic, access, allocation, and cleanup
guards. General quantified rank binders, dynamic cell ranks, and higher-order
termination remain open. These rules introduce no fusion or check elimination.

## Binding and contract scope

Cell formulas can use different local coordinate names. Premise matching
renames only bound lambda parameters. Captured arrays, callback identities,
argument order, and coordinate order keep their identity. A generalized frame
index cannot be instantiated with a lambda-local coordinate. A row premise
therefore supplies no contract for the diagonal or reversed row.

Stored ranked values keep the identity of their underlying callback. Extracting
the callback from an unknown `Ranked` parameter preserves a typed observation;
it does not replace the callback by the ranked value itself. A mutable callback
replacement receives no behavior evidence about the previous value.

Closure-domain checking recovers symbolic dimensions from captured arrays and
product/record fields. An imported row contract then checks indices against
the caller's actual matrix shape. Conflicting captures remain unresolved.
Call preconditions retain the complete source domains of every required cell.
Later division by zero, hidden result shapes, and intermediate I64 overflow
reject admission in every CLI mode.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules), `trusted rank cell rules`, and
`trusted pure callback rules`. Imported uses retain established module contract
dependencies. Replay checks source and rule versions and reruns the trusted
verifier. `certificate_checked` remains false. Lean/Rocq semantics remain
deferred.

[Tests](../tests/callback_rank.ml) compare row widths and asymmetric paired
coordinates with separate host models. A second proof model checks empty and
nonempty frames, empty cells, and adjacent false result claims. Other cases
cover scalar and structured replication, three arguments, array and record
results, fixed cell shapes, stored ranked parameters, bound-variable scope,
stale callbacks, imported contracts, eager failures, CLI admission, replay,
and native ASan/UBSan execution.

```sh
dune exec lc -- prove examples/callback_rank.l --json _build/callback-rank.json
dune exec lc -- replay examples/callback_rank.l -o _build/callback-rank.json
dune exec lc -- build examples/callback_rank.l --sanitize -o _build/callback-rank
_build/callback-rank
```
