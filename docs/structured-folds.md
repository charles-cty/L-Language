# Structured folds and recursive shapes

`foldl`, `foldr`, and `scanl` accept value accumulators, including records,
products, sums, and nested arrays. Vector induction can prove a record result
by its fields. The exported [summary law](../stdlib/structured_fold_laws.l)
proves both the count and exact Integer total of every finite input vector:

```text
foldl(fun(acc:Summary,item:Integer)=>
    Summary{count=acc.count+1,amount=acc.amount+item},
    Summary{count=0,amount=toInteger(0)},input)
==Summary{count=n,amount=sum(input)}
```

Its empty branch proves the initial record. The append branch applies the
induction hypothesis to the prefix, then checks the new count and total.
The result uses the established fold order and exact Integer arithmetic.
The [example](../examples/structured_folds.l) imports this law. Its executable
entry uses Nat arrays and can compile to native code.

## Per-step shapes

The verifier checks the accumulator parameter, input parameter, and returned
accumulator at every executed step. These checks use the same recursive shape
rules as structured tabulation. They include record fields, tuple fields,
nested array elements, and known active sum or Result payloads. Unresolved
representations retain explicit obligations.

For a short literal input, each check observes the preceding accumulator in
execution order. For a symbolic input, the checks range over every valid
position. A left fold uses the preceding prefix; a right fold uses the following
suffix. A premise such as `forall value in input. size(value)==2` can establish
the input shape for a callback parameter declared `Array[Nat,2]`.

The initial value determines the result type. A callback parameter can impose
a narrower shape. That shape must hold when the callback executes. It cannot
be used as an unconditional fact about the final result. Residual fold typing
uses the initial value's type when the accumulator contains arrays.

An empty input executes no callback. It returns the initial value, or a
singleton initial-value array for `scanl`. Callback parameter and body shapes
are therefore checked only for nonempty inputs. The initial value and input
expressions still evaluate and retain their domains.

Every callback result must match the initial value's type before it becomes
the next accumulator. Native inline `scanl` now performs this check before
publishing each result, as the interpreter and stored-callback path do. A later
valid result cannot hide an earlier shape failure. The runtime retains bounds,
allocation, arithmetic, and shape guards.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules) and retain `trusted ordered fold and scan rules`.
Imported summary proofs also record vector induction and theorem dependencies.
Replay rejects older rule versions and reruns the trusted verifier.
`certificate_checked` remains `false`; Lean/Rocq semantics remain deferred.

[Tests](../tests/structured_folds.ml) compare shape admission with all 64
three-element width combinations in the range zero through three. A separate
execution model covers all short width sequences and asymmetric values for
left/right folds and scans. Tests also cover recursive shapes, empty inputs,
eager and later callback failures, intermediate I64 overflow, imported laws,
replay, every CLI admission mode, and native ASan/UBSan execution.

```sh
dune exec lc -- prove examples/structured_folds.l --json _build/structured-folds.json
dune exec lc -- replay examples/structured_folds.l -o _build/structured-folds.json
dune exec lc -- build examples/structured_folds.l --sanitize -o _build/structured-folds
_build/structured-folds
```
