# Nat induction under local premises

`induct n` can retain a context that mentions its Nat value parameter.
This permits induction after `assume`, including bounded prefixes of a fixed
array. The following example shows the explicit steps. The executable
example uses `induct k by auto` to discharge the same two branches.

```text
theorem positivePrefix[n:Nat](input:Array[Integer,n],k:Nat):
    (forall i in iota(n). input[i]>=1) implies k<=n implies
    sum(take(k,input))>=toInteger(k)
proof
    assume forall i in iota(n). input[i]>=1
    assume k<=n
    induct k do
        case zero do
            show sum(take(k,input))>=toInteger(k) by arithmetic
        end
        case successor do
            have sum(take(k-1,input))>=toInteger(k-1) by induction
            have input[k-1]>=1 by arithmetic
            show sum(take(k,input))>=toInteger(k) by induction
        end
    end
end
```

The array dimension `n` and array value remain fixed. The inducted value is
the independent Nat parameter `k`. Complete examples are in
[guarded_induction.l](../examples/guarded_induction.l).

## Generalizing the context

Let the pending goal be `P(k)` and the local premises that mention `k` be
`A1(k),...,Am(k)`. The verifier performs Nat induction on
`A1(k) implies ... implies Am(k) implies P(k)`. Premises independent of `k`
remain in the surrounding context.

The zero branch substitutes zero in the goal and all current premises.
The successor branch uses a fresh Nat `j`, substitutes `j+1` in the current
premises and goal, and adds the guarded predecessor hypothesis:

```text
A1(j) implies ... implies Am(j) implies P(j)
```

Both `by induction` and automatic simplification can consume `P(j)` only
after establishing each predecessor premise. A current bound `j+1<=n` can establish `j<=n`. A current condition
`j+1>0` cannot establish `j>0`; that proof needs a separate first-successor
case. The second example uses this split explicitly.

A branch with inconsistent specialized premises is closed by the established
contradiction. Its proof commands supply no facts to another branch. Explicit proofs
record an `induction branch excluded by premises` obligation. Automatic
branches retain the derivation for the specialized goal. The final
induction evidence records the generalized predicate and the independent
context. It restores the original pending goal and context after both cases.

This rule retains the existing restriction on dependent parameter types.
The inducted name must be a Nat value parameter. Another parameter's shape
cannot depend on it. An already specialized Nat parameter cannot be inducted
again. Induction on a type-level length family or arbitrary datatype needs
additional elimination rules.

## Exact Integer prefix sums

The arithmetic model can use the mathematical equation

```text
sum(take(j+1,input)) == sum(take(j,input)) + input[j]
```

when `input` has exact `Integer` elements. The residual prefix sum is a signed
symbolic integer; the solver receives no positivity assumption for it.
The source domains retain prefix and index bounds. A quantified element bound
can then supply the final element premise for a lower or upper prefix bound.

The equation is restricted to exact Integer folds. Checked I64 reductions keep
their intermediate overflow obligations and established fold direction. This
proof extension leaves interpreter and native numeric execution unchanged.
The trusted arithmetic rules also evaluate `sum(iota(c))` at a nonnegative
constant with exact integer arithmetic.

## Evidence and execution

Guarded induction is available in exported theorems and nested Boolean case
proofs. Established imported results can support function-body erased claims.
An unproved or cyclic exported theorem supplies no evidence. The backend
continues to erase theorem bodies; runtime guards remain enabled.

Reports use [the current rules](implementation-status.md#proof-rules). They retain guarded hypotheses, specialized premises,
case completion, contradictions, and trusted rule/solver dependencies. Replay
rejects earlier records and reruns the trusted verifier. Certificate checking
and Lean/Rocq mechanization remain deferred. The frontend, generalization,
substitution, domain rules, arithmetic rules, and solver remain trusted.

```sh
dune exec lc -- prove examples/guarded_induction.l --json _build/guarded-induction.json
dune exec lc -- replay examples/guarded_induction.l -o _build/guarded-induction.json
dune exec lc -- build examples/guarded_induction.l --sanitize -o _build/guarded-induction
_build/guarded-induction
```

[guarded_induction.ml](../tests/guarded_induction.ml) checks bounded and
nonempty premises, rejected predecessor assumptions, wrong base/successor
claims, nested cases, Integer lower/upper prefix bounds, fold-domain failures,
module exports, erased claims, replay, CLI proof use, and sanitized native
execution. Independent signed-prefix models cover empty input, every valid
prefix, the first invalid length, and false lower-bound examples.
