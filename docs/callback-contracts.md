# Pure callback behavior contracts

Pure function parameters can occur in ordinary source contracts. A bounded
behavior requirement can describe exactly the inputs that a function uses:

```text
fun boundedValue(callback:fn(Nat) -> Nat,limit:Nat,index:Nat) => (result:Nat)
    requires index<limit
    requires forall i in iota(limit). callback(i)==i+3
    ensures result==index+3
do
    return callback(index)
end
```

The function body uses the behavior premise at its valid index. A caller must
establish the complete precondition, including its expression domains. A
concrete lambda that returns `i+4` fails this requirement. A lambda that divides
by zero at an input elsewhere in the required range also fails it, even when
the function body would observe only one index.

[callbacks.l](../stdlib/callbacks.l) exposes checked module signatures for
bounded observations, weaker lower bounds, tabulation through a callback, and
a factory that returns a callback with a finite behavior contract.
[callback_contracts.l](../examples/callback_contracts.l) uses those public
contracts across an import. The native entry returns 17 and proves the lower
bound 13 supplied by the interfaces. Separate entries verify a complete result
vector and an empty tabulation. The empty case does not invoke its callback.

## Values and expression domains

Application of a known lambda substitutes its arguments into its mathematical
body. The proof state separately keeps the checked source lambda and its
captured values. Domain checking uses that original typed body. It checks eager
arguments, arithmetic intermediates, source indices, and supported parameter
and result shapes before a normalized value can establish a contract.

This source association survives local bindings, products, records, arrays,
immediate closure factories, and intervening ordinary calls. Mathematical
normalization can erase the association after domain extraction. A source
lambda with `(MAX_I64+1)-(MAX_I64+1)` therefore retains both overflow obligations,
even when its mathematical result is zero. Array reads that cancel retain both
index domains. A hidden fixed array-parameter shape still needs its shape premise.
Unresolved aggregate shapes and source bodies remain unproved.

Unknown pure applications have typed symbolic results. Finite application
congruence can identify two observations of the same callback after their
arguments are proved equal. Different callbacks and argument orders remain
separate. Scalar residuals use the existing QF_LIA encoder and solver. No
global callback axioms are added to SMT.

[Callback fold rules](callback-folds.md) now use these behavior premises at
each finite left/right fold or scan step. Stored closures retain their source
domains. Fold requirements and established normal/failure conditions retain
their application domains across contract boundaries.

[Callback tabulation](callback-tabulation.md) applies the same domain rule to
every coordinate of a fixed-rank result. Nested bounded behavior premises,
product coordinates, and recursive result shapes remain explicit obligations.

[Callback rank](callback-rank.md) applies these behavior premises at each
executed cell. Declared frame/cell shapes remain global obligations, including
empty frames; bound coordinate names and captured dimensions retain their scope.

## Contract and state boundaries

A valid entry contract includes its expression domains. For callback observations,
the verifier derives those domains with the existing eager and short-circuit rules. For an existential
requirement, a later callback invocation can remain undefined after an earlier
witness succeeds. This gives no fact about an unobserved later input. Bounded
universal requirements supply the corresponding finite behavior at valid inputs.

For a condition that observes a callback, an established callee exports its
normal or failure condition together with that condition's established domains.
A returned callback can thus support a
later checked call through its public interface. Unproved producer contracts
supply neither the behavior nor its domains. Imported function bodies retain
the existing module-isolation rule. `old(...)` domains use the callee's entry
snapshot, including after buffer truncation or an abortive exit.

An assignment to a function-valued mutable binding changes its symbolic value.
A claim about the previous closure does not become a claim about its replacement.
Source closures retain their immutable capture and SCI restrictions. Both
execution backends retain their arithmetic, access, shape, allocation, and
cleanup checks. This change adds proof rules and no execution optimization.

Plain arrows supply no general termination evidence. A `total fun` that invokes
an unknown callback remains unproved. Effectful callback interfaces, resource
captures, general higher-order termination and exceptional protocols still
need their own rules. Named calls inside specifications also retain their
existing conservative domain requirements.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules) and declare `trusted pure callback rules`. Imported
callback factories retain their established contract dependencies. Replay checks
the source and rule version and reruns the trusted verifier;
`certificate_checked` remains false.

Tests cover scalar and Boolean behavior, zero and multiple arguments, immutable
captures, stored and returned closures, bounded tabulation, empty domains,
application congruence, modular calls, stale bindings, and original source
failures. Positive and negative entry-snapshot cases check normal and failure
contracts after buffer truncation; a false caller postcondition must remain
unproved. An independent addition model checks valid indices of several input
lengths. Native cases use ASan/UBSan. False callback premises are rejected by
`check`, `run`, normal builds, and development builds.
