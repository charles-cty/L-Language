# Static proof claims in function bodies

Functions can establish a local logical fact with `have P by rule` or
`have P by theorem(arguments)`. The statement uses the same established
theorem applications as [structured proofs](structured-proofs.md):

```text
fn bound(n:Nat) returns (result:Nat)
    ensures result>=n*2
do
    have sum(iota(n))+3>=2*n by prefixBound(n)
    return sum(iota(n))+3
end
```

Here `prefixBound` is a user theorem established by Nat induction. See the
complete [function_proofs.l](../examples/function_proofs.l) example.

## Static statement and admission

The claim is a scalar Bool specification. Buffer and slice observations and
`old(...)` have their existing logical meanings. Mutation, external effects,
effect-instance calls, and permission transfer remain excluded. Arguments of
an explicit theorem application also use specification checking.

The verifier checks the complete claim domain, explicit argument domains,
static shape requirements, and the rule or established theorem application.
Only after these checks pass does the claim enter the local proof context.
Unproved theorem declarations and circular dependencies supply no evidence.
The same finite implicit argument matching used in theorem declarations is
available when explicit arguments are omitted.

A `have` statement is erased before execution. It allocates no array snapshot,
performs no file operation, and charges no expression-evaluation steps.
The normalized execution view and runtime relational projection omit its
logical expressions and theorem application. Native lowering emits no C
statement for it. Ordinary arithmetic, bounds, shape, allocation, stack, and
cleanup checks remain in executable operations.

Because execution cannot dynamically check an erased claim, `check`, `run`,
normal builds, and development builds require every reachable `have` to be
established. A failed claim is an admission error. Development builds can
still defer ordinary functional postconditions that supply no erased claim.
Unreachable proof statements that the current symbolic path does not inspect
are conservatively rejected.

Runtime `assert` remains a separate source operation. Its successful execution
can supply a fact. `have` supplies a fact through static evidence and executes
no assertion.

## State and control flow

The claim observes the current symbolic state at its source location. A later
assignment, append, reserve, or slice write creates a new state. The old claim
does not become a fact about that state. Entry observations with `old(...)`
remain fixed at function entry. Snapshots used as theorem arguments carry
their observed contents as logical values without copying a permission.

Branch claims stay on their path. Loop claims are checked under the loop's
invariants. Before admitting any function-body `have`, the verifier checks
that function's loop-invariant initialization and preservation obligations.
This conservative policy prevents a false invariant from supplying an erased
fact in a development build. Unsupported state/effect paths retain the
existing conservative invalidation rules.

Borrowing and cleanup rules remain enforced by checked Core. The proof
statement neither acquires a permission nor extends a resource lifetime.
Pure array theorems can receive logical snapshots from a live resource.
Resource parameters themselves remain excluded from theorem applications.

## Modules, evidence, and tests

Functions use imported theorems with `by Alias::name(arguments)`. The resolver
requires `export theorem`. The theorem must pass its proof obligations before
the function can use it. Updating a library proof invalidates replay and can
reject a caller's previously established `have`.

Reports use `l-rules-34`. They include each erased claim in static admission
obligations, its source function, instantiated proposition, and transitive
theorem/rule/solver dependencies. Replay reruns the trusted verifier; reports
retain `certificate_checked: false`. Frontend checking, symbolic state,
substitution, proof rules, scalar solver, and execution backends remain
trusted. Lean/Rocq semantics remain deferred.

```sh
dune exec lc -- prove examples/function_proofs.l --json _build/function-proofs.json
dune exec lc -- replay examples/function_proofs.l -o _build/function-proofs.json
dune exec lc -- build examples/function_proofs.l --sanitize -o _build/function-proofs
_build/function-proofs
```

[function_proofs.ml](../tests/function_proofs.ml) checks local claims,
explicit/inferred user theorems, array witnesses, domains, stale scalar and
buffer facts, loop-invariant dependencies, module exports, failed imports,
all CLI admission modes, replay, and native execution with ASan/UBSan.
Step/allocation-budget comparisons check erasure in both backends. An
independent arithmetic model checks interpreted function results.

Nested structured proof blocks, `show`, local induction, and local existential
witness commands inside executable function bodies require further rules.
Those commands remain available in theorem declarations.
