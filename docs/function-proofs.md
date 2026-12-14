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

## Structured local proofs

`have P proof ... end` establishes `P` with a scoped proof. Functions and
theorem proofs share the same proof commands: `assume`, `have`, `show`,
`calc`, `case`, `witness`, and `induct`. A proof can contain another
`have Q proof ... end` block.

```text
fn bound(n:Nat) returns (result:Nat)
    ensures result>=2*n
do
    have sum(iota(n))+3>=2*n proof
        induct n do
            case zero do
                show sum(iota(n))+3>=2*n by arithmetic
            end
            case successor do
                show sum(iota(n))+3>=2*n by induction
            end
        end
    end
    return sum(iota(n))+3
end
```

Each block starts with its own goal and the facts at its source location.
Every command must pass its domain and proof checks. The block must close
its goal. On success, only its claim and evidence dependencies enter the
enclosing context. Its assumptions, intermediate facts, witnesses, and
branch facts stay in their scope. A failed command rejects the complete
block even if another command closes the goal.

Induction accepts an independent Nat function parameter. All bindings in
scope, including local values, must have types independent of that
parameter. A source name that shadows a parameter cannot serve as the
induction parameter. Local value expressions are translated at block entry
before branch substitutions. Fresh induction and witness symbols exclude
the symbolic state used by resources and local values.

Witnesses use the pending existential element type, including Bool and
Integer literals. Case branches check their own witnesses and domains.
Proof blocks observe the current state; `old(...)` observes function entry.
Both observations retain their domain checks. See
[function_blocks.l](../examples/function_blocks.l).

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
invariants. Before admitting a function-body `have`, the verifier checks
initialization and preservation for the loops its proof depends on.
This conservative policy prevents a false invariant from supplying an erased
fact in a development build. Unsupported state/effect paths retain the
existing conservative invalidation rules.

When a local proof or call precondition succeeds under a loop invariant
that L cannot establish, the diagnostic points to the invariant. A note
identifies the affected claim or call. An entry failure concerns the state
before the loop. A preservation failure concerns the state after an iteration.
For preservation, notes list assignments to variables in the invariant.
They can include assignments from other branches. A domain failure means
L could not establish that the expression is defined, for example that
an array index is in bounds.

```text
counter.l:6:19: loop invariant unproved after a loop iteration: (value >= 0)
counter.l:9:9: note: loop assignment: value := (value - 1)
counter.l:8:9: note: have claim depends on this invariant; execution rejected
```

## Diagnostic results

For an admitted program, `lc prove` reports unproved invariants, assertions
and postconditions on standard error. The default summary uses source names.
Counts include each proof path and each expression-domain check.

| Outcome | Meaning |
|---|---|
| `proved` | The verifier established this goal under its assumptions. |
| `disproved` | A simple predicate reduces to false for a direct literal return or call with concrete inputs. |
| `unknown` | The verifier could not establish the goal. A model of an abstract query can still lack a corresponding source input. |
| `blocked` | Admission depends on an invariant whose initialization or preservation failed. |
| `timeout` | An SMT query reached its time limit during an unsuccessful proof attempt. |

A failed call check reports the `requires` location, the call, argument
expressions, inferred dimensions and known scalar substitutions. A domain
failure concerns the validity of the expression, such as an index bound.
The checker can reject a call in a symbolic context without knowing a
concrete failing input.

`--json FILE` preserves the evidence and machine identifiers used by replay.
Failed functional reports add `diagnostics` and give unresolved goals an
`outcome`. Static admission failures write a rejection record with
`status: "rejected"` and a diagnostic instead of a proof report. Diagnostic
records include a code, severity, outcome, primary location, message,
related labels, notes and suggestions. Scoped reports carry `reachable_from`
and require the same entry selection at replay.

Each goal has a `kind` of `precondition`, `postcondition`,
`failure_postcondition`, `runtime_check`, `termination`, `invariant` or
`proof`. The `domain` flag identifies checks of expression definedness.
The runtime-check count includes executable assertions and generated
execution-domain obligations. It overlaps the domain count. A proved
postcondition applies to normal returns. A failed runtime check in a
`total fn` or one of its helpers leaves the overall proof incomplete even
when all normal postconditions and loop measures pass.

The code families identify preconditions (`E2001`), postconditions
(`E2101`), invariants (`E2201`), assertions (`E2301`), proof steps
(`E2401`), expression and safety checks (`E2501`) and other obligations
(`E2601`). `W2001` identifies deferred proofs.

Borrowing and cleanup rules remain enforced by checked Core. The proof
statement neither acquires a permission nor extends a resource lifetime.
Pure array theorems can receive logical snapshots from a live resource.
Resource parameters themselves remain excluded from theorem applications.

## Modules, evidence, and tests

Functions use imported theorems with `by Alias::name(arguments)`. The resolver
requires `export theorem`. The theorem must pass its proof obligations before
the function can use it. Updating a library proof invalidates replay and can
reject a caller's previously established `have`.

Reports use [the current rules](implementation-status.md#proof-rules). They include each erased claim in static admission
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

[function_blocks.ml](../tests/function_blocks.ml) checks nested proof scopes,
local induction and guarded array-prefix bounds, typed existential witnesses,
resource entry/current domains, imported nested proofs, all CLI admission
modes, replay, and native execution with ASan/UBSan. Budget comparisons check
that blocks allocate no logical arrays and consume no execution steps.
Independent host loops check prefix sums and membership boundaries.

[Vector-family induction](array-induction.md) now supports empty/append
proofs in local blocks. General dependent type-family induction requires
further rules. Lean/Rocq semantics remain deferred.
