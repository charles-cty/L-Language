# Proofs through exhaustive matches

The verifier checks Result and nominal sum matches one branch at a time.
This includes pure specifications, function bodies, state updates, and fixed
Reader/Fail handlers. The source match syntax is unchanged:

```text
type Request = Keep | Put(Nat)

fn append(output:borrow Buffer[Nat],request:Request) returns (accepted:Bool)
    requires bufferLength(output)<bufferCapacity(output)
    ensures match request with
        Keep=>not accepted and bufferValues(output)==old(bufferValues(output))
        Put(value)=>accepted and bufferValues(output)==concat(old(bufferValues(output)),[value])
    end
do
    return match request with
        Put(value)=>tryAppend(output,[value])
        Keep=>false
    end
end
```

See [match_proofs.l](../examples/match_proofs.l) for a caller with repeated
updates and a function with separate normal and failure match conditions.

## Cases and payloads

The checked Core already establishes the nominal type, complete constructor
set, unique arm labels, and each active payload type. Proof expressions retain
that nominal identity. Result uses its fixed Ok/Err alternatives. A known
constructor selects one arm. For a symbolic value, each constructor creates a
separate proof path with a fresh payload of its declared type.

The path substitutes its constructor into observations of the matched value
and adds the constructor equation to the context. A precondition expressed as
a match can therefore supply a payload bound in the selected arm. Facts from
another arm remain unavailable. Nested matches repeat the same process with
their own fresh payloads. Payloads can be products, records, arrays, or nested
sums. Generic payloads retain their checked type parameters.

Pure proof goals and assumptions containing symbolic matches use exhaustive
case splitting. Quantifiers retain their existing bounded introduction and
instantiation rules; a match inside a predicate is split only after its bound
variables enter that scope. Match binders participate in alpha-renaming,
theorem matching, and proof-binder freshening. Arm order does not change a pure
match formula. User theorem applications retain their domain and interface
obligations.

## Domains and evaluation order

The subject completes before an arm begins. Its payload construction, shape
checks, arithmetic, and allocation can fail, even when the arm discards its
payload. Specification domain checks inspect that computation independently
of value simplification.

Only the selected arm executes. A known inactive arm contributes no arithmetic
or bounds domain. For symbolic inputs, each arm's domains are guarded by its
constructor case. An array read in an active payload still needs valid bounds;
an empty payload cannot use reflexivity to erase that requirement. Result
construction retains active payload shape obligations.

Function-body symbolic execution carries each arm's current buffer and slice
state to its continuation. A `tryAppend` branch checks capacity in that state.
A borrowed call checks its preconditions after its operands complete. Value
calls also use the inspected branch context for static admission. Calls inside
a known inactive arm are marked unreachable; a symbolic arm must establish
its own call premises. The same admission decision applies to `check`, `run`,
normal builds, and development builds.

## Failure and state contracts

A Fail request in an arm abandons the remainder of that arm and the handled
computation. The existing handler verifier receives its payload and failure
state. An effectful subject can itself fail before any arm starts. Fixed
Reader handlers can provide a Result or sum value and resume into a match.

Normal and failure postconditions can describe the alternatives with matches.
Established callee match conditions remain available through module interfaces.
Borrowed contents, entry `old(...)` snapshots, capacity facts, and disjoint
slice frames keep their existing state rules. Unproved callees supply no
postcondition facts. Erased `have` claims must pass their domains on every
reachable case.

This extension changes proof checking and call admission. The interpreter,
native value representations, payload promotion, runtime guards, and cleanup
paths retain their existing execution rules. Effectful quantifiers,
higher-order behavioral protocols, recursive sum storage, general dependent
case analysis, and independent certificates require further work.

## Evidence and tests

Reports use [the current rules](implementation-status.md#proof-rules). Symbolic elimination reports `exhaustive match cases`
and its trusted proof-rule dependencies. JSON goals retain the nominal subject,
constructor arms, payload binders, and instantiated branch assumptions. Replay
reruns the verifier and rejects earlier rule records. The frontend, case
elimination, substitution, domain rules, solver, and execution backends remain
trusted. Lean/Rocq mechanization remains deferred.

```sh
dune exec lc -- prove examples/match_proofs.l --json _build/match-proofs.json
dune exec lc -- replay examples/match_proofs.l -o _build/match-proofs.json
dune exec lc -- build examples/match_proofs.l --sanitize -o _build/match-proofs
_build/match-proofs
```

[match_proofs.ml](../tests/match_proofs.ml) checks symbolic and known branches,
Result and generic sums, nested payloads, branch assumptions, borrowed state,
callee admission, failure routing, specification domains, erased claims,
module contracts, replay, and CLI policy. Native comparisons use ASan/UBSan.
An independent tag/payload model checks asymmetric arithmetic over nested
alternatives and both sides of each selected branch.
