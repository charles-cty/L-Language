# Bounded existential assumptions

A true bounded existential can supply evidence about its domain and its
predicate. The verifier uses this rule in theorem proofs, local proof blocks,
normal and failure contracts, and call admission.

```text
theorem nonempty[n:Nat](input:Array[I64,n]):
    (exists value in input. value>7) implies n>0
proof
    assume exists value in input. value>7
    show n>0 by arithmetic
end
```

The premise states that a valid position exists. It proves that the vector
has at least one element. It can also support a weaker existential:

```text
theorem weaken[n:Nat](input:Array[I64,n]):
    (exists i in iota(n). input[i]>7) implies
    exists i in iota(n). input[i]>0
proof
    assume exists i in iota(n). input[i]>7
    show exists i in iota(n). input[i]>0 by arithmetic
end
```

The complete [existential_proofs.l](../examples/existential_proofs.l) example
uses a proved nonempty fact to admit a function call. A positive element can
occur after a negative first element; the example returns `-3` from
`[-3,11,5]`.

## Rule and scope

For `exists i in iota(n). P(i)`, the verifier introduces a fresh Nat `k`,
the bounds `0<=k` and `k<n`, and `P(k)`. For another vector domain `d`, it
introduces a valid position `k` and `P(d[k])`. Literal vector domains keep
their exact elements and positions. Structured-element vectors can supply
nonempty evidence even when their predicate requires further proof rules.

Each witness is fresh relative to the complete goal and proof context,
including bound variables and resource-state symbols. Nested and separate
existential assumptions receive distinct witnesses. A witness is a logical
symbol; it creates no source binding, array allocation, or executable search.
It does not select a particular source index such as zero.

True conjunctions can supply existential premises. A true `any(bits)` uses
the bounded Bool rule. A true negated universal supplies a counterexample
to its predicate. An implication must first supply its antecedent before its
consequent can become an assumption. Disjunctions need their own case rules.
The verifier does not take an existential from inside an unproved guard.

The rule uses a fixed internal bound for witness expansion and the existing
finite universal-instantiation bound. It neither enumerates a runtime extent
nor emits quantified SMT axioms. Repeated premises reuse their local evidence.
Unsupported or exhausted proof searches remain unproved.

## Domains, state, and admission

Source expression domains keep their normal checks. A witness does not
authorize an out-of-range observation. Empty existential domains cannot
supply an executable fact. An inconsistent declared precondition can prove
a conditional contract, but a caller must still establish that precondition
and its expression domain before execution.

Existential facts describe the state at their source location. A slice fill
can preserve nonempty length while invalidating the claim that a positive
element exists in its current contents. `old(...)` retains the entry value.
Proof branches and nested proof blocks retain their own facts. A witness
introduced during one proof attempt does not enter the caller's source state.

Only established theorem and callee contracts supply premises. All execution
modes use the same call and erased-claim admission rules.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules). They retain the original premise, fresh position,
membership bounds, and instantiated predicate in their logical assumptions.
The dependency `trusted bounded existential elimination` identifies this
rule. Replay checks the source and rule versions and reruns the trusted
verifier. Reports retain `certificate_checked: false`; Lean/Rocq semantics
remain deferred.

[existential_proofs.ml](../tests/existential_proofs.ml) covers nested and
separate witnesses, range and literal domains, Bool and structured values,
universal contradictions, weaker existential conclusions, branch scope,
entry/current resource state, call admission, imported theorem dependencies,
replay, and native execution with ASan/UBSan. A separate host loop checks
proof outcomes at both sides of the range boundary. Exhaustive short input
vectors check entry preconditions and returned values against a host model.

```sh
dune exec lc -- prove examples/existential_proofs.l --json _build/existential-proofs.json
dune exec lc -- replay examples/existential_proofs.l -o _build/existential-proofs.json
dune exec lc -- build examples/existential_proofs.l --sanitize -o _build/existential-proofs
_build/existential-proofs
```
