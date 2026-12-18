# Verification conditions for CBPV

[CBPV](cbpv.md) supplies the computation tree to the interpreter, native
lowering and verification. A statement block contains computations for its
operands. A logical formula uses the same normalization and the pure denotation
in [Vcgen](../lib/vcgen.ml). Logical calls record their argument types.
Executable calls additionally carry effect instances and formal shape guards.
Source terms remain available for domains, types, proof commands, diagnostics
and replay.

## Predicate transformers

The common `Vcgen.sequent` record carries a subject, source location, label,
hypotheses and conclusion. `Vcgen.clause` generates both the definedness goals
and the claim for an invariant, postcondition or call requirement. Termination
and explicit proofs use the same sequent representation. Proof results are
attached separately so that a failed check still has a complete diagnostic.
Admission uses the same requirement generator for calls that need a lexical
proof, and the same sequent solver for static split boundaries.

A predicate consumes a substitution and a list of hypotheses. Applying it emits
a conjunction of sequents, each with its own proof site. A value postcondition
also takes the result. This representation lets the verifier retain the source
of an individual failed check. It avoids building a single formula containing
all the postconditions of the program.

For a computation M, a continuation K and statements S and T the core rules
are

```text
wp(return v, K)       = K(v)
wp(bind x <- M in N, K) = wp(M, fun v -> wp(N[v/x], K))
wp(S followed by T, Q) = wp(S, wp(T, Q))
wp(x := v, Q)         = Q[v/x]
wp(assert b, Q)       = b and (b implies Q)
wp(case b of S, T, Q) = (b implies wp(S,Q)) and (not b implies wp(T,Q))
```

The right-to-left composition builds a predicate. Applying that predicate
sequences operand checks left to right. A mutable read captures its current
value before evaluating the next operand. A block return selects the function
postcondition immediately. An abort selects the matching clause or failure
postcondition. A tail resumption passes its response to the suspended
continuation. User proofs and assertions introduce facts only in scope.
Each call must establish its requirements. After a call, fresh result and
modified resource values are constrained by established contracts and frame
facts. `old` observes the corresponding entry state.

The implementation uses WP for effect signatures that exclude `div` and
verifies their reachable callees. Calculations that allow `div` use WLP for
normal returns. Excluding `trap` requires evaluation safety independently.
Assertions, call requirements, proof claims and specification domains are
checked in both modes. Host resource limits remain
runtime concerns.

For an immediate lambda application, the transformer binds each actual value
and checks the normalized body. It can also specialize an immutable local
lambda when every use is a direct application in executable code outside a
quantifier. All applications must pass. Returning, forwarding or capturing
the value disables this optimization. Otherwise a single successful call
could incorrectly establish a precondition for every use of the closure.

## Hybrid branch handling

At a case, each arm receives its own premise. For a pair of normal exits the
generator computes a symbolic post-state for the common suffix. For example,
given an incoming value x, executing `if p then x:=x+1 else x:=x end` adds

```text
x1 = if p then x+1 else x end
p implies left_facts
not p implies right_facts
```

The suffix must hold for every fresh x1 satisfying these facts. The definition
shares the earlier value even when it appears repeatedly. Scope-local names
are excluded. Evidence of definedness for a single arm cannot prove
definedness in the other arm. The generator can share equal states and join
different scalar Nat, Integer, I64 and Bool values. It joins tuples and
records field by field, and payloads of matching constructors by the same
rule. It can share equal-length explicit vectors, array variables with the
same static shape, and capacities and equal-length contents of a common
buffer. Incompatible resources, different constructors, multiple exits and
replaced contexts keep separate obligations. Branch-local safety checks are
emitted before a join. Early returns and failure exits bypass it.

The [regression test](../tests/vcgen.ml) builds sixteen consecutive independent
branches in both statement and expression form. Each generates one final
postcondition, sixteen arithmetic domain checks and one termination check.

## Loops and bounded predicates

A loop proves its invariant on entry. The verifier replaces written cells by
fresh values, keeps frame facts and assumes the invariant at an arbitrary
iteration. The true edge must reestablish the invariant on every normal back
edge. The false edge must establish the remaining postcondition. Total loops
also prove that a measure is defined, nonnegative on entry to the body and
strictly smaller on the back edge. A failed induction blocks admission of
dependent calls and erased proofs.

Pure bounded quantifiers guard domain checks by the evaluated prefix.
For bodies with calls or effects the transformer executes explicit prefixes
of up to 64 elements. On larger or symbolic domains it checks the empty
case and the first element, then considers an arbitrary remaining position
`1 <= i < length`. It forgets resources the body may modify, retaining the
frame and facts about the initial step. It checks safety and failure at
every such position. A short circuit or the last position passes its result
to the suffix. The finite domain supplies the variant. This abstraction can
lose correlations between successive writes.

## Direct recursion

WP uses the tuple of scalar Nat parameters in declaration order as a fixed
lexicographic measure. For example, both calls below decrease the pair
`(n,m)`, even when the second coordinate resets.

```text
fun lex(n:Nat,m:Nat) => (r:Nat) effects {} ensures r==0
do
    if m>0 then return lex(n,m-1)
    else if n>0 then return lex(n-1,3) else return 0 end end
end
```

The verifier proves the preconditions and descent at a direct self call
before using the recursive contract. The report records a well-founded
induction dependency. If any obligation fails, it regenerates call and
erased proof evidence without the provisional contract. A call site needs
descent on every visited path. Termination follows the same CBPV calls as
WP reachability, including directly forced lambdas.

Mutual recursion, alternative recursive measures, termination of arbitrary
unknown callbacks and automatic invariant discovery remain open.
Delayed finite closures cannot use a cycle through their factory as termination
evidence. Such cycles are conservatively rejected until a delayed-call descent
rule is available.
The VC generator, primitive rules and translation to arithmetic are trusted.
[SMT certificates](smt-certificates.md) check the captured arithmetic queries.

## Requests, delayed computations and handler contracts

The generator traverses thunk operands and returned thunks separately from
immediate execution. Checked closure guarantees and operation contracts create
obligations for their delayed bodies, including nested thunks. A partial closure
retains its declared `trap` and `div` permissions. Generated array adapters keep
the domain checks associated with their actual calls.

Abstract calls route requests from concrete row labels and instantiated row
tails through the enclosing handlers or function `on` clauses. A rigid tail
also contributes every compatible known request. Labels retain their
multiplicity. Operations without predicates still require clause safety and
the routing of any requests made by the clause. A per-visit coverage ledger
records each request and scheduled delayed body. Each check consumes one
matching entry. Unconsumed entries produce a mandatory verification failure.

[Stateful protocols](handler-contracts.md) use versioned scalar state for each
instance. A response forgets possible aliases before constraining the responding
instance's new state. Calls and loops forget private cells they may modify,
even when a resource footprint preserves enclosing buffers. `old` in a response
predicate refers to the dispatch state.

A handler proves its invariant initially, before each resumption and on every
answer path. Normal returns, discarded continuations and non-tail resumption
suffixes all establish its answer predicate. At an abstract continuation cut,
the verifier assumes these established predicates over a fresh answer and
mutable state. A verified local single-request forwarder can expose its exact
continuation. Separate modules export only their public contracts, which do
not imply request occurrence or order.

## Proof rules

The report format identifies the rule set by `rules_version` in
[Prove](../lib/prove.ml). The current version is `l-rules-87`. Replay checks
the program fingerprint and rule version, then reruns the trusted verifier.
Regenerate reports and SMT bundles when the rule version changes.

### Admission and dependencies

Both backends require an admission token for the checked program.
`Prove.Admission.check` collects evidence for calls and erased claims by Core
node ID. Every visited path must pass. A call without a symbolic path needs
a proof from the lexical premises or a trivial domain. Call requirements,
static split boundaries and the evidence required for [total callbacks](closures.md)
remain mandatory in development mode. Request and response protocols, handler
invariants and answers, checked closure safety and termination, and coverage
evidence are also mandatory. Failed loop induction blocks dependent safety
evidence. The host entry checks its own requirements.
A generated L adapter for CLI arguments must prove the target's preconditions.
In development mode, unproved named-function termination and source-level
safety guarantees can be deferred with runtime guards and budgets in place.

A callee exports its contract only after its obligations pass. The verifier
checks transitive dependencies before using a [library function](library-observers.md)
in a rewrite theorem. Failed loop induction invalidates dependent claims.
Each source operation keeps its definedness obligations through rewriting,
including intermediate I64 overflow and shape checks.

### Derivations and replay

The proof input keeps source types and dimension identities in `source_sorts`.
[Point reads and gather](array-operations.md#point-reads-and-gather) retain
distinct access kinds. [Array comparisons](pointwise-proofs.md#comparison-masks)
remain distinct from scalar tests. Each proved obligation carries a
[derivation](../lib/proof_rule.ml) with instantiated arguments and premise
proofs. For example, `Split` records the condition and both branch proofs.
[Induction](inductive-proofs.md) checks the branches and specialized hypotheses
of the selected scheme, including any proposed generalization.

[Conditional rewriting](rewriting.md) uses established equalities and
equivalences. Local arithmetic collects affine terms and propagates integer
bounds. The QF_LIA encoder filters premises by symbol dependency. The solver
cache uses exact query text within one verification and excludes unknown
results. Offline [SMT replay](smt-certificates.md) supplies only queries
validated by the certificate checker.

The full L report retains `certificate_checked: false`. The frontend, frame
analysis, VC translation, L rules and ordinary SMT backend remain trusted.
Execution additionally depends on primitive implementations, the selected
backend, allocation and cleanup, and the platform.
