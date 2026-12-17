# Behavioral refinement of module signatures

A function implementation can state a weaker precondition and stronger normal
or failure postconditions than its public signature. Parameter and result types
retain the existing exact interface checks, including alpha-renamed generic,
dimension, instance, result, and existential binders.

```text
module Refined

signature fun next(input:Nat) => (result:Nat)
    requires input<=100
    ensures result>input
end

fun next(value:Nat) => (output:Nat)
    requires true
    ensures output==value+1
do
    return value+1
end
```

The implementation accepts values above 100. Clients must still establish the
public bound. They can use `result>input`; the hidden equality supplies no
client assumption. An implementation that requires `value<100` cannot implement
this signature, because the public input 100 fails that requirement.

An omitted clause group inherits the corresponding group from the signature.
The groups are `requires`, `ensures`, and outgoing `on` clauses. Write `requires true` to state
an unrestricted implementation precondition explicitly. A total signature
requires termination of the implementation. A total implementation can satisfy
a partial signature. Its finite instance-effect row must be a subset of the
public row after header renaming. It can perform fewer effects than the public
interface permits. Additional effects are rejected structurally.

## Checking the implementation and public behavior

For distinct contracts, the resolver constructs two source AST declarations:

- A private implementation retains the effective implementation contracts and
  body. Self-calls refer to this private implementation.
- The public function retains the signature and forwards its instance and value
  arguments to the private implementation.

Both declarations pass through the ordinary type, SCI, domain, call admission,
termination, proof, interpreter, and C backend paths. The helper name contains
`$implementation`, which cannot occur in a source identifier. Only the public
function appears in the export table and CLI entry namespace. Equal effective
contracts share one declaration.

The implementation is checked over its own full input domain. The public
forwarding call must establish the implementation's preconditions from the
public entry conditions. Its normal and failure exits must establish the public
clauses using only established implementation contracts. A false implementation
contract supplies no fact to its public function. An unproved public contract
supplies no fact to its clients. A [direct recursive call](vcgen.md) in a total computation may use its own
contract after proving descent. Mutual recursion has no such rule.

This uses the existing proof fragment. An unresolved implication remains
unproved. Scalar call results with established postconditions use fresh typed
symbols. Exact established result equalities can substitute those symbols;
inequalities remain solver premises. A caller cannot infer an implementation
body from this result representation.
Reader requests also produce fresh values of their declared payload types.
Repeated requests can return different values and still invalidate state facts.

## Borrowed state and failures

Borrowed slice and buffer arguments retain direct-binding and disjointness
checks. The public call forwards the same resource permissions. Its `old(...)`
snapshot occurs at the public entry. No operation precedes the private call, so
the implementation entry observes the same state. Established normal or
exceptional resource contracts describe the private call's exit state. The
public verifier then checks that state against its own clauses.

Request payload binders can have different names. The forwarded instance and
operation identify the clause, even when payload types coincide. Effect
interfaces also compare protocol state types, predicates and footprints
up to renaming of binders. Omitting a public failure condition
leaves that outcome unconstrained; adding a private condition is permitted.
An implementation failure condition that is too weak cannot establish a
stronger public condition. Runtime failure cleanup and borrow restoration use
the existing backend machinery.

The public wrapper adds a real call. Its call steps, native call depth,
destination copies, and possible resource failures remain part of execution.
The compiler retains all runtime guards. It performs no wrapper-elimination
optimization. The current native call-depth and stack limits still apply.

## Evidence and tests

Reports use [the current rules](vcgen.md#proof-rules) and list `module_refinements` with explicit public and
private identities. Goals and contract dependencies show the implementation,
forwarding call, public exits, and client proofs. Source fingerprints include
the resolved declarations and refinement map. Replay reruns the verifier and
rejects earlier rule versions.

Run the [example](../examples/modules/refinement_main.l):

```sh
dune exec lc -- prove examples/modules/refinement_main.l --json _build/refinement.json
dune exec lc -- replay examples/modules/refinement_main.l -o _build/refinement.json
dune exec lc -- build examples/modules/refinement_main.l --sanitize -o _build/refinement
_build/refinement
```

[module_refinement.ml](../tests/module_refinement.ml) checks weaker and stronger
contracts, full-domain implementation verification, hidden facts, false and
undefined clauses, generic and existential shapes, normal and failing borrowed
state, effect-row subsets, multiple forwarded instances, recursive self-calls,
private proof references, and returned closure lifetimes. Integration cases
check replay, export and analysis identities, CLI policies, sanitized native
execution, and independent public/implementation arithmetic boundary models.
An independent finite model checks precondition contravariance and postcondition
covariance across 81 combinations, including false implementation postconditions.
