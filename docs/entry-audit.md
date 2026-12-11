# Entry feasibility audit

`lc audit file.l` checks function entry requirements. It runs after structural
checking and before function-body proof admission.

| Status | Meaning |
|---|---|
| `inconsistent` | The scalar relaxation of the entry constraints and their expression domains has no model. |
| `satisfiable` | An exact supported scalar entry fragment has a model. |
| `undetermined` | A relaxed model or an unresolved solver query cannot establish source feasibility. |

The command returns exit status 1 if any function has an inconsistent entry.
It returns 0 otherwise, including when some entries are undetermined. Structural
errors return 1. Each function receives a separate result and source location.

## Source domains and abstractions

The exact fragment covers Bool, Nat, I64, and Integer parameters, scalar linear
arithmetic, comparisons, Boolean connectives, conditionals, and scalar
`min`, `max`, and `toInteger`. Nat subtraction and every I64 arithmetic
intermediate retain their domains. For example, `x==0` together with
`x-1==x-1` for Nat is inconsistent. The corresponding guarded requirement
`x==0 or x-1==0` permits zero.

Nonlinear operations that exceed QF_LIA, unresolved calls, arrays, borrowed
resources, abstract types, and effect instances can produce `undetermined`.
The report counts omitted assumptions and abstract scalar values. A model of
this reduced query is insufficient to establish an L input. An unsatisfiable
relaxation can still detect a contradiction, such as `n==0` and `n>0`, even
when a separate array requirement is unsupported.

The audit includes only entry requirements and their definedness conditions.
It does not use a postcondition or an unchecked body claim as an assumption.
It remains available when a body claim is unproved. Ordinary call admission
still requires established preconditions. The audit checks neither body
execution nor successful allocation or termination.

An inconsistent entry can make a partial contract vacuously true. The proof
engine retains that implication semantics; the separate audit exposes the
empty entry domain. Audit results supply no source axioms or execution
permission.

## Use and evidence

```sh
dune exec lc -- audit examples/entry_audit.l --json _build/entry-audit.json
```

This example reports a satisfiable bounded scalar entry, an inconsistent
integer entry, an undetermined array entry, and a satisfiable parameterless
entry. Its intentional contradiction makes the audit command return 1.

`--json` records source identity, rule version, locations, requirements,
domain-obligation counts, abstraction counts, and trusted dependencies. This
diagnostic report uses a separate schema from proof replay. Its
`certificate_checked` field is false. The frontend, expression-domain rules,
VC encoder, and cvc5 remain trusted. Lean/Rocq are deferred.

The tests compare bounded scalar/Boolean constraints with an independent
finite model. They also cover Nat/I64 domain boundaries, short circuiting,
unsupported abstractions, missing solvers, CLI policy, JSON output, and
isolation from body admission.
