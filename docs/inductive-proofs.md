# Induction, cases, and witnesses

The theorem language supports explicit Nat induction, Boolean case analysis,
and existential witnesses. These commands extend the local proof state used
by [structured proofs](structured-proofs.md). They produce proof obligations
and have no executable effect.

## Automatic branches

Use `induct n by auto` in a theorem or a local proof block. Select one Nat
parameter, one vector, or a group of vectors with provably equal lengths.

```text
theorem sumOrder[n:Nat](left:Array[Integer,n],right:Array[Integer,n]):
    (forall i in iota(n). left[i]<=right[i]) implies sum(left)<=sum(right)
proof
    assume forall i in iota(n). left[i]<=right[i]
    induct (left,right) by auto
end
```

L checks the same subjects, dependent types, source domains and lengths
as for an explicit induction. It generates the base and step obligations
and runs the [contextual simplifier](rewriting.md#proof-search-and-replay)
on each. For `sumOrder`, empty vectors give equal sums. In the append
step, L proves the pointwise premise on the two prefixes before it uses
the induction hypothesis. A bounded universal over an extent `k+1` also
supplies a candidate instance at `k`. The instance keeps its range guard.
The prefix inequality and the last pair then imply the result.

The report gives the specialized goal, assumptions and derivation for
each branch. An open branch prevents admission. To direct the search,
write the explicit branches and supply intermediate claims or cases.
The user selects the induction subjects. Automatic branch search never
starts a further induction.

## Natural induction

```text
theorem prefixTotal(n:Nat): sum(iota(n))+3>=2*n
proof
    induct n do
        case zero do
            show sum(iota(n))+3>=2*n by arithmetic
        end
        case successor do
            have sum(iota(n-1))+3>=2*(n-1) by induction
            show sum(iota(n))+3>=2*n by induction
        end
    end
end
```

`induct n` requires a Nat value parameter. For a pending goal `P(n)`, its zero
branch checks `P(0)`. Its successor branch introduces a fresh Nat `k`, assumes
`P(k)`, and checks `P(k+1)`. Source uses of `n` refer to zero or `k+1` in the
corresponding branch. In the successor branch, `n-1` denotes `k`; its Nat
subtraction domain remains checked.

`by induction` can consume the exact induction hypothesis or establish a
scalar/array goal with that hypothesis in the local context. It is available
only in a successor branch with an active induction hypothesis. User theorems
retain precedence over builtin rule names.

Both branches must close their pending goals. A fresh predecessor cannot
escape its branch, and a branch's facts do not reach its sibling. Repeated
induction on an already specialized parameter remains unproved.
[Guarded induction](guarded-induction.md) now generalizes local premises that
mention the inducted value and checks their predecessor instances before
using its hypothesis. Other parameter types must remain independent of that
value. General induction over dependent type families needs further rules.

The trusted arithmetic model includes the Nat prefix-sum equation
`sum(iota(k+1))==sum(iota(k))+k` and its zero case. A residual prefix sum is a
nonnegative symbolic scalar. The solver receives this finite local equation
through rewriting, rather than recursive axioms. Checked `I64` folds retain
their separate intermediate overflow obligations. No runtime fold direction
or allocation behavior changes.

## Case analysis

```text
theorem clamped(x:Integer): max(x,0)>=0
proof
    case x>=0 do
        show max(x,0)>=0 by arithmetic
    else
        show max(x,0)>=0 by arithmetic
    end
end
```

The condition must be scalar Bool and have an established expression domain.
Both branches start with the same pending goal. The first assumes the
condition; the second assumes its negation. Both must close. An undefined
condition cannot establish a theorem even when each branch proves the goal.
Facts introduced inside a branch stay local. Nested cases and cases inside
induction use the same rule. A branch whose goal simplifies to `true` is
already closed; an omitted nontrivial branch remains unproved.

## Existential witnesses

```text
theorem present(n:Nat,k:Nat): k<n implies exists i in iota(n). i==k
proof
    assume k<n
    witness k
    show k==k by reflexivity
end
```

`witness value` requires a pending bounded existential. The value is checked
against the bound variable's type and expression domain. The verifier proves
membership in the domain, then replaces the pending goal with the predicate
at that value. Range domains use lower and upper bounds. Literal vectors use
element equality. Other vector domains require a valid member position.

Choosing a witness alone does not prove its predicate. Nested existential
goals can use successive witnesses. Witnesses in separate case branches can
differ. Empty domains, upper-bound indices, absent literal values, and
undefined witness expressions remain unproved. A witness cannot introduce a
new assumption or an escaping local variable.

## Reports and validation

Dependency traversal includes all nested proof branches. Referenced user
theorems must be established before use; circular references remain
unproved. Imported `export theorem` declarations can contain these commands.
Reports include base/successor obligations, branch completion, witness
membership, instantiated claims, and trusted dependencies. Reports use
[the current rules](implementation-status.md#proof-rules). Replay rejects earlier reports and reruns the trusted verifier.
Reports retain `certificate_checked: false`. The proof rules, substitution,
domain translation, solver, frontend, and execution backends remain trusted.
Lean/Rocq semantics remain deferred.

[inductive_proofs.l](../examples/inductive_proofs.l) combines these commands.
The stronger prefix-sum bound in that example needs the induction rule under
the current solver model. The successor explicitly records the induction
hypothesis before checking its goal.

```sh
dune exec lc -- prove examples/inductive_proofs.l --json _build/inductive-proofs.json
dune exec lc -- replay examples/inductive_proofs.l -o _build/inductive-proofs.json
dune exec lc -- build examples/inductive_proofs.l --sanitize -o _build/inductive-proofs
_build/inductive-proofs
```

[inductive_proofs.ml](../tests/inductive_proofs.ml) checks true and false
base/successor obligations, false dependent claims, nested cases,
branch-local facts, explicit membership and domain failures, cyclic
dependencies, imported induction, replay, CLI functional policy, and native
proof erasure with ASan/UBSan. Independent host loops check prefix sums and
the mathematical bound. Executed quantifiers check witnesses at zero, the
last valid position, and outside the domain.

[Vector-family induction](array-induction.md) now provides explicit
empty/append branches for one-dimensional array families. Synchronized
subject lists generalize multiple vectors of proved-equal lengths together.
General datatype pattern cases, arbitrary recursive definitions, nested
dependent families, and resource/region-family induction remain open.
