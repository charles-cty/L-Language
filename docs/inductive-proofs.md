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
Use explicit subjects to choose a particular scheme. For automatic Nat
selection, omit the name as shown below.

## Induction from definitions

```text
fun count(n:Nat,a:Nat) => (r:Nat) effects {} do
    if n==0 then return a else return count(n-1,a+1) end
end

theorem neutral(n:Nat): count(n,0)==n
proof induct by auto end
```

The search tries the stronger statement `count(n,a)==a+n`. Substituting
zero for the fresh accumulator must recover the original statement after
normalization. The induction scheme comes from the checked definition.
At zero the body returns `a`. On the other path the argument pair is
`(n-1,a+1)`. The checker establishes nonnegativity, strict descent of
the first argument and every specialized premise before adding
`count(n-1,a+1)==(a+1)+(n-1)` to that branch.

The rule is strong Nat induction. It follows by ordinary induction on
the statement that the predicate holds for every smaller natural,
universally quantifying the other arguments. The checker reconstructs
the one-step equation at a visible, pure, unconditional total function.
The heuristic currently recognizes direct recursion on distinct Nat
variables with a positive constant decrement, including different
decrements at multiple call sites. It also tries shared Nat sums and
products as candidates for generalization. A conditional contract can
still be used through its proved premises. Imported private bodies and
general mutual or lexicographic recursion do not supply these schemes.

When no definition applies, the selector ranks eligible Nat arguments
by how successor normalization exposes a predecessor, how much the zero
case simplifies and where the argument occurs. Both branches must close.
The same search is available to `show ... by auto` in structured proofs.
The [waterfall](rewriting.md#proof-search-and-replay) is bounded.

## Changing the induction hypothesis

`induct n generalizing xs do ... end` keeps `xs` arbitrary in the
predecessor hypothesis. The step can invoke it with `by induction(table)`.
For several arguments use `generalizing (a,b)` and `by induction(x,y)`.
The arguments are independent scalar or `Bytes` parameters. Their types,
domains and the corresponding guards are checked on every application.
The base case has no such hypothesis. Repeated subjects, already
specialized parameters and dependent binding types are rejected.

In [rewrite.l](../stdlib/rewrite.l), `noInjection` changes both the bound
and the table. At zero the first entry would be a natural below zero.
For a positive bound, remove the first entry, keep smaller images and
decrement larger images. Injectivity excludes equality with the removed
image. The L proof establishes the new range and pairwise inequality,
then supplies this exact tabulation to the predecessor hypothesis.
`pigeonhole` uses the contradiction to prove an existential collision.
Neither lemma is installed as an axiom.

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
[Guarded induction](guarded-induction.md) generalizes local premises that
mention the inducted value and checks their predecessor instances before
using its hypothesis. Other parameter types must remain independent of that
value. General induction over dependent type families needs further rules.

The checked library theorem `sumStep` supplies the Nat prefix-sum equation
`sum(iota(k+1))==sum(iota(k))+k` and primitive evaluation handles the zero case. A residual prefix sum is a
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
[the current rules](vcgen.md#proof-rules). Replay rejects earlier reports and reruns the trusted verifier.
Reports retain `certificate_checked: false`. The proof rules, substitution,
domain translation, solver, frontend, and execution backends remain trusted.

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

[Vector-family induction](array-induction.md) provides explicit
empty/append branches for one-dimensional array families. Synchronized
subject lists generalize multiple vectors of proved-equal lengths together.
General datatype pattern cases, arbitrary recursive definitions, nested
dependent families, and resource/region-family induction remain open.
