# Generic theorem interfaces

Theorems can bind rigid value types before their Nat dimensions:

```text
export theorem length[A,n:Nat](values:Array[A,n]): size(values)==n
proof
    show size(values)==n by arithmetic
end
```

The proof is checked once for an arbitrary `A`. A type binder grants no
numeric, structural-equality, ordering, or resource operation. The proof can
observe known array shapes, project known product/record fields, and use typed
callbacks under the existing callback-domain rules. The theorem interface
cannot bind effect instances. Duplicate binders, built-in type names, and type
binders after dimensions are rejected. Every dimension needs a stored array
witness in the parameters.

## Applications

Use `by length(values)` to supply value arguments, or `by length` when finite
matching can infer all values, types, and dimensions from the claim. Type
arguments are inferred; source has no explicit type-application syntax. Repeated
type parameters must agree across every actual argument. Numeric, Boolean,
product, record, sum, nested-array, and pure function types retain their ordinary
identities. Resource permissions cannot be type arguments.

Each explicit application uses the ordinary generic-call checker, then retains
an instantiated proof interface. Its parameter types, formula nodes, lambda
binders, and quantifier binders use the same type substitution. Dimensions keep
their separate value substitution and shape obligations. Implicit matching
checks type substitutions as well as value substitutions. If the claim does
not determine all parameters, supply value arguments. Unused unconstrained type
parameters leave an application unavailable.

An implication theorem requires every premise before its conclusion can be
used. Actual argument expressions must have established domains, even when the
formula discards those arguments. Fixed or repeated dimensions must agree
statically for the proof application. An unproved shape obligation cannot be
deferred to an executable runtime guard. Nested unsupported shape cases stay
unproved.

Theorems become available only after their full proofs pass. Forward references
use the existing dependency traversal. Cyclic and unproved declarations supply
no assumptions. Function-body `have` statements, nested proof blocks, and
module clients share these rules. A generic theorem can construct an existential
witness of type `A`; witness checking infers that type directly and still checks
the witness domain and membership. It does not require equality on `A`.

## Modules and execution

[shape_lemmas.l](../stdlib/shape_lemmas.l) exports length, product-length, and
bounded-position theorems. Clients use their import alias in `by` references.
Type binders stay local even when another module type has the same name.
Public statements keep the existing type visibility rules. Private helpers
cannot occur in public statements. Private proof bodies remain module-local.

[generic_theorems.l](../examples/generic_theorems.l) uses these exports inside a
generic record consumer. It checks numeric, nested-array, and empty string
arrays. Both backends return `(3,2,0)`. Proof applications are erased; the
existing generic-call shape guards, arena promotion, cleanup, and allocation
rules execute normally.

```sh
dune exec lc -- prove examples/generic_theorems.l --json _build/generic-theorems.json
dune exec lc -- replay examples/generic_theorems.l -o _build/generic-theorems.json
dune exec lc -- build examples/generic_theorems.l --sanitize -o _build/generic-theorems
_build/generic-theorems
```

Reports use [the current rules](implementation-status.md#proof-rules) and include `theorem_interfaces` with type and dimension
binders. Source fingerprints and imported digests invalidate changed statements
or proofs. Reports from earlier rule versions fail replay. The complete report
keeps `certificate_checked: false`. Optional SMT bundles independently check
the residual SMT queries, including solver-free replay. Type substitution, L
proof rules, and VC generation remain trusted. Lean/Rocq remain deferred.

[generic_theorems.ml](../tests/generic_theorems.ml) checks positive and negative
source programs, explicit/implicit instances, repeated-type disagreements,
missing premises, empty and nested arrays, scoped witnesses, imported proof
failure, version/source invalidation, and erased native execution with
ASan/UBSan. An independent host model checks 120 structured array inputs.
