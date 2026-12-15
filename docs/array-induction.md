# Vector-family induction

`induct input` with `case empty` and `case append` proves a property of all
finite vectors in a declared family. It is available in theorem proofs and
function-body proof blocks.
Use `induct (left,right)` to generalize several equal-length vectors together.
The examples below show the explicit steps. The executable examples use
[`by auto`](inductive-proofs.md#automatic-branches) to solve both branches.

```text
theorem sumLower[n:Nat](input:Array[Integer,n]):
    (forall value in input. value>=1) implies sum(input)>=toInteger(n)
proof
    assume forall value in input. value>=1
    induct input do
        case empty do
            show sum(input)>=toInteger(n) by arithmetic
        end
        case append do
            have sum(take(n-1,input))>=toInteger(n-1) by induction
            have input[n-1]>=1 by arithmetic
            show sum(input)>=toInteger(n) by induction
        end
    end
end
```

The complete [array_induction.l](../examples/array_induction.l) example also
uses a local proof block in executable Nat code. Integer arithmetic executes
in the interpreter; native executable Integer operations retain their
existing restriction. Integer theorem proofs are erased before lowering.

## Rule

For an input parameter `input:Array[A,n]`, the verifier generalizes the input and
its declared length `n` together. Other parameters stay fixed. An empty
branch substitutes `[]` for `input` and zero for `n`.

The append branch introduces a fresh Nat length `k`, a fresh vector
`prefix:Array[A,k]`, and a fresh value `last:A`. It substitutes
`concat(prefix,[last])` for `input` and `k+1` for `n`. Source expressions
`take(n-1,input)` and `input[n-1]` then denote the prefix and last element.
Their normal subtraction, prefix, and index domains remain checked.

The induction hypothesis uses the pending property at `prefix` and `k`.
As with [guarded Nat induction](guarded-induction.md), all local premises
that depend on the generalized input or length become antecedents of that
hypothesis. `by induction` must establish each predecessor premise before
using its conclusion. A current nonempty condition does not prove that the
prefix is nonempty. Type-witness metadata supplies no extra antecedent.

Both branches must close. Every executed proof command must pass. A branch
excluded by established specialized premises can close through contradiction.
The verifier restores the original proof state after the induction command.
Fresh lengths, prefix values, last elements, and branch facts cannot escape.
Nat and vector induction share this scoped proof-state implementation.

## Synchronized vectors

`induct (left,right)` uses the same empty/append branches. Each named subject
must be a distinct vector value parameter. The verifier first establishes
that all selected vectors have equal lengths in the current proof context.
This follows from a shared dimension binder or from proved premises, such
as `n==m` or `size(left)==size(right)`. An unproved equality rejects the
induction even if its pending goal is `true`.

The empty branch substitutes an empty vector for every subject and zero
for every selected dimension. The append branch introduces one common
prefix length, a separate prefix vector for each subject, and a separate
last element for each subject. Last elements can have different types.
The predecessor hypothesis changes all selected vectors and dimensions at
the same time. It retains their dependent local premises as antecedents.

```text
theorem sumOrder[n:Nat](left:Array[Integer,n],right:Array[Integer,n]):
    (forall i in iota(n). left[i]<=right[i]) implies sum(left)<=sum(right)
proof
    assume forall i in iota(n). left[i]<=right[i]
    induct (left,right) do
        case empty do
            show sum(left)<=sum(right) by arithmetic
        end
        case append do
            have sum(take(n-1,left))<=sum(take(n-1,right)) by induction
            have left[n-1]<=right[n-1] by arithmetic
            show sum(left)<=sum(right) by induction
        end
    end
end
```

The subjects can use a shared declared dimension, different declared
dimensions proved equal, dynamic lengths, or a mix of declared and dynamic
lengths. Source names such as `n` and `m` keep their own identities; their
branch substitutions use the same generalized length. Dynamic vectors use
their `size` observations. Each prefix and last element has a fresh identity,
including when all selected vectors have the same element type.

The [synchronized_induction.l](../examples/synchronized_induction.l) example
also proves and executes ordered Nat totals. The result is `(4,13)`.

## Accepted families

The inducted name must refer to a one-dimensional function or theorem value
parameter. Its length is a declared Nat dimension or a dynamic dimension
such as `Bytes`. A dynamic vector uses `size(input)` to observe its length.
The element type can be scalar, structured, or a rigid function type
parameter, subject to the ordinary source type and proof rules.

Element types and all unselected binding types in scope must be independent
of the generalized lengths. A second parameter `other:Array[A,n]` must therefore
be included in the synchronized subject list. A local value `local:Array[A,n]`,
an unselected third vector, or nested elements `Array[Array[A,n],n]` require more
dependent family rules. Fixed-length parameters such as `Array[A,3]` do not expose a
generalized family through this command. A shadowed name, a scalar, a matrix,
or an already specialized parameter cannot serve as the induction subject.

Independent vector parameters can be inducted in nested scopes. Local
scalar expressions are translated to the frozen symbolic state before the
branch substitutions. Resource-state symbols remain distinct from the
fresh family symbols.

## Exact sums and domains

The trusted exact arithmetic model uses:

```text
sum([]) == 0
sum(concat(prefix,[last])) == sum(prefix)+last
```

The extension equation applies to Nat and Integer elements. Residual Nat
sums are nonnegative scalar values. Residual Integer sums are signed scalar
values. No positivity is assumed for an Integer sum. cvc5 receives these
scalar terms and finite equations, with no recursive quantified axiom.

[Structured folds](structured-folds.md) can use the same induction rule to
prove a record's count and exact total together. Each field uses the prefix
hypothesis; callback domains and recursive shapes remain separate obligations.

I64 sums keep their complete intermediate-overflow obligations. Vector
induction does not remove arithmetic or shape guards, reorder a reduction,
or authorize an undefined array observation. General recursive datatypes,
nested dependent vector families, and multidimensional structural
induction need further rules.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules). They record empty/append completion, the generalized
predicate, its local premises, and `trusted vector induction` dependencies.
Imported theorem applications retain this dependency. Replay reruns the
trusted verifier and rejects changed sources or earlier rule versions.
Reports retain `certificate_checked: false`; Lean/Rocq semantics remain
deferred.

[array_induction.ml](../tests/array_induction.ml) checks lower and upper sum
bounds, dynamic vectors, structured and generic values, nested induction,
local blocks, guarded predecessor hypotheses, rejected dependent binding
types, intermediate overflow, branch domains, imported proofs, replay, all
CLI admission modes, erasure budgets, and ASan/UBSan native execution.
An independent scalar model checks 25 lower-bound pairs on both sides of
the valid boundary. Exhaustive short signed vectors check exact sums and
entry premises against host arithmetic.

[synchronized_induction.ml](../tests/synchronized_induction.ml) adds shared,
distinct, and dynamic length families; mixed element types; three subjects;
independent fresh values; missing or guarded length equalities; dependent
binding rejection; scoped and imported proofs; invariant-gated admission;
replay; and native sanitizers. An independent difference-sum model checks
25 gap bounds. Exhaustive short vector pairs check shape agreement,
pointwise preconditions, and complete sum results.

```sh
dune exec lc -- prove examples/array_induction.l --json _build/array-induction.json
dune exec lc -- replay examples/array_induction.l -o _build/array-induction.json
dune exec lc -- build examples/array_induction.l --sanitize -o _build/array-induction
_build/array-induction
```
