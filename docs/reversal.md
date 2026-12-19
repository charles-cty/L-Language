# Vector reversal proofs

`reverse(values)` returns a vector in the opposite element order. It preserves
the element type and length. Elements can be scalars or structured values,
including nested arrays. Reverse applies to one-dimensional arrays; use rank
lifting to reverse each vector cell of a matrix.

The prelude defines `reverse` with `tabulate`. At each valid output index `i`,
the callback reads `values[n-1-i]`. Ordinary tabulation and array equality
prove these equations:

- `size(reverse(xs)) == size(xs)` and the corresponding shape identity.
- `reverse(reverse(xs)) == xs`.
- `reverse(xs)[i] == xs[size(xs)-1-i]` at a valid index `i`.
- Literal-vector reversal, including empty and singleton vectors.

Pointwise and array-extensionality rules combine these equations with other
array operations. For `k <= size(xs)`, they can prove:

```text
take(k,reverse(xs)) == reverse(drop(size(xs)-k,xs))
drop(k,reverse(xs)) == reverse(take(size(xs)-k,xs))
```

The empty and full prefixes use the same rule. The index equation uses exact
mathematical integer arithmetic internally. Its `size(xs)-1-i` expression is
used only under valid-index assumptions. A source Nat expression still needs
each subtraction domain established. For an empty vector, no valid element
index exists. Reverse never provides evidence for an access at index zero.

## Domains and execution

Reverse has no additional mathematical failure condition once its input value
is defined. Input domains remain separate from value normalization. A double
reversal cannot hide out-of-bounds reads, invalid slices, division by zero,
I64 overflow, or an unresolved callback domain used to construct that input.
Known record fields and nested-array observations retain their recursive types
when read through the reverse index equation.

Both execution backends call the prelude function and construct its result
with `tabulate`. Two calls construct two vectors. Logical allocation budgets,
physical allocation failures, result promotion, and cleanup remain observable.

[reversal.l](../stdlib/reversal.l) exports a generic length theorem, I64
inverse and prefix theorems, and a checked I64 reverse function with length,
inverse, and element contracts. The [source example](../examples/reversal.l) uses these exports
through a module interface. Both execution backends return `([11,7,3],0)`.

```sh
dune exec lc -- prove examples/reversal.l --json _build/reversal.json
dune exec lc -- replay examples/reversal.l -o _build/reversal.json
dune exec lc -- build examples/reversal.l --sanitize -o _build/reversal
_build/reversal
```

## Evidence and validation

Reports record applications of checked source theorems. Source and rule-version
changes invalidate replay. L array normalization and VC generation remain
trusted. Optional SMT certificates check the residual
arithmetic queries and replay them without cvc5. The whole L proof report keeps
`certificate_checked: false`.

[reversal.ml](../tests/reversal.ml) checks inverse/shape/index laws, both prefix
directions, nested and record elements, Boolean values, gathers, rank cells,
and wrong direction or boundary claims. An independent host model reverses
arrays by pairwise swaps, then checks all prefix lengths. Native cases use
ASan/UBSan and test region lifetime, empty/singleton results, overflow, bounds
failure, and the allocation budget of an executed double reversal.
