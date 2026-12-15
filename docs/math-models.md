# Finite mathematical models

These four ordinary L modules use immutable vectors. Their exported signatures,
definitions, domain checks and proofs go through the same verifier as client
code. They have no builtin function IDs, special proof rules or assumed
contracts. Import each module explicitly. Dune installs the sources alongside
`rewrite.l` in `share/l_language`.

| Module | Representation | Operations |
|---|---|---|
| [Sequence](../stdlib/sequence.l) | `Array[A,n]` | `length`, `at`, `append`, `replace`, `slice` |
| [Set](../stdlib/set.l) | `Array[Bool,n]` | `empty`, `contains`, `insert`, `remove`, `union`, `intersect`, `difference`, `subset`, `cardinality` |
| [Map](../stdlib/map.l) | `Array[Entry[A],n]` | `get`, `put`, `remove`, plus `empty` for Nat values |
| [Multiset](../stdlib/multiset.l) | `Array[Nat,n]` | `empty`, `count`, `insert`, `remove`, `addCounts`, `cardinality`, `union`, `intersect`, `difference` |

A sequence slice is the half-open range `[lo,hi)`. Length-changing operations
return a length witness. Sets, maps and multisets use a fixed finite universe
`[0,n)`. A map slot contains `Missing` or `Present(value)`. A key outside the
universe violates the precondition of a map lookup. Set membership outside
the universe returns false. Multiset removal requires positive multiplicity.
Union takes the larger count, addition sums the counts, and difference
truncates at zero. Storage is linear in the size of the universe.

L has no generic structural equality constraint. The generic operations
preserve element types and lengths. For precise value contracts use
`atNat`, `appendNat`, `replaceNat`, `sliceNat`, `getNat`, `putNat` and
`removeNat`. The modules also export explicit proofs such as `readAppend`,
`readWrite` and `frame`. For example, this fragment of the
[client](../examples/math_models.l) uses the public contract at each call.

```text
let xs:Array[Nat,2]=[1,2]
let three:Nat=3
let unpack(n,ys)=Seq::appendNat(xs,3)
assert n==3
assert Seq::atNat(ys,2)==three
```

Check the linked modules, then run the same example in both backends.

```sh
dune exec lc -- prove examples/math_models.l
dune exec lc -- run examples/math_models.l
dune exec lc -- build examples/math_models.l -o _build/math-models
_build/math-models
```

Both executions return 3. The same file also verifies `replaceThenRead`
for arbitrary element types. The update contracts preserve the known length,
so the caller can prove the next access is in bounds. Infinite sets, arbitrary key domains, sparse storage
and ghost-only containers remain outside these models.
