# Parent vectors and forest proofs

The [prelude](../stdlib/prelude.l) defines two transparent functions on an `Array[Nat,n]` parent vector.

```text
ancestorAt(parent,i,k)  // Follow k parent edges from i; return a Nat index.
ancestor(parent,i,j)   // Return whether j occurs on the parent chain from i.
```

Both operations require `all(parent<n)` and `i<n`. `ancestor` also requires
`j<n`. These domains apply even to zero steps or a reflexive query. Every parent
entry must be valid. The domain does not require an acyclic graph.

The mathematical definitions are:

```text
ancestorAt(parent,i,0)   = i
ancestorAt(parent,i,k+1) = parent[ancestorAt(parent,i,k)]
ancestor(parent,i,j)    = there exists a Nat k with ancestorAt(parent,i,k)==j
```

For a total function on n indices, every reachable node occurs within the first
n visited nodes. The executable `ancestor` search therefore terminates on
cycles. `ancestorAt` follows exactly k edges. A query on `[1,0]` from 0 returns 1
after five edges. It reports that 1 is reachable and that a separate root is
unreachable.

These operations also execute in ordinary source expressions in both backends.
They validate all parent entries before traversal. Each validation or traversal
step consumes the selected backend's step budget. They allocate no result array.
An invalid index reports `BoundsError`; an exhausted budget reports
`ResourceExhausted: step budget`. Native calls retain all these guards.

## Powers and uniform jump tables

The two functions expand to `orbitAt(parent,i,k)` and
`visitsWithin(parent,i,j,n)`. The implicit length is taken from the evaluated
table. User-defined functions with the same names keep their own identity.
The trusted iteration model supplies zero and successor equations.
A bounded visit is an existential over step counts from zero through the
limit, inclusive. It can stop at the first matching node after validating the
whole table. The equivalence to unrestricted reachability follows from
the library theorem `boundedPower`.
The [rewrite library](../stdlib/rewrite.l) proves the index bound `stepRange`
by induction on the number of steps. The proof uses the whole-vector domain
to bound the next parent. The rule `composeSteps` invokes that theorem and
inducts on the second step count.

```text
ancestorAt(parent,ancestorAt(parent,i,a),b) == ancestorAt(parent,i,a+b)
ancestor(parent,i,ancestorAt(parent,i,k))
```

The verifier checks the parent and start-index domains. Steps are nonnegative.
A quantified equality can describe a uniform jump table:

```text
forall i in iota(n). jumps[i] == ancestorAt(parent,i,span)
```

This equality permits composition of jump-table reads. `jumps[jumps]` describes
twice the previous distance. The verifier specializes the pointwise equation at each in-range read
and uses `composeSteps` when the step counts agree. A table whose ith entry takes
i edges cannot use the uniform composition rule.

## Finite forests and depth

[forest.l](../examples/forest.l) has a complete source contract. Its second
argument is a Nat depth certificate:

```text
requires all(parent < n)
requires forall i in iota(n).
    parent[i] == i or depth[parent[i]] < depth[i]
```

A strict decrease excludes every non-root cycle. A chain contains at most n
distinct nodes before it reaches its root. It reaches that root after at most
n-1 edges. Consequently, any two powers with at least n-1 edges agree at the
same starting node. The L theorem `stablePowers` requires the threshold, the valid parent
vector and a strict certificate over the full index set.
A nonstrict depth comparison supplies no such evidence.

For a non-root start and a positive edge count, the rules also establish:

```text
depth[ancestorAt(parent,i,k)] < depth[i]
```

Roots retain their depth. The rule requires `parent[i]!=i` for strict descent.

The example starts at one edge and doubles the span. Its invariants preserve
valid jump indices, a positive span, and the uniform power relation. The
measure `n-min(span,n)` proves termination. On exit, the verifier establishes
valid result indices, `parent[roots]==roots`, and the result's ancestry in the
original parent vector. Returning `iota(n)` fails this contract on a general
forest. Empty forests and singleton roots need no loop iterations.

The library also proves `strictlyBelow` by induction on the step count.
The source proof `repetition` applies `pigeonhole` to a tabulation of the
first n+1 powers. Its dependency `noInjection` uses [generalized
induction](inductive-proofs.md#changing-the-induction-hypothesis) on a
shorter, renumbered table. A repeated power gives a fixed point under
strict descent by `collisionFixed`. Without any depth certificate,
`advanceWitness` and `boundedPower` still provide an index below n.
Thus `visitsPower` applies even on cycles. No trusted finite saturation
or collision rule is needed.

## Renumbering

Let f map valid old indices to valid new indices. If both parent vectors are
valid and the following square commutes at every old index,

```text
newParent[f[i]] == f[parent[i]]
```

then repeated lookup commutes with f:

```text
f[ancestorAt(parent,i,k)] == ancestorAt(newParent,f[i],k)
```

The checked induction theorem `renameSteps` requires f's full source length,
target range, both parent domains, the same step count, and the exact square.
The source and target may have different sizes. Injectivity is unnecessary for this
forward simulation. Inverse renumbering, node identity preservation, and
deletion of intermediate nodes need additional premises and rules.

## Evidence and validation

Reports use [the current rules](vcgen.md#proof-rules).
They record `finite iteration equations`, the checked source digest and
the transitive theorem dependencies. Removing the rewrite library leaves
the forest proof open. With the standard theory, the dependency list includes
`theorem:noInjection`, `theorem:pigeonhole`, `theorem:stablePowers` and
`theorem:visitsPower`. See [checking the library in isolation](rewriting.md#standard-theory).
Replay rechecks the source proofs with the L
verifier. Generic induction, the finite iteration equations, array and
arithmetic reasoning, frontend, VC encoding, backends and runtime remain
in the trusted computing base as applicable.

```sh
dune exec lc -- prove examples/forest.l --json _build/forest.json
dune exec lc -- replay examples/forest.l -o _build/forest.json
dune exec lc -- build examples/forest.l --sanitize -o _build/forest
_build/forest
```

[parent_vectors.ml](../tests/parent_vectors.ml) checks valid and false power,
range, depth, saturation, and renumbering claims. It tests invalid whole-vector
domains at zero steps, empty inputs, cycles, missing graph premises, nonuniform
tables, wrong depth certificates, erased imported theorems, and all CLI
admission policies. Native cases run under ASan/UBSan and check step exhaustion.
Independent single-edge walks check arbitrary total parent functions,
reachability, shuffled forest labels, and renumbering. Enumeration of every
total parent function on up to four nodes checks every forest's roots and the
n-1 edge bound without using the compiler's power rules.
