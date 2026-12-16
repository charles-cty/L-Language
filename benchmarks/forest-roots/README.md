# Forest-root comparison

This comparison uses two L implementations with the same parsed interface,
depth certificate, result specification, and totality requirement:

```text
fun forestRoots[n:Nat](parent:Array[Nat,n],depth:Array[Nat,n]) => (roots:Array[Nat,n])
    effects {} requires all(parent<n)
    requires forall i in iota(n).
        parent[i]==i or depth[parent[i]]<depth[i]
    ensures all(roots<n)
    ensures parent[roots]==roots
    ensures forall i in iota(n). ancestor(parent,i,roots[i])
```

[jumps.l](jumps.l) doubles a uniform jump table. It has three invariants and a
decreasing measure. [traversal.l](traversal.l) tabulates n parent steps at every
node. The [prelude](../../stdlib/prelude.l) defines `ancestorAt` and `ancestor`
using bounded iteration. The [forest proofs](../../docs/parent-vectors.md)
derive the finite bound in L. Traversal costs include validation of the
parent table and the iteration itself. The annotation counts measure
source proof work for these two implementations.

Run from the repository root:

```sh
dune exec benchmarks/compare.exe -- --case forest-roots --trials 9 --output _build/forest-comparison.json
```

The harness checks complete parsed target signatures before collecting proof
or execution measurements. It records the same fields as the
[stable-selection comparison](../README.md), with `target_obligations` and
`target_goals_without_reported_smt_dependency` for the selected function.
Schema version 2 uses these names for both cases.

The SMT counts cover the complete benchmark program, including workload
call admission. Target obligation counts cover only `forestRoots`.

## Workload and domains

The measured workload has 32 nodes and two roots, 0 and 3. Nodes 0 through 2
reach 0; nodes 3 through 31 reach 3. The depth vector is `iota(32)` and strictly
decreases on every non-root edge. The checksum is `3*0+29*3==87`, calculated
independently of either implementation. Both interpreter and native runs must
return 87.

Empty and singleton forests are valid. A cycle cannot satisfy the strict depth
certificate. Out-of-range parents and mismatched certificate shapes are
rejected at call admission. Tests enumerate all parent functions up to four
nodes, select forests using independent cycle-marked edge walks, and compare
both complete result vectors with those walks. Native sanitizer cases also
cover empty, singleton, and nonmonotone node numbering.

Both variants retain runtime shape, arithmetic, step, and allocation guards.
They share error categories and the same sufficient execution budgets. Their
allocation and step costs differ, so they can exhaust a budget at different
points. The measurements compare successful runs under the recorded limits.
The element-budget search reports cumulative logical allocation charges.

The traversal constructs one output vector but validates and walks the parent
vector for each node. The jump version constructs one vector per doubling
round. This comparison therefore includes different algorithmic costs as well
as different proof obligations.

## Evidence limits

The generated report includes tool versions, source fingerprints,
proof and replay measurements, unrelated-edit checks, native timings,
RSS readings and element budgets. The 32-node workload
is small. Process startup and scheduling can dominate its native timings;
these samples do not establish a general performance ranking.

`certificate_checked` is false. Replay uses the trusted verifier. Numeric
index models, vector tabulation, bounded iteration equations, general
induction rules, cvc5, code generation and the runtime remain trusted.
