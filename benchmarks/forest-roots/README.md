# Forest-root comparison

This comparison uses two L implementations with the same parsed interface,
depth certificate, result specification, and totality requirement:

```text
total fun forestRoots[n:Nat](parent:Array[Nat,n],depth:Array[Nat,n]) => (roots:Array[Nat,n])
    requires all(parent<n)
    requires forall i in iota(n).
        parent[i]==i or depth[parent[i]]<depth[i]
    ensures all(roots<n)
    ensures parent[roots]==roots
    ensures forall i in iota(n). ancestor(parent,i,roots[i])
```

[jumps.l](jumps.l) doubles a uniform jump table. It has three invariants and a
decreasing measure. [traversal.l](traversal.l) tabulates n parent steps at every
node. Both depend on the trusted finite-forest bound and ancestry semantics.
The traversal uses a trusted execution primitive, `ancestorAt`; its internal
loop is part of the shared implementation cost. The annotation counts measure
source proof work for these two implementations.

Run from the repository root:

```sh
dune exec benchmarks/compare.exe -- --case forest-roots --trials 9 --output _build/forest-comparison.json
```

The harness checks complete parsed target signatures before collecting proof
or execution measurements. It records the same fields as the
[stable-selection comparison](../README.md), with `target_obligations` and
`target_goals_without_reported_smt_dependency` for the selected function.
Schema version 2 uses these names for both cases. Historical stable-selection
results retain their original schema and rule version.

| Recorded metric | Doubling jumps | Per-node traversal |
|---|---:|---:|
| User invariant clauses | 3 | 0 |
| Target obligations | 26 | 10 |
| Initial proof-pass SMT checks | 91 | 39 |
| Residual obligations | 0 | 0 |
| Minimum interpreter element budget | 288 | 161 |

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

[results.json](results.json) contains the recorded nine-sample run, tool
versions, source fingerprints, proof/replay measurements, unrelated-edit
checks, native timings, RSS readings, and element budgets. The 32-node workload
is small. Process startup and scheduling can dominate its native timings;
these samples do not establish a general performance ranking.

`certificate_checked` is false. Replay uses the trusted verifier. Numeric
index models, vector tabulation, finite-forest rules, cvc5, code generation,
and runtime implementations remain shared trusted dependencies. Comparisons
with external verification tools and broader workloads remain open.
