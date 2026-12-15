# Controlled proof and execution comparisons

These cases compare L implementations with identical complete result
specifications for implementation-plan section 10.2. The first case is stable
selection. The second is [forest roots](forest-roots/README.md), comparing a
doubling jump table with per-node traversal. Comparisons with other verification
tools remain planned work.

Run from the repository root on Linux/WSL with the normal compiler dependencies
and GNU time:

```sh
dune exec benchmarks/compare.exe -- --trials 9 --output _build/stable-selection-comparison.json
```

`--time-tool` selects the GNU time executable. `--trials` must be positive.
`--case forest-roots` selects the second case. The default is
`--case stable-selection`. Current reports use schema version 2 and generic
`target_obligations` / `target_goals_without_reported_smt_dependency` fields.
The historical stable-selection record retains its original field names and
rule version.
The [recorded run](stable-selection/results.json) contains the measured values
and environment metadata. Rerunning the command produces a separate report.

| Recorded metric | Buffer loop | Array selection |
|---|---:|---:|
| User invariant clauses | 3 | 0 |
| Target obligations | 33 | 3 |
| Initial SMT checks | 24 | 0 |
| Residual obligations | 0 | 0 |
| Minimum interpreter element budget | 4672 | 1760 |

The report contains nine native execution samples. The remaining sections
define the measurements and their scope.

## Equal specifications and failure model

[loop.l](stable-selection/loop.l) constructs an initialized buffer prefix.
[array.l](stable-selection/array.l) uses `compress`. Both specify:

```text
total fun select[n:Nat](mask:Array[Bool,n],input:Array[I64,n])
    => exists k:Nat. (result:Array[I64,k])
    ensures k<=n
    ensures result==compress(mask,input)
```

The harness compares the complete parsed interfaces before it accepts its
report. This includes value/type/dimension parameters, result witnesses,
preconditions, normal/failure clauses, effect rows, and totality. Both variants
use the same verifier, primitive rules, and runtime guards. Neither has a
user axiom or a solver annotation.

The result equality requires stable order and duplicate preservation over all
I64 values. The test suite compares every mask up to length seven with an
independent subsequence model. The two variants reject mismatched input shapes
and report exhausted logical allocation budgets. Their allocation costs and
the budgets at which allocation fails can differ. The execution comparison
uses the same sufficient step and element limits for both variants, recorded
in the report. It compares successful results under those limits.

The fixed execution workload selects the first 17 and last 37 elements of a
128-element vector. Values in its first half are 7; values in its second half
are 19. It repeats selection 16 times and sums each result. A separate scalar
calculation expects `16*(17*7+37*19)==13152`. Both execution backends check this
value. The workload's checksum loop has no claimed mathematical postcondition;
the verified target is `select` with the interface above.

## Measurements

| Report field | Meaning |
|---|---|
| `manual_invariants` | Source invariant clauses in `select` |
| `manual_loop_measures` | Source decreasing measures in `select` |
| `manual_claims` | Explicit `assert` and erased `have` statements in `select` |
| `manual_theorems` | Source theorem declarations in the program |
| `solver_specific_annotations` | Zero; the source contains no solver annotation construct |
| `select_obligations` | Reported obligations belonging to `select`, including domains and totality |
| `select_goals_without_reported_smt_dependency` | Goals whose evidence has no cvc5 dependency; dependency reporting is conservative |
| `prove_smt_queries` | Actual `Smt.check` attempts during the initial proof pass |
| `residual_obligations`, `residual_quantifiers` | Unproved goals and quantifier nodes remaining in their propositions |
| `check_seconds`, `prove_seconds` | One initial checking and proof pass |
| `record_admission_seconds` | Proof-record construction, including its required admission check |
| `replay_seconds`, `replay_smt_queries` | Record replay through the trusted verifier |
| `unused_function_*` | Fresh proof time/query count after adding a parsed, unused function |
| `interpreter_seconds_per_trial` | Mean in-process execution time after admission |
| `minimum_interpreter_element_budget` | Smallest successful logical element limit, found by binary search |
| `native.build_seconds` | Native compilation with the standard C11 backend |
| `native.wall_seconds` | Each complete native process run, including startup and result printing |
| `native.peak_rss_kib` | Largest GNU time maximum-RSS reading among those processes |

Source fingerprints, compiler/runtime source fingerprint, rule version,
OCaml/cvc5/C compiler versions, platform, sample count, and execution limits
are stored with the measurements. The report checks that adding the unrelated
function preserves the number of proof obligations and invalidates the old
source record. The change is an AST composition of two parsed source files;
the harness generates no source program text.

Native measurements use the standard optimized build with guards retained.
The integration tests run separate ASan/UBSan builds. The native timing samples
are short and include process startup, so scheduling noise can dominate their
difference. Peak RSS includes the process image and runtime. The logical
element budget measures cumulative charged elements rather than physical
peak memory. Initial proof and replay timings are single samples. These data
support a controlled observation about this case and this implementation.

## Shared proof work

The loop has three user invariants and a decreasing measure. The array version
uses its complete primitive specification. Both rely on the trusted selection
semantics. The loop also uses the new selected/omitted prefix rules and scoped
length bounds described in [stable selection](../docs/stable-selection.md).
The compiler rules and their tests are shared proof-engineering work. The
per-program annotation counts do not include their implementation cost.

`certificate_checked` remains false. Replay reruns the trusted verifier. The
compiler, VC rules, cvc5, primitive implementations, C backend, runtime, and
platform remain declared dependencies. Lean/Rocq semantics are deferred.
