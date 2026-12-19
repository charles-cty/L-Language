# Independently checked SMT queries

The compiler can export residual unsatisfiable SMT queries with cvc5 Alethe
proofs and check them with [Carcara](https://github.com/ufmg-smite/carcara).
The tested combination is cvc5 1.4.2 and
[Carcara revision 7043482](https://github.com/ufmg-smite/carcara/tree/7043482ea0335e4146a13449e264299fbb904e8b).
The 1.1.0 release lacks the required `--rare-file` option. Install the tested
revision with `cargo install --git https://github.com/ufmg-smite/carcara --rev 7043482ea0335e4146a13449e264299fbb904e8b --locked carcara`.
Carcara is optional. Set `L_CARCARA` to its executable, or put `carcara` on PATH.
`L_CVC5` selects cvc5 as for ordinary proof runs.

```sh
dune exec lc -- prove examples/local_sum.l --certificates _build/sum-certificates
dune exec lc -- replay examples/local_sum.l --certificates _build/sum-certificates
```

## Query construction

After rewriting, the verifier can decide affine identities, constant
comparisons and simple integer bounds locally. It uses exact integers,
including the nonnegative lower bound for Nat and both limits of I64.
It propagates bounds across asserted variable equalities. Only unconditional
comparisons can narrow a bound. Source domain and overflow checks remain
separate obligations.

The scalar encoder checks Boolean and integer sorts and admits only
quantifier-free linear integer arithmetic with Boolean structure and
conditionals. Each multiplication needs a constant factor after lowering.
An unsupported goal stays open. Dropping an unsupported assumption weakens
the context and can leave a valid goal open.

The encoder collects coefficients, orders abstract reads by their logical
terms and normalizes comparison direction. It splits top-level conjunctions,
keeps implications and disjunctions intact and follows shared symbols
transitively from the goal. It keeps closed facts. Closed goals and
entry-feasibility audits use the full encodable context. For an open goal,
an inconsistency in an unrelated component can go unused. The encoder
renumbers the surviving symbols and sorts and deduplicates the facts.

Each `smt_requests` entry records the purpose path, the number of selected
facts before type bounds, the query digest and whether the query discharged
the obligation. The trace includes repeated requests served by the cache.
A failed search probe and an unavailable offline query both have
`discharged: false`. The digest links the trace, proof steps and manifest.
Replay checks the exact problem text and proof files.

## Export and replay

Export requires a new output directory. Its parent must exist. A bundle has

- `manifest.json`: the ordinary L proof report, query filenames, and check status.
- `query-NNNN.smt2`: an exact residual SMT problem from the current verifier.
- `query-NNNN.alethe`: the corresponding cvc5 proof.
- `rewrites.rare`: the fixed rewrite schemas accepted by this compiler version.

Capture starts before execution admission. It includes every distinct query
that returns `unsat` during admission, proof generation, and report generation.
This includes successful search side conditions as well as final scalar goals.
Repeated queries have one certificate. Satisfiable and unknown queries do not
receive certificate files. The report also records unsuccessful attempts.
The verifier still checks the L steps that connect arithmetic obligations
to source claims.

The compiler reruns each captured query with proof production and
`--proof-granularity=dsl-rewrite`. Each proof is checked against its exact
problem file. Acceptance requires both exit status zero and stdout `valid`.
Carcara's `holey` result can have exit status zero and is rejected. Unknown
rules, missing tools, timeouts, and invalid proofs fail export or replay.
Each solver/checker certificate operation has a 10 second wall-clock limit;
cvc5 also has its normal 2 second internal time limit.

The manifest starts with unchecked status. It is marked checked only after all
queries pass. A bundle with zero queries keeps `certificate_checked: false`.
A failed export leaves its diagnostic artifacts and unchecked manifest. Use a
new directory for a later attempt.

Replay first checks the manifest structure, fixed rewrite schemas, and every
proof with Carcara. It then runs the L frontend and verifier with a restricted
SMT interface: only an exact query from the checked bundle returns `unsat`.
Every other query returns `unknown`. This path never starts cvc5. Replay checks
the source fingerprint, imported source digests, rule version, ordinary proof
report, and complete regenerated set of successful queries. A modified source,
query, rewrite file, or invalid proof fails. Extra unused certificates also fail
the final set comparison. Replay requires Carcara and the trusted L verifier;
cvc5 is required only to generate new bundles and for ordinary proof runs.

## Trusted boundary

Bundle status applies to the captured SMT queries. The embedded L proof report
keeps `certificate_checked: false` and its trusted backend status. The frontend,
VC generation, scalar abstraction, array rules, admission rules, runtime, and
code generator remain trusted. SMT certificates check the arithmetic encoding
passed to the solver. They do not establish that the encoding represents the
source program correctly or that array normalization is valid.

The fixed RARE schemas are also trusted. Carcara checks substitution and
premises for their applications. It does not prove the schema statements.
The schemas in [certificate.ml](../lib/certificate.ml) are:

| Schema | Justification |
|---|---|
| Boolean double negation | Boolean truth table |
| Boolean equality with true or false | The equality follows the value or its negation |
| `>` and `<` elimination, `<=` reversal | Integer total order |
| Integer `<=` normalization and negated `>=` tightening | No integer lies strictly between adjacent integers |
| Integer equality as two inequalities | Antisymmetry of integer order |
| Nonintegral real threshold tightened to an integer bound | For integer `x` and nonintegral `c`, `x >= c` iff `x >= floor(c)+1`; the proof must establish both premises |
| Equal branches of `ite` | Each Boolean branch returns the same value |
| Reflexive equality | Every value equals itself |
| Symmetric equality | Exchanging the two operands preserves equality |
| Negated `ite` condition | Swapping the branches preserves the selected result |
| `ite-eq` | The selected value equals the selected branch |
| Integer comparison over `ite` | Compare the value from the selected branch |
| Equality over `ite` | Compare the selected branch with the same value |
| Boolean `ite` with a true then branch | The result equals the disjunction of the condition and the else branch |
| Integer `>=` normalization | Subtracting the same integer preserves order |
| Implication with a false conclusion | The implication equals the negation of its premise |
| Integer `<=` comparison over `ite` | Compare the selected integer branch with the bound |
| Integer `max` lower bound | Selecting the greater argument gives a value at least as large as the second argument |

The schemas use cvc5 rule names and their statements follow cvc5's rewrite
database. They are finite, built into the compiler, and compared exactly during
replay. The manifest names rewrite version `l-smt-rewrites-4`; this version is
separate from the L source proof rules. Additional solver rewrites remain
unsupported until explicitly added and reviewed. The compiler never loads the
full solver rewrite database as a trusted file and never asks Carcara to permit
unknown rules.

Tests use real cvc5 and Carcara for linear implications, 25 independently
enumerated integer boundary cases, 54 conditional models, adjacent
countermodels, source proofs, proof/problem binding, tool failures, timeouts,
and mutation rejection. Nineteen representative source programs exercise checked
queries, including prefix balance, extrema, ordering, array updates through
borrows, failure contracts, callback contracts/tabulation/folds/rank, physical
allocation failure examples, forest roots, content loops, and Nat/vector
induction, imported generic theorems, and vector reversal. Two
additional array-law-only programs retain zero-query unchecked status.

If Carcara is absent, the default suite prints an explicit skip for external
certificate tests. When `L_CARCARA` is set, absence is an error. Set it when running
`dune runtest` to require the complete integration path.
CLI replay tests set `L_CVC5` to a missing executable to check that certificate
replay has no solver dependency.
