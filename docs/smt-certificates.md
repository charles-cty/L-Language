# Independently checked SMT queries

The compiler can export residual unsatisfiable SMT queries with cvc5 Alethe
proofs and check them with [Carcara](https://github.com/ufmg-smite/carcara).
The tested combination is cvc5 1.4.2 and Carcara 1.1.0. Carcara is an optional
external tool. Set `L_CARCARA` to its executable, or put `carcara` on PATH.
`L_CVC5` selects cvc5 as for ordinary proof runs.

```sh
dune exec lc -- prove examples/local_sum.l --certificates _build/sum-certificates
dune exec lc -- replay examples/local_sum.l --certificates _build/sum-certificates
```

Export requires a new output directory. Its parent must exist. A bundle has:

- `manifest.json`: the ordinary L proof report, query filenames, and check status.
- `query-NNNN.smt2`: an exact residual SMT problem from the current verifier.
- `query-NNNN.alethe`: the corresponding cvc5 proof.
- `rewrites.rare`: the fixed rewrite schemas accepted by this compiler version.

Capture starts before execution admission. It includes every distinct query
that returns `unsat` during admission, proof generation, and report generation.
This includes successful search side conditions as well as final scalar goals.
Repeated queries have one certificate. Satisfiable and unknown queries do not
enter the bundle. The bundle records a set of checked queries; it does not map
each source goal to a complete proof tree.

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

Replay checks the source fingerprint, imported source digests, rule version,
ordinary proof report, and regenerated query set. It compares each stored
problem with the regenerated query, checks the fixed rewrite file, and calls
Carcara again. A modified source, query, rewrite file, or invalid proof fails.
Replay still runs the trusted L verifier and cvc5. Offline replay without that
verifier and a solver is a remaining requirement.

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
| `>` and `<` elimination, `<=` reversal | Integer total order |
| Integer `<=` normalization and negated `>=` tightening | No integer lies strictly between adjacent integers |
| Integer equality as two inequalities | Antisymmetry of integer order |
| Nonintegral real threshold tightened to an integer bound | For integer `x` and nonintegral `c`, `x >= c` iff `x >= floor(c)+1`; the proof must establish both premises |
| Equal branches of `ite` | Each Boolean branch returns the same value |
| Reflexive equality | Every value equals itself |

The schemas use cvc5 rule names and their statements follow cvc5's rewrite
database. They are finite, built into the compiler, and compared exactly during
replay. Additional solver rewrites remain unsupported until explicitly added
and reviewed. The compiler never loads the full solver rewrite database as a
trusted file and never asks Carcara to permit unknown rules.

Tests use real cvc5 and Carcara for linear implications, 25 independently
enumerated integer boundary cases, adjacent countermodels, source proofs,
proof/problem binding, tool failures, timeouts, and mutation rejection. If Carcara is
absent, the default suite prints an explicit skip for external certificate
tests. When `L_CARCARA` is set, absence is an error. Set it when running
`dune runtest` to require the complete integration path.
