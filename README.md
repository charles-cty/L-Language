# L

L is an experimental array language for deductive verification. The repository
contains an OCaml compiler prototype, a checked interpreter, a C11 backend, and
design documents in [docs/](docs/language-design.md).

Memory safety is a mandatory execution condition. The prototype retains bounds,
shape, arithmetic, and allocation checks. Source code cannot turn an unproved
contract into permission to remove those checks. The frontend, verifier, code
generator, primitive implementations, and runtime are trusted components.

## Language features

- **Shape and rank.** Array types carry dimensions. For a matrix of type
  `Array[Integer,m,n]`, [`rank(sum,1)(a)`](examples/row_totals.l) applies
  `sum` to each row and produces a vector of length `m`.
  The [rank operator](docs/rank.md) also works with user-defined functions.
- **[Mutable value semantics](docs/affine-values.md).** After `var b=a` copies
  an array value, `b:=update(b,0,42)` changes only `b`. The compiler can
  [reuse storage](docs/native-memory.md) when it preserves this behavior.
- **[Lexical regions](docs/regions.md) and disjoint borrows.** Regions limit
  the lifetime of local storage. [`splitMut`](examples/split_mut.l) gives
  exclusive access to two disjoint slices and suspends access to the parent
  array until the borrow ends.
- **[Algebraic effects](docs/custom-effects.md) and [affine effect handlers](examples/affine_effects.l).**
  A handler can resume a captured continuation at most once. In
  `ask(k)=>k(5)+1`, the handler supplies `5` to the suspended computation,
  then adds `1` to its result. [Polymorphic effect rows](docs/effect-rows.md)
  let a higher-order function carry the effects of its callbacks.
- **[Affine functions](docs/affine-values.md#single-use).** A function of type
  `affine fn(A)->B` can be called at most once or left unused. Passing it
  by value transfers the right to call it.
- **[Modular implicits](docs/implicit-evidence.md).** A generic function can
  require `T:Add` to use `+` on values of type `T`. At each call, the compiler
  selects a matching implicit module from lexical scope. It rejects missing
  or ambiguous implementations.
- **[Contracts and proofs](docs/function-proofs.md).** Programs and
  specifications share array operations. For example, [stable selection](docs/stable-selection.md)
  shows how to prove that a buffer loop and an array expression both select
  exactly the matching elements in input order.

## Build and test

Use Linux or WSL with OCaml 5.2 or later and Dune 3.16 or later. Install the OCaml package
dependencies with opam:

```sh
opam install . --deps-only
opam exec -- dune build
opam exec -- dune runtest
```

Put `cvc5`, `souffle`, and a GCC-compatible C11 compiler on PATH. cvc5 handles residual linear
arithmetic goals. Souffle runs the relational analysis. The test suite exercises
both integrations and compiles native programs. I/O cleanup tests use Linux
`/proc/self/fd`, `/dev/full`, and `prlimit` from util-linux. `CC`, `L_CVC5`, `L_SOUFFLE`, and
`L_TEMP_DIR` select the compiler, tools, and temporary directory.

To install the command and its data files for the current user, run

```sh
opam exec -- dune build @install
opam exec -- dune install --prefix "$HOME/.local" --sections bin,share
export PATH="$HOME/.local/bin:$PATH"
lc --help
```

The installed command finds the rewrite library, runtime header and analysis
rules under `share/l_language` in the same prefix. Explicit `L_STDLIB`,
`--runtime` and `--rules` settings take precedence.

## Use the compiler

Run these commands from the repository root:

```sh
dune exec lc -- check examples/positive_sorted.l
dune exec lc -- run examples/positive_sorted.l
dune exec lc -- run examples/async.l
dune exec lc -- run examples/positive_sorted.l --entry positiveSorted --arg '[3,-1,3,0,2]'
dune exec lc -- prove examples/positive_sum.l --json _build/positive-sum.json
dune exec lc -- replay examples/positive_sum.l -o _build/positive-sum.json
dune exec lc -- prove examples/local_sum.l
dune exec lc -- prove examples/clear_prefix.l
dune exec lc -- build examples/positive_sorted.l -o _build/positive-sorted
_build/positive-sorted
dune exec lc -- build examples/split_mut.l --development --sanitize -o _build/split-mut
_build/split-mut
dune exec lc -- analyze examples/positive_sorted.l -o _build/facts
dune exec lc -- dump-core examples/local_sum.l
dune exec lc -- run examples/recoverable_copy.l --entry tryCopy --arg '"input.bin"' --arg '"output.bin"'
```

`check` checks the source types and mandatory admission obligations.
`prove`, `run` and `build` require all proof goals in scope by default.
With `--development`, `run` and `build` report deferred proofs on standard
error and keep runtime guards and execution budgets. Deferred goals can include
named-function termination and source-level runtime checks. Program output
stays on standard output.
Mandatory admission checks such as call preconditions and erased claims
still apply.

Define a named function with `fun name(x:T) => (r:U) do ... end` and an
anonymous function with `fun(x:T) => expression`. Write its type as
`fn(T) -> U`. The unit type and its value are both written `()`. Use `!` for
a result that cannot return normally.

A [generic function name](docs/generic-functions.md#named-functions-as-values)
can serve as a callback or a stored function value. For a function
`identity[A]` returning its input, `let f:fn(Nat)->Nat=identity` selects
the `Nat` instance.

Use a [block expression](docs/value-blocks.md) `do … end` to sequence bindings,
state changes or effects and produce a value. Its last expression supplies the
result. A function with a non-unit result can also supply it with a final expression.

Write array types as `Array[T,n]` or `Array[T,m,n]`, with the element type
first. `Array[T]` has rank zero. Dimensions can refer to Nat shape parameters.

An explicit `effects {}` promises termination, source-level runtime safety,
and no escaping requests. `div` allows divergence, and `trap` allows a checked
source fault. An open row can require `where r: !div` to accept effectful
callbacks that are proved to terminate. For example, excluding `trap` when
returning `x+1` for an `I64` input requires a bound such as
`requires x<9223372036854775807`. [Effect rows](docs/effect-rows.md)

`prove` groups repeated checks at each source location and counts all
obligations. `--verbose` expands checks, rules and dependencies. `--debug`
also shows internal identifiers, normalized expressions, derivations and
distinct SMT queries. Debug output and diagnostics can contain input data.
See [proof diagnostics](docs/function-proofs.md#diagnostic-results) for
result codes and JSON output.

By default, verification covers the whole program. Add
`--reachable-only` to `run`, `build`, `prove` or `replay` to require the
proof obligations of the selected entry and its transitive callees.
The entry defaults to `main`. Admission still checks the whole program.
The verifier can inspect other functions and theorems to establish facts.
Native compilation omits unreachable functions in this mode. Replay a
scoped report with the same scope, entry and arguments.

`lc --help` exits with status 0. Usage errors such as unknown options and
malformed `--steps` or `--elements` values return 64.
Unresolved proofs return 1. A runtime failure returns 2.
`replay` checks the source fingerprint and rule version and reruns the trusted
proof backend. It is not independent certificate checking.

`--steps N` and `--elements N` set execution budgets. The element budget counts
cumulative logical array allocation, including snapshots; it is not a bound on
all host memory. Step budgets measure work in the selected backend and need not
expire at the same point across backends. Native and interpreted results are
compared under sufficient resources. A step limit failure reports the
limit and source location in both backends. Allocation failure is always explicit.

Optional [SMT certificate bundles](docs/smt-certificates.md) use cvc5 Alethe
proofs and Carcara. `prove FILE --certificates DIRECTORY` exports and checks
the captured unsat queries. `replay FILE --certificates DIRECTORY` regenerates
those queries and rechecks their proofs. `L_CARCARA` selects the checker.
Certificate replay uses the checked queries and does not start cvc5.
The bundle status applies to its SMT queries; L rules and source translation
remain trusted, and the ordinary report keeps `certificate_checked: false`.

The native executable currently has a parameterless entry function and prints
its result. `--arg` constructs and checks a temporary entry adapter before
interpretation or compilation. `--runtime HEADER` and `--rules FILE` override
the runtime header and Souffle rules.

## Implemented scope

| Area | Current implementation |
|---|---|
| Source | ASCII names, byte spans, UTF-8 strings, source modules/imports/signatures, generic records and fields, vector/product literals, generic sums, Result and exhaustive matching, generic functions, quantifiers, contracts/calc, block expressions, local variables, loops, branches, and existential unpacking |
| Core and admission | Abstract checked/admitted program types, unique binding IDs, typed source structure, shared normalized values/computations, shape IDs, mandatory guards, call preconditions, and split-boundary obligations |
| Interpreter | Trampolined evaluation and calls, exact integers, checked I64, value arrays, closures over immutable values, local mutation, failures, and execution budgets |
| Arrays | General value elements, scalar lifting, fixed-rank cell/frame lifting with explicit cell ranks, tabulate, value update/scatter, eager select, map, folds/scanl, right-fold sum/sums, stable selection, grade, gather, sorting, slices, concat, reshape, shape/rankOf, transpose, and static axis permutations |
| Verification | Deterministic array laws, explicit contract/domain goals, established callee contracts, scalar linear arithmetic through cvc5, loop initialization/preservation/exit and decreasing measures, straight-line split/fill framing, calc-step checking, JSON records, and replay |
| Relations | Node/binder tables, state versions, closure targets and captures, actual/formal flow, function-relative read/write summaries, lexical regions, unknown effects, and array properties; see [analysis schema](docs/analysis.md) |
| SCI and regions | Implicit block regions, explicit regions, scoped stores, promotion of values assigned outward, ordered cleanup, scoped buffers with append/reserve/snapshot, initialized-prefix views, nested split borrows and checked split/index bounds, parent suspension, disjoint child permissions, fill, and conservative escape/capture rejection |
| Effects subset | Reader/Fail and declared multi-operation families, explicit instances and polymorphic arrow effect rows, typed requests/responses, fresh runtime identities, affine non-tail/abortive clauses, cross-call forwarding and cleanup, nested instances, return clauses, and abortive result transformation |
| External operations | Explicit `effects {files,div,trap}`, regular-file byte reads/writes, recoverable Result operations, checked paths and byte ranges, and file close on failure |
| Native backend | Explicit C statement AST, left-to-right temporaries, checked fixed-rank arrays, shape metadata and bounds, strings, products, records, generic sums, Result, immutable closures and dynamic calls, explicit control machine, array loops, regions/borrows, fixed handlers, caller result arenas, and cleanup |

Standard sum and effect declarations live in [prelude.l](stdlib/prelude.l),
parsed by the ordinary frontend. Effects support explicit instances and
declared row parameters. Callback types use [row unification](docs/effect-rows.md#unifying-callback-rows).
Scoped instance identities and label multiplicities must match. A closed
interface may widen static `div` and `trap` permissions. Unannotated immutable lambdas and their
direct aliases can instantiate an inferred outer row per use. [Affine functions](docs/affine-values.md) support single use, generic
`Copy` bounds and read-only `borrow T` arguments. A resumable operation
binds its continuation last,
as in `get(k)` or `put(x,k)`. Use `k(value)` once or transfer the
continuation by value to a scoped store. [Stackless tasks](docs/async.md)
use these operations in [the standard library](stdlib/async.l).
See [effect rows](docs/effect-rows.md) for non-tail
resumption, row-polymorphic callbacks and the limits of tail-call elimination.
[affine_effects.l](examples/affine_effects.l) shows these features in use.
[Handler contracts](docs/handler-contracts.md) specify per-instance state
transitions, invariants and answers. [Store](examples/protocol_state.l)
proves that a read following a write returns the value written.

`Integer` is executable in the interpreter. The native backend rejects it.
Multidimensional and rank-zero arrays execute in both backends, including empty
dimensions. Native return values carry owned copies of their shape metadata.
The [rank operator](docs/rank.md) supports unary and multiple cell ranks,
equal frames, empty-frame replication, and uniform value/array results.
`Ranked[callback_type,ranks]` values can be saved, passed, returned, and applied
with different frame ranks. Native calls use an explicit control machine;
the interpreter uses its trampoline.
The current native runtime targets Linux/POSIX. Native builds enforce an 8 KiB
compiler frame limit and a startup stack-limit check. The 2 MiB stack envelope
includes a platform/runtime reserve. Deep value
copies check a 32-level nesting bound. See [closures](docs/closures.md) for
capture lifetime, dynamic shape checks, and the native resource policy.

The [compiler architecture](docs/language-implementation.md) uses a shared
[CBPV core](docs/cbpv.md) for the interpreter, C backend and
[hybrid VC generator](docs/vcgen.md). It gives [derived array operations](docs/derived-arrays.md)
a common definition across execution and domain checking.
The verifier composes WP for total computations and WLP for partial ones.
It shares compatible branch exits and checks direct recursive descent on
Nat arguments in declaration order. The compiler rejects unsupported source
constructs, including escaping resource captures, dynamic cell ranks and
quantified rank binders. Handler contracts support scalar protocol state,
invariants and answer predicates. General higher-order resource contracts,
trace and liveness specifications remain outside the verifier's scope.
Unresolved proof goals stay unproved.

[Borrowed state contracts](docs/borrowed-contracts.md) specify buffer and slice
entry snapshots with `old(...)`, check calls against current resource states,
and propagate established normal postconditions while preserving disjoint
intervals and untouched buffers. Runtime guards remain enabled.

The relational facts currently support inspection and analysis. They do not
remove runtime checks. The verifier independently applies the small trusted
array rules.

[Native array storage](docs/native-memory.md) uses packed scalar lanes and
one arena owner per allocation. Eligible updates reuse private vectors,
including paths through nested vectors. The compiler keeps logical element
charges and runtime checks. Run `bash benchmarks/memory/run.sh` to compare
peak memory, allocation requests and bulk copies on Linux.

[Pointwise proofs](docs/pointwise-proofs.md) check bounded quantifiers and array
equalities by shape and valid coordinates. They support explicit lambda maps,
scalar arithmetic, and borrowed slice postconditions while retaining source
domain and intermediate overflow obligations.

[Finite mathematical models](docs/math-models.md) provide sequences, sets,
partial maps and multisets as verified L source. The [example](examples/math_models.l)
imports all four modules and checks their public contracts.

The [proof rules](docs/vcgen.md#proof-rules) govern admission and replay.
[Proof search](docs/inductive-proofs.md#induction-from-definitions) can
derive induction schemes and strengthen a recursive invariant.
[Library observation contracts](docs/library-observers.md) let checked
conditional, looping and recursive functions supply rewrite laws.

[Conditional rewriting](docs/rewriting.md) uses proved `rewrite theorem`
declarations before residual arithmetic. The verifier checks premises in
the current context, propagates integer bounds and limits cvc5 to QF_LIA.
The [worked example](examples/conditional_rewrite.l) shows how to trace
a solver request to the premise that required it.

[Structured proofs](docs/structured-proofs.md) add checked `assume`, `have`, and
`show` commands to theorem declarations. `calc` and local claims can apply
established user theorems with explicit or inferred arguments. Modules export
theorems with `export theorem`; unresolved and cyclic claims remain unproved.

[Generic theorems](docs/generic-theorems.md) add type binders to those interfaces.
Explicit and inferred applications retain types and dimensions across modules
and function-body claims. The example runs in both backends and returns `(3,2,0)`.

[Vector reversal proofs](docs/reversal.md) preserve symbolic lengths, prove
double reversal and valid-index equations, and connect reversed prefixes with
original suffixes. Source domains and runtime allocation checks remain enabled.

[Inductive proofs](docs/inductive-proofs.md) add checked Nat base/successor
branches, Boolean cases, and explicit existential witnesses. Each branch
retains its local assumptions and expression-domain obligations. Use
`induct n by auto` to let L prove both branches. The same command accepts
one vector or a group of vectors, as in
[`induct (left,right) by auto`](examples/synchronized_induction.l).

[Function proof claims](docs/function-proofs.md) use `have P by lemma(args)` or
`have P proof ... end` to establish facts at a source location. Nested blocks
support scoped assumptions, cases, witnesses, and independent Nat induction.
They are erased from execution and must pass static admission in both normal
and development modes.

[Bounded existential assumptions](docs/existential-proofs.md) supply scoped
logical witnesses. They can establish nonempty arrays, weaker existential
claims, and contradictions with universal premises. Call admission retains
the source expression-domain checks.

[Vector-family induction](docs/array-induction.md) checks empty and append
branches while generalizing a vector and its length. It supports exact sum
bounds in theorem proofs and local proof blocks. `induct (left,right)`
generalizes vectors of proved-equal lengths together and can derive sum
ordering from a pointwise relation.

[Borrowed arrows](docs/borrowed-arrows.md) allow ordinary function values to accept
exclusive buffer/slice parameters, with shared alias, handler and state checks.

[Buffer reuse](docs/buffer-reuse.md) uses `bufferTruncate(b,n)` to keep an
initialized prefix and reuse its remaining capacity. It preserves snapshots
and checks SCI permissions and runtime boundaries.

[Ordered fold proofs](docs/ordered-folds.md) retain left/right direction,
scan prefixes, and every callback domain. Explicit loops can use fold-prefix
invariants; I64 proofs retain intermediate overflow obligations.
The seven standard scalar/prefix reductions share an [ordered fold definition](docs/derived-reductions.md)
across both execution backends and intermediate-domain checking, with checked
source definition theorems in the standard library.

[Structured folds](docs/structured-folds.md) check recursive shapes at each
executed callback and support record summary proofs by vector induction.
Native scans check every returned accumulator before publication.

[Callback folds](docs/callback-folds.md) use pure behavior contracts for finite
left/right folds and scans. Stored closures retain original source domains,
and imported contracts retain their established application obligations.

[Callback tabulation](docs/callback-tabulation.md) uses complete bounded
coordinate contracts for stored and parameter callbacks, including structured
and nested-array results.

[Callback rank](docs/callback-rank.md) uses bounded cell behavior contracts for
function parameters and stored ranked values, with complete frame and cell domains.

[Sorted-vector proofs](docs/ordering.md) connect `sorted(input)` to the explicit
bounded pairwise order, preserve order through stable selection, and retain
the index and source-state premises.

[Rank proofs](docs/rank.md) express scalar and numeric/Boolean array callback results over their
frames, support multiple arguments and empty-frame replication, and check every
callback domain. The row-totals example proves each
result equals the corresponding exact Integer row sum.
Array results retain their cell axes and per-frame result-shape obligations;
empty result cells still execute their callbacks.

[Axis permutation proofs](docs/axis-permutations.md) check output coordinates,
composition, inverses, and transpose order while retaining source domains.
[Reshape proofs](docs/reshape-proofs.md) map coordinates to row-major vector
positions and check element counts, per-axis bounds, and eager input domains.

[Physical allocation fault tests](docs/allocation-failures.md) fail every
allocation on selected native execution paths and check memory and file cleanup,
including error construction after a failed file close.

[Pure callback contracts](docs/callback-contracts.md) connect bounded behavior
premises with callback applications, concrete lambdas, returned closures, and
module interfaces while retaining original source domains.

[Structured tabulation proofs](docs/structured-tabulation.md) check record and
product fields, Result/sum payloads, nested arrays, complete callback domains,
and recursive element shapes.

[Value-array equality proofs](docs/value-array-proofs.md) extend shape-first
array extensionality to records, products, Result/sum values, and nested arrays.

[Structured rank proofs](docs/structured-rank.md) check record/product and
Result/sum results, structured input cells, replicated values, and array-valued
fields while retaining cell/frame and source-domain obligations.

[Finite extrema](docs/extrema.md) provide nonempty vector bounds and attained
values. The balance example proves the necessary and sufficient opening
condition for every prefix, including the initial state.

[Entry feasibility audits](docs/entry-audit.md) detect contradictory scalar
preconditions and report `undetermined` for unsupported constraints. Run
`lc audit file.l` to inspect entries independently of body proof admission.

[Effect instance parameters](docs/effect-instances.md) let named functions
request a caller's Reader or Fail instance. Calls pass explicit instance names,
and failures unwind temporary storage to the matching handler. See
[effect_instances.l](examples/effect_instances.l).

[Buffer views](docs/buffer-views.md) lend exclusive access to initialized
elements and permit nested split borrows. The parent stays suspended until its
child permissions return. [buffer_views.l](examples/buffer_views.l) shows fills
and relative writes over disjoint descendants.

[Buffer state verification](docs/buffer-contracts.md) tracks append success and
rejection, reserve, snapshots, nested-view writes, and loop invariants. The
[buffer contract example](examples/buffer_contracts.l) proves an exact copy and
a concrete sequence of disjoint writes.

[Borrowed parameters](docs/borrowed-parameters.md) let named helpers receive
exclusive slices and buffers. Calls require disjoint resource footprints and
check Reader captures. Buffer growth in a callee retains the caller's owner
arena. See [borrowed_parameters.l](examples/borrowed_parameters.l).

See [array operations](docs/array-operations.md) for tabulation order, coordinate
types, value-update checks, and eager selection. Literal scalar callbacks
support fixed-rank proof domains. The
[tabulation proof example](examples/tabulation_proofs.l) checks matrix element
equations, rank-zero values, and an imported exact Integer matrix theorem.
Native tabulation accepts pure function values.
[Coordinate scatter](docs/scatter.md) accepts fixed-rank arrays
of unit, Nat, or product coordinates and preserves the target shape.

[Source modules](docs/modules.md) use relative imports and explicit aliases.
Named signatures combine abstract types, functions, effects and theorems.
The [counter example](examples/modules/counter_main.l) uses a sealed module
through proved contracts and a public theorem. Private record invariants
stay in the implementation. [Separate compilation](docs/separate-modules.md)
also supports logical imports, nested modules and verification from
interfaces alone. Link verified native objects to discharge assumptions.

[Named records](docs/records.md) support dimension parameters, nested values,
field contracts, and concrete module exports. Shape witnesses pass through
record and product fields. [records.l](examples/records.l) shows checked record
copying across a region exit.

[Generic records](docs/generic-records.md) add type parameters before dimensions,
retain unused argument identity, and support concrete module exports. The
[generic record example](examples/generic_records.l) combines them with Option
and checked region return.

[Generic functions](docs/generic-functions.md) bind rigid type parameters,
infer each call from its result context and arguments, and share an erased
implementation with instantiated shape guards. The
[generic function example](examples/generic_functions.l) combines type and
dimension parameters with records and Option values.
[Implicit modules](docs/implicit-evidence.md) supply methods and effect
instances for declared constraints.

[Generic sums](docs/sums.md) support nominal type applications, nullary and
payload constructors, exhaustive matches, module exports, and active-payload
shape checks. [sums.l](examples/sums.l) shows nested Option and Status values.

[Value arrays](docs/value-arrays.md) use `Array[T,d0,...]` for records, sums,
products, closures, and nested arrays. Element shapes remain checked, including
at higher-order calls. [value_arrays.l](examples/value_arrays.l) shows structured
tabulation and mapping across a region exit.

Calls using `effects {files,div,trap}` receive the lexical `FileSystem` instance,
falling back to the host. A [file handler](docs/custom-effects.md#default-host-instance)
can supply it across module boundaries. `perform files.read(path)` returns
`Bytes`, an immutable Nat vector whose values are in 0..255. Reads accept a
seekable regular file using the size observed after opening. Concurrent external
changes remain an environment condition. `perform files.write(path,bytes)`
validates every byte before opening or truncating the file. A write can leave
partial external output if I/O fails. These two operations terminate execution
with `IoError` on I/O failure. `files.tryRead(path)` instead returns
`Result[Bytes,String]`; `files.tryWrite(path,bytes)` returns `Result[(),String]`.
Their I/O failure result is `Err("IoError")`, including an error during close.
The file is closed before either Result is constructed. Domain errors and
resource exhaustion retain their execution failure paths. Result construction
can exhaust resources after a write has taken effect. Successful Result
construction charges one element; an error also charges seven for its string.
Files opened by a primitive are closed on normal and failure exits. Allocation
and close implementations are trusted runtime dependencies. See
[recoverable_copy.l](examples/recoverable_copy.l) for matching both outcomes.

## Examples and tests

[CSV parsing and normalization](docs/csv.md) provides a byte-oriented parser,
opaque field/row tables, canonical encoding, and a file converter with explicit
syntax, capacity, and I/O errors.

[Stable selection](docs/stable-selection.md) verifies a buffer loop and an
array implementation against the same exact subsequence specification.

[User-defined effects](docs/custom-effects.md) support typed request/response
operations with mixed affine and abortive clauses and explicit instance
forwarding. [multi_effects.l](examples/multi_effects.l) runs three operations
through one instance with handler clauses in reverse declaration order.
Families can have zero or multiple type parameters. [generic_effects.l](examples/generic_effects.l)
shows request/response/error parameters inferred through an instance argument.

[Opaque record exports](docs/opaque-records.md) keep constructors, fields,
and representation equality behind public module functions.

[Opaque sum exports](docs/opaque-sums.md) keep constructors, matching, and
representation equality within their defining module. Client result printing
hides the active constructor and payload.

[Module refinement](docs/module-refinement.md) checks distinct public and
implementation contracts, including normal and exceptional borrowed states.

[Parent vector proofs](docs/parent-vectors.md) verify jump composition,
renumbering, strict depth descent, and the root contract of a forest traversal.

[Guarded induction](docs/guarded-induction.md) proves Nat-indexed properties
under local premises, including exact Integer bounds for fixed-array prefixes.

[Content loop proofs](docs/content-loops.md) verify exact buffer contents for
`iota` construction and prefix copying, including borrowed scalar slices.

[Match proofs](docs/match-proofs.md) split Result and nominal sum cases,
preserve branch-local resource state, and check active payload domains and
call preconditions. The same paths support normal and Fail contracts.

[Operation contracts](docs/failure-contracts.md) specify request preconditions and
response guarantees. The function clause `on instance.operation(payload) ensures P`
describes outgoing requests, including payload and borrowed state on abortive exits.
[Example](examples/failure_contracts.l)

The executable examples cover positive sums, sorted selection, prefix balances,
local-state loops, parent-vector jumps, split mutation, fixed effect handlers,
row totals, Result matching, decimal digit parsing, and binary file copying.
See the [worked examples](docs/language-examples.md) for source and proof walkthroughs.

[Controlled comparisons](benchmarks/README.md) measure stable selection and
forest roots under equal target contracts, with proof/replay, execution,
allocation-budget, and native memory data.

Tests exercise source parsing through execution/proof, wrong contracts,
undefined specification expressions, borrowed permissions, empty dimensions,
I64 extremes, deterministic structured array cases, deep recursion, proof replay,
Souffle, matrix layout models, and interpreter/native agreement. Sanitizer checks
cover native coordinate bounds, shape mismatch, checked prefix sums, result
metadata lifetime, and failure cleanup. Passing these tests does not establish a mechanically proved
compiler or universal memory-safety theorem.
