# L

L is an experimental array language for deductive verification. The repository
contains an OCaml compiler prototype, a checked interpreter, a C11 backend, and
design documents in [docs/](docs/language-design.md).

Memory safety is a mandatory execution condition. The prototype retains bounds,
shape, arithmetic, and allocation checks. Source code cannot turn an unproved
contract into permission to remove those checks. The frontend, verifier, code
generator, primitive implementations, and runtime are trusted components.

See [Build and test](#build-and-test) for setup and [Use the compiler](#use-the-compiler)
for commands and examples.

## Language features

- [Arrays, shape and rank](#arrays-shape-and-rank)
- [Mutable value semantics and borrowing](#mutable-value-semantics-and-borrowing)
- [Generic and affine functions](#generic-and-affine-functions)
- [Algebraic effects and affine effect handlers](#algebraic-effects-and-affine-effect-handlers)
- [Modules and modular implicits](#modules-and-modular-implicits)
- [Contracts and proofs](#contracts-and-proofs)

### Arrays, shape and rank

Write array types as `Array[T,n]` or `Array[T,m,n]`, with the element type
first. `Array[T]` has rank zero. Dimensions can refer to Nat shape parameters.

For a matrix `a` of type `Array[Integer,m,n]`, [`rank(sum,1)(a)`](examples/row_totals.l)
applies `sum` to each row and produces a vector of length `m`.

The [rank operator](docs/rank.md) applies a pure function to cells of fixed
rank. Nonempty frames must match. An argument with an empty frame supplies
the same cell at each position. Results must have a uniform shape.
You can store, pass and return `Ranked[callback_type,ranks]` values and apply
them to different frame ranks. The compiler rejects dynamic cell ranks and
quantified rank binders.

[Value arrays](docs/value-arrays.md) use `Array[T,d0,...]` for records, sums,
products, closures, and nested arrays. Element shapes remain checked, including
at higher-order calls. [value_arrays.l](examples/value_arrays.l) shows structured
tabulation and mapping across a region exit.

Use vector and product literals, `tabulate`, scalar lifting, `map`, eager `select`, folds,
`scanl` and right-fold reductions such as `sum` and `sums`. Other operations
include stable selection, grade, gather, sorting, slicing, `concat`, `reshape`,
`shape`, `rankOf`, transpose and static axis permutations.

See [array operations](docs/array-operations.md) for tabulation order, coordinate
types, value-update checks, and eager selection. Literal scalar callbacks
support fixed-rank proof domains. The
[tabulation proof example](examples/tabulation_proofs.l) checks matrix element
equations, rank-zero values, and an imported exact Integer matrix theorem.
Native tabulation accepts pure function values.
[Coordinate scatter](docs/scatter.md) accepts fixed-rank arrays
of unit, Nat, or product coordinates and preserves the target shape.

### Mutable value semantics and borrowing

After `var b=a` copies an array value, `b:=update(b,0,42)` changes only `b`.
The [split example](examples/split_mut.l) saves a copy before it modifies
one slice and checks that the copy still has its original contents.

Blocks and loop iterations create implicit [lexical regions](docs/regions.md).
Use `region` to set an explicit lifetime. Before cleanup, the runtime
promotes values assigned to outer variables to the enclosing region.
The compiler rejects captures that let scoped resources escape.

Use `borrow mutView(a) as view do ... end` to borrow a complete mutable scalar
vector, a buffer's initialized prefix, or an existing slice. Read an element
with `view[i]` and write it with `view[i]:=value`. The parent stays suspended
until the view scope ends. The [mutable-view example](examples/mutable_view.l)
passes the view to a helper and preserves an earlier array snapshot.

L uses Syntactic Control of Interference (SCI) to check mutable borrows.
`splitMut` checks the split point and lends exclusive access to two disjoint
slices. The parent stays suspended until both borrows end. Index checks
still apply.

[Borrowed parameters](docs/borrowed-parameters.md) let named helpers receive
exclusive slices and buffers. Calls require disjoint resource footprints and
check Reader captures. Buffer growth in a callee retains the caller's owner
arena. See [borrowed_parameters.l](examples/borrowed_parameters.l).

[Borrowed arrows](docs/borrowed-arrows.md) allow ordinary function values to accept
exclusive buffer/slice parameters, with shared alias, handler and state checks.

[Buffers](docs/buffers.md) support append, reserve and snapshot operations.
[Buffer views](docs/buffer-views.md) lend access to the initialized prefix.
[buffer_views.l](examples/buffer_views.l) shows nested splits, fills and
relative writes to disjoint slices.

[Buffer reuse](docs/buffer-reuse.md) uses `bufferTruncate(b,n)` to keep an
initialized prefix and reuse its remaining capacity. It preserves snapshots
and checks SCI permissions and runtime boundaries.

### Generic and affine functions

L uses ASCII names and UTF-8 strings. Use local variables, branches, loops
and existential unpacking in function bodies.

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

An [affine function](docs/affine-values.md#single-use) of type
`affine fn(A)->B` can be called at most once or left unused. Passing it
by value transfers the right to call it. A [`Copy` bound](docs/affine-values.md)
permits duplication. A `borrow T` argument gives read-only access.

[Generic functions](docs/generic-functions.md) bind rigid type parameters,
infer each call from its result context and arguments, and share an erased
implementation with instantiated shape guards. The
[generic function example](examples/generic_functions.l) combines type and
dimension parameters with records and Option values.

### Algebraic effects and affine effect handlers

The [prelude](stdlib/prelude.l) defines standard sums and effects such as
`Reader` and `Fail`. You can declare [effect families](docs/custom-effects.md)
with multiple typed operations. Each fresh instance has its own identity.
Handlers can nest and forward requests across calls.

A resumable clause binds its continuation last and can resume it at most once.
In [`ask(k)=>k(5)+1`](examples/affine_effects.l), the handler supplies `5` to
the suspended computation, then adds `1` to its result. A clause can also
transfer the continuation to a scoped store, as in the [stackless task](docs/async.md)
[library](stdlib/async.l). Return clauses handle normal results. Abortive
clauses can produce a different result without resuming the computation.

[Effect instance parameters](docs/effect-instances.md) let named functions
request a caller's Reader or Fail instance. Calls pass explicit instance names,
and failures unwind temporary storage to the matching handler. See
[effect_instances.l](examples/effect_instances.l).

An explicit `effects {}` promises termination, source-level runtime safety,
and no escaping requests. `div` allows divergence, and `trap` allows a checked
source fault. An open row can require `where r: !div` to accept effectful
callbacks that are proved to terminate. For example, excluding `trap` when
returning `x+1` for an `I64` input requires a bound such as
`requires x<9223372036854775807`. [Effect rows](docs/effect-rows.md)

Polymorphic effect rows let a higher-order function carry its callbacks'
effects. During [row unification](docs/effect-rows.md#unifying-callback-rows),
scoped instance identities and label counts must match. A closed interface
can widen static `div` and `trap` permissions. An unannotated immutable lambda
and its direct aliases can instantiate an inferred outer row at each use.

#### File operations

Calls using `effects {files,div,trap}` receive the lexical `FileSystem` instance,
falling back to the host. The runtime checks file paths. A [file handler](docs/custom-effects.md#default-host-instance)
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

### Modules and modular implicits

[Source modules](docs/modules.md) use relative imports and explicit aliases.
Named signatures combine abstract types, functions, effects and theorems.
The [counter example](examples/modules/counter_main.l) uses a sealed module
through proved contracts and a public theorem. Private record invariants
stay in the implementation. [Separate compilation](docs/separate-modules.md)
also supports logical imports, nested modules and verification from
interfaces alone. Link verified native objects to discharge assumptions.

A generic function can require `T:Add` to use `+` on values of type `T`.
At each call the compiler selects a matching [implicit module](docs/implicit-evidence.md)
from lexical scope. It rejects missing or ambiguous implementations.
Implicit modules can supply methods and effect instances.

#### Records, products and sums

[Named records](docs/records.md) support dimension parameters, nested values,
field contracts, and concrete module exports. Shape witnesses pass through
record and product fields. [records.l](examples/records.l) shows checked record
copying across a region exit.

[Generic records](docs/generic-records.md) add type parameters before dimensions,
retain unused argument identity, and support concrete module exports. The
[generic record example](examples/generic_records.l) combines them with Option
and checked region return.

[Generic sums](docs/sums.md) support nominal type applications, nullary and
payload constructors, exhaustive matches, module exports, and active-payload
shape checks. [sums.l](examples/sums.l) shows nested Option and Status values.

### Contracts and proofs

Use quantifiers, preconditions and postconditions to specify behavior.
For example, [stable selection](docs/stable-selection.md) proves that a
buffer loop and an array expression select exactly the matching elements
in input order. The verifier checks expression domains and call preconditions
and uses established callee contracts. For loops it checks initialization,
invariant preservation, exit conditions and decreasing measures.

[Structured proofs](docs/structured-proofs.md) add checked `assume`, `have`, and
`show` commands to theorem declarations. `calc` and local claims can apply
established user theorems with explicit or inferred arguments. Modules export
theorems with `export theorem`; unresolved and cyclic claims remain unproved.

[Generic theorems](docs/generic-theorems.md) add type binders to those interfaces.
Explicit and inferred applications retain types and dimensions across modules
and function-body claims. The example runs in both backends and returns `(3,2,0)`.

[Function proof claims](docs/function-proofs.md) use `have P by lemma(args)` or
`have P proof ... end` to establish facts at a source location. Nested blocks
support scoped assumptions, cases, witnesses, and independent Nat induction.
They are erased from execution and must pass static admission in both normal
and development modes.

[Bounded existential assumptions](docs/existential-proofs.md) supply scoped
logical witnesses. They can establish nonempty arrays, weaker existential
claims, and contradictions with universal premises. Call admission retains
the source expression-domain checks.

[Inductive proofs](docs/inductive-proofs.md) add checked Nat base/successor
branches, Boolean cases, and explicit existential witnesses. Each branch
retains its local assumptions and expression-domain obligations. Use
`induct n by auto` to let L prove both branches. The same command accepts
one vector or a group of vectors, as in
[`induct (left,right) by auto`](examples/synchronized_induction.l).

[Vector-family induction](docs/array-induction.md) checks empty and append
branches while generalizing a vector and its length. It supports exact sum
bounds in theorem proofs and local proof blocks. `induct (left,right)`
generalizes vectors of proved-equal lengths together and can derive sum
ordering from a pointwise relation.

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

[Finite mathematical models](docs/math-models.md) provide sequences, sets,
partial maps and multisets as verified L source. The [example](examples/math_models.l)
imports all four modules and checks their public contracts.

[Finite extrema](docs/extrema.md) provide nonempty vector bounds and attained
values. The balance example proves the necessary and sufficient opening
condition for every prefix, including the initial state.

#### State and effect contracts

[Borrowed state contracts](docs/borrowed-contracts.md) specify buffer and slice
entry snapshots with `old(...)`, check calls against current resource states,
and propagate established normal postconditions while preserving disjoint
intervals and untouched buffers. Runtime guards remain enabled.

[Buffer state verification](docs/buffer-contracts.md) tracks append success and
rejection, reserve, snapshots, nested-view writes, and loop invariants. The
[buffer contract example](examples/buffer_contracts.l) proves an exact copy and
a concrete sequence of disjoint writes.

[Handler contracts](docs/handler-contracts.md) specify per-instance state
transitions, invariants and answers. [Store](examples/protocol_state.l)
proves that a read following a write returns the value written.
General higher-order resource contracts, traces and liveness specifications
remain outside the verifier's scope.

#### Array and callback proofs

[Pointwise proofs](docs/pointwise-proofs.md) check bounded quantifiers and array
equalities by shape and valid coordinates. They support explicit lambda maps,
scalar arithmetic, and borrowed slice postconditions while retaining source
domain and intermediate overflow obligations.

[Value-array equality proofs](docs/value-array-proofs.md) extend shape-first
array extensionality to records, products, Result/sum values, and nested arrays.

[Vector reversal proofs](docs/reversal.md) preserve symbolic lengths, prove
double reversal and valid-index equations, and connect reversed prefixes with
original suffixes. Source domains and runtime allocation checks remain enabled.

[Sorted-vector proofs](docs/ordering.md) connect `sorted(input)` to the explicit
bounded pairwise order, preserve order through stable selection, and retain
the index and source-state premises.

[Axis permutation proofs](docs/axis-permutations.md) check output coordinates,
composition, inverses, and transpose order while retaining source domains.
[Reshape proofs](docs/reshape-proofs.md) map coordinates to row-major vector
positions and check element counts, per-axis bounds, and eager input domains.

[Pure callback contracts](docs/callback-contracts.md) connect bounded behavior
premises with callback applications, concrete lambdas, returned closures, and
module interfaces while retaining original source domains.

[Structured tabulation proofs](docs/structured-tabulation.md) check record and
product fields, Result/sum payloads, nested arrays, complete callback domains,
and recursive element shapes.

[Callback tabulation](docs/callback-tabulation.md) uses complete bounded
coordinate contracts for stored and parameter callbacks, including structured
and nested-array results.

[Rank proofs](docs/rank.md) express scalar and numeric/Boolean array callback results over their
frames, support multiple arguments and empty-frame replication, and check every
callback domain. The row-totals example proves each
result equals the corresponding exact Integer row sum.
Array results retain their cell axes and per-frame result-shape obligations;
empty result cells still execute their callbacks.

[Structured rank proofs](docs/structured-rank.md) check record/product and
Result/sum results, structured input cells, replicated values, and array-valued
fields while retaining cell/frame and source-domain obligations.

[Callback rank](docs/callback-rank.md) uses bounded cell behavior contracts for
function parameters and stored ranked values, with complete frame and cell domains.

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

[Entry feasibility audits](docs/entry-audit.md) detect contradictory scalar
preconditions and report `undetermined` for unsupported constraints. Run
`lc audit file.l` to inspect entries independently of body proof admission.

## Compiler and runtime

The frontend records byte spans and assigns unique binding and shape IDs.
It separates checked programs from admitted programs. Admission checks
mandatory guards, call preconditions and split boundaries.

The [compiler architecture](docs/language-implementation.md) uses a shared
[CBPV core](docs/cbpv.md) for the interpreter, C backend and
[hybrid VC generator](docs/vcgen.md). It gives [derived array operations](docs/derived-arrays.md)
a common definition across execution and domain checking.
The verifier composes WP for total computations and WLP for partial ones.
It shares compatible branch exits and checks direct recursive descent on
Nat arguments in declaration order.

[Relational analysis](docs/analysis.md) tracks bindings, state versions,
closure targets and captures, argument flow, reads and writes, regions,
unknown effects and array properties. The verifier checks array laws
independently. Runtime checks remain enabled.

The interpreter uses a trampoline and supports exact `Integer` arithmetic.
The native backend rejects `Integer`. Both backends support checked `I64`,
multidimensional and rank-zero arrays, including empty dimensions.

The C11 backend generates explicit statements and evaluates arguments
left to right. It uses a control machine for calls and handlers, including
dynamic calls through immutable closures. Native results use caller-owned
arenas and carry their own shape metadata.

The current native runtime targets Linux/POSIX. Native builds enforce an 8 KiB
compiler frame limit and a startup stack-limit check. The 2 MiB stack envelope
includes a platform/runtime reserve. Deep value
copies check a 32-level nesting bound. See [closures](docs/closures.md) for
capture lifetime, dynamic shape checks, and the native resource policy.

[Native array storage](docs/native-memory.md) uses packed scalar lanes and
one arena owner per allocation. Eligible updates reuse private vectors,
including paths through nested vectors. The compiler keeps logical element
charges and runtime checks. Run `bash benchmarks/memory/run.sh` to compare
peak memory, allocation requests and bulk copies on Linux.

[Physical allocation fault tests](docs/allocation-failures.md) fail every
allocation on selected native execution paths and check memory and file cleanup,
including error construction after a failed file close.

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
