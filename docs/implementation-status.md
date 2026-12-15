# Implementation status

Updated 2026-12-15. This file maps the implementation plan to working code and
remaining requirements. [README](../README.md) contains build and use commands.

## Working paths

| Plan area | Implemented and tested |
|---|---|
| Stage 0 | Source parser, module/import resolution and checked generic function interfaces, generic records with explicit type/dimension arguments, generic sums and exhaustive matching, unique binding IDs, abstract checked/admitted Core, shared CBPV computations and statement blocks, explicit interpreter steps, Bool/Nat/I64/Integer, general value arrays, empty arrays, and explicit runtime failures |
| Stage 1 | Stored rank-derived values with per-call frames and generic interfaces, general fixed-rank cell/frame lifting, tabulation, value updates/scatter, eager selection, map/folds/scanl/gather, fixed shapes, reshape and transpose, rank identity and cell-shape checks, update/frame and identity-tabulation laws, positive-sum and double-transpose proofs, loop/domain obligations, scalar cvc5, calc steps, and rejection of wrong contracts |
| Stage 2 | Finite node/binder and array tables, call/closure targets, actual/formal flow, function-relative resource substitution, read/write summaries, capture/region dependencies, mutable state versions, and parent-vector execution |
| Stage 3 | Lexical regions with value promotion and reverse cleanup, scoped scalar buffers with checked append/reserve, nested split borrow and named borrowed parameters, call interference checks, parent suspension, child fill, snapshots, conservative escape rejection, straight-line frame proof, and scoped Reader/Fail and custom multi-operation handlers with explicit instances and cross-call cleanup |
| Stage 4 | C11 statement AST and runtime, live value slots, fixed-rank and rank-zero arrays, owned shape metadata, caller-result/scratch separation, checked arithmetic/access/allocation, products, records and generic sums, Result/match with nested shape guards, immutable closures and dynamic calls, bounded recursion/copying, strings, terminal and recoverable byte-file operations, CSV parsing/file normalization, and native/interpreter differential cases |
| Stage 5 | Structured proof records with assumptions and instantiated goals, dependency reporting, source/rule version checks, replay by the trusted verifier, entry feasibility audits, and optional cvc5 Alethe/Carcara checking for captured residual SMT queries |

Execution admission is required by the interpreter and native build paths.
Development mode can defer contracts, termination and runtime-check proofs.
It retains safety guards. Call preconditions and static `splitMut` boundaries
must be established. The current code
does not use user axioms or unproved callee postconditions for admission.
Established function contracts can support caller proofs. A callee contract is
exported only after its generated obligations pass.

The current trusted proof rules cover a finite subset. A proof report means the
specified obligations passed those rules or the declared SMT backend. Replay
reruns that backend and checks the record. Optional [SMT certificate bundles](smt-certificates.md)
also check captured queries with Carcara and fixed trusted rewrite schemas.
The complete L report keeps `certificate_checked: false`.
The frontend, rule implementation, VC translation, solver in ordinary mode, primitive
implementations, code generator, allocator, cleanup machinery, and platform
remain trusted as applicable.

## Proof rules

The current version is `l-rules-72`. Regenerate older reports and SMT bundles.
The following checks apply to both execution modes.

- The [hybrid VC generator](vcgen.md) composes WP and WLP on normalized blocks.
  Branches share continuations through guarded definitions for scalars,
  compatible aggregates, arrays and buffer contents. Effectful bounded
  predicates use prefix evaluation or a finite iteration cut. Direct recursive
  calls in WP mode check lexicographic descent on scalar Nat parameters.
  Failed loop inductions still block dependent evidence. Total loops check
  the domain of their measure before the body and on normal back edges.
- [Block expressions](value-blocks.md) use the statement verifier inside
  computations. Local result exits preserve state, and logical blocks retain
  domain obligations for all evaluated bindings. Static split boundaries use
  the current state and path premises at the borrow.
- [Sequence, Set, Map and Multiset](math-models.md) are verified L modules.
  The [rewrite library](rewriting.md) now proves selection length, extrema
  translations, `iota` extension and summation, ancestor index bounds, step
  composition, renumbering and strict descent in L.
- `total fun` adds termination and runtime-check goals for the function and
  its transitive callees. Expression checks use the state at evaluation,
  including short-circuit paths and the selected arms of conditionals.
  For `I64` reductions the verifier checks right-fold intermediates on
  explicit vectors of up to 64 elements, including each prefix of `sums`.
  Larger or symbolic reductions can remain unproved.
- `Prove.Admission.check` issues an abstract execution token for the checked
  program. It joins call and erased-claim evidence by Core node ID. Each
  visited path must pass. Calls without a symbolic path need a direct proof
  from the lexical premises or a trivial domain.
- A call or erased claim that uses a loop context depends on initialization
  and preservation at all normal back edges, including nested inductions.
  [Loop frames](content-loops.md) keep untouched buffer fields.
- An internal L call uses its admitted preconditions. The interpreter host
  entry and native zero-argument entry check their own requirements. An L
  adapter that supplies CLI arguments must prove the target preconditions.
  Calls inside entry requirements have their own admission obligations.
- `Operator` defines the operator families for syntax, Core, and execution.
  Core resolves direct calls to program-local function IDs. The interpreter,
  native lowering, analysis, and proof engine use the same IDs.
- The proof input preserves Core types and dimension identities in
  `source_sorts`. [Indexing](array-operations.md#point-reads-and-gather) retains
  the access kind through domain generation. `Proof_symbol` distinguishes
  [array comparisons](pointwise-proofs.md#comparison-masks) from scalar tests.
  Auxiliary applications still use argument lists. Their arity and operand
  types depend on the translation and rewrite rules.
- [Conditional rewriting](rewriting.md) applies checked equalities and
  equivalences before residual arithmetic. The local arithmetic procedure
  collects affine terms and propagates integer bounds. The QF_LIA encoder
  filters assumptions by symbol dependency. Reports retain instantiated
  steps, premise proofs and the purpose of each arithmetic request.
- `Syntax.Induct` separates the subject list from the branch instructions.
  A future induction selector can supply candidate names to the same
  subject checks and branch construction used by `induct ... by auto`.
- Each proved obligation carries an `expression Proof_rule.t`. A checker
  can inspect `Local_fact` for the source and premise derivations and
  `Split` for the condition and both branch proofs. Replay still runs the
  trusted verifier. The report printer derives the status and rule name
  from the evidence. The scalar encoder builds
  `Smt_term` expressions before the printer writes SMT-LIB.
- [CBPV requests](cbpv.md) carry the scoped operation ordinal, request type,
  and resumption protocol. Both backends consume this descriptor.

The solver cache lasts for one verification. It uses exact query text and
excludes unknown results. Offline replay uses only the queries validated
by the certificate checker. The compiler still trusts source translation,
the frame analysis, VC generation, and the L proof rules.

## Affine effects and tail execution

Operation declarations contain request and result types only. Old `resume`
grade clauses are rejected. `!` has no continuation; other operations permit
zero or one resumption, including non-tail resumption with a distinct handler
answer type. `resume(value)` is the only resumption syntax and refers to the
lexically nearest operation clause. Named continuation binders and named
resumptions are rejected. An abortive clause masks outer continuations.
[Effect rows](effect-rows.md) track latent arrow effects, scoped
instance capture, row parameters, per-call instantiation, and inferred function
effects. Public module signatures constrain implementations, including when the
implementation omits its effect annotation.

The native control machine supports requests and resumptions across separately
compiled modules. Tail resumes discard clause activations. Tail-call result
checks are retained as compact paths through arrays and aggregates. Constructors
and concat can transfer their destination through calls. Tests exercise 100,000
direct, mutual, indirect, shape-dependent calls and tail resumptions under a
64 MiB native address-space limit, plus sanitizer and allocation-failure cleanup.
Borrow cleanup records transfer with tail calls. Live handler installations
retain their delimiters and captures until the handler exits.

This is an explicit-instance effect system with declared row parameters, not a
complete implementation of Koka's type inference or implicit effect-family
dispatch. Tail-call and constructor-call elimination cover recognized patterns;
the current implementation does not provide an unconditional language-wide
proper-tail-call-modulo-constructors guarantee. See [effect rows](effect-rows.md)
for execution and verification boundaries.

## Remaining implementation requirements

The wider plan is not complete. These items need further implementation:

- Extend the [normalized execution Core](cbpv.md) when new source constructs are
  added. Values, computations, operand sequencing, thunks, and short-circuit
  cases now execute in both backends for their accepted subsets. Structured
  statements retain checked source bindings. Affine non-tail resumptions and
  effect-row polymorphism now share this core. Escaping continuations and
  general resource-capturing closures remain unsupported.
- Generalize the source type system, higher-order
  behavioral contracts, and abstract type exports for the [module/interface system](modules.md).
  Source module linking, qualified exports, interface conformance, and opaque
  cross-module proof use now execute through the existing Core. Pure arrow-typed parameters and
  [immutable closures](closures.md) now execute in both backends.
  [Pure callback contracts](callback-contracts.md) now use ordinary scalar and
  bounded behavior premises to verify applications, concrete/stored lambdas,
  tabulation, and returned callbacks across module signatures. Source lambda
  domains, application congruence, entry snapshots, and established callee
  condition domains remain part of the proof. General higher-order termination
  and effectful behavior contracts remain open.
  [Callback folds](callback-folds.md) now use finite behavior premises for
  left/right folds and scans, retain stored closure source domains and recursive
  argument/result shapes, and export established fold domains across contracts.
  [Callback tabulation](callback-tabulation.md) now accepts stored and parameter
  callbacks with complete bounded coordinate contracts, recursive results,
  guarded field consequences, and targeted finite premise instances.
  [Named records](records.md) now support field access, dimension witnesses,
  value promotion, concrete exports, and field contracts.
  [Generic records](generic-records.md) now support type and dimension arguments,
  explicit argument identity, nested applications, and concrete module exports.
  [Generic functions](generic-functions.md) now use rigid definition checking,
  per-call inference, mixed type/dimension binders, shared erased execution,
  instantiated shape guards, and alpha-renamed module signatures.
  [Generic theorems](generic-theorems.md) now bind rigid types and dimensions,
  retain explicit and inferred type instances, and support imported theorem
  applications in function-body claims and nested proof blocks. Witnesses,
  source domains, and static shape obligations remain checked.
  [Effect instance parameters](effect-instances.md) now support explicit Reader
  and Fail arguments, finite instance rows, fresh runtime identities, module
  signature renaming, cross-call cleanup, and relational request substitution.
  [User-defined effect families](custom-effects.md) now support multiple typed
  operations, zero or multiple type parameters, mixed affine requests and
  abortive exits, generic forwarding, module exports, request-aware captures,
  and ordinary state/failure proof paths.
  [Behavioral module refinement](module-refinement.md) now checks weaker
  implementation preconditions, stronger normal/failure clauses, totality,
  effect-row subsets, and public contract isolation through ordinary Core calls.
  [Opaque record exports](opaque-records.md) now hide representation operations
  and public specification fields, permit private nested types, preserve generic
  dimension witnesses, and mask runtime result printing.
  [Opaque sum exports](opaque-sums.md) now hide constructors, matching, and
  representation equality; they preserve private payload types, generic
  applications, and masked output.
  [Named module signatures](modules.md) support separate declarations,
  inclusion, abstract types, type sharing, sealing, private record
  invariants, proved public theorems and incremental proof reuse.
  [Static modules](separate-modules.md) support nested structures, logical
  imports, proof-only models, conditional verification, independent objects
  and link-time discharge of interface assumptions.
  [Generic sums](sums.md) now support nominal type applications, constructors,
  exhaustive matches, active-payload shape guards, value promotion, and concrete exports.
  [Value arrays](value-arrays.md) now admit products, records, sums, closures,
  and nested arrays with recursive shape checks and destination-arena copies.
  [Value-array equality](value-array-proofs.md) now proves shape-first
  extensionality, record/product fields, active Result/sum payloads, nested
  arrays, record-map reconstruction and composition, and scalar observations
  of fields in array elements. General ADT induction remains open.
- Extend rank interfaces with quantified rank binders and dynamic cell ranks.
  [Stored derived values](rank.md) now use `Ranked[callback_type,ranks]`, support
  per-call frame ranks, generic type/dimension interfaces, aggregate storage,
  and returned immutable captures in both backends.
  Cell/frame lifting supports multiple arguments, equal or empty
  frames, value/array results, named pure callbacks, and empty-frame shape
  inference. The dedicated `rank(sum,1)` implementation has been removed.
  Literal rank callbacks now support scalar and numeric/Boolean array result equations over their
  frames and complete callback domains for multiple arguments. Equal frames,
  empty-frame replication, mixed cell ranks, and per-argument shapes retain
  their proof obligations. The row-totals example proves the
  per-row sum specification; I64 intermediates and cell shapes remain checked.
  Array results append their axes to the frame, with per-frame result-shape
  obligations. Empty result cells retain callback evaluation and failure domains.
  [Structured rank proofs](structured-rank.md) now cover record/product and
  Result/sum results, structured scalar replication, nested-array input cells,
  and arrays of structured result values. Each executed cell retains its
  source domains and recursive shapes. Unknown callbacks and unresolved
  aggregate representations remain conservative.
  [Callback rank proofs](callback-rank.md) now use bounded behavior premises
  for scalar and array cells, multiple arguments, structured replication,
  and stored ranked parameters. Complete source domains, fixed cell/frame
  shapes, recursive results, and capture dimensions remain checked.
  [Axis permutation rules](axis-permutations.md) now preserve output axes,
  normalize composition and inverses, and prove explicit coordinate equations.
  Transpose uses the reverse axis order; source domains and runtime allocations
  remain checked.
  [Reshape rules](reshape-proofs.md) now map output coordinates to row-major
  vector positions, check element-count domains, and retain per-axis bounds.
  Scalar coordinate congruence checks equivalent linear index expressions.
  Nested named calls receive the inverse expected shape for transpose and
  explicit axis permutations. General nonlinear shape arithmetic remains conservative.
  [Vector reversal](reversal.md) now preserves symbolic shapes and element
  types, proves inverse and valid-index equations, and combines with prefix,
  suffix, gather, structured-value, and rank-cell rules. Complete input domains
  remain checked and both backends retain their actual allocations.
  [Tabulation and value updates](array-operations.md) now execute with checked
  dimensions and initialized construction. Literal scalar tabulation callbacks
  now support fixed-rank element equations and complete bounded callback-domain
  proofs, including rank zero and every zero-axis placement.
  [Structured tabulation](structured-tabulation.md) now verifies products,
  records, Result/sum payloads, and nested arrays with complete callback domains
  and recursive field/payload shape obligations. Unresolved aggregate
  representations retain unproved obligations. [Coordinate scatter](scatter.md)
  now supports fixed-rank targets and collections, complete shape/bounds checks,
  duplicate rejection, and known-collection proof rules. The wider derived array library remains open.
- Extend the [relational projection](analysis.md) as new resource and effect
  constructs are implemented. Current summaries cover the accepted source subset
  and preserve unknown calls. They do not authorize optimization or replace SCI.
  The [native value slot pass](native-slots.md) now uses CFG liveness for local
  C descriptors, including loop backedges, handler jumps, and pinned captures.
  General source-buffer reuse still requires its own resource premises.
- Extend proof rules for general array induction, arbitrary loops,
  higher-order contracts, and general handler protocols.
  Unsupported cases remain unproved.
  [Parent vector proofs](parent-vectors.md) now verify valid-index powers,
  uniform jump composition, finite forest roots, strict depth descent, and
  renumbering squares. Both model operations execute with bounds and step
  guards. General graph algorithms and deletion mappings remain open.
  [Pointwise proofs](pointwise-proofs.md) now support bounded universal
  introduction/instantiation, finite existential witnesses, scalar array
  extensionality, map composition, pointwise arithmetic, quantifier-prefix
  domains, and array intermediate overflow obligations. General quantifier
  elimination and induction remain open.
  [Bounded existential assumptions](existential-proofs.md) now supply fresh
  valid positions, scoped predicates, nonempty evidence, weaker existential
  conclusions, and universal instances at witness positions. Negated
  universals and Bool `any` premises use the same finite rule. Source domains,
  branch scopes, resource-state versions, and call admission remain checked.
  [Structured proofs](structured-proofs.md) now support scoped implication
  assumptions, checked intermediate claims, goal closure, explicit/inferred
  user theorem applications, acyclic established dependencies, and exported
  module theorems. [Induction, cases, and witnesses](inductive-proofs.md) now
  check independent Nat induction, Boolean branches, explicit bounded
  membership, nested proof scopes, and module dependency traversal.
  [Guarded Nat induction](guarded-induction.md) now generalizes local premises,
  verifies predecessor conditions, closes excluded cases, and proves exact
  Integer array-prefix bounds. Dependent type-family induction remains open.
  [Vector-family induction](array-induction.md) now generalizes a vector and
  its independent length together, checks empty/append branches and guarded
  predecessor hypotheses, and proves exact Nat/Integer sum bounds. Dynamic
  vectors and local proof blocks use the same rule. Synchronized subject
  lists now generalize multiple vectors and their shared or proved-equal
  dimensions together. Separate prefixes/last values, mixed element types,
  dynamic lengths, and pointwise-to-sum ordering proofs use the same rule.
  [Automatic branches](inductive-proofs.md#automatic-branches) use the same
  Nat and vector schemes as explicit proofs. L checks local implications,
  including guarded predecessor hypotheses, and can split on conditions
  that block simplification. The user still selects the induction subjects.
  Nested dependent families and multidimensional structural induction remain open.
  [Ordered fold and scan rules](ordered-folds.md) now support finite literal
  evaluation, left-prefix/right-suffix recurrence, typed residual folds,
  scan observations, ordered callback domains, intermediate I64 overflow,
  alpha-renamed callbacks, and explicit fold-prefix loop invariants.
  [Structured fold proofs](structured-folds.md) now check recursive accumulator,
  input, and result shapes at each executed step. Record summary laws use
  vector induction and imported theorem dependencies. Native inline scans
  check every result before publication; empty inputs retain seed/input domains.
  [Finite extrema](extrema.md) now support nonempty numeric bounds, attained
  values, universal bound equivalences, and exact Integer translations. The
  prefix balance example proves the necessary and sufficient opening condition
  and checks a total update loop with nonnegative intermediate balances.
  [Sorted-vector rules](ordering.md) now connect numeric `sorted` predicates
  to bounded pairwise order in both directions, preserve stable selection,
  and verify the explicit returned-order clause of the sorting example.
  [Entry feasibility audits](entry-audit.md) detect contradictory scalar
  preconditions and required expression domains. Models of unsupported
  array/resource abstractions remain undetermined.
  [Function-body claims](function-proofs.md) now use erased `have` statements,
  established imported/user theorems, current-state facts, and mandatory static
  admission in every execution mode. Nested `have P proof ... end` blocks now
  share theorem proof rules, scoped assumptions, cases, typed witnesses,
  and independent Nat induction. Local dependent binding types block
  induction. Vector-family induction now supports local blocks as described
  above. General dependent family induction remains open.
- Generalize resource ownership, region/interval parameters, and transfer rules.
  [Explicit source regions](regions.md) now reclaim temporary native storage,
  promote published values, and preserve borrow restoration. [Scoped buffers](buffers.md)
  now support checked append, reserve, and initialized-prefix snapshots. Reusable
  initialized prefixes now support checked truncation with retained capacity
  through [buffer reuse](buffer-reuse.md), including borrowed contracts, SCI
  suspension, stable snapshots, and writes in relational summaries. General
  buffer pools, ownership transfer
  of arbitrary linear values, and their partial-construction protocols remain
  open. Current aggregate elements have value semantics and no user destructor.
  [Buffer views and nested splits](buffer-views.md) now lend the initialized
  prefix, suspend parents, check dynamic split/index bounds, retain split-tree
  separation, and restore permissions in ordered failure cleanup.
  [Scoped buffer state verification](buffer-contracts.md) now tracks append
  branches, reserve, snapshots, nested-view writes, evaluation order, and loop
  invariants. Unsupported effects invalidate tracked buffer state.
  [Content invariants](content-loops.md) now prove sequence construction and
  prefix copies with array-equality length/pointwise facts, fresh typed states,
  preserved snapshots, and checked successor/loop measures.
  [Stable selection](stable-selection.md) now proves exact buffer-loop
  selection through the append equations and scoped cardinality bounds.
  [Borrowed function parameters](borrowed-parameters.md) now accept exclusive
  scalar slices and buffers, enforce call disjointness and Reader capture
  footprints, retain callee growth in the caller's owner arena, and substitute
  actual resources in read/write summaries. General ownership transfer remains open.
  [Borrowed state contracts](borrowed-contracts.md) now check normal exit states,
  freeze `old(...)` at function entry, admit resource calls against their current
  states, export established contracts, and preserve disjoint intervals and
  untouched buffers. [Abortive failure contracts](failure-contracts.md) now
  check escaping `Fail[E]` exits, payload domains, callee entry snapshots,
  borrowed exit states, and fixed handler routing. General exceptional
  protocols and higher-order state contracts remain open.
  [Physical allocation fault tests](allocation-failures.md) now inject every
  allocation failure on selected native construction, region promotion,
  closure, buffer, borrow, handler, and file paths. They check exact cleanup,
  reject allocation during terminal cleanup, and cover error construction
  after a failed file close. General owned-resource protocols remain open.
  [Exhaustive match proofs](match-proofs.md) now cover Result and symbolic sum
  cases, branch-local state and call admission, guarded payload domains,
  alpha-renamed binders, and nested normal/failure continuations.
- Add the general effect/cleanup protocol machinery. Current Reader, Fail,
  and user-defined multi-operation handlers use scoped affine/abortive
  protocols with explicit instance forwarding.
  Their inspected symbolic paths now support direct requests and established
  normal/failure call summaries. Uninspected effectful quantifiers
  keep explicit protocol obligations when failure verification depends on them.
  Source continuations cannot escape or
  be duplicated. Current file operations acquire and close their handles inside
  trusted primitives; the source cannot own an open file handle.
- Extend closure usage to resource captures when their ownership rules exist.
  Native immutable closures and direct/indirect recursion now use checked call
  and copy-depth limits, a compiler frame limit, and a declared stack envelope.
  An explicit-frame backend would be needed to remove the current native call
  depth restriction while preserving stack safety.
- Add broader external protocols and owned external handles. File operations
  now provide both terminal errors and recoverable `Result` outcomes. Their
  handles remain private to a primitive call. File writes expose their actual
  external effects and can be partial on I/O failure.
  [CSV parsing and normalization](csv.md) now provides a byte grammar, opaque
  compact tables, capacity-limited canonical encoding, and recoverable file
  errors through source modules.
- Add check-elimination and fusion only when their safety, failure-order, and
  resource premises are established. Current builds retain all runtime guards.
- Extend [SMT certificates](smt-certificates.md) beyond the current checked
  Alethe subset and fixed trusted rewrite schemas. Captured unsat queries now
  have exact problem/proof artifacts and Carcara checks, including replay
  against regenerated queries without starting cvc5. Whole-source proof trees
  and independently checked array rules remain open. Ordinary proof records
  explicitly report `certificate_checked: false`.
  Conditional normalization now supports prefix-balance, pointwise-array,
  and pure-callback proof queries in addition to linear arithmetic. The SMT
  rewrite interface has its own explicit version and exact rule-file checks.
  The checked SMT subset now also covers the allocation-failure example,
  content loops, forest roots, and natural/synchronized vector induction.
  These checks retain trusted L array and induction rules; the independently
  checked artifacts cover their residual arithmetic queries.
- Run the research comparisons in plan §10.2 against equal specifications and
  error models. The [stable-selection comparison](../benchmarks/README.md)
  now measures loop and array implementations with identical contracts, proof
  effort, actual solver checks, replay, unrelated edits, execution, and memory.
  Additional algorithms and comparisons with other tools remain open.
  The [forest-root comparison](../benchmarks/forest-roots/README.md) now checks
  complete equal contracts for doubling jumps and per-node traversal, records
  proof/replay and execution metrics, and compares both against an independent
  exhaustive small-forest model.

Lean/Rocq semantic models and rule mechanization are deferred by user decision.
They are not project dependencies and are not part of the current implementation
work. General concurrency, multi-shot continuations, GPU compilation, and other
items explicitly deferred by the design remain outside the initial core.

## Validation

`dune runtest` runs source-level integration cases, deterministic structured
array tests, checked-I64 fold tests, split-borrow boundary cases, recursion and
allocation-budget cases, CLI policy tests, Souffle/cvc5 integrations, native
comparison tests, and native AddressSanitizer/UBSan failure-path tests.
Recoverable I/O tests check descriptor counts, repeated failures under a
32-descriptor limit, close errors, and allocation failures after file cleanup.
Region tests check value lifetime across nested exits and actual native storage
reclamation under a 64 MiB address-space limit.
Closure tests check captured data and dimension witnesses after return/region
exit, higher-order shape guards, finite dispatch, direct/indirect recursion,
native stack/copy limits, and rejection of unsupported termination claims.
Module tests check dependency graphs, lexical/qualified names, interface
conformance, opaque contract use, imported source invalidation, and native
closure/callback lifetimes across module boundaries.
Record tests check field evaluation order, nominal identity, nested dimension
agreement, construction budgets, snapshots, region and closure lifetimes,
module visibility, CLI adapters, specification domains, and proof replay.
Generic record tests cover unused type arguments, argument kinds, mixed
dimensions, nested substitutions, captured witnesses, interface visibility,
CLI type recovery, and independent field/dimension/index models.
Generic function tests cover rigid body checking, result and argument inference,
nested calls, recursive and higher-order use, instantiated shape guards,
allocation boundaries, module signatures, proof domains/replay, SCI rejection,
native Integer rejection, and independent value-selection/reversal models.
Effect-instance tests cover dynamic freshness, argument substitution, outer
requests, recursive failure unwinding, active buffer/slice captures, payload
shape/lifetime, module renaming, CLI entry policy, proof replay, Souffle request
summaries, independent models, and discarded-arena reclamation.
Buffer-view tests check initialized-prefix bounds, nested separation, repeated
borrow generations, permission suspension/escape, allocation-free descriptors,
relative reads/writes, snapshots, result lifetime, failure cleanup, modules,
proof replay, relational facts, and independent two-boundary models.
Buffer-state proof tests check false contracts, append rejection, reserve,
snapshots, nested writes, argument/short-circuit order, loop invariants,
effect invalidation, source-expression domains, replay, and independent
capacity/contents models.
Borrowed-parameter tests check anti-aliasing, nested call forwarding, recursion,
growth ownership, region lifetime, Fail cleanup, Reader footprints, module
signatures, allocation boundaries, CLI policy, replay, stale-state rejection,
relational resource substitution, and independent relative-index models.
Borrowed-state contract tests check entry snapshots, implicit returns, repeated
calls, state-dependent preconditions through all CLI policies, source domains,
false contract rejection, module renaming, symbolic frames, proof replay,
sanitized native execution, and independent relative-index updates.
Pointwise proof tests check bounded assumptions and witnesses, empty and nested
domains, quantified entry reads, short-circuit domain order, array shapes,
checked intermediate arithmetic, simultaneous recursive-call substitution,
precondition domains in all CLI modes, replay, and sanitized native execution.
Structured proof tests check local assumptions, failed-claim isolation,
theorem substitution, static shape premises, forward/cyclic dependencies,
bound-variable capture, module exports, stale replay, CLI policy, native
proof erasure, and an independent asymmetric implication model.
Induction tests check base/successor obligations, hypothesis scope, dependent
parameter-type rejection, branch-local claims, witness membership/domain boundaries,
module imports, CLI policy, replay, native proof erasure, and independent
prefix-sum and quantified-membership models.
Function-proof tests check erased claims, static argument/domain obligations,
state invalidation, loop-invariant evidence, module theorem failure, CLI
admission, replay, native execution, allocation/step erasure, and independent
arithmetic results.
Sum tests check generic substitution, phantom parameter identity, active tags
and payloads, exhaustive matches, allocation boundaries, captured dimensions,
module visibility, CLI adapters, specification domains, and proof replay.
General array tests check nested element shapes, rank-zero element/cell
boundaries, snapshots, region and closure lifetimes, source interfaces,
allocation boundaries, and independent structured index/update/filter models.
Scatter tests check target and collection axes independently, per-axis bounds,
duplicate/bounds order, rank-zero and empty shapes, structured replacements,
allocation limits, proof domains, and independent coordinate models.
Stored-rank tests check per-call frame ranks, fixed/dynamic cell extents,
generic interfaces and renamed module signatures, aggregate storage, closure
capture promotion, one-time construction, SCI rejection, native Integer
rejection, empty-frame guards, static claim domains, replay, relational closure
targets, sanitized native execution, and independent rectangular models.
Failure-contract tests check normal/abortive path separation, payload and
entry-state domains, omitted/unproved clauses, direct/summarized Reader
requests, fixed handler routing, exceptional borrowed states and slice frames,
module renaming, replay, CLI policy, and native result discards.
Match-proof tests cover known/symbolic constructors, nested Result and sum
payloads, branch assumptions, buffer/slice updates, dead-arm and branch-local
call admission, guarded domains, erased claims, opaque module interfaces,
CLI policy, replay, native sanitizers, and independent nested tag models.
Content-loop tests cover zero/singleton/successor cases, prefix copying,
chained/reversed/conditional equalities, array extent consequences, borrowed
slice reads, stale states, snapshots, wrong-step/element and domain rejection,
module contracts, replay, erased claims, allocation boundaries, and independent
sequence/copy models.
Guarded-induction tests cover specialized bounds, nonempty first-successor
cases, rejected predecessor premises, fixed-array Integer prefix sums, false
base/successor claims, retained I64 fold domains, module imports, replay,
erased claims, and independent signed-prefix models.
Parent-vector tests check power composition, exact graph/depth premises,
n-1 forest saturation, rejected cycles and nonuniform jumps, range domains,
module proofs, replay, CLI admission, sanitized native traversal, step budgets,
independent reachability/renumbering models, and exhaustive forests up to four
nodes.
Module-refinement tests cover public/private contract isolation, full-domain
implementation checks, generic/existential witnesses, borrowed entry snapshots
and exit states, failure payloads, effect subsets, recursive self-calls, private
proofs, closure lifetimes, replay, CLI admission, export/analysis identities,
native sanitizers, and independent arithmetic boundary models.
Opaque-record tests cover constructor/field/equality rejection, aggregate
wrapping, public specification restrictions, private and imported theorem scope,
generic witnesses, private nested types, region/closure lifetime, masked output,
CLI adapters and policies, replay, native sanitizers, and independent
construction/observation models.
Custom-effect tests cover typed requests and responses, unit and product payloads,
nested routing and aliasing, shape/argument failures, borrowed capture rejection,
abortive cleanup and payload lifetime, normal/failure contracts, module export
and type conformance, relational facts, replay, CLI proofs, native sanitizers,
and independent signed request-routing models.
Generic-effect tests cover nullary families, ordered multi-parameter
substitution, unused-argument nominal identity, rigid generic bodies, mixed
normal/failure routes, module binder renaming, shape guards, proof/replay,
SCI capture rejection, and independent operation-routing models.
Multi-operation tests cover mixed protocols, declaration-independent clause
order, distinct abortive payload types, secondary-operation shape guards and
operand failures, all-clause SCI captures, module signatures and private types,
Souffle request substitution, false contract rejection, and native sanitizers.
Opaque-sum tests cover private construction/matching, wrapped equality,
shared type/constructor names, public specification scope, private payload
types, generic active/inactive shapes, transitive modules, CLI adapters,
region/closure/failure lifetimes, masked output, replay, native sanitizers,
and independent construction/observation models.
Stable-selection tests cover exact selected/omitted prefixes, missing or wrong
branch/data premises, empty and complete prefixes, invalid shapes and bounds,
quantifier scope, rule dependencies/replay, source result-shape inference,
allocation errors, exhaustive short masks, signed values, and native sanitizers.
CSV tests compare an independent recursive grammar model, exhaustive short
inputs, structured binary fields, exact error positions, encoding boundaries,
pre-write publication order, file/descriptor errors, resource exhaustion,
and ASan/UBSan. Native-slot tests compare independent branch/loop/jump models,
addressed locals, and stack use; all native suites execute after allocation.
Function-block tests cover nested assumption and branch scopes, typed witness
membership, guarded local induction, local dependent-type rejection, resource
entry/current domains, module proof dependencies, CLI admission, replay, and
proof erasure under execution/allocation budgets. Separate host models check
prefix sums and membership boundaries. Native checks use ASan/UBSan.
Existential-premise tests cover fresh and nested positions, empty and literal
domains, universal/existential interaction, branch and state boundaries,
module dependencies, CLI admission, replay, and native sanitizers. Independent
host models check range implications and exhaustive short input vectors.
Vector-induction tests cover empty/append proofs, guarded premises, dynamic
lengths, nested independent vectors, dependent-type rejection, local scopes,
source domains, checked-I64 folds, module dependencies, CLI admission, replay,
erasure budgets, native sanitizers, and independent scalar/vector sum models.
Synchronized-induction tests add shared/distinct/dynamic length equality,
separate fresh values, mixed element types, three subjects, guarded and
missing synchronization, nested scopes, invalid invariant admission, imports,
replay, native execution, and independent gap-bound/paired-vector models.
Buffer-reuse tests check truncation and publication boundaries, stable snapshots,
SCI suspension, argument/failure order, normal/failure contracts, loop measures,
allocation budgets, and native sanitizers. Separate host models compare retained
prefixes across structured operations. A 64 MiB native run checks capacity reuse
with temporary-region cleanup; Souffle checks caller-resource write summaries.
Ordered-fold tests compare a separate checked-integer step model with source
proofs and interpreter outcomes. They cover fold direction, scan observations,
prefix-loop invariants, callback domains/captures, intermediate overflow,
module dependencies, CLI admission, replay, and native sanitizers.

Finite-extrema tests compare exhaustive short vectors with an independent
sorting model and prefix balances with a separate update-and-search model.
They check nonempty premises, attained values, translation and quantified
scope, stale resource states, source arithmetic domains, imported theorems,
CLI admission, replay, and native sanitizers.

Entry-audit tests compare scalar/Boolean conditions with an
independent finite model and cover source domains, abstractions, missing
solvers, body-admission isolation, and CLI output.

Ordering tests compare numeric predicates and explicit bounded formulas with
an independent pair model, and every short mask with independent sorting and
selection. They check direction and duplicate boundaries, indexed domains,
stale state, module dependencies, replay, CLI admission, and native sanitizers.

Forest-comparison tests check full contract equality, exhaustive small forests,
invalid depth/index/shape certificates, empty and relabeled native cases,
source callback domains, tabulation equations, rule dependencies, and replay.

Fixed-rank tabulation tests check scalar and coordinate callbacks, rank-zero
and zero-frame behavior, callback domains at unobserved positions, shape and
overflow failures, replay, CLI admission, and sanitized native execution.

Unary rank proof tests check row/cube equations, empty frames and cells,
scalar and stored callback intermediates, fixed cell-shape premises,
independent row-coordinate models, module dependencies, replay, CLI admission,
and sanitized native success/failure paths.

Multi-argument rank tests compare paired matrix frames, reversed scalar
replication, and mixed cell ranks against independent coordinate/row models.
They check three-argument substitution, frame/cell mismatches, source domains,
module dependencies, replay, CLI admission, and native failure paths.

Array-result rank tests compare row offsets, paired vector cells, and matrix
cells with independent coordinate models. They check output-cell shapes,
empty result cells, rank-zero results, intermediate/eager failures, module
dependencies, CLI admission, replay, and native sanitizers.

Axis-permutation tests compare all three-axis orders with an independent
source-coordinate movement model, separately derive inverses, and check zero
axes, rank zero, invalid orders, coordinate/overflow domains, imported theorem
dependencies, replay, CLI admission, and native sanitizers.

Reshape tests independently enumerate three-dimensional coordinates in storage
order and compare both proof and execution results. They cover shape mismatch,
wrong strides, per-axis bounds, rank zero, each zero-axis position, eager input
failures, equivalent linear indices, nested-call shape inference, exact
allocation budgets, module dependencies, replay, CLI admission, and native sanitizers.

Physical allocation tests enumerate all observed metadata and backing-storage
allocation ordinals on selected source paths. They use independent ownership
tracking, deliberate invalid controls, open-file failures, close-error paths,
and the first ordinal beyond each path. ASan/UBSan execute every native case.

Pure callback tests check finite behavior premises, source-body domains,
captures and aggregate storage, returned/public contracts, application congruence,
short-circuit scope, stale bindings, and hidden shapes. Independent arithmetic
models, old-state counterclaims after truncation, replay, all CLI admission
modes, and sanitized native calls cover the accepted fragment.

Structured tabulation tests check coordinate and field observations, active
payloads, recursive shapes, unobserved eager failures, later-cell failures,
rank zero, empty frames, replay, CLI admission, and sanitized native cleanup.
An independent nested-loop model checks rectangular record grids.

Value-array equality tests check fields, map reconstruction/composition,
active payloads, nested shapes, matrix/rank-zero observations, zero-field records,
wrong fields and shapes, source domains, imported laws, replay, and CLI admission.
Independent affine models and sanitized native execution check the value behavior.

Structured rank tests check result fields and payloads, nested-array cells,
structured scalar replication, multiple frames, input/result shapes, eager and
later-cell failures, rank zero, empty frames/cells, replay, and CLI admission.
Independent rectangular models and sanitized native cases check the same values.

Structured fold tests compare complete three-element width combinations with
an independent shape model, and exhaustive short width sequences with separate
left/right/scan execution models. They check recursive shapes, record summary
induction, empty inputs, eager and intermediate failures, CLI admission,
imported laws, replay, and sanitized native result checks.

Callback fold tests compare asymmetric finite behavior tables and adjacent false
results with independent arithmetic models. A separate sequence model checks
captured signed callbacks and complete left/right/scan results. Cases cover
missing premises, argument order, partial domains, stale closures, stored values,
recursive shapes, eager failures, module contracts, CLI admission, replay, and
native sanitizers.

Callback tabulation tests add independent rectangular execution and affine proof
models, dependent coordinate guards, component order, recursive results, partial
domains, stale closures, CLI admission, replay, and native sanitizer cases.

Callback rank tests add independent cell-width, asymmetric coordinate, and
frame-count proof models, binding-scope counterexamples, stored ranked parameters,
empty shapes, module contracts, replay, and native sanitizer cases.

The tests compare mathematical results with separate host-language models where
appropriate. They do not prove the universal memory-safety theorem, the
specification logic's soundness, or compiler semantic preservation. The design
requires those properties; the current implementation reports its trusted base
and supported subset explicitly.
