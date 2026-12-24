# Relational analysis

[facts.ml](../lib/facts.ml) exports finite TSV relations from one checked Core
snapshot. [analysis.dl](../analysis/analysis.dl) evaluates them with Souffle.
Rebuild the projection whenever Core changes.

```sh
dune exec lc -- dump-facts examples/positive_sorted.l -o _build/array-facts
dune exec lc -- analyze examples/clear_prefix.l -o _build/clear-facts
```

Every input relation has a `.facts` file, even when empty. Derived outputs use
`.csv` files with tab-separated integer fields. `symbols.tsv` maps IDs to a
category, display name, and source line/column. Nonnegative IDs come from Core;
projection-owned IDs are below -1. Resource -1 identifies the host file
capability. These IDs have no runtime meaning.

## Structure and values

| Relations | Meaning |
|---|---|
| `Node(node,kind)`, `Child(parent,ordinal,child)` | Typed structure and ordered child edges |
| `Owner(node,fn)`, `InRegion(node,region)` | Owning function/lambda and lexical region |
| `Function(fn)`, `FunctionRegion(fn,region)` | Named functions/lambdas and region context |
| `Module(module)`, `ModuleMember(fn,module)`, `Exported(fn)` | Resolved source-file identity, membership, and checked public declarations |
| `Def(binding,node)`, `Use(node,binding)` | Definitions and resolved uses |
| `ValueVersion(value,binding,region,epoch)` | Immutable observation of a mutable location |
| `Equivalent(out,input)` | Equal values on the represented success path |
| `ValueFlow(out,input)` | Possible value origin, including branch/loop joins |
| `Gather`, `Filter` | Resolved array operations and their operands |

Node kinds 0–16 are number, string, Bool, variable, vector, product, unary,
binary, primitive, direct call, index, conditional, lambda, quantifier, old,
perform, and handle. Kind 18 is a projection. Kind 20 is a statement.
Kinds 17 and 19 are unused. Kind 21 is a named record constructor. Its
ordered children follow source field order. Record fields contribute conservative value flow, and
contained types contribute captured dimension witnesses. Core binding
resolution determines primitive identity.

Kinds 22 and 23 are sum construction and matching, including `Result`. Constructors retain payload
flow. Each match binder receives conservative flow from its scrutinee, and
each arm contributes result flow. Sum type arguments and payload types retain
captured dimension dependencies.
Kind 24 is rank lifting. It retains callback and argument child edges
and records indirect calls. Array element types contribute captured dimension
dependencies recursively.
Kind 25 is a value block. Its children are the block's statements, and its
result flow includes the values yielded by its local exits. Kinds 26 and 27
represent `Resume` and `ResumeScope`.

Initialization and assignment create distinct versions. An immutable alias
retains its value after a later write. Borrow exit creates a new parent version
and retains writes to other outer locations. Branch joins and loop backedges
record incoming values with `ValueFlow`. Array facts describe successful primitive
results with runtime domain checks in place. They do not establish that those
checks cannot fail.

## Calls and closures

| Relations | Meaning |
|---|---|
| `DirectCall(site,caller,callee)` | Resolved named call |
| `IndirectCall(site,caller,value)` | Application or array callback |
| `Closure(value,fn)` | Lambda value and function identity |
| `Parameter(fn,ordinal,binding)`, `Actual(site,ordinal,value)` | Formal and actual values |
| `CallResult(site,out)`, `ReturnValue(fn,value)` | Call results and possible returns |
| `CaptureValue(closure,value)`, `Capture(closure,resource)` | Free value/resource dependencies |
| `OpenFunctionValue(value)`, `UnknownActuals(site)` | Possible external targets or incomplete callback arguments |

Souffle computes targets through aliases, actual/formal links, and returned
values. Recursion closes over the finite function set. Callable parameters
remain open to external targets, even when local callers supply known lambdas.
`UnknownEffect(fn)` records unresolved targets, incomplete callback arguments,
and their callers. Discovering a known target does not remove an unknown one.
Tabulation contributes its callback and one abstract coordinate argument. The
projection never enumerates runtime cells. Sorting calls use the ordinary call relations.
Rank lifting contributes its callback and one abstract cell argument per
parameter. Open function parameters retain unknown effects. No actual frame or
array dimension is enumerated to discover those targets.
`CrossModuleCall(caller,callee)` compares resolved member identities. Lambdas
inherit module membership. This relation describes call boundaries and does not
hide private read/write effects or establish interface contracts.

This is a context-insensitive may-analysis. Invocations can share abstract
values for target discovery. These flow links cannot serve as value equality
or as proof that all invocation results have an array property.

## Regions and resource summaries

| Relations | Meaning |
|---|---|
| `RegionParent`, `Ancestor` | Lexical borrow/handler nesting |
| `Resource(resource,kind)` | Mutable storage (0) or capability (2) |
| `ResourceBase`, `Disjoint` | Allocation identity and established child separation |
| `ResourceRegion`, `ResourceValue` | Lifetime context and carried permission |
| `ResourceIn(fn,origin,instance)`, `ResourceOrigin(instance,origin)` | Function-relative resource environment |
| `BorrowedParameter(fn,ordinal,binding)` | Exclusive resource parameters that require actual-resource substitution at calls |
| `LocalRead`, `LocalWrite`, `ReadValue`, `WriteValue` | Direct accesses and accesses through values |
| `MayRead`, `MayWrite`, `MayOverlap` | Conservative storage summaries |
| `EffectRequest`, `Handler`, `MayRequest` | Requests, handled instances, outward requests |
| `InstanceParameter`, `InstanceActual`, `RequestAt` | Formal instances, explicit call arguments, substituted requests at calls |
| `CaptureRegion` | Region dependencies of captured permissions |

A callee's private allocation site receives a distinct abstract identity in its
caller. Read/write propagation substitutes through `ResourceOrigin` and
`ResourceIn`. Repeated/recursive activations share an allocation-site
abstraction, which conservatively approximates overlap. The file capability
keeps its shared identity across calls.
Read/write summaries for borrowed parameters substitute the call's actual
resource. Their formal resource IDs do not become unrelated private allocation
sites in the caller. Recursive forwarding retains this substitution.
Effect requests substitute formal instance parameters at each call before
handler removal. This preserves the distinction between two supplied instances
of the same family. Runtime recursive installations remain fresh; the finite
projection groups them by their source binders.
Both `read` and `tryRead` contribute reads of that capability. Both `write` and
`tryWrite` contribute writes, including operations whose result reports an I/O
error. Recovering an error does not remove the external effect summary.

Sibling split permissions are disjoint over the same parent. Nested view paths
also preserve disjointness across their shared split. Paths carry split IDs, so
separate borrow generations do not acquire a false separation fact. Buffer
views and their descendants retain the buffer's root allocation identity.
Each child still
overlaps the parent. Resource environments contain finite module-level IDs;
they do not enumerate runtime elements, sizes, or activation records.

The checker currently rejects closures that capture mutable locations or borrow
permissions. Immutable owned captures use `CaptureValue`; that fact creates
neither a raw reference nor a region-escape error. Capture-lifetime rules must
be extended when the source supports more captures.
Capture projection includes dimension witnesses used by parameter and result
types, including witnesses absent from the executable body. These correspond
to the values retained by native closure conversion for shape checks.

Value blocks and loop iterations emit fresh region IDs and lexical parents.
Explicit region blocks emit their source region ID and lexical parent. Scoped
buffers add owned storage in a fresh region. Append and reserve contribute
`WriteValue`; snapshots and length/capacity observations contribute `ReadValue`.
Store operations contribute `ReadValue` and updates also contribute
`WriteValue`. A delayed resumption has an unknown indirect target, so the
enclosing function has `UnknownEffect`.
Writes to outer mutable bindings in either scope reach subsequent state versions
and loop joins. Buffer state is separate from an ordinary immutable vector.

`Conflict` compares the modeled function-relative storage summaries. Its
absence cannot prove computation independence. Unknown effects, outward
requests, actual resource identity, failure/termination behavior, and Core
permission rules remain relevant. There is no `NoConflict` certificate or
automatic authorization for parallelism.

## Evidence and tests

The exporter and rules are trusted analysis dependencies. Output supports
inspection and explanation. It does not remove checks, establish functional
contracts, or replace SCI. The verifier currently checks its array laws
separately.

[analysis.ml](../tests/analysis.ml) checks state-version changes and joins,
mutation inside borrow blocks, resource substitution, sibling separation,
private/shared resources, higher-order targets, returned closures, handler
encapsulation, and recursive call closure. Invalidation tests first establish
the property that the write must invalidate.
