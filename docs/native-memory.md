# Native array storage

Native L uses one arena owner per allocation. The compiler can reuse storage
for a final update of a private vector, including a path through nested
vectors. It needs no reference counts. A binding, a closure, an aggregate
or a suspended computation that retains an old value must still see that
value. The interpreter uses the OCaml heap and serves as a reference for
observable results.

## Value references

[Values and references](values-and-references.md) define the source model.
A native value reference identifies an owner location and an evaluated field
or element path. Reborrows retain that owner. Mutable acquisition separates
existing value copies before the first write. A scalar observation reads the
location directly; an escaping value read uses normal value copying.

References are passed down through checked arguments. Native control frames
that own reference locations stay alive while lower calls use them. Tail-frame
reuse is disabled for those frames. Reference descriptors cannot be copied
into owned results or detached continuations. Writes check the value's shape
before publication and retain the owner's arena across nested regions.

## Layout and ownership

[The C runtime](../runtime/l_runtime.h) stores Nat and I64 in 64-bit lanes and
Bool in byte lanes when the element type is known. A descriptor tag identifies
the lane type. General reads reconstruct a tagged scalar. A write checks the
tag. General value arrays, some generic and tail builder results, argument packs and
shape metadata use full descriptors. Operations accept both representations.
An empty vector needs no backing allocation.

Each arena has a list of cleanup records. Each record points to the link
that names it. Unlinking, moving or releasing one record takes constant
time. A record identifies the owner and extent of the allocation. The
compiler determines whether a write is exclusive.

| Operation | Physical effect |
|---|---|
| Immediate observation of size, rank, shape or a scalar element | Borrow the current storage for the observation. |
| Potentially escaping read of a private mutable vector tree | Copy the value into the current arena. |
| Ordinary promotion into a closure, store, result or outer region | Recursively copy descriptors, scalar lanes and shape metadata. |
| Return a full packed vector owned by the exiting arena | Move its record into the caller's result arena. |
| Replace a private vector tree | After successful checks, release the old tree unless the update reused it. |
| Borrow an initialized buffer prefix, reborrow a view, or split an existing view | Keep the owner's storage. Check relative bounds and suspend the parent. |
| Borrow or split an ordinary mutable vector, or take a buffer snapshot | Allocate an independent copy. |

Native slice reads and writes with a known Bool, Nat, or I64 element type use
scalar helpers. The helpers check the index and access a packed lane directly.
They also accept descriptor vectors produced by generic code. The compiler
keeps the scalar result in a C scalar local.

The native backend batches step checks across scalar declarations that cannot
fail or change state. If the remaining budget fits the complete batch, it
charges that batch once and records its final source location. Otherwise it
executes the original checks in order. A fallible operation ends a batch.
This keeps the original step charges, failure order, and budget diagnostics.

The [control machine](../runtime/l_machine.h) can transfer a slice's record
on a tail call. The record identifies the whole allocation even for an
interior view. An empty view needs no transfer. Suspended frames keep their
arena and borrow cleanups. Cancellation and fatal cleanup use the same
record release operation. They need no fresh allocation.

## Functional but in-place updates

The [access analysis](../lib/native_access.ml) examines normalized CBPV.
It recognizes a mutable rank-one vector of Nat, I64 or Bool, or a tree of
rank-one vectors with these leaves. The compiler gives each mutable tree
private storage. An eligible fresh scalar constructor already has private
storage. For a nested initializer, a recursive copy separates repeated
children, even when the initializer uses the same immutable value twice.

```text
let row=iota(2)
var rows=[row,row]
let saved=rows
rows:=update(rows,0,update(rows[0],1,9))
```

Here, the read of row zero and the outer write both use index zero. The
compiler can update the leaf and reuse its parent. The result is
`[[0,9],[0,1]]`. Both rows of `saved` still contain `[0,1]`. The initial
private copies and the snapshot have a cost. Repeating the same update in
a loop needs no new storage for the path.

The compiler tracks each projection from the old binding. It permits
straight-line scalar work before the first write. Each enclosing update
must put the previous result back at its original path. Indices on the
path must identify the same literal or binding. Calls, effects, branches,
blocks or a different path require the ordinary functional update. For
example, `rows:=update(rows,0,update(rows[1],1,9))` must preserve row one.

For each update the runtime checks the index, the allocation's arena, its
base and the full extent before reuse. Each level keeps its source charge
and shape checks. A failure at an outer level terminates the program and
clears the arenas. The restricted path admits no intervening observer.
The analysis preserves source borrow lifetimes.

## Destinations and limits

The compiler can build a scalar vector literal, `iota` or an array plan
result in the destination arena. Inputs stay in their original scopes.
Matrix shape data must survive independently of a local shape argument.

A loop evaluates its guard in a temporary arena and saves the Boolean
before cleanup. The false exit also releases the temporaries. The body has
a separate iteration arena. Buffer growth acquires replacement storage,
copies the initialized prefix, publishes the descriptor and releases the old
block. A failed allocation leaves the old descriptor valid for cleanup.

The logical element budget charges the full result of each `update` even
when its payload stays in place. Bounds checks precede that charge.
Representation copies and cleanup records can still fail to allocate.
The runtime preserves the copy nesting limit. Logical element charges give
no upper bound on resident memory.

A conservative read can copy an entire tree. Crossing an arena boundary
with a live source can also require a full copy. Records, tuples, sums,
higher-rank arrays and generic element types outside the recognized tree
use the ordinary value path. The compiler and runtime remain trusted.
Relational analysis and functional proofs alone cannot grant exclusive
write access. See the [regressions](../tests/native_memory.ml),
[allocation fault tests](allocation-failures.md) and
[measurements](../benchmarks/memory/README.md).

## Design comparisons and concurrency

Hylo separates [access effects](https://github.com/hylo-lang/hylo-new/blob/cba535881dbc8a3b72b4232fb119543ddb84032d/Sources/FrontEnd/Syntax/AccessEffect.swift),
[access lifetimes](https://github.com/hylo-lang/hylo-new/blob/cba535881dbc8a3b72b4232fb119543ddb84032d/Sources/FrontEnd/IR/Transforms/IRFunction%2BRegionClosing.swift)
and [exclusive access](https://github.com/hylo-lang/hylo-new/blob/cba535881dbc8a3b72b4232fb119543ddb84032d/Sources/FrontEnd/IR/Transforms/IRFunction%2BExclusivityAnalysis.swift).
L uses these distinctions internally to select an observation, initialization,
final update or copy. The source Copy contract stays the same. The
[mutable value semantics study](https://doi.org/10.5381/jot.2022.21.2.a2)
discusses the costs of dynamic containers. In L an escaping mutable read
pays for an independent value up front.

Verona's [research model](https://doi.org/10.1145/3622846) isolates whole
regions. Its [experimental runtime](https://github.com/microsoft/verona/blob/0d88bbb7fdfcd3bd9e31bb53f3a54114058042da/vbci/drag.cc)
can traverse a graph to move objects. L transfers one cleanup record for a
complete packed vector. This keeps unrelated temporary data local.

The [concurrency probe](../tests/native_memory_probe.c) gives two workers
read-only spans of a snapshot and separate output slots. The owner updates
its private vector and joins both workers before releasing the snapshot.
Only the owner touches the arena lists and cleanup state.

The [L scheduler](async.md) remains cooperative. Parallel execution would
need an explicit handoff or synchronization for each owner, and a join on
cancellation and failure before cleanup. A Verona-style
[concurrent owner](https://github.com/microsoft/verona/blob/0d88bbb7fdfcd3bd9e31bb53f3a54114058042da/vc/docs/15-concurrency.md)
would also need to schedule tasks that acquire several owners together.
