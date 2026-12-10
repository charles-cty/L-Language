# L Language Examples

**Status:** Concrete examples for language design. The syntax and interfaces in
this document are explicit choices that can be revised as L develops.

Read with the [language design](language-design.md) and
[implementation plan](language-implementation.md). These examples show the
intended source language. Compiler support follows the implementation stages.

## Reading conventions

Functions use the interface, contract, and body syntax from the language design.
`Integer` means an exact mathematical integer. `I64` has checked arithmetic.
`Nat` is used for dimensions and indices. Executing exact integers or dimensions
still requires storage and representation checks.

Normal postconditions describe successful returns. Allocation failure follows
the resource policy in the language design. A `total fn` must terminate under its
precondition, including through a declared failure exit. A proof of normal return
also needs to exclude all applicable failures.

Memory safety is mandatory whenever an example is admitted for execution.
SCI, region checks, array facts, and contract proofs contribute to the same
argument. Required runtime checks remain until admissible evidence establishes
their conditions. Incomplete functional proofs can be reported during a
development run; they cannot supply assumptions that disable safety checks.
The rules are specified in language design §6.4, §8.1–8.3, and §10.3.

Each numbered example has its own scope. Standard array operations have the
meaning given in the language design. The examples make these further syntax
choices:

| Construct | Syntax and meaning |
|---|---|
| Sum type | `type Result[A,E] = Ok(A) \| Err(E)` declares two constructors. A constructor without parentheses carries no payload. |
| Effect instance parameter | `[config: Reader[I64]]` names a static effect instance parameter. Explicit calls use `f[config](x)`. |
| Handler | `handle config: Reader[I64] in M with ... end` creates a fresh instance and handles M. |
| Handler clauses | `return value => M` handles normal return; `get() resume k => M` binds a continuation; `resume k(value)` resumes it. An abortive clause has no continuation binder. |
| Scoped split borrow | `borrow splitMut(a,k) as (left,right) do ... end` freezes the parent permission for the block and restores it after both child permissions return. |
| Resource parameter | `a: borrow MutSlice[r,rho,A,lo,hi]` borrows an exclusive slice for the call and returns its permission at every exit. |

Handlers are deep. Resuming reinstalls the handler. Operation clauses execute
outside the instance they handle; the continuation carries its captured
permissions. All examples use either tail-once or abortive operations.

## 1. Stable selection and a calculational proof

A selection returns a length that depends on the input. The result carries that
length as an existential witness.

```text
fn positives[n: Nat](x: Integer[n])
    returns exists k: Nat. (r: Integer[k])
    ensures k <= n
    ensures r == compress(x > 0, x)
    ensures all(r > 0)
do
    return compress(x > 0, x)
end

fn positiveCount[n: Nat](x: Integer[n])
    returns (count: Nat)
    ensures count == size(compress(x > 0, x))
do
    let unpack (k, selected) = positives(x)
    return size(selected)
end
```

`compress` preserves order and duplicate elements. For `[-2,3,0,3]`, the selected
value is `[3,3]` and its witness is 2. For `[]`, the witness is 0. The local type
witness `k` stays within the unpack scope; `size(selected)` returns an ordinary
natural-number value.

A different implementation can satisfy a specification written with selection:

```text
fn sumPositive[n: Nat](x: Integer[n])
    returns (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    return sum(max(0, x))
end

theorem positiveSum[n: Nat](x: Integer[n]):
    sum(compress(x > 0, x)) == sum(max(0, x))
proof
    calc
        sum(compress(x > 0, x))
        == sum(map(toInteger, x > 0) * x) by maskSum
        == sum(max(0, x)) by pointwiseMax
    end
end
```

Here `toInteger` maps false to 0 and true to 1. `maskSum` states the sum of a
stable selection as a masked sum. `pointwiseMax` states that masking each integer
by its positivity gives its maximum with zero; equality is preserved by `sum`.
Both steps include the empty case. These named library lemmas need checked
proofs or an explicit trusted-library status.

The specification and proof use the same array expressions as the program.
The proof gives a result equality. Applying it as an execution optimization also
requires the appropriate failure and resource conditions.

## 2. Rank lifting with explicit shape

The same vector operation can act on each row of a matrix.

```text
fn rowTotals[m: Nat, n: Nat](a: Integer[m,n])
    returns (r: Integer[m])
    ensures forall i in iota(m).
        r[i] == sum(tabulate([n], fn(j: Nat) => a[i,j]))
do
    return rank(sum, 1)(a)
end
```

`a[i,j]` selects the element at the two-coordinate index `(i,j)`.
For a one-dimensional shape, `tabulate([n],f)` passes each scalar index to f.
Its callback is checked on that index domain. `rank(sum,1)` applies `sum` to
rank-one cells. The frame has shape `[m]`, and each result cell is a scalar.

For a matrix with rows `[2,-1,4]` and `[0,3,-3]`, the result is `[5,0]`.
A matrix of shape `[2,0]` gives `[0,0]`. A matrix of shape `[0,3]` gives an empty
vector. These cases have different frames even though both matrices are empty.

The cell result shape is known from the function interface. The compiler can
determine the result shape even when the frame contains no cells.

## 3. Derive the minimum opening balance

A sequence of signed changes must keep the balance nonnegative after every
prefix, including the empty prefix.

```text
fn requiredOpening[n: Nat](changes: Integer[n])
    returns (opening: Integer)
    ensures opening >= 0
    ensures forall b: Integer.
        all(b + concat([0], sums(changes)) >= 0)
        iff b >= opening
do
    let prefixes = concat([0], sums(changes))
    return -minimum(prefixes)
end

theorem openingCondition[n: Nat](changes: Integer[n], b: Integer):
    all(b + concat([0], sums(changes)) >= 0)
    iff b >= -minimum(concat([0], sums(changes)))
proof
    let prefixes = concat([0], sums(changes))
    calc
        all(b + prefixes >= 0)
        iff minimum(b + prefixes) >= 0 by allNonnegative
        iff b + minimum(prefixes) >= 0 by minTranslation
        iff b >= -minimum(prefixes) by arithmetic
    end
end
```

Within a proof, `let` names a logical expression. `allNonnegative` relates the
elements of a nonempty integer vector to its minimum. `minTranslation` moves a
scalar translation outside that minimum. `arithmetic` checks the remaining
integer equivalence. The initial `[0]` establishes the nonempty precondition and
ensures that the minimum is at most zero.

For `[-4,7,-5]`, the prefixes are `[0,-4,3,-2]`, so the required opening is 4.
Opening with 3 fails at the first change. Opening with 4 succeeds, even though
the final balance alone would only require 2. For `[]` or `[5]`, the required
opening is 0.

This contract states a necessary and sufficient condition. It concerns exact
balance arithmetic; a machine implementation must also establish its overflow
and resource conditions.

## 4. Local mutation with a pure result

An explicit loop can implement the same mathematical function as Example 1.

```text
fn sumPositiveLoop[n: Nat](x: Integer[n])
    returns (r: Integer)
    ensures r == sum(max(0, x))
do
    var i: Nat = 0
    var subtotal: Integer = 0
    while i < n
        invariant i <= n
        invariant subtotal == sum(max(0, take(i, x)))
        decreases n - i
    do
        subtotal := subtotal + max(0, x[i])
        i := i + 1
    end
    return subtotal
end
```

The invariant describes the completed prefix. Initialization uses the sum of an
empty vector. Each iteration extends that prefix by one element. At exit, the
prefix is the full input. The index bound and decreasing measure follow from
`i < n` and `i <= n`.

The local variables belong to a fresh region. The function returns the integer
value, and its local locations cannot escape. The state effect can therefore be
hidden at the interface. The implementation still has to account for arithmetic
storage and failure.

Checked machine arithmetic needs additional care. For example:

```text
let x: I64[3] = [9223372036854775807, 1, -1]
let right = foldr(add, 0, x)
let left = foldl(add, 0, x)
```

The right fold returns `9223372036854775807`. The left fold fails while adding
1 to that value. Both have the same exact mathematical sum. L must preserve the
specified fold direction unless it proves that the change preserves behavior.

## 5. Sorting and selection share reusable facts

```text
fn positiveSorted[n: Nat](x: I64[n])
    returns exists k: Nat. (r: I64[k])
    ensures k <= n
    ensures forall i in iota(k). forall j in iota(k).
        i < j implies r[i] <= r[j]
    ensures all(r > 0)
    ensures r == compress(sort(x) > 0, sort(x))
do
    let order = grade(x)
    let sortedValues = x[order]
    return compress(sortedValues > 0, sortedValues)
end
```

`grade(x)` produces a permutation of valid indices in ascending value order.
`sort(x)` is defined as `x[grade(x)]`. Gather therefore preserves the multiset of
input values and gives a sorted vector. Stable selection preserves sortedness;
its mask establishes positivity. The final equality also preserves the correct
multiplicity of each selected value.

For `[3,-1,3,0,2]`, the result is `[2,3,3]`. Empty and all-nonpositive inputs give
an empty result, which satisfies the quantified sortedness condition.

The verifier can obtain these facts from the Grade, Gather, and Filter rules.
Its analysis operates on program expressions and their relationships. Runtime
array lengths remain symbolic. If the primitive implementations are trusted,
their contracts appear as dependencies in the proof report.

## 6. A forest as a parent vector

Tree structure can be represented by arrays. Here `parent[i]` names the parent
of node i. A root is its own parent. A natural-number `depth` certificate strictly
decreases on every non-root edge.

```text
fn forestRoots[n: Nat](parent: Nat[n], depth: Nat[n])
    returns (roots: Nat[n])
    requires all(parent < n)
    requires forall i in iota(n).
        parent[i] == i or depth[parent[i]] < depth[i]
    ensures all(roots < n)
    ensures parent[roots] == roots
    ensures forall i in iota(n). ancestor(parent, i, roots[i])
do
    var jumps = parent
    var span: Nat = 1
    while span < n
        invariant 1 <= span
        invariant all(jumps < n)
        invariant forall i in iota(n).
            jumps[i] == ancestorAt(parent, i, span)
        decreases n - min(span, n)
    do
        jumps := jumps[jumps]
        span := span * 2
    end
    return jumps
end
```

This example uses two logical model functions with these definitions:

- `ancestorAt(parent,i,0) = i` and
  `ancestorAt(parent,i,t+1) = parent[ancestorAt(parent,i,t)]` for valid parent
  indices and natural t.
- `ancestor(parent,i,j)` holds exactly when there is a natural t with
  `ancestorAt(parent,i,t) == j`.

These bindings are available in contracts and proofs. They describe repeated
parent lookup without requiring execution of a model traversal.

Initially, `jumps` moves one edge. Each gather doubles that distance. The depth
condition excludes non-root cycles. In a nonempty n-node forest, a parent chain
reaches a root in at most n-1 edges, and further steps remain there. Thus the loop exits
with the correct root for every node. The proof uses induction on repeated
lookup and the finite acyclic-chain bound; it requires more than bounds checking.

For `parent = [0,0,1,3,3]` and `depth = [0,1,2,0,1]`, the result is
`[0,0,0,3,3]`. Empty and single-root forests need no iteration. A cycle such as
`[1,0]` cannot satisfy the depth precondition. Setting `jumps = iota(n)` would
satisfy `jumps[jumps] == jumps` even when some nodes have different parents.
The contract therefore relates results to the original parent vector and to
ancestry.

Each assignment has array value semantics: all right-hand-side reads use the
previous `jumps`. A lowering that writes elements in place must prove that it
preserves those reads. Shape and allocation checks also apply to execution.

## 7. Split write permission and preserve the untouched suffix

`MutSlice[r,rho,A,lo,hi]` identifies a half-open interval of resource r in region
rho. Slice indexing is relative to its start. `values(a)` is the current logical
array of a slice; in a contract it allocates no runtime snapshot.
`State[rho]` denotes the region's state effect family. The resource parameter r
and the borrowed interval determine the permitted footprint within that region.

The library operation used below has this interface:

```text
signature fn fill[r, rho, lo: Nat, hi: Nat](
    a: borrow MutSlice[r,rho,I64,lo,hi], value: I64)
    effects { State[rho] }
    requires lo <= hi
    ensures forall i in iota(hi - lo). values(a)[i] == value
end
```

Its resource contract confines writes to the borrowed footprint. It terminates,
performs no allocation, and has no failure on a valid slice. The caller receives
the same permission back. This is a library obligation to establish for the
implementation of `fill`.

```text
fn clearPrefix[r, rho, n: Nat](
    a: borrow MutSlice[r,rho,I64,0,n], k: Nat)
    effects { State[rho] }
    requires k <= n
    ensures forall i in iota(k). values(a)[i] == 0
    ensures drop(k, values(a)) == drop(k, old(values(a)))
    ensures sum(map(toInteger, values(a)))
        == sum(map(toInteger, drop(k, old(values(a)))))
do
    borrow splitMut(a, k) as (left, right) do
        assert independent(left, right)
        fill(left, 0)
    end
end
```

Inside the block, `a` is suspended. `left` and `right` carry disjoint child
permissions; `fill(left,0)` leaves the right-hand footprint unchanged. At block
exit, both permissions return and `a` becomes available again. The unchanged
suffix follows from the frame rule. `old(values(a))` is the function-entry
logical value, even after the storage has been modified.

These facts serve safety and functional correctness together. The established
bound `k <= n` permits the split. SCI preserves the suffix's entry value across
the write. The prefix and suffix contracts then prove the sum postcondition.
Here `toInteger` embeds each `I64` value into exact `Integer` arithmetic, so the
logical sum introduces no checked-I64 overflow. The split consumes existing
permission for `a`; the proof does not create permission to unrelated memory.

An unproved `fill` contract cannot establish these facts for execution. Its
implementation must establish the contract, or it must be an explicit trusted
library dependency. The caller must establish `k <= n` before this call; this
interface has no dynamic invalid-k failure exit. Runtime validation belongs in
an explicitly checked interface with its own failure contract.

For `[5,6,7]` with k=1, the result is `[0,6,7]`. At k=0 the full input is
preserved; at k=n the full input is cleared. A k greater than n violates the
precondition. A call to `fill(a,0)` inside the borrow block is rejected because
the parent permission is suspended.

The block also returns permissions during failure unwinding. Resource protocols
that require an external action, such as closing a file, must specify that
action separately from permission return.

## 8. A configurable operation with a tail-once handler

```text
effect Reader[A] do
    get: Unit -> A resume tail_once
end

fn configuredFloor[config: Reader[I64]](x: I64)
    returns (r: I64)
    effects { config }
do
    let floor = perform config.get()
    return max(x, floor)
end

fn atLeast(x: I64, floor: I64)
    returns (r: I64)
    ensures r == max(x, floor)
do
    return handle config: Reader[I64] in
        configuredFloor[config](x)
    with
        return value => value
        get() resume k => resume k(floor)
    end
end
```

The handler supplies the value of each `get` request. Its clause resumes exactly
once in tail position. The instance is fresh, and handling it removes that
instance from the outward effect row. `atLeast(3,5)` returns 5 and
`atLeast(7,5)` returns 7.

The postcondition follows by checking the body of `configuredFloor` with this
handler's protocol. A separately verified abstract implementation would need a
public behavioral contract for that protocol. An effect row alone records the
permitted request, not the returned value.

## 9. Failure becomes an ordinary result at a handler boundary

```text
type InputError = EmptyInput
type Result[A,E] = Ok(A) | Err(E)

effect Fail[E] do
    fail: E -> Never resume never
end

total fn firstOrFail[errors: Fail[InputError], n: Nat](x: I64[n])
    returns (r: I64)
    effects { errors }
    ensures n > 0 and r == x[0]
    fails e: InputError ensures n == 0 and e == EmptyInput
do
    if n == 0 then
        perform errors.fail(EmptyInput)
    else
        return x[0]
    end
end

fn tryFirst[n: Nat](x: I64[n])
    returns (r: Result[I64,InputError])
    ensures n == 0 implies r == Err(EmptyInput)
    ensures n > 0 implies r == Ok(x[0])
do
    return handle errors: Fail[InputError] in
        firstOrFail[errors,n](x)
    with
        return value => Ok(value)
        fail(error) => Err(error)
    end
end
```

`tryFirst([])` returns `Err(EmptyInput)`. `tryFirst([9])` returns `Ok(9)`.
The domain of `x[0]` is established by the branch or the corresponding logical
guard. Scalar `and` and `implies` provide the guarded evaluation used here.

The `fail` clause receives no continuation. It abandons the handled computation,
performs the required region and resource cleanup, and supplies the handler's
result. The general rule includes resources captured by the abandoned
continuation; this example has only the input value.

`firstOrFail` has no nonempty precondition. Its empty-input behavior is an
explicit failure exit, and its `total` declaration includes that exit. This
differs from an interface with `requires n > 0`, where the caller must establish
nonemptiness before the call.

## 10. Recoverable file I/O

The host file capability is explicit in the function interface. The operation
returns an ordinary sum value after it closes its private file handle.

```text
fn readOrEmpty(path:String) returns (r:Bytes)
    effects { files }
do
    return match perform files.tryRead(path) with
        Ok(bytes) => bytes
        Err(reason) => []
    end
end
```

`Bytes` is an immutable Nat vector checked to contain values from 0 to 255 at a
write boundary. `files.tryRead` returns `Result[Bytes,String]`. A missing file,
an unsupported file kind, or an I/O error gives `Err("IoError")`. This function
chooses an empty vector for that outcome. A successful read preserves binary
bytes, including zero. Resource exhaustion and invalid paths have their own
execution failures.

`files.tryWrite(path,bytes)` returns `Result[Unit,String]`. It validates the
bytes before opening the destination and reports both write and close errors.
An error can leave partial external output. Result allocation occurs after
close and can itself fail. The executable
[recoverable copy](../examples/recoverable_copy.l) handles read and write
outcomes separately and returns the byte count on success.

## 11. Scoped temporary storage and a growing buffer

This function handles a capacity boundary without publishing a partial append.

```text
fn buffered() returns (r:I64[3]) do
    buffer output:I64 capacity 2 do
        assert tryAppend(output,[3,7])
        assert not tryAppend(output,[11])
        region work do
            bufferReserve(output,4)
            assert tryAppend(output,[11])
        end
        return bufferValues(output)
    end
end
```

The first append fills the capacity. The second append returns false and keeps
`[3,7]`. Reserve copies that initialized prefix before it commits capacity 4.
The final snapshot is `[3,7,11]`. Reserve uses the buffer's owning region, so its
storage survives the end of `work`. The snapshot has value semantics and
survives the buffer's exit. Spare capacity is never available for source reads.
Initial allocation, reserve, and snapshots can report resource exhaustion.

Explicit `region name do ... end` also scopes ordinary temporary arrays.
Assignment into an outer mutable value promotes the complete value before the
local region exits. The executable [region example](../examples/regions.l)
returns `[0,6,7]` after an outer assignment and a split borrow.

## 12. A checked module boundary

A module publishes a function through a signature. Its helper stays private.

```text
module Numbers

signature fn next(value:Integer) returns (result:Integer)
    ensures result==value+1
end

fn addOne(value:Integer) returns (result:Integer) do
    return value+1
end

fn next(input:Integer) returns (output:Integer) do
    return addOne(input)
end
```

In a separate root file:

```text
import "numbers.l" as N

fn main() returns (answer:Integer)
    ensures answer==4
do
    return N::next(3)
end
```

The implementation of `next` must establish the signature contract. The
client uses that established contract; its proof cannot unfold the private
helper. `N::addOne` is rejected by name resolution. Interface binders map to
the corresponding implementation binders, so `value/result` can become
`input/output`. The executable [module example](../examples/modules/main.l)
uses checked I64 and includes the overflow precondition needed by its interface.

## Checks for an implementation

These examples are candidates for source-level integration tests as the
implementation grows. Check both accepted programs and rejected variants.

| Example | Distinguishing check |
|---|---|
| Selection | Keep duplicate positives in order; return witness 0 for empty input. |
| Rank | Distinguish shapes `[2,0]` and `[0,3]` and their result shapes. |
| Opening balance | `[-4,7,-5]` needs 4; a final-balance-only check would accept 2. |
| Local loop | Establish the prefix invariant at i=0 and i=n; retain checked fold failures. |
| Sorting | Preserve both copies of 3 in `[3,-1,3,0,2]`. |
| Forest | Preserve the original root and ancestry; reject invalid indices and a non-root cycle. |
| Borrow | Accept k=0 and k=n; reject parent use during the split borrow. |
| Reader | Resume exactly once; reject a clause that duplicates the captured continuation. |
| Failure | Return an error for empty input without evaluating `x[0]`; check unwinding with a resource-owning continuation in a separate test. |
| File I/O | Preserve binary bytes; recover missing-file and close errors; close handles before result-allocation failure; repeat failures under a file-descriptor limit. |
| Buffer | Check empty, full, and over-capacity appends; preserve the old contents after rejection; publish only the initialized prefix; keep snapshots valid after growth and exit. |
| Region | Preserve promoted outer values and borrowed updates; reclaim repeated temporary allocations; release nested regions on early return and failure. |
| Module | Reject private members and signature mismatches; establish exports before client proofs; invalidate evidence when an imported source changes. |
| Shared evidence | Use the split and frame facts for the sum contract; reject attempts to use an unproved contract or a stale view to authorize access. |

Executable counterparts for a supported subset now live in
[examples/](../examples/). The [README](../README.md) records actual compiler,
interpreter, verifier, and backend coverage. This document also includes broader
design examples whose full syntax or contracts are not implemented yet. The
prototype reports trusted proof dependencies and has no independent certificate
or Lean/Rocq proof status.
