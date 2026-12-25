# L Language Examples

These examples illustrate the [language design](language-design.md) with
supported source and proof syntax. See [examples/](../examples/) for complete
programs and the [README](../README.md#language-features) for compiler support.

## Reading conventions

Functions use the interface, contract, and body syntax from the language design.
`Integer` means an exact mathematical integer. `I64` has checked arithmetic.
`Nat` is used for dimensions and indices. Executing exact integers or dimensions
still requires storage and representation checks.

Normal postconditions describe successful returns. Allocation failure follows
the resource policy in the language design. A function that excludes `div` must terminate under its
precondition, including through a declared failure exit. A proof of normal return
also needs to exclude all applicable failures.

Memory safety is mandatory whenever an example is admitted for execution.
SCI, region checks, array facts, and contract proofs contribute to the same
argument. Required runtime checks remain until admissible evidence establishes
their conditions. Incomplete functional proofs can be reported during a
development run; they cannot supply assumptions that disable safety checks.
The rules are specified in language design §6.4, §8.1–8.3, and §10.3.

Each numbered example has its own scope.

## 1. Stable selection and a calculational proof

A selection returns a length that depends on the input. The result carries that
length as an existential witness.

```text
fun positives[n: Nat](x: Array[Integer,n])
    => exists k: Nat. (r: Array[Integer,k])
    ensures k <= n
    ensures r == compress(x > 0, x)
    ensures all(r > 0)
do
    return compress(x > 0, x)
end

fun positiveCount[n: Nat](x: Array[Integer,n])
    => (count: Nat)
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
import "../stdlib/array_laws.l" as ArrayLaws

fun sumPositive[n: Nat](x: Array[Integer,n])
    => (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    have sum(compress(x>0,x))==sum(rank(max,(0,0))(0,x))
        by ArrayLaws::positiveSum(x)
    return sum(rank(max,(0,0))(0, x))
end
```

The theorem uses vector induction. Appending a positive value increases both
sums by that value. Appending zero or a negative value leaves both sums equal.
The empty vector has sum zero. The source proof uses the Integer fold and the
equations for reversal, concatenation, and selection.
[Array laws](../stdlib/array_laws.l)

## 2. Rank lifting with explicit shape

The same vector operation can act on each row of a matrix.

```text
fun rowTotals[m: Nat, n: Nat](a: Array[Integer,m,n])
    => (r: Array[Integer,m])
    ensures forall i in iota(m).
        r[i] == sum(tabulate([n], fun(j: Nat) => a[i,j]))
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

## 3. Local mutation with a pure result

An explicit loop can implement the same mathematical function as Example 1.

```text
fun sumPositiveLoop[n: Nat](x: Array[Integer,n])
    => (r: Integer)
    ensures r == sum(rank(max,(0,0))(0, x))
do
    var i: Nat = 0
    var subtotal: Integer = 0
    while i < n
        invariant i <= n
        invariant subtotal == sum(rank(max,(0,0))(0, take(i, x)))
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
let x: Array[I64,3] = [9223372036854775807, 1, -1]
let right = foldr(add, 0, x)
let left = foldl(add, 0, x)
```

The right fold returns `9223372036854775807`. The left fold fails while adding
1 to that value. Both have the same exact mathematical sum. L must preserve the
specified fold direction unless it proves that the change preserves behavior.

## 4. Sorting and selection share reusable facts

```text
fun selectPositive[n: Nat](values: Array[I64,n])
    => exists k: Nat. (r: Array[I64,k])
    requires sorted(values)
    ensures k <= n
    ensures sorted(r)
    ensures forall i in iota(k). forall j in iota(k).
        i < j implies r[i] <= r[j]
    ensures all(r > 0)
    ensures r == compress(values > 0, values)
do
    have forall i in iota(n). forall j in iota(n). i<j implies values[i]<=values[j] by arithmetic
    let positives = compress(values > 0, values)
    have forall i in iota(size(positives)). forall j in iota(size(positives)).
        i<j implies positives[i]<=positives[j] by arithmetic
    return positives
end
```

`Ordering::grade(x)` produces a permutation of valid indices in ascending
value order. `Ordering::sort(x)` gathers `x` at those indices, which preserves
the multiset of input values. Stable selection preserves order and its mask
selects positive values. The final equality specifies their multiplicity.
The example calls `selectPositive` with the result of `Ordering::sort`.

For `[3,-1,3,0,2]`, the result is `[2,3,3]`. Empty and all-nonpositive inputs give
an empty result, which satisfies the quantified sortedness condition.

The verifier uses the standard library sort contract and the indexed
semantics of gather and selection. Array lengths remain symbolic in the proof.

## 5. A forest as a parent vector

Tree structure can be represented by arrays. Here `parent[i]` names the parent
of node i. A root is its own parent. A natural-number `depth` certificate strictly
decreases on every non-root edge.

```text
fun forestRoots[n: Nat](parent: Array[Nat,n], depth: Array[Nat,n])
    => (roots: Array[Nat,n])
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

This example uses two prelude functions with these equations.

- `ancestorAt(parent,i,0) = i` and
  `ancestorAt(parent,i,t+1) = parent[ancestorAt(parent,i,t)]` for valid parent
  indices and natural t.
- `ancestor(parent,i,j)` holds exactly when there is a natural t with
  `ancestorAt(parent,i,t) == j`.

The prelude defines both functions using bounded iteration. Programs,
contracts, and proofs can use them.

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

## 6. Recoverable file I/O

The host file capability is explicit in the function interface. The operation
returns an ordinary sum value after it closes its private file handle.

```text
fun readOrEmpty(path:String) => (r:Bytes)
    effects {files,div,trap}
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

`files.tryWrite(path,bytes)` returns `Result[(),String]`. It validates the
bytes before opening the destination and reports both write and close errors.
An error can leave partial external output. Result allocation occurs after
close and can itself fail. The executable
[recoverable copy](../examples/recoverable_copy.l) handles read and write
outcomes separately and returns the byte count on success.

## 7. Scoped temporary storage and a growing buffer

This function handles a capacity boundary without publishing a partial append.

```text
fun buffered() => (r:Array[I64,3]) do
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

## 8. A checked module boundary

A module publishes a function through a signature. Its helper stays private.

```text
module Numbers

signature fun next(value:Integer) => (result:Integer)
    ensures result==value+1
end

fun addOne(value:Integer) => (result:Integer) do
    return value+1
end

fun next(input:Integer) => (output:Integer) do
    return addOne(input)
end
```

In a separate root file:

```text
import "numbers.l" as N

fun main() => (answer:Integer)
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

## Expected behavior

| Example | Distinguishing check |
|---|---|
| Selection | Keep duplicate positives in order; return witness 0 for empty input. |
| Rank | Distinguish shapes `[2,0]` and `[0,3]` and their result shapes. |
| Local loop | Establish the prefix invariant at i=0 and i=n; retain checked fold failures. |
| Sorting | Preserve both copies of 3 in `[3,-1,3,0,2]`. |
| Forest | Preserve the original root and ancestry; reject invalid indices and a non-root cycle. |
| File I/O | Preserve binary bytes; recover missing-file and close errors; close handles before result-allocation failure; repeat failures under a file-descriptor limit. |
| Buffer | Check empty, full, and over-capacity appends; preserve the old contents after rejection; publish only the initialized prefix; keep snapshots valid after growth and exit. |
| Region | Preserve promoted outer values and borrowed updates; reclaim repeated temporary allocations; release nested regions on early return and failure. |
| Module | Reject private members and signature mismatches; establish exports before client proofs; invalidate evidence when an imported source changes. |
