# Values and downward references

Values are independent. References pass access downward. Owned values return
upward.

## Values

Assignment, ordinary arguments, and results have value semantics. Changing a
value leaves its earlier copies unchanged. This applies to scalars, records,
products, sums, and arrays. The compiler can remove physical copies when the
observable result stays the same. `var` holds a copyable value.

| Parameter | Access | Caller value after the call |
|---|---|---|
| `x:T` | An independent owned value | Copyable value retained; affine ownership transferred |
| `x:borrow T` | Shared read access | Retained by the caller |
| `x:borrow mut T` | Exclusive read/write access | Includes completed writes |

An ordinary affine argument transfers ownership. Copyable ordinary arguments
preserve the caller's value. An ordinary parameter's binding is immutable;
use a local `var` to edit its owned value. Physical copying and address passing are
implementation choices that preserve these rules.

```text
record Pair do left:Nat,right:Nat end

fun change(pair:borrow mut Pair) do
    pair.left:=pair.right+10
end

fun main() => (result:(Pair,Pair)) do
    var pair=Pair{left=3,right=7}
    let saved=pair
    change(pair)
    return (pair,saved)
end
```

The result is `(Pair{left=17,right=7},Pair{left=3,right=7})`.

## Downward references

A borrowed parameter grants access for the call. `borrow T` permits reading;
`borrow mut T` permits reading and writing. A mutable argument must identify a
mutable location or an active mutable reference. Arguments are evaluated in
source order. Calls reject overlapping writable arguments. Passing a mutable
binding, field, product component, or array element borrows that location for
the call. For example, `increment(pair.left)` and `increment(xs[i])` need no
borrow block. A read-only argument also names a location. Bind a computed
value with `let` before lending it. Use a block to keep a reference active
across several operations.

Writes take effect when executed. Completed writes remain visible after an
abortive effect. There is no copy-back step on function return. Result values
are owned; multiple results use a product.

An explicit block grants access for that block:

```text
borrow mut pair.left as left do
    left:=left+1
end
```

The target can be a variable, record field, product field, or array element.
Use `borrow target as name do ... end` for a read-only reference. Read-only
references can overlap. A mutable reference excludes other access to its
location. Reborrowing suspends the corresponding parent access until the
inner scope ends. Distinct record fields and constant scalar indices can be
borrowed together. Dynamic element indices are checked for bounds; overlapping
or unestablished separation is rejected. Array split operations establish
separate intervals.

References can be passed to lower calls and reborrowed in inner blocks. They
cannot be returned as references, stored in ordinary values, captured by an
escaping closure, or moved into an outer continuation store. These are
second-class references: their access cannot outlive the owner.

Reading a reference produces its value. `let saved=reference` and
`return reference` therefore produce owned values with normal value semantics.
The reference itself stays within its borrow. A returned function can accept
borrowed parameters in future calls; it cannot retain the current borrow.
`let borrow` permits a local helper to use references within their scope.

## Containers and checks

`Buffer[T]` adds capacity and initialized length. `MutSlice[T]` describes an
initialized interval. Their borrowed parameters obey the same downward
lifetime rule. Their parameter spellings are `borrow mut Buffer[T]`,
`borrow mut MutSlice[T]`, and `borrow mut Store[T]`. These container permissions
require `mut`; the earlier spelling without it is rejected. Read-only general
references borrow owned values, including container snapshots.

[Buffer operations](buffers.md) manage storage.
[Slice operations](buffer-views.md) expose and split intervals. The earlier
`mutView` and `bufferView` forms remain available for interval access.

A write keeps the value's type and shape. Record field access respects module
visibility. Replace a record with declared invariants through a checked
constructor; direct mutable field access to that record is rejected. Mutable
value references require copyable values. Read-only references also
accept affine values. They can inspect shape or copyable fields, and can be
forwarded to another reader. Copying a value from a reference requires `Copy`.
These rules apply to named functions, lambdas, and function types. See
[affine values](affine-values.md).

Bounds, shape, arithmetic, allocation, and budget checks remain enabled.
Borrowing supplies access permission. Preconditions and postconditions describe
values and state changes. `old(e)` denotes the call's entry value.

See [the example](../examples/second_class_references.l),
[call contracts](borrowed-contracts.md), and
[native storage](native-memory.md) for details.
