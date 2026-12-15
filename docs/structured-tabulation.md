# Structured tabulation proofs

`tabulate(shape,callback)` can construct products, records, Result and sum
values, and nested arrays. Literal callbacks now use the same coordinate and
domain proof rules as scalar tabulation. Observing an element substitutes its
coordinate into the callback body. Field projection, product projection,
payload matching, and nested array observations then use the existing rules.

```text
record Cell do row:Nat,column:Nat,coordinates:Array[Nat,2] end

fun grid[m:Nat,n:Nat](shape:Array[Nat,m,n]) => (result:Array[Cell,m,n])
    ensures forall i in iota(m). forall j in iota(n).
        result[i,j].row==i and result[i,j].column==j
        and result[i,j].coordinates==[i,j]
do
    return tabulate([m,n],fun(index:(Nat,Nat))=>Cell{
        row=index.0,column=index.1,coordinates=[index.0,index.1]
    })
end
```

[structured_grid.l](../stdlib/structured_grid.l) publishes this contract through
a module signature. [structured_tabulation.l](../examples/structured_tabulation.l)
uses it for a two-by-three grid. Array axes describe the grid; each cell stores
a separate two-element coordinate vector.

## Complete callback domains

The verifier introduces one bounded Nat coordinate per output axis. It checks
the callback's complete source domain under those bounds and quantifies the
result over the frame. A proof about the first field of one element still needs
the domains of all eager fields at every executed coordinate. The same rule
retains failures in an unobserved later cell.

For example, `(7,1/0)` cannot establish that the constructed element's first
component is 7. The second component fails before the pair is complete. The
proof also retains I64 intermediate overflow and nested index bounds. No
partially constructed value can establish an erased `have` claim.

Rank zero has one unit coordinate and checks the callback once. A zero axis
gives an empty frame and no callback invocation. This can make a failing
callback irrelevant to that empty result. A zero-length nested array is still
one constructed element: its eager operands and containing record fields must
be checked whenever the outer callback executes.

## Recursive element shapes

Aggregate constructors now extract recursive shape obligations when their
declared field or payload type differs from an operand's checked shape:

- An array checks each fixed or symbolic axis. Dynamic axes accept the actual
  extent. Nested element shapes are checked at every actual element.
- Products and records check their fields independently.
- A known Result or sum constructor checks its active payload. Inactive payloads
  impose no shape requirement on that value.
- Unresolved representations and payload choices retain an unproved shape
  obligation.

Thus `Row{values=take(2,[3,7,11])}` can establish a `Array[Nat,2]` field. Replacing 2
with 1 fails the shape obligation. A later cell with a different dynamic shape
cannot be hidden by observing an earlier cell. The proof uses value equations;
source constructor domains are checked separately.

These rules keep all existing runtime checks and allocations. They add no
fusion, mutable alias, or result-storage optimization. Unknown aggregate
operations, nonliteral callbacks without adequate evidence, and general
higher-order termination remain conservative.
[Value-array extensionality](value-array-proofs.md) now proves complete
aggregate array equations through shape and recursive element checks.

[Callback tabulation](callback-tabulation.md) extends this path to stored
closures and function parameters with complete bounded coordinate contracts.

## Evidence and validation

Reports use [the current rules](implementation-status.md#proof-rules) and retain `trusted fixed-rank tabulation rules` and
the applicable constructor, proof, and solver dependencies. Module calls retain
their established public contracts. Replay reruns the trusted verifier and
rejects earlier rule versions; `certificate_checked` remains false.

Tests cover coordinate products, records with nested vectors, Result and sum
payloads, dynamic field shapes, nested arrays, rank zero, zero-axis positions,
eager field failures, later-cell failures, arithmetic overflow, per-axis bounds,
and CLI admission in every build mode. An independent nested-loop model checks
record contents for rectangular shapes, including empty axes. Native cases
use ASan/UBSan, including failure after earlier cells have been initialized.
