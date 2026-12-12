# Extensional equality for value arrays

The verifier can prove equality of arrays whose comparable elements are
products, records, Result or sum values, and nested arrays. It first proves the
outer ranks and axes equal. It then introduces valid coordinates and proves
the two element observations equal. Nested array observations repeat the same
shape and element checks.

Record and product equality reduces to equality of their fields. Known
constructors retain their field counts and nominal record identity. A source
equality already passes Core's comparable-type check. Function values and
opaque representation equality retain their source restrictions.

```text
record Point do x:Integer,y:Integer end

fn rebuild[n:Nat](points:Array[Point,n]) returns(result:Array[Point,n])
    ensures result==points
do
    return map(fn(point:Point)=>Point{y=point.y,x=point.x},points)
end
```

The reversed constructor field order has the same record value. Swapping the
field values cannot establish the equality. Empty records compare through
their zero fields; an array of empty records still has its own rank and shape.
Thus empty arrays with shapes `[0,2]` and `[0,3]` are different values.

## Array combinators and assumptions

[value_array_laws.l](../stdlib/value_array_laws.l) proves record reconstruction
and composition of two exact Integer record maps. Each array observation uses
the retained map callback and input element. The existing pure-total callback
check remains in force. The map domain rule now also retains callback input
and result shape obligations at every input position.

Result and sum equalities use exhaustive constructor cases. Each branch checks
its active payload. Nested product, record, and array fields use the same
recursive equality rules. An established record equality supplies its field
equalities, and an established array equality supplies element observations.
These facts apply to the same immutable values or state snapshots.

The scalar encoder now accepts field observations whose base can be a checked
array element, such as `points[i].x`. Observations have their declared scalar
types. Different arrays, coordinates, and field positions remain independent
unless existing proof facts relate them. The encoder uses symbolic observations
and the existing local QF_LIA queries; it adds no global record axioms.

Source domains are checked before value equality. A self-equality of arrays
whose elements overflow or divide by zero remains unproved. All eager fields
and every executed callback position keep their source obligations. Runtime
allocations, access checks, shape checks, callback restrictions, and cleanup
remain in both backends. A value equation supplies no fusion or allocation
optimization.

## Evidence and validation

[value_array_proofs.l](../examples/value_array_proofs.l) imports the checked
record law and verifies an executable I64 record reconstruction. Native
Integer execution retains its existing restriction; exact Integer arithmetic
in the imported theorems is erased.

Reports use [the current rules](implementation-status.md#proof-rules) and name
`trusted value structure and array extensionality rules` together with the
applicable primitive, theorem, and solver dependencies. Replay checks source
and rule identity and reruns the trusted verifier. `certificate_checked` remains
false.

Tests cover record/product reconstruction, nested arrays and fields, Result
and sum cases, empty records, zero axes, rank zero, matrix coordinates, field
assumptions, and I64 field bounds. Negative cases change one field, swap fields,
change shape, compare unrelated inputs, or fail during an unobserved field's
construction. Independent structured inputs compare map composition against
a separate affine model. Native record, Result, sum, empty-record, and nested
array cases use ASan/UBSan. All CLI execution modes reject an erased false claim.
