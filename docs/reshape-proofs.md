# Row-major reshape proofs

`reshape(shape,input)` takes a vector and returns an array of the specified
fixed rank. Shape entries are constants or stable Nat values. The product of
the output dimensions must equal the input length. The empty shape has product
one: `reshape([],[7])` contains one element, observed at Unit index `()`.
Any zero dimension gives an empty array and requires an empty input.

The verifier maps each output coordinate to the original vector in row-major
order. For dimensions `[a,b,c]`, the offset is `((i*b)+j)*c+k`:

```text
reshape([2,3,4],input)[i,j,k] == input[i*12+j*4+k]
```

Each coordinate must satisfy its own output-axis bound. Thus `[0,3]` is invalid
for shape `[2,3]`, even though its flattened offset 3 is valid in the source
vector. The verifier checks these source bounds before it uses value rewrites.
An identity reshape can normalize to its input only as a value equation.

The domain rule separately checks shape expressions, all input expressions,
and the element-count equality. A self-equality of two invalid reshapes remains
unproved. I64 overflow, division by zero, and other eager input failures retain
their source obligations. A zero output axis does not suppress input evaluation.
Required runtime checks and allocations remain in both backends. Tests check
the exact cumulative element-budget boundary for an identity reshape.

## Coordinates and composition

The scalar rule for array observations can establish that two reads of the
same array are equal by proving their indices equal. This permits different
linear expressions for the same row-major offset. It keeps the array model
outside the scalar SMT query. Reads of different arrays require separate
evidence. Source bounds remain independent of coordinate equality.

Reshape coordinates compose with the [axis permutation rules](axis-permutations.md).
Type inference also maps an expected output shape back to the input of
`transpose` or `permuteAxes`. This supports nested named calls such as
`transpose(matrix(input))` when the input and output shapes differ.

Constant dimensions and linear symbolic stride equations use the existing
proof and scalar rules. General nonlinear arithmetic can leave an obligation
unproved. This rule adds no nonlinear solver or general inverse reshape model.
Array-valued index collections retain ordinary vector gather semantics.

## Evidence and validation

[reshape_laws.l](../stdlib/reshape_laws.l) exports the bounded row-major relation
for a two-by-three matrix. [reshape_proofs.l](../examples/reshape_proofs.l)
imports that theorem, verifies an I64 matrix constructor, and transposes its
result in a native entry point.

Reports use [the current rules](implementation-status.md#proof-rules) and declare `trusted row-major reshape rules`, including
source equations that normalize to identities. Imported theorems retain their
dependencies. Replay checks source and rule identity and reruns the trusted
verifier. `certificate_checked` remains false.

Tests independently enumerate three-dimensional coordinates in storage order
and compare each observed value and proof result. They also check wrong stride
order, each output boundary, element-count mismatches, rank zero, all zero-axis
positions, linear symbolic dimensions, missing size premises, I64 and eager
failure domains, nested-call shape inference, CLI admission, stale replay,
allocation budgets, and ASan/UBSan native execution.
