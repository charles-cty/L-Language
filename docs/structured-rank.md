# Structured rank results

Literal rank callbacks can return products, records, Result and sum values,
and arrays of these values. The verifier uses the existing cell/frame lifting
rule, retains every source callback domain, and checks field and payload shapes
through the recursive constructor rules.

```text
record Row do count:Nat,data:Array[I64,3] end

fun rows[m:Nat](input:Array[I64,m,3]) => (result:Array[Row,m])
    ensures forall i in iota(m). result[i].count==3
    ensures forall i in iota(m). forall j in iota(3).
        result[i].data[j]==input[i,j]
do
    return rank(fun(cell:Array[I64,3])=>Row{count=size(cell),data=cell},1)(input)
end
```

Each output element is one record. Its `data` field is an independent array
value. The field's length does not become an axis of the outer record array.
When the callback directly returns an array, its axes follow the frame axes,
as in the existing array-result lifting rule. This also applies when that
array contains records.

[structured_rank_laws.l](../stdlib/structured_rank_laws.l) proves a record-pair
equation for two arguments with cell rank zero. The scalar offset has an empty
frame and replicates over the input frame. [structured_rank.l](../examples/structured_rank.l)
imports that theorem and verifies the complete row-record field relation.

## Input and result domains

Rank-zero input elements can be records, products, sums, Result values, or
nested arrays. A structured scalar argument has an empty frame and replicates
like a numeric scalar. Each nonempty frame must match the common frame. Cell
shape premises remain separate from these frame equations.

For a nested array element at cell rank zero, its declared callback parameter
shape must hold at each executed frame position. An input typed as `Array[Bytes,n]`
does not by itself establish that each vector has length two. A bounded length
premise can establish the required two-element cell interface.

The verifier checks all eager fields and active payloads of every executed
callback. Observing one output field or the output size cannot hide a divide
by zero, intermediate I64 overflow, or mismatched field shape elsewhere in a
cell. A record whose field is empty still executes the field expression.
An empty result cell retains the callback's source failures.

An empty frame extent makes no callback calls. A frame with no axes invokes
the callback once and returns its non-array result directly. A rank-zero array
input supplies its single element in that case. These distinctions preserve
the existing runtime allocation, shape, failure, and cleanup rules.

## Result type context

An immediate rank lambda receives its declared input-cell types before its
body is checked. After input frames are known, an expected output type can
provide its structured result-cell context. This permits Result construction
such as `rank(fun(x:I64)=>Ok(x),0)(input)` under an expected array of Result
values. Array-result contexts remove the known frame axes before checking the
cell result. Scalar and rank-zero array results keep their existing distinction.
Stored ranked values retain their explicitly declared callback interfaces.

The accepted proof fragment uses finite value types.
[Callback rank proofs](callback-rank.md) also use function parameters and stored
ranked values with complete bounded behavior contracts. Function-valued fields,
general polymorphic rank binders, and unresolved result shapes retain conservative obligations.
Execution still uses the ordinary interpreter and native rank implementations.
These value proofs add no callback fusion or allocation optimization.

## Evidence and tests

Reports use [the current rules](implementation-status.md#proof-rules), `trusted rank cell rules`, and the applicable value
structure, constructor, theorem, and solver dependencies. Replay checks source
and rule identity and reruns the trusted verifier. `certificate_checked` remains
false.

Tests cover records, products, Result/sum payloads, array-valued record fields,
arrays of records returned as cells, multiple arguments, replicated structured
scalars, rank-zero inputs, empty frames and cells, hidden field failures,
intermediate overflow, input and result shapes, replay, and all CLI modes.
Independent row-partition and rectangular models compare interpreted values,
including zero rows and zero cell widths. Native cases use ASan/UBSan and check
cleanup after a later callback fails.
