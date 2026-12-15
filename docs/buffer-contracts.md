# Buffer state verification

The trusted verifier tracks a scoped buffer's capacity and initialized contents
through ordinary source execution. Observations can occur in assertions and
loop invariants:

```text
fun copy[n:Nat](input:Array[Nat,n]) => (result:Array[Nat,n])
    ensures result==input
do
    buffer output:Nat capacity n do
        assert tryAppend(output,input)
        assert bufferLength(output)==n
        assert bufferLength(output)<=bufferCapacity(output)
        return bufferValues(output)
    end
end
```

An initial buffer has empty contents and the evaluated capacity. Successful
append produces the concatenation of the old contents and its input. Rejected
append preserves both capacity and contents. Reserve preserves contents and
sets capacity to the greater of its old capacity and the requested amount.
Truncation checks the requested length against the current initialized length,
keeps capacity, and changes contents to `take(length,contents)`. Its failure
edge terminates before that state change. Prior argument effects retain their
ordinary evaluation order. See [buffer reuse](buffer-reuse.md).
Each rule describes normal completion. Allocation failure retains its checked
runtime failure path.

## State, paths, and snapshots

The verifier symbolically evaluates arguments in source order. It splits the
append result into the capacity-fit and capacity-insufficient paths. Scalar
cvc5 arithmetic can resolve one path from current facts; otherwise both paths
must satisfy subsequent goals. Explicit conditionals and short-circuit Boolean
operators select their executed operands. A return such as
`(bufferLength(b),tryAppend(b,[3,7]),bufferLength(b))` observes the length before
and after the append.

`bufferLength`, `bufferCapacity`, and `bufferValues` are permitted in
specifications where their resource binding is in scope. Specification
observations denote logical state. `bufferValues` in executable code still
allocates its immutable snapshot and charges the existing element budget.
`tryAppend`, `bufferReserve`, and `bufferTruncate` remain forbidden in specifications. An
executable assertion can call them and receives ordinary proof obligations.

Snapshots retain their contents expression at the observation point. Later
appends, reserve, truncation, fills, and element writes cannot rewrite that earlier value.
View state records the root buffer, relative interval, and length. Nested
splits retain that root and update the corresponding interval of initialized
contents. Constant intervals and writes can be reduced to explicit vectors;
symbolic operations retain their structure and length rules.
Prefix fills use the existing interval frame rule. With `k<=n`, this can prove
that `drop(k,result)` equals the original suffix after filling the prefix.

No source buffer permission is copied into a logical value. The checker still
rejects aliases, escape, and parent access during a borrow. The proof model is
metadata consumed by the verifier.

## Loops and unsupported effects

Loop entry checks each invariant against the current state. The verifier then
forgets mutable scalar values and buffer state, assumes the invariants for an
arbitrary iteration, and checks preservation. Exit uses those invariants and
the negated condition. For example:

```text
buffer output:Nat capacity 3 do
    var i:Nat=0
    while i<3
        invariant i<=3
        invariant bufferLength(output)==i
        invariant bufferCapacity(output)==3
    do
        assert tryAppend(output,[7])
        i:=i+1
    end
    assert bufferLength(output)==3
end
```

The generic buffer-state invariant supplies nonnegative length/capacity and
`length <= capacity`. A loop needs its own invariants to relate the evolving
state to source values. The verifier cannot reuse pre-loop contents as the
post-loop contents.

[Content loop proofs](content-loops.md) now use array-equality length facts and
guarded pointwise consequences to prove `iota` construction and prefix copies.
The rules retain fresh states and available scalar type information at havoc.

[Borrowed state contracts](borrowed-contracts.md) extend this model across named
function calls. They create fresh states for passed resources, preserve
untouched resources and disjoint intervals, and use established postconditions.
[Fixed handlers](failure-contracts.md) and [matches](match-proofs.md) carry their
inspected branch states. Higher-order operations, unknown Reader/external
effects, and unsupported effectful quantifiers still invalidate tracked state
conservatively. General handler protocols and array induction remain open.

## Evidence and runtime checks

Proof records include `trusted buffer state rules` in the dependency list for
goals under these rules. Reports use [the current rules](implementation-status.md#proof-rules); replay rejects earlier rule
versions and reruns the trusted verifier. State transitions, expression
sequencing, domain translation, primitive implementations, and the selected
SMT backend remain trusted components. Lean/Rocq mechanization is deferred.

Expression-definedness facts preserve the complete source expression.
Simplifying a projection or length cannot erase an undefined sibling field,
payload, index, or shape requirement from a specification. Tests retain these
domain failures as unproved obligations.

Runtime shape, arithmetic, index, allocation, and cleanup checks stay enabled.
A proof of normal functional behavior does not guarantee that resources are
available. Native and interpreted executions keep the same buffer allocation
charges and initialized-prefix publication rules.

Run [buffer_contracts.l](../examples/buffer_contracts.l):

```sh
dune exec lc -- prove examples/buffer_contracts.l --json _build/buffer-contracts-proof.json
dune exec lc -- replay examples/buffer_contracts.l -o _build/buffer-contracts-proof.json
dune exec lc -- run examples/buffer_contracts.l
dune exec lc -- build examples/buffer_contracts.l --sanitize -o _build/buffer-contracts
_build/buffer-contracts
```

[buffer_contracts.ml](../tests/buffer_contracts.ml) checks successful/rejected
append, reserve, nested-view updates, state observations, short-circuit and
argument order, snapshots, capacity branches, loop invariants, false contracts,
unsupported-effect invalidation, specification domains, replay, and independent
structured state models. Module tests check established export contracts and
reject false exported copies. Native examples use ASan and UBSan.
