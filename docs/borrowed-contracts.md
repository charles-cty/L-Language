# Borrowed state contracts

Named functions can specify the entry and exit states of exclusive buffer and
slice parameters. The checker uses the existing `requires`, `ensures`, and
`old(...)` syntax:

```text
fun appendOne(output:borrow mut Buffer[Nat],value:Nat)
    requires bufferLength(output)<bufferCapacity(output)
    ensures bufferValues(output)==concat(old(bufferValues(output)),[value])
    ensures bufferCapacity(output)==old(bufferCapacity(output))
do
    assert tryAppend(output,[value])
end

fun put(view:borrow mut MutSlice[Nat],index:Nat,value:Nat)
    requires index<viewLength(view)
    ensures values(view)==update(old(values(view)),index,value)
do
    viewWrite(view,index,value)
end
```

Each postcondition describes normal completion. Checked allocation failures
and abortive effects keep their existing cleanup paths. Contracts do not
promise that allocation succeeds.

## Entry snapshots and domains

At function entry, a buffer has a symbolic capacity and initialized contents,
with `bufferLength(b)<=bufferCapacity(b)`. A slice has symbolic contents and a
fixed length. `old(e)` observes this entry state, including when `e` reads a
slice element or takes a logical snapshot. Later mutation cannot change it.

`bufferValues`, `bufferLength`, `bufferCapacity`, `values`, `viewLength`, and
slice indexing are permitted in specifications. Observations in specifications
use logical values. Their executable forms retain their runtime allocation
and bounds checks. Mutations remain excluded from specifications.

The verifier checks the domain of the complete source expression. For example,
`old(view[0])==old(view[0])` still requires a nonempty entry slice. The equality
cannot erase that requirement. A postcondition that uses
`update(old(values(view)),index,value)` must also establish its index bounds.
Functions that return `()` check their postconditions at an implicit return
as well as at each explicit return.

## Calls and frames

All operands complete in source order before the call begins. Ordinary value
arguments retain the values they produced. Borrowed arguments identify the
resources in the state after operand evaluation. The callee's `old(...)`
snapshot uses that state. A mutation in a later operand therefore precedes the
callee's entry snapshot.

The verifier checks borrowed-call preconditions against the current state,
including their expression domains. Entry preconditions of the caller refer
to its original state. A mutation cannot reuse them as claims about a later
state. `check`, `run`, normal builds, and development builds enforce the same
call-admission decision.

After a call, the verifier creates new symbolic states for the passed
resources. It preserves slice lengths and the contents outside their borrowed
intervals. Buffers that were not passed retain their state. Split-tree SCI
checks establish which parameters are disjoint. Frame checks support both
constant intervals and scalar arithmetic proofs of symbolic separation.

A function's postconditions become available only after its generated proof
obligations pass. Established content equalities can replace a fresh exit
contents variable. This allows a caller to prove a snapshot's exact value and
to use it at later calls. Contracts that omit capacity preservation leave the
exit capacity unknown, even when the implementation happens to preserve it.
Unproved contracts leave the passed resource state unknown. The caller cannot
use them to justify a later call or a functional result.

Module signatures support these contracts with renamed parameter bindings.
The caller uses the established exported contract through the existing module
interface. The same checked descriptors execute in the interpreter and C
backend; this feature adds proof metadata and keeps the runtime guards.

## Supported boundary

Higher-order operations and effectful quantifiers that the
symbolic execution path cannot inspect still invalidate tracked state conservatively.
Pure quantifier observations preserve tracked state and support
[pointwise postconditions](pointwise-proofs.md).
Named calls with Reader or external effects also invalidate the wider state
before their explicit borrowed postconditions are applied. Fail-only calls
retain the disjoint resource frames. [Failure contracts](failure-contracts.md)
propagate established buffer/slice exit states to fixed Fail handlers.
[Result and sum matches](match-proofs.md) preserve separate branch states
and check branch-local borrowed/value calls against their current premises.
A borrowed call with preconditions inside an uninspected expression remains
rejected. A call without resource parameters cannot mutate caller-owned
resources through ordinary value parameters; declared effects still apply.

General handler protocols, exceptional external protocols, resource transfer,
escaping resource captures, region/interval binders and general array
induction need further rules. [Borrowed arrows](borrowed-arrows.md#effects-and-verification)
support known pure lambdas. Unknown callbacks preserve the disjoint frame
without promising specific updates.

Reports use [the current rules](vcgen.md#proof-rules). They list established callee contracts, buffer-state
rules, and scalar solver dependencies. Replay reruns the trusted verifier and
rejects older rule versions. VC generation, state transitions, frame rules,
the solver, SCI, primitive implementations, lowering, and cleanup remain in
the trusted base. Reports retain `certificate_checked: false`.

Run [borrowed_contracts.l](../examples/borrowed_contracts.l):

```sh
dune exec lc -- prove examples/borrowed_contracts.l --json _build/borrowed-contracts.json
dune exec lc -- replay examples/borrowed_contracts.l -o _build/borrowed-contracts.json
dune exec lc -- run examples/borrowed_contracts.l
dune exec lc -- build examples/borrowed_contracts.l --sanitize -o _build/borrowed-contracts
_build/borrowed-contracts
```

[borrowed_contracts.ml](../tests/borrowed_contracts.ml) checks entry snapshots,
normal exit contracts, repeated calls, operand order, untouched buffers,
constant and symbolic slice frames, empty slices, false and unproved
contracts, state-dependent admission, expression domains, module renaming,
replay, native execution with ASan/UBSan, and an independent relative-index
model. The wider state tests remain in
[buffer_contracts.ml](../tests/buffer_contracts.ml).
