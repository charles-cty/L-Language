# Stateful operation protocols and handler answers

[Store](../examples/protocol_state.l) separates two claims. A client that writes
`n` and reads it back gets `n` on normal return. A particular handler keeps its
cell and its answers within a bound.

```text
effect Store state cell:Nat do
    put: Nat -> ()
        requires (n) n <= 100
        resumes (n, unit) cell == n
        modifies {}
    get: () -> Nat
        resumes (unit, v) v == old(cell) and cell == old(cell)
        modifies {}
end

fun roundTrip[s:Store](n:Nat) => (out:Nat) effects {s}
    requires n <= 100
    ensures out == n
do
    perform s.put(n)
    return perform s.get()
end
```

The family declares a logical state per instance. The verifier starts
`roundTrip` with an arbitrary value for that state. If `put` resumes, its
new value is `n`. At the next dispatch `old(cell)` denotes that value.
The response of `get` must therefore equal `n`. This proof needs no
implementation of either operation.

```text
handle s:Store state current = 0
    invariant current <= 100
    ensures (answer) answer <= 100
in roundTrip[s](7) with
    return x => x
    put(n, k) => do current := n return k(()) end
    get(k) => k(current)
end
```

Each installation evaluates its initializer once in the surrounding scope
and allocates a fresh private variable. The variable implements the logical
state directly. It is visible in the annotations, operation clauses and
return clause. The handled computation has access to the instance through
`s`. It cannot name the private variable. Both backends use the ordinary
local variable and handler semantics. Proof annotations are erased.

A family can declare one `Nat`, `Integer`, `I64` or `Bool` state variable.
The usual backend restrictions on `Integer` apply. An installation supplies
state exactly when its family declares state. Any handler can supply zero or
more invariants and an optional answer predicate. These predicates can use
immutable data, the private variable and pure expressions such as arithmetic,
comparisons and array observations. The answer binder is local to its predicate.
The applicable [resource footprint](failure-contracts.md#requests-and-responses)
protects enclosing resources. A clause with `modifies {}` can update its own
private variable.

## Proof obligations

| Control point | What the verifier checks or assumes |
| --- | --- |
| Installation | Prove each invariant for the initial state. |
| Request | Prove `requires` after evaluating the operands. For an escaping request also prove every matching function `on` clause. |
| Abstract dispatch | Consider an arbitrary legal request, assume the invariant and use established request facts. Check the selected clause even if the operation has no predicates. |
| Each `k(b)` | Prove the invariant and `resumes` for the payload, the state at dispatch, `b` and the current state. Resume with the handler reinstalled. |
| Normal return | Check the return clause. Its result must establish the invariant and the answer predicate. |
| Abortive operation or discarded continuation | Check the operation clause's own answer. There is no response obligation on this path. |
| Non-tail resumption | Check the suffix after the continuation returns. The suffix must establish the invariant and answer predicate again. |

Each predicate has definedness obligations. In an operation's `resumes`,
`old` refers to dispatch. In a function's `on`, it refers to function entry.
All response promises are conditional on resumption. An operation with result
`!` has no response path. A resumable clause can also discard the continuation.

In `k(value)`, the argument has the operation's response type. The call
returns the **handler's answer type**. A response predicate, private state,
invariant or answer predicate requires a direct call to the binder. The
verifier follows it through the return or operation clause. At an abstract
non-tail resumption it uses a fresh answer and fresh mutable state. The suffix
can assume the invariant and answer predicate because every way to produce
that answer must establish both. With no predicate the answer is unconstrained
apart from its type. These rules preserve the affine restriction of at most
one resumption on each path.

## Precision and separate verification

An `on` predicate holds for every matching escape, including when there are
zero requests. It supplies no occurrence or order guarantee. An operation
response of five and a function postcondition of five still allow the function
to return five without making any request. In the [forwarding test](../tests/effect_protocols/answer_summary.l)
that distinction changes the answer from 22 to 21. For a verified local
function consisting of a single resumable `return perform` on an installed
instance with simple operands, the verifier can follow the exact request and
its identity continuation. A client of a separate module relies on the
published contract. Protocol state and operation predicates are part of
interface matching, up to renaming binders.

Two formal instances can denote the same installation. An abstract response
invalidates earlier state versions for potential aliases before applying
the response predicate to the new version. Loops and unknown calls can
also lose state facts. An unknown borrowed request needs a concrete resource
to justify the permission transfer. These conservative checks can leave true
claims unproved. The language does not infer general traces, liveness or
request counts. For a local single-use protocol a Boolean state can express
a request precondition `not used` and a response guarantee `used`.

The [VC generator](vcgen.md) passes pure predicates over these snapshots to
the rewrite rules and SMT solver. Effectful computations retain their
evaluation order. [Regression tests](../tests/effect_protocols.ml) exercise
aliasing, discarded continuations, sequential requests, invalid predicates,
replay and both execution backends.
