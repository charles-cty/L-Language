# User-defined effect interfaces

A source declaration can introduce a nominal effect family with one type
parameter and one operation:

```text
effect Ask[A] do
    ask: A -> A resume tail_once
end

effect Stop[E] do
    stop: E -> Never resume never
end
```

The request and response can use scalar, array, record, sum, Result, product,
and pure function value types under the ordinary type rules. They cannot
contain resource permissions. A product is one request value, so its operation
call passes a product argument. `Unit` requests can omit the argument.
Dependent response types need further rules.

The type parameter remains part of the instance interface even when the
operation does not use it. Different families retain different nominal
identities, including families with identical operation types.

## Requests and handlers

```text
fn request[service:Ask[Nat]](value:Nat) returns(result:Nat)
    effects {service}
do
    return perform service.ask(value)
end

fn main() returns(result:Nat) do
    return handle service:Ask[Nat] in
        request[service](19)
    with
        return value=>value
        ask(input) resume k=>resume k(input+7)
    end
end
```

The result is 26. A tail-once clause computes its response and resumes its own
continuation once, directly in tail position. Its request binder is local to
the clause. The normal return clause runs after the handled body completes.
The clause executes in the surrounding scope and can request an outer instance.
Repeated requests restore the suspended handler stack. Each installation has a
fresh identity. Explicit instance arguments forward that identity across calls.

An abortive clause has no resumption:

```text
handle errors:Stop[Nat] in
    perform errors.stop(19)
with
    return value=>0
    stop(error)=>error+1
end
```

The result is 20. The rest of the suspended computation and its return clause
are skipped. A Unit request can use `operation()` with no binder. An explicit
Unit binder can also be supplied.

The parser and checker reject the wrong operation, wrong protocol, missing
non-Unit request binder, wrong request or response type, and resumption of a
different continuation. Continuations cannot be saved, duplicated, returned,
or used in a non-tail position. Operations and handler installation remain
unavailable in specifications.

## Safety and execution

Function position and request operands retain source evaluation order. An
operand failure occurs before dispatch. The requesting function checks request
shapes, and the clause checks its declared request type. Both interfaces check
the response before the original computation uses it.

The interpreter executes clauses through its trampoline. Native tail-once
clauses receive a scoped evidence descriptor and a request LValue. Their captures
refer to the enclosing live bindings; they can observe current mutable values
and resources. The request binder is an explicit clause parameter rather than
a captured outer binding. An escaping closure still cannot capture capabilities.

The SCI call check includes captures of every resumable family. A clause that
reads a buffer cannot run through a call that exclusively borrows that same
buffer. Unknown resumable capture footprints are rejected for borrowed calls.

Abortive requests copy their payload into the target handler's destination
before discarding nested scopes. Intermediate calls release arenas and restore
borrows through the existing cleanup path. Payload arrays, strings, and other
values remain valid after their construction regions have exited. Unit aborts
use the same path even when the clause has no argument binder. Runtime bounds,
allocation, arithmetic, call-depth, copy-depth, and stack guards remain enabled.

## Modules, analysis, and proofs

`export effect Ask[A] do ... end` publishes an effect interface from a module.
Public request and response types must use public named types. Clients use
`handle service:Alias::Ask[Nat] in ...`. Private families cannot occur in public
function signatures. Instance parameter names can differ across a signature
and implementation; the operation family and payload interface must agree.
Existing effect-row subset refinement applies.

The relational projection emits the ordinary `InstanceParameter`,
`InstanceActual`, `EffectRequest`, and `Handler` facts. Call substitution and
handled-request propagation use instance identities for custom families as for
Reader and Fail. No runtime request enumeration is used for analysis.

The verifier inspects direct handlers and retains fresh arbitrary response
symbols for open resumable requests. It generalizes normal and failure call
summaries to the declared protocol. Existing `fails error:E ensures P` clauses
also describe custom abortive exits, including borrowed exit states and entry
snapshots. Clauses still match escaping failure payload types. General
operation trace protocols and higher-order handler contracts remain open.

Reports use `l-rules-29` and list `effect_interfaces` with family names,
operations, and resumption protocols. Replay checks source and rule versions
and reruns the trusted verifier. Certificate checking and Lean/Rocq
mechanization remain deferred.

Run [custom_effects.l](../examples/custom_effects.l):

```sh
dune exec lc -- prove examples/custom_effects.l --json _build/custom-effects.json
dune exec lc -- replay examples/custom_effects.l -o _build/custom-effects.json
dune exec lc -- build examples/custom_effects.l --sanitize -o _build/custom-effects
_build/custom-effects
```

[custom_effects.ml](../tests/custom_effects.ml) checks request/response types,
Unit and product requests, nested identities and forwarding, shape failure
boundaries, argument failures, normal and abortive borrowed state, payload
lifetime, protocol and capture rejection, module visibility and conformance,
analysis facts, CLI proof use, replay, and ASan/UBSan native execution. Structured
signed inputs compare nested routing and repeated requests with independent
arithmetic models. Multiple operations per family, multiple type parameters,
polymorphic effect rows, and escaping or multi-shot resumptions need further
source, resource, and execution rules.
