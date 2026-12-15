# User-defined effect interfaces

A source declaration introduces a nominal effect family with zero or more
type parameters and one or more operations:

```text
effect Ask[A] do
    ask: A -> A resume tail_once
end

effect Stop[E] do
    stop: E -> ! resume never
end

effect Service[A] do
    read: () -> A resume tail_once
    adjust: A -> A resume tail_once
    stop: A -> ! resume never
end

effect Exchange[Request,Response,Error] do
    query: Request -> Response resume tail_once
    stop: Error -> ! resume never
end

effect Marker do
    mark: () -> Nat resume tail_once
end
```

The request and response can use scalar, array, record, sum, Result, product,
and pure function value types under the ordinary type rules. They cannot
contain resource permissions. A product is one request value, so its operation
call passes a product argument. `()` requests can omit the argument.
An operation can take or return a function value using `fn(...) -> T`, as in
`apply: (fn(Nat) -> Nat) -> Nat resume tail_once`.
An abortive operation declares `-> ! resume never`. A function that always
exits through such an operation can declare `=> (r:!)`. Dependent response
types need further rules.

All type arguments remain part of the ordered instance interface, including
parameters that no operation uses. Different families retain different nominal
identities, including families with identical operation types.

## Type arguments and generic calls

An installation supplies one value type for each declared parameter:
`handle service:Exchange[Nat,String,Bytes] in ...`. Types can include products,
arrays, records, sums, Result values, and pure arrows. Each operation receives
the corresponding substitution for its request and response. Type arguments
cannot contain resource permissions, including unused parameters.
Missing, extra, duplicate, unknown, or incorrectly ordered arguments are rejected
under the ordinary type rules. Built-in type names cannot be parameter names.

A nullary family can omit brackets in its declaration and applications:
`effect Marker do ... end`, `service:Marker`, and
`handle service:Marker in ...`. Empty brackets denote the same zero-argument
application. Reader and Fail each retain one type argument and their fixed
standard operation signatures.

Functions can infer all family type arguments from an explicitly forwarded
instance, including arguments absent from their value parameters and result:

```text
fun request[A,B,E,service:Exchange[A,B,E]](input:A) => (result:B)
    effects {service}
do
    return perform service.query(input)
end
```

The body is checked once with rigid `A`, `B`, and `E`. Each call gets fresh
inference variables; the supplied instance and ordinary value context constrain
them. Runtime instance arguments forward the existing identity. They cannot
exchange request and response types or erase an unused type argument.
An unconstrained type parameter grants no structural equality operation.

Module signatures can rename both function type binders and instance binders.
An exported family resolves its parameter names in its own type scope. Other
named request and response types must be public. Dimensioned array arguments
keep their call/handler shape checks. A function dimension still needs an
ordinary stored array witness; an effect instance supplies no such value witness.

## Requests and handlers

```text
fun request[service:Ask[Nat]](value:Nat) => (result:Nat)
    effects {service}
do
    return perform service.ask(value)
end

fun main() => (result:Nat) do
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
are skipped. A unit request can use `operation()` or bind the unit value
explicitly.

An installation covers every declared operation exactly once. Clause order
can differ from declaration order. Each operation has its own request binder,
response type, and resumption protocol. All operations share the installed
instance identity, including when a function receives that instance more than
once. Tail-once and abortive operations can belong to the same family:

```text
handle service:Service[Nat] in
    perform service.stop(perform service.adjust(perform service.read()))
with
    return value=>value
    stop(error)=>error+1
    adjust(value) resume k=>resume k(value+7)
    read() resume k=>resume k(19)
end
```

The result is 27. The abortive `stop` clause skips the return clause. A resumable
clause returns its declared response type; an abortive clause returns the
handler's result type. Sibling clauses and the return clause have separate
local binders. The installed instance is available only in the handled body.

The parser and checker reject empty families, duplicate operations, missing
or duplicate clauses, the wrong operation, wrong protocol, missing
non-unit request binder, wrong request or response type, and resumption of a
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

The native backend stores one descriptor per operation in a scoped stack array.
An instance argument forwards the whole array. Requests select the declaration
ordinal by operation name; handler clause order does not select the ordinal.
Abortive propagation checks the selected descriptor before it enters that
operation's clause. The existing compiler frame limit applies to descriptor
arrays and captures.

The SCI call check includes the union of all resumable clauses' captures in
each installed family, including clauses that a particular callee does not
request. A clause that reads a buffer cannot run through a call that exclusively borrows that same
buffer. Unknown resumable capture footprints are rejected for borrowed calls.

Abortive requests copy their payload into the target handler's destination
before discarding nested scopes. Intermediate calls release arenas and restore
borrows through the existing cleanup path. Payload arrays, strings, and other
values remain valid after their construction regions have exited. Abortive unit
requests use the same path even when the clause has no argument binder. Runtime bounds,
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
snapshots. Clauses match escaping failure payload types across all abortive
operations, including mixed families. Operations with the same payload type
share those failure clauses. Call summaries consider every operation in a
declared instance row. General operation trace protocols and higher-order
handler contracts remain open.

Reports use [the current rules](implementation-status.md#proof-rules) and list `effect_interfaces` with family names,
ordered `type_parameters`, operations, and resumption protocols. Replay checks
source and rule versions and reruns the trusted verifier. Certificate checking and Lean/Rocq
mechanization remain deferred.

Run [custom_effects.l](../examples/custom_effects.l):

```sh
dune exec lc -- prove examples/custom_effects.l --json _build/custom-effects.json
dune exec lc -- replay examples/custom_effects.l -o _build/custom-effects.json
dune exec lc -- build examples/custom_effects.l --sanitize -o _build/custom-effects
_build/custom-effects
```

The [multi-operation example](../examples/multi_effects.l) forwards a mixed
family across a call and prints 27. Use the same commands with
`examples/multi_effects.l` as the input path.
The [generic-family example](../examples/generic_effects.l) combines a nullary
marker family with a three-parameter service and prints `(19,"response")`.

[custom_effects.ml](../tests/custom_effects.ml) checks request/response types,
unit and product requests, nested identities and forwarding, shape failure
boundaries, argument failures, normal and abortive borrowed state, payload
lifetime, protocol and capture rejection, module visibility and conformance,
analysis facts, CLI proof use, replay, and ASan/UBSan native execution. Structured
signed inputs compare nested routing and repeated requests with independent
arithmetic models. [multi_effects.ml](../tests/multi_effects.ml) adds mixed
protocols, multiple abortive payload types, all-clause SCI checks, secondary
operation shape guards, reversed clause order, module exports, and independent
asymmetric routing models. [generic_effects.ml](../tests/generic_effects.ml)
checks nullary and multiple-parameter declarations, generic forwarding,
nominal and unused-argument identity, mixed requests/failures, empty and fixed
shapes, wrong contracts, module renaming/visibility, replay, and ASan/UBSan.
Region parameters, polymorphic effect rows, and escaping or multi-shot
resumptions need further source, resource, and execution rules.
