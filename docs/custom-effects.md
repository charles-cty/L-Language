# User-defined effect interfaces

The implicit prelude supplies `Reader[A]`, `Fail[E]`, and `FileSystem` as
ordinary effect declarations. They share the same nominal capability and
operation protocol as user declarations, including the bidirectional check
on type arguments. See the [default host instance](#default-host-instance)
for the injectable file protocol.

A source declaration introduces a nominal effect family with zero or more
type parameters and one or more operations.

An operation declares its request and result types, such as `ask: A -> A` or
`stop: E -> !`. Resumption annotations on operation declarations are rejected.
The result type `!` means the operation cannot return normally; any other
result type specifies the value supplied when resuming. Continuation usage is uniformly affine (at most once). Operation predicates
can constrain request payloads and resumption values. A family may also
declare a scalar state shared by its operations. See [operation contracts](failure-contracts.md)
and [stateful handlers](handler-contracts.md).

```text
effect Ask[A] do
    ask: A -> A
end

effect Stop[E] do
    stop: E -> !
end

effect Service[A] do
    read: () -> A
    adjust: A -> A
    stop: A -> !
end

effect Exchange[Request,Response,Error] do
    query: Request -> Response
    stop: Error -> !
end

effect Marker do
    mark: () -> Nat
end
```

The request and response can use scalar, array, record, sum, Result, product,
and pure function value types under the ordinary type rules. Ordinary values cannot
contain resource permissions. A product request accepts one product or
a comma-separated list of its fields. `()` requests can omit the argument.
An operation can take or return a function value using `fn(...) -> T`, as in
`apply: (fn(Nat) -> Nat) -> Nat`.
An abortive operation declares `-> !`. A function that always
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
        ask(input)=>resume(input+7)
    end
end
```

The result is 26. This clause resumes its continuation in tail position.
A clause can instead discard the continuation, or resume once and then continue
computing. Its request binder is local to the clause. The normal return clause
runs after the handled body completes.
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
once. Resumable and abortive operations can belong to the same family:

```text
handle service:Service[Nat] in
    perform service.stop(perform service.adjust(perform service.read()))
with
    return value=>value
    stop(error)=>error+1
    adjust(value)=>resume(value+7)
    read()=>resume(19)
end
```

The result is 27. The abortive `stop` clause skips the return clause. A resumable
clause and an abortive clause both return the handler's result type.
The argument to `resume` has the operation's declared response type. Sibling
clauses and the return clause have separate local binders. The installed
instance is available only in the handled body.

The parser and checker reject empty families, duplicate operations, missing
or duplicate clauses, the wrong operation, a missing non-unit request binder,
wrong request or response types, explicit continuation names, and resumption
from an abortive clause. Continuations cannot be saved, duplicated, returned,
or consumed more than once on an execution path. Non-tail resumption is
supported. Operations and handler installation remain unavailable in
specifications.

## Non-tail and discarded resumptions

```text
effect Ask do ask: () -> Nat end
fun main() => (r:Nat) do
    return handle e:Ask in perform e.ask()+2 with
        return x=>x*3
        ask()=>resume(5)+1
    end
end
```

This returns 22: `resume(5)` runs the rest of the handled computation and its
return clause, producing 21; the operation clause then adds 1. Replacing the
operation clause with `ask()=>7` discards the continuation and returns 7.
`!` supplies no continuation. A different result type does not promise that
a value will be returned: its continuation may be discarded or execution may fail.
`resume(value)` is the only resumption syntax. It refers to the lexically nearest
operation clause, and is unavailable if that clause's operation returns `!`;
an abortive clause cannot access an outer continuation. Nested operation clauses
have their own resume scope. Continuations cannot be named or used as ordinary
function values. Both named handler binders and named resumptions are rejected.
Operation declarations have no resumption clause; the old grade syntax is also
rejected.

Tail resumptions are identified from control position, including branches and
return statements. They transfer control to the captured computation and discard
the clause activation; they do not retain a return continuation for the clause.
Non-tail resumptions retain that continuation until the resumed computation
returns. Abandoning either path releases its owned resources.

## Borrowed requests

```text
effect Edit do put:borrow Buffer[Nat] -> () end

fun clear(b:borrow Buffer[Nat]) do
    handle e:Edit in perform e.put(b) with
        return x=>x
        put(x)=>resume(bufferTruncate(x,0))
    end
end
```

A direct request can lend a buffer or a mutable slice. The clause receives
exclusive access through its binder. A tail resumption restores access
to the suspended computation with the updated state. Abortive operations,
borrowed responses, non-tail use and reentry that can access the original
permission are rejected. The permission cannot escape through an ordinary
payload. See [scoped access](borrowed-arrows.md#scoped-resource-bindings).

## Default host instance

A call to a function using the default `files` label supplies the lexical
`FileSystem` instance, including through intermediate functions. If none
is installed, the host implements the operations. A function value retains
the evidence it captured when created, even under another installation.
The same convention is used by separately compiled functions. Explicit
instance parameters remain available to pass a different instance.

The [prelude](../stdlib/prelude.l) declares `read`, `write`, `tryRead` and
`tryWrite`. This example returns `[7]` without opening a file.

```text
fun fetch() => (r:Bytes) effects {files,div,trap} do
    return perform files.read("ignored")
end

fun main() => (r:Bytes) do
    return handle files:FileSystem in fetch() with
        return x=>x
        read(path)=>resume([7])
        write(request)=>resume(())
        tryRead(path)=>resume(Ok([7]))
        tryWrite(request)=>resume(Ok(()))
    end
end
```

For a product request, `perform files.write(path,bytes)` passes a single
pair, just like `perform files.write((path,bytes))`. The clause binds that
pair as `request`. The same syntax applies to user-defined operations.

Elaboration resolves the function and arrow rows, then adds an implicit
instance parameter where the default capability is required. The caller
supplies the in-scope instance. A local installation cannot escape its
lifetime. The [host adapter](../lib/host.ml) connects the default operations
to the runtime, which checks paths, byte ranges and budgets and closes the
file even on failure. An I/O failure can leave a partial write.

## Safety and execution

Function position and request operands retain source evaluation order. An
operand failure occurs before dispatch. The requesting function checks request
shapes, and the clause checks its declared request type. Both interfaces check
the response before the original computation uses it.

The interpreter executes clauses through its trampoline. Native
clauses receive a scoped evidence descriptor and a request LValue. Their captures
refer to the enclosing live bindings; they can observe current mutable values
and resources. The request binder is an explicit clause parameter rather than
a captured outer binding. A value closure may capture a scoped instance when
its arrow effect row retains that instance and the closure stays within its
lifetime.

The native backend stores one descriptor per operation in its owning activation.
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

The verifier checks request preconditions and handler response guarantees.
An abstract request uses a fresh response constrained by its protocol and a
state constrained by its footprint. Function summaries use
`on instance.operation(payload) ensures P` for outgoing requests. This covers
abortive payloads and exit states as well as resumable requests. Protocols over
multiple requests require additional rules. [Operation contracts](failure-contracts.md)

Reports use [the current rules](vcgen.md#proof-rules) and list `effect_interfaces` with family names,
ordered `type_parameters`, operations, and resumption protocols. Replay checks
source and rule versions and reruns the trusted verifier.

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
Region parameters and escaping continuations are unsupported. Multi-shot
resumption is rejected by the affine discipline. See [effect rows](effect-rows.md)
for polymorphic arrow effects and per-call instantiation.
