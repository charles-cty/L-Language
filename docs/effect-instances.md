# Effect instance parameters

Functions can receive Reader and Fail instances through explicit header
parameters. An effect row lists the instances the body can request:

```text
fun configuredFloor[config:Reader[I64]](value:I64) => (result:I64)
    effects { config }
do
    return max(value,perform config.get())
end

fun main() => (result:I64) do
    return handle settings:Reader[I64] in
        configuredFloor[settings](3)
    with
        return value=>value
        get()=>resume(5)
    end
end
```

Type parameters come first. Nat dimensions and instance parameters can follow
in either order. A generic failure helper can use
`fun first[A,errors:Fail[String],n:Nat](values:Array[A,n])`. Calls supply the
instances in their declaration order, for example `first[errors](values)`.
Type and dimension arguments are inferred. The bracket arguments in this
implemented call syntax contain instances only.

The parser represents a bracketed call target as an index expression. The
checker recognizes that form when the target names a declared function. An
array of function values can still use ordinary indexing and application.

## Checking and identity

An instance argument must name a bound instance. Its operation family and
payload type must match the formal instance. Payload matching participates in
generic type inference. Dimensions retain their runtime checks. Function
dimensions still need stored array witnesses in value parameters.

Every operation on a formal instance requires that instance in the function's
effect row. Forwarding an instance to another function applies the same rule.
A fresh local handler supplies and handles its own instance. The external
`files` capability retains its existing declaration and protocol.

Two instances with the same payload type keep separate identities. Passing
one instance to two Reader parameters is permitted. It makes both requests use
the same handler. Each recursive installation creates a new runtime identity,
even when the source binder is the same. Both backends select by the supplied
instance identity.

Instances remain scoped permissions. They cannot be copied into local value
aliases, returned, stored in aggregates, or captured in an escaping closure.
Functions with instance parameters must be called from L code that supplies
them. CLI entry adapters cannot create host instances. Contracts cannot perform
operations, install handlers, or pass instances. [Effect rows](effect-rows.md)
on arrows track scoped instance captures and support row parameters. Mutable
resource captures remain restricted.
[User-defined families](custom-effects.md) support multiple request/response
operations, zero or multiple type parameters, and mixed affine/abortive
protocols. Generic function type arguments can be inferred from their instances.

## Reader and Fail execution

Reader clauses may discard their continuation or resume it once, in tail or
non-tail position, using `resume(value)`. A Fail clause cannot use `resume`,
even when nested inside a resumable operation clause. The supplied response
resumes execution at the request. The return clause runs once when the handled
body returns. The operation clause runs in
the surrounding scope, so it can request an outer instance. A Fail clause
receives the error and replaces the discarded computation. It has no resumption.
Return clauses can transform a value into a Result.

Both backends evaluate operands in source order. A failure skips the rest of
the abandoned computation. Payload computation can itself fail before any
effect is dispatched. Runtime shape checks cover both the requesting function's
declared payload and the actual handler's payload.

The interpreter allocates a fresh instance ID at installation. Formal instance
bindings carry that identity across calls. A cleanup stack releases scoped
buffers and restores borrows abandoned by a Fail request. Terminal execution
failure also runs these cleanup records.

The C backend passes scoped evidence descriptors as hidden LValue parameters.
A Reader descriptor contains its clause code and references to its surrounding
bindings. These references stay within the handler's activation lifetime. They
let the clause observe current mutable values and use an active buffer or slice.
Buffer reserve uses its captured owner arena. Escaping value closures continue
to use their separate immutable-copy rules.

A Fail request first copies its payload into the target handler's arena, then
abandons intermediate activations and their cleanup lists. General resumptions
use the explicit native control machine, including across separately compiled
modules. Leaf programs may use direct evidence dispatch. Neither path uses
setjmp/longjmp. Shape, arithmetic, allocation, and copy-depth guards remain enabled.

## Modules, analysis, and proofs

Module signatures compare instance counts and payload types after renaming
header binders. The implementation effect row can be a subset of its public
row under [behavioral refinement](module-refinement.md).
A signature can use `config` while its implementation
uses `settings`. Exported payloads must use public types. Imported functions
accept qualified calls such as `Configuration::get[settings](fallback)`.

The relational projection emits `InstanceParameter` and `InstanceActual`.
`RequestAt` substitutes a callee's formal request with the instance supplied
at the call. `MayRequest` removes requests handled in the caller. These finite
relations remain conservative analysis facts; they do not remove runtime checks.

The verifier can prove an effectful function's established normal
postconditions when its existing rules suffice. Each arbitrary Reader response
has a fresh typed symbol; separate requests carry no assumed equality.
Reader requests still invalidate affected state facts.
[Failure contracts](failure-contracts.md) now
describe explicit escaping `Fail[E]` requests and their borrowed exit states.
The symbolic evaluator inspects fixed templates and keeps unknown Reader
responses for summarized calls. General handler protocols remain open.
Reports use [the current rules](implementation-status.md#proof-rules) and retain the trusted verifier boundary.
Lean/Rocq mechanization remains deferred.

Run [effect_instances.l](../examples/effect_instances.l):

```sh
dune exec lc -- run examples/effect_instances.l
dune exec lc -- prove examples/effect_instances.l
dune exec lc -- build examples/effect_instances.l --sanitize -o _build/effect-instances
_build/effect-instances
```

[effect_instances.ml](../tests/effect_instances.ml) covers instance identity,
recursion, forwarding, clause scope, result transformation, payload lifetime,
active buffer/slice access, failure order, allocation limits, module interfaces,
CLI rejection, proof replay, Souffle substitution, and independent request/unwind
models. Sanitized native tests check memory accesses and cleanup. A separate
64 MiB address-space test checks repeated discarded-arena reclamation.
