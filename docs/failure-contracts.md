# Operation contracts and abortive exits

Effect declarations can specify predicates on requests and responses. Functions
can refine those predicates at their own boundaries, including for `Fail[E]`
and every user-defined operation whose response type is `!`.

```text
effect Input do
    read: Nat -> Bytes
        requires (count) count > 0
        resumes (count, bytes) size(bytes) == count
        modifies {}
    stop: Nat -> !
        modifies {}
end

fun first[e:Input](limit:Nat) => (result:Nat) effects {e}
    on e.read(count) ensures count == 1 and limit > 0
    on e.stop(code) ensures code == 7 and limit == 0
do
    if limit == 0 then return perform e.stop(7) end
    let bytes = perform e.read(1)
    return bytes[0]
end
```

## Requests and responses

`perform` evaluates the operands and proves the operation's `requires`
predicate. A matching handler may assume that predicate when it receives the
request. Each executed `k(value)` must establish the `resumes` predicate for the
request, response, and state at resumption. The suspended computation may then
assume it. An absent predicate permits any well-typed value and applicable
state. The supported predicates use the bound values, scalar expressions,
array observations and observations of a borrowed request. In a response
predicate, `old` reads the request and its state at dispatch.

An operation returning `!` has no continuation. An affine resumption may also
be abandoned. In either case the selected clause supplies the handler's answer.
A non-tail `k(value)` returns that answer after running the continuation. Its
response predicate describes the value sent to the continuation. The handler's
answer is checked at the handler boundary.

`modifies {}` protects the handler's enclosing resources from mutation by the
clause. `modifies {request}` permits changes to a borrowed request, subject to
the existing exclusive-use and tail-resumption rules. Private local resources
can still be used. A declared footprint is checked conservatively against the
clause body, including forwarded permissions and calls. The verifier preserves
the corresponding frame across an abstract response. [Borrowed requests](custom-effects.md#borrowed-requests)

## Function boundaries

`on instance.operation(payload) ensures condition` describes a request that
escapes the function. The instance and operation identify the contract, and the
operation declaration supplies the payload type. Two instances or two operations
can have independent clauses even when their payload types coincide. A local
handler consumes its requests. A request made by its clause can escape through
an outer instance.

The payload binder exists only in its condition. Function parameters and
dimensions remain in scope, and `old` reads the function's entry snapshot.
Normal result and existential result binders belong to normal postconditions.
A clause can specify the post-unwind state of caller-visible resources. This
lets a caller prove facts about a borrowed buffer after an abort. An established
`ensures false` rules out the corresponding abstract request. The declared row
still supplies the static instance permissions.

When a call is summarized, the verifier instantiates the published contract
with actual argument values and actual instance identities. A scoped handler
then sees the established payload and state facts for that request. The
verifier checks each possible operation and conservatively summarizes unknown
requests and responses. Each boundary clause applies to every matching request, including vacuously
when none occurs. [Stateful protocols and handler answers](handler-contracts.md)
can relate successive requests and constrain non-tail resumptions.
[Separate verification](separate-modules.md#artifacts-and-reuse)

## Termination and source-level safety

An explicit effect row without `div` requires termination evidence for the
calculation, including its callees and installed handlers. An abortive exit
counts as completion. An explicit row without `trap` requires evidence that
evaluated operations stay within their source domains, including array bounds,
shapes, checked integer arithmetic and assertions. These obligations also
apply to evaluated prefixes of calculations with `div`.

A terminal source fault stops evaluation before the request is dispatched.
The guards, memory-safety rules, and host allocation and execution budgets
remain active. The proofs assume sufficient resources and valid contracts for
abstract providers. [Effect rows](effect-rows.md) · [Execution admission](vcgen.md#admission-and-dependencies)

## Validation

Protocol request and response proofs are mandatory in execution admission.
Established boundary clauses are exported through module interfaces. Provider
compilation checks these claims, and linking checks the interface digests.
Proof reports include operation contracts and associate obligations with their
proof sites. Replay checks the current rules and source fingerprints.

```sh
dune exec lc -- prove examples/failure_contracts.l --json _build/failure-contracts.json
dune exec lc -- replay examples/failure_contracts.l -o _build/failure-contracts.json
dune exec lc -- run examples/failure_contracts.l
```

The regression suites cover payload identity, borrowed state and frames,
both backends, and separately compiled requesting and handling modules.
[Abortive exits](../tests/failure_contracts.ml) · [Operation protocols](../tests/custom_effects.ml) · [Separate modules](../tests/separate_modules.ml)
