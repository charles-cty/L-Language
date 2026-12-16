# Abortive failure contracts

Functions can specify an escaping abortive request with payload `E`, including
`Fail[E]` and user-declared operations returning `!`, with
`fails error:E ensures condition`. The clause is part of the function header:

```text
total fun first[errors:Fail[String],n:Nat](input:Array[I64,n]) => (result:I64)
    effects { errors }
    ensures n>0
    ensures n>0 implies result==input[0]
    fails message:String ensures n==0 and message=="empty"
do
    if n==0 then
        return perform errors.fail("empty")
    else
        return input[0]
    end
end
```

The binder exists only in its failure condition. Normal result and existential
result binders are unavailable there. Header parameters and entry observations
remain available. Clause expressions use specification checking and must have
type `Bool`. They cannot mutate resources or perform effects.

## Exit rules

A formal effect instance must expose an abortive operation with the matching
payload type `E`. A payload type has at most one
failure clause. If several formal instances have that type, the clause covers
every escaping request on those instances. Different payload types can have
separate clauses. Runtime instance identities still select the actual handler.

Normal `ensures` clauses apply to successful returns. A failure condition applies
when an explicit request escapes through the corresponding formal instance.
The verifier checks the condition and its expression domains at each such exit.
A local Fail handler consumes its own requests. Its clause can return a value
or request an outer instance; the latter creates an outer failure exit.

The payload expression completes before dispatch. A bounds, arithmetic,
allocation, or other terminal runtime failure during that computation keeps
its existing terminal path. The source `fails E` clause currently covers
explicit abortive requests on formal instances, including declared effects.
Terminal runtime error categories and external
protocol failures need separate source interfaces and proof rules.
The verifier can retain conservative paths after a terminally failing payload
expression. Such paths can leave a valid failure condition unproved; they
supply no evidence for removing the runtime failure check.

Omitting a failure clause supplies no fact about that exit. `fails e:E ensures
false` rules out an explicit escaping `Fail[E]` request when its generated
obligations pass. Other failures remain subject to their own rules. A function
can have a false normal postcondition when it always exits through Fail.

## Total functions

Under the function's preconditions, a `total fun` must prove termination
and the safety of evaluated operations. The verifier checks ordinary helpers
reachable from a total function under each helper's own preconditions.
Checks cover unused bindings, assignments, guards, arguments, return values
and failure payloads. A skipped short-circuit operand generates no check.
For example, `perform errors.fail(x+1)` must establish that an `I64` addition
fits before the failure contract can describe the payload.

An explicit abortive exit counts as termination. [Direct recursion](vcgen.md)
uses lexicographic descent on the scalar Nat parameters in declaration order.
Unknown Reader protocols, mutual recursion and unresolved dynamic applications
can leave termination obligations open. A proved call
graph alone says nothing about bounds or overflow. The guarantee assumes
sufficient resources and valid external contracts. Allocation, stack, step
budgets and backend representation limits remain runtime concerns. In
particular, source `Nat` arithmetic checks nonnegativity while the native
backend also enforces a machine upper bound. Development mode can defer these
proofs and keeps the runtime checks.

## Calls, handlers, and state

The symbolic evaluator tracks abortive requests and the shared declared
effect handler protocol. It evaluates operands in source order and skips
the remainder of an abandoned computation. A Fail clause runs in the surrounding
handler scope, so a request from that clause can reach an outer instance.

A named call has separate normal and failure continuations. Only established
callee contracts provide facts on either continuation. Each declared formal
Fail effect contributes a possible escaping request. If its clause is absent
or unproved, its payload and passed resource state remain unknown. A Reader
effect also causes the verifier to inspect the applicable clause for possible
abortive effects; the response to a summarized Reader call remains unknown.

Buffer and slice conditions describe the state at the failure exit.
`old(bufferValues(b))` and `old(values(xs))` retain the callee's entry snapshots.
For example, append followed by Fail can specify the appended contents. A
caller instantiates that condition after all call operands complete and can use
the established state in its failure clause. Slice lengths and unpassed,
disjoint intervals retain their frame facts for Fail-only calls. Reader and
external effects keep their conservative state invalidation rules.

The execution backends already implement payload promotion, discarded arena
cleanup, borrow restoration, and failure forwarding. Failure contracts add
proof metadata and preserve those runtime paths. Native expression statements
explicitly discard their result, including a handler result.

[Result and sum matches](match-proofs.md) carry each branch's failure state
through the inspected symbolic paths. Effectful quantifiers retain an unproved
protocol obligation when failure contracts or active handlers depend on them.
General user-defined handlers, protocol summaries,
higher-order exceptional contracts, terminal error contracts, and independent
certificates require further implementation.

## Interfaces, admission, and evidence

Module signatures include failure payload types and conditions. Type,
dimension, instance, value, and failure binders can use different names in the
signature and implementation. An implementation can omit repeated clauses and
inherit them from its signature. A provided clause must match the interface
after binder renaming. Private types remain subject to public interface checks.

Failure conditions follow the existing functional proof policy: normal native
builds require them, while development builds can defer them. Neither mode
uses an unproved failure clause to establish a caller contract or erased
`have`. Execution admission, call preconditions, SCI, and runtime guards retain
their mandatory checks. No failure clause is inserted as a runtime assertion.

Reports list declared failure interfaces and identify exit goals with
`fails binder:`. A declared interface can have no exit goals when no matching
request escapes. [The current rules](vcgen.md#proof-rules)
invalidate earlier replay records. Replay reruns the trusted verifier and
retains `certificate_checked: false`. The frontend, symbolic state, contract
substitution, proof rules, solver, backends, and cleanup remain trusted.

```sh
dune exec lc -- prove examples/failure_contracts.l --json _build/failure-contracts.json
dune exec lc -- replay examples/failure_contracts.l -o _build/failure-contracts.json
dune exec lc -- run examples/failure_contracts.l
dune exec lc -- build examples/failure_contracts.l --sanitize -o _build/failure-contracts
_build/failure-contracts
```

[failure_contracts.ml](../tests/failure_contracts.ml) checks exit scope,
payload/domain boundaries, false and omitted contracts, direct and summarized
Reader requests, handler routing, borrowed state and frames, entry snapshots,
generic payloads, renamed module interfaces, replay, CLI policies, and sanitized
native execution. An independent two-instance routing model checks the values
on both sides of the inner/outer failure boundary.
