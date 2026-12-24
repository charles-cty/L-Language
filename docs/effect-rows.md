# Effect rows and affine handlers

L separates an operation's response type from continuation usage. `-> !`
provides no continuation. Every other response type permits zero or one resume;
it never permits copying or reusing the continuation. Operation declarations
can add request and response predicates and a resource footprint. A family
may declare [per-instance protocol state](handler-contracts.md).
A resumable operation binds the continuation last. In `k(value)`,
`value` has the operation's response type. The expression has the handler's
answer type. An abortive operation has no continuation binder.

A callback such as `fn(Async[A])->A effects {|r}` takes an instance scoped to
the call. The callback can perform requests on that parameter. The caller
supplies the identity and accounts for it at the call site. Other requests
remain in `r`. The result cannot retain the local identity. A stored
continuation retains the ambient effect row under its [owner](async.md).

An arrow can carry a closed or open effect row:

```text
fn() -> Nat effects {}
fn() -> Nat effects {service}
fn() -> Nat effects {service|r}
```

Rows list scoped instances and the built-in labels `div` and `trap`. `div`
allows divergence. `trap` allows a source fault such as division by zero,
overflow or a bounds failure. These static labels are carried on function
values and checked across calls. A closed row excluding one creates the
corresponding proof obligation. A missing source annotation conservatively
allows both labels, with no escaping requests. Obvious local lambda effects
are inferred from their bodies.

A row variable may be constrained with `where r: !div` or `where r: !trap`.
These constraints apply to every instantiation. In an unconstrained open row,
a computation can forward the corresponding possibility already in its row
parameter. Its own loops and other operations must justify any omitted label.
A handler discharges its own instance requests. Its computation contributes
its own effects, and a handler never removes either built-in label.

Functions bind row parameters with `[r:Effect]` independently of value-type
parameters. The example passes the same row from its callback to its caller:

```text
fun apply[r:Effect](f:fn() -> Nat effects {|r})
    => (out:Nat) effects {|r}
do
    return f()
end

effect Ask do ask: () -> Nat end
fun main() => (out:Nat) do
    return handle e:Ask in
        apply(fun()=>perform e.ask())+2
    with
        return x=>x*3
        ask(k)=>k(5)+1
    end
end
```

[Run this example](../examples/affine_effects.l) with `lc run` or `lc build`.
It returns 22. Each call instantiates `r` independently. Row parameters are
rigid when checking the generic function body. An unhandled effect must
appear in the enclosing function's declaration, including when reached
through a forward or recursive call.

## Unifying callback rows

Function values must agree on argument types, result types and latent effect
rows. This also applies to arrows inside another type. Scoped instance identities and label multiplicities match exactly. When checking a function value against a closed interface, its static labels may be widened to include additional possibilities.
An open row can unify with another row by solving its flexible tail. A static lack constraint is checked when the tail is instantiated.

```text
fun both[r:Effect](f:fn()->Nat effects {|r}, g:fn()->Nat effects {|r})
    => (out:Nat) effects {|r}
do
    return f()+g()
end

fun main() => (out:Nat) do
    let n:Nat=3
    let f=fun()=>n
    let alias=f
    let first=both(alias,f)
    return handle e:Reader[Nat] in
        first+both(alias,fun()=>perform e.get())
    with
        return x=>x
        get(k)=>k(5)
    end
end
```

The result is `14`. The first call instantiates the shared row to `{}`.
In the second, the two callbacks start with `{|a}` and `{e|b}`. Unification
sets `a` to `{e|b}`. The remaining unconstrained tail closes to `{}` when the
call needs its execution effects, giving both callbacks the same row `{e}`.
The handler consumes that label. Swapping the arguments gives the same row.

An inferred lambda gets a fresh outer tail when its body has a closed row.
An unannotated immutable `let` generalizes this tail for a lambda or a direct
alias of such a binding. Each read gets a fresh instance. The closure is
created once. Captured labels, rigid tails from the environment, parameter
and result types, and resource permissions stay fixed. No such generalization
occurs for `var`, explicit annotations, parameters, loans or computed bindings.
A nested call can leave an unconstrained result tail open for the enclosing
call. Evidence obligations and borrowed access require their rows to be
settled before those checks.

For example, `let f=fun()=>7` keeps the outer effect row open at each use,
but the unconstrained literal fixes the result type to `I64`. A callback
expecting `Nat` can use `let n:Nat=7` followed by `let f=fun()=>n`. This
supplies a numeric type while leaving the inferred effect row open.

If `f` above is declared as `let f:fn()->Nat effects {}=fun()=>n`, both `f` and its
alias have the closed row `{}`. The second call then fails. Prefer an open
callback interface when the effect should vary. To adapt a fixed callback
at a particular call site, write `both(fun()=>alias(),fun()=>perform e.get())`.
The wrapper has its own inferred row and still requires every effect of
calling `alias`.

## Computations and captures

A body may use fewer effects than its declaration allows. The checker
compares the operations left after handling with those permissions without
solving row variables. This check cannot convert a value of type
`fn()->Nat effects {}` to `fn()->Nat effects {e}`. Module implementations
also retain the separate [signature refinement](module-refinement.md) check.

Rows contain scoped instance identities and an optional row variable. Their
representation retains duplicate labels, and removal consumes one matching
layer. Substituting two distinct formal instances with one actual instance
coalesces those permissions, while retaining repeats of a single original
label. Local handling masks its fresh instance from the outward computation
row. Effect capture in a returned function remains in that function's arrow
row and cannot be erased to escape the installation.

Functions can also request [implicit instance evidence](implicit-evidence.md#effect-evidence)
or exclude an instance or family with a lack constraint. Source-level row
variables must be declared in function headers. Each call gets its own row
variables.
A closure that captures a continuation has an [affine function type](affine-values.md).
Closures cannot capture mutable resources. A handler clause can access
its enclosing live bindings and resources while the handler is active.

The shared-row rule and the use of fresh tails follow Leijen's
[Koka paper](https://arxiv.org/abs/1406.2061) (§§2.3–2.4 and 3.2). L limits
local generalization to the outer tail described above. [Prism](https://www.stephendiehl.com/posts/prism/)
distinguishes computation effects from usage requirements. L tracks storage
permissions and captures separately through its [borrow rules](borrowed-arrows.md).

## Execution and verification

The interpreter, native backend, and verifier consume the shared CBPV core.
Non-tail `k(value)` returns the handled computation's answer to the operation
clause. Tail `k(value)` transfers control directly. Native calls use explicit
activation records; direct, mutual, and indirect tail calls can release the
caller. Builders cover arrays, tuples, records, Result and sum payloads, nested
constructor chains, and concat. Concat accumulates output pieces before
materializing the result, retaining source allocation-budget charges.
Dependent shape checks travel with return destinations, including nested fields
and variant-specific guards. Borrow cleanup records and referenced storage
transfer with tail calls. A live handler installation retains its delimiter
and captures until that handler exits.

Tail-call and constructor-call elimination currently recognize supported
control-flow and constructor patterns. The native backend retains a caller
that owns a live handler delimiter. Constructor builders require one result
position and available values for the remaining fields; unsupported patterns
use ordinary continuations. These mechanisms do not yet constitute a
language-wide proper-tail-call-modulo-constructors guarantee. Tail `k(value)`
uses its own direct control-transfer path, without a source grade annotation.

The verifier handles direct resumptions and conservatively approximates unknown
effectful callbacks. General higher-order handler contracts and proof
completeness for non-tail handlers remain outside the implemented scope.

Tests: [affine handlers](../tests/affine_effects.ml),
[effect rows](../tests/effect_rows.ml), and [tail execution](../tests/proper_tail.ml).
