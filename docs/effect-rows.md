# Effect rows and affine handlers

L separates an operation's response type from continuation usage. `-> !`
provides no continuation. Every other response type permits zero or one resume;
it never permits copying or reusing the continuation. Operation declarations
contain only request and response types.
The only resumption expression is `resume(value)`, bound to the lexically nearest
operation clause. An operation returning `!` masks any outer continuation.

An operation's response type is the argument type of `resume`; the expression
itself returns the handler's answer type. Dropping the continuation returns the
operation clause's answer directly. After a nested handler expression finishes,
the surrounding operation clause's resume scope is available again. `resume`
is a language construct, not a function value that can be aliased or passed on.

An arrow can carry a closed or open effect row:

```text
fn() -> Nat effects {}
fn() -> Nat effects {service}
fn() -> Nat effects {service|r}
```

A missing row means pure on both arrows and function declarations. Calls use
only the declared row, including for forward and recursive calls. Functions bind
row parameters with `[r:Effect]`, independently of value-type parameters:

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
        ask()=>resume(5)+1
    end
end
```

[Run this example](../examples/affine_effects.l) with `lc run` or `lc build`.
It returns 22. Each call instantiates `r` independently. Row parameters are
rigid when checking the generic function body. Arrow compatibility includes
latent effects; an effectful callback cannot be passed as a pure callback.
Several callback arguments sharing a row contribute to the permitted effects.
The checker solves these variables within the call. An unhandled effect
must appear in the enclosing function's declaration, even when reached
through a forward or recursive call.

Rows contain scoped instance identities and an optional row variable. Their
representation retains duplicate labels, and removal consumes one matching
layer. Substituting two distinct formal instances with one actual instance
coalesces those permissions, while retaining repeats of a single original
label. Local handling masks its fresh instance from the outward computation
row. Effect capture in a returned function remains in that function's arrow
row and cannot be erased to escape the installation.

Functions can also request [implicit instance evidence](implicit-evidence.md#effect-evidence)
or exclude an instance or family with a lack constraint. Row variables must be
declared in function headers. Each call solves its own row variables.
Mutable-resource captures and escaping continuation values remain unsupported.
Handler clauses can still access their enclosing live bindings and resources;
the capture restriction applies to ordinary value closures.

The interpreter, native backend, and verifier consume the shared CBPV core.
Non-tail `resume` returns the handled computation's answer to the operation
clause. Tail `resume` transfers control directly. Native calls use explicit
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
language-wide proper-tail-call-modulo-constructors guarantee. Tail `resume`
uses its own direct control-transfer path, without a source grade annotation.

The verifier handles direct resumptions and conservatively approximates unknown
effectful callbacks. General higher-order handler contracts and proof
completeness for non-tail handlers remain outside the implemented scope.

Tests: [affine handlers](../tests/affine_effects.ml),
[effect rows](../tests/effect_rows.ml), and [tail execution](../tests/proper_tail.ml).
