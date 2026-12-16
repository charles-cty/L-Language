# Block expressions

In an expression position, `do … end` evaluates its statements in order and
yields the value of its final expression. A block that reaches its end with
no result yields `()`. Local bindings have lexical scope. Assignments to
enclosing mutable bindings are visible after the block.

```text
type Request = Keep | Add(Nat)

fun update(current:Nat,request:Request) => (result:Nat) effects {} do
    match request with
        Keep => current
        Add(amount) => do
            let next=current+amount
            assert next>=current
            next
        end
    end
end
```

A non-unit function's final expression supplies its normal result. In a
function body or block, a final `if` supplies values from the final expressions
of its arms. A missing `else` supplies `()` and requires a unit result on any
normally completing `then` path in expression position. A statement `if`
evaluates its selected arm for effects. A semicolon can disambiguate a following
statement that begins with `(` or `[` from a call or index suffix.

`return value` exits the innermost enclosing value block or function body.
An `if` statement and a loop inside a value block keep that return target.
Blocks used as operands preserve left-to-right operand evaluation. Short-circuit
operators and match arms evaluate only the selected computation.

## Scopes and verification

`region`, `buffer`, and `borrow` can be used in expression position. Their
bodies supply their results by the same rules. `while` can also be used in an
expression position and yields `()`. Loop invariants and decreases clauses
retain their existing meaning.

When a result leaves a resource scope, the interpreter and native backend
restore borrowed parents and release storage. The native backend promotes
returned values into the destination arena before releasing their source arena.
Scoped permissions cannot be returned. Lexical dimension witnesses are kept
inside the block and can contribute to a dynamic shape outside it.
A resuming handler runs while the request's borrow is active, so it cannot
access a suspended parent permission. An abortive handler receives control
after the abandoned scopes have unwound.

Function contracts and theorem expressions can use blocks with immutable bindings and a
final expression or conditional. Every binding's domain is checked, including
when its value is unused. Executable blocks use symbolic execution to pass their
result and resulting state to the enclosing computation. Early results,
abortive effects, and loop back edges follow their respective continuations.
Split boundaries, erased proof claims and call preconditions retain their
admission checks.
