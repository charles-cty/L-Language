# Static modules and separate verification

A signature describes a service. A module gives the service an identity.
A compilation unit stores declarations; its path is not the identity of a type.
The module layer resolves paths and type equations before checking Core.
Modules have no run-time values, dynamic lookup or functors. Functions
can receive implicit host evidence derived from their public effect and
arrow rows. The caller selects the lexical instance, including across
a module signature.

## Workflow

Use a signature-only source for a public contract. Select the signature and
the logical name explicitly. This permits two providers of the same signature
to have distinct abstract types.

```sh
cd examples/modules
lc interface counter_spec.l --module Counter --signature COUNTER -o Counter.lmi
lc compile separate_client.l --use Counter=Counter.lmi -o client.lmo
lc compile separate_counter.l --use Counter=Counter.lmi -o counter.lmo
lc link client.lmo counter.lmo -o app
./app  # 42
```

A client writes `import Counter as C`. A provider writes `module Counter`
and implements the declarations selected by its own interface. Files can
move without changing these names. The old quoted import selects the
source-linking workflow. Keep source links and independent imports distinct.

A checked interface is a versioned declaration artifact. Reading it rechecks
the declarations, with no dependency on provider source. It describes nominal
types and public equations, contracts, shape parameters, borrowing, effect
rows and protocols, normal and exceptional exits, and theorem statements.
Only the provider can depend on fields, constructors of abstract types,
representation invariants and private lemmas.

## Static structure

```text
signature CELL do
    type T
    model fun value(cell:T) => (result:Nat) end
    fun make(x:Nat) => (cell:T) effects {} ensures value(cell)==x end
end

signature STORE do
    module Cell : CELL
    alias type Pair[A] = (A,A)
    fun seed() => (cell:Cell::T) ensures Cell::value(cell)==7 end
end
```

A provider can implement the nested structure in the same file:

```text
module Store
module Cell do
    record T do data:Nat end
    model fun value(cell:T) => (result:Nat) do return cell.data end
    fun make(x:Nat) => (cell:T) do return T{data=x} end
end
alias type Pair[A] = (A,A)
fun seed() => (cell:Cell::T) do return Cell::make(7) end
```

Use `module View = Store::Cell` for another path to the same module.
`include View` brings its members into scope and reexports them in an
unsealed structure. Duplicate included names are errors. A sealed structure
publishes only its signature. A public nested module in an independent
provider needs its own definition. Nested structures can use imports,
enclosing signatures and earlier siblings. A file can contain multiple
structures. Recursive modules and implicit file lookup are unsupported.

A model is a pure, total function with no entry conditions, borrowed
parameters or effect instances. It can appear in postconditions, proof
steps, theorems and other models. It cannot run as a host entry, a runtime
assertion or an executable precondition. The compiler omits model bodies
from native code. Use a normal function to expose a runtime observation.
For total observations with first-order inputs and outputs, the provider must
establish the full domain and termination contract, including transitive calls.
Checked loops and decreasing recursion can implement the same public interface.
Conditional observations retain their preconditions. See
[library observations](library-observers.md) for the evidence order and rewrite
interfaces; an unchecked `total` annotation cannot authorize a provider object.

## Artifacts and reuse

* `interface` stores signature-only declarations, the selected signature,
  a logical owner and dependency hashes in a versioned JSON `.lmi`. The
  loader rechecks the declarations. To reference another module in the
  interface, import its logical name and supply `--use Name=path.lmi` to
  `interface` and to each consumer. Supply the full interface dependency
  closure in any order. Only imported contracts become assumptions.
* `check`, `prove` and `replay` accept the same bindings. The CLI reports
  conditional results. The proof JSON lists `conditional` and `assumptions`.
  `run` and `build` reject open units even with `--development`.
* `compile` produces a native object and an adjacent `.lmo.lmv` verification
  receipt. Supply a matching interface for the provider's own module name.
  Without one the unit is the application root and must provide `main()`.
  Keep the receipt next to the object when moving it. Repeating the same
  command reuses an intact pair when source contents, contract digests,
  limits, compiler, proof rules, standard theory and runtime agree.
* `link` reads objects and receipts, without loading L source or interfaces.
  It checks exact contract digests. To replace a provider with a stronger
  implementation, compile it against the original interface. The verifier
  checks refinement there; the linker does not infer logical implication.

## Judgments

* An interface check establishes well-formedness, not existence.
* An open unit assumes the interfaces of its imports and proves its own
  guarantees. At each call it still establishes the public preconditions,
  shape and permission obligations. External postconditions and declared
  theorems are conditional facts. A provider must discharge its own promises;
  it cannot import its own guarantee.
* Linking discharges all assumptions against verified providers. Duplicate,
  missing, cyclic, stale or incompatible inputs reject the link. The root
  must supply a public, parameterless entry. Only a closed graph can execute.
* A new implementation of the same contract requires a new provider proof
  and object, but not a new client proof. A changed interface requires a
  compatible provider or a rebuilt client. Keep proof inputs separate from
  physical paths and from the provider's private implementation hash.

The native ABI passes L values, effect evidence, the execution context and
destination arena. A verification receipt binds a native object to its
interface, dependencies, compiler rules and runtime. Like native libraries,
local build products require a trusted producer and storage. Integrity checks
detect stale files, not a hostile producer. An SMT certificate alone does
not establish an L module guarantee.

## Acceptance criteria

1. Compile a client with only interfaces, before its provider exists.
2. Prove the same client with two interchangeable implementations, including
   one with an extra proved assertion. Do not inspect their bodies.
3. Prevent access to hidden types and nested members, and preserve identity
   through aliases. Different abstract types cannot be interchanged.
4. Reject unproved guarantees, invalidated objects and circular assumptions.
5. Move files, relink an existing client and run the native result.
