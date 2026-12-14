# Static modules and separate verification

A signature describes a service. A module gives the service an identity.
A compilation unit stores declarations; its path is not the identity of a type.
The module layer resolves paths and type equations before checking Core.
Modules have no run-time values, dynamic lookup, implicit instances or functors.

## Workflow

Use a signature-only source for a public contract. Select the signature and
the logical name explicitly. This permits two providers of the same signature
to have distinct abstract types.

```sh
lc interface counter_spec.l --module Counter --signature COUNTER -o Counter.lmi
lc compile client.l --use Counter=Counter.lmi -o client.lmo
lc compile counter.l --use Counter=Counter.lmi -o counter.lmo
lc link client.lmo counter.lmo -o app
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
