# Source modules and checked interfaces

See [static modules and separate verification](separate-modules.md) for
logical imports, independent clients and proof linking. The source-linking
workflow below accepts legacy relative imports and checks a complete graph.

## Named signatures

Define an interface once and check several implementations against it.
[counter_spec.l](../examples/modules/counter_spec.l) contains only declarations:

```text
signature READABLE do
    type Counter
    total fn read(counter:Counter) returns (result:Nat)
    end
end

signature COUNTER do
    include READABLE
    total fn make(value:Nat) returns (result:Counter)
        ensures read(result)==value
    end
    total fn increment(counter:Counter) returns (result:Counter)
        ensures read(result)==read(counter)+1
    end
    theorem roundtrip(value:Nat):read(make(value))==value
    end
end
```

Run `lc check examples/modules/counter_spec.l` to check the declarations alone.
An interface file can use a `.li` or `.l` path. Import it explicitly. A file
with only imports and named signatures needs no module header. A signature
does not supply runtime values or proof evidence.

[counter.l](../examples/modules/counter.l) starts with:

```text
module Counter : Spec::COUNTER
import "counter_spec.l" as Spec

record Counter do
    value:Nat
    invariant value>=0
end

fn read(counter:Counter) returns (result:Nat) do
    return counter.value
end
```

The module also defines `make`, `increment`, and a proof of `roundtrip`.
The header selects the entire export table. Do not add `export` or separate
`signature fn` declarations to this module. Extra implementation members
are private. The header can also select a local signature: `module Counter : COUNTER`.

- `include S` or `include Spec::S` adds all members at declaration time.
  Cycles and duplicate members are errors. Imported references in a signature
  use the aliases of its defining file.
- An abstract `type T` hides a record or sum. The type and dimension parameter
  counts must agree. For example, `type Block[A,n:Nat]` needs a record with
  one type parameter and one dimension. Two implementations have distinct
  nominal types even when their fields are identical.
- A concrete record, sum, or effect declaration requires the matching
  fields, variants, or operations. Theorem statements must match after binder
  renaming. Only the implementation supplies the proof.
- To reuse an existing type, write `module Adapter : S with type T = Base::T`
  and import `Base`. Omit the local definition of `T`. Both paths then name
  the same type. Use `and type U = Other::U` for another constraint.
  The number of type and dimension parameters must agree. Use a manifest
  equation in an independent signature to publish a type equality.

The [client](../examples/modules/counter_main.l) uses
`have C::read(C::make(value))==value by C::roundtrip(value)`. It can also
use the proved postcondition of `make` at a call. To relate a public
observation in a contract to an actual call, the prover recognizes a
restricted class of pure, total, nonrecursive functions with no preconditions,
borrowed arguments or higher-order values. Calls must agree on types and
shapes. The client can equate repeated observations without unfolding the
private representation. Other calls retain their distinct proof sites.

Private and opaque records can specify `invariant` clauses over fields and
dimensions. The verifier checks each construction, including the domains of
the clauses, in both execution modes. Functions in the defining module can
use these facts for direct record parameters. Clients receive only public
contracts and proved theorems. These invariants concern immutable values;
they do not describe global mutable state.

```sh
dune exec lc -- prove examples/modules/counter_main.l --json _build/counter.json
dune exec lc -- replay examples/modules/counter_main.l -o _build/counter.json
dune exec lc -- run examples/modules/counter_main.l
```

## Individual exports

An unconstrained module can still declare its interface member by member:

```text
module Numbers

signature fn next(value:I64) returns (result:I64)
    requires value>=0
    requires value<9223372036854775807
    ensures result==value+1
end

fn increment(value:I64) returns (result:I64) do
    return value+1
end

fn next(input:I64) returns (output:I64) do
    return increment(input)
end
```

`next` is public because it has a signature. `increment` is private. The body
of `next` inherits the signature's contracts after the checker maps its header
binders. Type parameter names, parameter names, dimension names, normal result
names, and existential witness names can differ between signature and implementation.

A client imports a relative file path and chooses a local alias:

```text
import "numbers.l" as N

fn main() returns (answer:I64) do
    return N::next(3)
end
```

Qualification uses `::`; numeric product projection and named record fields use `.`. Imports
never open another file's unqualified names. A local binding or local function
continues to shadow an unqualified standard primitive. A qualified reference
resolves through its imported alias and the declared export table. Imported
functions can also be used as checked array callbacks.

`export record Point do x:I64,y:I64 end` publishes a concrete record type and
constructor. Clients use `Alias::Point` and `Alias::Point{x=3,y=7}`. Records
have module-qualified nominal identities. Exported records and function
signatures must use public record types. See [named records](records.md) for
dimension parameters and storage rules.

`export type Option[A] = None | Some(A)` publishes a concrete generic sum and
its constructors. Clients qualify type applications, constructors, and pattern
labels through an imported alias. Public signatures and payloads cannot expose
private named types. Type arguments resolve in the type namespace; dimension
arguments resolve to their value binders. See [generic sums](sums.md).

`export record Block[A,n:Nat] do data:Array[A,n] end` publishes a concrete
generic record. Type arguments precede dimensions and keep their namespace
when interfaces rename dimension binders. Private types cannot occur in public
generic arguments, including unused parameters. See [generic records](generic-records.md).

`export opaque record Counter do value:Nat end` exports its type and hides its
constructor, fields, and representation equality from clients. Its private
representation can use private types. See [opaque record exports](opaque-records.md)
for generic dimensions, public observations, and proof scope.

`export opaque type Choice = Empty | Selected(Nat)` exports the nominal sum
type and keeps constructors, matching, and representation equality within its
defining module. Public observations and value copying use the ordinary
interfaces. See [opaque sum exports](opaque-sums.md) for generic payloads,
private representation types, and specification scope.

The executable examples are in [examples/modules](../examples/modules/main.l).
Run these commands from the repository root:

```sh
dune exec lc -- run examples/modules/main.l
dune exec lc -- prove examples/modules/main.l
dune exec lc -- build examples/modules/main.l --sanitize -o _build/modules-example
_build/modules-example
dune exec lc -- run examples/modules/main.l --entry Arithmetic::next --arg 3
```

## Interface checks

Each exported function needs an implementation in its module. The function
declaration can come from the selected signature or a local `signature fn`.
Arity, scalar types, array shapes, function/product/Result structure, and
existential result packaging
must match after header-binder renaming. The implementation's declared effects
must be a subset of the public effect row.
Duplicate signature binders are rejected. `Bytes` and an explicit Nat vector
remain distinct source type spellings for this interface comparison.

An omitted implementation clause group inherits the signature's clauses.
[Behavioral interface refinement](module-refinement.md) permits weaker
preconditions and stronger normal/failure postconditions when the verifier
establishes the public forwarding call. The implementation is checked over its
own full input domain. A total signature requires implementation termination;
a total implementation can satisfy a partial signature.

Signatures can refer to exported functions in their own module and to exports
through imported aliases. They cannot expose a private helper in a contract.
Generic functions and concrete generic types are supported.
Reader/Fail instance parameters also support header renaming; see
[effect instances](effect-instances.md). Opaque record and sum exports provide
abstract data with public observations.

[Generic theorems](generic-theorems.md) bind type parameters before dimensions,
for example `export theorem length[A,n:Nat](xs:Array[A,n]):size(xs)==n`.
Clients instantiate them through ordinary exported `by Alias::name(args)`
references or checked finite inference.

Signatures can also declare [borrowed slice and buffer parameters](borrowed-parameters.md).
The family and scalar type must agree after parameter renaming. Call-site
permissions and interference checks apply across module boundaries.

The public interface generates ordinary obligations. Distinct implementation
contracts produce a private implementation and a checked public forwarding
function. Calls must establish the public preconditions. The verifier exports
postconditions only after the callee's generated obligations pass. Across a
module boundary it does not inline the hidden implementation to prove the
client. A missing or false exported postcondition therefore cannot become a
client assumption.

Development builds can defer functional goals under the existing policy, and
retain runtime safety checks. That policy does not establish an unproved export
contract. Imported functions retain their external-effect declarations; a caller
must declare the corresponding effect as for any other call.

## Loading and identity

Import paths are nonempty relative paths without NUL. They resolve against the
importing file's directory. Imported implementations need a module header. Module
names are unique within the source dependency graph. The loader rejects cyclic
imports and duplicate aliases. Canonical paths identify files, so diamond
dependencies, `./` spellings, and symlink aliases load one module instance.

The resolver rewrites function references on the source AST. It preserves
lexical binders, contracts, theorem expressions, source spans, and the original
file for diagnostics. Imported function names become `Module::member` in Core.
The root file keeps its local names. Private and public functions still pass
through the same type, SCI, admission, proof, and runtime checks. Imported
theorems are also checked; an unused import does not skip its definitions.

[User theorems](structured-proofs.md) use `export theorem` to make a statement
available through `by Alias::name(args)`. Statements enforce public type and
function visibility. Proofs can use private helpers and locally established
theorems. Each client application requires the exported theorem's complete
proof obligations to pass; an unproved export supplies no fact to the client.

Files without a module header or imports retain ordinary single-file behavior.
A root script with imports exposes its local functions as CLI entries. A root
module exposes only its signature functions. `check`, `prove`, and analysis do
not require a public `main`. `run` and `build` resolve their entry through the
public table. CLI argument expressions receive the same public-name check and
cannot call a private function by constructing a qualified argument AST.

`Syntax.parse_unit` reads one unresolved source unit. `Modules.load` reads and
resolves its dependency graph. `Elaborate.parse_and_check` resolves modules for
in-memory root text using its supplied file path as the import base. The plain
`Syntax.parse` helper accepts single-file sources and reports that module
sources need the resolver. `Elaborate.check` accepts an already resolved AST.

## Reports and relations

The checked source artifact contains function origins, exported names, root
aliases, and a canonical-file/source-digest manifest. Proof fingerprints include
that artifact. Editing an imported source, including private code or comments,
invalidates the old report. Reports use [the current rules](implementation-status.md#proof-rules) and list the
module source manifest. They still replay through the trusted verifier rather
than an independent certificate checker. The digest is an invalidation key;
it is not an authentication mechanism.

The JSON report separates the public interface hash, implementation token
hash, evidence hash, and linked dependency hash in `module_interfaces`.
Changing private code can preserve the interface hash. The verifier still
checks the replacement before a client can use its guarantees.

`Prove.run_incremental` accepts an in-memory `Prove.Proof_cache.create ()`
cache for established non-SMT goals. It compares the proof context, goal,
module inputs and proof environment. For repeated CLI runs, use
`lc prove FILE --proof-cache DIRECTORY` to store SMT proofs. A cache hit
requires rechecking a certificate against the current query with Carcara.
This option is separate from exporting a complete `--certificates` bundle.
Neither cache replaces source loading, type checking or execution admission.

The relational projection emits `Module`, `ModuleMember`, and `Exported`.
Lambdas inherit their enclosing module identity. Souffle derives
`CrossModuleCall` without removing private resource effects or authorizing any
optimization. Module name resolution and interface checks remain trusted
frontend work.

[modules.ml](../tests/modules.ml) checks complete source loading through proof,
CLI use, sanitized native execution, imported closures, qualified callbacks,
effect interfaces, and Souffle facts. Negative cases cover hidden members,
cycles, alias/name conflicts, signature mismatches, absent implementations,
unproved export contracts, and stale proof reports. Tests also check canonical
path identity and alpha-renamed dimension/existential binders.
[module_signatures.ml](../tests/module_signatures.ml) tests signature
composition, representation changes, sharing, invariants and proof reuse.
Modules are static. The language has no functors or first-class modules.
[Separate module tests](../tests/separate_modules.ml) exercise logical imports,
proof-only models, independent native compilation, checked linking and reuse.
