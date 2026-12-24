# Construction, value updates, and selection

These operations retain their standard primitive identity in checked Core and
the normalized execution view. The interpreter and C backend execute them with
runtime checks. Ordinary lexical bindings can shadow the primitive names.

## Point reads and gather

Core, the proof translator, and CBPV validation share `index_signature`.

| Source | Index | Result |
|---|---|---|
| Vector of T | Numeric scalar | T |
| Array of T with rank at least two | One numeric scalar per axis | T |
| Rank-zero array of T | `()` | T |
| Vector of T | Numeric array of shape S | Array of T with shape S |

A gather checks each selected position. The index shape determines the
result rank and all extents. Empty dimensions, repetitions, and order are
preserved. A rank-zero index array still produces a rank-zero array.
A point read from a gather satisfies `xs[ids][p] == xs[ids[p]]` on its
domain. The point rules for map, update, and reshape apply only after this
projection. They cannot discard the gather shape.

The proof report distinguishes known extents, named Nat binders by unique
identity, and dynamic dimensions by witness ID. The size discipline follows
the distinction between named and existential sizes in
[Futhark's account of size types](https://futhark-lang.org/blog/2023-05-12-size-type-challenges.html).
L keeps arithmetic side conditions in the verifier and runtime shape guards.

## Tabulation

`tabulate(shape,callback)` constructs a fixed-rank array in row-major order.
The prelude defines vector `map` and `reverse` with `tabulate`. The arrow for
`map` requires an empty effect row on the callback.
The shape is an explicit Nat vector. Its entries can be runtime values. The
callback has one argument and returns an element value. Elements can be records,
sums, products, closures, and nested arrays; see [value arrays](value-arrays.md).

| Shape rank | Callback argument |
|---|---|
| Zero | `()` |
| One | Nat index |
| Two or more | Product of Nat coordinates, one per axis |

```text
tabulate([2,3],fun(index:(Nat,Nat))=>index.0*10+index.1)
```

The result is `reshape([2,3],[0,1,2,10,11,12])`. A rank-zero shape invokes
the callback once with `()`. Any zero dimension gives an empty array and makes
no callback calls. The result's element type comes from the callback even when
there are no cells.

The constructor checks dimension representation, shape product, and allocation
before invoking callbacks. It then initializes each element in order. A failed
callback publishes no partial array. Native cleanup releases the private array
and any callback allocations. Callback arithmetic and access keep their runtime
checks. The checked pure arrow interface excludes external effects and mutable
captures; tabulation can still terminate with a domain or resource failure.

The cumulative element budget charges the shape vector and output elements.
For rank two or more it also charges each coordinate product. Native lowering
inlines literal callbacks and dispatches other checked pure function values
through the [closure ABI](closures.md).

For fixed-rank tabulation with a literal scalar callback, the proof engine
retains the axes and rewrites a valid element observation to that callback at
the selected coordinate. Numeric and Boolean scalar results retain callback
domains at every position, even when a specification observes one element.
Rank zero checks the body once with `()`. Any zero axis gives no callback
obligations. Higher ranks use one fresh bounded Nat per axis and a coordinate
product. [Structured tabulation](structured-tabulation.md) extends complete
callback-domain checks to products, records, Result/sum values, and nested
arrays, with recursive constructor shape obligations. Unresolved aggregate
representations retain unsupported obligations.

These trusted rules support the
[forest traversal comparison](../benchmarks/forest-roots/README.md) and
[coordinate-grid example](../examples/tabulation_proofs.l). The source
[tabulation theorem](../stdlib/tabulation_laws.l) proves exact Integer matrix
translation. Reports declare `trusted fixed-rank tabulation rules`.

`rankOf(x)` evaluates x and returns its number of axes. Rank-zero arrays have
rank 0 and one element. Arrays with a zero dimension retain their full rank.
Both backends check each dimension against the reference interpreter's signed
word payload limit, `INTPTR_MAX/2` on the native host. On the supported 64-bit
host this limit is 4611686018427387903. A zero dimension does not bypass the
representation check for other dimensions.

## Updates

`update(x,index,value)` returns an array with one replaced element and x's
shape. Vector indices are scalar. Higher-rank indices are coordinate products;
the index of a rank-zero array is unit. The constructor checks every coordinate
before the result allocation charge. For eligible assignments,
[native code](native-memory.md) can reuse a private vector or a path through
nested vectors after its last read. Every observable input value remains
unchanged.

`scatter(x,indices,values)` updates an array of any fixed rank. Its index array
contains unit, Nat, or coordinate-product values according to the input rank.
It has the same shape as the replacement array. Scatter first checks replacement
element shapes and collection shapes, then all bounds, then index uniqueness. Duplicate indices give
`DomainError: duplicate scatter index`. It allocates the result only after
these checks. An empty index array returns an equal copied value. Source
argument evaluation still occurs from left to right before these domain checks.

```text
let original=[3,7,11]
let replaced=update(original,1,5)
let scattered=scatter(replaced,[2,0],[13,2])
```

Here `original` is `[3,7,11]`, `replaced` is `[3,5,11]`, and `scattered` is
`[2,5,13]`. This operation does not issue a mutable view or split permission.
The native uniqueness check uses a budgeted quadratic comparison loop. See
[coordinate scatter](scatter.md) for multidimensional collections, shape
checks, failure order, and proof rules.

## Eager selection

`select(mask,yes,no)` evaluates all three arguments and chooses between two
values of the same type using a Bool mask. Use
`rank(select,(0,0,0))(mask,yes,no)` for elementwise selection. Nonempty
frames must match exactly. Scalar and rank-zero inputs supply one cell to
replicate across the common frame.

`select(true,3,1/0)` fails with division by zero. Use `if` for selective
evaluation. A ranked selection validates frame agreement before it
allocates the result.

## Proof and analysis

The verifier has update length and shape laws, the changed-element law, and a
frame rule for a separately established unequal index. Specification expressions
retain their domain obligations. An out-of-range update cannot become defined
because a length law simplifies its result. Identity tabulation over a vector
shape has the same mathematical value as `iota`.

These are trusted proof rules. They do not remove runtime checks or establish
general tabulation and scatter induction. Known scatter collections support
selected-element and frame rules with coordinate-domain obligations. Proof reports use
[the current rules](vcgen.md#proof-rules). Earlier reports fail replay. The relation projection
records tabulation's callback and coordinate argument. Updated arrays receive
no inherited ordering fact merely because their input was sorted.

[array_operations.ml](../tests/array_operations.ml) checks both execution paths
against explicit expected results, with native address and undefined-behavior
sanitizers. It includes empty axes, rank zero, product overflow, partial callback
failure, exact budgets, eager failures, scatter conflict priority, unchanged
inputs, positive/negative proof cases, and old-report rejection. Structured
random cases compare update/scatter/select against independent list models;
two-dimensional tabulation is also checked against a coordinate formula.
