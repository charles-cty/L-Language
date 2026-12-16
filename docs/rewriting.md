# Conditional rewriting

Use `rewrite theorem` to make a proved equality available to automatic
proofs. The following rule lets L prove a product is zero. The variable
`y` has no sign or size constraint.

```text
rewrite theorem below(x:Integer): x<=0 implies max(x,0)==0
proof
    assume x<=0
    show max(x,0)==0 by arithmetic
end

fun client(x:Integer,y:Integer)
    requires x<0
    ensures max(x,0)*y==0
do end
```

The verifier matches `max(x,0)`, proves `x<=0` from `x<0`, and replaces
the maximum with zero. Arithmetic can then prove `0*y==0`. Without the
precondition, `x=1,y=1` refutes the claim. An ordinary `theorem` remains
available for explicit use with `by`.

## Rule admission

- A rule concludes with `lhs == rhs` or `lhs iff rhs`. Each leading
  `implies` adds a condition. Parenthesize the conclusion if it uses `iff`.
- The left side must be a first-order application. A parameter absent from
  it can occur in a quantified premise if it is absent from the replacement
  and carries no callback contract. The matcher tries up to 256 matches
  against normalized facts, rejects escaped binders and rechecks every guard.
  Primitive value operations and established pure,
  total observation functions can be heads, including functions with checked
  preconditions, loops, and decreasing recursion. Call domains and instantiated
  shapes must be proved. Function identity and instantiated types are retained;
  unverified total annotations and unknown callbacks cannot become such heads.
  Rules cannot cross quantifiers. Read-only observers can expose the
  state of an explicit resource argument in their result. A premise may itself
  be a bounded quantifier. Its local variables are freshened before
  substitution and the whole premise must be proved.
- L checks the original theorem and its source domains before registering
  the rule. The theorem cannot use itself. Theorems can use rules already
  established during dependency traversal. Functions can use the resulting
  theory. Use `export rewrite theorem` to share a rule across linked modules.
- The matcher checks the logical operator, arity, repeated occurrences of
  the same variable, scalar sorts, array rank and element types. Shapes
  determine dimension parameters. Different expressions for a shared extent
  generate equality obligations. Missing type or dimension evidence blocks
  the application.

## Proof search and replay

The simplifier follows the ACL2 approach of directed replacement and recursive
proof of hypotheses. Each obligation enters the same procedure.

1. Compute primitive operations and check direct assumptions. Normalize
   arguments, use local equalities in a stable direction and try indexed
   rules. On a conditional expression the test can select a branch.
   Otherwise each branch gets its own assumption.
2. Prove shape conditions and theorem premises recursively. Apply the
   replacement only after all of them pass. If the simplified goal stays
   open, the verifier can still try the original goal.
3. Use relevant local implications. For example, `p implies x*y==0`
   permits replacing `x*y` within `(x*y)*z` after proving `p`. The local
   names refer to their current values. The fact cannot rewrite `x*z`.
   Preconditions, checked `have` claims, branch assumptions and induction
   hypotheses follow this rule. An induction hypothesis stays inside its
   step. Temporary quantifier instances remain local to residual solving.
4. Check affine identities, integer bounds and congruence. If a first-order
   condition blocks an `if` or a rewrite premise, try the goal under the
   condition and its negation. Both branches must succeed. Each branch
   simplifies the goal again with its own assumptions.
5. Solve residual obligations with primitive semantics, array extensionality, bounded
   quantifier rules and [local arithmetic queries](smt-certificates.md#query-construction).
   A user proof can introduce cases, supply a witness or request
   [automatic induction branches](inductive-proofs.md#automatic-branches).
   Only a complete theorem can add a global rule.

Structured `by auto` proofs use a bounded Boyer–Moore waterfall around
this simplifier. It can eliminate a read using an established pointwise
equation after proving its index guard. Cross-fertilization rewrites
other first-order facts with an oriented equality. Implications open
a local premise and conjunctions split into separately checked goals.
The search drops unrelated hypotheses by transitive variable dependency,
retaining ground facts. A conditional can split into separate goals that
use different inductive schemes. It then tries a recursive definition, a stronger
generalization or a ranked natural induction. Branches and strengthened
statements return to the simplifier. Only a complete derivation succeeds.
The search shares 64 calls to the underlying solver per waterfall and
tries up to four candidates of each kind per clause. Failure publishes no
lemma. These are search limits, with no claim of ACL2 compatibility or
logical completeness.

An [induction scheme](inductive-proofs.md#induction-from-definitions)
records the predicate, measure, generalized parameters, definition when
applicable and branch proofs. A specialized hypothesis records its actual
arguments, conclusion and premise proofs. Generalization records the fresh
variable, original term and strengthened statement. Replay regenerates all
these fields. The trusted code includes the general induction and
substitution checks, the translation of definitions and the existing
primitive and arithmetic reasoning.

A permutation must decrease the term order. This order uses node count,
then structural order. The verifier detects repeated goals and inverse
steps. Each simplifier invocation shares a budget of 96 attempts,
64 replacements and 8 automatic splits across its search tree.
The size limit is 256 plus four times the original goal size. A failed
attempt leaves the remaining proof obligation open. The procedure can miss
valid equalities. It maintains no equivalence classes or saturation worklist.

The JSON report records theorem names, instantiated terms before and after
replacement, premise proofs and dependencies. A local implication records
its source, conclusion and premise proofs. A split records its goal,
condition and both branch proofs. Replay runs the trusted L
verifier again. [SMT certificates](smt-certificates.md) cover the residual
solver queries. The source domain checks still apply to expressions that
disappear during simplification.

## Theory extensions

A *theory extension* is a stage that runs before residual search. It scans
the goal and the current assumptions for the terms a primitive is defined
on, and adds the finite-index facts that define it. The facts are not
assumptions: each one is either a definitional unfolding of the primitive or
a consequence whose premises were discharged by the same procedure. The JSON
report records the rule that introduced them.

The stages run in a fixed order. Each may add facts, or rewrite the goal, so
a later stage can match terms the earlier one exposed:

| Stage | Adds |
|---|---|
| array | shape equalities, cellwise equalities of equal arrays, array observations |
| boundary | `take`/`drop` at a slice endpoint becomes the array or the empty vector |
| extrema | `minimum`/`maximum` are attained and bound the vector |
| ordering | a sorted vector is nondecreasing at every pair of indices |
| selection | `compress` is no longer than its data, and its source positions increase |
| quantified | instances of bounded universals in the assumptions |
| array | runs a second time, because the stages above can expose shapes |
| structural | field equalities of structurally equal values |

Two properties hold for every stage.

* It derives facts from [unbounded observations](#free-subterms) only. A
  term under a quantifier or a callback mentions variables that are rigid in
  the enclosing goal, so a fact about it would not hold of the goal. This is
  the invariant the traversal `free_subterms` in `lib/prove.ml` encodes; the
  extensions do not each re-implement it.
* It records a marker such as `ordering-evidence` or `extremum-evidence`
  beside each fact it adds. The marker keeps a stage from re-deriving the
  same fact, and keeps a later stage from deriving facts from inside it.

The stages are ordinary OCaml functions rather than source rules because the
definitions they add depend on the *type* of the term (rank, element sort,
whether an extent is nonzero) and because some of them rewrite the goal.
A source `rewrite theorem` reasons about value terms and discharges premises;
it cannot inspect the type of what it matched. Extending a primitive
therefore currently means adding a stage, not writing a rule.

### Free subterms

`free_subterms` stops at `forall`, `exists`, `lambda`, a sum arm, a closure
and at the evidence markers above. `exists_expression`, which answers
questions like *does this goal mention a rank?*, deliberately crosses
binders, because an obligation buried in a quantified body still has to be
accounted for. The two traversals are not interchangeable, and a stage that
uses the wrong one lifts a fact out of its scope.

## Trace a premise

In [conditional_rewrite.l](../examples/conditional_rewrite.l), the goal is
`max(x,0)==0`. The rule `cut` requires `x<=0`. The assumptions `x<=y`,
`y<=z` and `z<=0` supply this bound. The assumption `irrelevant>=42`
has no shared symbol with that chain.

```sh
dune exec lc -- prove examples/conditional_rewrite.l --json _build/cut.json
```

The `client` entry in `smt_requests` names `rewrite cut premise 1` and lists
three assumptions. Its `query` identifier also appears under the premise's
`proof` in the goal derivation. The proof of `cut` has a separate entry.

## Standard theory

[rewrite.l](../stdlib/rewrite.l) proves the following rule by simultaneous
vector induction. The simplifier splits on the last Boolean and uses
the prefix hypothesis in both branches.

```text
rewrite theorem maskedSum[n:Nat](mask:Array[Bool,n],x:Array[Integer,n]):
    sum(compress(mask,x))==sum(select(mask,x,0))
proof
    induct (mask,x) by auto
end
```

The rule accepts an arbitrary Boolean mask and an integer vector of equal
length. The remaining proof can compare selected values with another array
at a single arbitrary coordinate. In particular, strict and inclusive
filters can yield equal sums and different lengths.

The same library proves reversal, repeated prefixes, filtered length bounds,
translations of integer extrema and [parent vector laws](parent-vectors.md).
The step theorems use the proved range lemma `stepRange`. The finite
bound follows from ordinary L proofs of `noInjection` and `pigeonhole`. For vectors of
natural numbers, `extendIota` establishes the append equation by array
extensionality. The rule `sumStep` proves the symbolic recurrence
`sum(iota(n+1))==sum(iota(n))+n` using the ordinary theorem `equalSums` and
the append equation for sums. Concrete arithmetic evaluation remains built in.

An arithmetic goal may need a bound on a filtered length. The verifier can
suggest that bound, then applies a checked rule and records the premise
proofs before adding it to the arithmetic context.

The implicit import accepts theorem declarations only. Pattern lookup selects
which proofs to check. Before use, the verifier runs the ordinary theorem
checker in isolation, with the implicit import disabled. Explicit dependencies
are checked first. Client assumptions cannot enter these proofs. The library
is cached within one verification and its source digest accompanies uses.
Dune installs the file at
`share/l_language/rewrite.l` under the installation prefix. Set `L_STDLIB`
to a directory containing `rewrite.l` to select a different checked theory.

To check the library without any implicit theorems, select an empty theory
for that command only. The ordinary import remains available for clients.

```sh
theory=$(mktemp -d)
touch "$theory/rewrite.l"
L_STDLIB="$theory" dune exec lc -- prove stdlib/rewrite.l
rm "$theory/rewrite.l"
rmdir "$theory"
dune exec lc -- prove examples/positive_sum.l --json _build/positive-sum.json
dune exec lc -- replay examples/positive_sum.l -o _build/positive-sum.json
```

A checked source function can supply a rewrite interface:

```text
fun zero(x:Integer) => (r:Integer) effects {} do return x-x end
rewrite theorem zero_def(x:Integer):zero(x)==0
proof show zero(x)==0 by auto end
fun use(x:Integer,y:Integer) ensures zero(x)*y==0 do end
```

The original domains are checked. The simplifier tries established rules before
unfolding local calls, so a library symbol can remain the head of its own laws.
Checked contracts can also describe loops and recursive functions. Simple local
recursive definitions may unfold one step during induction; the original
induction hypotheses remain available. Function contracts are established before
the theorems that consume them, so a circular function/theorem dependency cannot
certify itself. See [library observations](library-observers.md) for examples and
the remaining higher-order and resource boundaries.
