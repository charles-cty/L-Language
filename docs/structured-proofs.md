# Structured proofs and user theorems

The proof language supports `assume`, `have`, `show`, homogeneous `calc` chains,
and explicit applications of established user theorems:

```text
theorem positiveStep(x:Integer): x>=0 implies x+1>0
proof
    assume x>=0
    have x+1>=1 by arithmetic
    show x+1>0 by arithmetic
end

theorem positivePair(x:Integer): x>=0 implies x+2>0
proof
    assume x>=0
    have x+1>0 by positiveStep(x)
    show x+2>0 by arithmetic
end
```

Each command retains its source position. The checker types every claim and
explicit theorem argument. Claims must have scalar Bool type. Unknown rule
names, wrong argument counts, and type errors are source diagnostics.

## Local proof state

`assume P` introduces the antecedent of the current implication goal. For a
goal `P implies Q`, a successful command changes the pending goal to `Q` and
adds `P` to the local context. Nested implications permit successive commands.
The claimed premise must match the current antecedent. The command cannot add
an arbitrary fact or a user axiom.

`have P by rule` checks the full domain of `P`, then establishes `P`. Only a
successful command adds the proposition to later proof contexts. A failed
`have false` does not make subsequent claims true. `show P by rule` also checks
that `P` matches the pending goal. A successful command closes that goal.

`have P proof ... end` checks a nested proof with its own pending goal.
Its assumptions and intermediate facts stay inside the block. Only a
successfully proved `P` enters the enclosing context. Every nested command
must pass, including commands in a block whose goal has already closed.
The same syntax is available in
[function bodies](function-proofs.md#structured-local-proofs).

The existing `calc` grammar remains available:

```text
theorem twice[n:Nat](input:Array[Integer,n]): input*2==input+input
proof
    show input*2==input+input by arithmetic
end

theorem shifted[n:Nat](input:Array[Integer,n]):
    (input+1)*2==(input+1)+(input+1)
proof
    calc
        (input+1)*2
        == (input+1)+(input+1) by twice(input+1)
    end
end
```

Each `calc` step checks its complete expression domain. The chain must have
at least one step and use one relation: `==`, `implies`, or `iff`. Its endpoints
must match the pending goal. A chain can follow `assume` commands. An empty
proof or an unrelated `show` cannot establish a false theorem. All commands
must pass, including commands before or after a successful goal closure.

Proof comparison respects bound-variable renaming in quantifiers. Free
parameters retain their binding identities. The verifier freshens a referenced
theorem's internal binders before substitution, so an actual argument cannot
become captured by a quantified variable in the theorem.

## Theorem application

`by name(args)` supplies value arguments in declaration order. Dimension
parameters are inferred from stored array witnesses through the existing
checked function-interface rules. Shared dimensions and explicit argument
domains must be established statically. A proof application cannot defer a
shape error to a runtime guard. Products and records retain nested shape
requirements. Unsupported nested shape cases remain unproved.

`by name` uses finite structural matching against the requested claim. The
checker validates inferred scalar types and dimension identities. If a
parameter cannot be determined or matching is insufficient, supply explicit
arguments. Matching does not invent new assumptions or launch a search.

[Generic theorem interfaces](generic-theorems.md) also check inferred rigid
type substitutions. Explicit applications retain those substitutions in
parameters, quantifiers, callbacks, and the instantiated proposition.

A referenced theorem can establish its full proposition or the conclusion of
an implication after all antecedents are established in the current context.
`by auto`, `by arithmetic` and `by reflexivity` invoke the verifier with
the current [rewrite theory](rewriting.md). A user theorem with the same name takes
precedence and must be proved before use.

The verifier traverses theorem dependencies before checking a caller. Forward
references are permitted. A declaration becomes available only after all its
proof and domain obligations pass. Self-references and dependency cycles
cannot provide declaration-only evidence. Unproved imported theorems also
remain unavailable to clients. These checks preserve the execution admission
policy: source theorems are not injected as global SMT axioms or used to remove
runtime checks.

## Modules and reports

An imported theorem needs an explicit export:

```text
module Lemmas
export theorem positive(x:Integer): x>=0 implies x+1>0
proof
    assume x>=0
    show x+1>0 by arithmetic
end
```

An importer uses `by L::positive(value)` after
`import "lemmas.l" as L`. Private theorems remain local. Exported theorem
statements can use public module declarations; their proofs can use private
helpers. Qualified theorem names are resolved separately from executable
function names. Proof commands have no runtime allocation or external effect.

Reports use [the current rules](implementation-status.md#proof-rules). They retain instantiated claims, premise contexts,
`theorem:name` dependencies, and transitive trusted dependencies. Source,
module, or rule changes invalidate replay. Replay reruns the trusted verifier;
reports retain `certificate_checked: false`. Parsing, elaboration,
substitution, rule implementation, domain translation, and the scalar solver
remain in the trusted base. Lean/Rocq semantics remain deferred.

[Nat induction, Boolean cases, and explicit existential witnesses](inductive-proofs.md)
extend these commands with local proof branches. General array/datatype
induction and higher-order theorem parameters require further implementation.
[Function-body `have`](function-proofs.md) applies these rules through an erased
static claim. Other nested proof commands still operate in theorem declarations.

Run [structured_proofs.l](../examples/structured_proofs.l):

```sh
dune exec lc -- prove examples/structured_proofs.l --json _build/structured-proofs.json
dune exec lc -- replay examples/structured_proofs.l -o _build/structured-proofs.json
dune exec lc -- build examples/structured_proofs.l --sanitize -o _build/structured-proofs
_build/structured-proofs
```

[structured_proofs.ml](../tests/structured_proofs.ml) checks implication scope,
successful and failed intermediate claims, explicit/inferred arguments,
forward and cyclic dependencies, alpha-renaming, argument capture rejection,
array/record witnesses, undefined arguments and claims, module visibility,
changed-source replay, CLI functional policy, sanitized native execution, and
an independent asymmetric implication model.
