# The Lean formalization

What `lean/` proves and assumes. Building it: [`lean/README.md`](../../lean/README.md).
Everything builds with the pinned Lean 4.34.1, with no `sorry`, no axiom beyond
Lean's `propext`, `Classical.choice` and `Quot::sound`, and no third-party
dependency.

## Trust

- The kernel's consistency and normalization cannot be proved in Tauto itself
  (Gödel's second theorem), so its model is proved in Lean. No axiom may be
  added to Tauto for kernel soundness before a Lean proof of `Consistent`
  exists.
- That `check/core.rs` implements the model is trusted and only tested
  (`crates/tauto/tests/kernel_diff.rs` fails if the Rust kernel accepts what the
  model rejects).
- Statements about Tauto's object languages are also proved in Tauto (`std/`,
  `meta/`), axiom-free except `Quot::sound` where `check.axioms` allows it.

## The kernel calculus

The kernel's pure stratum (`Γ ⊢ A : Sort u`, `Γ ⊢ t : A`): conversion and
proof erasure depend only on total, effect-free computation, and `Prop` is
proof-irrelevant with controlled elimination. The calculus must keep:

- proof and type equivalence independent of ambient effects;
- totality of `ε = ∅` by the rules, even with multi-shot handlers;
- effect keys not judged distinct merely because they are not yet
  definitionally equal;
- user axioms never introducing runtime reductions.

## Modules

| Module | Proves |
|---|---|
| `Proto/ListSet.lean` | lists as finite sets; shared by rows and tags |
| `Proto/Effects.lean`, `Tags.lean` | effect-instance equivalence and row union under equivalent operands |
| `Proto/Budget.lean`, `Choice.lean` | branches share one resumable budget. The pending trees contain exactly one node per remaining step, and completion returns leaves in resumption order |
| `Proto/Cycle.lean`, `Collect.lean`, `Analysis.lean`, `Memory.lean` | strong references form no cycle, reference counting frees exactly the unreachable objects, and the cycle analysis is sound ([`shared-levels.md`](shared-levels.md)) |
| `Proto/Core.lean` | renaming composition and type safety of a small pure core. Its evaluator implements the call-by-value step relation and preserves typing at every fuel bound |
| `Proto/Nib/Typing.lean`, `Safety.lean`, `EmptyRow.lean` | Nib core typing, preservation, progress, `budget_bounded`, and that a term of empty row is not captured part-way ([`semantics.md`](semantics.md)) |
| `Proto/Nib/Div.lean`, `Halt.lean`, `Good.lean`, `Unfold.lean` | a row without `div` halts, by a logical relation |
| `Proto/Nib/Kind.lean`, `Lin.lean`, `Own.lean`, `Unique.lean`, `Init.lean`, `InitMove.lean`, `InitFrame.lean`, `InitStep.lean`, `Duplicate.lean`, `Touch.lean`, `Borrow.lean`, `BorrowStep.lean`, `BorrowHeap.lean` | ownership and the borrow check ([`ownership.md`](ownership.md)「Lean proofs」) |
| `Proto/Kernel/*` | the kernel model: confluence, subject reduction, normalization, consistency, quotients, the bidirectional checker, numerals and `+ * -` |
| `Proto/Handlers.lean` | adequacy of the computation-tree reading of handlers ([`effect-proofs.md`](effect-proofs.md)); `&mut` as one state per name agrees with a store when names do not alias. Bind threads store updates, and cells outside the lent names retain their contents. Relocation preserves results and named contents when it preserves aliasing and initial named contents |
| `Proto/HandlerVM.lean` | finite executions of single-argument handler and continuation instructions simulate the handler machine, including capture and return to the invoking arm |
| `Proto/Macro/*` | hygiene and expansion ([`macro-semantics.md`](macro-semantics.md)「Lean modules and obligations」) |

## The kernel's own model

The core (de Bruijn terms, impredicative `Prop`, cumulative sorts, `Pi`, `Nat`
with a dependent eliminator) is modelled in Lean (`Proto/Kernel/`) and again in
Tauto (`meta/Kernel*.taut`), proving the same substitution algebra, confluence,
`Pi` injectivity, weakening and subject reduction. `meta/kernel.taut` adds a
checker that returns its typing derivation. Its bounded weak-head evaluator
records forward reduction steps. Splitting the fuel across two runs gives the
same term as a single run. Under a well-formed context, every result of
evaluating an accepted term retains its checked or inferred type. The residual
term is tested for another head step even at the fuel boundary. In Lean,
`runHead` returns a certified weak-head normal form or a reachable residual
with another head step. Every strongly normalizing input has sufficient fuel.
The surface `Nat::ind` requires a motive of type `Nat → Prop`. The
declarative `natRec` rule in Lean and Tauto admits `Nat → sort s` for
any level `s`. Specializing it to level zero gives the typing derivation
for a proposition-valued motive. The executable checker in `meta/kernel.taut`
checks the motive against `Nat → sort 2` using cumulativity.

Numerals and `+`, `*`, `-` on `Nat` (`Lit`, a number below `2^256`, and the primitive operators of
`core.rs`) are abbreviations in the model (`Literals.lean`): `lit k` is
`succ^k zero`, and each operator is `natRec` with the motive `λ_. Nat` by
recursion on its second operand. On two numerals each reduces to the numeral
of the result (`add_lit`, `mul_lit`, `sub_lit`), which is what the kernel
writes at once, and each is typed `Nat`. A result of `2^256` or more is left
unreduced by the kernel, which only makes it convertible to less.
`kernel_diff.rs` generates numerals and the three operators and gives the
model their expansion.

For `Nat::eq` and `Nat::lt`, `NatCompare.lean` models the constructor
equations in the prelude and the comparison of equal-width sequences of
64-bit limbs. For the kernel's four limbs, `eqShortcut` and `ltShortcut`
give the same Boolean as unfolding the prelude equations on the represented
natural numbers. In `meta/nat_compare.taut`, the constructor equations agree
with `Nat::eq` and `Nat::lt` for all natural arguments. Typing and reduction of
the prelude declarations as kernel terms remain outside this model.

### Rules of `core.rs` outside the model

What the kernel decides with these is trusted on the Rust code and its unit
tests, except for the separately modelled properties described here.

| Rule in `core.rs` | Where | What would bring it in |
|---|---|---|
| Inductive families other than `Nat`, their eliminators and iota | `add_inductive`, `Core::iota` | a model of a general inductive schema |
| Unfolding of declared names and `let` values (delta) | `Core::unfold_head`, `Core::def` | a context of definitions in `Typing` |
| η for functions in conversion | `Core::conv_nodes` | an η rule in `Conv` |
| Proof irrelevance in conversion | `Core::conv` | `Prop` irrelevance in `Conv` (the model's `Conv` is untyped) |
| Universe level variables and polymorphic constants | `level.rs`, `universe.rs` | levels as terms in `sort` |
| `Nat::eq`, `Nat::lt`, `Nat::sub`, `Nat::div_nz`, `Nat::rem_nz` computed on numerals | `Core::numeric` | the prelude definitions as kernel terms, as in `Literals.lean` |
| `Nat::divmod` and comparisons taken past a large offset `x + n` at once | `Core::divmod_offset`, `Core::offset_view` | an equation of the unfolding over `x + n`, `n ≥ 2^12` |
| Turns of a loop over a number taken at once | `Core::repeat` | the same, for the eliminator applied again |
| `Quot` and its constants | `Core::quot_iota` | modelled apart (below), not in `kernel_diff.rs` |

## Normalization and consistency

- **K** is the kernel core; **K_pred** is K with predicative `Π` (embedding
  into K, but not the Rust kernel, whose `Prop` is impredicative).
- Proved: strong normalization of K_pred (`typedP_sn`), its consistency
  (`consistent_pred`), and for full K consistency given normalization
  (`consistent_of_sn`) plus canonical forms.
- Missing: normalization of K. Reducibility candidates fail at the
  impredicative `Π` (the model graph is not well-founded), candidate valuations
  need domain-annotated λ, set models need ω inaccessibles, and no
  step-preserving translation to Church λ was found. A possible route is to
  erase proofs first, normalize the predicative remainder, then normalize
  proofs.
- Porting the proof to Tauto needs `Acc`, function-indexed families, choice
  and `propext`, which Tauto lacks.

## The quotient constants

`Quot`, `Quot::mk`, `Quot::lift` and `Quot::ind` with their computation rules
are conservative over K and K_pred (`Quotient.lean`): erasure maps each to the
carrier or an application. `Quot::sound` cannot be justified by erasure; it
holds in a realizability model reading types as partial equivalence relations
(`QuotEq.lean`, `PerModel.lean`, `QuotSound.lean`), proving consistency with
`Eq`, `Eq::rec` and `Quot::sound` over the predicative core. The model puts
`Eq(A, x, y)` in the sort of `A`, where the kernel puts it in `Prop`.

## The bidirectional checker

The checker is modelled as relations (`Bidir.lean` and neighbours). Proved:
soundness of the relation (not of the running checker), completeness of
conversion and subtyping for strongly normalizing terms, uniqueness of normal
forms, and completeness of checking for normal terms given normalization.

`meta/kernel_bidir.taut` derives Π formation, λ checking, application
synthesis for non-λ heads, and subsumption from the running checker's
successful subcalls. For functions taking `f : Nat → Nat` whose bodies are
built from zero, successor, and application of `f`, both `tc` and `Bi`
accept `Nat` as the expected codomain and reject `sort 1`. They also accept
when the expected function type is under an identity β-redex.
`check_closure` gives a sufficient fuel bound for every body and every
additional amount of fuel. `BidirNatBody.lean` proves the same verdict in
both directions for `Bi`. Both models synthesize the universe of the
polymorphic identity's type at every level, including zero.

For a syntactic λ in function position, `redex_from_inference` derives
the instantiated result type from synthesis of the argument and body and
formation of the inferred domain. This branch accepts the identity applied
to a sort at every universe level and rejects a bare λ argument at every
fuel bound. In a well-formed context, `Bi.lambdaAppBoundary` shows that
the declarative application and its β-reduct have the same instantiated
type, while neither mode of `Bi` admits the syntactic redex.
For a body `t` independent of the binder, `discardedArgumentIff` in Lean
and `discarded_argument_iff` in Tauto characterize declarative typing in a
well-formed context: `(λ_. t) a` has type `T` exactly when `t` has type `T`
and `a` has some type.

What the Rust kernel must match: impredicative `Prop` only at `imax`;
conversion compares needed subterms recursively after weak-head reduction; a
β-redex's argument is typed before reduction (otherwise `(λx. 0) Ω` would be
typed by its reduct). Call-by-need sharing and the memo of nodes found
different add no rule: reused forms are `Red1` steps already taken, and the memo
can only reject.

## Ported to tauto

`meta/` and `std/` re-prove the object-language results: `core.taut` (type
safety), `renaming.taut`, `row.taut` (lists as sets), `effects.taut`,
`budget.taut`, `identity.taut`, `typing.taut`, `syntax.taut`, `memory.taut`,
`Kernel*.taut` and `macro_scope.taut`. Inversion uses a `match` that unifies
indices through generated no-confusion.

## Open questions

- Normalization and consistency of K with impredicative `Prop`.
- Consistency with `Quot::sound` when `Eq` over `Type` lives in `Prop`.
- Correspondence between the running checkers and `Bi` beyond the common
  judgments above, accounting for their different synthesis rules.
- The `natRec` motive differs between the three checkers.
- Numerals of `2^256` or more in the kernel: the model's literals (`Literals.lean`)
  have no bound, so arithmetic past `2^256` would follow them, but the core
  does not compute it.
- Using the VM (`totes/vm`) during checking first needs a proof that it agrees
  with the Rust VM (`crates/tauto-vm`) on every program.
- For macros: use-preserving replacement at arbitrary executable positions
  and the implementation's hygiene.
