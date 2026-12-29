# Verification audit

This is milestone R10 of the [revision plan](revision-plan.md). It checks the library and the [index](standalone-index.md) of *Synthetic Computability via Effective Domain Theory* as a whole, against the revised manuscript (LaTeX source `569bcc22`), and records the results. The [audit of the previous draft](https://github.com/uzum4ke/EffectiveDomainTheory/blob/fb0b625/docs/verification-audit.md) is at commit `fb0b625`.

**Commit tested:** `d5195c59cb04fef3f31811d59da0194915149dec`, with Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` and EffectiveTopos at `b037068f0bdd7b4e9591458f12b909f8901ad632`. Every number below is for that commit.

**Summary.**
- The root build passes.
- No library source contains `sorry`, an axiom or an unchecked escape.
- Every constant of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
- All 269 numbered statements, Theorems A–C, the 76 displays and the 40 listed claims of the running text have a row in the index. All 456 rows are complete and name the declarations that prove them.
- The walk that checks the claims of "without external choice" finds no forbidden constant.
- The final review found seven places where Lean proved less than the text or stated it for a different object. All are now proved in the form of the text ([below](#row-review)). The review read 46 of the 269 statements, the running text and Theorems A–C.

## Build

`lake build` on the root module [`EffectiveDomainTheory.lean`](../EffectiveDomainTheory.lean) completes (5807 jobs) with no errors. What remains are linter warnings, mostly about style.

- The library has 524 modules. The root imports each of them directly. Of these, 17 are in [`Extensions`](../EffectiveDomainTheory/Extensions), for results that the manuscript does not state. No other folder imports them.
- A scan of every library source for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` and `partial def` finds none outside comments.

## The index audit

[`scripts/statement_map.py`](../scripts/statement_map.py) reads the labels and numbers from the LaTeX source into [`statement-map.tsv`](statement-map.tsv); with `--check` it confirms that the file matches the source. [`scripts/IndexAudit.lean`](../scripts/IndexAudit.lean) then checks the index against that file and against the compiled library.

| Check | Result |
| --- | --- |
| Labels of statements and displays with a row | 349 of 349 |
| Rows | 456: 340 statements, 76 displays, 40 claims of the running text |
| Open rows | 0 |
| Complete rows that name no constant | 0 |
| Backticked names that are constants (matched as a suffix of the full name) | 3478 of 3509 |
| Backticked names that are neither constants nor modules | 30, all notation, file names or commits: `K₁`, `Eff`, `TrAsm`, `I_α`, `fb0b625`, … |
| Constants attributed to a module, in parentheses, that does not declare them | 0 |
| Complete rows with model `Eff` | 36, each naming a constant stated about `Eff` |
| Statement rows naming a constant stated about `Eff` | 89 |

There are more statement rows than statements, because a statement whose clauses have different proofs has one row for each. A constant is stated about `Eff` when its type mentions `K₁` (`TuringMachine.nativeAlgebra`), directly or through the library's definitions.

**Instances in `Eff`.** The generic rows assume structure that has an instance in `Eff`. The script elaborates one `example` for each:

- `Regular`, `MonoidalClosed` and `HasPullbacks`, and enough regular projectives;
- the Rosolini dominance, identified with the native `Σ` of semidecidable truth values (`NativeComparison.sigmaTruth_native`), with its Rosolini numerals (`Relative.isRosolini`);
- overt numerals (`Relative.modelNumerals_overt`) and `⊥ ∈ Σ` (`Relative.bot_mem_sigma`);
- the register realization (`NativeComparison.registerRealization`);
- `Nontrivial ℕ`, the hypothesis `[Nontrivial A]` at `K₁`;
- `2 = 1 + 1` (`Relative.twoCoproduct`).

## Axioms

| Scope | Constants | Axioms used |
| --- | --- | --- |
| Every constant of the library (`collectAxioms`) | 34,119 | subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Every constant the index names (`collectAxioms`) | 3,395 | subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Walk through the bodies of the whole library | 138,475 reachable | `propext`, `Classical.choice`, `Quot.sound` |

No other axiom occurs. In particular `sorryAx` does not occur. The body walk does not use the axiom data stored in the oleans: it follows the type and value of every constant.

## Claims of "without external choice"

The list of axioms cannot decide these claims, because Mathlib uses `Classical.choice` throughout. [`scripts/ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) inspects the proofs instead, as the [choice-free audit](choice-free-audit.md) describes. At the commit tested:

- there are 277 roots, with a closure of 52,825 constants;
- no forbidden constant is reachable;
- the two frontier constants, which belong to upstream's exponentials of assemblies, are each reached by 32 roots;
- every root that reaches one of the four conditional substitutions assumes `Nontrivial` or is about `Eff`;
- there are 118 local uses of choice, each of a uniquely determined value or of one witness of one proposition.

## Row review

The checks above cannot tell whether a theorem says what the text says. Two reviews looked at that.

- **Side by side.** The LaTeX statement and the Lean statement were read next to each other for 46 statements: those which milestones R3–R7 added or restated, and four for which the index had noted a difference in form. They are 3.5, 3.6, 4.1, 4.2, 4.8, 4.12, 8.10, 14.5, 15.4, 15.5, 19.13, 23.1, 25.7, 26.6, 29.1, 30.1, 34.7, 34.12, 34.14, 34.15, 34.17–34.25, 35.3, 35.4, 36.6–36.16, 38.5, 38.13, 38.20 and 40.7. The 40 claims of the running text and each part of Theorems A–C were read in the same way.
- **Paraphrase.** For the same 46 statements a second reader put the Lean statement into words without the manuscript, and the words were compared with the text. The reader worked from the Lean statements, but some search output also showed docstrings, so this reading was not fully blind.

Both readings were done by Claude, not by a person. The other statements were not reread; for them the review of the previous draft stands. Reading can miss things, and the checks above cannot make up for that.

**What the review found.** In each case below the Lean statement was true, but weaker than the text or stated for a different object. The index had noted this for the first two rows only. All of them are now proved in the form of the text.

| Statement | What was missing | Now |
| --- | --- | --- |
| 23.1, 34.7 | the text is about internal posets; Lean stated it for preorders | the statements on posets, in the rows of 23.1 and 34.7 |
| 26.6, 29.1 | the lifting of domains was proved on names, and not on the semantic side | the semantic form, in the rows of 26.6 and 29.1 |
| 40.3–40.7, C(4) | Lean used one arrow for each operation symbol. That needs symbols which can be told apart by the algebra, for example finitely many. The text takes any tracked signature, uniformly in the symbols | the monad, the interpretation, the comparison of names with elements and the invariance under refinement on objects displayed over the sorts, for every tracked signature: `Relative.namedTerms` (UniformTermMonad), `Relative.invariance_uniform_eff` (UniformInterpretationEff), `TheoremC.Terms.interpretation_uniform` (TheoremCEff) |
| 38.13 | the associator and the unitors had no inverses | the inverses, naturality, and the pentagon, triangle and hexagon: `Relative.TrArrow.assocInv`, `Relative.TrArrow.pentagon` (TrackedAssemblies) |
| 36.8 | the compact part `K_X` was computed for a given algebra structure on `X`, which was a hypothesis | the algebra structure and the approximation map are constructed: `NumeralObject.computationAlgebra`, `NumeralObject.computationApproximation` (ComputationShapes) |
| 34.19 | the theorem gave a fixed-point operator and left the Conway identities to separate lemmas; in slices the trace had no formula | `GuardedConwayIdentities` (GuardedConway) is a clause of `InverseDiagram.TemporalTheorem` (TemporalTheory), for `𝒯` and every slice, with the formula of the trace |
| 4.2 | the equivalence `Eff ≃ PAsm(K₁)_ex` was not compared with the inclusion of partitioned assemblies | `ExactLex.inclusion`, `effPartitionedEquivalence_inclusion` (ExactLexCompletion) |

The earlier forms of 40.3–40.7 stay in the library for signatures whose symbols can be told apart. For these, a family of sorts can be given one sort at a time. The example of [§40](standalone-index.md) with infinitely many symbols, `Relative.Componentwise.symbols` (UniformInterpretationEff), is covered by the uniform form only.

Definition 4.2 states the equivalence. Lean does not prove a universal property of the exact/lex completion, and the text does not state one.

## Unresolved dependencies

- **Upstream exponentials.** The universal property of the exponentials of assemblies selects a function by a projective lift (`Assembly.InternalEquivalence.uncurry_surjective`, `Assembly.InternalEquivalence.exists_functionFamily`). The choice-free walk does not enter these two constants. Section 2 of the manuscript takes cartesian closure as part of the structure of the topos, so they belong to the background, as the [choice-free audit](choice-free-audit.md#the-frontier) explains.
- **Upstream modules outside the root.** Two upstream modules that the index cites are not imported by the library: Topos.GlobalAdjunction and Topos.Sheafification, for the note on 15.6. The audit script imports them, so they must be built first, as shown below.

## Reproducing

```sh
lake build
lake build EffectiveTopos.Topos.GlobalAdjunction EffectiveTopos.Topos.Sheafification
python3 scripts/statement_map.py --check
lake env lean scripts/IndexAudit.lean
lake env lean scripts/ChoiceWalk.lean
```
