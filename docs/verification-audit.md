# Verification audit

> The numbers in this document follow the previous draft of the manuscript, LaTeX source `ad62fd3a`. [`statement-map.tsv`](statement-map.tsv) and the [map of that draft](https://github.com/uzum4ke/EffectiveDomainTheory/blob/dcd9be6/docs/statement-map-ad62fd3a.tsv) list each label with its number in the new and the old draft. Lean names and links are the current ones: milestone R2 of the [revision plan](revision-plan.md) moved the modules into folders and renamed some declarations.

This is milestone S10 of the [formalization plan](formalization-plan.md). It checks the library and the [index](standalone-index.md) of *Synthetic Computability via Effective Domain Theory* as a whole, and records the results.

**Commit tested:** `7ad0c745651642990d00774d26b08b8532d9579c`, with Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` and EffectiveTopos at `b037068f0bdd7b4e9591458f12b909f8901ad632`. Every result below is for that commit.

**Summary.**
- The root build passes.
- No library source contains `sorry`, an axiom or an unchecked escape.
- Every constant of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
- All 332 rows of the index are complete and name the declarations that prove them.
- The choice-free walk of S4 reproduces its result.
- A clause-by-clause review of every row against the manuscript found two clauses that the library did not prove in the stated form. S10 adds a short proof of each. Every other finding was a documentation error in the index, now corrected.

## Build

`lake build` on the root module [`EffectiveDomainTheory.lean`](../EffectiveDomainTheory.lean) completes (5527 jobs) with no errors.

- The library has 385 modules. The root imports 368 of them directly. The other 17 are older modules that the root reaches through imports: `Dcpo`, `Distributors`, `Ideals`, `IndexedLogic`, `InternalFrames`, `InternalLogic`, `Lifting`, `OmegaEnrichment`, `OmegaObjects`, `Overtness`, `PartialMapClassifier`, `Presheaves`, `Rosolini`, `ScottFunctionObjects`, `StrongLifting`, `UpperCharacterAdjunction` and `UpperPredicates`.
- The root imports directly each of the 62 modules added since the Part I ledger closed at `6c36b55`, including the two added in S10.
- A scan of every library source for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` and `partial def` finds none outside comments. The audit script has one `partial def`, its traversal of definitions. It is not part of the library.

## The index audit

The script [`scripts/IndexAudit.lean`](../scripts/IndexAudit.lean) checks the index against the compiled library. Run it with `lake env lean scripts/IndexAudit.lean` after `lake build`. It imports the root and the two upstream modules that the root does not import, Topos.GlobalAdjunction and Topos.Sheafification, so the names the index cites from them resolve.

| Check | Result |
| --- | --- |
| Rows read | 332: 261 statements and 71 displays |
| Backticked names that are constants (matched as a suffix of the full name) | 2,534 of 2,556 |
| Backticked names that are neither constants nor modules | 20, all notation: `K₁`, `Eff`, `PCA`, `TrAsm`, `Ap_trk`, `I_α`, `C_α`, `↓g_k`, … |
| Incomplete rows | 0 |
| Statement rows whose Lean column names no constant | 0 |
| Constants attributed to a module, in parentheses, that does not declare them | 0 |
| Rows with model `Eff` | 37, each naming a constant stated about `Eff` |
| Statement rows naming a constant stated about `Eff` | 79 |

A constant is stated about `Eff` when its type mentions `K₁` (`TuringMachine.nativeAlgebra`), directly or through the library's definitions.

The first run found ten module attributions that did not match. These rows named a module that only re-exports a declaration or uses it: 5.4, 13.2, 15.5, 16.3, 26.2 (two rows), 27.3 and 44.2. Each row now names the declaring module.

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
| Every constant of the library (`collectAxioms`) | 27,708 | subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Every constant the index names (`collectAxioms`) | 2,409 | subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Walk through the bodies of the whole library | 131,843 reachable | `propext`, `Classical.choice`, `Quot.sound` |

No other axiom occurs. In particular `sorryAx` does not occur. The body walk does not use the axiom data stored in the oleans: it follows the type and value of every constant.

## The choice-sensitive constructions

S4 constructs two kinds of fixed-carrier lifts without external choice: the lifts into modest targets (Lemma 4.2 and its uses in 25.5–27.3, 39.1(4) and 39.2), and the index lift of 44.2. The script [`scripts/ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) inspects their proof paths, as the [choice-free audit](choice-free-audit.md) describes. Rerun at the commit tested, its output is identical to the run of S4:

- 200 roots, with a closure of 13,866 constants;
- no forbidden constant is reachable;
- the same two frontier constants, each reached by 23 roots;
- every root that reaches one of the three conditional substitutions (18, 5 and 4 roots) assumes `Nontrivial`;
- the same 94 local uses of choice, each of a uniquely determined value or of one witness of one proposition.

## Row review

Each row was checked clause by clause against the manuscript. A script bundled, for each row, its index cells, the statement from the LaTeX source and the elaborated Lean signature of every declaration it names, with structure fields. One reviewer at a time read a bundle against the manuscript and the Lean sources. It checked every clause (naturality, parameters, internal and enriched forms, commuting equations), the comparison for each change of representation, the route and the model. Each finding was then checked in the source before the index changed.

| Bundle | Rows | Findings |
| --- | --- | --- |
| Theorems A–C, Parts I–II | 67 | 3.3, 5.1 and 9.3 omitted declarations that carry a clause |
| Part III | 65 | 16.3 and the rows that use `2` needed the comparison `2 = 1 + 1`; 19.12 and 19.13 omitted declarations; two routes were mislabelled (15.4 and 43.4 are new proofs) |
| Part IV, Appendix | 24 | six Model cells omitted `[Nontrivial A]`; 25.3, 25.5, 25.6 and 26.2 omitted declarations |
| Part V | 45 | 30.3, 34.7, 34.8, 34.15, 34.17, 34.19, 34.21 and 35.5 omitted declarations; 34.6 was missing from the note on preorders |
| Part VI, §§38–39 | 30 | three Model cells omitted `[Nontrivial A]`; 38.17 omitted semantic equality; 38.4 misstated its setting; the pairing of 38.12 is now recorded as a difference of form |
| Part VI, §§40–45 | 30 | 42.1 needed `2 = 1 + 1`; 40.10 needed `K₁` to have an undefined application; 41.3, 43.3, 43.4, 44.1 and 44.4 omitted declarations; the Model cells of 40.10 and 41.3 were imprecise |
| Displays (3.1)–(31.2) | 36 | (5.2) and (30.1) omitted declarations; (5.1) uses the manuscript's alternative form of `L Y`, now recorded |
| Displays (31.3)–(44.3) | 35 | (34.10) and (34.12) omitted the comparisons with the trace on `K_Σ` and with the guarded process; (34.11) and (34.12) omitted naturality in parameters; (34.13) is a definition, so its Claimed value is now "no" |

Two clauses had no proof in the form the manuscript states. S10 adds a short proof of each:

- **`2` is `1 + 1`.** The generic setting has no coproducts, so the library takes `2` to be the object of decidable truth values. [`DecidableTwo`](../EffectiveDomainTheory/PartialFunctions/DecidableTwo.lean) proves that in every `RT(B, A)`, hence in `Eff`, this object is the coproduct `1 + 1`: `Relative.twoIsoBits` identifies it with the bits, and `Relative.twoCoproduct` gives the coproduct. Rows 16.3, 31.4, 32.2, 35.5, 36.1, 36.2 and 42.1 cite it.
- **Remark 40.10 in `K₁`.** The first clause needs an undefined application. [`CompilersEff`](../EffectiveDomainTheory/Programs/CompilersEff.lean) shows that the looping machine gives one in `K₁` (`Compilers.nativeAlgebra_app_loop`), and states both clauses there.

Every other finding was a documentation error: the proof was in the library, and the index named it incompletely, or misstated the model, route or Claimed value. Each is corrected. The route counts after the review are in the index's [coverage section](standalone-index.md#coverage).

## Unresolved dependencies

- **Upstream exponentials.** The universal property of the exponentials of assemblies selects a function by a projective lift (`Assembly.InternalEquivalence.uncurry_surjective`, `Assembly.InternalEquivalence.exists_functionFamily`). The choice-free walk does not enter these two constants. Section 2 of the manuscript takes cartesian closure as part of the structure of the topos, so they belong to the background, as the [choice-free audit](choice-free-audit.md#the-frontier) explains.
- **Upstream modules outside the root.** Two upstream modules that the index cites are not imported by the library: Topos.GlobalAdjunction and Topos.Sheafification, which supply `RealizabilityObject.globalAdjunction` and `RealizabilityObject.doubleNegationSheafification` for the note on 16.6. The audit script imports them. CompilersEff imports a third upstream module that no other library module imports, Computability.TuringMachine.Examples, for the looping machine. The oleans of all three were rebuilt before the audit, since upstream modules outside the library's imports can have stale build products.

## Reproducing

```sh
lake build
lake env lean scripts/IndexAudit.lean
lake env lean scripts/ChoiceWalk.lean
```

The first two upstream modules must be built before the index audit: `lake build EffectiveTopos.Topos.GlobalAdjunction EffectiveTopos.Topos.Sheafification`.
