# The choice-free audit (milestone S4)

> The numbers in this document follow the previous draft of the manuscript, LaTeX source `ad62fd3a`. [`statement-map.tsv`](statement-map.tsv) and the [map of that draft](https://github.com/uzum4ke/EffectiveDomainTheory/blob/dcd9be6/docs/statement-map-ad62fd3a.tsv) list each label with its number in the new and the old draft. Lean names and links are the current ones: milestone R2 of the [revision plan](revision-plan.md) moved the modules into folders and renamed some declarations.

This audit checks the claims of the standalone that certain constructions use no external choice. It covers Remark 4.1, Lemma 4.2, Theorems 4.7–4.8, Lemma 25.5, Proposition 25.6, Remark 26.2, Theorem 27.1, Proposition 27.2, Corollary 27.3, Theorem 39.1(4) and Theorem 39.2. The rows of these statements in the [index](standalone-index.md) name the Lean declarations.

## What the manuscript claims

Remark 4.1 shows that projectivity of every partitioned assembly entails choice in the external category of sets. Upstream EffectiveTopos proves that projectivity as `RealizabilityObject.exists_lift_of_partitioned`. Its proof selects a realizer for each element through `Assembly.realizer`, which uses `Classical.choose`.

Lemma 4.2 replaces that lift by a lift by uniqueness, into a modest target. The other statements above build their streams, values, proof covers and search witnesses from Lemma 4.2. Section 2 takes the structure of `Eff` as a topos for granted: its exponentials, power objects, images and quotients. In the external metatheory, `Eff` is also the exact/lex completion of partitioned assemblies, and that description depends on external choice. The claims of S4 concern the constructions of the paper, not how the metatheory builds the topos.

## Why the axiom audit cannot decide this

Mathlib uses `Classical.choice` throughout, for instance for decidability instances and the subobject lattice. So every declaration of the library depends on `Classical.choice`, and `collectAxioms` cannot tell external choice apart from that background. The audit instead walks the dependency graph and looks for the specific constants that select witnesses.

## How to run it

```sh
lake build
lake env lean scripts/ChoiceWalk.lean
```

The script [`scripts/ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) uses Lean `v4.37.0-rc1` and EffectiveTopos at commit `b037068f0bdd7b4e9591458f12b909f8901ad632`. The results below are for the commit that adds this document. Milestone S10 reran the walk at `7ad0c74` with identical output ([verification audit](verification-audit.md#the-choice-sensitive-constructions)).

## The walk

**Roots.** The roots are all 200 declarations of the nine S4 modules:

- [`ModestLift`](../EffectiveDomainTheory/Semidecidability/ModestLift.lean)
- [`ChoiceFreeTruth`](../EffectiveDomainTheory/Semidecidability/ChoiceFreeTruth.lean)
- [`ChoiceFreeCovers`](../EffectiveDomainTheory/Semidecidability/ChoiceFreeCovers.lean)
- [`ChoiceFreeFoundation`](../EffectiveDomainTheory/Semidecidability/ChoiceFreeFoundation.lean)
- [`ModestProofCovers`](../EffectiveDomainTheory/Realizers/ModestProofCovers.lean)
- [`ModestSearch`](../EffectiveDomainTheory/Realizers/ModestSearch.lean)
- [`ModestPartialMaps`](../EffectiveDomainTheory/Realizers/ModestPartialMaps.lean)
- [`ModestPresentation`](../EffectiveDomainTheory/Realizers/ModestPresentation.lean)
- [`ModestIndexLift`](../EffectiveDomainTheory/Programs/ModestIndexLift.lean)

One declaration is excluded: `Relative.exists_section_of_partitioned_projectivity`. It is the converse in Remark 4.1, which derives a splitting from projectivity on purpose.

**Closure.** The walk follows every constant used in the type or value of a root, transitively. The closure has 13,866 constants.

**Forbidden constants.** The walk reports any path to:

- `EffectiveTopos.Assembly.realizer`;
- `EffectiveTopos.Assembly.exists_lift_of_partitioned`;
- `EffectiveTopos.RealizabilityObject.exists_lift_of_partitioned`.

**Result: no forbidden constant is reachable.**

## Substitutions

Some general lemmas of the library prove a proposition through projectivity, although a choice-free proof of the same proposition exists. Lean records which proof a declaration was given, so the walk would follow the projective proof. Instead, the walk follows the choice-free proof. Each pair below has the same statement, and the script checks each pair by `rfl`, that is, by proof irrelevance.

| Lemma | Its proof reaches | Followed instead |
| --- | --- | --- |
| `RealizabilityObject.exists_truthFunction` (upstream) | `exists_lift_of_partitioned` | `ChoiceFree.exists_truthFunction` |
| `Relative.numeral_recursion_exists` | `exists_lift_of_partitioned` | `ChoiceFree.numeral_recursion_exists` |
| `Relative.exists_bitCases` | `exists_lift_of_partitioned` | `ChoiceFree.exists_bitCases` |
| `Relative.sup_imageSubobject_sum` | `exists_lift_of_partitioned` | `ChoiceFree.sup_imageSubobject_sum` |
| `Relative.imageSubobject_eq_of_transport` | `regularProjective_quotientObject`, then `exists_lift_of_partitioned` | `ChoiceFree.imageSubobject_eq_of_transport` |
| `Relative.ExtPartialMap.exists_perLift` | `exists_lift_of_partitioned` | `ChoiceFree.exists_perLift` |
| `Relative.PartialPresentation.test_transfer` | `exists_lift_of_partitioned` | `ChoiceFree.PartialPresentation.test_transfer` |
| `Relative.ExtModel.toModel._proof_3` (validity of the axioms) | `ProofCover.toProofNames`, then projectivity | `ChoiceFree.ExtModel.toModel_valid` |
| `Relative.semidecidable_denoteRaw_iff` | `exists_lift_of_partitioned` | `ChoiceFree.semidecidable_denoteRaw_iff` |
| `Relative.instIsRegularEpiRealizabilityObjectEvaluator` | `specialize`, then `Assembly.realizer` | `ChoiceFree.isRegularEpi_evaluator` |
| `Relative.overt_iff_splitSearchPresentation` | `exists_stream_of_semidecidable`, then `regularProjective_quotientObject` | `ChoiceFree.overt_iff_splitSearchPresentation` |

**The last three pairs need a nondegenerate algebra.** The choice-free proofs lift through the modest stream object, which is modest only when numerals are distinct. Those three substitutes assume `[Nontrivial A]`, so a substitution is valid only inside a declaration that assumes it too. The walk lists the roots that reach each of them and reports any whose statement does not mention `Nontrivial`:

| Substitute | Roots reaching it | Without `Nontrivial` |
| --- | --- | --- |
| `ChoiceFree.semidecidable_denoteRaw_iff` | 18 | 0 |
| `ChoiceFree.isRegularEpi_evaluator` | 5 | 0 |
| `ChoiceFree.overt_iff_splitSearchPresentation` | 4 | 0 |

`Eff` is `RT(K₁, K₁)`, with upstream's `TuringMachine.nativeAlgebra` on `ℕ`, so `Nontrivial ℕ` holds and every S4 statement applies to `Eff`.

## The frontier

Upstream builds the exponentials of assemblies with carriers of set functions. Their universal property selects a function by a projective lift. The walk records two constants of that property and does not enter them:

- `EffectiveTopos.Assembly.InternalEquivalence.uncurry_surjective`;
- `EffectiveTopos.Assembly.InternalEquivalence.exists_functionFamily`.

Each is reached by the same 23 roots. These roots use internal hom-objects, for instance `X ⇒ Σ` in search and evaluation, or the exponentials inside proof covers and partial maps:

- `ChoiceFree.exists_feedbackCode`, `ChoiceFree.exists_iterCode`
- `ChoiceFree.exists_opName`, `ChoiceFree.exists_posStream`, `ChoiceFree.exists_relCover`, `ChoiceFree.exists_relProof` (with its auxiliary `_proof_1_1`), `ChoiceFree.exists_search`
- `ChoiceFree.ExtArrow.exists_relProof_of_name`, `ChoiceFree.ExtData.exists_axiomProof`, `ChoiceFree.ExtModel.toModel_valid`
- `ChoiceFree.exists_specialize_eq`, `ChoiceFree.isRegularEpi_evaluator`, `ChoiceFree.overt_iff_splitSearchPresentation`, `ChoiceFree.search_on_general_carrier`
- `ChoiceFree.sup_imageSubobject_sum`
- `Relative.Formula.proofCover_isModest` (with its auxiliary `_f`), `ChoiceFree.Formula.sequent_valid_iff`, `ChoiceFree.Formula.substitute_compare`
- `ChoiceFree.ExternalPartial.isEquivalence_realizeModest`, `ChoiceFree.ExternalPartial.realizeModest_essSurj`, `ChoiceFree.ExternalPartial.realize_full`

Section 2 of the manuscript takes cartesian closure as part of the structure of the topos, so these uses belong to the background. They are not constructions of the paper.

## The remaining uses of choice

The walk lists every constant of the closure from this library or from EffectiveTopos whose own term applies `Classical.choice`, `Classical.choose`, `Exists.choose`, `Nonempty.some` or `Quotient.out`. There are 94, auxiliary proofs included. None makes a non-unique selection for each member of an external carrier, which is what Remark 4.1 forbids. They fall into two kinds.

**Uniquely determined values.** Unique-value comprehension, as in Section 2: the property has exactly one witness.

- `Relative.uniqueChoice`, `Relative.PER.trackerValue`, the value of a partial computation
- `Relative.ExtPartialMap.value`, `Relative.ExtPartialMap.toPartial`, `Relative.ExtPartialMap.compStream`, `Relative.PartialPresentation.domValue` (unique by `ExtPartialMap.value_eq`, `existsUnique_toPartial`, `existsUnique_domValue`)
- `Relative.ExtData.op`, `Relative.evaluationMap`, `Relative.assembly_domain_comp` (maps by descent along an epimorphism, and `uniqueChoice`)
- `Truth.cond`, `PartialMapClassifier.name`, `FiniteReturns.undefined`, `IsNaturalNumbersObject.lift`, `RealizabilityObject.truthRepresentation` (maps fixed by a universal property)
- `Admitted.sumIso`, `FiniteSums.IsDisjointUnion.isColimit`, `FiniteSums.isInitialOfDegenerate`, `OmegaCat.isInitialOfDegenerate` (maps out of coproducts and initial objects)
- the upstream maps `Assembly.embedding_full`, `Assembly.coverDesc`, `Assembly.curry`, `Assembly.embeddedEqualizerIsLimit`, `Assembly.embeddedExponentialHomEquiv`, `InternalEquivalence.curry`, `InternalEquivalence.FunctionFamily.precomp`

**One witness of one proposition.** These choices are not indexed by the elements of a carrier.

- Fixed codes of the models: `Oracle.sOne`, `Oracle.algebra`, `Oracle.app`, `Oracle.universal`, `Registers.interpreter`, `Registers.interpreterBound`, `Registers.eval_spec`. Each is a natural number or program that witnesses a closed statement.
- One presentation of each object or relation, from upstream's construction of the topos: `RealizabilityObject.equalityPrograms`, `RealizabilityObject.partitionedPresentation`, `RealizabilityObject.assemblyPresentation`, `RealizabilityObject.assemblyPullback`, `RealizabilityObject.assemblyCover`, `RealizabilityObject.EqualityPrograms.ofPredicate`, `Realizability.Relation.representative`. Each presentation is fixed once for its object. The arrows of `Eff` built from them do not depend on the choice, since an arrow is a class of relations modulo entailment.

The walk prints the full list.
