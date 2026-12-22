# Part I formalization roadmap

Formalize **Synthetic computability in a Rosolini-dominant topos**, §§2–7 (pp. 17–122) of Conor Sheridan’s [*Synthetic Algorithmic Information and Randomness*](./manuscript/Synthetic_Algorithmic_Probability_and_Randomness.pdf), dated 20 October 2026. The endpoint is a Lean account of Theorems A–C and all 182 numbered Part I items, including the examples and counterexamples that delimit the results.

Use EffectiveTopos as a dependency, not a second implementation of the effective topos. Prove the internal domain theory before specializing it to realizability, and construct extensional computation before introducing program names. Include the supporting results from Appendix C where Part I uses them: oracle and function models, raw application, products of searchable presentations, and the internal construction of observation structures. Part I cites the worked examples of C.1 and C.2 only as illustrations ("to follow these results in concrete models"). Of these, the oracle and function algebras, their models, global elements and the open-support direction of Proposition C.2.1 are formalized. The cut addition (C.1.1), the partial Z-recursive functions of C.1.2, C.1.3, C.2.2, the converse of C.2.1, C.2.4 and C.2.5 are not. The stage programs of C.5 are formalized for a fixed staged test, uniformly in its parameter, as Lemmas 7.22 and 7.23 use them. Proposition C.7.1, the numerical implementation of the description search of Section A.1, is not formalized. The certificate type theory of Appendix A and the quantitative theory of Part II are outside this roadmap; §7’s finite descriptions are in scope.

## Starting point and reuse

At the start of the project, EffectiveDomainTheory had only a starter Lean module, and the [EffectiveTopos dependency](https://github.com/uzum4ke/EffectiveTopos) was pinned to `cc93e02485829d18a397522796ebf1982155b24a`. It is now pinned to `b037068f0bdd7b4e9591458f12b909f8901ad632` on upstream's `main`, the merge of its `relative-realizability` branch.

| Layer | Reuse from EffectiveTopos | New work for Part I |
| --- | --- | --- |
| Internal logic | `EffectiveTopos.Topos`, `Topos.Logic`, `Topos.PowerObjects`: elementary-topos structure, the NNO, subobject logic, quantifiers and power-family classification. | A small ambient interface for arbitrary Rosolini-dominant toposes. Some existing logic APIs are specialized to `RealizabilityObject`; provide generic versions or adapters where the manuscript requires them. |
| Semidecision and partiality | `Topos.Partiality`: the finite-hit image, `rosoliniDominance`, `semidecidable_exists_nat`, natural partial-map classification, `rosoliniLiftingMonad`, and `rosoliniStrength`. | General dominance and overtness calculus, then the order-sensitive lift and distributive law. Identify the native instance with the generic construction, including domains and values. |
| Names and realization | `Assemblies.Partitioned`, `Topos.Projective`, `ExactCompletion`, and the realizability relation calculus: tracked maps, projective lifting, proof-relevant predicate entailment, quotients and descent. | A separate ambient name PCA and permitted tracker sub-PCA, modest PERs and split search, plus domain-specific presentation theorems. The existing single-PCA construction is the `B = A` starting point, not a proof of the proper relative case. |
| Numerical computation | `Computability.Abstraction`, the verified native compiler and reference numbering, `nativeReferenceEquivalence`, `Topos.Principles`, and `Topos.Partiality.NumericalPartiality`: abstraction, universal application, specialization, Markov’s principle, and numerical partial-map adequacy. | The internal function and enumerable-set objects; Bauer’s model theorem and its remaining principles; effective-domain semantics of the name cover, finite-information witnesses, and the oracle comparison. |

**Toolchain baseline.** The project now matches EffectiveTopos on Lean and mathlib `v4.37.0-rc1`. The [Lake manifest](../lake-manifest.json) records the resolved revisions and does not depend on a sibling checkout path.

The pinned imports expose `subobject_exists_beckChevalley` in `Topos.QuantifierSubstitution`,
`rosoliniDominance`, `referenceDominance`, and `compareLift_bind` in `Topos.Partiality.Comparison`,
and `exists_partitionedPresentation` in `Topos.Projective`.

Three distinctions should guide the Lean interfaces:

- **Internal versus external.** Interpret order, directedness, observation families and quantification as subobjects and morphisms in context. Mathlib’s external order constructions can guide the Set instance, but cannot replace internal ideals or establish a statement uniformly in a slice.
- **Semantic versus computational.** An observed semantic dcpo has all internal directed suprema. A `JΣ`-algebra requires only the admitted ones. Neither the completed order nor every semantic observation is assumed to be Σ-valued; effective-point evaluation is. The comparison is an equivalence on canonical semantic retracts, not on every observed dcpo.
- **Denotation versus implementation.** Track classified extents and values separately. A regular-epimorphic presentation supplies local names, not a globally chosen name. A raw application equation is not a typed-name validity proof or a least-fixed-point theorem.

## Milestones

The prerequisites below describe proof dependencies, not a requirement to merge everything in numerical order. In particular, the relative model work in M7 can start after M1, and the extensional work in M9–M10 need not wait for the general presentation theorem in M8.

### M0 — Reproducible dependency baseline

Align the toolchains, pin a buildable EffectiveTopos revision and check a minimal downstream import of topos logic, Rosolini partiality, and projective presentations. Record the resolved versions and use narrower public imports rather than depending on upstream example modules. Put reusable changes to PCA or topos foundations upstream where practical; keep domain-specific adapters here. Start a declaration ledger keyed by manuscript number.

**Exit:** A clean checkout resolves the pinned dependencies and builds without a local path override. The import checks identify exactly which native and reference instances are available.

### M1 — Internal logic, Rosolini dominance and overt search

**Covers:** 2.1–2.14. **Depends on:** M0.

Establish the needed finite-limit, exactness, power-object and slice interfaces, with regular images and descent along covers. Define or identify Σ as the image of the finite-hit map and prove its finite closure without choosing stream representatives. Relate dependent conjunction to composition of classified monos. Construct the generic restriction category and strong partial-map classifier, and prove substitution and the laws of restricted existential quantification over overt objects. Adapt the existing native proofs rather than duplicate their stream programs.

**Exit:** The generic interface instantiates in Set and in the existing effective topos. In a nonterminal parameter context, a composite partial map has the expected dependent extent and value, and overt relational composition satisfies Frobenius, Fubini and substitution. Overtness of the NNO is an explicit hypothesis where needed until proved in the realizability models.

### M2 — Internal Ω-enrichment and ordinary ideal completion

**Covers:** 3.1–3.16. **Depends on:** M1.

Develop the order theory as **internal enrichment over Ω**, with conjunction as tensor and truth as unit. Internal orders arise from the represented Ω-valued homs, enriched units and composition; functors preserve those homs. Construct separated quotients, Ω-distributors with the manuscript’s variance, and the right-extension calculation. Build inhabited directed lower ideals as flat weights, their pairing with upper predicates, and the upper-predicate/character adjunction. Prove the ordinary ideal monad is Kock–Zöberlein (KZ), identify its algebras with internal dcpos, and prove free extension and the Scott trace isomorphism. Develop internal function objects, way-below, compactness, and the free/split algebra and Karoubi descriptions.

**Exit:** Prove the ideal-supremum algebra recognition and ordinary continuous-completion equivalence for arrows as well as objects. The adjunction `⇓ ⊣ sup ⊣ y`, interpolation and reconstruction by compacts are available without any Σ-valued order assumption.

### M3 — Admitted ideals and computational algebras

**Covers:** 4.1–4.9. **Depends on:** M1–M2.

Construct `JΣ P` by the pullback requiring that an ideal pair uniformly into Σ with the whole object of positive upper predicates. Prove closure under lower image and union, the monad inclusion, and maximality among internal submonads admitting the specified suprema on Σ. Develop algebra maps, the split-algebra adjoint triple, compact recognition, finite products and cartesian closedness. Do not infer that all admitted ideal memberships are positive or that the completion is overt.

**Exit:** Theorem 4.2 and the algebraic/split and cartesian-closed results hold internally. In particular, application and currying preserve admitted suprema, and redundant preorder presentations agree with the separated quotient.

### M4 — Observed dcpos and the effective-point comparison

**Covers:** 4.10–4.34. **Depends on:** M2–M3.

Construct observation closure inside power objects (including the slice argument in C.6) and lift **ordinary** ideal completion to observed preorders. Identify the algebras, their effective maps and finite limits. Prove free algebraic and split continuous recognition. For general domains construct the directed-cover completion inside cover-closed lower subsets, prove its trace and extension universal properties, and show that arrows land in completed targets. Prove the algebraic coequalizer comparison separately from this completion. Form the effective-point pullback and the canonical adjunction `FΣ ⊣ PtΣ`; identify its monad and restrict the comparison to the canonical retracts. Prove the hom-isomorphisms internally, not only on global maps. Construct the hom-object `C(D, E) ↪ E^D` of effective maps inside the internal Scott function object. State free extension (Proposition 4.15), restriction along `η_C` (Lemma 4.28 and Theorem 4.29) and the hom-isomorphism of `FΣ ⊣ PtΣ` (Theorem 4.32) as order isomorphisms of families over an arbitrary parameter. Prove that each commutes with substitution and is natural in the target, so that each identifies the internal hom-objects.

**Exit:** Prove the locally ordered equivalences of Theorems 4.21, 4.26, 4.30 and 4.33. Check both the noncontinuous two-chain dcpo and the example where effective points alone do not distinguish observation structures. Verify that canonical retracts have the stated approximation and observation comparison. The hom-isomorphisms of Proposition 4.15, Lemma 4.28 and Theorems 4.29 and 4.32 hold for families over any parameter and commute with substitution. The adjunction of Theorem 4.32 is internally enriched: it identifies the hom-objects, not only the sets of global maps.

### M5 — Searchable presentations and positive observation duality

**Covers:** 4.35–4.51 and the product calculation in C.4. **Depends on:** M3–M4.

Split a deflationary Kleisli idempotent `r` on an overt basis with Σ-classified approximation, leaving the basis order Ω-valued. Prove the rounded ideal and trace reconstruction, the admission–membership equivalence for rounded ideals, and the recognition of effective maps by positive rounded matrices. Prove identities, convolution, products, separation by coordinates and determination by basic points, and the two spectra of one positive trace algebra. Include the ordinary approximation presentation, the compact-basis specialization, and reconstruction from non-injective Scott bases. Also prove the remark after Proposition 4.34 for searchable domains: the semantic observation-transpose criterion and preservation of Σ-admissible ideal suprema characterize the same extensions. It needs the searchable presentations of §4.9.

**Exit:** A positive rounded matrix determines the same map in semantic and computational completions, and a trace homomorphism recovers that matrix. Check the rounded rational-cut example: it is continuous and searchable with no compact elements.

### M6 — Domain lifting and lifted partial computation

**Covers:** 4.52–4.56 and the §4.14 comparison. **Depends on:** M1, M3–M5.

Construct the ordinary Ω-extent lift of an observed dcpo and its generated observations, free pointed property, commutative strength and monad operations. Prove `PtΣ(D⊥) ≅ LΣ(PtΣ D)`, including the lifting-by-a-new-basis-point calculation. Construct and check all four laws of `JΣ LΣ ⇒ LΣ JΣ`; identify the lifted algebra structure under the semantic comparison. Use dependent extents, not an option type outside the Set boundary case.

**Exit:** Unit, bind and strength agree on classified domains and values for an arbitrary observed domain, and lift has the expected rounded presentation on a searchable one.

### M7 — Relative realizability and witnessed search

**Covers:** 5.1–5.13 and 5.15, with the model constructions in C.1–C.2. **Depends on:** M1; the completed-point result also needs M5.

Extend the assembly and exact-completion interfaces to an elementary sub-PCA `B ↪ A`: names may be ambient, but all uniform transformations have permitted trackers. Recover EffectiveTopos in the absolute case; construct the oracle Kleene models and both the absolute and proper relative function models, including their named examples. Account for the one-element PCA separately where the numeral/Boolean or modesty arguments require nondegeneracy. Prove finite-hit support descent, Rosolini dominance and NNO overtness in the models. Construct modest PERs, equality-proof covers for arbitrary carriers, witness extraction, and the two witness maps between search hits and existential membership. Establish modesty of effective rounded ideals and their regular-epimorphic support covers.

**Exit:** A parameterized guarded composition and a search over a presented overt carrier decode to actual hit witnesses and descend on quotient contexts. The model library exhibits a proper tracker sub-PCA; no proof assumes that every ambient name supplies a global element.

### M8 — Realizability characterization of domains and maps

**Covers:** 5.14, 5.16–5.24, including Theorem B. **Depends on:** M4–M7.

Interpret the finitary positive-geometric signatures on modest and arbitrary carriers, with ordinary proof relations and positive stream relations kept distinct. Prove both presentation theorems, including equality of interpreted morphisms and refinement. Apply them to observed directed covers and empty-cover algebraic presentations, and validate the direct presentation of general structures on their actual ideal objects. Prove the rounded-matrix comparison and the external partial-map adequacy theorem: the designated hit support is the domain, regardless of any extra points where its tracker happens to run. Include the example of an externally countable basis that is not overt.

**Exit:** Theorems 5.17, 5.20 and 5.22 give the general, partial and searchable equivalences at their stated scope. Verify finite-product, lifting, substitution and change-of-presentation compatibility, including the four-corner comparison for searchable modest bases.

### M9 — Extensional functions, observations and extension

**Covers:** 6.1–6.10. **Depends on:** M3–M6; assumes an overt NNO for the numerical objects.

Build ordinary semantic ideals of finite partial graphs and of finite subsets, with their computational points `(LΣ N)^N` and `Σ^N`. Prove typed evaluation, currying and composition without assigning program indices. Represent points and observations, prove the intrinsic extension criterion and enriched Chu full faithfulness, and develop finite-information witnesses, the abstract decision theorem, positive predicate transformers and slice substitution.

**Exit:** An observed numerical function can be evaluated, specialized and composed in arbitrary contexts without code. The extension theorem requires an observation transpose in general; the Set counterexample rules out assuming automatic extension. The finite-information theorem treats basic approximants as witnesses, not necessarily compact or literally finite data.

### M10 — Least solutions, finite returns and interaction

**Covers:** 6.11–6.30. **Depends on:** M3, M6, M9; use M7 to discharge overtness in the realizability instances.

Prove parameterized least-fixed-point iteration, finite observation witnesses, Conway laws, Bekić and strict simulation. Separately construct the exact disjoint finite-return strata and their classified union, and prove the complete Elgot laws on the ambient topos and on computational algebras. Construct the coproduct execution trace with the finite-history transformations and domain equalities. Build the internal finite-stage diagram category and guarded fixed points, then identify finite completion of running processes with Elgot iteration and feedback. Construct the compact-closed Int category using the trace laws.

**Exit:** A continuing-only process retains running stages but gives no completed result; a terminating feedback process has exactly the same extent, output and positive observations in the guarded, finite-return and least-iteration interpretations. Keep the cartesian Conway trace distinct from the coproduct execution trace.

### M11 — Effective-topos model theorems

**Covers:** 6.31–6.41. **Depends on:** M7–M9.

Prove the internal Lawvere and relational transport results. Formalize the cited Bauer argument: total relations on countably generated ω-cppos have fixed points, and internal maps from ω-cpos to countably generated domains with compact bases preserve order and increasing sequential suprema. Reuse the native Markov proof; verify the internal Countable Choice and Enumeration principles and all three oracle instances with their correct quantifiers. Identify the admitted ideals of the enumerated decidable bases with countable ideals and construct cofinal chains locally. Derive observation fullness, intrinsic Rice and halting, nonobservability of totality and bottom, and automatic extension for the function and enumerable-set objects.

**Exit:** Theorem 6.32 is proved and instantiated in Eff and the oracle-effective models without an unproved model assumption. The isomorphism `O_F ≅ Σ^P` is natural on generalized parameters, not just a bijection of global predicates. These results do not depend on the later numbering of `P`.

### M12 — Presentation fibration and relative descriptions

**Covers:** 7.1–7.16 and the raw-application boundary checks in C.3. **Depends on:** M7–M11.

Construct the fibration of regular-epimorphic presentations and pull it back along effective points. Use projective refinements for implementation lifts, without treating those lifts as a second fibration or selecting canonical names for denotations. Prove conservativity by semantic-arrow quotient; use point-level equality as a sufficient test on the searchable fragment. Implement total and classified partial operations, evaluation, specialization, iteration and feedback, including exact extents and preservation of trace and Int after quotient. Construct finite description trees with supplied name parameters, tracked substitution and quotation, delayed abstraction, and the uniform relative recursion compiler.

**Exit:** Theorem C’s comparison is natural under reindexing and refinement. Implementation squares preserve both domain and value. Check the failure of unrestricted fixed-point transport in the trivial model, and distinguish the exact two-sided PCA equation from the implication available under the weaker convention.

### M13 — Numerical and oracle recovery

**Covers:** 7.17–7.31. **Depends on:** M8–M12.

Build the regular-epimorphic numerical cover of the function object, with a kernel pair given by equality of partial functions and uniform translations to and from finite-graph names. Reuse the verified native/reference simulation and specialization machinery; prove the bridge to the manuscript’s register-program presentation and transfer partial values rather than code equality. Recover halting, the completed-order obstruction, uniform numerical recursion, Rice, Rice–Shapiro and Myhill–Shepherdson. Obtain the extensional results by descent and give the explicit switching, freezing and matrix witness transformations separately. Relativize the numerical constructions to the oracle model and check the direct-image and finite-trigger examples.

**Exit:** Evaluation, composition and specialization squares preserve complete partial values, including divergence. The finite-information and extension theorems in both numerical domains have parameter-uniform witnesses, and the oracle versions preserve all stated hypotheses.

### M14 — Coverage and proof audit

**Depends on:** M0–M13.

Close the ledger against §§2–7: map each numbered statement to its Lean declaration or an explicitly stated equivalent, and check the supporting display equations, examples and Theorems A–C. Record where a result needs only the generic topos interface, where it needs overt N, and where it needs the specific realizability or synthetic model hypotheses. A dependent generalization may use hypotheses named in the manuscript; a concrete required instance must discharge them.

**Exit:** The root library imports the completed development; the pinned build passes, with no `sorry`, `admit` or new unproved axioms in the principal theorem dependencies. Audit those dependencies using EffectiveTopos’s convention for Lean’s standard metatheoretic axioms. Check the Set boundaries, absolute/native/reference comparisons, oracle instances, and proper relative example, as well as the searchable versus general map comparisons. The ledger has no remaining gaps.

## Early integration checks

- **Internal representation:** Before expanding the category API, prototype one power-object construction in a nonterminal slice and use the two-element chain to check `PtΣ(FΣ 2) ≅ JΣ 2 ≅ Σ`. This tests universe levels, substitution, and the distinction between internal and external predicates. Done in M4: [SierpinskiDomain](../EffectiveDomainTheory/SierpinskiDomain.lean) constructs `2` internally and proves `PtΣ(FΣ 2) ≅ JΣ 2 ≅ Σ` over `Idl 2 ≅ Ω`.
- **Relative trackers:** After the first absolute-model bridge, test a computation with a supplied noncomputable ambient name and a permitted tracker. This detects an accidental identification of realizers, trackers, and global points before the general presentation work depends on it. Done in M7 and M12. In the diagonal model an ambient name need not give a global element (`Relative.diagonalPCA_not_isAbsolute`). In every `RT(B, A)` the global elements of the ambient-name assembly are exactly the permitted names (`Relative.ambientNames_globalElements`). In `K₂rec ⊆ K₂` the permitted tracker `waitCode` is applied to arbitrary, possibly noncomputable, sequences, and the domain of that application is not semidecidable (`FunctionAlgebra.kleeneVesley_not_classified`); the global elements are the total recursive sequences (`FunctionAlgebra.kleeneVesley_globalElements`).
- **Synthetic continuity:** Begin the model-principles proof while building the domain hierarchy. It is a separate dependency of the strongest §6 results; numerical Rice–Shapiro or Myhill–Shepherdson alone would not discharge it. Done in M11. [SyntheticContinuity](../EffectiveDomainTheory/SyntheticContinuity.lean) proves continuity from `ModelPrinciples` (`ModelPrinciples.monotone`, `ModelPrinciples.preserves_sup`). The models prove the principles (`NativeComparison.modelPrinciples`, `Oracle.modelPrinciples`).

## M1 declaration ledger

The generic modules work with subobjects and generalized test contexts. The model
modules identify those constructions with the finite-hit and partial-map presentations
used in Set and in EffectiveTopos.

| Part I items | Lean declarations |
| --- | --- |
| 2.1–2.2 | [InternalLogic](../EffectiveDomainTheory/InternalLogic.lean): `LocalRepresentative`, `localRepresentative`, `descends_iff`, `uniqueValue`. Reflection of subobject inclusion is reused from EffectiveTopos. |
| 2.3–2.4 | [Rosolini](../EffectiveDomainTheory/Rosolini.lean): `finiteHit`, `rosoliniImage`, `admissible_iff_local_hit`, `admissible_of_decision`, `finiteHit_top`, `finiteHit_bot`, `finiteHit_sup`, `finiteHit_inf`. The closure proofs take the Boolean truth-table laws and, for meets, a regular-epimorphic enumeration of numerical pairs. They do not use dominance or choose global stream representatives. [RosoliniLattice](../EffectiveDomainTheory/RosoliniLattice.lean) proves Lemma 2.4 for every Rosolini object (`IsRosolini`) in any context: `IsRosolini.bot_mem`, `top_mem`, `admissible_falsum`, `admissible_top`, `admissible_inf`, `admissible_disj` (the impredicative join `Truth.disj`) and `admissible_sup` (the join, with binary coproducts). Meets use bounded search: `NumeralObject.boundedExists`, `isDecidable_boundedExists`, and `existsOn_inf_eq` (two hits give one bounded hit). `isRosolini_of_isDisjointUnion` makes the finite-hit image of any disjoint sum `2 = 1 + 1` a Rosolini object, and **`rosolini_lattice`** states the lemma for `rosoliniObject` (`isRosolini_two`). In `RT(B, A)`: **`Relative.rosolini_lattice`**, with `Relative.semidecidable_falsum`, `Relative.semidecidable_inf`, `Relative.semidecidable_sup` and `Relative.disj_eq_sup`. |
| 2.5–2.6 | [Rosolini](../EffectiveDomainTheory/Rosolini.lean): `IsRosoliniDominant`, `dominance_iff_dependent`, `dependent_admissible`, using the EffectiveTopos `IsDominance` and classified-domain interfaces. |
| 2.7–2.8 | [PartialMapClassifier](../EffectiveDomainTheory/PartialMapClassifier.lean): `PartialSingleton.Lift` (partial singletons with classified support), `PartialSingleton.classifier`, `PartialMapClassifier.name`, `name_pullback`, `name_unique`: an element of `L Y` is an extent `p ∈ Σ` with a value under it, so `L Y = Σ_{p : Σ} Y^p` (2.1), read internally. [Lifting](../EffectiveDomainTheory/Lifting.lean): `partialMapEquiv`, `liftingMonad`, `bind_pullback`. [StrongLifting](../EffectiveDomainTheory/StrongLifting.lean): `liftingStrength`. |
| 2.9–2.11 | [Restriction](../EffectiveDomainTheory/Restriction.lean): `restrictToDomain`, `restriction`; [Lifting](../EffectiveDomainTheory/Lifting.lean): `classify_reindex`; [SetModel](../EffectiveDomainTheory/SetModel.lean): `sigma_eq_top`, `liftIsoOption`, `overt`. The option description is specific to Set. Remark 2.9: the defined part `d_Y : Y ↪ LΣ Y` is `PartialMapClassifier.defined`. That `LΣ Y` is not `1 + Y` in general is `ModelPrinciples.defined_no_classifier` and `ModelPrinciples.defined_no_complement` ([IntrinsicHalting](../EffectiveDomainTheory/IntrinsicHalting.lean)): definedness on `LΣ N` has neither a Boolean classifier nor a complement. |
| 2.12–2.14 | [Overtness](../EffectiveDomainTheory/Overtness.lean): `Overt`, `RelativelyOvert`, `overtExists`, closure under products, sums, covers and classified subobjects, substitution, Frobenius and Fubini. For a Rosolini object the closure needs no further hypothesis ([RosoliniLattice](../EffectiveDomainTheory/RosoliniLattice.lean)): `IsRosolini.overt_initial`, `IsRosolini.overt_sum`, `IsRosolini.overt_two` (`∃b : 2. P(b)` is `P(0) ∨ P(1)`) and `IsRosolini.overt_fin` (finite discrete objects). [PositiveRelations](../EffectiveDomainTheory/PositiveRelations.lean): `positiveCompose` (2.2), `positiveCompose_substitute`, `positiveCompose_assoc`. |

The [EffectiveTopos model](../EffectiveDomainTheory/EffectiveToposModel.lean) reuses
the native stream observation and numerical search. Its `native_bind` identifies
generic bind for the native classifier with EffectiveTopos's bind. `native_composite`
then computes the pullback-composite domain and value in any parameter context.

## M2 declaration ledger

The enrichment base is indexed: a value in context `T` is a subobject of `T`.
The single internal hom arrow of an Ω-category induces Mathlib enriched
categories in each context. Regular covers supply local witnesses for joins;
they are not replaced by witnesses on global points.

| Part I items | Lean declarations |
| --- | --- |
| 3.1 | [OmegaEnrichment](../EffectiveDomainTheory/OmegaEnrichment.lean): `OmegaCat`, `OmegaFunctor`, `fiberEnriched`, `atContext`. [OmegaObjects](../EffectiveDomainTheory/OmegaObjects.lean): `functorLocus`, `pointwise`, `functorObject`. [Separation](../EffectiveDomainTheory/Separation.lean): `separation_kernel`, `separation_universal` (the image of enriched Yoneda). [SeparationWeights](../EffectiveDomainTheory/SeparationWeights.lean): `separatedLower`, `separatedUpper`, `separatedIdeals`. |
| 3.2 | [Distributors](../EffectiveDomainTheory/Distributors.lean): `Distributor`, convolution, companion and conjoint, `rightExtension_adj`. [DistributorJoins](../EffectiveDomainTheory/DistributorJoins.lean): internal joins and meets, with convolution preserving joins on both sides. [IdealPairing](../EffectiveDomainTheory/IdealPairing.lean): `pairs_convolution`, `flat_of_ideal`, `ideal_of_flat`. |
| 3.3 | [InternalFrames](../EffectiveDomainTheory/InternalFrames.lean): the internal frame of truth values and the frame of upper presheaves. [FrameHomomorphisms](../EffectiveDomainTheory/FrameHomomorphisms.lean): `InternalFrame.Hom` (frame homomorphisms), `InternalFrame.Hom.id`, `InternalFrame.Hom.comp` and the category of internal frames. [Characters](../EffectiveDomainTheory/Characters.lean): the locus of frame characters inside the exponential. |
| 3.4 | [CharacterDuality](../EffectiveDomainTheory/CharacterDuality.lean): `upperCharacterEquiv` by transposition. [UpperCharacterAdjunction](../EffectiveDomainTheory/UpperCharacterAdjunction.lean): `upperFunctor`, `characterFunctor`, `upperCharacterAdjunction`. |
| 3.5 | [IdealCharacters](../EffectiveDomainTheory/IdealCharacters.lean): `idealCharacterFamilyEquiv`, `idealCharacterNatIso`, `upperCharacterMonadIso`. The two directions are flat pairing and evaluation at principal upper predicates. |
| 3.6 | [Ideals](../EffectiveDomainTheory/Ideals.lean): the ideal locus and enriched Yoneda. [IdealCompletion](../EffectiveDomainTheory/IdealCompletion.lean): `kleisliMatrix_comp`, `Ideal.yoneda`, `mem_yoneda`, `mem_lowerImage`, `mem_union` (the formulas (3.1)), `completionMonad`, `map_monotone`, `kockZoeberlein`. |
| 3.7–3.8 | [Dcpo](../EffectiveDomainTheory/Dcpo.lean): `algebra_sup_adjoint`, `algebraOfSup`, `algebra_sup_le`, `freeHomOrderIso`. |
| 3.9 | [DcpoProducts](../EffectiveDomainTheory/DcpoProducts.lean): ideal suprema in products and `projected_pair` (diagonal cofinality). [ScottFunctionObjects](../EffectiveDomainTheory/ScottFunctionObjects.lean): `locus`, `functionDcpo`, `value_functionSup`. [ScottExponentials](../EffectiveDomainTheory/ScottExponentials.lean): joint Scott evaluation, currying, `exponentialAdjunction`, `dcpoMonoidalClosed`. |
| 3.10 | [ScottTrace](../EffectiveDomainTheory/ScottTrace.lean): `traceOrderIso`, natural under substitution. [ScottTruth](../EffectiveDomainTheory/ScottTruth.lean): `open_truth_iff`, `extension_character` (finite meets and arbitrary internal joins), `extension` and `holds_extension` (`U†` of (3.2)). [LiftedCompletion](../EffectiveDomainTheory/LiftedCompletion.lean): `Upper.dagger`, `mem_dagger` (`U†` as a map of upper predicates). |
| 3.11–3.12 | [Approximation](../EffectiveDomainTheory/Approximation.lean): the way-below distributor is a right extension, `continuous_iff_adjoint`, `approximationScott`. |
| 3.13 | [Interpolation](../EffectiveDomainTheory/Interpolation.lean): local interpolation of way-below and Scott openness of the basic predicates. |
| 3.14 | [Interpolation](../EffectiveDomainTheory/Interpolation.lean): compact elements of free completions are exactly the principals. [AlgebraicCompletion](../EffectiveDomainTheory/AlgebraicCompletion.lean): `isAlgebraic_iff_isIso`, `compactCompletionIso`. |
| 3.15 | [KleisliCompletion](../EffectiveDomainTheory/KleisliCompletion.lean): the fully faithful, locally ordered functor from Kleisli arrows to Scott maps of free completions. [FixedAlgebras](../EffectiveDomainTheory/FixedAlgebras.lean): splitting by the fixed subobject. |
| 3.16 | [ContinuousRetracts](../EffectiveDomainTheory/ContinuousRetracts.lean): the deflationary approximation retraction and continuity of any retract of a free completion. [KaroubiCompletion](../EffectiveDomainTheory/KaroubiCompletion.lean): `continuousCompletionEquiv`, `karoubiToContinuous_order`. |

## M3 declaration ledger

The §4 results are proved for an arbitrary `IdealDoctrine`: an internal,
parameter-stable submonad of ordinary ideal completion, given by its locus and
the closure of that locus under principal ideals, lower images, slices and
unions. They are then instantiated at `JΣ = Admitted.doctrine`. Dependence on
parameters is carried by closure under slices, not by global points. Cartesian
closure assumes `HasProducts`, which Lemma 4.8 discharges for `JΣ`. Nothing
asserts that admitted membership is positive or that `JΣ P` is overt.

| Part I items | Lean declarations |
| --- | --- |
| 4.1 | [AdmittedIdeals](../EffectiveDomainTheory/AdmittedIdeals.lean): `Positive.obj` (the object `UΣ P`), `Positive.pairing` (χ), `Admitted.chi`, `Admitted.locus` (the defining pullback), `Admitted.factors_iff`. |
| 4.2 | [IdealDoctrine](../EffectiveDomainTheory/IdealDoctrine.lean): `IdealDoctrine`, `monad`, `inclusion` (the monad morphism `j`), `mem_map`, `mem_mult`, `map_monotone`, `kockZoeberlein`. [AdmittedIdeals](../EffectiveDomainTheory/AdmittedIdeals.lean): `pairing_principal`, `pairing_lowerImage`, `pairing_slice`, `pairing_union` ((4.1), via `hat`), `Admitted.doctrine`, `Admitted.monad`, `Admitted.inclusion`, `Admitted.kockZoeberlein`. |
| 4.3 | [PreorderPresentations](../EffectiveDomainTheory/PreorderPresentations.lean): `Ideal.separationIso`, `Admitted.separationIso` (`JΣ P ≅ JΣ P_sep`), `IdealDoctrine.posMonad`, `posAlgebraEquiv`. [DoctrineAlgebras](../EffectiveDomainTheory/DoctrineAlgebras.lean): `algebra_separated`. |
| 4.4 | [AdmittedUniversal](../EffectiveDomainTheory/AdmittedUniversal.lean): `Positive.omegaSup`, `omegaSup_le`, `Admitted.sigmaSup_spec`, `Admitted.sigmaAlgebra`, `AdmitsSigmaSups`, `admitted_admitsSigmaSups`, `locus_le_admitted`, `admitsSigmaSups_iff` (largest), `toAdmitted`, `toAdmitted_unique` (terminal). |
| 4.5 | [DoctrineAlgebras](../EffectiveDomainTheory/DoctrineAlgebras.lean): `Algebra`, `algebra_sup_adjoint` (`a ⊣ η`), `algebraOfSup`, `PreservesSup`, `freeHomOrderIso`. [SplitAlgebras](../EffectiveDomainTheory/SplitAlgebras.lean): `IsSplit` (section in `Alg(JΣ)`). [CompactAlgebras](../EffectiveDomainTheory/CompactAlgebras.lean): `IsAlgebraic`. |
| 4.6 | [SplitAlgebras](../EffectiveDomainTheory/SplitAlgebras.lean): `isSplit_iff_adjoint`, `adjoint_triple`, `isSplit_iff_free_retract`. [SplitKaroubi](../EffectiveDomainTheory/SplitKaroubi.lean): `splitFixed`, `splitCompletionEquiv` (`Spl(AΣ) ≃ Kar Kl(JΣ)`), `karoubiToSplit_order`. |
| §4.2.1 | [SplitAlgebras](../EffectiveDomainTheory/SplitAlgebras.lean): `wayBelow` (the right extension (4.2)), `wayBelow_universal`, `wayBelow_iff`, `wayBelow_iff_mem` (`b ≪Σ x ⇔ b ∈ t_A(x)`). |
| 4.7 | [CompactAlgebras](../EffectiveDomainTheory/CompactAlgebras.lean): `compactLocus` (the equalizer of `t_A` and `η_A`), `compactJoin` (`c_A`), `factors_compactLocus_iff_wayBelow`, `compactLocus_unique`, `freeCompactLocus`, `freeCompactsIso` (`K(JΣ B) ≅ B`), `isAlgebraic_iff_isIso`. |
| 4.8 | [AdmittedProducts](../EffectiveDomainTheory/AdmittedProducts.lean): `Ideal.productIdeal_projections`, `IdealDoctrine.HasProducts`, `productIso`, `unit_productIso`, `locus_unit`, `unitIso`, `Admitted.pairing_product`, `Admitted.hasProducts`, `Admitted.productIso`, `Admitted.unitIso`. [AdmittedProductLaws](../EffectiveDomainTheory/AdmittedProductLaws.lean): "natural and compatible with unit and multiplication": `IdealDoctrine.productIso_natural`, `IdealDoctrine.mult_productIso`, with `unit_productIso` above. |
| 4.9 | [DoctrineProducts](../EffectiveDomainTheory/DoctrineProducts.lean): `productAlgebra`, `productIsLimit`, `terminalIsTerminal`, `algebraCartesian`, `productIdeal_sup`. [DoctrineFunctionObjects](../EffectiveDomainTheory/DoctrineFunctionObjects.lean): `functionLocus`, `pointwiseValue_sup_le`, `functionAlgebra`, `value_functionSup` (pointwise admitted suprema). [DoctrineExponentials](../EffectiveDomainTheory/DoctrineExponentials.lean): `projected_pair`, `eval`, `curry`, `uncurry`, `exponentialAdjunction`, `algebraMonoidalClosed`, `Admitted.algebraMonoidalClosed`. |

[EffectiveAlgebras](../EffectiveDomainTheory/EffectiveAlgebras.lean) instantiates
these results in EffectiveTopos with `Σ` the semidecidable truth values. It defines
`admittedDoctrine`, `ComputationalAlgebra` (that is, `AΣ`), its cartesian monoidal
and monoidal closed instances, and `sigmaAlgebra`. The principal declarations
depend only on `propext`, `Classical.choice` and `Quot.sound`, Lean's standard
metatheoretic axioms, as in M2.

## M4 declaration ledger

Observation structures are subobjects of `Up(P)`. Their closure clauses are tested
in every context, and the slice argument of C.6 is substitution of the parameter.
Effective dcpos are algebras for the lifted completion `T̂` on observed preorders. By
Theorem 4.14 they are equivalently `ObservedDcpo`s, which most constructions use.
Results from Lemma 4.18 onwards that test effective points assume that `Σ` is a
dominance (`IsDominance ρ σ`). Theorems 4.33 and 4.34 assume a retract of a
canonical completion (`IsCanonicalRetract`). The Set examples instantiate the generic
statements with `Σ = Ω`.

The hom-isomorphisms are also proved internally. A hom-object is a subobject of an
exponential, ordered pointwise: `C(D, E)` sits inside the Scott function object `E^D`.
A morphism `Γ → C(D, E)` is a family of effective maps over `Γ`. By `powerHomEquiv` it
is the same as one effective map `D → E^Γ` into the power. Each internal
hom-isomorphism is an isomorphism of Ω-categories, natural in the target, so it commutes
with substitution in the parameter.

| Part I items | Lean declarations |
| --- | --- |
| 4.10–4.11, C.6 | [OvertFamilies](../EffectiveDomainTheory/OvertFamilies.lean): `overtLocus`, `factors_overtLocus_iff` (the formula `OvertΣ`). [ObservationStructures](../EffectiveDomainTheory/ObservationStructures.lean): `IsObservation`, `IsObservationStructure`, `factors_observationLocus_iff`, `closure`, `closure_le`, `closure_substitute` (the slice argument), `generated`, `generated_le`, `homOfGenerators`. |
| 4.12–4.13 | [LiftedCompletion](../EffectiveDomainTheory/LiftedCompletion.lean): `daggerObs_isObservation` (4.3), `dagger_comap_yoneda`, `dagger_lowerImage`, `dagger_union` (4.4), `ObservedPreorder.completion`, `completionFunctor`, `completionMonad`, `EffectiveDcpo`. |
| 4.14–4.15 | [EffectiveDcpos](../EffectiveDomainTheory/EffectiveDcpos.lean): `IsScott`, `isScott_iff_isOpen` (4.5), `scott`, `ofObservedDcpo`, `equivObservedDcpo`, `freeExtension`, `observation_freeExtension`. [PowerDcpos](../EffectiveDomainTheory/PowerDcpos.lean): `powerDcpo` (the power `D^Γ`), `Scott.powerEquiv`. [HomObjects](../EffectiveDomainTheory/HomObjects.lean): `ObservedDcpo.homObject` (`C(D, E)`), `ObservedPreorder.homObject`, `powerHomEquiv`, `toPowerHom_le_iff`, `homPost`, `homPre`. [FreeHomObjects](../EffectiveDomainTheory/FreeHomObjects.lean): `freeHomIso` (`C(T̂(P, O_P), D) ≅ OPreΣ((P, O_P), (D, O_D))` on hom-objects, as used before 4.26), `valueAt_restrict`, `valueAt_freeHomIso_inv_le`, `freeHomIso_naturality`, `freeHomIso_naturality_left`. |
| 4.16–4.18 | [EffectivePoints](../EffectiveDomainTheory/EffectivePoints.lean): `points`, `points_isPullback`, `pointsFunctor`, `observe_map`, `sigmaLocus_isObservation`, `factors_points_generated_iff`. |
| 4.19 | [DcpoLimits](../EffectiveDomainTheory/DcpoLimits.lean): `terminalDcpoIsTerminal`, `equalizerIsLimit`. [EffectiveLimits](../EffectiveDomainTheory/EffectiveLimits.lean): `prodIsLimit`, `eqIsLimit`, the `HasFiniteLimits` instances, `preservesFiniteLimits_pointsFunctor`. |
| 4.20–4.21 | [ObservedAlgebraic](../EffectiveDomainTheory/ObservedAlgebraic.lean): `isAlgebraic_free`, `algebraicIso`, `isAlgebraic_iff_free`, `kleisli_preserves_iff` (4.6), `kleisliToAlgebraicFullyFaithful`, `algebraicEquiv` (`Kl(T̂) ≃ AlgED_Σ`), `kleisliToAlgebraic_order`. [FreeAlgebras](../EffectiveDomainTheory/FreeAlgebras.lean), for the computational counterpart after Theorem 4.21: `IsFree`, `IsAlgebraic.isFree`, `isAlgebraic_free`, `kleisliFreeEquiv` (`Kl(JΣ) ≃ FreeAlg(JΣ)`), `kleisliToFreeAlgebra_order`; the compact comparison is `freeCompactsIso` (4.7). |
| 4.22 | [ObservationInformation](../EffectiveDomainTheory/ObservationInformation.lean): `ObservedDcpo.least` (`clΣ(∅)`), `ObservedDcpo.allScott` (`Sc(D)`), `scottToLeast`, `least_obs_fixed` (via `fixedLocus_isObservation`), `isIso_pointComparison_scottToLeast` (when `Σ = Ω`), `holdsPredicate_not_least`. In Set: `chain_points`, `isIso_pointComparison_chainIdentity`, `not_isIso_chainIdentity`. The algebraicity of the chain with constant observations is `chainConstant_isAlgebraic` ([UnpresentedAlgebraic](../EffectiveDomainTheory/UnpresentedAlgebraic.lean)). |
| 4.23–4.24 | [Interpolation](../EffectiveDomainTheory/Interpolation.lean): `interpolate` (M2). [ObservedContinuous](../EffectiveDomainTheory/ObservedContinuous.lean): `dagger_approximation` (4.7), `approximationHom`, `continuous_tfae`. |
| 4.25 | [SetDcpos](../EffectiveDomainTheory/SetDcpos.lean): `factors_iff_points`, `ofOrder`, `toDcpo` (a Set dcpo as an internal dcpo), `setWayBelow_of_wayBelow`, `le_of_isContinuous`, `TwoChain`, `setWayBelow_top`, `not_isContinuous_twoChainDcpo`, `twoChain`, `not_isContinuous_twoChain`. |
| 4.26 | [ObservedContinuous](../EffectiveDomainTheory/ObservedContinuous.lean): `continuousEquiv` (`Kar Kl(T̂) ≃ Cont_Σ(E)`), `karoubiToContinuous_order`. |
| 4.27–4.28 | [DirectedCovers](../EffectiveDomainTheory/DirectedCovers.lean): `CoverPresentation`, `dcpo`. [CoverExtension](../EffectiveDomainTheory/CoverExtension.lean): `restrictIso`. [CoverHomObjects](../EffectiveDomainTheory/CoverHomObjects.lean): `restrictIso_comp`, `coverLocus`, `factors_coverLocus_iff`, `coverHomObject`, `coverHomIso` (`Sc(D_C(P), D) ≅ Cov(P, D)` on hom-objects), `coverHomIso_naturality`. [CoverTrace](../EffectiveDomainTheory/CoverTrace.lean): `compatible` (4.8), `trace_compatible`, `traceEquiv` (4.9). |
| 4.29–4.30 | [ObservedCovers](../EffectiveDomainTheory/ObservedCovers.lean): `ObservedPresentation`, `dcObs_isObservation`, `completion`, `restrictIso`, `completionFullyFaithful`, `canonical`, `canonicalIso`, `covEquiv`, `covEquivEffective`, `covEquivEffective_order`. [CoverHomObjects](../EffectiveDomainTheory/CoverHomObjects.lean): `obsCoverHomObject`, `obsCoverHomIso` (Theorem 4.29 on hom-objects), `obsCoverHomIso_naturality`. |
| 4.31 | [AlgebraCoequalizers](../EffectiveDomainTheory/AlgebraCoequalizers.lean): `canonicalCoequalizer`, `canonicalCoequalizer_algebraic`, and the `JΣ`-algebra version. |
| 4.32 | [EffectivePointAdjunction](../EffectiveDomainTheory/EffectivePointAdjunction.lean): `ptFunctor`, `canonical_points`, `pointsEquiv`, `effectivePointAdj` (`FΣ ⊣ PtΣ`), `effectivePointHomIso`. [PointMonad](../EffectiveDomainTheory/PointMonad.lean): `points_semanticFree`, `pointFreeIso` (`PtΣ FΣ P ≅ JΣ P`), `pointMonadIso`, `pointComparison` (`K`). [PointHomObjects](../EffectiveDomainTheory/PointHomObjects.lean): `canonicalHomIso` (`OPreΣ((P, clΣ(UΣ P)), Y) ≅ Pos(P, PtΣ Y)`), `ObservedDcpo.effectivePointHomIso` (`EDcpoΣ(FΣ P, D) ≅ Pos(P, PtΣ D)` on hom-objects), `functorValue_effectivePointHomIso`, `valueAt_effectivePointHomIso_inv_le`, `effectivePointHomIso_naturality`, `effectivePointHomIso_naturality_left`. [RoundedTraces](../EffectiveDomainTheory/RoundedTraces.lean): `Positive.uppers_isObservation` and `Positive.generated_uppers` (the `Σ`-upper sets of `P` are the observations of `FΣ P`). |
| 4.33 | [ContinuousComparison](../EffectiveDomainTheory/ContinuousComparison.lean): `IsCanonicalRetract`, `canonicalComparisonFullyFaithful`, `canonicalComparison_essSurj`, `canonicalEquiv` (`CΣ ≃ Spl(Alg(JΣ))`), `canonicalKaroubiEquiv` (`CΣ ≃ Kar Kl(JΣ)`), `canonicalComparison_order`, `existsUnique_extension_iff`. |
| 4.34 | [ApproximationComparison](../EffectiveDomainTheory/ApproximationComparison.lean): `pointComparison_wayBelow_iff`. [ObservationComparison](../EffectiveDomainTheory/ObservationComparison.lean): `Observation` (inclusion order), `observationRestrict`, `observationRestrict_le_iff`, `observationOrderIso` (`O_D ≅ Alg(JΣ)(PtΣ D, Σ)` as an order isomorphism), `observationOrderIso_comap` (naturality). [SierpinskiDomain](../EffectiveDomainTheory/SierpinskiDomain.lean), for the paragraph before that display: `Two.obj` (the ordered two-element chain, as the decidable truth values with impredicative `⊥` and `∨`), `Two.cases`, `Two.degenerate_of_one_le_zero`, `Two.idealIso` and `Two.sierpinskiCarrierIso` (the carrier of `FΣ 2` is `Ω`), `Two.freeSigmaAlgebraIso` (`Σ ≅ JΣ 2` as `JΣ`-algebras), `Two.sierpinskiPointsIso` and `Two.sierpinskiPointsIso_hom_incl` (the effective points of `FΣ 2` are `Σ`, over `Ω`), `Two.sierpinskiComparisonIso` (`K(FΣ 2) ≅ Σ`). These assume `⊥ ∈ Σ` and that `2` is `Σ`-overt; `Two.sigma_factors_bot` and `Two.overt_two` derive both from the closure of the finite-hit dominance under `⊥` and binary joins (§2). For a Rosolini object both hold outright: `IsRosolini.bot_mem` and `IsRosolini.overt_two`. |

Example 4.22 is proved for any model, then instantiated in Set. The least observation
structure is fixed by inverse image along every monotone endomap. The constant map to a
false truth value does not fix `{p | p}`. When `Σ = Ω`, every point is effective, so `K`
inverts the identity `(Ω, Sc(Ω)) → (Ω, clΣ(∅))`, although that identity is not an isomorphism.
Example 4.25 reads a Set poset with directed suprema as an internal dcpo, because
subobjects of Set hold pointwise. Internal way-below at global points implies way-below
in Set. The two chains together with `0` are ideals with supremum `1`, so only `0` is way
below `1`. The 28 M4 modules depend only on `propext`, `Classical.choice` and
`Quot.sound`.

## M5 declaration ledger

An approximation presentation is an `ApproximationPresentation`. It has a Kleisli
endomorphism `r : B → Idl(B)` of the ordinary ideal completion with `r ≤ y_B` and
`r ⋆ r = r`, and `ρ(a, b)` is `Approx`. `IsSearchable` asks that `B` be `Σ`-overt and `ρ`
be `Σ`-classified. The order of `B` stays Ω-valued throughout. No statement assumes that
inclusion of rounded ideals is semidecidable. The rounded completion `D_r` is the fixed
subobject of `r♯` inside `Idl(B)`, and membership in a rounded ideal is read through that
subobject. Every statement therefore holds uniformly in the parameter context. As in M4,
results that test effective points assume `IsDominance ρ σ`.

| Part I items | Lean declarations |
| --- | --- |
| §4.9, (4.10) | [IdealCompletion](../EffectiveDomainTheory/IdealCompletion.lean) (M2): extension and the Kleisli composite `⋆`. [RoundedCompletion](../EffectiveDomainTheory/RoundedCompletion.lean): `mem_extend_iff`. [RoundedMaps](../EffectiveDomainTheory/RoundedMaps.lean): `admissible_convolve` (`⋆` of `Σ`-classified matrices over an overt middle). |
| 4.35, (4.11) | [RoundedCompletion](../EffectiveDomainTheory/RoundedCompletion.lean): `ApproximationPresentation` (fields `B`, `r`, `le_yoneda`, `idempotent`), `Approx` (`ρ`), `relation`, `Approx.le` (refinement), `Approx.interpolate`, `approx_iff_interpolate` (interpolation), `row_inhabited`, `row_directed`, `IsSearchable`, `IsSearchable.admissible`. |
| 4.36, (4.12) | [RoundedCompletion](../EffectiveDomainTheory/RoundedCompletion.lean): `locus`, `rounded` (`D_r`), `incl`, `proj`, `inclScott_projScott` and `projScott_inclScott` (the splitting `j_r q_r = r♯`, `q_r j_r = id`), `sup` and `mem_sup` (directed suprema are unions), `continuous`, `basic` (`κ(b) = r(b)`), `reconstruct` (`I = ⋁_{b∈I} r(b)`), `basic_wayBelow` (`I(b) ⇒ r(b) ≪ I`), `ofContinuous` and `continuousIso` (every continuous dcpo, with `B = D` and `r(x) = ⇓x`). Upward rounding: `roundUp` (`ρ↑`), `IsRounded`, `IsRounded.upper` (fixed points are upper), `isRounded_roundUp`, `IsSearchable.admissible_roundUp` (restriction to `Σ^B`). |
| 4.37, (4.13) | [RoundedTraces](../EffectiveDomainTheory/RoundedTraces.lean): `trace`, `extension`, `trace_extension`, `extension_trace`, `trace_isRounded`, `roundedTraceOrderIso`, `traceMap`, `extensionMap`, `roundedTraceIso` (Scott opens of `D_r` and rounded predicates, as objects). |
| 4.38–4.39 | [RoundedTraces](../EffectiveDomainTheory/RoundedTraces.lean): `obs` (`O_r`), `factors_obs_iff`, `obsTraceIso`, `obs_isObservation`, `observed`, `effective`, `effectiveContinuous`, `coordinate` (`δ_a`), `coordinate_mem_obs` (uniformly in `a`), `coordinate_mem_obs_at`. |
| 4.40 | [RoundedSplitting](../EffectiveDomainTheory/RoundedSplitting.lean): `sigmaBasis` (`(B, O^Σ_B)`), `freeAlgebra`, `kleisliArrow`, `kleisliArrow_le_id`, `kleisliArrow_idempotent`, `freeIdempotent`, `inclEff`, `projEff`, `inclEff_projEff`, `projEff_inclEff`, `splitting`, `obs_eq_restriction` (the splitting carries exactly `O_r`), `isCanonicalRetract`. |
| 4.41, (4.14) | [RoundedPoints](../EffectiveDomainTheory/RoundedPoints.lean): `sigmaRounded`, `points_eq`, `pointsIso` (`PtΣ(D_r) ≅ D_r ×_{Ω^B} Σ^B` over `D_r`), `observe_eq` (`Obs_r(I, S) = ∃b [I(b) ∧ S(b)]`), `basicPoint`, `basic_mem_points`. |
| 4.42 | [RoundedPoints](../EffectiveDomainTheory/RoundedPoints.lean): `admitted_iff`, `r_admitted`, `rJ`, `rJ_idempotent`, `fixedSplitting`, `fixedLocus`, `fixed_eq_points`, `fixedAlgebraIso` (the fixed subalgebra of `r♯` on `JΣ B` is `PtΣ(D_r)`, as `JΣ`-algebras). |
| 4.43 | [RoundedComparison](../EffectiveDomainTheory/RoundedComparison.lean): `isRoundedJ_iff`, `admitted_iff_classified`, `roundedKleisliEquiv` (rounded `JΣ`-Kleisli arrows are the rounded `Σ`-classified matrices), `karoubi`, `karoubiHomEquiv`, `fixedEquiv` (effective maps and algebra maps of the fixed algebras), `fixedEquiv_comm` (that algebra map is `PtΣ(F)`), `pointComparison_map_bijective` (fullness and faithfulness on morphisms). |
| §4.9.1, (4.15), 4.44 | [ScottBases](../EffectiveDomainTheory/ScottBases.lean): `wayAbove`, `isScott_wayAbove` (the basic predicates are Scott open), `IsScottBasis`, `presentation`, `approx_le_yoneda`, `approx_idempotent`, `toRounded` (`x ↦ W_x`), `ofRounded` (`I ↦ ⋁ κb`), `omegaIso`, `iso`, `obs`, `observedIso`, `effectiveIso`, `presentation_isSearchable`, `searchableIso`. `κ` need not be injective. |
| 4.45 | [RationalCuts](../EffectiveDomainTheory/RationalCuts.lean): `RationalOrder`, `presentation`, `isSearchable`, `IsCut`, `exists_member_iff_isCut`, `whole`, `reconstruct`, `compactLocus_eq_falsum`, `not_isAlgebraic`, `continuous_isSearchable_compactLocus`, `exists_point_iff_isCut`, `coordinate_obs`, `SetModel.rationalOrder`, `SetModel.rationalCuts_not_isAlgebraic`. |
| 4.46, (4.16), (4.17) | [RoundedMaps](../EffectiveDomainTheory/RoundedMaps.lean): `mapKleisli` (`m_F`), `IsRoundedArrow` (4.16), `isRoundedArrow_iff`, `mapOf` (`F_m(I) = m♯ I`), `mapOf_incl`, `extend_eq_proj_mapOf_incl` (the square with both splittings), `mapKleisli_mapOf`, `mapOf_mapKleisli`, `trace_comap` (4.17), `IsEffectiveMap`, `effective_tfae` (1 ⇔ 2 ⇔ 3), `effectiveEquiv`, `effectiveEquiv_id`, `effectiveEquiv_comp`, `SearchablePresentation`, `toEffective`, `toEffectiveFullyFaithful`. Algebraic specialization: `algebraic`, `algebraic_isSearchable_iff`, `algebraicIso`, `algebraic_points`, `algebraicObsIso`. |
| After 4.46 | [UnpresentedAlgebraic](../EffectiveDomainTheory/UnpresentedAlgebraic.lean): `factors_obs_of_top`, `factors_obs_of_iso` (with `σ = ⊤`, anything isomorphic to `D_r` is observed by all its Scott opens), `Two.truthFreeIso` (`Idl(2) ≅ Ω` as dcpos), `Truth.isAlgebraic`, `SetModel.chainConstant_isAlgebraic`, `SetModel.chainConstant_free`, `SetModel.chainConstant_not_presented`, `SetModel.algebraic_not_presented` (general effective algebraic objects need not have the presentation `r = y_B`). |
| 4.47 | [RoundedCompletion](../EffectiveDomainTheory/RoundedCompletion.lean): `basic_wayBelow`. [RoundedMaps](../EffectiveDomainTheory/RoundedMaps.lean): `IsExact`, `mem_iff_wayBelow`, `mem_mapKleisli_iff_wayBelow`. [RedundantBases](../EffectiveDomainTheory/RedundantBases.lean): `SetModel.Redundant.converse_fails`, `SetModel.Redundant.not_isExact`. |
| 4.48 | [RoundedSeparation](../EffectiveDomainTheory/RoundedSeparation.lean): `relates_iff_obs`, `effectivePoints_map_injective`, `eq_of_basic`, `eq_of_obsComap`. |
| Remark after 4.34 | [RoundedSeparation](../EffectiveDomainTheory/RoundedSeparation.lean): `IsObsTranspose`, `obsTranspose`, `transposeExtension`, `extension_tfae`, `extension_unique`. |
| 4.49 | [SearchableBases](../EffectiveDomainTheory/SearchableBases.lean): `IsPositiveBasis`, `factors_locus_iff`, `locus_eq_semidecidable`, `isPullback`, `semidecidableIso` (`JΣ B ≅ Idl(B) ×_{Ω^B} Σ^B`). The criterion after it: `HasPositiveBasis`, `hasPositiveBasis_iff`, `canonicalPresentation`, `separation_isPositive`, `freeSeparationIso`, `hasPositiveBasis_iff_preorder`. |
| §4.11.1, 4.50, (4.18)–(4.20) | [PositiveSpectra](../EffectiveDomainTheory/PositiveSpectra.lean): `traceLocus` (`Γ_r`), `traceLocus_rounded`, `traceLocus_isObservation` (closure under `Σ`-constants, finite meets and overt joins), `delta` (`δ_a`), `IsSpectral`, `spec` (`Spec_Ω`), `sigmaSpec` (`Spec_Σ`), `deltaJoin_top` (4.18), `deltaJoin_approx` (4.19), `deltaJoin_pair` (4.20), `deltaJoin_expand` (`u = ⋁ u(b) ∧ δ_b`), `specIso`, `sigmaSpecIso`, `sigmaSpecIso_comm`. |
| 4.51 | [PositiveSpectra](../EffectiveDomainTheory/PositiveSpectra.lean): `IsHom`, `inverseImage`, `isHom_inverseImage`, `matrix` (`m(b, c) = h(δ_c)(b)`), `matrix_isRoundedArrow`, `matrix_admissible`, `positiveDuality`, `positiveDuality_matrix`, `inverseImage_matrix`, `positiveDuality_id`, `positiveDuality_comp`, `matrix_comp` (convolution). |
| C.4 | [SearchableProducts](../EffectiveDomainTheory/SearchableProducts.lean): `prodR` (`ρ × σ`), `prod`, `prod_approx`, `IsSearchable.prod`, `fstHom`, `sndHom`, `projPair_pairArrow` (an ideal is the product of its lower projections), `roundedProdIso` (`D_{r×s} ≅ D_r × D_s`), `completionProdIso`, `obs_iff` (`O_{r×s}` is the structure of Proposition 4.19), `prodIso`, `prodIsLimit` and `effectiveProdIsLimit` (Proposition C.4.1). |

The exit criterion is met as follows. `effectiveEquiv` sends a positive rounded matrix to
an effective map `D_r → D_s` of semantic completions, and `mapKleisli_mapOf` recovers the
matrix. `fixedEquiv` sends the same matrix to an algebra map of computational completions,
and `fixedEquiv_comm` shows that this map is `PtΣ` of the effective map. `trace_comap`
shows that both act on observations by (4.17). `positiveDuality_matrix` and
`matrix_inverseImage` recover the matrix from the trace homomorphism `F*`. The rational-cut
check is `RationalOrder.continuous_isSearchable_compactLocus`.

These are the representation choices.

* A weighted join `⋁_c φ(c) ∧ δ_c` in `Γ_r` is the union of an overt subfamily of `Γ_r`,
  the subfamily cut out by `φ`. Product traces in C.4 use the same encoding.
* `Spec_Σ(Γ_r)` is the pullback of `Spec_Ω(Γ_r)` along postcomposition with `i : Σ → Ω`.
  So a `Σ`-valued map is spectral when its composite with `i` is, as in "interpreted
  through `i`".
* The closure of `Γ_r` is a hypothesis `hO` of the spectral results.
  `traceLocus_isObservation` discharges it.
* The projections of the product presentation in C.4 are the effective maps that Theorem
  4.46 assigns to the matrices `(b, c) ↦ r(b)` and `(b, c) ↦ s(c)`. Their roundedness
  uses inhabitation of the other factor's rows.
* The sentence after Theorem 4.46 says only that general effective algebraic objects need
  not have the presentation `r = y_B`. The witness is in Set: the chain `Ω` of Example 4.22,
  observed only by `clΣ(∅)`. It is algebraic and a free `T̂`-algebra (Theorem 4.20), but its
  Scott open `{p | p}` is not an observation. In Set every Scott open of a rounded completion
  is an observation, so the chain is not isomorphic to the completion of any approximation
  presentation.
* Remark 4.47 says only that the converse need not hold. The counterexample is in Set. Its
  basis is the two-element order. Every row is `{false}`. The only rounded ideal is
  `{false}`, and `r(true) ≪ {false}` although `true ∉ {false}`.

Example 4.45 is proved for any `RationalOrder`, that is, the rationals with overt carrier
and `Σ`-classified `<`, read internally. It is instantiated in Set. Two clauses need a
realizability model: the instance in a relative realizability topos, and the description
of global points in Eff as lower semicomputable extended reals. They were handed to M7, which
constructs those models, but M7 did not prove them. M13 proves both. The rationals of `RT(B, A)`
with decidable order form a `RationalOrder` (`Relative.ratOrder`, `Relative.ratCuts_example_4_45`).
The global effective points in `Eff` are the lower semicomputable extended reals other than `−∞`
(`effGlobalPoints`), and in `RT(K₁^Z)` the extended reals lower semicomputable relative to `Z`
(`oracleGlobalPoints`). See the M13 ledger.

The 14 M5 modules depend only on `propext`, `Classical.choice` and `Quot.sound`. This was
checked for `continuousIso`, `roundedTraceIso`, `effectiveContinuous`, `splitting`,
`pointsIso`, `fixedAlgebraIso`, `fixedEquiv_comm`, `roundedKleisliEquiv`,
`effectiveEquiv`, `effective_tfae`, `mapKleisli_mapOf`, `trace_comap`, `mem_iff_wayBelow`,
`extension_tfae`, `relates_iff_obs`, `continuous_isSearchable_compactLocus`,
`searchableIso`, `semidecidableIso`, `hasPositiveBasis_iff`, `specIso`, `sigmaSpecIso_comm`,
`positiveDuality`, `positiveDuality_matrix`, `positiveDuality_comp`, `matrix_comp`,
`prodIso`, `obs_iff`, `effectiveProdIsLimit`, `converse_fails`, `not_isExact`,
`factors_obs_of_iso`, `Truth.isAlgebraic` and `algebraic_not_presented`.

## M6 declaration ledger

A partial element of `Y` is a map into the partial map classifier `L Y` of Section 2. By
its universal property it is a dependent extent: an admissible subobject of the context
and a value on it. So `L Y = Σ_{p : Σ} Y^p`, read internally, and no option type is used.
Domain lifting `D⊥ = Σ_{p : Ω} D^p` uses the classifier `omegaLift ρ` of Ω-extents, for
the dominance `⊤`. `LΣ` uses a classifier `L` for `Σ`. The test `a = y ≫ η` says that
`a` is defined with value `y`, so every statement is checked at generalized elements and
holds uniformly in the parameter context. Results that test effective points assume
`IsDominance ρ σ`.

| Part I items | Lean declarations |
| --- | --- |
| §4.12, §4.13 (`LΣ P` on posets) | [LiftOrder](../EffectiveDomainTheory/LiftOrder.lean): `Partial.extent`, `factors_extent`, `extent_admissible`, `value_unique`, `exists_value_of_locally`, `omegaLift`, `Partial.obj` (extension order), `relates_iff` (`(p, x) ≤ (q, y) ⇔ (p ⇒ q) ∧ ∀a : p. x(a) ≤ y(a)`), `separated`, `eta`, `eta_relates_iff`, `bot`, `bot_relates`, `defMap`, `defMap_factors`, `defHom` (`def` is monotone), `map`, `mult`, `monad`, `toOmega`, `exists_toOmega_iff`, `toOmega_relates_iff`, `toOmegaHom`. |
| 4.52 | [LiftedDcpo](../EffectiveDomainTheory/LiftedDcpo.lean): `supExtent` (`p_J ⇔ ∃z ∈ J. dom z`), `factors_supExtent`, `values_isIdeal`, `supArrow`, `supArrow_eq_iff`, `supArrow_defined_iff`, `supArrow_relates_iff`, `sup_adjoint`, `dcpo` (`D⊥`), `bot_isBottom`, `etaHom`, `Truth.disj`, `extArrow` (`f⊥(p, x) = sup({⊥} ∪ {f(x(a)) \| a : p})`), `ext_isIdeal`, `bot_extArrow`, `eta_extArrow`, `ext_preservesSup`, `approx_eq_id`, `extArrow_unique`, `PointedDcpo`, `freePointed`, `freePointedEquiv`, `freePointedAdjunction`. |
| 4.53: the monad | [LiftedObservations](../EffectiveDomainTheory/LiftedObservations.lean): `positive` (`U⁺(p, x) ⇔ ∃a : p. U(x(a))`), `mem_positive`, `eta_mem_positive`, `mem_top_positive` (`⊤⁺` is definedness), `isScott_positive`, `positiveObs`, `observed`, `positive_comap_map`, `positive_comap_eta`, `positive_comap_mult` (`(f⊥)*(U⁺) = (f*U)⁺`, `η*(U⁺) = U`, `μ*(U⁺) = (U⁺)⁺`), `etaObs`, `mapObs`, `multObs`, `observedMonad`, `observedMonad_dcpo`. [LiftedMonad](../EffectiveDomainTheory/LiftedMonad.lean): `liftMonad`, `liftMonad_η_arrow`, `liftMonad_map_arrow`, `liftMonad_μ_arrow`, `mapHom`, `multHom`. |
| 4.53, (4.21) | [LiftedPoints](../EffectiveDomainTheory/LiftedPoints.lean): `factors_points_observed_iff` (`(p, x) ∈ PtΣ(D⊥) ⇔ p ∈ Σ ∧ x : p → PtΣ D`), `lambda` (`λ_D`), `lambda_value`, `lambdaInv`, `lambdaInv_value`, `lambdaIso`, `lambda_natural` (the naturality square), `lambda_eta`, `lambda_mult`. |
| 4.53: `1 + B` | [LiftedPresentation](../EffectiveDomainTheory/LiftedPresentation.lean): `OnePlus.obj`, `OnePlus.star`, `OnePlus.bar`, `OnePlus.cases`, `ApproximationPresentation.onePlus` (`ρ̃`), `onePlus_approx_star`, `onePlus_approx_bar_star`, `onePlus_approx_bar_bar`, `onePlus_overt`, `onePlus_classified`, `IsSearchable.onePlus`, `toLift` (`J ↦ (∃b J(b̄), {b \| J(b̄)})`), `toLift_value`, `ofLift` (`J(∗) = ⊤`, `J(b̄) = ∃a : p. x(a)(b)`), `bar_mem_ofLift`, `roundedIso`, `completionIso` (`D_r̃ ≅ (D_r)⊥`), `positive_comap_toLift_mem`, `comap_ofLift_extension`, `ofLift_preserves`, `observedIso`. [RosoliniLifting](../EffectiveDomainTheory/RosoliniLifting.lean): with no hypothesis beyond the theorem's, for every Rosolini object, `IsRosolini.isSearchable_onePlus` and `IsRosolini.liftObservedIso`; in `RT(B, A)`, `Relative.isSearchable_onePlus` and `Relative.liftObservedIso`. |
| After 4.53, §4.12.1 | [LiftedKleisli](../EffectiveDomainTheory/LiftedKleisli.lean): `interpret` (`λ_E ∘ PtΣ(f)`), `interpret_value`, `extent_interpret` (extent and value are kept; no Boolean decision), `interpret_comp`, `interpret_eta`, `kleisliComparison` (the functor `Kl(⊥) → ParΣ(E)`), `factors_extent_interpret_comp`, `RepresentsRestriction`, `kleisliComparison_restriction`. |
| §4.12.1: coordinates | [LiftedPresentation](../EffectiveDomainTheory/LiftedPresentation.lean): `onePlus_star_mem` (`J` contains `∗`). [LiftedCoordinates](../EffectiveDomainTheory/LiftedCoordinates.lean): `toLift_defined_iff` (definedness `∃b J(b̄)`), `mem_positive_toLift` (an observation after definition is `∃b [J(b̄) ∧ S(b)]`), `toLift_mem_points`, `admissible_extent_toLift`, `admissible_value_toLift` (semidecidable membership semidecides both), `admissible_memberFamily_ofLift` (the converse). [RosoliniLifting](../EffectiveDomainTheory/RosoliniLifting.lean): the same for every Rosolini object, with no further hypothesis: `IsRosolini.toLift_mem_points`, `IsRosolini.admissible_extent_toLift`, `IsRosolini.admissible_value_toLift`, `IsRosolini.admissible_memberFamily_ofLift`. |
| 4.54 | [LiftedStrength](../EffectiveDomainTheory/LiftedStrength.lean): `strength_value` (`st(d, (p, x)) = (p, λa.(d, x(a)))`), `strengthFun`, `cofinal_defined`, `strength_preservesSup`, `strengthHom`, `IsObservation.positive`, `strength_comap_rectangle`, `strength_comap_top`, `strengthObs`. [LiftedStrengthLaws](../EffectiveDomainTheory/LiftedStrengthLaws.lean): `observedCartesian`, `observedStrength`, `IsCommutativeStrength`, `leftDouble_value`, `rightDouble_value`, `observedStrength_isCommutative`, `lambda_strength`. |
| 4.55 | [PartialDistributive](../EffectiveDomainTheory/PartialDistributive.lean): `defPositive`, `extentSub` (`p_I = χ_I(def)`), `factors_extentSub`, `admissible_extentSub`, `positiveExt` (`ũ(z) = ∃d : def(z). u(z(d))`), `holds_positiveExt`, `valueIdeal` (`η*I`, the ideal generated by the defined values), `pairing_valueIdeal` (`χ_{η*I}(u) = χ_I(ũ)`), `idealLambda` (`λ`), `idealLambda_value`, `idealLambda_natural`, `idealLambda_unit_left`, `idealLambda_unit_right`, `idealLambda_mult_left`, `idealLambda_mult_right`, `MonadDistributiveLaw`, `distributiveLaw`. |
| 4.56 | [LiftedAlgebras](../EffectiveDomainTheory/LiftedAlgebras.lean): `MonadDistributiveLaw.liftObj`, `MonadDistributiveLaw.liftedMonad`, `Partial.algebraMonad` (partiality on `AΣ`), `algebraMonad_obj_a` (`JΣ LΣ A → LΣ JΣ A → LΣ A`), `algebraMonad_a_value`, `pointAlgebra` (`K`), `lambda_monotone`, `lambdaInv_monotone`, `lambdaOrderIso`, `comparisonIso` (`K(D⊥) ≅ L̃Σ(K D)` as `JΣ`-algebras), `comparison_sup`, `comparison_sup_value`, `comparisonIso_natural`, `comparisonIso_eta`, `comparisonIso_mult`, `comparisonNatIso`. Strength: `lambda_strength`. |
| §4.14 | `Alg(T)`: [Dcpo](../EffectiveDomainTheory/Dcpo.lean) `Ideal.Algebra`, `Ideal.algebra_sup_adjoint` (suprema of all ideals; algebra maps preserve them). `EDcpoΣ(E) = Alg(T̂)`: [LiftedCompletion](../EffectiveDomainTheory/LiftedCompletion.lean) `EffectiveDcpo`, [EffectiveDcpos](../EffectiveDomainTheory/EffectiveDcpos.lean) `equivObservedDcpo` (observations of Scott opens; Scott maps preserving them). `AΣ = Alg(JΣ)`: [DoctrineAlgebras](../EffectiveDomainTheory/DoctrineAlgebras.lean) `Algebra`, `algebra_sup_adjoint`, `algebraOfSup`, `PreservesSup` (suprema of admitted ideals only). `CΣ`: [ContinuousComparison](../EffectiveDomainTheory/ContinuousComparison.lean) `IsCanonicalRetract`, `canonicalEquiv`. The comparison `K`: [PointMonad](../EffectiveDomainTheory/PointMonad.lean) `pointComparison`. Searchable subcategories: [RoundedPoints](../EffectiveDomainTheory/RoundedPoints.lean) `fixedAlgebraIso` (4.42), [RoundedComparison](../EffectiveDomainTheory/RoundedComparison.lean) `fixedEquiv`, `fixedEquiv_comm` (4.43). |

The exit criterion is met as follows. For an arbitrary observed dcpo `D`, `lambdaIso` gives
`PtΣ(D⊥) ≅ LΣ PtΣ D` with the same extent and value on both sides (`lambda_value`). Under
it the unit is `lambda_eta`, bind is `lambda_mult` with `kleisliComparison`, and strength
is `lambda_strength`. On algebras the same three facts are `comparisonIso_eta`,
`comparisonIso_mult` and `comparisonIso`. On a searchable presentation, `observedIso` gives
the lift the rounded presentation `ρ̃` on `1 + B`.

These are the representation choices.

* `1 + B` is built inside `B⊥` as the partial elements with a decidable extent, the
  dependent sum `Σ_{p : 2} B^p`, because the ambient category has no coproducts in general.
  Its overtness assumes that `2` is overt (`hover`). `Two.overt_two` discharges this when
  `C` has binary coproducts and `Σ` is closed under binary joins. The relation `ρ̃` is
  `Σ`-classified when `⊥ ∈ Σ` (`hbot`), since `ρ̃(ā, ∗) = ⊥`. Both facts hold for every
  Rosolini object (`IsRosolini.overt_two`, `IsRosolini.bot_mem`), so `RosoliniLifting` states
  the `1 + B` results for it without them. In `RT(B, A)` they are `Relative.two_overt` and
  `Relative.bot_mem_sigma`.
* In `f⊥(p, x) = sup({⊥} ∪ {f(x(a)) | a : p})` the union is the impredicative disjunction
  `Truth.disj`.
* The value of `λ_P(I)` is `η*(I) = {a | η a ∈ I}`. This is the ideal generated by the
  values of the defined members, because `I` is a lower set and `η` is monotone.
* `Partial.lambda` is the comparison `λ_D` of (4.21). `Partial.idealLambda` is the
  distributive law of Theorem 4.55; both are written `λ` in Part I.
* The `JΣ`-algebra isomorphism of Corollary 4.56 comes from the order isomorphism of
  points: on algebras of a KZ doctrine, an isomorphism of carriers preserves the selected
  suprema (`IdealDoctrine.algebraIsoOfIso`). `comparison_sup_value` records the
  manuscript's calculation: extent `χ_I(def)` and the supremum of the same value ideal.
* The observation comparison for `1 + B` uses rounded traces: a `Σ`-valued trace on `B̃`
  gives an overt union of the opens `δ_z ∘ ψ` (`comap_ofLift_extension`). The manuscript
  routes the same step through `W(p, x) ⇔ W(⊥) ∨ ∃a : p W(η x(a))`, which comes from the
  directed decomposition `approx_eq_id`.

The Iteration paragraph after Corollary 4.56 is proved in M10; see its ledger. It is stated
for the relative realizability models, where Theorem 5.5 (M7) makes `N` overt. Its content
is the least-fixed-point construction and its Elgot iteration from Section 6.5, which are
M10's scope. Its first step, that an overt union of principal admitted ideals is admitted
with pairing `∃n u(x_n)`, is the union clause of Theorem 4.2 (`pairing_union`); for an
increasing sequence it is `chainIdeal_admitted` and `holds_pairing_chainIdeal` (`ChainSuprema`).

The 12 M6 modules depend only on `propext`, `Classical.choice` and `Quot.sound`. This was
checked for `relates_iff`, `Partial.monad`, `toOmega_relates_iff`, `supArrow_eq_iff`,
`dcpo`, `freePointedAdjunction`, `extArrow_unique`, `liftMonad_μ_arrow`, `observedMonad`,
`isScott_positive`, `lambdaIso`, `lambda_natural`, `lambda_eta`, `lambda_mult`,
`factors_points_observed_iff`, `kleisliComparison`, `kleisliComparison_restriction`,
`factors_extent_interpret_comp`, `strength_preservesSup`, `strengthObs`,
`observedStrength`, `observedStrength_isCommutative`, `lambda_strength`,
`IsSearchable.onePlus`, `completionIso`, `observedIso`, `distributiveLaw`,
`idealLambda_value`, `algebraMonad`, `algebraMonad_a_value`, `comparisonIso`,
`comparisonNatIso`, `comparisonIso_mult`, `comparison_sup_value`, `toLift_defined_iff`,
`mem_positive_toLift`, `admissible_value_toLift` and `admissible_memberFamily_ofLift`.

## M7 declaration ledger

`RT(B, A)` is the exact completion of assemblies over a relative PCA `B ↪ A`
(`RelativePCA`). Names lie in `A` and trackers lie in `B` (`p.permitted`). Global elements
are tracked maps from the terminal object, that is, elements with a *permitted* name
(`Assembly.Point`). No statement assumes that an ambient name gives a global element. Modest
objects are presented by PERs on `A`: `perCover ρ ↠ perAssembly ρ` is `P_ρ ↠ X_ρ`.

| Part I items | Lean declarations |
| --- | --- |
| §5.1 programs, Lemma 5.2 | [RelativePrograms](../EffectiveDomainTheory/RelativePrograms.lean): `bit`, `app₂_bit`, `numeral`, `succCode`, `fixCode`, `iterAt`, `diagCode`, `StreamName`, `searchCode`, `search_spec` (Lemma 5.2). |
| §5.1 numerals, bits, streams | [RelativeStreams](../EffectiveDomainTheory/RelativeStreams.lean): `numerals`, `numeralObject_isNNO`, `bits`, `bitCoproduct`, `streams`, `streamObjectIso`, `streams_realizes_iff`, `stream_family_name`. |
| Lemma 5.3, §5.1.1 | [RelativeFiniteHits](../EffectiveDomainTheory/RelativeFiniteHits.lean): `streamObservation`, `sigmaTruth` (`Σ`), `hitAssembly` (`H_θ`), `hitProj`, `hitProj_image`, `support_order` (Lemma 5.3), `hitSearch`, `streamClassifier_eq_iff`, `semidecidable_denoteRaw_iff`, `semidecidable_iff_locally_stream`. The finite logical operations of §5.1.1 are proved on classifiers: [RosoliniLattice](../EffectiveDomainTheory/RosoliniLattice.lean): `Relative.semidecidable_inf`, `Relative.semidecidable_sup`, `Relative.semidecidable_falsum`. The witness-level interleaved and conjunction streams of that paragraph, with their hit-assembly maps, are not constructed; the formula proof covers of §5.3 carry the witnesses that later proofs use (`RelativeFormulas`). |
| Theorem 5.5 | [RelativeDominance](../EffectiveDomainTheory/RelativeDominance.lean): `guardTerm`, `compositeCode`, `assembly_domain_comp`, `rosoliniDominance`, `assembly_exists_numerals`, `numerals_overt`. [RelativeModel](../EffectiveDomainTheory/RelativeModel.lean): `streamObservation_exists`, `streamObjectIso_finiteHit`, `rosoliniImage_finiteHit`, `isRosoliniDominant`, `numerals_overt_generic`. |
| Proposition 5.1, Theorem 5.4, Lemma 5.6 | [RelativeModest](../EffectiveDomainTheory/RelativeModest.lean): `PER`, `perAssembly`, `perCover`, `perQuotient`, `modest_iso_perAssembly` (5.1), `perMap`, `perMap_surjective`, `perMap_eq_iff` (5.1), `IsModest.product`, `IsModest.exponential`, `IsModest.of_mono`, `IsModestObject.prod`, `IsModestObject.exponential`, `IsModestObject.of_mono`, `functionPER` (5.6), `SupportInvariant`, `pullback_exists_streamClassifier`, `exists_stream_of_map`, `exists_map_of_stream`, `finiteHitClassification` (5.4). [RelativeHitNaturality](../EffectiveDomainTheory/RelativeHitNaturality.lean), "naturally" in 5.4: `perCoverMap` (a tracker acts on names), `perCoverMap_perQuotient`, `SupportInvariant.comp`, `precomposeStreams`, `presents_perMap`, **`finiteHitClassification_natural`**. [RelativeFunctionPER](../EffectiveDomainTheory/RelativeFunctionPER.lean): **`kernelPER_exponential`** (the function PER of the proof of 5.6 is the kernel PER of the exponential). |
| Lemma 5.7 | [RelativeSigma](../EffectiveDomainTheory/RelativeSigma.lean): `sigmaAssembly`, `sigmaObservation_mono`, `sigmaIso`, `sigma_kernelPER_iff`, `sigma_modest`; one-element case `unitPCA`, `tracked_of_subsingleton`, `IsModestObject.subterminal`, `sigmaIsoBits`; "its realizability topos is Set" is `Relative.OneElement.setEquivalence` ([TransportFailure](../EffectiveDomainTheory/TransportFailure.lean)), global sections as an equivalence. |
| Theorem 5.8 | [RelativeRoundedPoints](../EffectiveDomainTheory/RelativeRoundedPoints.lean): `points_mono_sigmaPower`, `points_modest`, `points_perPresentation`, `points_modest_of_subsingleton`, `roundedPoints_modest`. |
| Proposition 5.9, Lemma 5.10 | Generic, in a regular category: [ProjectiveExtraction](../EffectiveDomainTheory/ProjectiveExtraction.lean) `interpretedRelation`, `coverComparison`, `transportComparison_regularEpi`, `extensional_cover_criterion` (5.9), `ProofNames`, `witness_extraction`, `witness_extraction_exists` (5.10). In `RT(B, A)`: [RelativeExtraction](../EffectiveDomainTheory/RelativeExtraction.lean) `regularProjective_quotientObject`, `equalityNames`, `transportNames`, `EqualityTransport`, `relative_extensional_cover_criterion` (5.9), `partitionedProofNames`, `relative_witness_extraction` (5.10). |
| Lemma 5.11, Corollary 5.12 | [RelativeFormulas](../EffectiveDomainTheory/RelativeFormulas.lean): `ProofCover` (a partitioned `P_R` with endpoint image `P ×_X R`), the clauses `ProofCover.equality`, `ProofCover.substitute`, `ProofCover.ofStream`, `ProofCover.top`, `ProofCover.bot` (empty assembly), `ProofCover.inf` (`P_φ ×_P P_ψ`), `ProofCover.sup` (tagged sum `sumAssembly` with the case tracker `caseCode`), `ProofCover.exists` (witness kept in the proof name), `NameContext`, `NameContext.extend`, `Formula`, `Formula.interp`, `Formula.proofCover`, `Formula.cover_regularEpi` (5.11), `ProofCover.transport` (equality transport, 5.11), `ProofCover.compare`, `Formula.substitute_compare` (substitution, 5.11), `Formula.sequent_valid_iff`, `Formula.sequent_valid_iff_of_covers` (5.12 and independence of covers). |
| §5.3.3, Proposition 5.13 | [RelativeEvaluator](../EffectiveDomainTheory/RelativeEvaluator.lean): `Evaluator`, `evaluators` (`C_ρ`, named by `⟨t, a⟩`), `evaluation`, `pullback_exists_streamClassifier_of_invariant`, `evaluator` (`C_ρ ↠ Σ^{X_ρ}`), `evaluator_presentsEvaluation`, `specialize`, `specialize_evaluation` (`p ↦ (σ_p, t, ε_P p)`), `exists_specialize_eq`, `SplitSearchPresentation` (5.1), `overt_iff_splitSearchPresentation` (5.13). |
| Lemma 5.15 | [RelativeSearch](../EffectiveDomainTheory/RelativeSearch.lean): `universalExists`, `overt_iff_universal`, `imageSubobject_le_iff_exists_lift`, `exists_stream_of_semidecidable`, `coverEvaluation`, `PresentsEvaluation`, `exists_presentsEvaluation`, `witnessProj`, `search_on_general_carrier`. |
| §5.6, §C.2.1: proper relative models | [RelativeModels](../EffectiveDomainTheory/RelativeModels.lean): `ambientNames`, `ambientNames_globalElements` (global elements of the ambient-name assembly are exactly `B`), `prodPCA`, `diagonalPCA` (`(Δ_A, A × A)`), `diagonalPCA_proper`, `diagonalPCA_not_isAbsolute`, `diagonal_globalElements`. |

The exit criterion is met as follows.

* A search over a presented overt carrier decodes to hit witnesses: in
  `search_on_general_carrier` the maps `W → H_S` and `H_S → W` are tracked assembly maps over
  the parameter cover. They descend because the image is invariant under the parameter kernel
  pair. `overt_iff_splitSearchPresentation` specializes this to the universal evaluator.
* The parameterized guarded composition is `compositeCode`, with
  `assembly_exists_numerals`. Its domain is presented on hit witnesses (`assembly_domain_comp`).
* The model library has a proper tracker sub-PCA: `diagonalPCA_proper`, and
  `diagonalPCA_not_isAbsolute` shows that an ambient name need not give a global element.

These are the representation choices.

* `RT` has no coproducts. The tagged sum of the disjunction clause is the assembly
  `sumAssembly`, which is a coproduct of assemblies (`sumDesc`, `sum_hom_ext`). Its two
  inclusions jointly cover in `RT` (`sup_imageSubobject_sum`): a section is built through a
  partitioned presentation.
* Falsity uses the empty subassembly of the context. Every subobject of its quotient is total
  (`subobject_eq_top_of_isEmpty`), so its image is `⊥`.
* Contexts are `NameContext`s: a partitioned name assembly with a regular epic cover. A sort is
  added with `NameContext.extend` and the product cover. The `Formula` atoms carry their
  tracked data: evaluators of terms, the selected proof covers of ordinary relations, and
  saturated streams of positive relations.
* Equality transport (`ProofCover.transport`) is stated for a context presented by an assembly
  cover `q : P ↠ X`, which is the PER situation of §5.3.2. It is derived from Proposition 5.9.
* Theorem 5.8 proves modesty and the regular-epimorphic PER cover of `PtΣ(D_r)`. The explicit PER
  on stream names was constructed in M12
  ([RelativeIdealNames](../EffectiveDomainTheory/RelativeIdealNames.lean): `Relative.idealPER`,
  `Relative.idealNamesIso`).

The oracle Kleene algebras `K₁^Z` of C.1 were constructed in M11, for every `Z ⊆ ℕ`
([OracleAlgebra](../EffectiveDomainTheory/OracleAlgebra.lean): `Oracle.algebra`). The function
algebra `K₂` of C.2 and its recursive sub-PCA `K₂rec ⊆ K₂` were constructed in M12
([FunctionAlgebra](../EffectiveDomainTheory/FunctionAlgebra.lean): `FunctionAlgebra.algebra`,
`FunctionAlgebra.kleeneVesley`). The absolute case
is upstream `EffectiveTopos`: its `RelativePCA` has every element permitted and recovers the
effective topos. For `K₁` itself the comparison includes `Σ`:
[RelativeNative](../EffectiveDomainTheory/RelativeNative.lean) proves that `RT(K₁, K₁)` and
upstream's native effective topos have the same Rosolini object (`sigmaTruth_native`), so
semidecidability agrees (`semidecidable_native_iff`). It uses the comparison isomorphisms
`numeralIso` and `bitIso`, and the uniqueness of natural numbers objects added upstream. The proper
relative examples in the library are the diagonal model and `(K₂rec, K₂)`, each with its
global-element calculation.

The 14 M7 modules depend only on `propext`, `Classical.choice` and `Quot.sound`. This was
checked for `search_spec`, `numeralObject_isNNO`, `support_order`,
`semidecidable_denoteRaw_iff`, `rosoliniDominance`, `numerals_overt`,
`modest_iso_perAssembly`, `perMap_eq_iff`, `IsModestObject.exponential`,
`finiteHitClassification`, `sigmaIso`, `sigma_modest`, `sigmaIsoBits`,
`isRosoliniDominant`, `numerals_overt_generic`, `extensional_cover_criterion`,
`witness_extraction_exists`, `relative_extensional_cover_criterion`,
`relative_witness_extraction`, `overt_iff_universal`, `search_on_general_carrier`,
`roundedPoints_modest`, `points_perPresentation`, `ambientNames_globalElements`,
`Formula.cover_regularEpi`, `Formula.sequent_valid_iff`,
`Formula.sequent_valid_iff_of_covers`, `Formula.substitute_compare`,
`ProofCover.transport`, `ProofCover.sup`, `ProofCover.bot`, `ProofCover.exists`,
`sup_imageSubobject_sum`, `overt_iff_splitSearchPresentation`, `specialize_evaluation`,
`exists_specialize_eq`, `evaluator_presentsEvaluation` and
`pullback_exists_streamClassifier_of_invariant`. `diagonalPCA_proper` uses only `propext`
and `Quot.sound`.

## M8 declaration ledger

Two clauses were left open here and proved later: the `RT(B, A)` instance of the lifting clause of
Theorem 5.22 during M11, and the fibration clause of Proposition 5.24 during M12. Three further
items were added after M13: the semantic reading of the §5.5.1 unit and triple presentations, the
Proposition 5.19 instance for the structure maps of an effective dcpo, and the comparison functor
showing that Theorem 5.16 extends Theorem 5.14.

Formalized:
* the signatures and internal models of §5.4;
* Theorem 5.14 with the §5.4.1 independence check;
* the §5.4.2 equality proof covers with Theorem 5.16, and its comparison with Theorem 5.14;
* the observed-cover and approximation theories of §5.4.3–§5.4.5;
* Theorem 5.17, Corollary 5.18, Proposition 5.19, Theorem 5.20, Example 5.21, Theorem 5.22,
  Corollary 5.23 and Proposition 5.24;
* all of §5.5.1;
* Theorem B.

The exit criterion asks for Theorems 5.17, 5.20 and 5.22 at their stated scope. It is met. The
fibration clause of 5.24 refers to the presentation fibration of Section 7 and is listed in the M12
ledger.

| Part I items | Lean declarations |
| --- | --- |
| §5.4, signatures | [Signatures](../EffectiveDomainTheory/Signatures.lean): `Signature` (sorts, operations, ordinary relations, positive relations, designated searchable sorts), `Var`, `Term`, `Args`, `Formula` (equality, both kinds of atoms, `⊤`, `⊥`, `∧`, `∨`, `∃`), `Theory`, `ctx`, `tuple`, `ctxMap`, `SubobjectJoins` (finite joins as least upper bounds), `Structure`, `Term.interp`, `Formula.interp`, `Model` (positive relations `Σ`-classified, searchable carriers overt, axioms valid), `Structure.Hom`, `Model.category`, `Model.transport`, `Formula.interp_transport`, `Model.transportIso`. |
| Theorem 5.14 | [RelativePresentationTheorem](../EffectiveDomainTheory/RelativePresentationTheorem.lean): `ctxNames`, `ctxQuot`, `ctxCover`, `ctxIso`, `ctxCover_eq_iff`, `exists_ctxDesc`, `nameCtx`, `nameCtx_cons`, `ExtData` (PER carriers, tracked extensional operations, proof names with tracked equality transport, saturated streams, split search presentations), `ExtModel` (with tracked axiom transformations over the names), `ExtData.toStructure`, `imageSubobject_eq_of_transport`, `ExtData.relCover`, `ExtData.pos_semidecidable`, `ExtData.overt`, `ExtData.translate`, `ExtData.interp_translate`, `ExtModel.toModel`, `ExtArrow` (tracked carrier maps with operation preservation, proof transformations and support inclusion), `ExtArrow.map`, `ExtArrow.toHom`, `ExtArrow.setoid` (equality of interpreted carrier maps), `ExtModel.category`, `ExtArrow.exists_of_name` (§5.4.1: preservation is independent of the trackers), `modestModels`, `internalize`, `internalize_faithful`, `exists_arrow_of_hom`, `internalize_full`, `extData`, `extModel`, `extModelIso`, `exists_extModel`, `internalize_essSurj`, **`internalize_isEquivalence`**. |
| §5.4.2 and Theorem 5.16 | [RelativeGeneralPresentation](../EffectiveDomainTheory/RelativeGeneralPresentation.lean): `EqualityCover` (partitioned equality proof names with both endpoints, tracked reflexivity, symmetry and transitivity), `EqualityCover.image`, `EqualityCover.rel` (the equivalence relation by regular image), `EqualityCover.quotient`, `EqualityCover.projection`, `EqualityCover.projection_eq_iff` (effectiveness: identified exactly when tracked evidence joins), `EqualityCover.exists_desc`, `GenSort`, `genNames`, `genEq`, `genLeft`, `genRight`, `genCover`, `genCover_eq_iff`, `exists_genDesc` (extensional operations descend), `ProofCover.genEquality` (equality clause), `imageSubobject_eq_of_genTransport` (Proposition 5.9 on arbitrary carriers), `pullback_exists_streamClassifier_gen` (Theorem 5.4 on the selected projective cover), `WitnessedSearch` with `.overt` and `nonempty_of_overt` (Lemma 5.15 data), `GenData` (presented sorts, tracked extensional operations, proof names with tracked equality transport, saturated streams, witnessed search), `GenData.proofCover` (formula covers by recursion on syntax), `GenModel`, `GenModel.toModel`, `GenArrow` (tracked name maps carrying evidence, operation evidence, proof transformations, support inclusion), `GenArrow.map`, `GenArrow.toHom`, `GenArrow.setoid`, `GenModel.category`, `internalizeGen` (into all internal models), `internalizeGen_faithful`, `exists_genArrow_of_hom`, `internalizeGen_full`, `exists_kernelCover` (a projective cover of the kernel pair with tracked lifts of the kernel-pair operations), `EqualityCover.nonempty_iso`, `exists_genSort`, `genModel`, `genModelIso`, `exists_genModel`, `internalizeGen_essSurj`, **`internalizeGen_isEquivalence`**. |
| Theorem 5.16 extends Theorem 5.14 | [RelativePresentationComparison](../EffectiveDomainTheory/RelativePresentationComparison.lean): `perEquality` (the equality names `E_P` of a PER sort: pairs of valid names with equal classes), `perSort`, `perEquality_exists_iso` (its effective quotient is `X_ρ`, over the covers), `perCarrierIso`, `toGenNames`, `ofGenNames`, `genNamesIso`, `genEqPairs`, `genCover_ctxMap_perCarrierIso`, `ExtData.toGenData` (the same operations, proof names and streams; equality transport along context evidence; witnessed search from overtness), `ExtData.toGenData_toStructure`, `ExtModel.toGenModel` (axiom transformations extracted by Corollary 5.12), `ExtModel.genModelIso`, `ExtArrow.toGenArrow` (the same carrier trackers, proof transformations and support inclusions), `ExtArrow.toGenArrow_map`, `extToGen`, **`extToGenIso`** (`extToGen ⋙ internalizeGen ≅ internalize ⋙ ι`), `extToGen_faithful`, `extToGen_full`, **`extToGen_essImage_iff`** (the essential image is the general models with modest carriers). |
| Example 5.21 | [RelativeCountable](../EffectiveDomainTheory/RelativeCountable.lean): `subsetAssembly` (a subset of the numerals, modest and externally countable), `semidecidable_of_overt` and `exists_hit_of_overt` (overtness makes membership semidecidable, with a hit stream), `exists_rawSubsetIso`, `ce_of_overt` (in `RT(K₁, K₁)` an overt subset is recognized by a program, through `sigmaTruth_native`), `coHalting`, `rawSubobject_coHalting` (it is upstream's complement of the diagonal halting set), **`coHalting_not_overt`**. The programs `eqAt` and `eqStreamCode` decide equality of numerals. |
| Proposition 5.19 | [RelativePresentations](../EffectiveDomainTheory/RelativePresentations.lean): `CoverOf` (a partitioned name assembly with a regular epic cover), `CoverOf.nonempty`, `TrackedLift` (tracked name maps that descend), `TrackedLift.interpret`, `TrackedLift.exists_interpret_eq` (every map lifts on the projective source cover), `TrackedLift.interpret_eq_iff` (equal interpretations iff equal after the target quotient), `TrackedLift.comp`, `TrackedLift.interpret_comp`, `TrackedLift.id`, `TrackedLift.interpret_id`, `TrackedLift.setoid`, `TrackedLift.interpretEquiv` (lifts modulo this equality are exactly the hom-set), `kernelRelation`, `TrackedLift.interpret_eq_iff_proofNames` (an equation holds iff the lifted pair has tracked proof names in a selected proof cover of the target kernel pair), `CoverOf.exists_comparison` (independence of the selected covers). |
| Proposition 5.19, effective dcpos (§5.4.7) | [RelativeAlgebraPresentations](../EffectiveDomainTheory/RelativeAlgebraPresentations.lean): `TrackedLift.eq_iff_proofNames`, `AlgebraCovers` (covers of `D`, `Idl D`, `Idl (Idl D)`, `O_D`, `Up D` and `Up (Idl D)`), `IsEffective` (Definition 4.13 for a candidate supremum), `ofEffective`, `isEffective_of`, `isEffective_iff` (given the unit law, preservation of the observations is (4.5)), `StructureLifts` (`ŷ`, `â`, `μ̂`, `T̂a` and the two sides of (4.5)), **`isEffective_iff_proofNames`** (descent preserves and reflects the unit, multiplication and observation equations), `exists_structureProofNames`, `IsEffectiveMap`, `effectiveHomEquiv`, `isEffectiveMap_iff`, `MapLifts`, **`isEffectiveMap_iff_proofNames`** (the algebra equation of a map, and a lift of inverse image equalizing the two evaluation maps), `EffectiveLift`, **`effectiveLiftEquiv`** (lifts modulo equality after the quotient map are exactly the effective maps), `effectiveLiftEquiv_comp`, `effectiveLiftEquiv_id`, `EffectiveLift.transport`, `effectiveLiftEquiv_transport` (refining the covers leaves the presented maps unchanged). |
| §5.5.1, partial elements | [RelativePartialElements](../EffectiveDomainTheory/RelativePartialElements.lean): `exists_desc_of_regularEpi`, `PartialPresentation` (a stream `θ` and a value `v : H_θ → P_τ`, `τ`-extensional on hits over the same parameter), `hitValue_extensional` (descent condition on `H_θ ×_P H_θ`), `domCover` (`H_θ ↠ D_θ`), `domValue`, `toPartial` (the map `P → LΣ X_τ` presented), `toPartial_test`, `pullback_toPartial` (its extent is the stream classifier), `toPartial_eq_iff` (equal supports and `τ`-equivalent values), `toPartial_surjective`, `equiv` (the bijection), `hitReindex`, `reindex`, `toPartial_reindex` (naturality in the parameter). [RelativePartialMaps](../EffectiveDomainTheory/RelativePartialMaps.lean): `PartialPresentation.total`, `toPartial_total` (the unit: constant-one stream and the given total value name), `PartialPresentation.test_iff`. |
| §5.4.3 and Theorem 5.17 | [ObservedCoverModels](../EffectiveDomainTheory/ObservedCoverModels.lean): `ocTheory` (generators, cover indices, observation generators, endpoint, order, rows, evaluation), `OCModel.toObservedPresentation`, `compatible_isObservation`, `ofPresentation`, `ofPresentationIso`, `OCModel.isoOfIso`, `IsEmptyCover`, `emptyCoverIso`, `isAlgebraic_of_isEmptyCover`, `exists_emptyCover`. [RelativeObservedCovers](../EffectiveDomainTheory/RelativeObservedCovers.lean): `TrackedCovPresentation`, `interpretCov`, `TrackedCov`, `trackedCompletion`, **`trackedCovEquiv`** (Theorem 5.17), `trackedCompletion_order`, `TrackedIsEmptyCover`, `trackedIsEmptyCover_iff`, `emptyCoverEquiv`, `emptyCoverKleisliEquiv` (empty covers and `AlgED_Σ`), `TrackedLE`, `monoRel`, `respectsRel`, `preservesRel`, `TrackedCovArrow`, `TrackedCovArrow.interpret`, `exists_interpret`, `interpret_eq_iff`, `interpret_eq_iff_proofNames`, `interpretEquiv`, `coverIndependence`, `trackedHomObjectIso`, `trackedFamilyEquiv`, `trackedFamilyEquiv_subst`, `trackedHomObjectIso_naturality` (parameters), `refinementIso` (refinement). |
| §5.4.4, §5.4.5 | [ApproximationModels](../EffectiveDomainTheory/ApproximationModels.lean): `IsRoundedRelation`, `ofRelation`, `SearchablePresentation.homOfRelation`, `hom_ext_relation`, `ApproximationTheory.apTheory` (the diagram theory), `ApStructure.valid_iff`, `ApModel.toSearchable`, `ApModel.edgeHom`, `ApModel.presentationIso`, `ApModel.ofDiagram`, `ApModel.ofDiagramIso`. [RelativeApproximation](../EffectiveDomainTheory/RelativeApproximation.lean): `approxTheory`, `roundedMapTheory`, `ApMod` (`Ap_Σ,mod`), `TrackedApprox`, `interpretAp`, `ApTrk` (`Ap_trk`), `trackedApprox`, **`trackedApproxEquiv`** (the upper edge of the square), `pairData`, `pairRelation`, `edgeLaws_iff_isRoundedRelation`, `TrackedRoundedRel`, `TrackedRoundedRel.interpret`, `exists_interpret`, `interpret_eq_iff`, `interpretEquiv`. |
| Theorem 5.20 | [RelativePartialMaps](../EffectiveDomainTheory/RelativePartialMaps.lean): `ExtPartialMap` (a saturated stream on `P_ρ` and a permitted tracker defined on its hits, with values in `\|τ\|`, extensional there), `ExtPartialMap.Equiv` and `ExtPartialMap.setoid` (equal hit supports, `τ`-equivalent outputs), `toPresentation`, `toPartial`, `pullback_domain` (the domain is the one the stream specifies, whatever else the tracker does), `toPartial_eq_iff` (equality is reflected by support equality and PER equality of outputs), `toPartial_surjective` (externalization: lift the classifier and the value, then search for a first hit with `firstHitCode`, `app_firstHitCode`), `ExtPartialMap.id` (constant-one stream, identity tracker), `restrict` (original stream, identity on names), `compStream` and `mem_hit_compStream` (the guarded stream `γ_a(⟨n, k⟩)` and its support, the sequential domain), `comp` (value tracker `g ∘ f`), `toPartial_id`, `toPartial_comp`, `toPartial_restrict` (Proposition 2.8 identifies unit, composition and restriction), `ExternalPartial` with its `Category` instance, `ExternalPartial.restriction` (**a restriction category**), `SigmaPartial` (`ParΣ(R)`), `ExternalPartial.realize`, its `Faithful` and `Full` instances, `realize_map_mk`, `realize_bar` (compatible with restriction), `modestObjects`, `realizeModest`, `isEquivalence_realizeModest` (**the equivalence with the modest part of `ParΣ(R)`**). |
| §5.5.1, multiplication | [RelativeFlattening](../EffectiveDomainTheory/RelativeFlattening.lean): `NestedPresentation` (outer stream, inner presentation over `H_α`, independence of the outer hit), `descends` and `independent_of_descends` (independence is descent of the outer value through `D_α`), `outerValue`, `toNested`, `toNested_test`, `toNested_surjective` (nested applications present every `P → LΣ LΣ X_τ`), `guardedFlatten`, `mem_hit_guardedFlatten`, `guardedHits`, `guardedHitsInv`, `guardedIso` (**the tracked isomorphism `H_γ ≅ H_β`**), `Programs.diagIndex`, `diagIndex_diag`, `diag_diagIndex`, `Programs.encodeCode`, `app_encodeCode_pair` (the pairing program), `NestedPresentation.flatten` (value `w` after `H_γ ≅ H_β`), `toPartial_flatten` (**guarded flattening presents `μ`**; the intermediate lift is any classifier, not assumed modest). |
| §5.5.1, monad equations | [RelativeFlattening](../EffectiveDomainTheory/RelativeFlattening.lean): `PartialPresentation.Witness` (tracked maps of hit assemblies over the parameter, each way, carrying the values), `Witness.toPartial_eq`, `hitSection`, `unitOuter`, `unitInner`, `unitOuterWitness`, `unitInnerWitness` (the unit cases remove a constantly true stage), `toPartial_flatten_unitOuter`, `toPartial_flatten_unitInner`, `TriplePresentation`, `flattenOuter` (`μ ∘ μ`), `flattenInner` (`μ ∘ LΣ μ`), `assocWitness` (both orders decode to the triple hit witnesses `H_γ`, identified by pairing and unpairing codes), `toPartial_assoc`. |
| §5.5.1, what the presentations present | [RelativeMonadPresentations](../EffectiveDomainTheory/RelativeMonadPresentations.lean): `streamName`, `streamName_test`, `NestedPresentation.toNested_test_partitioned`, `pullback_toNested`, **`toNested_unitOuter`** (`η ∘ z`), **`toNested_unitInner`** (`LΣ η ∘ z`), `TriplePresentation.descends`, `independent_of_descends`, `outerValue`, `toTriple` (the triply nested partial element), `toTriple_test`, `toTriple_surjective`, **`toNested_flattenOuter`** (`μ ∘ t`), **`toNested_flattenInner`** (`LΣ μ ∘ t`), `exists_unit_presentation`, `exists_assoc_presentation`. |
| Theorem 5.22, the square | [SearchableSquare](../EffectiveDomainTheory/SearchableSquare.lean): `splitMap`, `splitMap_comm`, `kleisliSplitting` (the right edge, `P ↦ A_r`, defined before any realizers), `splittingComparison` (`A_r ≅ PtΣ D_r`, naturally), `Full`/`Faithful` instances, `ApOf`, `SearchOf`, `SplitOf`, `semanticOf`, `splittingOf`, `pointsOf`, **`squareComparison`**, `semanticEquiv`, `splittingEquiv`, `pointsEquiv`. |
| Theorem 5.22, finite products | [SearchableSquareProducts](../EffectiveDomainTheory/SearchableSquareProducts.lean): `ApproximationPresentation.unit`, `unitEffectiveIsTerminal`, `pointComparison_preservesLimits`, `SearchablePresentation.unit`, `product`, `productFst`, `productSnd`, `productIsLimit` (Appendix C.4), `preservesFiniteProducts_toEffective`, `preservesFiniteProducts_kleisliSplitting`, `ClosedUnderFiniteProducts`, `ApOf.hasFiniteProducts`, `ApOf.preservesFiniteProducts_semantic`, `ApOf.preservesFiniteProducts_splitting`, `ApOf.preservesFiniteProducts_searchι`, `ApOf.preservesFiniteProducts_splitι`. |
| Theorem 5.22, observations and lifting | [SearchableSquareCompat](../EffectiveDomainTheory/SearchableSquareCompat.lean): `traceHom`, `matrix_traceHom`, `observationEquiv` (arrows are trace homomorphisms), `traceHom_id`, `traceHom_comp`, `splittingSpecIso` (`A_r ≅ Spec_Σ(Γ_r)`), `splittingSpecIso_comm` (evaluation is the pairing of Theorem 4.50), `onePlus`, `onePlusEffectiveIso`, **`onePlusSplittingIso`** (the splitting of `1 + B` is `L̃Σ A_r`), `onePlusSplittingIso_eta`. For every Rosolini object, with no further hypothesis: `IsRosolini.onePlusSplittingIso` ([RosoliniLifting](../EffectiveDomainTheory/RosoliniLifting.lean)). |
| Theorem 5.22, parameters | [SearchableHomObjects](../EffectiveDomainTheory/SearchableHomObjects.lean): `ObservedDcpo.homPre_retract`, `ObservedDcpo.homPre_homPost`, `inclObs`, `projObs`, `matrixOf`, `functorValue_matrixOf` (`m_F(b) = F(r(b))`), `mapOfMatrix`, `valueAt_mapOfMatrix_le` (`F_m(I) = ⊔ {m(b) \| b ∈ I}`), `matrixOf_mapOfMatrix`, `roundIdem`, `roundIdem_le`, `roundedMapLocus`, `roundedMapObject`, `factors_roundedMapLocus_iff` (internal (4.16): `m(b) = ⊔ {m(a) \| ρ(a, b)}`), **`roundedHomIso`** (Theorem 4.46 on hom-objects), `matrixOf_naturality`, `SearchablePresentation.homObjectIso`, `familyEquiv`, `familyEquiv_subst`, `familyEquiv_le_iff`, `familyEquiv_value`. |
| Corollary 5.23, Proposition 5.24 (general) | [SearchableRecognition](../EffectiveDomainTheory/SearchableRecognition.lean): `Admitted.HasPositiveBasisIn`, `hasPositiveBasisIn_iff` (intrinsic recognition by the canonical compact part), `HasPositiveBasisIn.hasPositiveBasis`, `SearchablePresentation.algebraic`, `extendJ_algebraic`, `algebraicSplittingIso`, `canonical`, **`canonicalSplittingIso`** (`JΣ K(A) ≅ A`), `mem_splitOf_of_hasPositiveBasisIn`, `semanticIsoOfIso`, `splittingIsoOfIso`, `traceIsoOfIso`, `splittingIsoOfIso_comm`. |
| Corollary 5.18, Theorem 5.22, Corollary 5.23, Proposition 5.24 in `RT(B, A)` | [RelativeAdequacy](../EffectiveDomainTheory/RelativeAdequacy.lean): `IsModestObject.tensorUnit`, `modest`, `modest_closedUnderFiniteProducts` (Lemma 5.6), `SearchMod` (`Search_Σ,mod`), `SplitMod` (`A_Σ,sp`), **`trackedSemanticEquiv`** (Corollary 5.18), `trackedSplittingEquiv`, **`trackedSquare`** (Theorem 5.22), `trackedSquare_hom_app`, `HasFiniteProducts` for `ApMod` and `ApTrk`, `preservesFiniteProducts_trackedSemantic`, `preservesFiniteProducts_trackedSplitting`, `modest_of_iso`, **`exists_tracked_canonical`** (Corollary 5.23), **`trackedChangeIso`** (Proposition 5.24). |
| Corollary 5.18 and Theorem 5.22, domain lifting in `RT(B, A)` | [RelativePrinciples](../EffectiveDomainTheory/RelativePrinciples.lean): `Relative.bot_mem_sigma` (`⊥ ∈ Σ`), `Relative.two_overt`. [RelativeLifting](../EffectiveDomainTheory/RelativeLifting.lean): `OnePlus.isDisjointUnion`, `Relative.tagged` (the tagged carrier), **`Relative.IsModestObject.onePlus`** (`1 + B` is modest), `Relative.liftedPresentation`, `Relative.liftedSemanticIso` (its completion is `(D_r)⊥`), **`Relative.liftedSplittingIso`** (its splitting is `L̃Σ A_r`), `Relative.liftSplit`, `Relative.liftTracked`, `Relative.trackedLiftComparison` (naturally in tracked rounded relations). `liftTracked` is `L̃Σ` transported along `trackedSplittingEquiv`, so on arrows the comparison is its defining isomorphism; the content is that the tagged presentation `1 + B` is again tracked and modest and presents the lift (`liftedSplittingIso`). These clauses assume `[Nontrivial A]`, and they fail over the one-element algebra: `Relative.not_modest_onePlus_unit` (the one-point basis is modest, `1 + 1` is not), with `Relative.not_modest_onePlus` and `Relative.not_degenerate_tensorUnit`. |
| Theorem B | [TheoremB](../EffectiveDomainTheory/TheoremB.lean): **`theoremB_semantic`** (Theorems 4.21, 4.26, 4.30 locally ordered; Theorem 4.32 with its order and internal hom-isomorphisms; `JΣ`; Theorem 4.33), **`SearchablePresentation.theoremB_searchable`** (the square, full faithfulness, finite products, observations, lifting, parameters), **`Relative.theoremB_realizability`** (Theorems 5.17 and 5.20 with the algebraic clause `emptyCoverEquiv` and parameters `trackedFamilyEquiv_subst`, Corollary 5.18, Theorem 5.22 with finite products, positive observations, parameters (`homObjectIso`, `familyEquiv_subst`) and lifting (`onePlusSplittingIso` with `bot_mem_sigma` and `two_overt`; for tracked modest presentations `liftedSplittingIso` and `trackedLiftComparison`, when `A` is nontrivial), Corollary 5.23). The searchable bundle also states the unit clause `onePlusSplittingIso_eta` and the partiality comparison with its naturality, unit and multiplication (`Partial.comparisonNatIso`, `Partial.comparisonIso_eta`, `Partial.comparisonIso_mult`). |

These are the representation choices.

* §5.4. Signatures are finitary: arities are lists of sorts, and axioms are sequents in a
  context. Interpretation needs only finite products, regularity and finite joins of
  subobjects. `RT(B, A)` has no chosen coproducts, so joins are axiomatized as least upper
  bounds (`SubobjectJoins`); in `RT(B, A)` they are the Heyting joins of EffectiveTopos.
* Theorem 5.14. The internal side is the full subcategory `modestModels` of `Model` on modest
  carriers. An external model carries its data on names: a tracked operation is an assembly
  map of name tuples that is extensional for the PERs, and equality transport is upstream's
  `EqualityTransport` for the context quotient. An external arrow carries its name maps,
  operation preservation, proof transformations and support inclusions. Arrows are identified
  when their interpreted carrier maps agree, as a quotient (`ExtArrow.setoid`). Validity of an
  axiom is Corollary 5.12 applied to the translated formulas (`ExtData.translate`), whose
  interpretation is the internal one (`ExtData.interp_translate`).
* Example 5.21 is stated with upstream's notions only: `Semidecidable`, `recognizes_of_semidecidable`
  and `cohalting_not_semidecidable`, without Mathlib's computability library.
* Proposition 5.19 is proved for arbitrary objects and maps of `RT(B, A)`. Each algebra law
  (unit, multiplication, observation) is an equation between composites of structure maps. Its
  transport is therefore `interpret_comp` together with `interpret_eq_iff` or
  `interpret_eq_iff_proofNames`. The ideal object is not replaced by anything: a cover only
  presents it, so its universal property is untouched. The instance for the `JΣ`-algebra
  structure maps of an effective dcpo follows §5.4.7. Its observation equation is (4.5) on the
  actual ideal object `Ideal.obj`. The observation component of a map is a lift of inverse image
  that equalizes the two evaluation maps.
* Theorem 5.16. A presented sort is a partitioned name assembly with an `EqualityCover`; its
  carrier is the exact quotient of the regular image of the evidence. Upstream's
  `Assembly.InternalEquivalence` is not used, because Mathlib's `EquivalenceRelation` asks for
  joint monicity and equality evidence keeps proof names. Extensionality and operation
  preservation are stated as the existence of tracked evidence maps; relation transport and
  proof transformations are data. Formula proof covers are built directly on the syntax of
  `PositiveGeometric.Formula`. The M7 `Formula` type is not reused, because its equality
  clause expects carriers that are quotients of assemblies. Witnessed search keeps the chosen
  projective cover of `Σ^X` and the presenting stream as data, as Lemma 5.15 does. The target
  of `internalizeGen` is the category of all internal models. The remark that this extends
  Theorem 5.14 is `extToGen`. A PER sort is the presented sort whose equality proof cover is the
  kernel pair `E_P` of `P_ρ ↠ X_ρ`, and the split data are kept. Split search becomes witnessed
  search through overtness (Proposition 5.13, Lemma 5.15). The axiom transformations over the
  general formula covers are extracted from validity (Corollary 5.12), because the general
  formula covers are built differently from those of §5.3.2.
* In §5.5.1 the lift `LΣ X_τ` is any `PartialMapClassifier` for `Σ` on `X_τ`, and the parameter
  is any partitioned assembly. The manuscript says "projective". Partitioned assemblies are
  projective (`exists_lift_of_partitioned`), and every object is covered by one
  (`CoverOf.nonempty`). A projective parameter is therefore a retract of a partitioned one, so
  partitioned parameters suffice. The domain of a presented element is the hit support of its stream, whatever else
  the value tracker does (`pullback_toPartial`). `toPartial_eq_iff` identifies the kernel of
  `toPartial` with the manuscript's equality of presentations.
* Theorem 5.20. `ParΣ(R)` is `SigmaPartial p`, the Kleisli category of the lifting monad of the
  Rosolini dominance. The chosen lifts are `sigmaLift`. Its restriction structure is
  `PartialMapClassifier.restriction` from M2. The objects of `ExternalPartial p` are PERs `ρ`,
  standing for `X_ρ`. Hom-sets are representatives modulo the manuscript's equality. The
  manuscript derives associativity and the restriction equations from equality of domains and
  values. In Lean this is `toPartial_eq_iff`, which makes `realize` faithful, with
  `toPartial_comp`, `toPartial_id` and `toPartial_restrict`. The laws are therefore transported
  from `ParΣ(R)` along `realize`.
* Parameters. A family over `S` of external partial maps `X_ρ ⇀ X_τ` is a partial element over
  a partitioned cover of `S × X_ρ`. `PartialPresentation` handles any partitioned parameter;
  `ExtPartialMap.toPresentation` is the case of the source cover alone. Compatibility with
  reindexing is `toPartial_reindex`. Compatibility with the partial-map classifier is
  `realize_map_mk`, `pullback_domain`, `toPartial_id`, `toPartial_comp` and `toPartial_restrict`.
* Monad equations. Following the manuscript, these are presentation-level witnesses
  (`Witness`), and their equality is equality of represented partial elements
  (`Witness.toPartial_eq`). The semantic monad laws themselves are those of `liftingMonad`.
  `toPartial_flatten` identifies `flatten` with `μ`.

* Theorem 5.17. An arrow is an arrow of `Cov_Σ` between the interpretations, taken modulo
  equality of interpretations (`TrackedCov`, `interpretEquiv`). Its tracked form
  (`TrackedCovArrow`) presents it on projective covers with tracked proof-name transformations
  for monotonicity, cover preservation and observation preservation. Parameters are handled by
  Theorem 4.29 on internal hom-objects. Refinement is a tracked isomorphism of external
  models.
* Corollary 5.18 and Theorem 5.22. `Ap_trk` has the interpreted rounded matrices as arrows, as
  an `InducedCategory`. A tracked rounded relation is a representative. Its composite is given
  by existence (`TrackedRoundedRel.exists_interpret`), with equality modulo interpretation
  (`interpret_eq_iff`).
* The Kleisli splitting `A_r` (`kleisliSplitting`) is defined from `JΣ` and `r` without `D_r`,
  as the manuscript requires. `splittingComparison` relates it to `PtΣ D_r`.
* Finite products of `Ap_Σ,M` are reflected from `EDcpoΣ` along the fully faithful completion.
  The terminal presentation and binary products are explicit (Appendix C.4). `M` only needs to
  contain `1` and be closed under binary products. The modest objects satisfy this.
* The lifting clause is proved for any dominance with `⊥ ∈ Σ` and `2` overt (the hypotheses of
  Theorem 4.53 in M6), and any chosen lifts `L`. Multiplication is carried by
  `Partial.comparisonIso_mult` from M6. It is not restated through `1 + (1 + B)`.
* The parameter clause is proved on internal hom-objects, as for Theorem 5.17. The comparison
  on arrows is the internal hom-isomorphism of `FΣ ⊣ PtΣ` (Theorem 4.32 enriched), restricted
  along the effective splitting `D_r ⇄ FΣ B` of Proposition 4.40. The proof of Theorem 5.22
  describes it this way. The rounded maps `Rnd_r(B, PtΣ D)` are characterized
  presentation-wise by `factors_roundedMapLocus_iff`. For `D = D_s` these are the positive
  rounded matrices. Their values are `Σ`-classified rounded ideals of `C`, the points of `A_s`.
* Corollary 5.23. "Admitting a positive basis in `M`" (`HasPositiveBasisIn`) is a property of
  the algebra. It is recognized on the canonical compact part (`hasPositiveBasisIn_iff`),
  whatever generators are chosen.
* Proposition 5.24 takes inverse tracked rounded relations as data. Their hypotheses are
  equations of interpreted matrices, so the conclusion does not depend on the trackers.

The lifting clause in `RT(B, A)` assumes that `A` has two distinct elements, as Lemma 5.7 does for
`Σ`. Over the one-element algebra modest objects are subterminal (`IsModestObject.subterminal`) and
`1 + 1` is not, so the clause fails there.

In §5.5.1, the semantic reading of the unit and triple presentations is stated in
`RelativeMonadPresentations`. `toNested (unitOuter R)`, `toNested (unitInner R)`, `flattenOuter T`
and `flattenInner T` present `η ∘ z`, `LΣ η ∘ z`, `μ ∘ t` and `LΣ μ ∘ t`. The classifier semantics
of a `TriplePresentation` is `toTriple`, built like `toNested` one stage further out; every triply
nested partial element is presented (`toTriple_surjective`).

The M8 modules depend only on `propext`, `Classical.choice` and `Quot.sound`. This was checked
for `TrackedLift.interpretEquiv`, `TrackedLift.interpret_eq_iff`, `TrackedLift.interpret_comp`,
`TrackedLift.interpret_eq_iff_proofNames`, `CoverOf.exists_comparison`,
`PartialPresentation.toPartial_eq_iff`, `PartialPresentation.toPartial_surjective`,
`PartialPresentation.equiv`, `PartialPresentation.pullback_toPartial`,
`PartialPresentation.toPartial_reindex` and `PartialPresentation.toPartial_total`. It was also
checked for `ExtPartialMap.toPartial_eq_iff`, `ExtPartialMap.toPartial_surjective`,
`ExtPartialMap.pullback_domain`, `ExtPartialMap.toPartial_id`, `ExtPartialMap.toPartial_comp`,
`ExtPartialMap.toPartial_restrict`, `ExternalPartial.realize_map_mk`,
`ExternalPartial.realize_bar` and `ExternalPartial.restriction`. The same holds for
`ExternalPartial.isEquivalence_realizeModest`, `NestedPresentation.toNested_surjective`,
`NestedPresentation.independent_of_descends`, `NestedPresentation.toPartial_flatten`,
`guardedIso`, `Programs.app_encodeCode_pair` and `PartialPresentation.Witness.toPartial_eq`.
It holds for `NestedPresentation.toPartial_flatten_unitOuter`,
`NestedPresentation.toPartial_flatten_unitInner` and `TriplePresentation.toPartial_assoc`.
Finally it holds for `internalize_isEquivalence`, `ExtArrow.exists_of_name`,
`ExtModel.toModel` and `exists_extModel` (Theorem 5.14), for `internalizeGen_isEquivalence`,
`GenModel.toModel`, `exists_genModel`, `exists_kernelCover` and
`WitnessedSearch.nonempty_of_overt` (Theorem 5.16), and for `app_eqAt`,
`semidecidable_of_overt`, `exists_hit_of_overt`, `exists_rawSubsetIso`, `ce_of_overt`,
`rawSubobject_coHalting` and `coHalting_not_overt` (Example 5.21).
The same holds for the 5.17–5.24 and Theorem B declarations. The audit covered
`trackedCovEquiv`, `TrackedCovArrow.interpretEquiv`, `trackedFamilyEquiv_subst`,
`trackedApproxEquiv`, `TrackedRoundedRel.interpret_eq_iff`, `squareComparison`,
`semanticEquiv`, `splittingEquiv`, `pointsEquiv`, `unitEffectiveIsTerminal`,
`preservesFiniteProducts_toEffective`, `preservesFiniteProducts_kleisliSplitting`,
`ApOf.preservesFiniteProducts_semantic`, `ApOf.preservesFiniteProducts_splitting`,
`observationEquiv`, `matrix_traceHom`, `splittingSpecIso_comm`, `onePlusSplittingIso_eta`,
`roundedHomIso`, `factors_roundedMapLocus_iff`, `matrixOf_naturality`, `familyEquiv_subst`,
`familyEquiv_le_iff`, `familyEquiv_value`, `hasPositiveBasisIn_iff`, `canonicalSplittingIso`,
`traceIsoOfIso`, `splittingIsoOfIso_comm`, `trackedSemanticEquiv`, `trackedSquare`,
`modest_closedUnderFiniteProducts`, `exists_tracked_canonical`, `theoremB_semantic`,
`SearchablePresentation.theoremB_searchable` and `Relative.theoremB_realizability`.
It holds for the three later additions: `toNested_unitOuter`, `toNested_unitInner`,
`toNested_flattenOuter`, `toNested_flattenInner`, `toTriple_surjective`,
`exists_unit_presentation` and `exists_assoc_presentation` (§5.5.1);
`isEffective_iff_proofNames`, `isEffectiveMap_iff_proofNames`, `effectiveLiftEquiv` and
`effectiveLiftEquiv_transport` (Proposition 5.19); and `extToGenIso`, `extToGen_full`,
`extToGen_faithful` and `extToGen_essImage_iff` (Theorem 5.16 extends Theorem 5.14). The
whole-library check over the 314 `EffectiveDomainTheory` modules (23,402 constants) finds no other
axiom.

## M9 declaration ledger

M9 is complete. The last sentence of Example 6.3 refers forward to Theorem 6.38: in the
effective topos, `Tot` restricted to `PF` is not `Σ`-classified. That clause is proved in M11
(`ModelPrinciples.totality_not_admissible`).

Formalized:
* the numerical and finite data of §6.1;
* (6.1), Proposition 6.1, Theorem 6.2, (6.2) and (6.3);
* §6.1.1, including the finite-information matrix of composition;
* Example 6.3, up to the Theorem 6.38 clause;
* §6.1.2;
* Proposition 6.4, Theorem 6.5, Remark 6.6, Theorem 6.7, both parts of Theorem 6.8 and
  Proposition 6.9;
* §6.4.1: the preservation properties of `u* : E/S → E/T` stated before Proposition 6.10, and
  every clause of Proposition 6.10.

The exit criterion is met.
* An observed numerical function is evaluated by `ev`, specialized by the transpose `lam` of
  Theorem 6.2 and composed by `comp`. All three are maps of `EDcpoΣ`, so they apply to
  functions given in an arbitrary context `X` as effective maps `X → F`. No program index
  appears.
* The extension criterion of Theorem 6.5 (`extends_iff`) requires the observation transpose
  `g`. The Set model of Remark 6.6 shows that automatic extension fails.
* Theorem 6.7 uses the basic approximants `r(b)` as witnesses. It is instantiated at the
  rational cuts of Example 4.45, which have no compact elements.

| Part I items | Lean declarations |
| --- | --- |
| §6.1, numerals and decidable logic | [NumeralObjects](../EffectiveDomainTheory/NumeralObjects.lean): `NumeralObject`, `iter`, `iter_zero`, `iter_succ`, `iter_unique` (iteration with parameters), `induction`, `degenerate_of_zero_eq_succ`, `pred`, `succ_pred`, `decidable_eq`, `admissible_eq`. [DecidableLogic](../EffectiveDomainTheory/DecidableLogic.lean): `Truth.disj`, `Truth.holds_disj`, `Truth.IsDecidable`, `Truth.IsDecidable.admissible`. |
| §6.1, finite data | [FiniteSubsets](../EffectiveDomainTheory/FiniteSubsets.lean): `FinitePower.reach`, `FinitePower.finite`, `empty_finite`, `adjoin_finite`, `FinitePower.induction`. [FiniteQuantifiers](../EffectiveDomainTheory/FiniteQuantifiers.lean): `forallMem`, `forallMem_adjoin_iff`, `forallMem_valued`, `forallMem_sigma`, `decidable_mem`, `admissible_matrix`. [FiniteOvertness](../EffectiveDomainTheory/FiniteOvertness.lean): `FinitePower.adjoinPred`, `FinitePower.overt`. [FiniteGraphs](../EffectiveDomainTheory/FiniteGraphs.lean): `FiniteGraph.functional`, `isDecidable_functional`, `FiniteGraph.obj` (the object `G`), `relates_iff`, **`FiniteGraph.isPositiveBasis`**, `ofCode`, `empty`, `single`, `unionBelow`. |
| (6.1), Proposition 6.1, (6.3) | [FunctionObject](../EffectiveDomainTheory/FunctionObject.lean): `FinitePower.exists_bound` (finitely many witnesses in an ideal are bounded by one member), `pres`, `observed` (`F`), `isSearchable`, `graph`, `mem_graph`, `graph_functional`, `partialMaps`, `subgraphs`, `mem_subgraphs`, `mem_iff_le_graph`, **`graphIso`** (Proposition 6.1), `mem_graph_sup`, `delta`, `delta_mem_obs`, `mem_obs_iff` (6.3), `trace_sigma`, `eq_union_delta`, `overtFamily_trace`. [TotalityExample](../EffectiveDomainTheory/TotalityExample.lean): `ext_graph` (elements of `F` are determined by their graphs), `graph_mono`. |
| Theorem 6.2 | [NumericalExponential](../EffectiveDomainTheory/NumericalExponential.lean): `numeralsObs`, `liftedObs` (`N⊥`, Theorem 4.53), `applyArrow`, `fromFunction`, `functionIso`, `dcpoIso` (`F ≅ [N → N⊥]`), `evalDcpo`, `evalDcpo_eq_iff`, `comap_evalDcpo_positive`, `ev`, `mem_curryDcpo`, `curryDcpo`, `delta_comap_curry` (6.4), `ObservedDcpo.obs_insert`, `ObservedDcpo.obs_finiteMeet`, `obs_comap_curry`, `lam`, `eval_triangle`, `eq_lam_iff`, **`homEquiv`**, `homEquiv_naturality`. |
| (6.2) | [FunctionPoints](../EffectiveDomainTheory/FunctionPoints.lean): `numerals_points`, `evPoint`, `usem` (`U_sem`), `usem_value`, `usem_extent_admissible`, `factors_usem_extent` (the domain of `U_sem` is jointly `Σ`-classified), `admissible_graph_defined`, `admissible_partialFamily`, `ofPartial`, `mem_ofPartial`, `ofPartial_points`, `pointsHom_value`, `mem_graph_pointsInv`, **`pointsIso`** (`PtΣ(F) ≅ (LΣ N)^N`). |
| §6.1.1 | [TypedComposition](../EffectiveDomainTheory/TypedComposition.lean): `mem_graph_iff_ev`, `ev_lam`, `seqEval` (strength, lifting and multiplication), `seqEval_value`, **`comp`**, `ev_comp`, `mem_graph_comp` (relational composite), `comp_assoc_apply`, **`comp_assoc`**, `idPoint` (the total identity), `mem_graph_idPoint`, **`comp_id`**, **`id_comp`**. [FunctionPoints](../EffectiveDomainTheory/FunctionPoints.lean): `compPt`, `usem_compPt_value` (at effective points, composition of `Σ`-partial functions). [CompositionMatrix](../EffectiveDomainTheory/CompositionMatrix.lean): `witnessCat` (`G × G`), `overt_witnesses`, `stepFamily`, `stepFamily_mono`, `compMatrix`, `factors_compMatrix`, `admissible_stepFamily`, `admissible_compMatrix` (the witnesses form an overt finite-data object with a `Σ`-classified matrix), **`mem_comp_iff`** (a finite output graph is produced exactly when finite graphs of the inner and outer function contain the intermediate values). |
| Example 6.3 | [TotalityExample](../EffectiveDomainTheory/TotalityExample.lean): `NumeralObject.induction_imp`, `NumeralObject.induction_eq`, `NumeralObject.add`, `add_zero`, `add_succ`, `add_comm`, `NumeralObject.lt`, `degenerate_of_add_succ_eq`, `degenerate_of_lt_self`, `stage` (`g_k = {(i, i) \| i < k}` by iteration), `stage_succ`, `stage_mem`, `chainGraph`, `chainGraph_le_add`, `chainPoint` (`↓g_k`), `chainPoint_le_add`, `chainIdeal`, `mem_graph_chainSup`, **`chainSup_eq_idPoint`** (the supremum is the total identity), `totalLocus`, `totality`, `total_chainSup`, `degenerate_of_total_le` (no member of the chain is total), **`not_isScott_totality`**, **`totality_not_mem_obs`**. |
| §6.1.2 | [EnumerableSubsets](../EffectiveDomainTheory/EnumerableSubsets.lean): `basis` (`Fin(N)`), `isPositiveBasis`, `observed` (`W`), `factors_obs_iff`, `union`, `mem_union`, **`unionIso`** (with `Ω^N`), `mem_iff_le_union`, `finSubsets`, `mem_union_finSubsets`, `mem_union_sup`, `finSubsets_points`, `mem_union_iff_singleton`, `union_sigma`, **`pointsIso`** (`PtΣ(W) ≅ Σ^N`), `sigmaPowerIso`. |
| Proposition 6.4 | [PointsObservations](../EffectiveDomainTheory/PointsObservations.lean): `Scott.compose`, `ObservedDcpo.compFamily`, `homComp`, `homName` (§6.2.1), `sierpinski`, `liftOneIso`, `sierpinskiIsoLift`, `sierpinski_points`, **`pointsIso`**, `pointsIso_naturality`, **`obsIso`**, `obsFamily`, `obsIso_naturality`, `valueAt_compFamily_point`, `ObservedPreorder.restrictObs`, `restrictObs_naturality` (the square (6.5)). |
| Theorem 6.5 | [ChuRepresentation](../EffectiveDomainTheory/ChuRepresentation.lean): `ChuSpace`, `ChuSpace.homLocus`, `ChuSpace.compPairs`, `ChuSpace.homComp`, `chuFunctor`, `chuHom`, `homComp_chuHom`, `homName_id_chuHom`, `ApproximationPresentation.restrictObs_mono` (separation), `ObservedDcpo.IsSearchable`, `ObservedDcpo.SearchCat`, `rowFamily` (the matrix (6.7)), `rowFamily_rounded`, `chuExtension`, `valueAt_chuExtension`, `ChuSpace.prePost`, `chuExtend`, `family_ext_basic`, `family_ext_points`, `eq_of_ptMap_eq`, `gval_eq_comapAt`, `eq_obsMap_of_square`, `square_iff`, **`extends_iff`**, **`isIso_chuHom`**, **`searchChuFullyFaithful`**. |
| Remark 6.6 | [RestrictionNotOnto](../EffectiveDomainTheory/RestrictionNotOnto.lean): `SetModel.sigma_eq_top`, `SetModel.oneLift`, `oneLift_points`, `not_exists_restrictObs_eq_botName`, **`not_epi_restrictObs`**, `not_extends_swap`, `not_exists_square_swap`, `topObs`, **`not_forall_extends`**, `Points.holds_observe`, `ObservedPreorder.mem_iff_of_restrictObs_eq`. |
| Theorem 6.7 | [FiniteInformation](../EffectiveDomainTheory/FiniteInformation.lean): `roundedObs`, `factors_roundedObs_iff`, `basicRestrict`, `basicRestrict_locus`, `basicRestrict_toUpper`, **`finiteInfoIso`**, `value_finiteInfoIso_inv`, `mem_finiteInfoIso_inv` (6.8), `admissible_finiteInfo_conj`, `admissible_finiteInfo`, `observe_finiteInfoIso_inv`, `witness`, `ObservedPreorder.classifiedObs`, `image_witness`, `RationalOrder.finiteInfoIso`, `basicPointOf`, `finiteInfoIsoOf`, `finiteInfoIsoOf_hom_locus`, `mem_finiteInfoIsoOf_inv`, `image_witnessOf`. |
| Theorem 6.8 | [AbstractRice](../EffectiveDomainTheory/AbstractRice.lean): `HasEffectiveBottom`, `IsDiscrete`, **`riceIso`** (on hom-objects), `eq_const_of_discrete`. [DiscreteDecisions](../EffectiveDomainTheory/DiscreteDecisions.lean): `OmegaCat.discrete`, `DiscreteDcpo.eq_of_mem`, `DiscreteDcpo.sup`, `DiscreteDcpo.dcpo`, `DiscreteDcpo.isScott`, `DiscreteDcpo.observed`, `observed_isDiscrete`, `Two.obj`, `DiscreteDcpo.two`, **`decisionIso`**, **`decision_const`**, `ObservedDcpo.partition_const`. |
| Proposition 6.9 | [PredicateTransformers](../EffectiveDomainTheory/PredicateTransformers.lean): `Partial.observedMonad`, `positive` (`U⁺`), `diamond` (`f⋄`), `diamondUp`, `mem_diamondUp`, **`diamond_kleisli`**, **`diamond_eta`**, `diamond_kleisli'`, `diamond_eta'`, `diamondUp_meet`, `union_diamondUp`, `mem_union_diamondUp`, `mem_diamondUp_top`, `diamond_top_iff`, `diamond_top_iff_extent`, **`diamond_injective`**, `ObservedDcpo.relates_iff_obs_of_iso`. |
| §6.4.1, slices and `u*` | [SliceRegular](../EffectiveDomainTheory/SliceRegular.lean): `regular` (`E/S` is regular). [SliceSubobjects](../EffectiveDomainTheory/SliceSubobjects.lean): `cartesianMonoidal`, `subobjectEquiv`. [SliceClassifier](../EffectiveDomainTheory/SliceClassifier.lean): `omega` (`Ω_S`), `rho`, `sigma` (`Σ_S`), **`isDominance`**. [SliceClosed](../EffectiveDomainTheory/SliceClosed.lean): `obj` (the exponential), `homEquiv`, **`monoidalClosed`**. [SlicePullback](../EffectiveDomainTheory/SlicePullback.lean): `reindex` (`u*`), `push` (`Σ_u`), `toS`, `ofS`, `eltEquiv`, `isRegularEpi_push_iff`, `isRegularEpi_liftMap` (images), `forall_push`, `exists_elt`, `pbProd`, `pbFam`, `holds_pbFam`. [SliceNumerals](../EffectiveDomainTheory/SliceNumerals.lean): `numerals` (`N_S`), `numeralsIso`, `reindex_succ_numeralsIso`, `reindex_zero_numeralsIso`, **`isNNO_reindex`** (`u*` preserves the natural numbers object). |
| Proposition 6.10, comparison isomorphisms | [SliceOmega](../EffectiveDomainTheory/SliceOmega.lean): `omegaObj` (`u* P`), `omegaFunctor`, `restrictIso` (loci of power objects). [SliceIdeals](../EffectiveDomainTheory/SliceIdeals.lean): `idealIso`, `upperIso`, `dcpoObj`, `dcpoFunctor`, **`freeIso`** (`u* Idl_S(D) ≅ Idl_T(u* D)`). [SliceObservations](../EffectiveDomainTheory/SliceObservations.lean): `truthS`, `upS`, `obsT`, `observedObj`, `observedFunctor`. [SliceClosure](../EffectiveDomainTheory/SliceClosure.lean): `obsT_generated`, `observedObj_ofGenerators` (the least observation closure). [SlicePoints](../EffectiveDomainTheory/SlicePoints.lean): **`ptIso`** (`u* P_S D ≅ P_T(u* D)`), **`obsIsoD`**, `observe_comparison` (evaluation). [SliceLift](../EffectiveDomainTheory/SliceLift.lean): `partialIso`, `liftDcpoIso`, **`liftObsIso`** (`u* L_S D ≅ L_T(u* D)`), `liftObsIso_eta`, `liftObsIso_mult`. [SliceAdmitted](../EffectiveDomainTheory/SliceAdmitted.lean): **`admittedOmegaIso`** (`u* JΣ,S(P) ≅ JΣ,T(u* P)`), `admittedOmegaIso_unit`, `admittedOmegaIso_mult`. |
| Proposition 6.10, indexed categories and functors | [SliceIndexed](../EffectiveDomainTheory/SliceIndexed.lean): `IndexedCat`, `IndexedCat.toPseudofunctor`, `IndexedFunctor`, `IndexedFunctor.toStrongTrans`, `sliceIndexed` (`S ↦ E/S`), `omegaIndexed`, `observedIdIso`, `observedCompIso`. [SliceIndexedFunctors](../EffectiveDomainTheory/SliceIndexedFunctors.lean): `IndexedCat.ofLaws`, `IndexedCat.op`, `IndexedFunctor.ofComparison`, `dcpoIndexed`, `EDcpo`, `observedIndexed` (`S ↦ EDcpoΣ(E/S)`), `ptIso_id`, `ptIso_comp`, `obsIsoD_id`, `obsIsoD_comp`, `partialIso_id`, `partialIso_comp`, `admittedOmegaIso_id`, `admittedOmegaIso_comp`, **`idealIndexed`** (`Idl`), **`admittedIndexed`** (`JΣ`). [SliceIndexedPoints](../EffectiveDomainTheory/SliceIndexedPoints.lean): **`pointsIndexed`** (`P`), **`observationIndexed`** (`O`, on the opposite indexed category). [SliceIndexedLift](../EffectiveDomainTheory/SliceIndexedLift.lean): `liftObsIso_id`, `liftObsIso_comp`, **`liftIndexed`** (`L`). |
| Proposition 6.10, transformers and extension | [SliceIndexedLift](../EffectiveDomainTheory/SliceIndexedLift.lean): `kleisliMap` (transport of Kleisli arrows), `kleisliMap_eta`, `kleisliMap_comp`, `positive_upperIso`, `positiveObsMap_comparison`, **`diamond_comparison`** (`u*(f⋄)` is `(u* f)⋄` under the comparisons). [SliceIndexedExtension](../EffectiveDomainTheory/SliceIndexedExtension.lean): `presObj` (the reindexed presentation), `presObj_isSearchable`, `presRoundedIso`, `observedCompletionIso`, **`isSearchable_observedObj`**, `ptMap_observedMap`, **`obsMap_observedMap`** (`(u* F)* = u*(F*)`), **`square_comparison`**, **`extension_comparison`**. |

These are the representation choices.

* `N` is a natural numbers object (`NumeralObject`). Iteration and induction with parameters
  come from cartesian closure. Overtness of `N` (`Overt ρ σ 𝒩.N`), `⊥ ∈ Σ` and dominance of
  `Σ` are explicit hypotheses where they are used.
* The finite data are Kuratowski-finite subsets, reached from `∅` by adjoining elements. They
  are not sorted lists. Disjunction is impredicative, because the regular category need not
  have coproducts. For the same reason, `2` is the object of decidable truth values.
  Overtness of finite subsets is proved by induction on the reachability stages, not by an
  enumeration of lists.
* Example 6.3 states "not Scott open" internally: if `Tot` were Scott open, the terminal
  context would be degenerate (every truth value would hold). The chain `↓g_k` enters as the
  ideal `{J | ∃k. J ≤ ↓g_k}` of `F`, which it generates. Addition and the strict order on `N`
  are defined in the same module for this purpose.
* The finite-information matrix of §6.1.1 bounds the intermediate-value witnesses once, in the
  product ideal `g × f` of `G × G`.
* The slices of §6.4.1 are instances of the generic setting: `E/S` is regular, with the
  classifier `Ω_S`, the dominance `Σ_S` and the natural numbers object `N_S = N × S`. Its
  exponentials are constructed in `SliceClosed` from the power objects of `E`; the indexed
  modules take `[∀ S, MonoidalClosed (Over S)]` as a hypothesis, which `monoidalClosed`
  discharges.
* Generalized elements of `u* X` at a stage `B` over `T` are generalized elements of `X` at
  `Σ_u B` over `S` (`toS`, `ofS`). Each comparison isomorphism of Proposition 6.10 is
  built through this correspondence, construction by construction: subobjects, products,
  families, loci in power objects, ideals, upper sets, observation structures, their least
  closure, points, observations, the partial-map classifier and the admissible ideals. This is
  the manuscript's argument that `u*` preserves the defining universal properties. There is no
  general theorem that a logical functor preserves every bounded construction.
* An indexed category is given by fibres, reindexing functors and identity and composition
  constraints satisfying the pseudofunctor laws (`IndexedCat`). It yields a Mathlib
  `Pseudofunctor (LocallyDiscrete Eᵒᵖ) Cat` (`IndexedCat.toPseudofunctor`). An indexed functor
  has components and comparison isomorphisms with identity and composition coherence
  (`IndexedFunctor`), and yields a strong transformation (`IndexedFunctor.toStrongTrans`). The coherence of each comparison is reduced to that of slice
  pullback, as in the proof of Proposition 6.10.
* The extension comparison follows the proof of Proposition 6.10, applied to the formulas of
  Theorem 6.5. A searchable presentation `(B, r)` over `S` is reindexed to `(u* B, u* r)`
  over `T`. Its observed completion is `u*` of the original one (`observedCompletionIso`), so
  `u*` preserves searchability. Uniqueness in Theorem 6.5 (`eq_of_ptMap_eq`) then identifies
  the extension of the transported point map with `u* F` (`extension_comparison`), and its
  observation transpose with `u*(F*)` (`obsMap_observedMap`). The square (6.6) is carried to
  the square (6.6) over `T` (`square_comparison`).
* The positive predicate transformers are compared through the transport `kleisliMap` of
  Kleisli arrows, which preserves units and Kleisli composition (`kleisliMap_eta`,
  `kleisliMap_comp`). Hence the equations `(g ⋆ f)⋄ = f⋄ g⋄` and `η⋄ = id` of Proposition 6.9
  over `T` are the reindexed equations over `S` (`diamond_comparison`).
* In `SliceIndexedPoints`, six declarations raise `maxHeartbeats` to `1000000`. The kernel
  check of the effective-point and observation comparisons unfolds the point and observation
  functors and takes 20–40 s per declaration. The module builds in about four minutes.

Nothing in 6.1–6.10 remains open. The last clause of Example 6.3 is in M11.

The axiom audit was run on the headline declarations of every M9 module. Each depends only on
`propext`, `Classical.choice` and `Quot.sound`. The audited declarations are
`ObservedDcpo.riceIso`, `ObservedDcpo.eq_const_of_discrete`, `ObservedDcpo.pointsIso`,
`ObservedDcpo.pointsIso_naturality`, `ObservedDcpo.obsIso`, `ObservedDcpo.obsIso_naturality`,
`ObservedDcpo.valueAt_compFamily_point` and `ObservedPreorder.restrictObs_naturality`. They
also include `ObservedDcpo.isIso_chuHom`, `ObservedDcpo.searchChuFullyFaithful`,
`ObservedDcpo.extends_iff`, `ApproximationPresentation.restrictObs_mono`,
`SetModel.not_epi_restrictObs`, `SetModel.not_forall_extends`,
`ApproximationPresentation.finiteInfoIso`, `ApproximationPresentation.image_witness`,
`ApproximationPresentation.finiteInfoIsoOf` and `RationalOrder.finiteInfoIso`. Next come
`DiscreteDcpo.decisionIso`, `DiscreteDcpo.decision_const`, `ObservedDcpo.partition_const`,
`Partial.diamond_kleisli`, `Partial.diamond_eta`, `Partial.union_diamondUp`,
`Partial.diamond_injective`, `Partial.diamond_top_iff_extent`, `NumeralObject.decidable_eq`,
`FinitePower.overt` and `FiniteGraph.isPositiveBasis`. The `FunctionObject` declarations are
`graphIso`, `mem_graph_sup`, `eq_union_delta`, `dcpoIso`, `homEquiv`, `homEquiv_naturality`,
`comp_assoc`, `comp_id`, `id_comp`, `pointsIso`, `usem_extent_admissible`,
`usem_compPt_value`, `mem_comp_iff`, `admissible_compMatrix`, `not_isScott_totality`,
`totality_not_mem_obs` and `chainSup_eq_idPoint`. Then come
`EnumerableSubsets.unionIso` and `EnumerableSubsets.pointsIso`. The audit ends with the
§6.4.1 declarations in `EffectiveDomainTheory.Slice`: `sliceIndexed`, `omegaIndexed`,
`dcpoIndexed`, `observedIndexed`, `idealIndexed`, `admittedIndexed`, `pointsIndexed`,
`observationIndexed`, `liftIndexed`, `liftObsIso_eta`, `liftObsIso_mult`,
`admittedOmegaIso_unit`, `admittedOmegaIso_mult`, `observe_comparison`, `kleisliMap_eta`,
`kleisliMap_comp`, `positiveObsMap_comparison`, `diamond_comparison`, `presCompletionIso`,
`observedCompletionIso`, `isSearchable_observedObj`, `ptMap_observedMap`, `obsMap_observedMap`,
`square_comparison`, `extension_comparison`, `numerals`, `numeralsIso`,
`reindex_succ_numeralsIso`, `reindex_zero_numeralsIso` and `isNNO_reindex`.

## M10 declaration ledger

M10 is complete. It covers every clause of items 6.11–6.30 and the constructions stated in the
text of §6.5 between them.

Formalized:
* the Iteration paragraph after Corollary 4.56, which M6 left to this milestone;
* §6.5 and §6.5.1: Theorem 6.11, Propositions 6.12, 6.14 and 6.15, and Theorem 6.13 with its
  substitution clause;
* §§6.5.2–6.5.4: Lemma 6.16, Proposition 6.17, Definition 6.18, Lemma 6.19, Theorem 6.20 on `E`
  and on `AΣ` with the semantic comparison, and Remark 6.21;
* §6.5.5: Theorem 6.22, Lemma 6.23 and Corollary 6.24;
* §6.5.6: the category `Seq(E)`, its limits and exponentials, the later functor, Proposition 6.25,
  the rule for `fix`, and internal sequences of computational algebras with their shift;
* §6.5.7: Proposition 6.26, Definition 6.27, Theorem 6.28 and Example 6.29;
* §6.5.8: (6.21) and Corollary 6.30.

The exit criterion is met.
* A process which only continues has every running stage `1` and no completed stratum, and its
  finite completion is the undefined partial map (`loop_stage_isIso`, `loop_stratum_isInitial`,
  `loop_finComp`).
* A terminating feedback process has the same extent, output and positive observations in the
  three interpretations. The finite completion of the guarded execution is the trace defined by
  iteration (`finComp_exec`), with extent `extent_traceMap_eq`, output `exec_traceMap` and
  observations `observes_finComp_exec`. The trace is the union of the finite paths
  (`traceMap_extLE_iff`), and iteration is the least solution (`iterate_least`).
* The cartesian trace (6.10) is a trace on `C⊥` (`EffectivelyPointed.trace`). The execution trace
  (6.17) is a trace on `KΣ` for the coproduct (`AlgebraTrace.executionTrace`). They are separate
  declarations on separate categories.

| Part I items | Lean declarations |
| --- | --- |
| Iteration, after Corollary 4.56 | [ChainSuprema](../EffectiveDomainTheory/ChainSuprema.lean): `holds_pairing_chainIdeal` (pairing with `u` is `∃n. u(xₙ)`), **`chainIdeal_admitted`**. [RecursionWitnesses](../EffectiveDomainTheory/RecursionWitnesses.lean): `Relative.modelNumerals_overt` (`N` is overt in `RT(B, A)`). The rest of the paragraph is Proposition 6.17 and Theorems 6.20 and 6.28, below. |
| §6.5, increasing sequences and leastness | [ChainSuprema](../EffectiveDomainTheory/ChainSuprema.lean): `IsIncreasing`, `chainIdeal`, `chainIdeal_admitted`, `IsChainSup`, `dcpoSup`, `algebraSup`, `mem_dcpoSup`, `obs_indexedUnion`. [HomPairing](../EffectiveDomainTheory/HomPairing.lean): `pairFamily`, `homProductIso`. [LeastSolutions](../EffectiveDomainTheory/LeastSolutions.lean): `iterate`, `IsLeastSolution`, `isLeastSolution_of_isChainSup`, `IsLeastSolution.dinatural` (6.11), `IsLeastSolution.diagonal`, `IsLeastSolution.bekic`, `iterate_simulation`. |
| Theorem 6.11, Propositions 6.12 and 6.15 | [EffectiveRecursion](../EffectiveDomainTheory/EffectiveRecursion.lean): `iterates`, `valueAt_iterates`, **`dagger`**, **`dagger_isLeast`**, **`mem_dagger_iff`** (6.9), `dagger_param`, `dagger_mono`, **`dagger_simulation`**. [RecursionWitnesses](../EffectiveDomainTheory/RecursionWitnesses.lean): `iterateEval`, `daggerEval`, `daggerEval_eq_existsOn`, `Relative.dovetail_presents`, `Relative.dovetailIso`, **`Relative.dagger_finite_evidence`** (the realizability clause of Proposition 6.12). |
| Theorem 6.13, Proposition 6.14 | [ConwayOperators](../EffectiveDomainTheory/ConwayOperators.lean): `SymmetricTrace`, `ConwayOperator`, `ConwayOperator.bekic`, `ConwayOperator.trace`, `trace_diag`. [PointedRecursion](../EffectiveDomainTheory/PointedRecursion.lean): `EffectivelyPointed`, **`EffectivelyPointed.conway`**, **`EffectivelyPointed.trace`**, `trace_eq` (6.10), `ObservedDcpo.dagger_dinatural` (6.11), **`dagger_bekic`**. [SliceRecursion](../EffectiveDomainTheory/SliceRecursion.lean): `overt_numerals`, `prodObsIso`, **`observedMap_dagger`**, `pointedFunctor`, **`pointedFunctor_dagger`**, **`pointedFunctor_trace`** (substitution in the ambient topos). |
| §6.5.2, Lemma 6.16 | [FiniteSums](../EffectiveDomainTheory/FiniteSums.lean): `zeroIsInitial`, `IsDisjointUnion`, `IsDisjointUnion.isColimit`, `IsDisjointUnion.of_isPullback`, `sum_isDisjointUnion`, `hasFiniteCoproducts`, `finitaryExtensive`. [AlgebraSums](../EffectiveDomainTheory/AlgebraSums.lean): `OmegaCat.sum`, `exists_restrict`, `Admitted.reflectsSummands`, **`Admitted.sumIso`** (`JΣ(P + Q) ≅ JΣ P + JΣ Q`), `sumIso_natural`, `sumIso_unit`, `sumIso_mult`, `emptyIso`, `sumAlgebra`, **`sumAlgebraIsColimit`**, `emptyAlgebraIsInitial`, `createsBinaryCoproducts`, `createsInitial`. |
| Proposition 6.17 | [AlgebraRecursion](../EffectiveDomainTheory/AlgebraRecursion.lean): `powers`, `lfpArrow_isLeast`, **`lfp`** (an algebra morphism), `lfp_preservesSup`, `lfp_natural`, `dagger`, `dagger_isLeast`, **`PointedAlgebra.conway`**, `PointedAlgebra.trace`, **`comparison_dagger`**. |
| Definition 6.18, Lemma 6.19 | [FiniteReturns](../EffectiveDomainTheory/FiniteReturns.lean): `exitDomain`, `stepDomain`, `exitValue`, `nextState`, `extent_isDisjointUnion`, `returns`, `returnsIn_zero`, `returnsIn_succ`, `returns_unique`, `returnObject`, `exitPoint_isPullback`, `stepPoint_isPullback`, **`mono_lengthSource`**, **`returnDomain_admissible`**, **`returnsIn_length_unique`**, **`mono_source`**, **`source_admissible`**, `returnsIn_parametrized_substitute`. |
| Theorem 6.20 on `E` | [ElgotMonads](../EffectiveDomainTheory/ElgotMonads.lean): `CompleteElgotMonad` (6.13), (6.14), (6.15), (6.16), `CompleteElgotMonad.dinatural`, `ChosenCoproducts`, `IterationOperator`, `IterationOperator.trace_eq`, `kleisliCoproducts`, `CompleteElgotMonad.kleisliTrace`. [ElgotIteration](../EffectiveDomainTheory/ElgotIteration.lean): `iterate`, `iterate_value`, `iterate_fixed` (6.12), `approx_value`, `iterate_eq_union`, `iterate_least`, `iterate_naturality`, `iterate_codiagonal`, `iterate_uniform`, **`completeElgot`**, `iterateFamily_substitute`, `iterateArrow`, `strength_iterate`. |
| Theorem 6.20 on `AΣ`, Remark 6.21 | [AlgebraStrength](../EffectiveDomainTheory/AlgebraStrength.lean): `strength`, `strength_sup_le`, `tensorialStrength`, `cases`. [AlgebraElgot](../EffectiveDomainTheory/AlgebraElgot.lean): `step` (`Φ`), **`iterationMap`**, `iterationMap_isLeast`, `value_iterates`, **`value_iterationMap`**, `iterateWith_substitute`, **`completeElgot`**, `strength_iterateHom`, `continue_solution`, `iterateHom_continue` (Remark 6.21). |
| Theorem 6.20, semantic lifting | [ObservedSums](../EffectiveDomainTheory/ObservedSums.lean): `FullIdeals.sumDcpo`, `sumIsColimit`, `points_isDisjointSum`, `sumPointsIso`. [SemanticIteration](../EffectiveDomainTheory/SemanticIteration.lean): `elgot`, `elgotObs`, `comap_elgot`, `elgot_least`, **`Partial.comparison_elgot`**. |
| Theorem 6.22 | [FinitePaths](../EffectiveDomainTheory/FinitePaths.lean): `exitMap`, `nextMap`, `power`, `power_add_value`, `returnsIn_iff_power`. [ExecutionTrace](../EffectiveDomainTheory/ExecutionTrace.lean): **`executionTrace`**, `executionTrace_of` (6.17), **`traceMap_extLE_iff`** (6.18), `extent_traceMap`, `direct_loop_disjoint`, `loop_length_unique`, **`traceMorphism`**, `traceWith_substitute`. |
| Lemma 6.23 | [ListObjects](../EffectiveDomainTheory/ListObjects.lean): `ListObject.obj`, `recP`, `induction`. [ListOperations](../EffectiveDomainTheory/ListOperations.lean): `append`, `map`, **`cutIso`**. [TraceHistories](../EffectiveDomainTheory/TraceHistories.lean): `Valid`, `historyObject_isPullback`, `traceMap_iff`, **`historyIso`**, `traceMap_eq_of_histories`. [HistoryEquations](../EffectiveDomainTheory/HistoryEquations.lean): `traceMap_natural`, `valid_dinatural`, `traceMap_dinatural`, `traceMap_empty`, `traceMap_superpose`, `traceMap_swap`. [HistoryVanishing](../EffectiveDomainTheory/HistoryVanishing.lean): `Visits`, `valid_cut_iff`, `exists_vanishingIso`, **`traceMap_sum`**. |
| Corollary 6.24 | [FeedbackTransformers](../EffectiveDomainTheory/FeedbackTransformers.lean): `transformer`, `transformer_bind`, `transformer_unit`, `transformer_overtJoin`, `truthSet_traceMap`, **`transformer_traceMap`**, **`observes_traceMap_iff`**, `AlgebraTrace.truthSet_traceHom`. [FeedbackWitnesses](../EffectiveDomainTheory/FeedbackWitnesses.lean): `pathMap`, `FeedbackEvidence`, `stream_presents`, `witnessIso`, **`Relative.feedback_finite_evidence`** (the realizability clause). |
| §6.5.6, `Seq(E)` | [InverseDiagrams](../EffectiveDomainTheory/InverseDiagrams.lean): `NumeralObject.le`, `InverseDiagram`, `Res`, `ofRelation`, `freeAdj`, `preservesLimits_stageAt`. [InverseLimits](../EffectiveDomainTheory/InverseLimits.lean): `constant`, `topIsTerminal`, `fibre`, `hasFiniteLimits`. [InverseExponentials](../EffectiveDomainTheory/InverseExponentials.lean): `families`, `expo_existsUnique`, `expo_res`, `ev`, `curry`, `curry_ev`, `eq_curry`, **`monoidalClosed`**, `sharp_eq_fix`, `fix_equation`, **`fix_rule`**. [LaterFunctor](../EffectiveDomainTheory/LaterFunctor.lean): `later`, `later_zero`, `later_succ`, `next`, `next_succ`, `laterFunctor`, `nextNat`. |
| Proposition 6.25 | [GuardedRecursion](../EffectiveDomainTheory/GuardedRecursion.lean): `solutions`, **`guarded_existsUnique`**, `sharp_zero`, `sharp_succ`, `comp_sharp`. [GuardedConway](../EffectiveDomainTheory/GuardedConway.lean): `GuardedFixedPoints`, `param`, `composition`, `dinatural`, `diagonal`, `bekic`, `uniform`, `GuardedTrace`, `trace`. [LaterProducts](../EffectiveDomainTheory/LaterProducts.lean): **`guardedFixedPoints`**, **`guardedTrace`**, `isIso_laterComparison`. [InverseSlices](../EffectiveDomainTheory/InverseSlices.lean): **`sliceEquivalence`**, `baseChange`, `laterBaseChange`, `next_baseChange`, `baseChange_sharp`. |
| §6.5.6, sequences of algebras | [SliceAlgebras](../EffectiveDomainTheory/SliceAlgebras.lean): `algebraFunctor` (`u*` on `AΣ`), `IsDependentProduct`, `productAlgebra`, `productEval`, **`productHomEquiv`** (`u* ⊣ Π_u` on `AΣ`). [LaterDependentProduct](../EffectiveDomainTheory/LaterDependentProduct.lean): `family`, **`later_isDependentProduct`**. [StagedAlgebras](../EffectiveDomainTheory/StagedAlgebras.lean): **`StagedAlgebra`**, `mono`, `sup`, `ofElements`. [StagedShift](../EffectiveDomainTheory/StagedShift.lean): **`StagedAlgebra.later`**, **`laterZeroIso`** (stage zero is the terminal algebra), **`laterSuccIso`**, `isAlgebraHom_laterMap`, `isAlgebraHom_next`, `StagedAlgebraCat.shift`, `StagedAlgebraCat.pointing`. [StagedProducts](../EffectiveDomainTheory/StagedProducts.lean): `StagedAlgebra.prod`, `restr_prod`, `IsAlgebraHom.lift`, `StagedAlgebra.terminal`. |
| §6.5.7, Proposition 6.26 | [InverseSums](../EffectiveDomainTheory/InverseSums.lean): `dependentSum`, `dependentSumAdj`, `sum`, `sumIsColimit`. [InverseExtents](../EffectiveDomainTheory/InverseExtents.lean): `HasExtent`, `ofExtent`, `HasExtent.existsUnique_iso`, `HasExtent.later`. [InverseBranches](../EffectiveDomainTheory/InverseBranches.lean): `branchSum`, `branchSum_cases`, `HasExtent.branchSum`. [RunningProcesses](../EffectiveDomainTheory/RunningProcesses.lean): `stepFunctor` (`Ψ_f`), `running`, `Run`, **`runFixed`**, **`existsUnique_fixed_iso`**. [RunningStages](../EffectiveDomainTheory/RunningStages.lean): `runZero_isPullback`, `runSuccIso`, `run_res_return`, `run_res_continue`. [RunningNormalForm](../EffectiveDomainTheory/RunningNormalForm.lean): `survive` (`H_n`), **`normalForm`** (6.19), `normalForm_stage`, `finishedMap_natural`, `surviveMap_natural`. [RunningSubstitution](../EffectiveDomainTheory/RunningSubstitution.lean): `runBaseChange`, `stepBaseChange`, `runFixed_natural`, `runParameter`. |
| Definition 6.27 | [FiniteCompletion](../EffectiveDomainTheory/FiniteCompletion.lean): `RunningFamily`, `pairwise_disjoint_iff`, `mono_domain`, `domain_admissible`, **`finComp`**, `finComp_isPullback`, `extent_finComp`, `observes_finComp`, **`finComp_baseChange`**, `runFamily`. |
| Theorem 6.28 | [CompletedStrata](../EffectiveDomainTheory/CompletedStrata.lean): `completedBy`, `IsNormalForm`, `run_isNormalForm`. [GuardedExecution](../EffectiveDomainTheory/GuardedExecution.lean): `guardedExec`, `execFamily`, `execFamily_strata`, `guardedExec_isNormalForm`, **`finComp_run`**, `extent_iterate_eq`, `source_iterate`, **`finComp_exec`** (6.20), `extent_traceMap_eq`, `exec_traceMap`, `observes_finComp_run`, **`transformer_finComp_exec`**, `observes_finComp_exec`, **`AlgebraTrace.finComp_iterateHom`**, **`AlgebraTrace.finComp_traceHom`**. [GuardedSubstitution](../EffectiveDomainTheory/GuardedSubstitution.lean): `finComp_run_parameter`, `guardedParameter`, **`finComp_exec_parameter`**, `traceFamily_substitute`. |
| Example 6.29 | [RunningExamples](../EffectiveDomainTheory/RunningExamples.lean): `loop`, `loop_stage_isIso`, `loop_stratum_isInitial`, **`loop_finComp`**, `countdown`, `countdown_returnsIn_iff`, `countdown_length_isIso`, **`countdown_iterate`**, `countdown_completedPoint_stage`, `countdown_finComp`. |
| (6.21), Corollary 6.30 | [InteractionComposition](../EffectiveDomainTheory/InteractionComposition.lean): `tr`, `link`, `link_assoc`, `link_tens`. [InteractionFeedback](../EffectiveDomainTheory/InteractionFeedback.lean): `coev`, `ev`, `link_coev_ev`, `link_ev_coev`, `loop_eq_canonical`, `loop_positive`. [InteractionCategory](../EffectiveDomainTheory/InteractionCategory.lean): `Interaction`, `symmetric`, `exactPairing`, **`rigid`**, `trace_eq_canonical`, **`embeddingFullyFaithful`**, `embeddingBraided`, **`embedding_trace`**. [AlgebraInteraction](../EffectiveDomainTheory/AlgebraInteraction.lean): **`homEquiv`** (6.21), `comp_eq_trace`, **`compactClosed`**, `dual_pair`, `embedding`, **`embedding_executionTrace`**. |

These are the representation choices.

* Overtness of `N`, dominance of `Σ` and `⊥ ∈ Σ` are explicit hypotheses where they are used, as in
  M9. `RecursionWitnesses` and `FeedbackWitnesses` work in `RT(B, A)`, where M7 supplies them.
* Finite coproducts are not assumed. `FiniteSums` constructs `0` and `X + Y` from the truth values
  and powers of `E` and proves that `E` is extensive. Later modules take `[HasFiniteCoproducts C]`,
  which `FiniteSums.hasFiniteCoproducts` discharges.
* Recursion over `N` (the iterates of §6.5, the exact returns `R_n`, the running stages `G_n`) is
  internal recursion in a function or power object. It is not an external sequence of objects.
  Statements "uniform in `n`" hold at a generalized numeral.
* Conway operators, symmetric traces, complete Elgot monads and the Int construction are external
  categorical definitions. Their equations are derived in the manuscript's order: dinaturality and
  the Bekić identity from leastness, the trace (6.10) from a Conway operator, the coproduct trace
  from the dual correspondence, and compact closure from the trace equations.
* Lemma 6.23 is proved on finite lists of interface states. The list object is constructed from `N`.
  Vanishing at `U + V` cuts a list at its visits to `U` and is inverse to concatenation
  (`cutIso`).
* An inverse diagram over `X` is one object over `N × X` with one restriction arrow on
  `{(a, m) | m ≤ stage a}`. `Seq(E)` is the case `X = 1`, and the diagrams over `X` are its slice
  over the constant diagram `ΔX` (`sliceEquivalence`). Guarded fixed points are coded by their
  finite prefixes, as in the proof of Proposition 6.25, and no external limit is used.
* A running family is given by its dependent sum `Σ_n C_n` with index, domain and value. Pairwise
  disjointness says that the domain determines the index. This is equivalent to disjointness of
  `C_n` and `C_m` for `n < m` (`pairwise_disjoint_iff`).
* An internal sequence of computational algebras is an algebra of the doctrine `JΣ` of the slice
  `E/(N × X)`, carried by the stages of an inverse diagram, whose restrictions are morphisms of
  algebras at every stage of definition. The shift is the dependent product along the successor.
  As the manuscript requires, this uses the doctrine constructed in `E` and its slices, and no
  ideal doctrine is constructed in the temporal category. The modules take
  `[∀ S, MonoidalClosed (Over S)]` as a hypothesis, as in M9.

Nothing in 6.11–6.30 remains open. The last clause of Example 6.3 is proved in M11.

The axiom audit was run on every constant of the 56 M10 modules (3672 constants). Each depends
only on `propext`, `Classical.choice` and `Quot.sound`. The same audit of the whole library
(240 modules with the root, 16011 constants) gives the same three axioms.

## M11 declaration ledger

M11 is complete. It covers every clause of items 6.31–6.41 and the constructions stated in the text
of §§6.6–6.8 between them, in the effective topos and in `RT(K₁^Z, K₁^Z)` for every `Z ⊆ ℕ`.

The development has three layers.
1. Theorem 6.31, Lemmas 6.34 and 6.36 and Proposition 6.41 are proved in every topos of the
   development with numerals.
2. The other items are proved from `ModelPrinciples ρ σ 𝒩`. This structure states, internally and in
   every parameter context, that `Σ` is the Rosolini dominance, that `N` is overt, and the three
   principles that §6.6.2 isolates: Countable Choice, Markov's principle and the Enumeration axiom.
3. `NativeComparison.modelPrinciples` and `Oracle.modelPrinciples Z` prove that structure in the
   models. No model assumption is left.

Bauer's theorems are cited in the manuscript. Here they are proved, from the same principles.

The exit criterion is met.
* Theorem 6.32 is `SyntheticModel`, proved from the principles (`ModelPrinciples.syntheticModel`) and
  instantiated as `NativeComparison.syntheticModel` and `Oracle.syntheticModel Z`.
* `O_F ≅ Σ^P` is an isomorphism of objects, given by restriction
  (`ModelPrinciples.computationObsIso`). Every family `P × Γ → Σ` comes from a unique family of
  observations over `Γ` (`ModelPrinciples.exists_unique_observation`).
* No numbering of `P` occurs. The only numberings are those of the finite data `G` and `Fin(N)`, and
  the enumeration `N ↠ Σᴺ` of the Enumeration axiom.
* The three principles hold in each oracle topos, uniformly in the parameter context and for every
  `Z` (`Oracle.modelPrinciples`).

| Part I items | Lean declarations |
| --- | --- |
| §6.6.1, Theorem 6.31 | [LawvereFixedPoints](../EffectiveDomainTheory/LawvereFixedPoints.lean): `FixedPoints.solutions` (`Fix(D)`), `FixedPoints.proj` (`p_D`), `FixedPoints.HasFixedPoints`, `FixedPoints.hasFixedPoints_iff`, `FixedPoints.operatorEquiv` (operators are sections of `p_D`), `FixedPoints.IsLeastOperator`, `FixedPoints.diagonal`, **`FixedPoints.lawvere`**, `epi_iff_isRegularEpi`. |
| §6.6.2, the model principles | [ModelPrinciples](../EffectiveDomainTheory/ModelPrinciples.lean): `CountableChoice`, `MarkovPrinciple`, `EnumerationAxiom`, `IsRosolini`, `ModelPrinciples`, `ModelPrinciples.stable`, `ModelPrinciples.exists_decidable_family`, `ModelPrinciples.exists_universal`, `ModelPrinciples.degenerate_of_complements`. [NumeralSearch](../EffectiveDomainTheory/NumeralSearch.lean): `Truth.cond`, `NumeralObject.recP`, `NumeralObject.trichotomy`, `NumeralObject.least`, `NumeralObject.walk_surjective`. |
| §6.6.2, countable objects and Bauer's domains | [CountableObjects](../EffectiveDomainTheory/CountableObjects.lean): `NumeralObject.Enumerates`, `NumeralObject.IsCountableFamily`, `NumeralObject.IsCountable`, `NumeralObject.exists_section`. [OmegaCpos](../EffectiveDomainTheory/OmegaCpos.lean): `NumeralObject.IsOmegaCpo`, `NumeralObject.IsCountableBase`, `NumeralObject.IsCountablyGenerated`, `NumeralObject.IsDomain`, `NumeralObject.exists_run`. |
| §6.6.2, the principles in `RT(B, A)` | [RelativePrinciples](../EffectiveDomainTheory/RelativePrinciples.lean): `Relative.isRosolini`, **`Relative.countableChoice`**, **`Relative.markovPrinciple`**, `Relative.modelPrinciples` (these hold for every relative PCA; only the Enumeration axiom is an assumption), `Relative.bot_mem_sigma`, `Relative.two_overt`. |
| §6.6.2, the Enumeration axiom, Eff | [RelativeEnumeration](../EffectiveDomainTheory/RelativeEnumeration.lean): `Relative.IsNumerical`, `Relative.IsNumerical.indexed` (`e ↦ W_e`), `Relative.IsNumerical.isRegularEpi_indexed`, **`Relative.IsNumerical.enumerationAxiom`**, `NativeComparison.isNumerical_native`, **`NativeComparison.modelPrinciples`**. |
| §6.6.2 and C.1, `K₁^Z` | [OracleAlgebra](../EffectiveDomainTheory/OracleAlgebra.lean): `Oracle.Eval` (`φ_e^Z(n) = m`), `Oracle.eval_iff_halts`, **`Oracle.exists_universal`** (one program, for every oracle), `Oracle.PartrecIn`, **`Oracle.partrecIn_iff`** (the represented functions are the partial `Z`-recursive ones), **`Oracle.algebra`**. [OracleEnumeration](../EffectiveDomainTheory/OracleEnumeration.lean): `Oracle.watch`, `Oracle.exists_watch_iff`, `Oracle.isNumerical`, **`Oracle.modelPrinciples`**. |
| Theorem 6.32, fixed points | [SyntheticFixedPoints](../EffectiveDomainTheory/SyntheticFixedPoints.lean): `ModelPrinciples.exists_sequence_enumeration`, **`ModelPrinciples.hasFixedPoints`**, **`ModelPrinciples.relational_hasFixedPoints`**. |
| Theorem 6.32, continuity | [SyntheticContinuity](../EffectiveDomainTheory/SyntheticContinuity.lean): `ModelPrinciples.sigma_upper`, `ModelPrinciples.sigma_inductive`, `ModelPrinciples.admissible_basic_le`, **`ModelPrinciples.monotone`**, **`ModelPrinciples.preserves_sup`**. |
| Lemma 6.33 | [CountableIdeals](../EffectiveDomainTheory/CountableIdeals.lean): `NumeralObject.countableIdeals` (`ω Idl(B)`), `NumeralObject.factors_countableIdeals`, **`ModelPrinciples.locus_eq_countableIdeals`**, `ModelPrinciples.pull_locus_eq` (stability under parameters), `ModelPrinciples.countableIso`. |
| Lemma 6.34 | [CountableIdeals](../EffectiveDomainTheory/CountableIdeals.lean): `NumeralObject.IsCofinalSearch`, **`NumeralObject.exists_isCofinalSearch`**, `NumeralObject.IsCofinalSearch.isIncreasing`, `NumeralObject.IsCofinalSearch.mem`, `NumeralObject.IsCofinalSearch.emitted_le`, **`NumeralObject.IsCofinalSearch.mem_iff`** (`I = ⋃ₙ ↓bₙ`), `NumeralObject.IsCofinalSearch.unique`, `NumeralObject.IsCofinalSearch.chainFamily_eq` (independence of the choices), `NumeralObject.whiskerLeft_cofinalChain` (uniformity), `NumeralObject.exists_cofinalChain`. |
| Proposition 6.35 | [FiniteEnumerations](../EffectiveDomainTheory/FiniteEnumerations.lean): `FiniteGraph.enumerate` (`N ↠ G`), `EnumerableSubsets.enumerate` (`N ↠ Fin(N)`). [IdealDomains](../EffectiveDomainTheory/IdealDomains.lean): `ModelPrinciples.isDomain_admitted`, `ModelPrinciples.isDomain_countableCompletion`, `NumeralObject.IsDomain.of_iso`. [ComputationDomains](../EffectiveDomainTheory/ComputationDomains.lean): `FunctionObject.computationIso` (`P ≅ JΣ G`), `FunctionObject.partialFunctionsIso` (`P ≅ (LΣ N)ᴺ`, as orders), **`ModelPrinciples.computationCountableIso`** (`P ≅ ω Idl(G)`), **`ModelPrinciples.isDomain_computation`**, `ModelPrinciples.isDomain_partialFunctions`, `ModelPrinciples.subsetsCountableIso`, **`ModelPrinciples.isDomain_subsets`**, `EnumerableSubsets.sigmaSubsetsIso` (`W ≅ Σᴺ`), `ModelPrinciples.sigmaCountableIso`, **`ModelPrinciples.isDomain_sigma`**. |
| §6.7.1, halting as observation | [IntrinsicHalting](../EffectiveDomainTheory/IntrinsicHalting.lean): `Partial.definedness` (`def`), `Partial.haltingOf` (`H_(X,Y)`), `Partial.haltingOf_eq_observe`, `FunctionObject.halting` (`H`), `FunctionObject.haltingOf_ev` and `FunctionObject.halting_partialFunctions` (the two descriptions agree). |
| Lemma 6.36 | [LawvereFixedPoints](../EffectiveDomainTheory/LawvereFixedPoints.lean): `FixedPoints.decision_eq`, **`FixedPoints.decision_constant`**. |
| Theorem 6.37 | [IntrinsicHalting](../EffectiveDomainTheory/IntrinsicHalting.lean): `Truth.IsComplementary`, **`ModelPrinciples.decision_computation`**, **`ModelPrinciples.decision_subsets`**, `ModelPrinciples.isIso_constants`, **`ModelPrinciples.halting_no_classifier`**, **`ModelPrinciples.halting_no_complement`**, `ModelPrinciples.halting_neg_not_admissible`, `ModelPrinciples.defined_no_classifier`, `ModelPrinciples.defined_no_complement`, `ModelPrinciples.defined_neg_not_admissible`. |
| Theorem 6.38 | [IntrinsicInformation](../EffectiveDomainTheory/IntrinsicInformation.lean): `NumeralObject.IsFiniteData`, `ModelPrinciples.exists_basic_chain`, `ModelPrinciples.factors_iff_principal`, `ModelPrinciples.inverseTrace`, `ModelPrinciples.mem_inverseTrace_basic` (the trace `u(↓g)`), `ModelPrinciples.exists_unique_observation`, **`ModelPrinciples.computationObsIso`**, `ModelPrinciples.mem_computationObsIso_inv` (`U_u`), **`ModelPrinciples.subsetsObsIso`**, `ModelPrinciples.mem_subsetsObsIso_inv`. |
| Corollary 6.39 | [AutomaticExtension](../EffectiveDomainTheory/AutomaticExtension.lean): `ModelPrinciples.exists_unique_extension`, `ModelPrinciples.extension_comp`, `ModelPrinciples.extension_id`, `ModelPrinciples.transpose`, `ModelPrinciples.extensionIso` (`[D, D'] ≅ P'^P`), `ModelPrinciples.extendFamily`, `ModelPrinciples.comp_extendFamily` (substitution), `ModelPrinciples.extendFamily_comp`, **`ModelPrinciples.automatic_extension`**, `ModelPrinciples.automatic_extension_subsets`, `ModelPrinciples.automatic_extension_computation_subsets`, `ModelPrinciples.automatic_extension_subsets_computation`. |
| Corollary 6.40, Example 6.3 (last clause) | [IntrinsicInformation](../EffectiveDomainTheory/IntrinsicInformation.lean): **`ModelPrinciples.totality_not_admissible`**, **`ModelPrinciples.undefined_not_admissible`**. |
| §6.8, Proposition 6.41 | [LawvereFixedPoints](../EffectiveDomainTheory/LawvereFixedPoints.lean): `Relational.IsTotal`, `Relational.isTotal_iff_epi`, `Relational.fixedPoints` (`Fix(R)`), `Relational.isPullback`, `Relational.hasFixedPoints_iff`, `Relational.graphImage`, **`Relational.transport`**, `Relational.transport_endo`. |
| All of the above in the models | [IntrinsicModels](../EffectiveDomainTheory/IntrinsicModels.lean): `SyntheticModel`, `IntrinsicTheory` (one field for each clause), **`NativeComparison.syntheticModel`**, **`NativeComparison.intrinsicTheory`**, `NativeComparison.halting_undecidable`, **`Oracle.syntheticModel`**, **`Oracle.intrinsicTheory`**, `Oracle.halting_undecidable`, `Relative.not_degenerate_unit`. |

These are the representation choices.

* A statement "there is no such arrow" is internal. It says that a context in which the arrow exists
  is degenerate. The global context of a realizability topos is not degenerate
  (`Relative.not_degenerate_unit`), which gives the external forms.
* "Locally" is existence after a regular epimorphism. No section of an enumeration, no member of an
  ideal and no stream is chosen globally.
* Least-index search uses unique choice, as the proof of Lemma 6.34 says. Countable Choice is used
  only through `ModelPrinciples`.
* Countable Choice, Markov's principle and the Rosolini description of `Σ` are proved in every
  `RT(B, A)`. The Enumeration axiom is proved for numerical algebras (`Relative.IsNumerical`):
  programs are numbers, numerals can be read and written by permitted programs, and halting is
  semidecidable. `K₁` and all `K₁^Z` are numerical. As §6.8 says, nothing is claimed for an
  arbitrary relative PCA.
* `K₁^Z` is constructed from its own instruction set and stack machine. No computability library is
  used. For `Z = ∅` it is not compared with upstream's `K₁`; Eff is the native model.
* `IntrinsicTheory` takes any family of partial-map classifiers `L`. The instances use the one
  constructed in `PartialMapClassifier`.

Nothing in 6.31–6.41 remains open.

The axiom audit was run on every constant of the whole library (260 modules with the root, 17451
constants). Each depends only on `propext`, `Classical.choice` and `Quot.sound`. No M11 module uses
Mathlib's computability library.

## M12 declaration ledger

M12 is complete. It covers every clause of items 7.1–7.16 and of the text of §§7.1–7.3 between them,
with Theorem C, the pair `K₂rec ⊆ K₂` of C.2.1 and Propositions C.3.1 and C.3.2. It also closes the
last clause of Proposition 5.24 and the explicit PER of Theorem 5.8.

Theorem C collects the fibration of Proposition 7.2, Theorems 7.6–7.9, Propositions 7.13 and 7.14
and Theorem 7.15. Its clause on point-level equality is `Relative.denotation_iff_semantic`, with the equivalence
`Relative.denotationEquivalence`, and its clause
on a change of approximation presentation is `Relative.changeFibres`.

The exit criterion is met.
* The comparison of Theorem C is compatible with reindexing (`Relative.nameCover_cartesian`,
  `Adequate.reindex`, `Relative.exists_substituted_code`) and with refinement
  (`Relative.coding_independent`, `PresOver.exists_refined_implementation`,
  `exists_refined_code`).
* An implementation square preserves the domain and the value. `adequate_iff` states the two
  conditions separately, and every square for a partial operation is an equality in `ParΣ`.
* Unrestricted fixed-point transport fails over the one-element algebra
  (`Relative.unrestricted_transport_fails`).
* The exact two-sided equation is `Compilers.app_recAt`. Under the weaker convention only the
  implication `WeakRelativePCA.le_app_recAt` is stated.

| Part I items | Lean declarations |
| --- | --- |
| §7.1, Definition 7.1 | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): `PresOver`, `Pres` (`Pres(E)`), `PresOver.Hom`, `PresOver.proj`. |
| Proposition 7.2 | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): `PresOver.pull`, `PresOver.pullHom`, `PresOver.pullHom_isPullback`, `PresOver.isStronglyCartesian_iff` (the cartesian arrows are the pullback squares), **`PresOver.isFibered`**. |
| Lemma 7.3 | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): **`PresOver.exists_implementation`**, **`PresOver.same_denotation_iff`**. |
| §7.1.1, change of presentation | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): `PresAt` (the fibre over `X`), `PresAt.isEquivalence_fiber`, `PresAt.refinement` (`C ×_X D`), `PresAt.refinementIsLimit`, `PresAt.exists_projective_refinement`. |
| Proposition 7.4 | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): **`descends_iff`**, `descends_unique`, **`descent_eq_iff`**, `implementationEquiv`. |
| §7.1.1, contextual codes | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): `ContextualName`, `ContextualName.name_denotes`, `ContextualName.reindex`, `ContextualName.exists_of_projective`, `ContextualName.exists_after_cover`, `ContextualName.agree`. |
| §7.1.2, diagram (7.1) | [PresentationFibration](../EffectiveDomainTheory/PresentationFibration.lean): `PresOver.presOverSquare`, `PresOver.homEquiv`, `PresOver.lift`, `PresOver.liftUnique`, `PresOver.pullPull_assoc` (coherence). |
| Definition 7.5, diagram (7.2) | [PresentationEnhancement](../EffectiveDomainTheory/PresentationEnhancement.lean): `ComputationalSignature`, `SemanticModel`, `ImplementedPresentation`. [RelativeEnhancement](../EffectiveDomainTheory/RelativeEnhancement.lean): `Relative.exists_implementedPresentation`, `ImplementedPresentation.total_agree`, `ImplementedPresentation.partial_agree`. |
| Theorem 7.6 | [PresentationEnhancement](../EffectiveDomainTheory/PresentationEnhancement.lean): `PresOver.Proj`, `PresOver.denRel_iff_kernel`, **`PresOver.isEquivalence_denFunctor`**, `PresOver.exists_common_refinement`, `PresOver.exists_refined_implementation`. [RelativeEnhancement](../EffectiveDomainTheory/RelativeEnhancement.lean): `SearchablePresentation.searchPoints_faithful`, `Relative.enoughRegularProjectives`, `Relative.regularProjective_ctx`, `Relative.regularProjective_semidecidable`, `Relative.exists_adequate`, **`Relative.denotationEquivalence`**. |
| Theorem 7.7 | [PresentationEnhancement](../EffectiveDomainTheory/PresentationEnhancement.lean): **`PresOver.isEquivalence_semFunctor`**, `PresOver.denRel_iff_semRel`. [RelativeEnhancement](../EffectiveDomainTheory/RelativeEnhancement.lean): **`Relative.semanticEquivalence`**, `Relative.denotation_iff_semantic`. |
| §7.1.3, equation (7.3) | [RelativeEnhancement](../EffectiveDomainTheory/RelativeEnhancement.lean): `Relative.exists_total_implementation`, **`Relative.exists_dagger_implementation`**. |
| §7.1.4, square (7.4) | [PresentationEnhancement](../EffectiveDomainTheory/PresentationEnhancement.lean): `Adequate`, `domainOf`, **`adequate_iff`** (definedness and values separately), `Adequate.unique`, `Adequate.compiler`, `Adequate.comp`. |
| §7.1.5 | [PresentationEnhancement](../EffectiveDomainTheory/PresentationEnhancement.lean): `contextPull`, `contextCover_isPullback`, **`Adequate.reindex`**, `contextIso`, `adequate_coherence`, `exists_common_context_refinement`, `semantic_eq_iff_obligations`, `code_obligations`. |
| §7.2.1, the canonical cover | [RelativeIdealNames](../EffectiveDomainTheory/RelativeIdealNames.lean): `Relative.ValidName`, `Relative.IdealName`, `Relative.idealPER` (equality of hit supports), `Relative.idealPoint`, **`Relative.exists_idealName`**, **`Relative.idealPoint_regularEpi`**, `Relative.idealPoint_eq_iff`, **`Relative.idealNamesIso`**. |
| Theorem 7.8(1) | [RelativeCoding](../EffectiveDomainTheory/RelativeCoding.lean): `Relative.canonicalCover`, `Relative.canonicalCover_projective`, `Relative.canonicalCover_per`, `Relative.nameCover`, `Relative.nameCover_cartesian`, **`Relative.exists_canonical_code`**. |
| Theorem 7.8(2) | [ComputationalOperations](../EffectiveDomainTheory/ComputationalOperations.lean): `Operations.composition`, `Operations.specialization`, `Operations.constantMap`, `Operations.kleisliComposition`, `Operations.daggerMap`, `Operations.test`, `IdealDoctrine.discreteAlgebra`, `compSignature`, `compModel`. [RelativeCoding](../EffectiveDomainTheory/RelativeCoding.lean): **`Relative.coding`**, `Relative.coding_names_dom`, `Relative.coding_cover_dom`, `Relative.coding_partitioned`, `Relative.coding_projective`. |
| Theorem 7.8(3) and stability | [RelativeCoding](../EffectiveDomainTheory/RelativeCoding.lean): **`Relative.canonicalEquivalence`**, `Relative.canonicalEquivalence_eq_iff`, **`Relative.coding_independent`**, `Relative.exists_parametrized_code`, `Relative.exists_substituted_code`. |
| Proposition 5.24, last clause | [RelativeCoding](../EffectiveDomainTheory/RelativeCoding.lean): `PresOver.transport`, **`SearchablePresentation.presentationFibres`**, `Relative.changeIso`, **`Relative.changeFibres`**, `Relative.exists_change_refinement`. |
| §7.2.2, evaluation and specialization | [ImplementedOperations](../EffectiveDomainTheory/ImplementedOperations.lean): **`CompModel.runAt_adequate`**, `CompModel.runAt_value`, **`CompModel.evalAt_specAt`**, `CompModel.runAt_specAt`, `CompModel.evalAt_constAt_name`, `CompModel.evalAt_compAt`, `CompModel.runAt_kcompAt`, `CompModel.evalAt_lfpAt`, `CompModel.lfpAt_least`, `CompModel.evalAt_daggerAt`, `CompModel.observe_value`. [ComputationalOperations](../EffectiveDomainTheory/ComputationalOperations.lean): `Operations.evaluator_value`, `Operations.specialization_code`, `Operations.constant_code`. |
| Theorem 7.9, the two squares | [PresentedIteration](../EffectiveDomainTheory/PresentedIteration.lean): **`AlgebraIteration.exists_iterCode`**, `AlgebraIteration.iterCode_evaluation`, `AlgebraIteration.iterCode_extent`, `AlgebraIteration.iterCode_returns`, `AlgebraIteration.denotes_iterateWith_substitute`, **`AlgebraTrace.exists_feedbackCode`**, `AlgebraTrace.feedbackCode_evaluation`, `AlgebraTrace.feedbackCode_extent`, `AlgebraTrace.denotes_traceWith_substitute`, `code_agree_on_refinement`, `exists_refined_code`. [RelativeCoding](../EffectiveDomainTheory/RelativeCoding.lean): `Relative.exists_iterCode`, `Relative.exists_feedbackCode`. |
| Theorem 7.9, finite wrappers | [PresentedIteration](../EffectiveDomainTheory/PresentedIteration.lean): **`FiniteReturns.iterateFamily_adequate`**, `FiniteReturns.pathMap_adequate`, `FiniteReturns.traceMap_adequate`, `AlgebraIteration.iterCode_wrapper`, `PresentedComputation.Implemented.finComp_iterate`, `PresentedComputation.Implemented.finComp_trace`. [PresentedComputations](../EffectiveDomainTheory/PresentedComputations.lean): `PresentedComputation.Implemented.returnsIn_iterate`. |
| Theorem 7.9, the quotient | [PresentedComputations](../EffectiveDomainTheory/PresentedComputations.lean): `PresentedSort.sum`, `PresentedComputation.Presented`, **`PresentedComputation.isEquivalence_interpretation`**, `PresentedComputation.interpretation_preservesIteration`, **`PresentedComputation.interpretation_tr`**, **`PresentedComputation.isEquivalence_interactionFunctor`**. [InteractionTransport](../EffectiveDomainTheory/InteractionTransport.lean): `SumComparison.map_tr`, `Interaction.mapFunctor`, `Interaction.mapFunctor_dual`, `Interaction.mapFunctor_isEquivalence`. [RelativeCoding](../EffectiveDomainTheory/RelativeCoding.lean): **`Relative.presentedEquivalence`**, `Relative.presentedEquivalence_tr`, **`Relative.interactionEquivalence`**. |
| §7.2.4, Proposition 7.10 | [ExtensionalDecisions](../EffectiveDomainTheory/ExtensionalDecisions.lean): **`Descent.existsUnique_descent`**, `Descent.descentEquiv`, `Descent.descend_reindex`, **`Descent.descentIsLimit`** (`V^P` as an equalizer), `Descent.decidablePredicateEquiv`, `Descent.positivePredicateEquiv`, `IndexTheory` (index forms of Rice and halting), `ModelPrinciples.indexObservationEquiv`, `ModelPrinciples.factors_iff_finite_index`, `NativeComparison.indexTheory`, `Oracle.indexTheory`. |
| §7.2.5 | [ExtensionalDecisions](../EffectiveDomainTheory/ExtensionalDecisions.lean): `Relational.nameRelation_isTotal`, **`Relational.graphImage_functional_iff`**. |
| Proposition 7.11 | [TransportFailure](../EffectiveDomainTheory/TransportFailure.lean): `PartialNumerical.opposite`, `PartialNumerical.degenerate_of_opposite_fixed`, `PartialNumerical.partialNumericalIso`, `Relative.OneElement.isDecidable`, **`Relative.OneElement.setEquivalence`**, **`Relative.OneElement.no_transport`**, `Relative.OneElement.exists_realizer_eq_denotation_ne`, `Relative.OneElement.exists_not_functional`, **`Relative.unrestricted_transport_fails`**. |
| §7.3.1, Lemma 7.12 | [RelativeCompilers](../EffectiveDomainTheory/RelativeCompilers.lean): `Compilers.compiler`, `Compilers.appList_compiler`, `Compilers.compiler_mem`, **`Compilers.delayed_abstraction`**. |
| Proposition 7.13 | [RelativeCompilers](../EffectiveDomainTheory/RelativeCompilers.lean): `Compilers.app_constAt`, `Compilers.app_compAt`, `Compilers.app_specAt`, **`Compilers.uniform_compilers`**, `Relative.ImplementedMap`, `Relative.ImplementedMap.nonempty_implementedMap`, `Relative.ImplementedMap.comp`, `Relative.ImplementedMap.denotes_eq_iff`, `Relative.ImplementedMap.exists_kernel_witness`. |
| §7.3.2, finite recursion in `B` | [TrackedPrograms](../EffectiveDomainTheory/TrackedPrograms.lean): `Programs.Tracked`, `Programs.Realized.fix`, `Programs.Tracked.natRec`, `Programs.Tracked.listRec`, `Programs.homOfTracked`, `Programs.tracked_of_hom`. |
| Proposition 7.14, raw trees | [FiniteTrees](../EffectiveDomainTheory/FiniteTrees.lean): `RawTree`, `Programs.treeAssembly`, `Programs.tracked_var`, `Programs.tracked_lit`, `Programs.tracked_node`, **`Programs.Tracked.fold`**, `Programs.exists_treeCode`, **`Programs.tracked_shift`**, **`Programs.tracked_subst`**, `RawTree.subst_identity`, `RawTree.subst_subst`, `RawTree.composite_assoc`. |
| Proposition 7.14, typed trees | [TypedTrees](../EffectiveDomainTheory/TypedTrees.lean): `TreeSignature`, `Deriv`, `HasSort`, `TreeModel.eval`, **`Programs.exists_evalCode`**, `raw_subst`, **`TreeModel.eval_subst`**, `TreeModel.eval_weaken`. |
| Proposition 7.14, quotation | [TypedTrees](../EffectiveDomainTheory/TypedTrees.lean): `dataSignature`, `quote`, **`Programs.quote_tracked`**, `sub_quote`, **`eval_quote`**, `Programs.dataModel_tracked`, `Programs.exists_unquote`. |
| Proposition 7.14, interpretation | [TreeInterpretation](../EffectiveDomainTheory/TreeInterpretation.lean): `Relative.SemanticSignature`, `Relative.nonempty_implementation`, `Relative.nonempty_comparison`, **`Relative.interpretation`**, `Relative.interpretation_unique`, `Relative.interpretation_var`, `Relative.interpretation_lit`, `Relative.interpretation_node`, **`Relative.interpretation_subst`**, `Relative.interpretation_weaken`, `Relative.wellTyped`, `Relative.factors_wellTyped_iff`, `Relative.wellTypedIso`, `Relative.wellTypedInterpretation`, **`Relative.fragment`**, `Relative.fragment_implementation`, `Relative.fragment_interpretation_node`, `Relative.fragment_interpretation_lit`. |
| §7.3.3, Theorem 7.15 | [RelativeCompilers](../EffectiveDomainTheory/RelativeCompilers.lean): `Compilers.recAt`, **`Compilers.app_recAt`** (the exact equation), `Compilers.app_recCode`, `Compilers.recCode_mem`, `Compilers.recAt_mem`, `Compilers.app_recParamAt`, **`Compilers.delayed_recursion`**. |
| §7.3.3, the weaker convention | [RelativeCompilers](../EffectiveDomainTheory/RelativeCompilers.lean): `WeakRelativePCA`, `Compilers.weak`, `WeakRelativePCA.evaluate_le_app_abstract`, **`WeakRelativePCA.le_app_recAt`** (the implication only), `WeakRelativePCA.recCode_mem`. |
| Remark 7.16 | [RelativeCompilers](../EffectiveDomainTheory/RelativeCompilers.lean): `Compilers.exists_not_mem_app_recAt`, `Compilers.recAt_succ_ne_numeral`. |
| §C.2.1 | [FunctionAlgebra](../EffectiveDomainTheory/FunctionAlgebra.lean): `FunctionAlgebra.app`, `FunctionAlgebra.Closure.approx`, **`FunctionAlgebra.app_sValue`**, **`FunctionAlgebra.algebra`** (`K₂`), `FunctionAlgebra.Rec.app`, **`FunctionAlgebra.kleeneVesley`** (`K₂rec ⊆ K₂`), `FunctionAlgebra.kleeneVesley_proper`. [FunctionRealizability](../EffectiveDomainTheory/FunctionRealizability.lean): `FunctionAlgebra.kleeneVesley_globalElements`, `FunctionAlgebra.absolute_globalElements`. Proposition C.2.1 is proved in one direction: the support of a `Σ`-predicate on the Baire assembly is open, for either tracker class (`FunctionAlgebra.semidecidable_open`). The converse, and effective openness for `K₂rec ⊆ K₂`, are not formalized. |
| Proposition C.3.1 | [FunctionRealizability](../EffectiveDomainTheory/FunctionRealizability.lean): `Relative.support`, `FunctionAlgebra.semidecidable_open`, `FunctionAlgebra.waitCode`, `FunctionAlgebra.app_waitCode_dom`, **`FunctionAlgebra.raw_application_not_classified`**, `FunctionAlgebra.absolute_not_classified`, `FunctionAlgebra.kleeneVesley_not_classified`. |
| Proposition C.3.2 | [GraphModel](../EffectiveDomainTheory/GraphModel.lean): `GraphModel.algebra`, **`GraphModel.algebra_total`**, `GraphModel.app_empty`, `GraphModel.no_divergence`, `GraphModel.exists_partial`, **`GraphModel.raw_application_total`**, `GraphModel.defined_ne_undefined`. |

These are the representation choices.

* Names of denotations are never chosen. Implementations exist because the name objects are
  projective, and the structure `Relative.coding` is one choice, compared with every other on common
  projective refinements.
* `PresOver.Proj`, the presentations with projective names, is not claimed to be a fibration. The
  fibration is `PresOver`.
* Theorems 7.6 and 7.9 identify implementations by equality of denotation. Theorem 7.7 keeps the
  semantic arrow, since `PtΣ` is faithful only on the searchable fragment.
* The sorts of the computational signature other than the domain sorts have a partitioned cover of
  their actual object in `RT(B, A)`. The covers of the domain sorts are the canonical ones of
  §7.2.1.
* Raw trees keep the labels of their literals, also when two labels have the same realizer.
  Well-typedness is presented by derivations. No type checker and no equality test on labels is
  assumed.
* "Finite fragment" is the class `Relative.Selectable`: the rules have permitted names, and a
  permitted program selects among any family of permitted trackers. Every finite index type has this
  property (`Relative.selectable_fin`).
* A partial operation enters the finite trees as a total operation into the lifting of its result
  sort.
* The fixed-point clause of §7.2.5 is proved for the models of M11 (`IndexTheory.fixedPoint`). It is
  not claimed for an arbitrary relative PCA. Proposition 7.11 shows that it fails in general.
* Proposition C.3.1 speaks about external supports (`Relative.support`), the elements at which a
  subobject has a realizer. It is proved for the absolute algebra `K₂` and for `(K₂rec, K₂)`.
* `K₂` is programmed with closure properties of functionals proved in the module. Recursive
  sequences are those of `Oracle.PartrecIn` with the empty oracle. No computability library is used.

Nothing in 7.1–7.16 or C.3 remains open.

The axiom audit was run on every constant of the whole library (280 modules with the root, 20433
constants). Each depends only on `propext`, `Classical.choice` and `Quot.sound`. No M12 module uses
Mathlib's computability library.

## M13 declaration ledger

M13 is complete. It covers every clause of items 7.17–7.31 and of the text of §§7.4–7.8 between
them, with two exceptions. The remark in §7.4.2 that each row of (7.9) is a principal ideal of
finite graphs is not formalized; the decidability of (7.9) is. The row of the §7.8 table on
description search refers to Section A.1, which is outside Part I. M13 also proves the two
realizability clauses of Example 4.45 that the M5 ledger left open.

Every numerical result is proved for a register realization `R : RegisterRealization p o`. This is a
numerical algebra `p` together with a register syntax `o`, and the two present the same
computations. `NativeComparison.registerRealization` is the case of `K₁` with the plain syntax,
which gives `Eff`. `Oracle.registerRealization Z` is the case of `K₁^Z` with the oracle syntax
`some Z`. "Recursive" and "c.e." always mean relative to the oracle `o.oracle`: total functions of
`Oracle.PartrecIn o.oracle`, and domains of register programs of `o`.

The exit criterion is met.
* The evaluation, composition and specialization squares preserve complete partial values,
  including divergence.
  * `Relative.usem_programCover` is `U = U_sem(q × id)` in `ParΣ`: `U_sem(q(e), n)` is defined
    with value `m` exactly when `φ_e(n) = m`.
  * `Relative.spec_square` and `Relative.comp_square` are equalities of maps into `PC`, the
    effective points of `F`. So they are equalities of complete partial functions.
  * On codes, `Registers.eval_spec` and `Registers.eval_comp` are equivalences of graphs, so they
    preserve divergence.
  * Compiling structured programs is correct for divergence (`Registers.Cmd.exits`,
    `Registers.Cmd.eval_compile`).
* In both numerical domains the finite-information and extension theorems have
  parameter-uniform witnesses.
  * For `PC`, the internal statement `Relative.factors_iff_graphCode` holds for an arbitrary
    parameter object.
  * On codes, `Relative.CodeData.accepts_iff_exists_code` takes a parameter name `a`. Its witness
    transformations are `Relative.switchWitness_spec`, `Relative.CodeData.freezeWitness_spec` and
    `Relative.CodeData.extendWitness_spec`. They are partial recursive
    (`Relative.partrecIn_switchWitness`, `Relative.CodeData.partrecIn_freezeWitness`,
    `Relative.CodeData.partrecIn_extendWitness`).
  * For `W`: `Relative.factors_iff_finiteSubset`, `Relative.CodeData.accepts_iff_exists_code_dom`,
    `Relative.switchWitness_spec_dom`, `Relative.CodeData.freezeWitness_spec_dom` and
    `Relative.CodeData.extendWitness_spec_dom`.
  * The extension theorems are `Relative.myhillShepherdson` and
    `Relative.myhillShepherdson_subsets`. Their matrix witnesses are
    `Relative.CodeData.matrixFreezeWitness_spec` and `Relative.CodeData.matrixExtendWitness_spec`,
    uniform in the output graph.
* The oracle versions keep every hypothesis. `Relative.OracleModel` states each result in
  `RT(K₁^Z)` under the hypotheses of the `Eff` version, with recursive and c.e. read relative to
  `Z`. `Oracle.registerRealization Z` discharges the register realization, so nothing else is
  assumed.

| Part I items | Lean declarations |
| --- | --- |
| §7.4, register programs and (7.5) | [RegisterPrograms](../EffectiveDomainTheory/RegisterPrograms.lean): `Registers.Instr`, `Registers.Syntax`, `Registers.ofCode?`, **`Registers.T`**, `Registers.Eval`, `Registers.Eval.det`, `Registers.T.mono`, `Registers.phi`, `Registers.phi_invalid` (invalid codes loop). [PrimitiveRecursion](../EffectiveDomainTheory/PrimitiveRecursion.lean): `Oracle.PrimrecIn`, `Oracle.PrimrecIn.totalIn`, `Oracle.PrimrecIn.ball`. [RegisterRecursion](../EffectiveDomainTheory/RegisterRecursion.lean): `Registers.nextC`, `Registers.validC_eq_zero_iff`, `Registers.haltsC`, `Registers.outC`, **`Registers.T_iff`**, `Registers.primrec_haltsC`, `Registers.primrec_outC`, `Registers.primrec_T`, **`Registers.partrecIn_eval`** (the universal interpreter). |
| §7.4, register programs compute the partial recursive functions | [StructuredRegisters](../EffectiveDomainTheory/StructuredRegisters.lean): `Registers.Cmd`, `Registers.Cmd.Runs`, `Registers.Cmd.compile`, `Registers.Cmd.reaches`, `Registers.Cmd.exits`, **`Registers.Cmd.eval_compile`**. [RegisterMacros](../EffectiveDomainTheory/RegisterMacros.lean): `Registers.Cmd.pairWith`, `Registers.Cmd.fst`, `Registers.Cmd.snd`, `Registers.unpair_eq_iterate`. [RegisterCompleteness](../EffectiveDomainTheory/RegisterCompleteness.lean): `Registers.Cmd.exists_step`, `Registers.Cmd.machine`, `Registers.Cmd.exists_pcomputes`, **`Registers.exists_index`**. [RegisterSearch](../EffectiveDomainTheory/RegisterSearch.lean): `Oracle.Decided`, `Registers.decided_T`, `Oracle.partrecIn_least`, `Oracle.partrecIn_leastOut`. |
| §7.4, the presentation of `K₁` and `K₁^Z` | [RegisterRealization](../EffectiveDomainTheory/RegisterRealization.lean): **`Relative.RegisterRealization`**, `Relative.RegisterRealization.realize`, `Relative.RegisterRealization.realize_eval`, `Relative.RegisterRealization.tracked`, **`Oracle.registerRealization`**. [NativeRegisters](../EffectiveDomainTheory/NativeRegisters.lean): `Registers.URM.interp`, `Registers.URM.runs_interp_iff`, `Registers.URM.exists_index`, **`NativeComparison.registerRealization`**. [NumericalHalting](../EffectiveDomainTheory/NumericalHalting.lean): `Relative.RegisterRealization.exists_index_of_tracked`. [NumericalWitnesses](../EffectiveDomainTheory/NumericalWitnesses.lean): `Relative.RegisterRealization.totalIn_of_tracked`. |
| §7.4, the approximations `g_{e,s}` | [NumericalApproximations](../EffectiveDomainTheory/NumericalApproximations.lean): **`Registers.approx`**, `Registers.mem_approx`, `Registers.approx_functional`, `Registers.approx_mono`, `Registers.eval_iff_exists_approx`, **`Registers.primrec_approx`**, **`Registers.subset_graph_iff_approx`**. |
| (7.6) | [FamilyPoints](../EffectiveDomainTheory/FamilyPoints.lean): `FunctionObject.familyGraph`, `FunctionObject.ofFamily`, `FunctionObject.mem_graph_ofFamily`, **`FunctionObject.mem_ofFamily`** (finite graph containment is a finite conjunction of tests), `FunctionObject.ofFamily_points`. [NumericalCover](../EffectiveDomainTheory/NumericalCover.lean): `Relative.universalStreams`, `Relative.universalFamily`, `Relative.singleValued_universalFamily`, **`Relative.programCover`**. |
| Proposition 7.17, the cover | [NumericalCoverEpi](../EffectiveDomainTheory/NumericalCoverEpi.lean): `Relative.streamClassifier_eq_of_hit`, `Relative.exists_decision`, `Relative.IsNumerical.exists_search`, `Relative.graphEnum`, `Relative.exists_graphDecision`, `Relative.exists_memberStream`, `Relative.found_iff_mem_graph`, `Relative.found_functional`, `Relative.exists_programFamily`, **`Relative.isRegularEpi_programCover`**. |
| Proposition 7.17, kernel pair and modesty | [NumericalCover](../EffectiveDomainTheory/NumericalCover.lean): **`Relative.programCover_eq_iff`**, `Relative.programCover_eq_iff_eval`. [NumericalNames](../EffectiveDomainTheory/NumericalNames.lean): `Relative.programPER`, `Relative.programIndex`, **`Relative.exists_programNamesIso`**, **`Relative.isModestObject_PC`**. [NumericalOperators](../EffectiveDomainTheory/NumericalOperators.lean): `Relative.kernelPair_programCover`. |
| §7.4.1 | [NumericalCoverEpi](../EffectiveDomainTheory/NumericalCoverEpi.lean): the program from a point name (row above). [NumericalNames](../EffectiveDomainTheory/NumericalNames.lean): `Relative.stageFamily`, `Relative.stageFamily_mono`, `Relative.exists_stage`, `Relative.exists_commonStage`, `Relative.exists_verifyBits`, `Relative.verifyBits_zero_of_empty`, `Relative.exists_verifyBits_iff`, `Relative.exists_verifyStreams`, `Relative.memberStream_verifyStreams`, **`Relative.exists_hitTranslation`**. |
| Proposition 7.18 | [RegisterCompilers](../EffectiveDomainTheory/RegisterCompilers.lean): `Registers.wrap`, `Registers.eval_wrap`, `Registers.wrapper`, `Registers.primrec_wrapper`, `Registers.spec`, `Registers.comp`, **`Registers.eval_spec`** (7.7), **`Registers.eval_comp`** (7.8), `Registers.primrec_spec`, `Registers.primrec_comp`, `Registers.eval_spec_spec`. [NumericalGraphCode](../EffectiveDomainTheory/NumericalGraphCode.lean): `Relative.isDecidable_enumEq`, `Relative.exists_enumEqDecision`, `Relative.totalIn_canon`, `Relative.canon_eq`, `Relative.eval_graphProgram`, `Relative.graphCode` (`j`), `Relative.graphEnum_graphCode`, **`Relative.mem_graph_graphCode`**, `Relative.mem_graphCode_iff`. |
| §7.4, `U = U_sem(q × id_N)`, `s` and `c` | [NumericalCover](../EffectiveDomainTheory/NumericalCover.lean): **`Relative.usem_programCover`**. [NumericalCompilers](../EffectiveDomainTheory/NumericalCompilers.lean): `Relative.binHom`, `Relative.specHom`, `Relative.compHom`, `Relative.pairHom`, `Relative.paramPt`, **`Relative.spec_square`**, `Relative.pcComp`, **`Relative.comp_square`**. |
| §7.4.2 | [CompositionMatrix](../EffectiveDomainTheory/CompositionMatrix.lean): `FunctionObject.compMatrix` (the matrix (7.9)), **`FunctionObject.mem_comp_iff`** (it computes composition). [CompositionDecidable](../EffectiveDomainTheory/CompositionDecidable.lean): `FinitePower.existsMem`, `FinitePower.pull_existsMem_adjoin`, `FinitePower.existsMem_decidable`, `FunctionObject.stepFamily_iff_existsMem`, `FunctionObject.isDecidable_stepFamily`, **`FunctionObject.isDecidable_compMatrix`** ((7.9) is decidable). [NumericalCompilers](../EffectiveDomainTheory/NumericalCompilers.lean): `Relative.mem_graph_pcComp`, **`Relative.comp_assoc_cover`**. The remark that each row is a principal ideal of finite graphs is not formalized. |
| Theorem 7.19 | [NumericalHalting](../EffectiveDomainTheory/NumericalHalting.lean): `Relative.diagonalHalting`, `Relative.admissible_diagonalHalting`, `Relative.no_diagonal_decider`, **`Relative.not_isDecidable_diagonalHalting`**, **`Relative.no_decision_diagonalHalting`**, **`Relative.diagonal_ce`**, **`Relative.diagonal_not_recursive`**. |
| Corollary 7.20 | [NumericalHalting](../EffectiveDomainTheory/NumericalHalting.lean): **`Relative.neg_diagonalHalting_not_admissible`**, from `ModelPrinciples.isDecidable_of_admissible_neg`. [NumericalOrder](../EffectiveDomainTheory/NumericalOrder.lean): `Relative.exists_valueHom`, `Relative.factors_diagonalHalting_of_halts`, `Relative.zeroIndex`, `Relative.eval_zeroIndex`, `Relative.emptyIndex`, `Relative.pull_order_eq_neg`, **`Relative.order_not_admissible`**. |
| Theorem 7.21, (7.10) | [NumericalHalting](../EffectiveDomainTheory/NumericalHalting.lean): **`Relative.exists_recursion`** (7.10), **`Relative.exists_fixedPoint_index`**, **`Relative.exists_fixedPoint`** (an equation after `q`). |
| §7.6, Theorem 7.24 | [NumericalIndexTheorem](../EffectiveDomainTheory/NumericalIndexTheorem.lean): `Relative.graphCode_principal`, **`Relative.factors_iff_graphCode`** ((7.11) with a parameter), **`Relative.observationIso_programCover`** (7.12), `Relative.indexObservationEquiv_programCover`, `Relative.exists_inclDecision`, `Relative.mem_programCover_iff_forallMem`, `Relative.exists_upperCode`, `Relative.exists_code_of_eval`, `Relative.exists_emptyCode`. [NumericalApproximations](../EffectiveDomainTheory/NumericalApproximations.lean): **`Relative.CodeData.exists_traceStages`** (an upper c.e. trace pulls back along `q` by joint search), `Relative.CodeData.extensional_traceStages`, `Relative.CodeData.accepts_traceStages_code`. |
| Lemma 7.22 | [NumericalWitnesses](../EffectiveDomainTheory/NumericalWitnesses.lean): `Relative.StageHit`, `Relative.Accepts`, `Relative.Extensional`, `Relative.switchProgram`, `Relative.eval_switchProgram`, `Relative.accepts_switchProgram`, **`Relative.accepts_of_progSub`**, `Relative.SwitchWitness`, `Relative.partrecIn_switchWitness`, **`Relative.switchWitness_spec`**. |
| Lemma 7.23 | [NumericalWitnesses](../EffectiveDomainTheory/NumericalWitnesses.lean): `Relative.CodeData`, `Relative.nonempty_codeData`, `Relative.CodeData.chain`, `Relative.CodeData.eval_freezeProgram`, `Relative.CodeData.accepts_freezeProgram`, **`Relative.CodeData.exists_finite_of_accepts`**, `Relative.CodeData.FreezeWitness`, `Relative.CodeData.partrecIn_freezeWitness`, **`Relative.CodeData.freezeWitness_spec`**. |
| (7.11) on indices | [NumericalWitnesses](../EffectiveDomainTheory/NumericalWitnesses.lean): **`Relative.CodeData.accepts_iff_exists_code`**, `Relative.CodeData.ExtendWitness`, `Relative.CodeData.partrecIn_extendWitness`, **`Relative.CodeData.extendWitness_spec`**, `Relative.CodeData.accepts_code_mono`, `Relative.CodeData.decided_codeHit`. |
| §7.6.1 | [NumericalSemidecisions](../EffectiveDomainTheory/NumericalSemidecisions.lean): **`Relative.exists_stagedSemidecision`**, `Relative.extensional_of_saturated`, `Descent.saturated_pull` (M12), **`Relative.CodeData.factors_iff_exists_code`**. The parameter object of `Relative.factors_iff_graphCode` is arbitrary, which gives the statement about exponential objects. The witness transformations take any numeral `a` as parameter name, so a partitioned parameter `P` enters through its naming map `ε`. |
| §7.6.2 | [NumericalSubsets](../EffectiveDomainTheory/NumericalSubsets.lean): `Relative.domFamily`, **`Relative.subsetsCover`**, `Relative.subsetsCover_union`, `Relative.mem_subsetsCover_finite`, `Relative.factors_domFamily_numQ`, `Relative.factors_quotientMap_iff_points`, **`Relative.subsetsCover_eq_iff`**, `Relative.exists_hitProgram`, `Relative.exists_subsetsFamily`, **`Relative.isRegularEpi_subsetsCover`**. |
| Corollary 7.25 | [NumericalSubsets](../EffectiveDomainTheory/NumericalSubsets.lean): **`ModelPrinciples.factors_iff_finite_index_subsets`**, `Relative.factors_iff_finiteSubset`, **`Relative.observationIso_subsetsCover`**, `Relative.indexObservationEquiv_subsetsCover`, `Relative.ExtensionalDom`, `Relative.extensionalDom_of_saturated`, `Relative.dom_switchProgram`, `Relative.accepts_of_domSub`, `Relative.switchWitness_spec_dom`, `Relative.CodeData.exists_finite_of_accepts_dom`, `Relative.CodeData.freezeWitness_spec_dom`, **`Relative.CodeData.accepts_iff_exists_code_dom`**, `Relative.CodeData.accepts_code_mono_dom`, `Relative.CodeData.extendWitness_spec_dom`, `Relative.CodeData.factors_iff_exists_code_dom`. |
| Theorem 7.26 | [NumericalRice](../EffectiveDomainTheory/NumericalRice.lean): `ModelPrinciples.exists_eq_pull_snd_of_decidable`, `ModelPrinciples.exists_eq_pull_snd_of_decidable_subsets`, **`Relative.rice_programCover`**, `Relative.rice_subsetsCover`, `Relative.riceDecision_programCover`, `Relative.riceDecision_subsetsCover`, `Relative.bitSubobject`, **`Relative.rice`**, `Relative.rice_subsets`, **`Relative.not_recursive_of_nontrivial`**, `Relative.not_recursive_of_nontrivial_subsets`. |
| Theorem 7.27, (7.13) | [NumericalOperators](../EffectiveDomainTheory/NumericalOperators.lean): `Relative.FObs`, **`Relative.restrictEquiv`** (7.13), `Relative.KernelPair`, **`Relative.exists_index_lift`**, `Relative.ext_of_index_lift`, `Relative.exists_unique_descent_index`, **`Relative.myhillShepherdson`**. |
| (7.14), (7.15) | [NumericalOperators](../EffectiveDomainTheory/NumericalOperators.lean): `Relative.CodeData.matrixStages`, `Relative.CodeData.extensional_matrix`, `Relative.CodeData.progSub_apply`, `Relative.CodeData.Matrix` (7.14), `Relative.CodeData.matrix_lower`, `Relative.CodeData.matrix_empty`, `Relative.CodeData.matrix_directed`, `Relative.CodeData.matrix_mono`, **`Relative.CodeData.matrix_iff`**, `Relative.CodeData.matrixFreezeWitness_spec`, `Relative.CodeData.matrixExtendWitness_spec`, `Relative.CodeData.extIdeal` (7.15), `Relative.CodeData.extIdeal_iUnion`, `Relative.CodeData.isIdeal_extIdeal`, `Relative.CodeData.extIdeal_eval`, `Relative.CodeData.isIdeal_idealOf`, **`Relative.CodeData.extIdeal_unique`**, `Relative.CodeData.extOp`, `Relative.CodeData.extOp_iff_extIdeal`, `Relative.CodeData.extOp_eval`, `Relative.CodeData.extOp_mono`, **`Relative.CodeData.extOp_functional`**. These are the formulas on external code ideals. [NumericalOperatorMatrix](../EffectiveDomainTheory/NumericalOperatorMatrix.lean) proves them for the internal extension: `ApproximationPresentation.mem_map_iff_basic` (a Scott-continuous map is the union of its values on basic points), `Relative.graphPrincipal`, `Relative.graphCode_graphPrincipal`, `Relative.mem_map_iff_principal`, **`Relative.myhillShepherdson_mem_iff`** (`c ⊆ F(I) ⇔ ∃b [I(b) ∧ c ⊆ φ_{t(j(b))}]` for every ideal `I`, in every context), **`Relative.myhillShepherdson_matrix`** (Theorem 7.27 with its matrix). |
| Corollary 7.28 | [NumericalOperators](../EffectiveDomainTheory/NumericalOperators.lean): `Relative.WObs`, `Relative.restrictEquiv_subsets`, `Relative.kernelPair_subsetsCover`, **`Relative.myhillShepherdson_subsets`**, `Relative.memberStages`, `Relative.CodeData.extOpSubsets`, **`Relative.CodeData.extOpSubsets_eval`**, `Relative.CodeData.extOpSubsets_mono`, `Relative.CodeData.extOpSubsets_unique`. [NumericalOperatorMatrix](../EffectiveDomainTheory/NumericalOperatorMatrix.lean): `Relative.subsetPrincipal`, `Relative.mem_map_iff_principal_subsets`, **`Relative.myhillShepherdson_subsets_union`** (the unique extension is the union of its values on finite subsets, internally). |
| §7.7.1 | [FiniteBounds](../EffectiveDomainTheory/FiniteBounds.lean): `NumeralObject.add_assoc` (from [InverseDiagrams](../EffectiveDomainTheory/InverseDiagrams.lean)), `NumeralObject.lt_add_left`, `NumeralObject.lt_succ_add`, `NumeralObject.degenerate_of_add_lt`, `FinitePower.induction`, **`FinitePower.exists_firstBound`**, `FinitePower.degenerate_of_mem`. [NumericalObservations](../EffectiveDomainTheory/NumericalObservations.lean): `Relative.numPt_succ`, `Relative.numPt_zero`, `Relative.numPt_add`, `Relative.exists_dom_bound`, `Relative.exists_undefined`, `Relative.finite_dom`, `Relative.pointStages`, `Relative.extensional_pointStages`, `Relative.accepts_pointStages_code`, `Relative.definedStages`, `Relative.accepts_definedStages`, `Relative.accepts_graphStages`, `Relative.not_pointStages_inconsistent`, **`Relative.not_undefined_observation`**, **`Relative.not_totality_observation`**, `Relative.CodeData.subsetStages`, `Relative.CodeData.eval_sharp`, **`Relative.CodeData.accepts_iff_exists_subsetStages`**, `Relative.CodeData.extOpSubsets_iUnion`, `Relative.CodeData.extOp_iUnion`. |
| Example 7.29 | [NumericalOperatorExamples](../EffectiveDomainTheory/NumericalOperatorExamples.lean): `Relative.directImage`, `Relative.directImage_mono`, `Relative.directImage_iUnion`, `Relative.directCompiler`, **`Relative.dom_directCompiler`**, `Relative.myhillShepherdson_directImage`, `Relative.CodeData.DirectMatrix`, `Relative.CodeData.directMatrix_iff_accepts`, `Relative.CodeData.directMatrix_lower`, `Relative.CodeData.directMatrix_empty`, `Relative.CodeData.directMatrix_directed`, `Relative.CodeData.exists_unionDomCode`, `Relative.CodeData.directMatrix_mono`, **`Relative.CodeData.directImage_eq_extOpSubsets`**, `Relative.finiteTrigger`, `Relative.triggerCompiler`, `Relative.dom_triggerCompiler`, `Relative.myhillShepherdson_finiteTrigger`, `Relative.finiteTrigger_iUnion`, **`Relative.finiteTrigger_union`**, **`Relative.finiteTrigger_nonempty_iff`**. |
| Example 7.30 | [RelativeRationals](../EffectiveDomainTheory/RelativeRationals.lean): `RationalOrder.mem_iff_lowerBound`, `RationalOrder.lowerBound_wayBelow`, `RationalOrder.coordinate_trace`, `RationalOrder.lt_iff_exists_between`, **`RationalOrder.coordinate_trace_rounded`**, `RationalOrder.mem_map_iff`, **`RationalOrder.transport_cut`**, `RationalOrder.matrixCalculus`. |
| Example 4.45 in `RT(B, A)` | [RelativeRationals](../EffectiveDomainTheory/RelativeRationals.lean): `Relative.ratDecode`, `Relative.exists_ratDecode_eq`, `Relative.rationals`, `Relative.ratEnum`, `Relative.ratObject_overt`, `Relative.ratLe`, `Relative.ratLt`, `Relative.factors_ratLe`, `Relative.factors_ratLt`, `Relative.eq_false_of_neg`, **`Relative.ratOrder`**, **`Relative.ratCuts_example_4_45`**. |
| Example 4.45, global points in `Eff` | [RationalPoints](../EffectiveDomainTheory/RationalPoints.lean): `RationalOrder.rayUnion`, `RationalOrder.isCut_rayUnion`, `RationalOrder.admissible_rayUnion`, `IsRoundedCut`, `lowerCut`, **`isRoundedCut_iff`**, `lowerCut_injective`, `Relative.ratCodeCover`, **`Relative.holds_iff_forall`**, `Relative.RatCE`, `Relative.ratCE_of_semidecidable`, **`Relative.exists_globalPoint_iff`**, `Relative.globalPoint_ext`, `Relative.globalPointsEquiv`, `Relative.LowerSemicomputable`, **`Relative.globalPointsEReal`**, **`effGlobalPoints`**, `oracleGlobalPoints`. |
| §7.8, the table | `Σ`-classified subobjects are semidecidable predicates on names (`Relative.exists_stagedSemidecision`). `Σ`-partial maps are partial recursive functions. Every partial recursive function runs in the model (`Relative.RegisterRealization.realize`, `Relative.usem_programCover`). Conversely, by (6.2) the `Σ`-partial maps `N ⇀ N` are the effective points of `F` (`FunctionObject.pointsIso`), and each is locally `q(e) = φ_e` by Proposition 7.17 (`Relative.isRegularEpi_programCover`). The rows on presentation, evaluation, specialization, recursion, (7.12) and (7.13) are the rows above. The Elgot and feedback rows are Theorem 7.9 (M12). The row on description search refers to Section A.1 and its numerical implementation, Proposition C.7.1. Appendix A is outside Part I, and neither is formalized. |
| Appendix C.5, the stage programs | [NumericalWitnesses](../EffectiveDomainTheory/NumericalWitnesses.lean): `Relative.switchProgram`, `Relative.primrec_switchProgram`, **`Relative.eval_switchProgram`**, `Relative.CodeData.freezeProgram`, **`Relative.CodeData.eval_freezeProgram`**, `Relative.CodeData.accepts_freezeProgram`. The indices are primitive recursive whether or not the semantic premises hold. They are uniform in the parameter of a fixed staged test `θ`, as §7.6 uses them. C.5 also varies the code `w` of the test, which is not stated separately. |
| Proposition 7.31 | [OracleRelativization](../EffectiveDomainTheory/OracleRelativization.lean): `Relative.OracleModel.realization`, `Relative.OracleModel.RecursiveIn`, `Relative.OracleModel.CEIn`, **`Relative.OracleModel.partrecIn_iff_exists_index`**, `Relative.OracleModel.ceIn_iff_exists_index`, **`Relative.OracleModel.tracked_iff_totalIn`**, **`Relative.OracleModel.ceIn_iff_stages`**, and in `RT(K₁^Z)`: `isRegularEpi_programCover`, `kernelPair_programCover`, `exists_programNamesIso`, `isModestObject_PC`, `finiteApproximations`, `usem_programCover`, `spec_square`, `comp_square`, `compilers`, `graphCode`, `isRegularEpi_subsetsCover`, `kernelPair_subsetsCover`, **`halting_ceIn`**, **`halting_not_recursiveIn`**, `not_isDecidable_diagonalHalting`, `no_decision_diagonalHalting`, `neg_diagonalHalting_not_admissible`, `order_not_admissible`, `exists_recursion`, `exists_fixedPoint_index`, `exists_fixedPoint`, `observationIso`, `indexObservationEquiv`, `observationIso_subsets`, `exists_stagedSemidecision`, `factors_iff_exists_code`, **`finiteInformation`**, `ceIn_pullback`, **`finiteInformation_dom`**, `switchWitness`, `freezeWitness`, `extendWitness`, `subsetWitnesses`, **`rice`**, `not_recursiveIn_of_nontrivial`, `rice_subsets`, `not_recursiveIn_of_nontrivial_subsets`, `rice_programCover`, `rice_subsetsCover`, **`myhillShepherdson`**, `myhillShepherdson_subsets`, `exists_index_lift`, `exists_index_lift_subsets`, `matrix_iff` (all in `Relative.OracleModel`). |

These are the representation choices.

* The numerical presentation in the manuscript is the register-program enumeration of `K₁`. The
  models use their own algebras. `Relative.RegisterRealization` compares the two by translations
  that preserve complete partial values, including divergence, and never codes. The register
  syntax is plain for `Eff` and has a query instruction for `RT(K₁^Z)`.
* "Total recursive" is `Oracle.PartrecIn` with the oracle of the syntax (the empty set for the
  plain syntax), on total graphs. "Primitive recursive" is `Oracle.PrimrecIn`. No computability
  library is used.
* An external extensional c.e. index set is presented by a staged semidecision `θ(a, e, s)` with a
  parameter name `a`, as in §7.6. `Relative.OracleModel.ceIn_iff_stages` shows that these are
  exactly the domains of partial recursive functions.
* "The sequence `g_{e,s}` can be chosen primitive recursive" is read as follows. Membership in
  `g_{e,s}` is a primitive recursive test of `⟨⟨e, s⟩, ⟨n, m⟩⟩`, and the domain of `g_{e,s}` lies
  below `s`.
* Finite graphs on codes are the lists `ν(l)` of the enumeration `Relative.graphEnum`. Their tests
  are the fields of `Relative.CodeData`, which exists for every register realization.
* "Global points in `Eff`" are maps from the terminal object `globalOne`. The c.e. sets of
  rationals are presented through codes of triples (`Relative.ratDecode`).

Apart from the two exceptions named at the start of this ledger, nothing in 7.17–7.31 or in
Example 4.45 remains open.

The root library builds (`lake build`, 4225 jobs). The axiom audit was run on every constant of the
whole library (311 modules with the root, 23161 constants). Each depends only on `propext`,
`Classical.choice` and `Quot.sound`. No M13 module uses Mathlib's computability library.

## M14 declaration ledger

M14 is complete. It adds no new mathematics. It does four things.
* It states Theorems A and C as Lean declarations. Theorem B was stated in M8.
* It checks the comparison with upstream's reference presentation of `K₁`.
* It closes the ledger against §§2–7.
* It audits the whole library.

| Part I items | Lean declarations |
| --- | --- |
| Theorem A | [TheoremA](../EffectiveDomainTheory/TheoremA.lean): **`theoremA`** (for any dominance: Theorems 4.2, 4.9 and 4.55, Propositions 4.4 and 4.6, Definition 4.5, Corollary 4.56), `TheoremARecursion`, **`theoremA_recursion`** (in the recursion setting of §6.5: Theorems 6.20, 6.22 and 6.28, Propositions 6.17 and 6.26), **`Relative.theoremA_realizability`** (the recursion clauses in every `RT(B, A)`). |
| Theorem B | [TheoremB](../EffectiveDomainTheory/TheoremB.lean): `theoremB_semantic`, `SearchablePresentation.theoremB_searchable`, `Relative.theoremB_realizability` (see the M8 ledger). |
| Theorem C | [TheoremC](../EffectiveDomainTheory/TheoremC.lean): **`Relative.theoremC_fibration`** (Proposition 7.2, Lemma 7.3, Theorem 7.8(1), Proposition 5.24), **`Relative.theoremC_refinement`** (Theorem 7.6), **`Relative.theoremC_operations`** (Theorems 7.6, 7.8(2) and 7.9, §7.1.4), **`Relative.theoremC_quotient`** (Theorems 7.6–7.9), all in `RT(B, A)`; **`Programs.theoremC_descriptions`** (Propositions 7.13 and 7.14, Theorem 7.15, in any relative PCA). |
| §5.6, the reference presentation of `K₁` | [ReferenceComparison](../EffectiveDomainTheory/ReferenceComparison.lean): `NativeComparison.sigmaReferenceIso` (upstream's `nativeReferenceEquivalence` carries the relative `Σ` of `RT(K₁, K₁)` to the reference `Σ`), `NativeComparison.semidecidable_reference_iff`, `NativeComparison.referenceLiftIso`, `NativeComparison.reference_bind`. |

Each bundle restates declarations proved earlier, and the manuscript's proof of each theorem names
those results. The Theorem A bundle is split at the manuscript's own boundary. The clauses up to
the distributive law hold for every dominance. The clauses on complete Elgot structure, the
execution trace and finite completion are stated "in the relative realizability models". They are
proved in the recursion setting and then instantiated in `RT(B, A)`.

### Coverage

* All 182 numbered items of §§2–7 appear in the first column of the M1–M13 ledgers (§2: 14, §3: 16,
  §4: 56, §5: 24, §6: 41, §7: 31). Each is mapped to its Lean declarations. Where the Lean form
  differs from the manuscript's, the equivalent is stated in that milestone's representation
  choices.
* The 62 numbered displays of §§2–7 are each cited by number in a ledger row (§2: 2, §3: 2, §4: 21,
  §5: 1, §6: 21, §7: 15). M14 added the numbers of (2.1), (2.2), (3.1), (3.2), (4.1), (4.2), (6.5),
  (6.7), (6.11), (6.14) and (6.15) to the rows that already held their declarations.
* Every identifier in backquotes in this document was checked against the constants of the built
  library and its EffectiveTopos imports: 3127 distinct identifiers. The ones that are not constants
  fall into five groups:
  * notation and variable names (`D_r`, `K₁`, `JΣ`, `hD`, …);
  * names of modules and namespaces;
  * Mathlib class names (`Category`, `Full`, `Faithful`, `HasFiniteLimits`, …);
  * Lean keywords and options;
  * the standard axioms.
* No milestone ledger has an open item. The earlier notes that "two clauses were left open here"
  record clauses proved in later milestones, each with its row. The certificate type theory of
  Appendix A is outside this roadmap.

### Where each result holds

| Setting | Part I items | Instances |
| --- | --- | --- |
| The generic interface: a regular, cartesian closed category with a power-object representation `ρ` of `Ω` and a subobject `Σ ⊆ Ω`, a dominance where the manuscript asks for one. | §§2–4, except the Set descriptions below and the realizability clauses of Example 4.45. In §5: Proposition 5.9 and Lemma 5.10 (any regular category); the square of Theorem 5.22 with its finite products, observations, lifting and parameters; the general clauses of Corollary 5.23 and Proposition 5.24. In §6: 6.4, 6.5, 6.7–6.9. Proposition 6.10 and §6.5.6 use the slice exponentials, which `Slice.monoidalClosed` builds from `ρ`. In §7: Definition 7.1, Proposition 7.2, Lemma 7.3, Propositions 7.4 and 7.10, Definition 7.5, §§7.1.4–7.1.5, the categorical halves of Theorems 7.6 and 7.7 (`PresOver.isEquivalence_denFunctor`, `PresOver.isEquivalence_semFunctor`), and Example 7.30 for any `RationalOrder`. | `RT(B, A)` with `Relative.rosoliniDominance`; Set with `Σ = Ω` (`SetModel.sigma_eq_top`). |
| The Rosolini object of a topos with numerals: `IsRosolini ρ σ 𝒩`, every `Σ`-predicate is locally `∃n. D(n)` with `D` decidable. | Lemma 2.4; Lemma 2.13 for finite sums and finite discrete objects; the `1 + B` clause of Theorem 4.53, the coordinate lemmas of §4.12.1 and the lifting clause of Theorem 5.22, with no hypothesis `hbot` or `hover`. | `rosoliniObject` (`isRosolini_two`) whenever `C` has binary coproducts; `Relative.isRosolini` in `RT(B, A)`. |
| Numerals `𝒩`, with `N` overt where the manuscript uses it, and `⊥ ∈ Σ` (`hbot`) for (6.2) and Theorem 6.2. | Proposition 6.1, Theorem 6.2, Example 6.3. | `Relative.modelNumerals` with `Relative.modelNumerals_overt` (Theorem 5.5) and `Relative.bot_mem_sigma`. |
| The recursion setting of §6.5: a dominance `hD`, `⊥ ∈ Σ` (`hb`), overt `N` (`hN`), partial-map classifiers `L`, and finite coproducts in `E` and in `AΣ`. | 6.11–6.30, with (6.21). Proposition 6.25 needs only the numerals. | `Relative.rosoliniDominance`, `Relative.bot_mem_sigma`, `Relative.modelNumerals_overt`, `PartialSingleton.classifier`, `FiniteSums.hasFiniteCoproducts`, `Admitted.algebra_hasFiniteCoproducts`; together in `Relative.theoremA_realizability`. |
| `ModelPrinciples`: `Σ` is the Rosolini dominance, `N` is overt, and Countable Choice, Markov's principle and the Enumeration axiom hold, in every context. | 6.32, 6.33, 6.35 and 6.37–6.40, and the model consequences of §§7.2.4–7.2.5 (`IndexTheory`: index Rice, halting on names, the fixed point after denotation). Lemma 6.34 needs only the numerals; Theorem 6.31, Lemma 6.36 and Proposition 6.41 hold in any topos. | Every `RT(B, A)` satisfies all but Enumeration (`Relative.modelPrinciples`). Enumeration holds over a numerical algebra (`Relative.IsNumerical.enumerationAxiom`). Hence `NativeComparison.modelPrinciples` (`Eff`) and `Oracle.modelPrinciples Z` (`RT(K₁^Z)`). |
| `RT(B, A)` for a relative PCA `B ↪ A`. | §5 except its general clauses above; the realizability clauses of Proposition 6.12 and Corollary 6.24; Theorems 7.6–7.9 in every `RT(B, A)` (`Relative.denotationEquivalence`, `Relative.semanticEquivalence`, `Relative.canonicalEquivalence`, `Relative.presentedEquivalence`), the tracked part of Proposition 7.13 (`Relative.ImplementedMap`), the interpretation of Proposition 7.14, and the effective points and coordinates of Example 4.45 (`Relative.ratCuts_example_4_45`). | Any `p : RelativePCA A`. The lifting clauses of Corollary 5.18 and Theorem 5.22 for tracked modest presentations also need `[Nontrivial A]`. They are false for the one-element algebra (`Relative.not_modest_onePlus_unit`), which Lemma 5.7 admits as an optional case. Lifting of all searchable presentations holds in every `RT(B, A)`. |
| A relative PCA alone, with no topos. | Lemma 7.12, Proposition 7.13 (the compilers), Proposition 7.14 (trees and quotation), Theorem 7.15, Remark 7.16. | Any `p : RelativePCA A`. |
| A register realization `R : RegisterRealization p o`. | 7.17–7.29, 7.31, and the global points of Example 4.45 in `Eff` and `RT(K₁^Z)`. | `NativeComparison.registerRealization` (`Eff`) and `Oracle.registerRealization Z` (`RT(K₁^Z)`). |
| Set, or a one-element algebra. | The Set descriptions of 2.9–2.11 (`SetModel`), the Set clause of Example 4.22, Example 4.25 (`SetDcpos`), the remarks after Theorem 4.46 (`UnpresentedAlgebraic`) and after 4.47 (`RedundantBases`), Remark 6.6 (`RestrictionNotOnto`). The one-element algebra: the one-element case of Lemma 5.7 (`Relative.unitPCA`) and Proposition 7.11 (`TransportFailure`). | These are the counterexamples and boundary cases of the manuscript, proved where it states them. |

Each dependent generalization assumes only hypotheses the manuscript names, with one exception: the
lifting clauses for tracked modest presentations assume `[Nontrivial A]`, because they are false over
the one-element algebra (`Relative.not_modest_onePlus_unit`). Each required concrete instance
discharges the hypotheses, as the last column shows. No model hypothesis is left open.

### The exit checks

* **Set boundaries.** The Set model (`SetModel`) has `Σ = Ω`, and lifts are option types
  (`liftIsoOption`). In Example 4.22 the identity from the constant observations to all Scott
  opens is not effective (`not_isIso_chainIdentity`), although the effective-point algebras agree
  (`isIso_pointComparison_chainIdentity`). The two-chain effective dcpo of Example 4.25 is not
  continuous (`not_isContinuous_twoChain`). Remark 6.6 shows that restriction of observations is
  not onto (`not_epi_restrictObs`, `not_forall_extends`).
* **Absolute comparison.** Upstream's `RelativePCA` with every element permitted is the absolute
  case. Its `RT` is upstream's construction of the effective topos.
* **Native comparison.** `RT(K₁, K₁)` is literally upstream's `NativeExactCompletion`. Its relative
  `Σ` is upstream's Σ (`NativeComparison.sigmaTruth_native`), so semidecidability agrees
  (`NativeComparison.semidecidable_native_iff`). The numerals and Booleans are isomorphic
  (`NativeComparison.numeralIso`, `NativeComparison.bitIso`). The generic lift and its Kleisli
  extension are the native ones (`EffectiveToposModel.genericLiftIso`,
  `EffectiveToposModel.native_bind`).
* **Reference comparison.** Upstream's `nativeReferenceEquivalence` carries all of this to the
  reference numbering: `Σ` (`NativeComparison.sigmaReferenceIso`), semidecidability
  (`NativeComparison.semidecidable_reference_iff`), and lifts with Kleisli extension
  (`NativeComparison.referenceLiftIso`, `NativeComparison.reference_bind`). The manuscript itself
  does not use the reference numbering.
* **Oracle instances.** The oracle algebras are `Oracle.algebra`. For every `Z ⊆ ℕ`,
  `RT(K₁^Z)` has:
  * the model principles (`Oracle.modelPrinciples`);
  * the synthetic model and the intrinsic theory (`Oracle.syntheticModel`,
    `Oracle.intrinsicTheory`);
  * a register realization (`Oracle.registerRealization`);
  * Proposition 7.31 (`OracleRelativization`);
  * the global points of Example 4.45, the reals lower semicomputable relative to `Z`
    (`oracleGlobalPoints`).
* **Proper relative examples.** `(Δ_A, A × A)` has a proper tracker sub-PCA
  (`Relative.diagonalPCA_proper`), and there an ambient name need not give a global element
  (`Relative.diagonalPCA_not_isAbsolute`). In every `RT(B, A)` the global elements of the
  ambient-name assembly are exactly `B` (`Relative.ambientNames_globalElements`). The pair
  `K₂rec ⊆ K₂` is proper (`FunctionAlgebra.kleeneVesley_proper`). The global elements of its
  ambient-name assembly are the total recursive sequences
  (`FunctionAlgebra.kleeneVesley_globalElements`).
* **Searchable versus general maps.** Each comparison is stated on both sides.

  | | General | Searchable |
  | --- | --- | --- |
  | Semantic | Theorem 4.30: `ObservedPresentation.covEquiv`. | Theorem 4.33: `canonicalEquiv`, `CΣ ≃ Spl(AΣ)`. |
  | Arrows | Proposition 5.19: tracked lifts modulo the quotient (`TrackedLift.interpretEquiv`, `effectiveHomEquiv`). | Theorem 4.46: rounded maps (`effective_tfae`, `effectiveEquiv`). |
  | In `RT(B, A)` | Theorem 5.17: `Relative.trackedCovEquiv`. | Theorem 5.22: `Relative.trackedSquare`, and `Relative.trackedApproxEquiv` for rounded maps. |
  | External models | Theorem 5.16: `Relative.extToGen` is full and faithful, and `Relative.extToGen_essImage_iff` gives its essential image, the general models on modest carriers. | |
  | Quotient by denotation | Theorem 7.7: `PresOver.isEquivalence_semFunctor` for every effective domain. | Theorem 7.6: `PresOver.isEquivalence_denFunctor`. |

  The two quotients agree on searchable presentations (`Relative.denotation_iff_semantic`).

### Audit

* The root library imports every module, including `TheoremA`, `TheoremC` and
  `ReferenceComparison`. The pinned build passes (`lake build`, 4267 jobs).
* The dependency is EffectiveTopos at `b037068f0bdd7b4e9591458f12b909f8901ad632` on upstream's `main`.
* No source file contains `sorry`, `admit`, an `axiom` declaration, `native_decide`,
  `implemented_by` or `extern`.
* Following EffectiveTopos's convention for Lean's standard axioms, `collectAxioms` was run on every
  constant of the library: 324 modules with the root, 23,558 constants. Each depends only on
  `propext`, `Classical.choice` and `Quot.sound`.
* This includes the eleven theorem bundles (`theoremA`, `theoremA_recursion`,
  `Relative.theoremA_realizability`, `theoremB_semantic`,
  `SearchablePresentation.theoremB_searchable`, `Relative.theoremB_realizability` and the five
  Theorem C declarations) and the reference comparison.
