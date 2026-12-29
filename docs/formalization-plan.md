# Formalization plan for *Synthetic Computability via Effective Domain Theory*

> **This is the record of the previous draft.** All its milestones are finished. The current work is in the [revision plan](revision-plan.md), and the current state of each statement is in the [index](standalone-index.md). The [ground rules](#ground-rules) below still apply.
>
> The numbers in this document follow that draft, LaTeX source `ad62fd3a`. [`statement-map.tsv`](statement-map.tsv) and the [map of that draft](https://github.com/uzum4ke/EffectiveDomainTheory/blob/dcd9be6/docs/statement-map-ad62fd3a.tsv) list each label with its number in the new and the old draft. Lean names and links are the current ones: milestone R2 of the [revision plan](revision-plan.md) moved the modules into folders and renamed some declarations.

This plan maps the Lean development in this repository onto Conor Sheridan's *Synthetic Computability via Effective Domain Theory — Internal Ω-Enrichment in Hyland's Effective Topos*, dated 20 October 2026. It then closes the gaps that the mapping exposes. That draft is at commit `fb0b625` as a [PDF](https://github.com/uzum4ke/EffectiveDomainTheory/blob/fb0b625/docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.pdf) and its [LaTeX source](https://github.com/uzum4ke/EffectiveDomainTheory/blob/fb0b625/docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.tex), whose SHA-256 is `ad62fd3aa1fd7cec208146521e761fd6a016fe6d99c9da8b004d4513b011cf09`. Numbers below refer to this manuscript. Numbers marked "earlier" refer to Part I of the earlier manuscript described in the next section.

The endpoint is an index of the whole manuscript, clause by clause. Each clause links to a Lean declaration that proves its full conclusion in Hyland's effective topos `Eff`. When the proof reaches `Eff` from a more general result, the index also links the comparison theorem.

## Where the repository starts

The repository formalizes Part I of the earlier manuscript, *Synthetic Algorithmic Information and Randomness*, which carries the same date. That work is finished. Its ledger maps all 182 numbered items and all 62 numbered displays of §§2–7 to Lean declarations. It also states Theorems A–C as Lean bundles and records an audit of the whole library. The ledger and the earlier PDF remain at the commit where that work closed:

- [earlier ledger](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/part-i-formalization-plan.md)
- [earlier PDF](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/manuscript/Synthetic_Algorithmic_Probability_and_Randomness.pdf)

GitHub CI passed on that commit.

The standalone manuscript reorganizes the same mathematics. It changes it in four ways that affect the Lean work.

1. **One model.** Every result is stated in `Eff`, which the manuscript builds from Kleene's first algebra `K₁` through the register interpreter of §3.1. Most Lean results are more general. They hold in a generic categorical interface, for any Rosolini dominance, or in every relative realizability topos `RT(B, A)`. Those generalizations stay, but each statement needs its `Eff` instance as a named declaration. Results with no counterpart in the manuscript become extensions. These include:
   - the oracle models;
   - the function and graph models of the earlier Appendix C;
   - the one-element algebra;
   - the descriptions of the model in sets.
2. **New numbering.** The manuscript has 45 sections in six Parts and an Appendix A of literature and notation. Parts I–VI contain 218 numbered statements. There are also Theorems A–C, Remark A.1.1 and 71 numbered displays.

   | Kind | Count |
   | --- | --- |
   | Theorems | 60 |
   | Propositions | 64 |
   | Lemmas | 35 |
   | Corollaries | 13 |
   | Definitions | 24 |
   | Examples | 11 |
   | Remarks | 7 |
   | Constructions | 4 |

   The difference from the earlier 182 items says nothing about how many proofs remain. Most statements restate or regroup earlier items.
3. **New results.** Among others:
   - the lift to a modest name object without external choice (4.2);
   - operational certificates (4.9);
   - quotients by covered spans on arbitrary name covers (38.3–38.6);
   - descent of name presentations and their forms (38.9–38.10);
   - tracked assemblies and realizer exposure (38.11–38.16, 41.2, 42.3);
   - local introspection of the temporal theory (34.15–34.16);
   - the substitution monad on varying carrier families and its interpretation on partial values (40.3–40.8);
   - `Eff` versions of examples that the earlier manuscript proved in sets (16.3, 16.6, 19.4, 31.1, 31.4).
4. **A stronger Theorem C.** The five Lean declarations in [`TheoremC`](../EffectiveDomainTheory/MainTheorems/TheoremC.lean) cover the projective route, including exact domains. The new Theorem C also requires descent along arbitrary covers. It also requires a separate construction of fixed-carrier lifts to modest targets, without external choice.

### The review this plan incorporates

An external review listed the Lean changes that the manuscript requires. Milestones S0 and S2–S10 carry its items and its proof routes. The review was made against:

- this repository at `f844d05`;
- EffectiveTopos at `251bdee`;
- a LaTeX source with SHA-256 `af6a234697fc2cd342c386fe3f56a9fec36bfb697903322ccbead87c543ea1a1`.

The committed source has a different hash, but every statement number the review cites agrees with the committed PDF. Commit `6c36b55` changed `TheoremA`, `TheoremB` and `TheoremC` after the review. The repository now pins EffectiveTopos at `b037068f0bdd7b4e9591458f12b909f8901ad632`. Recheck each item against the current code before starting it. This plan cites declarations by name, not by line.

## Ground rules

- **`Eff` is the target.** A statement counts as formalized when Lean proves it in `Eff`. A generic or relative theorem counts once every hypothesis of its setting has a named `Eff` instance. Those instances come through `RT(K₁, K₁)`, which is upstream's `NativeExactCompletion`. The main ones are:
  - `NativeComparison.sigmaTruth_native`
  - `EffectiveToposModel.nat_overt`
  - `NativeComparison.modelPrinciples`
  - `NativeComparison.partialMaps`
  - `NativeComparison.registerRealization`

  A result proved only in sets, or only over the one-element algebra, never substitutes for an `Eff` statement. Keep such a result as an extension and prove the statement separately.
- **Internal and uniform.** The manuscript may assert an isomorphism of objects, an internally enriched adjunction or uniformity in parameters. The Lean statement must then be internal. It must hold in slices or on internal hom-objects, not only on global elements or external hom-sets. Mathlib serves only as the categorical metalanguage. The computability foundations come from EffectiveTopos.
- **Every clause.** A statement is complete only when each of its clauses is. Its clauses include naturality, parameter substitution, enrichment and the commuting equations of its diagrams. Split compound statements by clause. Record a display separately when its equation is itself claimed.
- **Reuse first.** For each item, first check whether a specialization or a short comparison proof closes it. Record which kind of change closed it: documentation, specialization, comparison or new proof.
- **Machine limits.** Run one Lean process and one agent at a time, with `LEAN_NUM_THREADS=1`. Read `.lean` files through the shell. Ad hoc checks use `maxHeartbeats 200000`, the limit `lake build` applies.
- **Branches.** Work on a branch for each milestone. Changes reach `main` only with the author's approval.
- **Closing a milestone.** Import new modules in [`EffectiveDomainTheory.lean`](../EffectiveDomainTheory.lean) and build the root library. Separate module builds miss name clashes between sibling modules. Check that no source contains `sorry`, `admit`, an `axiom` declaration, `native_decide`, `implemented_by` or `extern`. Run the `collectAxioms` audit over every constant.

## Milestones

**Order.**
- S0 and S1 come first, because the index decides what remains.
- S8 follows. It replaces statements that are currently proved only in sets.
- The Theorem C work comes next: S4, then S3, then S6. After it, S2 can state all three main theorems in `Eff`. The Theorem A and B parts of S2 need only S1.
- S5, S7 and S9 are independent of one another.
- S10 closes the project.

The index may find items that no milestone covers. Add each such item to the milestone whose topic fits, and update this plan.

### S0 — Baseline and documentation

**Covers:** documentation only. **Depends on:** nothing.

- Commit the manuscript's PDF and LaTeX source under `docs/manuscript/`, replacing the earlier PDF. Record the source hash given above.
- Replace the GitHub setup instructions in [`README.md`](../README.md) with:
  - both titles and their shared date;
  - the source revision of each: the earlier manuscript at `6c36b55`, and this manuscript by its SHA-256;
  - a pinned link to the earlier ledger;
  - links to this plan and to the index of S1.

  Suggested text:

  > The completed ledger covers Part I of *Synthetic Algorithmic Information and Randomness*. The standalone *Synthetic Computability via Effective Domain Theory* reorganizes that development and adds results in the effective topos. Theorems A and B have close Lean counterparts. Theorem C currently formalizes the projective route. The standalone index tracks the arbitrary-cover quotient and the separate modest-target construction.

- In the docstrings of `TheoremA`, `TheoremB` and `TheoremC`, replace "the manuscript" with the title of the manuscript meant.

**Exit:** The README describes the project, and every link in it resolves.

### S1 — The index

**Covers:** all 222 statements and the displays whose equations are claimed. **Depends on:** S0.

Create `docs/standalone-index.md`, with one row per labelled statement. Four statements carry two LaTeX labels: 34.16, 38.18, 40.4 and 42.3. Each keeps both labels in a single row. The columns are:

| Column | Content |
| --- | --- |
| Label | the LaTeX label or labels |
| No. | the printed number |
| Earlier | the corresponding earlier items, or "new" |
| Lean | the declarations proving the full conclusion; for a change of representation, also the comparison theorem |
| Model | `Eff`, or the general setting together with the declaration giving its `Eff` instance; `Set`, `one-element` or `external` mark a gap |
| Route | existing, specialization, comparison, new proof or documentation |
| Remaining | the open obligation, and the milestone that closes it |

Split compound statements into one row per clause. This applies especially to 38.18 (i)–(iv), 39.1 (1)–(4) and each sentence of Theorems A–C. Add a row for each display whose equation is itself claimed.

End the index with an **Extensions** section. It lists the Lean results that have no counterpart in the manuscript:
- oracle relativization and `RT(K₁^Z)`;
- the proper relative algebras;
- the function and graph models;
- the one-element algebra and `TransportFailure`;
- `SetModel`;
- the reference numbering of `K₁`.

**Method.**
1. Generate the row skeleton from the `\label`s of the LaTeX source and the printed numbers in the PDF.
2. Fill the Earlier and Lean columns from the earlier ledger.
3. Read each statement against its Lean declarations, clause by clause.
4. Check that every cited identifier resolves at the current commit, as the earlier audit did.

**Docstrings.** Re-cite the module docstrings. About 200 modules cite earlier numbers, which no longer name anything in the repository. Replace them with the new numbers from the index. Keep earlier numbers only in the index's Earlier column. Results in the Extensions section keep their earlier citations, qualified with the earlier title.

**Exit:** Every statement has a row, and every gap row names the milestone that closes it. Every identifier resolves. The module docstrings cite the new numbers. The root build passes.

**Outcome.** [`docs/standalone-index.md`](standalone-index.md) has 261 rows for the 222 statements and a row for each of the 71 displays. 187 statement rows are complete. Each open row names its milestone.

- **Folded gaps.** The rows found six gaps that no milestone covered. Each is now listed above or below:
  - 5.4 (`Par(E)`), 6.2 (the restricted universal quantifier), 19.12 (the bijection) and (41.4) go to S9;
  - 19.13 goes to S8;
  - 38.17 goes to S5;
  - S4 now also covers the modest-target clauses of 27.3 and 39.2, and S2 the `Eff` instance of 38.18(iv).
- **Identifiers.** Every identifier in the index resolves at the commit of the index. Two upstream declarations live in upstream modules that the root does not import.
- **Re-citation.** The module and declaration docstrings were re-cited by a script driven by the index's Earlier column, with a manual section map:
  - where an earlier item maps to several standalone items, the declaration's own index row decides;
  - two wrong earlier citations were corrected first (Definition 4.36 for 4.35, §3.9 for Proposition 3.9);
  - "Bauer's Proposition 3.1" refers to the literature and was left unchanged;
  - quoted manuscript text was brought into line with the standalone's wording.
- **Extensions.** The modules listed under Extensions keep their earlier numbers. Each says so in its module docstring, and earlier citations in other modules name the earlier manuscript.

### S2 — Theorems A–C in `Eff`

**Covers:** Theorems A, B and C, and the `Eff` instance of 38.18(iv). **Depends on:** S1 for A and B; S3, S4 and S6 for the full Theorem C.

- **Three declarations.** State `theoremA_eff`, `theoremB_eff` and `theoremC_eff` in `Eff`, following the manuscript's wording sentence by sentence. Obtain them by specializing the generic and relative bundles through the native model (`NativeComparison`, in [`RelativeNative`](../EffectiveDomainTheory/Semidecidability/RelativeNative.lean)). Use the intrinsic instance too: `NativeComparison.syntheticModel` and `NativeComparison.intrinsicTheory` in [`IntrinsicModels`](../EffectiveDomainTheory/PartialFunctions/IntrinsicModels.lean).
- **Theorem A.** Keep the existing finite-return, Elgot and guarded-completion results. Obtain the recursion clauses in `Eff` from `Relative.theoremA_realizability` at `RT(K₁, K₁)`.
- **Theorem B.** Link three results separately, because their scopes differ:
  - `pointMonadIso`: `Pt_Σ F_Σ ≅ J_Σ`;
  - `canonicalEquiv`: `C_Σ ≃ Spl(A_Σ) ≃ Kar Kl(J_Σ)`, which concerns only the canonical retracts;
  - `covEquivEffective`: the directed-cover presentation of all observed dcpos.
- **Theorem C.** Give each of these its own exported theorem:
  - the arbitrary-cover quotient (S3);
  - the modest-target lift (S4).

  `theoremC_eff` includes both, together with:
  - the projective route;
  - detection of equality by effective points on the searchable comparison (`effectivePoints_map_injective`);
  - tracked substitution and quotation for finite descriptions (S6);
  - the delayed compiler.
- **38.18(iv) in `Eff`.** Instantiate `CovPresOver.proj_isEquivalence` in [`CoveredSpans`](../EffectiveDomainTheory/Programs/CoveredSpans.lean) (S3) at `EffectiveDcpo.pointsFunctor` over the domains of 38.18, with the `Eff` instances `EffectiveToposModel.eff_*`.
- **Extensions.** List the oracle and other relative results in the Extensions section of the index.

**Exit:** The three declarations typecheck in `Eff`, and every sentence of each main theorem maps to a clause of them.

**Outcome.** Three modules carry S2. Each main theorem is a structure with one field for each sentence of the manuscript's statement (two for the two clauses of Theorem C, sentence 4), and a field `sigma_eq` identifying the `Σ` of `RT(K₁, K₁)` with upstream's semidecidable truth (`NativeComparison.sigmaTruth_native`). The category is upstream's `NativeExactCompletion`, which is `RT(K₁, K₁)` by definition. The dominance is `Relative.rosoliniDominance`, and `L` ranges over all classifiers of `Σ`-partial maps of `Eff`.
- [`TheoremAEff`](../EffectiveDomainTheory/MainTheorems/TheoremAEff.lean): `TheoremAEff` and `theoremA_eff`.
  - Fields: `kz_monad`, which includes the characterization of admitted ideals by their pairings (`Admitted.factors_iff`), then `maximal`, `cartesian_closed`, `algebras`, `distributive` and `finite_returns`.
  - Sentences 1–5 come from `theoremA`. Sentence 6 is `TheoremARecursion` in `Eff`, by `theoremA_recursion`; with the constructed classifier it is `Relative.theoremA_realizability`.
- [`TheoremBEff`](../EffectiveDomainTheory/MainTheorems/TheoremBEff.lean): `TheoremBEff` and `theoremB_eff`.
  - `covers`: `covEquivEffective` with its order, and the tracked covers of Theorem 26.5 with their algebraic clause and parameter substitution.
  - `completions`: the algebraic and continuous equivalences.
  - `points`: `effectivePointAdj`, `pointMonadIso` and `canonicalEquiv`, and separately `Spl(AΣ) ≃ Kar Kl(JΣ)` from `theoremA`.
  - `searchable`: `theoremB_effectiveBases` on the modest bases, with Lemma 4.4 discharging closure under finite products, and the tracked clauses of `Relative.theoremB_realizability`.
- [`TheoremCEff`](../EffectiveDomainTheory/MainTheorems/TheoremCEff.lean): `TheoremCEff`, `theoremC_eff` and the `Eff` instance of 38.18(iv).
  - `reindex`, `implement`, `quotient`: the projective route, from `Relative.theoremC_fibration`, `Relative.theoremC_operations`, `Relative.theoremC_quotient` and `Relative.theoremC_refinement` at `K₁`, with the uniform compilers of Proposition 40.2.
  - `covered_spans`: Theorems 38.4 and 38.5 in `Eff`, and `retained_covered_spans_eff`: retained covered spans over every full subcategory of effective domains, the same semantic quotient as the projective route, and tracked representatives.
  - `modest_lift`: Lemma 4.2 (`Relative.exists_modest_lift`).
  - `detection`: Proposition 20.5 and Theorem 38.18(ii).
  - `descriptions`: the raw-tree clauses of `Programs.theoremC_terms`, the uniform trackers of substitution, shifts and quotation on varying carrier families, and agreement in `Eff` (`Relative.isIso_presented`, `Relative.presented_bind`).
  - `delayed_compiler`: `Compilers.delayed_recursion` at `K₁`.
- The Extensions section of the index lists the forms that hold beyond `Eff`: any dominance, every `RT(B, A)` (so every oracle model), and every relative PCA.

Representation choices:
- **One `Σ`.** All clauses use the relative `Σ` of `RT(K₁, K₁)`, so that the generic and relative bundles apply without transport. `sigma_eq` states that it is the `Σ` of `Eff`.
- **Carrier universes.** The carriers of finite descriptions in sentence 6 are types of the universe of the carriers of `Eff`. The computational signatures of sentence 2 keep their own universes, so `TheoremCEff` has two further universe parameters.

The root build passes. The axiom audit of all constants of the library finds only `propext`, `Classical.choice` and `Quot.sound`.

### S3 — Theorem C: arbitrary covers and refinement spans

**Covers:** 27.3, 38.3–38.6, 38.18(iv), 39.1(4), 39.2. **Depends on:** S1.

- **38.3–38.4 · The total quotient.** Work at the manuscript's generality, an exact category.
  - *Spans.* For covers `q : C ↠ X` and `r : D ↠ Y`, take spans `C ←p− R −h→ D` with `p` regular epic and `rh` equalizing the kernel pair of `qp`. Use `localRepresentative` and `descends_iff` from [`InternalLogic`](../EffectiveDomainTheory/Foundations/InternalLogic.lean).
  - *Inverse on homs.* Send `f : X → Y` to `C ×_Y D`, formed from `fq` and `r`.
  - *Equivalence of spans.* Identify two spans when their outputs agree after interpretation on a common regular-epimorphic refinement. Two representatives of `f` agree on `R ×_C R′`. Conversely, epicity descends such agreement.
  - *Composition.* Prove composition by pullback over the middle name object. Use identity covers for the inverse functor, and verify reindexing by pullback pasting.
- **38.5 · The restriction category in `Eff`.**
  - *Partial spans.* Allow `p` to have a proper image `A` that is positive and saturated, and keep the kernel-pair condition on `rh`. Identify spans with equal images whose interpreted values agree on `R ×_C R′`.
  - *Recovering the partial map.* `semidecidablePredicateEquiv` in [`ExtensionalDecisions`](../EffectiveDomainTheory/Programs/ExtensionalDecisions.lean) recovers `U ↪ X` with `q*U = A`. Descend `rh` along `R ↠ U` to obtain `v : U → Y`. The inverse representative is `(C ×_X U) ×_Y D`.
  - *Composition.* For a second domain `V ↪ Y`, prove that the composite image is the pullback along `q` of `U ×_Y V ↪ X`, formed with `v`. The span `(p, p)` denotes restriction.
  - *Equations.* Transfer the equations, including equality of extents, with `partial_eq_iff` in [`PresentationEnhancement`](../EffectiveDomainTheory/Programs/PresentationEnhancement.lean). Recover the total quotient as the total part.
- **27.3, 38.6, 39.2 · Return witnesses on arbitrary covers.**
  - *Lists.* For a transition `X ⇀ Y + X`, use the cover `C_Y + C_X` and split its canonical representative into `R_Y` and `R_X`. Form the internal lists `W₀ = R_Y` and `W_{n+1} = R_X ×_{C_X} W_n`.
  - *Strata.* By induction, cover the pullback of each exact return stratum of [`FiniteReturns`](../EffectiveDomainTheory/PartialFunctions/Recursion/FiniteReturns.lean), using the actual continuation name.
  - *Iteration and feedback.* Prove that the image of the internal sum is the pulled-back iteration domain. Descend the output, then repeat the argument for feedback.
  - *Evidence.* Keep validity and equality evidence on presented carriers. Check substitution and further refinement.
- **38.18(iv), 39.1(4) · Keep the semantic arrow.** Represent a morphism over domains by a pair `(F, [s])`, with `[s]` denoting `Pt_Σ F`, following `homEquiv` in [`PresentationFibration`](../EffectiveDomainTheory/Programs/PresentationFibration.lean). For each `F`, the pullback gives a class, and common refinement makes it unique. So projection to `F` is bijective on homs. On searchable domains, `effectivePoints_map_injective` in [`RoundedSeparation`](../EffectiveDomainTheory/DomainTheory/RoundedSeparation.lean) gives the equality criterion.

The refinement lemma added in `6c36b55`, `PresOver.exists_refinement_implementation` in `TheoremC`, covers projective presentations only. It does not discharge 38.4.

**Exit:**
- The quotient works for arbitrary regular-epimorphic presentations.
- It gives tracked representatives on canonical partitioned refinements of assembly names.
- Its proof uses neither a splitting of a cover nor enough projectives.
- On projective presentations it agrees with the existing semantic quotient in `PresentationEnhancement`, by sending an implementation `h` to the span `(1, h)`.

**Outcome.** Five modules carry S3. Each generic result holds in any regular category, or any topos where iteration is involved. Its `Eff` instance is named where one exists.

- [`CoveredSpans`](../EffectiveDomainTheory/Programs/CoveredSpans.lean) covers 38.3–38.4, 38.18(iv) and 39.1(4):
  - `CovPres.den_isEquivalence` gives the total quotient on arbitrary regular-epimorphic presentations;
  - `CovPres.reindexFunctor` gives parameter pullback in slices;
  - `CovPres.isEquivalence_projComparison` compares it with the projective quotient, through `CoveredSpan.ofImplementation`, which sends `h` to `(1, h)`;
  - `CovPresOver.proj_isEquivalence` keeps the semantic arrow.
- [`PartialCoveredSpans`](../EffectiveDomainTheory/Programs/PartialCoveredSpans.lean) covers 38.5 with `PCovPres.den_isEquivalence` and `PCovPres.restriction`. The total part is `PCovPres.totalFunctor`.
- [`CoveredSpanAssemblies`](../EffectiveDomainTheory/Programs/CoveredSpanAssemblies.lean) gives tracked representatives on partitioned refinements of assembly names, together with the `EffectiveToposModel.eff_*` instances.
- [`CoveredReturns`](../EffectiveDomainTheory/Programs/CoveredReturns.lean) covers 38.6:
  - witness lists and their exact strata;
  - iteration and feedback of classes;
  - parameter pullback.

  It also gives the arbitrary-cover clause of 39.2, with `PCovPres.hom_denote_iterateHom` and `PCovPres.hom_denote_traceHom`.
- [`CoveredWitnesses`](../EffectiveDomainTheory/Realizers/CoveredWitnesses.lean) covers 27.3 with the finite-hit witness span `CovPres.represents_hits`. It also gives the tracked witness spans of 38.6.

Representation choices:
- **Parameter substitution for partial spans (38.5).** It is pullback of a representing span along the names of the substitution (`represents_restrict`), or, on classes, composition with a total class (`PCovPres.canonical_subst`). No slice partial-map classifier is built.
- **Witness lists (38.6).** `W ⊆ N × (C_X × C_Y)` is the image of the manuscript's object of composable lists. It is defined by one recursion in the power object, and it has the same source images and interpreted outputs.
- **Partitioned covers of witness objects (38.6(iv)).** These are partitioned covers of the image of `W` in `C × D`.
- **The stream in 27.3.** Lifting the semantic domain classifier to a stream through a modest stream object is Lemma 4.2, so it belongs to S4. S3 proves that the displayed hit span represents the operation on arbitrary assembly names, with exactly the pulled-back domain.

The tracked clauses use the upstream constructions `assemblyPullback` and `exists_assembly_subobject`. S4's dependency walk reaches both, and neither leads to a forbidden constant. The [choice-free audit](choice-free-audit.md) classifies `assemblyPullback` among the presentations fixed once for each object.

The root build passes. The axiom audit of all 364 declarations in the five modules finds only `propext`, `Classical.choice` and `Quot.sound`.

### S4 — Theorem C: fixed-carrier lifts without external choice

**Covers:** 4.1, 4.2, 4.7–4.8, 25.5–25.6, 26.2, 27.1–27.3, 39.1(4), 39.2. **Depends on:** S1.

- **4.1 · The dependence on external choice.** Upstream's general projectivity proof is `exists_lift_of_partitioned` in [`Topos/Projective`](https://github.com/uzum4ke/EffectiveTopos/blob/b037068f0bdd7b4e9591458f12b909f8901ad632/EffectiveTopos/Topos/Projective.lean). It passes through `Assembly.realizer` in [`Assemblies/Partitioned`](https://github.com/uzum4ke/EffectiveTopos/blob/b037068f0bdd7b4e9591458f12b909f8901ad632/EffectiveTopos/Assemblies/Partitioned.lean), which selects witnesses with `Classical.choose`. Keep that route for arbitrary fixed targets. Formalize the converse that 4.1 states: give an external surjection constant names, and a projective lift of the identity splits it.
- **4.2 · The lift by uniqueness.** Take a partitioned assembly `C`, a modest assembly cover `r : D ↠ Y` and a map `f : C → Y`.
  1. Cover `C ×_Y D` by an assembly.
  2. Compose the lifting tracker of that cover, back to the source, with the tracker of the projection to the modest target.
  3. Partitionedness makes each input realizer unique. Modesty (`Assembly.IsModest` in [`RelativeModest`](../EffectiveDomainTheory/Semidecidability/RelativeModest.lean)) makes the element realized by the output unique.
  4. Prove the resulting graph total and functional, recover its map and verify the cover equation.

  No element of a fibre is selected.
- **4.7–4.8, 27.1–27.2, 39.1(4) · Exact partial implementation.** Start from stream lifting (`exists_stream_of_map` in `RelativeModest`) and partial values ([`RelativePartialElements`](../EffectiveDomainTheory/Realizers/RelativePartialElements.lean)).
  1. Lift the classifier through the stream cover.
  2. Lift the value on the hit assembly.
  3. Run first-hit search.

  Prove termination exactly on `q⁻¹(dom f)`, and prove the value equation there. Compare with `exists_adequate` in [`RelativeEnhancement`](../EffectiveDomainTheory/Programs/RelativeEnhancement.lean), which uses projectivity.
- **27.3, 39.2 · The modest-target clauses.** S3 represents each operation on arbitrary names (`CovPres.represents_hits`, `PCovPres.hom_denote_iterateHom`, `PCovPres.hom_denote_traceHom`). Lift the semantic domain classifier of 27.3 to a stream through the modest stream object by 4.2. Lift the squares of 39.2 to modest targets in the same way.
- **25.5–25.6, 26.2 · Proof names.** For an ordinary relation, take the PER support cover of the pulled-back relation. Prove its modesty through the formula constructors. Reuse it for:
  - transport (`ProofCover.transport` in [`RelativeFormulas`](../EffectiveDomainTheory/Realizers/RelativeFormulas.lean));
  - sequent witnesses;
  - split search (`overt_iff_splitSearchPresentation` in [`RelativeEvaluator`](../EffectiveDomainTheory/Realizers/RelativeEvaluator.lean));
  - parameterized maps (`ExtArrow.exists_of_name` in [`RelativePresentationTheorem`](../EffectiveDomainTheory/Realizers/RelativePresentationTheorem.lean)).

  Keep each uniform construction separate from simultaneous selection over an external family.

**Exit:** The axiom audit cannot settle this question, because the library already depends on `Classical.choice` through Mathlib. Instead:
- Walk the transitive dependencies of each new declaration.
- Confirm that neither `Assembly.realizer` nor `exists_lift_of_partitioned` is reachable.
- Check that every remaining use of choice picks a uniquely determined witness, as unique-value comprehension does.

Record the remaining classical dependencies against the commit tested, separately from the mathematical argument.

**Outcome.** Nine modules carry S4. Statements that use the modesty of streams, numerals or tagged sums assume `[Nontrivial A]`, and `K₁` satisfies it.

- [`ModestLift`](../EffectiveDomainTheory/Semidecidability/ModestLift.lean) covers 4.1 and 4.2:
  - the converse of 4.1, `exists_section_of_partitioned_projectivity`, through the constant-name cover `constantNamedMap`;
  - the lift by uniqueness `exists_modest_lift`, with unique-value comprehension `uniqueChoice`;
  - modesty of PER covers and of `2ᴺ`, and streams for semidecidable subobjects (`ChoiceFree.exists_stream_of_semidecidable`, `ChoiceFree.semidecidable_denoteRaw_iff`).
- [`ChoiceFreeFoundation`](../EffectiveDomainTheory/Semidecidability/ChoiceFreeFoundation.lean) covers 4.7–4.8: `ChoiceFree.finiteHitClassification` with its specification and naturality, `ChoiceFree.rosoliniDominance` and `ChoiceFree.numerals_overt`.
- [`ChoiceFreeTruth`](../EffectiveDomainTheory/Semidecidability/ChoiceFreeTruth.lean) and [`ChoiceFreeCovers`](../EffectiveDomainTheory/Semidecidability/ChoiceFreeCovers.lean) reprove general lemmas whose proofs lifted by projectivity: truth functions on partitioned assemblies, numeral recursion, bit cases and joins of images of sums. ChoiceFreeCovers covers an object by the partitioned assembly of cliques of its equality, and lifts into that cover without selection.
- [`ModestProofCovers`](../EffectiveDomainTheory/Realizers/ModestProofCovers.lean) covers 25.5:
  - the PER support cover of a relation, `exists_modest_proofCover`;
  - modesty of every formula proof object, `Formula.proofCover_isModest`;
  - transport, sequent lifts and substitution comparisons from any partitioned source, hence uniform in tracked parameters.
- [`ModestSearch`](../EffectiveDomainTheory/Realizers/ModestSearch.lean) covers 25.6 with `ChoiceFree.overt_iff_splitSearchPresentation`.
- [`ModestPresentation`](../EffectiveDomainTheory/Realizers/ModestPresentation.lean) covers 26.2: operation lifts, carrier homomorphisms, proof covers and transformations, positive streams, search witnesses and axiom transformations, one lemma each.
- [`ModestPartialMaps`](../EffectiveDomainTheory/Realizers/ModestPartialMaps.lean) covers 27.1–27.3, 39.1(4) and the modest clause of 39.2:
  - externalization by Lemma 4.2, and the equivalence `ChoiceFree.ExternalPartial.isEquivalence_realizeModest`;
  - exact implementation `ChoiceFree.exists_adequate`, with first-hit search, and its parameter clause `ChoiceFree.Adequate.reindex_spans`;
  - the finite-hit witness `ChoiceFree.exists_hitWitness` and the change of representatives `ChoiceFree.hitWitness_change`;
  - the code squares `ChoiceFree.exists_iterCode` and `ChoiceFree.exists_feedbackCode`.
- [`ModestIndexLift`](../EffectiveDomainTheory/Programs/ModestIndexLift.lean) gives the index lift of 44.2 by Lemma 4.2, `ChoiceFree.exists_index_lift`.

The dependency walk is [`scripts/ChoiceWalk.lean`](../scripts/ChoiceWalk.lean), and [`docs/choice-free-audit.md`](choice-free-audit.md) records its result:
- **Roots.** The walk starts from all 200 declarations of the nine modules. It leaves out the converse of 4.1, which uses projectivity on purpose.
- **Result.** Neither `Assembly.realizer` nor either `exists_lift_of_partitioned` is reachable.
- **Substitutions.** Eleven general lemmas have projective proofs. The walk follows their choice-free proofs instead, and checks each pair by `rfl`. Three of the choice-free proofs assume `[Nontrivial A]`. The walk checks that every root reaching them assumes it too.
- **Frontier.** Upstream's exponentials choose functions by a projective lift. Section 2 takes this structure of `Eff` as background, so the walk records those two constants and does not enter them. They are reached by 23 roots.
- **Remaining choice.** The other 94 constants that apply a choice operator pick either a uniquely determined value or one witness of one proposition. None is indexed by the elements of a carrier.

Representation choices:
- **Nondegenerate algebra.** Three roots need `[Nontrivial A]` only through a substituted lemma, and state it explicitly: `realizeModest_essSurj`, `exists_relProof` and `ExtArrow.exists_relProof_of_name`.
- **Simultaneous selection (26.2).** Each lemma constructs one witness. Selecting one witness for every member of the external families of a theory remains in `Relative.extData` and `Relative.exists_arrow_of_names`, as the remark distinguishes.

The root build passes. The axiom audit of all constants of the library finds only `propext`, `Classical.choice` and `Quot.sound`.

### S5 — Tracked assemblies, exposure and recursion

**Covers:** 38.11–38.17, 41.2, 42.3. **Depends on:** S1.

- **38.11–38.16 · The P-category of tracked assemblies, before extensional equality.** The current `ImplementedMap` in [`RelativeCompilers`](../EffectiveDomainTheory/Programs/RelativeCompilers.lean) keeps a code evaluated on a designated name.
  - *Arrows.* Define arrows `(f, r)` satisfying the tracking law for every `a ⊩_X x`. Set `(f, r) ∼ (g, s)` when `f = g`.
  - *Exposure.* Use upstream's `partitionedCover` for the object of realized pairs, and define `Q(f, r)(x, a) = (f(x), ra)`.
  - *Laws.* Prove:
    - identity and composition;
    - reflection of `∼`;
    - P-naturality of the projection and duplication;
    - the comonad equations;
    - the chosen product and terminal comparisons;
    - quotation.
  - *Covers.* Identify the PER support cover, and prove compatibility with refinement.
- **38.15 · The test case.** Take the singleton realized by every numeral. The constant-zero and constant-one trackers have the same underlying map but different exposed maps. This rules out defining `Q` on the quotient by `∼`. Prove the terminal comparison with the chosen single-realizer terminal object.
- **38.17 · Implemented presentations with trackers.** `ImplementedPresentation` in [`PresentationEnhancement`](../EffectiveDomainTheory/Programs/PresentationEnhancement.lean) keeps name maps but no trackers. Retain each carrier map with its tracker as an arrow of `TrAsm`, and restate `Relative.exists_implementedPresentation` in [`RelativeEnhancement`](../EffectiveDomainTheory/Programs/RelativeEnhancement.lean) with it.
- **41.2, 42.3 · Exposure through the program cover.**
  - *The isomorphism.* Start from the program PER (`programNames_realizes_iff` in [`NumericalNames`](../EffectiveDomainTheory/Programs/NumericalNames.lean)). Prove that `e ↦ (q(e), e)` is a tracked isomorphism `ℕ ≅ Q(PC)` over `PC`, translating numeral representations explicitly.
  - *No section.* A section of the counit would decide equality by comparing indices. Testing equality with bottom would then separate bottom from the constant-zero function. That contradicts intrinsic Rice (`decision_computation` in [`IntrinsicHalting`](../EffectiveDomainTheory/PartialFunctions/IntrinsicHalting.lean)).
  - *Distinct exposures.* Compile two wrappers that behave like the input code. Take the second when the first equals the input, and the first otherwise. This padding map and the identity track the same map but have different exposures.
  - *Recursion.* Transport numerical recursion (`exists_recursion` in [`NumericalHalting`](../EffectiveDomainTheory/Programs/NumericalHalting.lean)) to `y ∼ h ∘ Q(y) ∘ m₀`, uniformly in the retained tracker and the supplied parameter names.

**Exit:**
- Each clause of 38.14 and of 38.16 (i)–(iii) is a declaration.
- 38.15 is proved.
- 41.2 and 42.3 hold in `Eff`.

**Outcome.** Three modules carry S5. The tracked category is built over every relative combinatory algebra, so it holds in every `RT(B, A)`, and `Eff` is `RT(K₁, K₁)`. The statements about the program cover hold for every register realization, and the section `NativeComparison` of `ProgramCoverExposure` instantiates them in `Eff` at `NativeComparison.registerRealization`.
- [`TrackedAssemblies`](../EffectiveDomainTheory/Programs/TrackedAssemblies.lean) covers 38.11–38.15:
  - arrows `Relative.TrArrow`, with `∼` the equality of carrier maps, and `Relative.Exposure`, which reflects `∼` and need not preserve it;
  - the chosen terminal `Relative.terminalStar` with the unique realizer `0`, and the product, associator, symmetry and unitor trackers;
  - `Relative.exposed`, `Relative.expose`, the counit and the duplication; `Relative.realizerExposure`, naturality, the comonad equations, `m_{X,Y}` and `m₀` with their coherence, product beta and eta and terminal uniqueness up to `≡_Q`, and `Relative.quotation`;
  - the test case: `Assembly.unit` is terminal up to `∼`, its exposure has one point for each realizer (`Relative.exposedUnitEquiv`), and the constant-zero and constant-one trackers of its identity have different exposures.
- [`ExposedPresentations`](../EffectiveDomainTheory/Programs/ExposedPresentations.lean) covers 38.16, 38.17 and the remark `Q C ≅ C` for partitioned `C`:
  - (i) `Relative.exposedPerIso`, with the counit as the name cover of `P_ρ`;
  - (ii) the exposed implementation square `Relative.expose_implements`;
  - (iii) refinements, parameter pullback followed by projective refinement, and the category of tracked presentations modulo semantic equality, equivalent to the semantic category (`Relative.trSemFunctor_isEquivalence`) and to the quotient of the presentation fibration (`Relative.trPresComparison_isEquivalence`), also on a full subcategory (`Relative.trackedSemanticEquivalence`);
  - 38.17: `Relative.TrackedImplementation` retains the carrier map and tracker of every total and partial operation, `Relative.exists_trPartial` implements partial operations with exactly the pulled-back domain, and `Relative.exists_trackedImplementation` restates `Relative.exists_implementedPresentation`;
  - `Relative.partitionedExpose` for `Q C ≅ C`.
- [`ProgramCoverExposure`](../EffectiveDomainTheory/Programs/ProgramCoverExposure.lean) covers 41.2 and 42.3:
  - `Relative.pcAssembly`, the PER presentation of `PC` with `Relative.programCodeCover_presents`, the tracked isomorphism `Relative.programExposeIso` and `ε ν = q`;
  - no section of the counit (`Relative.not_exists_section_counit`) and the padding map with distinct exposures (`Relative.exists_padding_exposure`);
  - the fixed point (42.1), uniform in the retained tracker (`Relative.intensional_recursion`);
  - the last sentence for every construction of the theorem: `Relative.intensional_recursion_param` for the fixed point, `Relative.fixedPoint_param` for total transformers, and `Relative.recursion_param` for (42.2).

Representation choices:
- **Pair order.** Upstream's `Assembly.partitionedCover` writes the elements of `Q X` as `(a, x)`, with the realizer first. The manuscript writes `(x, a)`.
- **No-section proof.** The manuscript compares `j x` with `j ⊥`, a nonconstant decision `PC → 2`, against Theorem 36.2. The proof reads this decision on program indices, as the decidable extensional set `{e | g e = g e₀}`, and applies Theorem 44.1. That theorem is the descent of such a decision along `q` (Proposition 39.3) followed by Theorem 36.2, so the contradiction is the same.
- **Parameter names.** Supplied parameter names of a partitioned `W` are its unique realizers. In the register setting the algebra is over `ℕ`, so a name is a number and enters the index computation directly.

The root build passes. The axiom audit of all constants of the library finds only `propext`, `Classical.choice` and `Quot.sound`.

### S6 — Syntax and semantics of partial values

**Covers:** 40.3–40.8. **Depends on:** S1.

- **40.3–40.4 · The substitution monad `Syn`.** Extend raw substitution (`subst_subst` in [`FiniteTrees`](../EffectiveDomainTheory/Programs/FiniteTrees.lean)) and typed quotation (`quote_tracked` in [`TypedTrees`](../EffectiveDomainTheory/Programs/TypedTrees.lean)) to varying families of variable carriers, keeping literals fixed.
  - Prove functorial relabelling, variable insertion, flattening, naturality and the monad laws.
  - Construct the monad on partitioned assembly families.
  - Compare it with the internal monad in `Eff`, keeping the uniform trackers.
- **40.5–40.8 · The algebra comparison.** Extend typed interpretation ([`TreeInterpretation`](../EffectiveDomainTheory/Programs/TreeInterpretation.lean)) to `α_X : Syn(L X) → L X`, where `L` classifies Σ-partial maps.
  - *Primitives.* Interpret a primitive `o` by `μ^L ∘ L(o) ∘ seq`, including the nullary case.
  - *Laws.* Prove the algebra and substitution laws by induction on trees.
  - *Adequacy.* Naturality of sequencing and multiplication carries the primitive adequacy square through each constructor, giving `Lq ∘ α_C = α_X ∘ Syn(Lq)`.
  - *Environments.* Prove the induced equality on all partial environments, including undefined inputs. It must hold under common refinement and under change of parameter.

**Exit:** The monad laws, (40.2), (40.3) and (40.4) hold as equalities of partial results, including extents. Each also holds in a parameter context.

**Outcome.** Nine modules carry S6. The tree monad is proved twice: on the carriers of partitioned assembly families, with uniform trackers, and in `RT(B, A)` as a construction of the finite trees by their clauses and the uniqueness of tree recursion. `Eff` is `RT(K₁, K₁)`. The interpretation of descriptions is proved for every such construction in a regular category with a dominance-classified lifting, and then stated for the trees of `RT(B, A)` with the Rosolini dominance.
- [`SubstitutionMonad`](../EffectiveDomainTheory/Programs/SubstitutionMonad.lean) covers 40.3 and the first sentence of 40.4:
  - `Syn`, `Syns`, relabelling `Syn.map`, variable insertion `Syn.var`, substitution `Syn.bind` and flattening `Syn.join`, with naturality and the monad laws;
  - names: a tree is named by its raw encoding `Syn.toRaw`, with the carrier labels kept in the tree (`name_synVar`, `name_synLit`, `name_synNode`);
  - the monad on partitioned assembly families (`NamedFamily`, `NamedFamily.syn`, `synMonad`);
  - trackers uniform in the sorts: `uniformlyTracked_var`, `uniformlyTracked_map`, `uniformlyTracked_bind`, `uniformlyTracked_join`, `uniformlyTracked_shift`; the constructors `tracked_synLit`, `tracked_synNode`; quotation `tracked_synQuote`.
- [`SyntaxFolds`](../EffectiveDomainTheory/Programs/SyntaxFolds.lean): tree recursion `Syn.foldM` into any model, with one tracker for all sorts (`uniformlyTracked_foldM`) and a tracker at every sort (`Relative.tracked_foldM`), and from it `Relative.tracked_synBind` and `Relative.tracked_synMap`.
- [`TermAlgebras`](../EffectiveDomainTheory/Programs/TermAlgebras.lean): what a construction of the finite trees in a category provides (`TermAlgebra`: constructors and unique tree recursion), and the monad on families derived from it, with substitution and recursion in a parameter context (`pfold`, `pbind`) and their change of parameter.
- [`ChainQuotients`](../EffectiveDomainTheory/Programs/ChainQuotients.lean): the quotient of a named carrier by chains of tracked steps, as the coequalizer of the steps, also in a context.
- [`SyntaxEff`](../EffectiveDomainTheory/Programs/SyntaxEff.lean) covers the second sentence of 40.4:
  - the trees of an arbitrary family in `RT(B, A)` as the chain quotient of the names of trees over a name presentation, with constructors `Relative.varAt`, `Relative.litAt`, `Relative.nodeAt`;
  - the internal induction principle `Relative.names_syn_ext`, tree recursion `Relative.exists_fold` and its uniqueness `Relative.tree_ext`, assembled as `Relative.termAlgebra`;
  - agreement on the presented trees: `Relative.presented` is an isomorphism (`Relative.isIso_presented`) carrying the constructors, relabelling, substitution and flattening to those of `SubstitutionMonad`.
- [`PartialInterpretation`](../EffectiveDomainTheory/Programs/PartialInterpretation.lean) covers 40.5 and 40.6: `seq`, `o♯` (40.1), `PartialSemantics`, `α_X`, (40.2), (40.3) with extents, and both in a parameter context.
- [`TermInterpretation`](../EffectiveDomainTheory/Programs/TermInterpretation.lean) covers 40.7: (40.4), equal domains and values, substitution, and the square in a context with its change of parameter.
- [`RefinementInvariance`](../EffectiveDomainTheory/Programs/RefinementInvariance.lean) covers 40.8: (40.5) with domains, substitution, further refinement, parameter change and its coherence, and in `RT(B, A)` the partitioned projective common refinements with paired primitive implementations lifted by first-hit search (`Relative.invariance_under_refinement`).
- [`TermsEff`](../EffectiveDomainTheory/Programs/TermsEff.lean) states 40.4–40.8 for the trees of `RT(B, A)`: `Relative.effMonad`, `Relative.interp_eff`, `Relative.eval_bind_eff`, `Relative.interp_square_eff`, `Relative.invariance_under_refinement_eff`.

Representation choices:
- **Trees in `Eff`.** The proof of 40.4 says the internal construction has the same clauses and equations. `SyntaxEff` builds the trees of a family `Y` from a presentation `Names(V) ↠ Y` by names, and proves the clauses and unique recursion. Any two such constructions are isomorphic by uniqueness of recursion, so the chosen presentation does not matter. On presented families `Names(X)` the comparison `Relative.isIso_presented` is the manuscript's encoding and decoding.
- **Steps.** Two names of trees present the same tree when a chain of tracked steps joins them. A step is a tree whose leaves name equalities of variables. Reversal and reflexivity of steps come from the presentation, so a step is again a tree.
- **Parameter contexts.** A parameter is a product factor `Γ × -`. This is the slice construction over `Γ`, since pullback preserves the tree clauses.

The root build passes. The axiom audit of all constants of the library finds only `propext`, `Classical.choice` and `Quot.sound`.

### S7 — Descent and temporal structure

**Covers:** 34.15–34.16, 38.9–38.10. **Depends on:** S1.

- **38.9–38.10 · Descent and forms.**
  - *Objects.* Extend descent of maps (`descends_iff` in `PresentationFibration`) to objects with cocycle data. Quotient by the induced equivalence relation, then recover the original object by pullback.
  - *Diagrams.* Descend finite diagrams with their domain monos, value maps and equations.
  - *Forms.* Work in the slice over `X`, with `G = Aut_X(C)`. Compare a form `C′` with `Iso_X(C, C′)`, and a right `G`-torsor `T` with `T ×^G C`. Check both inverse comparisons after trivialization, then descend them.
  - *Signatures.* For a signature, take the automorphisms that preserve the whole diagram.
- **34.15–34.16 · Representing the indexed homs.**
  - *Existing pieces.* Keep [`LaterFunctor`](../EffectiveDomainTheory/PartialFunctions/Guarded/LaterFunctor.lean), its dependent-product description ([`LaterDependentProduct`](../EffectiveDomainTheory/PartialFunctions/Guarded/LaterDependentProduct.lean)) and guarded uniqueness (`guarded_existsUnique` in [`GuardedRecursion`](../EffectiveDomainTheory/PartialFunctions/Guarded/GuardedRecursion.lean)).
  - *The adjunction.* Construct `Prior ⊣ ▷` by stage shift.
  - *Representing.* In the slice, use `R_X(H) = X ×_{▷ Prior X} ▷H` along the unit. Prove that `R_X(B^A)` represents the displayed homs, naturally in `Y → X`.
  - *Recoveries.* Recover:
    - the identity interpretation at `1`;
    - `▷` as the object of indexed global elements;
    - `next` as the transpose of adjacent restriction.

**Exit:** Every clause of 34.16 and of 38.9–38.10 is a declaration in `Eff`.

**Outcome.** Thirteen modules carry S7. Each result is proved for a Barr-exact category or a topos (the forms also use cartesian closure and the representation `ρ` of subobjects), and stated in `Eff = RT(K₁, K₁)`, where every epimorphism is regular (`Relative.isRegularEpi_eff`).
- [`IndexedTheories`](../EffectiveDomainTheory/PartialFunctions/Guarded/IndexedTheories.lean) gives the indexed terminology that 34.15 cites (Ramesh, Definitions 1.18, 1.19, 2.1 and 2.8):
  - indexed categories are Mathlib pseudofunctors;
  - the self-indexings `selfIndexing` and `selfIndexingAlong Φ`, and the indexed functor `pullbackTrans p` of `X ↦ p_X*`;
  - `IsIndexedLex`, `IsLocallyRepresentable` and `PreIntrospectiveTheory`, with `IsLocallyIntrospective`, the global interpretation and the name map;
  - a left adjoint `Φ ⊣ G` with slice exponentials represents the indexed homs of `selfIndexingAlong Φ` (`representableBy`).
- [`PriorLater`](../EffectiveDomainTheory/PartialFunctions/Guarded/PriorLater.lean): `Prior`, the restriction `p_A` (`InverseDiagram.priorP`), `Prior ⊣ ▷` by stage shift (`InverseDiagram.priorLaterAdj`), the transpose of `p_A` is `next_A`, and `Prior 1 = 1`.
- [`SliceExponentials`](../EffectiveDomainTheory/PartialFunctions/Guarded/SliceExponentials.lean): exponentials in every slice of `Seq(E)`, by compatible families of partial maps over each point (`InverseDiagram.Slice.expAdj`, `InverseDiagram.Slice.locallyCartesianClosed`).
- [`TemporalTheory`](../EffectiveDomainTheory/PartialFunctions/Guarded/TemporalTheory.lean) covers 34.15 and 34.16:
  - the temporal theory `C(X) = T/Prior X`, `F_X = p_X*` (`InverseDiagram.temporalTheory`);
  - `R_X(Bᴬ)` represents the displayed homs naturally in `Y → X` (`InverseDiagram.displayedHomRepresentableBy`);
  - the global interpretation is the identity, `▷A` is the object of indexed global elements, and the name map is `next_A`;
  - the guarded clauses already proved;
  - `InverseDiagram.TemporalTheorem` collects the clauses.
- [`TemporalEff`](../EffectiveDomainTheory/PartialFunctions/Guarded/TemporalEff.lean): `Relative.temporalTheory_eff` and `Relative.temporalTheorem_eff`, over every object of `Eff`.
- [`PresentationDescent`](../EffectiveDomainTheory/Programs/PresentationDescent.lean) covers 38.9 for a regular epimorphism `e : U ↠ X` of a Barr-exact category:
  - descent data are Mathlib's `Pseudofunctor.DescentData` for the self-indexing. On generalized elements the descent isomorphism is a transport `θ_{u,v}` with the identity and cocycle equations;
  - the object is recovered as the exact quotient of the induced equivalence relation (`Indexed.Descent.quot`, `Indexed.Descent.descendedIso`);
  - pullback is an equivalence onto descent data, also in the literal form with one isomorphism between the two pullbacks to `U ×_X U` (`Indexed.Descent.equivalence`, `Indexed.Descent.equivalence'`);
  - the same for presentations, and for diagrams of names and interpretation maps of any shape (`Indexed.Descent.presEquivalence`, `Indexed.Descent.diagramEquivalence`);
  - domain monos descend (`Indexed.Descent.mono_descended_span`).
- [`PresentationStack`](../EffectiveDomainTheory/Programs/PresentationStack.lean): the groupoids of presentations and invertible translations form a stack for the coverage by single epimorphisms (`Indexed.PresStack.presGroupoids_isStack`). `Indexed.PresStack.PresentationDescent` collects the clauses of 38.9.
- [`DescentEff`](../EffectiveDomainTheory/Programs/DescentEff.lean): `Relative.presentationDescent_eff`, `Relative.presGroupoids_isStack_eff`.
- [`FormsIsom`](../EffectiveDomainTheory/Programs/FormsIsom.lean):
  - parametrized isomorphisms `PIso Z A B` over a stage `Z`;
  - `Isom_X(A, B)` as the equalizer of `uv = id` and `vu = id` inside `Bᴬ ×_X Aᴮ`, which represents them (`Forms.isomEquiv`);
  - `Aut_X(C)` as an internal group (`GrpObj`) by representability. Either projection to `Cᶜ` is monic, and the first identifies it with the invertible endomorphisms (`Forms.factors_autObj_iff`);
  - the same for diagrams: `DIsom_X(D, D′)` inside the product of the sortwise `Isom` objects, and the group `DAut_X(D)` of the whole diagram.
- [`FormsTwist`](../EffectiveDomainTheory/Programs/FormsTwist.lean):
  - right torsors: an epimorphism `T ↠ X` whose shear map `(t, g) ↦ (t, tg)` is an isomorphism. Every map of torsors is invertible;
  - left actions, and `T ×^G A` as the exact quotient of the orbit relation of `(t, a)g = (tg, g⁻¹a)` (`Forms.Twist.twistObj`, `Forms.Twist.π_smul`);
  - the local identification `T ×_X A ≅ T ×_X (T ×^G A)` over `T` (`Forms.Twist.localIso`);
  - isomorphisms and monos of twisted maps are checked after the cover `T`.
- [`PresentationForms`](../EffectiveDomainTheory/Programs/PresentationForms.lean) covers 38.10 for one presentation:
  - forms: presentations `C′ ↠ X` with `U ×_X C ≅ U ×_X C′` over `U` for some cover `U ↠ X` (`Forms.LocallyIso`, `Forms.IsForm`);
  - the associated presentation `C_T` is a form (`Forms.isForm_twistForm`);
  - `Isom_X(C, C′)` is a torsor with `φg = φ ∘ g` (`Forms.isomTorsor`);
  - evaluation descends to an isomorphism `T ×^G C ≅ C′` over `X` (`Forms.isIso_evalDesc`, `Forms.evalIso_hom_w`);
  - `t ↦ (c ↦ [t, c])` identifies a torsor with the isomorphism torsor of its form (`Forms.tautological`);
  - the equivalence of groupoids `Core (RightTorsor (Aut_X C)) ≌ Core (Forms C)` (`Forms.formsEquivalence`).
- [`SignatureForms`](../EffectiveDomainTheory/Programs/SignatureForms.lean) covers clause (iv), for a displayed finite implemented signature, a finite diagram `D : J ⥤ 𝒯/X` of sorts, partial domains, domain monos and interpretation maps:
  - `DAut_X(D)` acts on every sort, and every displayed arrow is equivariant;
  - `DAut_X(D)` embeds in the product of the sort-automorphism groups when every object maps by a displayed mono into a sort (`Forms.mono_sortRestrict`);
  - twisting every sort by one torsor gives a form (`Forms.twistDiagram`), which keeps the domain monos;
  - every form keeps the presented sorts and the partial domains (`Forms.isRegularEpi_of_dlocallyIso`, `Forms.mono_of_dlocallyIso`);
  - evaluation is a natural isomorphism of diagrams, so the interpretation and domain equations hold (`Forms.devalIso`);
  - the equivalence `Core (RightTorsor (DAut_X D)) ≌ Core (DForms D)` (`Forms.dformsEquivalence`);
  - `Forms.FormsClassification` collects the clauses of 38.10, proved by `Forms.formsClassification`.
- [`FormsEff`](../EffectiveDomainTheory/Programs/FormsEff.lean): `Relative.formsClassification_eff`, for every presentation `C ↠ X` of `Eff`.

Representation choices:
- **Elements.** Statements about `G`, torsors and actions use generalized elements over a stage `Z`. Equalities of maps out of `A ×_X Z` are checked on elements.
- **The torsor carrier.** The isomorphism torsor of a diagram has carrier `Forms.DIsomT`, an opaque copy of `DIsom_X(D, D′)` with `Forms.disomTIso` between them. Without it the kernel computes the equalizer each time it compares the two names, and the checks exceed the heartbeat budget.
- **Forms of a signature.** A form is a diagram locally isomorphic to `D`. Its presented sorts stay presentations and its domain arrows stay monos, so these conditions need not be imposed separately.

The root build passes (4515 jobs). Every identifier of the index resolves. The axiom audit of all constants of the library finds only `propext`, `Classical.choice` and `Quot.sound`.

### S8 — Effective-topos statements in place of results in sets

**Covers:** 16.3, 16.6, 19.4, 19.13, 20.4, 31.1, 31.4, the remark after 20.2, and every index row whose model is `Set`, `one-element` or `external`. **Depends on:** S1.

The earlier manuscript proved several examples and remarks in sets, where Σ = Ω. This manuscript states them in `Eff`. Keep the results in sets as extensions, and prove each statement in `Eff`.

- **16.3 and 31.4.** On discrete `2`, compare the Σ-constant tests with all Σ-valued tests, and compute both effective-point objects.
  - The predicate `[b = 1]` is not the restriction of any constant observation.
  - This also shows that the identity from the constant structure to the full structure does not preserve observations.
  - Compare with [`ObservationInformation`](../EffectiveDomainTheory/DomainTheory/ObservationInformation.lean) and [`RestrictionNotOnto`](../EffectiveDomainTheory/Extensions/RestrictionNotOnto.lean).
- **16.6.** Reuse the order of `twoChainDcpo` in [`SetDcpos`](../EffectiveDomainTheory/Extensions/SetDcpos.lean).
  1. For the two-chain order `D₀`, apply the double-negation sheaf reflection to each parameterized ideal of `∇D₀`.
  2. Take its supremum in sets and transpose back.
  3. Prove upper-boundedness and leastness with the reflected order relation.
  4. Test way-below at the top with the two chains. Only bottom passes both tests.
  5. Equip the internal dcpo with the constant observations.
- **19.4.** Extend `coHalting_not_overt` in [`RelativeCountable`](../EffectiveDomainTheory/Realizers/RelativeCountable.lean) to rule out every searchable presentation of the discrete nonhalting object. Every rounded ideal locally contains a basis element whose basic point lies below it, and discreteness forces equality. So the basic-point map is regular epic, and it would transfer overtness.
- **19.13.** For an external real `α`, form the rounded ideal `I_α` as the regular image of the partitioned assembly `C_α = {(q, r) : q < r < α}`. It is a global element of `D` with support `{q : q < α}`. When the lower cut of `α` is not c.e., `I_α` does not factor through `Pt D`, by 19.12. Such `α` exist because there are only countably many programs.
- **31.1.** On `Ω`, compare the constant observations with the Sierpiński observations. Suppose the naturality square for the terminal map were cartesian. It would identify Σ with Ω, which would make nonhalting semidecidable, contrary to 42.2. Pair this with the positive result 15.4 (S9).
- **20.4.** [`RedundantBases`](../EffectiveDomainTheory/Extensions/RedundantBases.lean) shows in sets that, for a redundant presentation, `r(b) ≪ I` need not imply `I(b)`. The witness is finite: two basis elements, with every row `{false}`. Prove it in `Eff`, or prove it in the generic interface together with its `Eff` instance.
- **The remark after Proposition 20.2.** [`UnpresentedAlgebraic`](../EffectiveDomainTheory/Extensions/UnpresentedAlgebraic.lean) argues in sets (σ = ⊤) that an effective algebraic object need not have the algebraic searchable presentation. Example 19.4 gives the `Eff` witness. The discrete nonhalting object is algebraic, since every element is compact, and it has no searchable presentation at all. Record that as the `Eff` proof.
- **The sweep.** Fix any index row that matches either description below:
  - its Model column reads `Set`, `one-element` or `external`;
  - the manuscript states it internally but Lean proves it only on global elements or external hom-sets. Internal statements include an isomorphism of objects, an internally enriched adjunction and uniformity in parameters.

  Either prove the internal `Eff` statement, or move the result to Extensions if the manuscript has no counterpart. The earlier descriptions of the model in sets (`SetModel`) and the one-element algebra (`Relative.unitPCA`, `TransportFailure`) are expected to move to Extensions.

**Exit:** No index row relies on the model in sets or on the one-element algebra for a statement of the manuscript. Those results appear under Extensions.

**Outcome.** Seven modules carry S8. Each construction is proved generically: for a dominance Σ with `⊥ ∈ Σ` and a nondegenerate global context, in every realizability topos over an absolute relative PCA, or for every register realization. [`ObservationExamplesEff`](../EffectiveDomainTheory/DomainTheory/ObservationExamplesEff.lean) then states each one in `Eff = RT(K₁, K₁)`. There Σ is `sigmaTruth K₁`, the semidecidable truth values (`NativeComparison.sigmaTruth_native`), with `⊥ ∈ Σ` (`Relative.bot_mem_sigma`) and a nondegenerate global context (`Relative.not_degenerate_eff`).
- [`SigmaConstants`](../EffectiveDomainTheory/DomainTheory/SigmaConstants.lean): the Σ-constant tests on an Ω-category with a global point.
  - The tests are the image of `Σ ↪ Ω ↪ Ω^P` (`Upper.constLocus`). A test is Σ-constant exactly when it is positive and agrees with its value at the point (`Upper.factors_constLocus_iff`).
  - They form an observation structure (`Upper.constLocus_isObservation`), and every point is effective for them (`ObservedDcpo.sigmaConstant`, `ObservedDcpo.sigmaConstant_points`).
- [`DiscreteObservations`](../EffectiveDomainTheory/DomainTheory/DiscreteObservations.lean) covers 16.3, 31.4, 19.4 and the remark after 20.2:
  - a discrete dcpo is the free algebra on its object, so it is algebraic, and way-below on it is equality (`DiscreteDcpo.isAlgebraic`, `DiscreteDcpo.wayBelow_iff`);
  - 16.3 on discrete `2`: both observation structures (`DiscreteDcpo.two`, `DiscreteDcpo.twoConstant`) make every point effective (`DiscreteDcpo.two_points`). The effective identity between them is an isomorphism of effective-point algebras (`DiscreteDcpo.isIso_pointComparison_twoToConstant`). Its inverse is not effective (`DiscreteDcpo.not_exists_constantToTwo`), because the inverse image of `[b = 1]` is not constant (`DiscreteDcpo.oneUpper_not_const`);
  - 31.4: `R_D` misses `b ↦ [b = 1]` (`DiscreteDcpo.not_factors_image_restrictObs`, `DiscreteDcpo.not_exists_restrictObs_eq`);
  - 19.4: an overt subobject of an object with Σ-classified equality is Σ-classified by `e ↦ ∃ a. [a = e]` (`DiscreteDcpo.admissible_mk_of_overt`). In a rounded presentation of a discrete dcpo the basic-family map is regular epic (`DiscreteDcpo.isRegularEpi_basic`), so a non-overt discrete dcpo has no searchable presentation (`DiscreteDcpo.not_presented`);
  - after 20.2: such a dcpo, observed by `Σ^A`, is not the completion of a searchable algebraic presentation (`DiscreteDcpo.not_iso_algebraic`).
- [`TruthObservations`](../EffectiveDomainTheory/PartialFunctions/TruthObservations.lean) covers 31.1:
  - the constant structure `D₀` on `Ω` has `Pt D₀ = Ω` (`ObservedDcpo.truthConstant_points`), against `Pt Sier = Σ`;
  - the identity predicate is not constant (`Truth.holdsPredicate_not_const`), so the structures differ (`ObservedDcpo.truthConstant_obs_ne`);
  - the naturality square of `Sier → 1` is not a pullback when `Σ ↪ Ω` is not iso (`ObservedDcpo.not_isPullback_sierpinski`).
- [`RedundantTwo`](../EffectiveDomainTheory/DomainTheory/RedundantTwo.lean) covers 20.4. The two-element presentation with every row `↓0` is searchable when `2` is overt (`RedundantTwo.isEffective`). Its only rounded ideal is way below itself, while `1` is not a member (`RedundantTwo.converse_fails`), so it is not exact (`RedundantTwo.not_isExact`).
- [`NablaDcpos`](../EffectiveDomainTheory/DomainTheory/NablaDcpos.lean) covers 16.6:
  - for an ordered set `D` with directed suprema, `∇D` is an internal dcpo (`Nabla.dcpo`). The reflected ideal of a global ideal is the set of values of its global members (`Nabla.members`), and its supremum is transposed back (`Nabla.supMap`, `Nabla.supMap_adj`);
  - for the two-chain `D₀`, each chain ideal has supremum `1` (`Nabla.side_sup`), `⇓1 = {0}` in every context (`Nabla.wayBelow_top_iff`), and `∇D₀` is not continuous (`Nabla.not_isContinuous`);
  - with the Σ-constant observations it is an effective dcpo (`Nabla.nablaObserved`).
- [`LowerRealGlobals`](../EffectiveDomainTheory/DomainTheory/LowerRealGlobals.lean) covers 19.13, second sentence:
  - for an external real `α`, the rounded ideal `I_α` (`Relative.belowFamily`) gives a global element of `D` with rational support `{q : q < α}` (`Relative.lowerRealPoint`, `Relative.mem_lowerRealPoint`);
  - by 19.13(i) it does not factor through `Pt D` when that set is not c.e. (`Relative.not_factors_ratPoints`). Such `α ∈ [0, 1]` exist by countability (`Relative.exists_not_ratCE`).
- [`ObservationExamplesEff`](../EffectiveDomainTheory/DomainTheory/ObservationExamplesEff.lean) states every item in `Eff` (the `Relative.*_eff` declarations).
  - As the manuscript argues, both negative facts come from Corollary 42.2 (`Relative.neg_diagonalHalting_not_admissible`). These are that `Σ ↪ Ω` is not an isomorphism (`Relative.sigma_arrow_not_iso_eff`) and that `A = {e : N | ¬K(e)}` is not Σ-overt (`Relative.nonhalting_not_overt_eff`).
  - Overtness of `2` comes from the model principles of `Eff` (`Relative.two_overt_eff`).

Representation choices:
- **The sheaf reflection.** 16.6 uses `Γ ⊣ ∇` (`RealizabilityObject.globalAdjunction`). Upstream's double-negation sheafification is `Γ ⋙ ∇`.
- **Diagonal halting.** In 19.4 and 31.1, `K` is the diagonal halting predicate `H(e, e)` of the register realization of `Eff`, the predicate of Theorem 42.1. `A` is its negation `Truth.neg`, a subobject of the numerals of `Eff`. The comparison with `rawSubset coHalting` (Example 28.1) planned above is not needed.
- **The ideal `I_α`.** `I_α` is the union of the rays below the codes `r < α`, which is the regular image of `C_α → ℚ` with `C_α` presented by codes of its second coordinate.

The sweep: no statement row has model `Set` or `one-element`. The six `external` rows (41.3, the external clause of 42.1, the third clause of 42.3, 43.1, 43.2, and (43.1)) are statements that the manuscript makes about program indices and partial computable functions. They stay external. 4.9 is open for S9. The earlier results in sets are listed under Extensions, *The model in sets*.

The root build passes (5497 jobs). Every identifier of the index resolves, apart from notation and four upstream declarations in modules that the root does not import, which the index lists. The axiom audit of all constants of the library finds only `propext`, `Classical.choice` and `Quot.sound`.

### S9 — Smaller comparisons

**Covers:** the rows below. **Depends on:** S1.

| Items | Work |
| --- | --- |
| 2.3, 6.2, 6.4 | Package the factorization `factors_iff_arrow` in `InternalLogic` as `Σ_m ⊣ m*` for a mono `m`. Prove full faithfulness, maximality of the counit and coherent pasting. Apply the result to the maximal positive domain of each quantifier. Complete the pullback, composition and cover laws for relative compactness, alongside those for overtness in [`Overtness`](../EffectiveDomainTheory/Semidecidability/Overtness.lean). Define the universal quantifier restricted to positive maps, and prove its Beck–Chevalley equation (6.2). |
| 5.4 | Name the restriction category `Par(E)` of partial maps with arbitrary mono domains in `Eff`. Instantiate `PartialMapClassifier.restriction` in [`Restriction`](../EffectiveDomainTheory/Semidecidability/Restriction.lean) at σ = ⊤, through upstream `Partiality.all_isDominance` and `PartialSingleton.classifier`. |
| 6.5–6.6 | Transfer finite-subset conjunction ([`FiniteQuantifiers`](../EffectiveDomainTheory/Foundations/FiniteQuantifiers.lean)) to the internal family `Fin(n)`, with `n` varying over the base. Prove positivity for both quantifiers. Iterate the projection laws for finite products and dependent sums. |
| 5.3, 33.1 | Compare classified partiality ([`PartialMapClassifier`](../EffectiveDomainTheory/Semidecidability/PartialMapClassifier.lean)) with the option calculation in sets. An extent-preserving option representation would decide every semidecidable extent, including diagonal halting. Prove the output test by existential quantification over the domain witness. Show that substitution has the composite extent (5.2), and that it agrees with the observed calculation (`mem_diamondUp` in [`PredicateTransformers`](../EffectiveDomainTheory/PartialFunctions/PredicateTransformers.lean)). |
| 19.12 | Prove the bijection `ED(1, D) ≅ Eff(1, Pt D)`: effective maps from the terminal observed dcpo (`ObservedDcpo.terminal` in [`EffectiveLimits`](../EffectiveDomainTheory/DomainTheory/EffectiveLimits.lean)) are the global effective points `effGlobalPoints` of [`RationalPoints`](../EffectiveDomainTheory/DomainTheory/RationalPoints.lean). |
| 41.4 | Prove the remark after display (41.4): each row of the composition matrix (`FunctionObject.compMatrix` in [`CompositionMatrix`](../EffectiveDomainTheory/PartialFunctions/CompositionMatrix.lean)) is a principal ideal of finite graphs. |
| 15.4 | Apply generator testing ([`EffectivePoints`](../EffectiveDomainTheory/DomainTheory/EffectivePoints.lean)) to all `f_i*V` in the initial observation structure. A generalized element is effective exactly when each of its components is. This gives the pullback for a finite family, including the empty family. |
| 4.9, 40.11 | Implement the finite-list run verifier `V` on coded steps and halting (`codes_next` in [`RegisterRecursion`](../EffectiveDomainTheory/Semidecidability/RegisterRecursion.lean)). Reject invalid programs, empty or malformed runs, incorrect steps and wrong outputs. Check the initial configuration, and require every nonfinal configuration to be running. Translate to the step bound (`T` in [`RegisterPrograms`](../EffectiveDomainTheory/Semidecidability/RegisterPrograms.lean)) by counting transitions. Translate back by keeping the prefix up to the first halt. Prove that `V` is primitive recursive and that its existential support is exactly the domain of universal evaluation. Keep the specified domain of a represented operation separate from raw convergence of its tracker. |
| 43.4 | Extend the numeral-parameter result (`factors_iff_exists_code` in [`NumericalSemidecisions`](../EffectiveDomainTheory/Programs/NumericalSemidecisions.lean)) to every partitioned parameter object. Run switching and freezing uniformly on valid names. Show that the resulting classifiers agree on the kernel pair of the parameter cover. Descend them, and prove compatibility with reindexing. |

**Exit:** Each row's statement is a declaration in `Eff`, including its parameter clauses.

**Outcome.** Ten modules carry S9. Each result is proved generically: in any category with pullbacks, in a topos with a dominance, with a Rosolini `Σ` or with the model principles, in every realizability topos, or for every register realization. [`ComparisonsEff`](https://github.com/uzum4ke/EffectiveDomainTheory/blob/fb0b625/EffectiveDomainTheory/ComparisonsEff.lean) then states each one in `Eff = RT(K₁, K₁)`, with Σ the semidecidable truth values, its Rosolini structure `isRosolini`, the model principles at `NativeComparison.isNumerical_native`, the classifiers `PartialSingleton.classifier` and the registers `NativeComparison.registerRealization`.
- [`AdmissibilityCoreflection`](../EffectiveDomainTheory/Semidecidability/AdmissibilityCoreflection.lean) covers 2.3 and the maximal positive domains of 6.4:
  - `Σ_m ⊣ m*` (`Coreflection.adj`), `Σ_m` fully faithful for a mono (`Coreflection.mapFullyFaithful`), the counit `T ×_H M ↪ T` (`Coreflection.counit_left`);
  - its domain is the largest subobject on which `f` has an `M`-representative (`Coreflection.factors_domain_iff`, `Coreflection.le_domain_iff`), stable under substitution (`Coreflection.domain_substitute`);
  - iterated admissibility is the one-step pullback by the pasting isomorphism (`Coreflection.iterated`), which is coherently associative and unital (`Coreflection.iterated_assoc`, `Coreflection.iterated_leftUnit`, `Coreflection.iterated_rightUnit`);
  - the maximal positive domain of a quantifier is the pullback of `Σ ↪ Ω` (`Coreflection.semidecidableDomain`, `Coreflection.factors_semidecidableDomain_existsOn`, `Coreflection.factors_semidecidableDomain_forallOn`).
- [`Compactness`](../EffectiveDomainTheory/Semidecidability/Compactness.lean) covers 6.2, the compact half of 6.4, 6.5 and 6.6:
  - the restricted universal quantifier and its Beck–Chevalley equation (`semidecidableForall`, `semidecidableForall_substitute`);
  - relative compactness and its composition, pullback and cover laws, relatively over a base (`RelativelyCompact.comp`, `RelativelyCompact.of_isPullback`, `RelativelyCompact.of_cover`, `Compact.of_cover`);
  - `∀ i < k` and `∃ i < k` are `Σ`-valued uniformly in `k` and the parameters (`NumeralObject.admissible_boundedForall`, `NumeralObject.admissible_boundedExists`). Displayed finite decidable families and `Fin(n)` are relatively compact and relatively overt (`NumeralObject.relativelyCompact_finite`, `NumeralObject.relativelyOvert_finite`, `NumeralObject.relativelyCompact_fin`);
  - finite products and iterated dependent sums (`Overt.listProduct`, `Compact.listProduct`, `RelativelyOvert.tower`, `RelativelyCompact.tower`).
- [`PartialityComparisons`](../EffectiveDomainTheory/Semidecidability/PartialityComparisons.lean) covers 5.3 and 5.4. An extent-preserving option representation of `LΣ N` would decide definedness (`ModelPrinciples.degenerate_of_isDisjointUnion`, `ModelPrinciples.degenerate_of_optionIso`). `Par(E)` is the restriction category at σ = ⊤ (`PartialMapClassifier.parRestriction`), whose arrows are the spans with a mono domain (`PartialMapClassifier.parHomEquiv`).
- [`InitialObservations`](../EffectiveDomainTheory/DomainTheory/InitialObservations.lean) covers 15.4. It builds the initial observation structure along a finite family (`Initial.observed`, `Initial.homOfComponents`) and its cartesian square, including the empty family (`Initial.isPullback`).
- [`GlobalEffectivePoints`](../EffectiveDomainTheory/DomainTheory/GlobalEffectivePoints.lean) covers 19.12: `ED(1, D) ≅ C(1, Pt D)` for every observed dcpo (`ObservedDcpo.globalPointsEquiv`). In `Eff` it composes with `effGlobalPoints` for the rational-cut domain (`Relative.lowerRealGlobalPoints_eff`).
- [`PartialObservations`](../EffectiveDomainTheory/PartialFunctions/PartialObservations.lean) covers 33.1:
  - the output test `x ↦ ∃a:[p(x)] V(u_x(a))` (`PartialMapClassifier.outputTest_eq`) is positive (`PartialMapClassifier.admissible_outputTest`);
  - its substitution law (`PartialMapClassifier.outputTest_comp`) gives exactly the composite extent (5.2) at `V = ⊤` (`PartialMapClassifier.outputTest_comp_top`);
  - it agrees with the lifted test on lifted dcpos (`Partial.mem_diamondUp_iff_outputTest`).
- [`CompositionRows`](../EffectiveDomainTheory/Programs/CompositionRows.lean) covers the remark at (41.4). The composite of finite graphs is a finite graph (`FunctionObject.relComp_finite`, `FunctionObject.compGraph`). The rows are the principal ideals `↓(a ∘ b)` (`FunctionObject.compMatrix_row_principal`), and the matrix is monotone in the inputs (`FunctionObject.compMatrix_mono`).
- [`ExecutionCertificates`](../EffectiveDomainTheory/Semidecidability/ExecutionCertificates.lean) covers 4.9:
  - the run verifier `V` on coded configurations (`Registers.V`, `Registers.V_eq_one_iff`) is primitive recursive (`Registers.primrec_V`);
  - the step bound and the runs translate both ways by primitive recursive maps (`Registers.T_stageOfRun`, `Registers.V_runOfStage`);
  - its exact support is the graph of evaluation (`Registers.exists_V_iff`, `Relative.existsOn_certFamily`);
  - the support over `(y, t)` is the `Σ`-classified evaluation domain (`Relative.existsOn_certFamily_pair`, `Relative.certDomain_eq_domFamily`).
- [`RawApplication`](../EffectiveDomainTheory/Programs/RawApplication.lean) covers 40.11:
  - bounded universal simulation is primitive recursive, and its hit support is defined application (`primrec_haltingBits`, `hit_haltingStreams`). It gives the `Σ`-classified domain of raw application in `Eff` (`rawApplication_domain`);
  - an implementation of a presented operation has the pulled-back domain (`Relative.implemented_domain`). The specified domain is independent of the trackers (`domainOf_eq_of_adequate₂`).
- [`ParameterTraces`](../EffectiveDomainTheory/Programs/ParameterTraces.lean) covers 43.4:
  - one total recursive stream `θ(ε(x), e, s)` on the names of a partitioned parameter object (`Relative.exists_namedStages`). It is the bounded stage test of application at an index computed from the name (`Relative.exists_nameIndex`);
  - extensionality at every name (`Relative.NamedStages.extensional`). Switching, freezing and extension are uniform in the name (`Relative.CodeData.switchWitness_name`, `Relative.CodeData.freezeWitness_name`, `Relative.CodeData.extendWitness_name`);
  - the trace is implemented on names (`Relative.CodeData.factors_trace_enum`), and its extension recovers the predicate (`Relative.CodeData.factors_iff_trace`);
  - the trace is compatible with reindexing (`Relative.CodeData.trace_pull`), agrees on the kernel pair of a parameter cover (`Relative.CodeData.trace_kernelPair`, `Relative.accepts_kernelPair`), and descends (`Relative.existsUnique_descent_param`, `Relative.CodeData.exists_parameterImplementation`).

Representation choices:
- **The run verifier.** Every number codes a finite list and a configuration, so `Run` is all of `N`, and the only malformed run is the empty list. The verifier is a sum of bounded tests, so it is `1` exactly on accepted runs.
- **Raw application.** The finite-hit stream of raw application is the native stream of bounded simulation of upstream `universalPartial`. The run verifier of 4.9 gives the same support on register programs (`Relative.certDomain_eq_domFamily`).
- **Hits in 43.4.** Hits of a staged semidecision are recorded as `θ = 0` (`StageHit`), the convention of the witness transformations of §43.1. The manuscript's `θ(ε(p), e, s) = 1` is the same bit.
- **Global points.** `Eff(1, Pt D)` is read through the global element `globalOne` of the realizability topos. `Relative.globalSubobjectEquiv` identifies it with the monoidal unit.

### S10 — Verification and audit

**Covers:** the whole library. **Depends on:** S1–S9.

- Import every new module through the root and run `lake build`. Typecheck each statement against `Eff`, including its commuting equations.
- Run the `collectAxioms` audit on every exported declaration and on the whole library. For the two choice-sensitive constructions of S4, also inspect the proof paths as S4 describes. Record the results against the commit tested, including any unresolved dependency.
- Confirm that each completed index row links a declaration proving its full conclusion. For a change of representation, the row must also link the comparison theorem. Check that the Route column distinguishes documentation fixes, specializations, comparisons and new proofs.
- Update the README and the coverage summary of the index.

**Exit:** Every row of the index is complete or listed under Extensions. The root build and the audits pass at a recorded commit.

**Outcome.** The [verification audit](https://github.com/uzum4ke/EffectiveDomainTheory/blob/fb0b625/docs/verification-audit.md) of that draft records every result against the commit tested.
- The root build passes. The root imports each of the 62 modules added since `6c36b55` directly, and the 17 older modules it does not list are reached through imports. No library source has `sorry`, an axiom or an unchecked escape.
- [`scripts/IndexAudit.lean`](../scripts/IndexAudit.lean) checks the index against the library. Every backticked name resolves or is notation. Every row is complete and names a declaration, every module attribution is right, and every row with model `Eff` names a declaration stated about `Eff`. It elaborates the `Eff` instances that the generic rows assume. `collectAxioms` over the whole library and over the declarations the index names finds only `propext`, `Classical.choice` and `Quot.sound`, as does an independent walk through the bodies.
- [`scripts/ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) reproduces the choice-free audit of S4.
- A review checked every row clause by clause against the manuscript, one bundle at a time. Its findings were documentation errors, corrected in the index, and two clauses whose stated form needed a short proof:
  - [`DecidableTwo`](../EffectiveDomainTheory/PartialFunctions/DecidableTwo.lean): the object `2` of decidable truth values is `1 + 1` in every `RT(B, A)` (`Relative.twoIsoBits`, `Relative.twoCoproduct`), for 16.3, 31.4, 32.2, 35.5, 36.1–36.2 and 42.1;
  - [`CompilersEff`](../EffectiveDomainTheory/Programs/CompilersEff.lean): Remark 40.10 in `K₁`, where the looping machine gives an undefined application.
- The README and the index's coverage section are updated. The 261 statement rows are 176 existing, 17 specializations, 11 comparisons and 57 new proofs.
