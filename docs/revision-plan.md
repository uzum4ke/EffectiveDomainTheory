# Revision plan: matching the library to the revised manuscript

The manuscript has been reorganized and extended. This plan reorganizes the Lean library to follow it, and adds what is missing, so that the repository says exactly what the manuscript says. It replaces the earlier revision plan.

**In short.** Most of the mathematics was already in Lean when this plan was written. The names, numbers and file layout belonged to the old draft, so the first half of the work is reorganization. Thirteen new statements, on the topos of trees and on guarded histories, had no Lean counterpart and are the main new mathematics.

| | Old draft | Revised manuscript |
| --- | --- | --- |
| SHA-256 of the LaTeX source | `ad62fd3aa1fd7cec208146521e761fd6a016fe6d99c9da8b004d4513b011cf09` | `569bcc22b87d8315d270a173226e85ba33842eb50ecde5d5af36ead6c100961f` |
| Pages | 150 | 177 |
| Numbered statements | 222 | 269 |
| Numbered displays | 71 | 76 |

The library, its docstrings and the [index](standalone-index.md) now follow the revised manuscript ([R1](#r1--index-against-the-new-text), [R2](#r2--reorganize-the-library)). This section records where they stood at the start. The counts come from compiling both sources and matching statements by LaTeX label. The Lean side comes from the index and from searching declarations; no Lean was built for this plan.

## Where the library stood

### Statements

| Group | Count | What they need |
| --- | --- | --- |
| Text unchanged, 30 of them with a new title | 109 | a new number at most |
| Reworded, same mathematics as far as the comparison shows | 95 | a new number at most, and new words in the docstring |
| Reworded, with a new claim | 14 | a Lean addition ([R3](#r3--short-additions), [R4](#r4--the-topos-of-trees), [R5](#r5--return-tags)) |
| Theorems A–C, restated | 3 | new statements in Lean ([R9](#r9--theorems-ac)) |
| New, already in Lean | 28 | an index row |
| New, short proof from existing results | 7 | [R3](#r3--short-additions) |
| New mathematics | 13 | [R4](#r4--the-topos-of-trees), [R6](#r6--guarded-histories), [R7](#r7--timed-theorems-feedback-and-clocks) |

One statement is gone: the old Lemma 16.4 on interpolation. Its Lean proof stays, as a lemma without a row.

The 28 new statements already in Lean are definitions and constructions that the old draft left unnumbered: 4.3, 4.4, 4.7, 4.10, 4.13, 6.2, 7.2, 7.4, 8.1, 8.7, 8.9, 10.1, 11.3, 15.2, 15.7, 19.2, 29.4, 30.1, 30.2, 30.5, 30.7, 34.1, 34.17, 34.26, 35.2, 35.6, 38.18 and 38.19. R1 compared each with the text. For 30.1 one clause is left to R3, the sorted lists.

Four statements look new but are already covered, because Lean proved more than the old text said:

| Statement | Lean |
| --- | --- |
| 20.1, either rounded equation is enough | `AbstractBasis.isApproximable_iff`, `isApproximable_iff_extend` |
| 26.4, operations and maps act on equality witnesses | the fields `op_ext` and `name_ext` in RelativeGeneralPresentation |
| 36.3, the formula at effective points | `ModelPrinciples.factors_iff_principal` |
| 43.4, descent along every parameter cover | `Relative.CodeData.trace_descend`, `Relative.existsUnique_descent_param` |

### Layout and vocabulary

- **Files.** All 385 modules sat in one directory, so nothing showed which part of the manuscript a file belonged to.
- **Numbers.** Section 10 became Section 17, and Sections 11–17 became 10–16. In the docstrings, 1,318 of 2,675 statement citations pointed to the wrong number, as did 46 of 407 display citations and 37 of 503 section citations, in 204 files. The [appendix](#appendix-renumbering) lists every change.
- **Words.** The manuscript dropped much of its old vocabulary. "Searchable" went from 81 uses to 2 and "positive" from 192 to 8, while "semidecidable" went from 44 to 244. Lean still used the old words.

## Ground rules

The rules of the [formalization plan](formalization-plan.md#ground-rules) still apply. For this revision:

- **Stay in the effective topos.** The setting is category theory enriched over `Ω`, internal to `Eff`, as in the manuscript. Mathlib supplies only the language of categories, and only where neither repository has what is needed. No result is proved in the category of sets and carried over.
- **Reuse first.** Search this library and EffectiveTopos before adding a declaration. Nothing is reproved because the manuscript's proof changed.
- **Say what the text says.** Each clause has a Lean statement about `Eff`, valid in every parameter context. "Uniform in `n`" means a generic `n : N` in `Eff`.
- **Close differences or show them.** If Lean states something in another form, either derive the manuscript's form or record the difference in the index.
- **Assume nothing.** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. No hypothesis or structure field contains what the manuscript proves.
- **Check choice separately.** Claims of "without external choice" are checked by [`ChoiceWalk.lean`](../scripts/ChoiceWalk.lean), because the axiom list cannot show them.
- **Prove the counterexamples.** Where the text says that something fails, Lean proves that it fails.
- **Report gaps.** A statement that cannot be proved as written goes back to the author. Lean does not prove a weaker one in its place.

A milestone closes when its rows are complete, the root library builds, `IndexAudit` passes, and its branch is pushed. `main` changes only when the author merges.

## Milestones

| | Milestone | Depends on | Kind of work |
| --- | --- | --- | --- |
| R0 | Source and statement map | — | tooling |
| R1 | Index against the new text | R0 | reading and documentation |
| R2 | Reorganize the library | R1 | moves, numbers and names; no new proofs |
| R3 | Short additions | R2 | short proofs from existing results |
| R4 | The topos of trees | R2 | new mathematics |
| R5 | Return tags | R2 | new, on the existing runs |
| R6 | Guarded histories | R4, R5 | new mathematics |
| R7 | Timed theorems, feedback and clocks | R3, R6 | new, on existing general theorems |
| R8 | Claims in the running text | R3–R7 | short proofs and examples |
| R9 | Theorems A–C | R3, R5 | restatement |
| R10 | Final audit | all | audit |

R3, R4 and R5 are independent of one another.

### R0 — Source and statement map

**Done.**

- The LaTeX source and the PDF in [`manuscript/`](manuscript/) are the revised version.
- [`statement_map.py`](../scripts/statement_map.py) lists every section, statement and display with its label, number, title and a fingerprint of its text. Its output is [`statement-map.tsv`](statement-map.tsv) for the revised manuscript and [`statement-map-ad62fd3a.tsv`](https://github.com/uzum4ke/EffectiveDomainTheory/blob/dcd9be6/docs/statement-map-ad62fd3a.tsv) for the old draft. All numbers in both agree with LaTeX's own.
- [`renumber.py`](../scripts/renumber.py) moves the numbers in docstrings from one map to another. It changes comments only, and leaves alone the numbers of other papers and of the earlier manuscript. A comment in the root module records which draft the numbers follow, so it cannot run twice by mistake. It lists 21 numbers to read by hand.

For a later draft, replace the source, run `statement_map.py --compare` to see what changed, then run `renumber.py`.

### R1 — Index against the new text

**Done.**

- The [index](standalone-index.md) follows the new text. It has a table for the statements, one for the 76 displays and one for the claims in the running text. A statement has several rows when its clauses differ in proof or status.
- Every open row names the milestone that closes it. All 269 statements have a row, and 0 of them have an open one. The index counts the open rows by milestone.
- [`IndexAudit`](../scripts/IndexAudit.lean) now fails when a statement or display has no row, when a number differs from the manuscript, or when a row is open without a milestone.
- The [README](../README.md) names the new source.

The reading corrected this plan in five places:

- 7.4 is not open. `Ideal.IsFlat` is the definition, and `Ideal.flat_of_ideal` and `Ideal.ideal_of_flat` prove that flat means ideal.
- 34.12 is half done. `FiniteReturns.solution_value` proves that every solution agrees with `v_k` on `R_k`.
- 34.14 is partly done. `IdealSubmonad.discreteDesc` proves that every map out of a discrete algebra is an algebra morphism.
- 34.15 can start from `traceMap_eq_iterate`, which writes the trace as an iteration.
- 4.12 is proved inside `Relative.exists_restrict_eq`, whose statement only leaves out the name of the support.

### R2 — Reorganize the library

**Done.** No proof idea changed.

**Folders.** The library is in one folder per part. Lean namespaces stayed as they were, and file names stay unique.

| Folder | Manuscript | Modules |
| --- | --- | --- |
| `Foundations/` | shared tools: the internal logic, the numerals, lists and finite subsets | 13 |
| `Semidecidability/` | Part I, §§2–6 | 45 |
| `OrderTheory/` | Part II, §§7–9 | 32 |
| `DomainTheory/` | Part III, §§10–23 | 93 |
| `Realizers/` | Part IV, §§24–29 | 40 |
| `PartialFunctions/` | Part V, §§30–37, with `Slices/`, `Recursion/` and `Guarded/` | 189 |
| `Programs/` | Part VI, §§38–45 | 77 |
| `MainTheorems/` | Theorems A–C | 6 |
| `Extensions/` | results that are not in the manuscript | 17 |

- `Extensions/` holds the oracle, graph-model, function-realizability, sets and one-element results. No other folder imports it, which [`IndexAudit`](../scripts/IndexAudit.lean) checks. For this, eight modules that mixed both kinds of result were split. The oracle algebra and its numerals stayed in `Semidecidability/`, because `K₁` is built from them.
- The module of small comparisons in `Eff` was split by part.
- Some modules import from a later part, mostly those that state examples or comparisons in `Eff`. A module is where its statement is.

**Numbers.** `renumber.py` moved the docstrings to the numbers of the revised manuscript, and the 21 numbers it left were settled by hand. The map of the old draft is no longer needed; it is at commit [`dcd9be6`](https://github.com/uzum4ke/EffectiveDomainTheory/blob/dcd9be6/docs/statement-map-ad62fd3a.tsv). Passages quoted from the old text are now paraphrases. R9 rewrote the modules of Theorems A–C, which quote the revised introduction.

**Names.** Declarations, modules and docstrings use the manuscript's words:

| Manuscript | Old name | New name |
| --- | --- | --- |
| effective basis | `SearchablePresentation`, `IsSearchable` | `EffectiveBasis`, `IsEffective`; `ObservedDcpo.HasEffectiveBasis` for domains |
| abstract basis | `ApproximationPresentation` | `AbstractBasis` |
| approximable relation | `IsRoundedArrow`, `IsRoundedRelation` | `IsApproximable`, `IsApproximableRelation` |
| semidecidable (was "positive") | `PreservesPositive`, `IsPositiveBasis`, `Positive`, … | `PreservesSemidecidable`, `IsSemidecidableBasis`, `SemidecidableUpper`, … |
| the extension `U⁺` | `Partial.positive` | `Partial.plus` |
| submonad of ideal completion | `IdealDoctrine`, `Admitted.doctrine` | `IdealSubmonad`, `Admitted.submonad` |
| coherent signature, overt sort | `PositiveGeometric`, `searchable` | `CoherentSignature`, `overtSort` |
| eventual result | `finComp` | `eventualResult` |
| terms | modules ExactDescriptions, DescriptionsEff | TermInterpretation, TermsEff |
| names with statement numbers | `theorem_38_18_iv_eff`, `theorem_40_8`, `ratCuts_example_4_45` | `retained_covered_spans_eff`, `invariance_under_refinement`, `ratCuts_example` |

Modules named after the old words changed with them. The index has a [short glossary](standalone-index.md#names) for the names that stay.

### R3 — Short additions

**Done.** Each addition has its rows in the index. Unless a row says otherwise, it is proved for every model in the scope of the library and holds in `Eff`.

**Statements**

| Statement | Added | Where |
| --- | --- | --- |
| 3.6, 4.1 `K₁` from the register interpreter | the algebra with application `φ_e(n)`, the two index translations and the equivalence of its realizability topos with `Eff` | RegisterAlgebra |
| 3.5 overtness in a slice | `Slice.sigma` is the Rosolini dominance of the slice, and overtness relative to it is overtness in the slice | SliceDominance |
| 4.2 `Eff ≃ PAsm(K₁)_ex` | the equivalence with the exact/lex completion | ExactLexCompletion |
| 4.12 hit support | the statement that names it | HitSupport |
| 14.5 finite limits | preservation by `U`, the criterion for limiting cones, and creation by `U_obs` | FiniteLimitCriterion |
| 15.4 | `U` does not reflect finite limits | FiniteLimitCriterion, ObservationExamplesEff |
| 19.13 | a semidecidable cut with no greatest element is rounded | SemidecidableCuts |
| 25.7, display (25.2) | the converse | OperationDescent |
| 34.12 | every constant solves the equation of a total continuation | IterationFeedback |
| 34.14 discrete algebras | the embedding is fully faithful and preserves coproducts and trace | DiscreteAlgebras, DiscreteFeedback |
| 34.15 | `Tr([f, f]) = f‡`, and the count of passages | IterationFeedback |
| 35.3 weak sequential openness | the lemma by itself | WeakOpenness |
| 35.4 witnesses in a modest object | the version for a relation, without external choice | ModestWitness |
| 38.5 | the implementation on a refinement of all of `C`, without external choice; `L` preserves regular epimorphisms | SourceRefinements |
| 38.20 | the form that keeps the stream and the value on hits | HitImplementations |
| 40.7 | the label projections `R_V`, `R'_V`, `R^X_V` | LabelRefinements |

**Recorded differences, now closed**

| Before | Manuscript | Added |
| --- | --- | --- |
| `Eff` is built from Turing machines | `K₁` is defined by the register interpreter | the 3.6 row above |
| finite graphs were finite subsets | 30.1 fixes sorted lists | the isomorphism between the two, in SortedGraphs |
| 4.8 was proved in three parts | modest objects *are equivalent to* PER presentations | one `Equivalence`, in PerPresentations |
| 8.10 and (16.2) were bijections of families | isomorphisms of objects | the isomorphisms, in ScottOpens |
| 15.5(3) was a retract | the splitting of a deflationary idempotent | the splitting, in ContinuousSplitting |
| 38.13 used the pairing of `K₁` | a computable bijective pairing | the isomorphism between the two products, in NumericalPairing |

The other differences listed in the index are kept and stated there: the order object `2`, the form of `L Y`, `Γ ⊣ ∇` in 15.6, the cut in 19.14, and results proved in greater generality.

[`ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) now also covers 35.4 and 38.5, which claim to use no external choice. Three upstream facts about `Eff` that 38.5 uses had proofs by projectivity; ChoiceFreeNative proves them without it. The run now fails if it reaches a forbidden constant.

### R4 — The topos of trees

**Done.** The new modules are in [`Guarded`](../EffectiveDomainTheory/PartialFunctions/Guarded). The constructions hold for every model in the scope of the library.

| Statement | Added | Where |
| --- | --- | --- |
| 34.18, 34.19 the temporal theory | regular structure and the subobject classifier of 𝒯; the clauses of 34.19 in one theorem, also in `Eff` | InverseImages, InverseClassifier, TemporalTheory, TemporalEff |
| 34.19 in every slice | the delayed fibre `R_S F_S`, Löb induction, unique guarded solutions with the Conway identities and the trace, and their stability under pullback | SliceConway, GuardedSlices |
| 34.20 | `J^st` as a monad on diagrams of posets, the equivalence of its algebras with diagrams of `J`-algebras, and guarded solutions as algebra morphisms | StagedOrders, StagedIdeals, StagedMonad, StagedMonadAlgebras |
| 34.21 | `J^int`, which is the library's `J` in 𝒯 at the dominance `ΔΣ`, with ideals, upper tests and admission described by stages | InternalIdeals, InternalAdmission |
| `ΔΣ` as the stream dominance | the numerals `ΔN`, the exponential `(Δ2)^{ΔN} ≅ Δ(2^N)`, the hit predicate, and the criterion for admissible monos | InverseConstants |
| `κ : J^st → J^int` | the monic monad morphism and its three equations | StagedComparison |
| the ideal `I^p` | its admission for `J^int`, its failure for `J^st`, and the retraction that would give a map `Ω → Σ` fixing both endpoints | ShiftedConstants, EndpointIdeals, ComparisonExample |
| no such map in `Eff` | the argument by a partitioned assembly whose two elements have the same name; so the internal unit on `▷ΔΣ` has no retraction in `Eff`, and `κ` is not invertible there | EndpointRetraction, ComparisonEff |

### R5 — Return tags

**Done.** The new modules are in [`Guarded`](../EffectiveDomainTheory/PartialFunctions/Guarded).

| Statement | Added | Where |
| --- | --- | --- |
| the diagram `Q(Y)` | its stages and restrictions, and `θ : ▷(ΔY + Q) ≅ Q` | ReturnTags |
| the return observation `o_f` | the guarded definition in `Q^G`, its unfolding, and uniqueness | ReturnObservation |
| 34.23 | the values of `o_f` on each stratum, the pullback squares that recover `(R_k(f), v_k)`, and `Res` of a marked diagram | MarkedRuns, MarkedExecution |
| 34.24 | `Res(Run(f)) = f‡` and `Res(GExec_U(h)) = Tr_U(h)` with the marking read from the tags, also under substitution | MarkedExecution |
| 34.25 | the loop and the immediate return, with equal diagrams and different tags; the countdown with tag `k` | PassageCount |
| the number of passages | `ℓ_h`, the trace that keeps it, and the failure of yanking for that trace | PassageCount |
| the guarded classifier | `(δ_X ∘ ▷φ_f)♯` classifies `Run(f)`; the stages are semidecidable; `ΔΣ` classifies `G ↪ ΔX` exactly when the step is total | RunningClassifier |

### R6 — Guarded histories

**Done.** The new modules are in [`Guarded`](../EffectiveDomainTheory/PartialFunctions/Guarded), except SubmonadFreeHoms, which is in [`DomainTheory`](../EffectiveDomainTheory/DomainTheory).

| Statement | Added | Where |
| --- | --- | --- |
| 36.6 | `Φ` as an internal product with equations, and `Δ ⊣ Φ` | CompatibleFamilies |
| 36.7 the diagram | `C_n X = Mon(T_n, X)`, `Hist X`, causal maps, complete histories, and the algebra structures on the stages | Prefixes, Histories, IdealImages, StagedSuprema, ConstantAlgebras, HistoryAlgebras |
| 36.7 hom-objects | `[J B, X]_Σ ≅ Mon(B, X)`, `C_n X ≅ [J T_n, X]_Σ`, `ΦHist X ≅ [J T, X]_Σ`, and `s_X` as evaluation at `τ` | SubmonadFreeHoms, StageHoms, HistoryHoms |
| 36.7 realization | the square, the recovery of `F` from `A`, the bound `A(x)_n ≤ F(x_n)`, monotonicity and sequential continuity of `F` | Realization |
| the first entry | `B(a) ≅ Σ_{x ≥ a} ▷B(x)`, and its uniqueness | FirstEntry, FirstEntryUniqueness |
| the guarded term for finite returns | `a_{n+1} = Φ_f(a_n)`, its domain and values read from the return tags, and `s_M(a) = f‡`, also for feedback | GuardedHistories, ReturnMaps, ReturnHistories |
| 36.8 | the two isomorphisms, truncation, the decidable order and enumeration, compact parts, and the generation of the observations by the coordinates | PrefixOrders, PrefixEnumeration, PrefixIdeals, AdmittedPrefixes, PrefixAlgebras, IdealObservations, PrefixObservations, CoordinateGeneration, ComputationShapes |
| 36.9 | the test calculation, the greatest realization, and the condition on delaying input | AmbientMaps, GreatestRealization |
| the example after 36.9 | the map which repeats the first graph realizes nothing | RepeatExample |
| the internal unit on `Hist Σ` | `▷ΔΣ` is an order retract of `Hist Σ`, so the unit cannot split in `Eff` | HistoryUnit, HistoryUnitEff |

The uniformity in 36.8 needs no change of topos. All prefixes, of every length, form one object ordered within each length, so the general theorems apply to it as it stands.

### R7 — Timed theorems, feedback and clocks

**Done.** The new modules are in [`Guarded`](../EffectiveDomainTheory/PartialFunctions/Guarded).

| Statement | Added | Where |
| --- | --- | --- |
| §36.4 the objects | finite products of `P`, `W`, `Σ`, `1` with their generating posets, finite prefixes and semantic completions | ComputationBases |
| 36.10 | (36.1), persistence, and the bijection with the predicates `S_n` | TimedObservations |
| 36.11 | (36.2), the unique extension, effectivity for finite prefixes, the relations `m_n`, functoriality, and algebra morphisms on the prefix algebras | CausalParameters, FinitaryMaps, TimedExtension, TimedEffectivity |
| §36.4 text | maps `ΔX → Hist Y` and their greatest causal extension | ConstantInputs |
| 36.12 | histories of a product, delays and least elements, the unique solution, both bounds, the least solution, and the cases of equality | HistoryProducts, ValueDelays, GuardedLeast |
| §36.5 text | the second bound can be strict; the least-solution operator is a composite of algebra morphisms | StrictBound, StageMorphisms, StageImages, LeastOperator |
| 36.13 | the extension at stage zero, the semantic completions as objects of `C⊥`, and the two squares | StageZero, SemanticDomains, TraceComparison |
| 36.14 | the map which drops the first entry, the delay on the completion, and extension commutes with feedback and with the guarded trace | DropFirst, ScottDelays, ExtendGuarded |
| 36.15 | clocks are the labellings of finite graphs which agree on compatible pairs; clocks on total inputs are constant | ExtensionalClocks |
| 36.16 | (36.4), the number of passages, the countdown which realizes every `c`, and the first successful stage | CountedReturns, EvaluationClocks |

### R8 — Claims in the running text

**Done.** The manuscript also makes claims outside numbered statements. Those tied to R4–R7 are listed there. The rest:

| Section | Claim | Lean |
| --- | --- | --- |
| §6 | the assembly `T`: an overt subobject that is not semidecidable | ConstantNames |
| §7 | the graph and cograph of a monotone map are adjoint | `companion_unit` and `companion_counit` in Distributors |
| §16 | the two-chain dcpo is presented by its chain covers and the ideals `I_{x,r}`; the chain covers alone are not enough | GeneratingCovers, NablaCovers, NablaCoversEff |
| §18 | `O_D ≅ Alg(J)(Pt D, Σ)` | `observationOrderIso` |
| §18 | for a preorder `B`, `F B` is `F` of its separated quotient, with the same observations | PreorderPresentations, SeparatedObservations |
| §20 | on `{0 < 1}` the commuting square does not give roundedness | RedundantTwo |
| §22 | the extent of a lifted ideal can be any `p : Ω` | `AbstractBasis.exists_extent` in LiftedCoordinates |
| §23 | the ideal of an increasing chain is admitted | `NumeralObject.chainIdeal_admitted` |
| §25 | agreement on global elements is not enough for descent | ExternalPairs |
| §27 | flattening of nested partial elements | `Relative.NestedPresentation.toPartial_flatten` |
| §27 | `L X_τ` is modest | ModestPartialElements |
| §29 | `M^Z` is modest; an effective basis can be replaced by a modest one | ProfileBases, ModestReplacement |
| §30 | the observation of a composite | CompositionMatrix |
| §34 | the higher-order `fix` rule | `InverseDiagram.fix_rule` |
| §38 | the first-hit section; an effective dcpo on `2` with `O_D = {U \| U(0) ∈ Σ}` | `Relative.HitPartial.leastHit`, ZeroObservations |
| §39 | the transition `h_count`, which keeps the count, with its codes | CountedTransitions, CountedAlgebras, CountedCodes |
| §40 | uniformly tracked families against maps tracked one component at a time | ComponentwiseTracking |
| §40 | substitution and the strict `let` differ | StrictLet, StrictLetEff |
| §44 | the finite trigger operator | `finiteTrigger` |

The index has a row for every claim here and for those listed under R4–R7.

### R9 — Theorems A–C

**Done.** [`TheoremAEff`](../EffectiveDomainTheory/MainTheorems/TheoremAEff.lean), [`TheoremBEff`](../EffectiveDomainTheory/MainTheorems/TheoremBEff.lean) and [`TheoremCEff`](../EffectiveDomainTheory/MainTheorems/TheoremCEff.lean) have one field for each numbered part of the new introduction, and a field `sigma_eq` which says that their `Σ` is the `Σ` of `Eff`. Each part is a structure with one field for each clause, and the docstring of the field quotes the clause.

Most clauses restate earlier results. These needed new Lean:

| Clause | Added | Where |
| --- | --- | --- |
| A(1), B(1) are about internal *posets* | the monad, its maximality, the adjunction and the retracts on `Pos(Eff)`; before, they were stated for preorders | PosetCompletion |
| B(2) the presentations without covers | they give exactly the algebraic effective dcpos, and their retracts are the continuous ones | ObservedCoverModels |
| B(3) a continuous dcpo with a basis | the structure `BasedDcpo`, its effective points as semidecidable rounded ideals, and its maps as approximable relations, with composition | BasedDcpos |
| B(3) modest bases | a basis has a numerical presentation exactly when it is modest; the order, the approximation and the matrices on names | ModestBasedDcpos |
| C(2) refinement of partial maps | every implementation on a refinement represents the partial map | SourceRefinements |
| C(3) modest bases | every sort of the operations is modest, so the operations are implemented on the given names | ModestSorts |
| C(3) effective points | two maps of dcpos with bases are equal when they agree on effective points | BasedDcpos |
| C(4) terms built from the operations | the terms of a computational signature, their value on defined arguments, and their interpretation on names and on elements | OperationTerms |

C(2) says that the quotients need no external choice. [`ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) now covers them, together with 38.4 and 39.1(2).

### R10 — Final audit

**Done.** The [verification audit](verification-audit.md) records the final runs of the root build, `IndexAudit` and `ChoiceWalk`, and what was reviewed. The [choice-free audit](choice-free-audit.md) and the README are up to date.

The review put Lean statements into words and compared them with the text. It found statements that were true but weaker than the text, or about a different object. These needed new Lean:

| Statement | Added | Where |
| --- | --- | --- |
| 23.1, 34.7 | the statements for internal posets; before, they were for preorders | the rows of 23.1 and 34.7 |
| 26.6, 29.1 | the lifting of domains on the semantic side | the rows of 26.6 and 29.1 |
| 40.3–40.7, C(4) | terms, interpretation and invariance under refinement for every tracked signature, uniformly in the operation symbols; before, the symbols had to be distinguishable, for example finitely many | DisplayedTerms, DisplayedInterpretation, NamedSignatures, UniformSyntax, MatchingTrees, UniformTermMonad, FinitePositions, UniformInterpretation, UniformInterpretationEff, TheoremCEff |
| 38.13 | inverses, naturality and coherence of the structure maps of products | TrackedAssemblies |
| 36.8 | the algebra structure and the approximation map of each computation object | ComputationShapes |
| 34.19 | the guarded Conway identities as a clause of the theorem, and the formula of the trace in every slice | GuardedConway, TemporalTheory |
| 4.2 | the inclusion of partitioned assemblies in the completion | ExactLexCompletion |

## Appendix: renumbering

Old number → new number. Statements and sections not listed kept their numbers. Section 17 has no numbered statements.

| Section | New statements | Renumbered |
| --- | --- | --- |
| 3 | 3.6 | 3.3 → 3.1, 3.1–3.2 → 3.2–3.3 |
| 4 | 4.1, 4.2, 4.3, 4.4, 4.7, 4.10, 4.13 | 4.1–4.2 → 4.5–4.6, 4.3–4.4 → 4.8–4.9, 4.5–4.6 → 4.11–4.12, 4.7–4.9 → 4.14–4.16 |
| 6 | 6.2 | 6.2–6.6 → 6.3–6.7 |
| 7 | 7.2, 7.4 | 7.2 → 7.3, 7.3 → 7.5 |
| 8 | 8.1, 8.7, 8.9 | 8.1–8.5 → 8.2–8.6, 8.6 → 8.8, 8.7 → 8.10 |
| 10 | 10.1 | 11.1–11.4 → 10.2–10.5 |
| 11 | 11.3 | 12.1–12.2 → 11.1–11.2, 12.3 → 11.4 |
| 12 | — | 13.1–13.2 → 12.1–12.2 |
| 13 | — | 14.1–14.6 → 13.1–13.6 |
| 14 | — | 15.1–15.5 → 14.1–14.5 |
| 15 | 15.2, 15.7 | 16.1 → 15.1, 16.2–16.3 → 15.3–15.4, 16.5–16.6 → 15.5–15.6, 16.7 → 15.8 |
| 16 | — | 17.1–17.5 → 16.1–16.5 |
| 19 | 19.2 | 19.2–19.13 → 19.3–19.14 |
| 25 | 25.7 | — |
| 29 | 29.4 | — |
| 30 | 30.1, 30.2, 30.5, 30.7 | 30.1–30.2 → 30.3–30.4, 30.3 → 30.6 |
| 34 | 34.1, 34.14, 34.17, 34.20, 34.21, 34.26 | 34.1–34.12 → 34.2–34.13, 34.13–34.14 → 34.15–34.16, 34.15–34.16 → 34.18–34.19, 34.17–34.20 → 34.22–34.25, 34.21 → 34.27 |
| 35 | 35.2, 35.3, 35.4, 35.6 | 35.2 → 35.5, 35.3–35.5 → 35.7–35.9 |
| 36 | 36.6, 36.7, 36.8, 36.9, 36.10, 36.11, 36.12, 36.13, 36.14, 36.15, 36.16 | — |
| 38 | 38.18, 38.19 | 40.1 → 38.11, 38.11–38.16 → 38.12–38.17, 38.17–38.18 → 38.20–38.21 |
| 40 | — | 40.2–40.11 → 40.1–40.10 |

**Displays.** New: (25.2), (36.1), (36.2), (36.3), (36.4). Renumbered: (11.1) → (10.1), (12.1) → (11.1), (14.1) → (13.1), (14.2) → (13.2), (14.3) → (13.3), (16.1) → (15.1), (16.2) → (15.2), (17.1) → (16.1), (17.2) → (16.2).
