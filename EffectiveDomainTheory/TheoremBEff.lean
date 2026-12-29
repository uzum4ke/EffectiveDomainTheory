import EffectiveDomainTheory.TheoremA
import EffectiveDomainTheory.TheoremB
import EffectiveDomainTheory.RelativeNative

/-!
# Theorem B in `Eff`

The standalone manuscript, *Synthetic Computability via Effective Domain Theory*, states
Theorem B (semantic and numerical presentations) in the effective topos. `TheoremB` proves it
for any dominance (`theoremB_semantic`, `SearchablePresentation.theoremB_searchable`) and in
every relative realizability model (`Relative.theoremB_realizability`). This file states the
theorem in `Eff`, sentence by sentence, and proves it from those bundles and from the clause
`Spl(AΣ) ≃ Kar Kl(JΣ)` of `theoremA`. Nothing new is constructed here.

`Eff` is `RT(K₁, K₁)`, with the `Σ` of `NativeComparison.sigmaTruth_native` and the dominance
`Relative.rosoliniDominance` (see `TheoremAEff`). The bases of sentence 4 are the modest objects
`Relative.modest`, which contain `1` and are closed under binary products (Lemma 4.9); the
searchable presentations have overt bases by definition (`ApproximationPresentation.IsSearchable`).

* `TheoremBEff` has one field for each sentence of Theorem B, and a field `sigma_eq` naming the
  `Σ` of `Eff`.
* `theoremB_eff`: Theorem B holds in `Eff`.
-/

noncomputable section

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad CategoryTheory.Idempotents
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic
open SearchablePresentation ApproximationPresentation ObservationAlgebra

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => Relative.sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => Relative.rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "Mₑ" => Relative.modest.{0, v} K₁

/-- **Theorem B (semantic and numerical presentations) in `Eff`**, one field for each sentence of
the manuscript's statement. -/
structure TheoremBEff : Prop where
  /-- The `Σ` of `RT(K₁, K₁)` is the `Σ` of `Eff`, the semidecidable truth values. -/
  sigma_eq : σₑ = semidecidableTruth.{v}
  /-- **Sentence 1.** "Observed directed-cover presentations characterize effective dcpos and
  their maps in `Eff`." The equivalence `Cov_Σ ≃ EDcpo_Σ` is locally ordered (Theorem 16.4). Its
  tracked form: tracked observed directed-cover presentations and tracked arrows present all
  effective dcpos and their maps, empty-cover ones the algebraic effective dcpos, compatibly with
  substitution in parameters (Theorem 26.5). -/
  covers :
    (∀ {X Y : ObservedPresentation ρₑ σₑ} (f g : X ⟶ Y),
      ObservedPresentation.covEquivEffective.functor.map f ≤
          ObservedPresentation.covEquivEffective.functor.map g ↔ f ≤ g) ∧
    Nonempty (Relative.TrackedCov.{0, v} K₁ ≌ Relative.RTEffectiveDcpo.{0, v} K₁) ∧
    Nonempty (Relative.EmptyCoverTrackedCov.{0, v} K₁ ≌
      Relative.RTAlgebraicEffectiveDcpo.{0, v} K₁) ∧
    (∀ (X Y : Relative.TrackedCovPresentation.{0, v} K₁) {Γ Δ : Effₑ}
      (s : Δ ⟶ Γ) (φ : Γ ⟶ (ObservedDcpo.homObject (Relative.interpretCov K₁ X).completion
        (Relative.interpretCov K₁ Y).completion).carrier),
      Relative.trackedFamilyEquiv X Y Δ (s ≫ φ) = s ≫ Relative.trackedFamilyEquiv X Y Γ φ)
  /-- **Sentence 2.** "Free observed completions present the algebraic objects and their retracts
  present the continuous ones." The locally ordered equivalences `Kl(T̂) ≃ AlgED_Σ` and
  `Kar Kl(T̂) ≃ Cont_Σ` (Theorems 15.3 and 15.8). -/
  completions :
    (∀ {X Y : ObservedKleisli ρₑ σₑ} (f g : X ⟶ Y),
      (algebraicEquiv (ρ := ρₑ) (σ := σₑ)).functor.map f ≤ algebraicEquiv.functor.map g ↔
        f ≤ g) ∧
    (∀ {X Y : Karoubi (ObservedKleisli ρₑ σₑ)} (f g : X ⟶ Y),
      (continuousEquiv (ρ := ρₑ) (σ := σₑ)).functor.map f ≤ continuousEquiv.functor.map g ↔
        f ≤ g)
  /-- **Sentence 3.** "The effective-point adjunction `F ⊣ Pt` induces `J` and identifies `CΣ`
  with `Spl(AΣ) ≃ Kar Kl(J)`." The hom-isomorphism of `FΣ ⊣ PtΣ` is an order isomorphism and an
  isomorphism of internal Ω-categories (Theorem 18.1); the induced monad is `JΣ`
  (`pointMonadIso`); `CΣ ≃ Spl(AΣ)` (Theorem 18.2, `canonicalEquiv`); and the comparison
  `Kar Kl(JΣ) → Spl(AΣ)` is an equivalence preserving and reflecting the order
  (Proposition 11.2). -/
  points :
    (∀ (P : OmegaCat ρₑ) (D : EffectiveDcpo ρₑ σₑ),
      (effectivePointAdj hDₑ).homEquiv P D = (effectivePointHomIso hDₑ P D).toEquiv) ∧
    (∀ (P : OmegaCat ρₑ) (D : ObservedDcpo ρₑ σₑ),
      Nonempty (ObservedDcpo.homObject
          (ObservedPreorder.freeObs (ObservedPreorder.canonical (σ := σₑ) P)) D ≅
        OmegaCat.functorObject P (ObservedPreorder.ptCat (ObservedPreorder.underlying D)))) ∧
    Nonempty ((effectivePointAdj hDₑ).toMonad ≅ Admitted.monad ρₑ σₑ) ∧
    Nonempty (CanonicalRetract ρₑ σₑ ≌ (Admitted.doctrine ρₑ σₑ).SplitCategory) ∧
    (Admitted.doctrine ρₑ σₑ).karoubiToSplit.IsEquivalence ∧
    (∀ {A B : (Admitted.doctrine ρₑ σₑ).KaroubiKleisli} (f g : A ⟶ B),
      (Admitted.doctrine ρₑ σₑ).karoubiToSplit.map f ≤
          (Admitted.doctrine ρₑ σₑ).karoubiToSplit.map g ↔ f ≤ g)
  /-- **Sentence 4.** "On overt modest approximation bases, positive rounded relations present the
  objects and arrows of the searchable comparison, preserving products, partiality and parameter
  substitution."
  * The searchable comparison on modest bases: Kleisli splitting is completion followed by the
    point comparison; the edges of the square are equivalences and the square commutes; arrows
    are the trace homomorphisms of the positive observations and points the `Σ`-characters
    (Theorems 19.3, 19.10, 20.1, 21.2).
  * Tracked searchable modest presentations and tracked rounded relations present
    `Search_Σ,mod` and `A_Σ,sp`, compatibly with the square (Corollary 26.6, Theorem 29.1). An
    algebra whose compact part has an overt modest positive basis is a tracked Kleisli splitting
    (Corollary 29.2).
  * Products: the edges preserve finite products.
  * Partiality: the splitting of `1 + B` is the lifted algebra, compatibly with unit and
    multiplication, and the lift of a tracked modest presentation is tracked and modest,
    naturally. Tracked partial maps are the modest `Σ`-partial maps (Theorem 27.1).
  * Parameter substitution: on arrows the comparison is an isomorphism of internal hom-objects,
    so it commutes with substitution in parameters. -/
  searchable :
    Nonempty (kleisliSplitting hDₑ ≅ toEffective hDₑ ⋙ pointComparison hDₑ) ∧
    (kleisliSplitting hDₑ).Full ∧ (kleisliSplitting hDₑ).Faithful ∧
    (semanticOf hDₑ Mₑ).IsEquivalence ∧ (splittingOf hDₑ Mₑ).IsEquivalence ∧
    (pointsOf hDₑ Mₑ).IsEquivalence ∧
    Nonempty (splittingOf hDₑ Mₑ ≅ semanticOf hDₑ Mₑ ⋙ pointsOf hDₑ Mₑ) ∧
    PreservesFiniteProducts (toEffective hDₑ) ∧ PreservesFiniteProducts (kleisliSplitting hDₑ) ∧
    HasFiniteProducts (ApOf hDₑ Mₑ) ∧
    PreservesFiniteProducts (ObjectProperty.ι (fun P : SearchablePresentation hDₑ =>
      Mₑ P.pres.B.carrier) ⋙ toEffective hDₑ) ∧
    PreservesFiniteProducts (ObjectProperty.ι (fun P : SearchablePresentation hDₑ =>
      Mₑ P.pres.B.carrier) ⋙ kleisliSplitting hDₑ) ∧
    (∀ P Q : SearchablePresentation hDₑ, Nonempty ((P ⟶ Q) ≃
      {h : (Q.pres.traceLocus σₑ : Effₑ) ⟶ (P.pres.traceLocus σₑ : Effₑ) //
        IsHom (traceLocus_isObservation hDₑ) (traceLocus_isObservation hDₑ) h})) ∧
    (∀ P : SearchablePresentation hDₑ, Nonempty (((kleisliSplitting hDₑ).obj P).A ≅
      sigmaSpec (traceLocus_isObservation (R := P.pres) hDₑ))) ∧
    Nonempty (Relative.ApTrk.{0, v} K₁ ≌ Relative.ApMod.{0, v} K₁) ∧
    Nonempty (Relative.ApTrk.{0, v} K₁ ≌ Relative.SearchMod.{0, v} K₁) ∧
    Nonempty (Relative.ApTrk.{0, v} K₁ ≌ Relative.SplitMod.{0, v} K₁) ∧
    Nonempty (Relative.trackedApprox.{0, v} K₁ ⋙ splittingOf _ Mₑ ≅
      (Relative.trackedApprox.{0, v} K₁ ⋙ semanticOf _ Mₑ) ⋙ pointsOf _ Mₑ) ∧
    HasFiniteProducts (Relative.ApTrk.{0, v} K₁) ∧
    PreservesFiniteProducts (Relative.trackedApprox.{0, v} K₁ ⋙
      ObjectProperty.ι (fun P : Relative.RTSearchable.{0, v} K₁ =>
        Relative.IsModestObject P.pres.B.carrier) ⋙ toEffective _) ∧
    PreservesFiniteProducts (Relative.trackedApprox.{0, v} K₁ ⋙
      ObjectProperty.ι (fun P : Relative.RTSearchable.{0, v} K₁ =>
        Relative.IsModestObject P.pres.B.carrier) ⋙ kleisliSplitting _) ∧
    (∀ {X : (Admitted.doctrine ρₑ σₑ).Algebra} {t : X.A ⟶ (Admitted.doctrine ρₑ σₑ).obj X.A},
      OmegaFunctor.IsAdjoint t X.a → Admitted.HasPositiveBasisIn Mₑ X →
      ∃ Y : Relative.ApTrk.{0, v} K₁,
        Nonempty ((kleisliSplitting hDₑ).obj (Relative.interpretAp K₁ Y) ≅ X)) ∧
    (∀ (L : ∀ A : Effₑ, PartialMapClassifier ρₑ σₑ A) (P : SearchablePresentation hDₑ),
      Nonempty ((kleisliSplitting hDₑ).obj
          (onePlus hDₑ Relative.bot_mem_sigma Relative.two_overt P) ≅
        (Partial.algebraMonad hDₑ L).obj ((kleisliSplitting hDₑ).obj P)) ∧
      (splittingComparison hDₑ).hom.app P ≫
          (Partial.pointAlgebra hDₑ).map (Partial.etaObs (P.pres.observed hDₑ)) ≫
            (pointComparison hDₑ).map
              (onePlusEffectiveIso hDₑ Relative.bot_mem_sigma Relative.two_overt P).inv ≫
              (splittingComparison hDₑ).inv.app
                (onePlus hDₑ Relative.bot_mem_sigma Relative.two_overt P) ≫
                (onePlusSplittingIso hDₑ Relative.bot_mem_sigma Relative.two_overt P L).hom =
        (Partial.algebraMonad hDₑ L).η.app ((kleisliSplitting hDₑ).obj P)) ∧
    (∀ L : ∀ A : Effₑ, PartialMapClassifier ρₑ σₑ A,
      Nonempty ((Partial.observedMonad ρₑ σₑ).toFunctor ⋙ Partial.pointAlgebra hDₑ ≅
        Partial.pointAlgebra hDₑ ⋙ (Partial.algebraMonad hDₑ L).toFunctor) ∧
      ∀ X : ObservedDcpo ρₑ σₑ,
        (Partial.pointAlgebra hDₑ).map (Partial.etaObs X) ≫
            (Partial.comparisonIso hDₑ L X).hom =
          (Partial.algebraMonad hDₑ L).η.app ((Partial.pointAlgebra hDₑ).obj X) ∧
        (Partial.pointAlgebra hDₑ).map (Partial.multObs X) ≫
            (Partial.comparisonIso hDₑ L X).hom =
          (Partial.comparisonIso hDₑ L (Partial.observed X)).hom ≫
            (Partial.algebraMonad hDₑ L).map (Partial.comparisonIso hDₑ L X).hom ≫
              (Partial.algebraMonad hDₑ L).μ.app ((Partial.pointAlgebra hDₑ).obj X)) ∧
    (∀ L : ∀ A : Effₑ, PartialMapClassifier ρₑ σₑ A,
      (∀ Y : Relative.ApTrk.{0, v} K₁,
        Nonempty ((kleisliSplitting hDₑ).obj
            (Relative.interpretAp K₁ (Relative.liftedPresentation Y)) ≅
          (Partial.algebraMonad hDₑ L).obj
            ((kleisliSplitting hDₑ).obj (Relative.interpretAp K₁ Y)))) ∧
      Nonempty (Relative.liftTracked.{0, v} L ⋙ (Relative.trackedSplittingEquiv.{0, v} K₁).functor ≅
        (Relative.trackedSplittingEquiv.{0, v} K₁).functor ⋙ Relative.liftSplit L)) ∧
    (Relative.ExternalPartial.realizeModest.{0, v} (p := K₁)).IsEquivalence ∧
    (∀ P Q : SearchablePresentation hDₑ,
      Nonempty (ObservedDcpo.homObject (observedOf P) (observedOf Q) ≅
        P.pres.roundedMapObject hDₑ P.searchable (observedOf Q)) ∧
      ∀ {Γ Δ : Effₑ} (s : Δ ⟶ Γ)
        (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier),
        familyEquiv P Q Δ (s ≫ φ) = s ≫ familyEquiv P Q Γ φ)

/-- **Theorem B in `Eff`.** Sentences 1–3 are `theoremB_semantic` at the Rosolini dominance of
`RT(K₁, K₁)`, with the tracked clauses of `Relative.theoremB_realizability` and the clause
`Spl(AΣ) ≃ Kar Kl(JΣ)` of `theoremA`. Sentence 4 is `SearchablePresentation.theoremB_searchable`
on the modest bases with the tracked clauses of `Relative.theoremB_realizability`. -/
theorem theoremB_eff : TheoremBEff.{v} := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ := theoremB_semantic hDₑ
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂, q₁₃, q₁₄, q₁₅⟩ :=
    theoremB_searchable hDₑ Mₑ
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, -, -, -, r₁₆⟩ :=
    Relative.theoremB_realizability.{0, v} K₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a₁₄, a₁₅, -⟩ :=
    theoremA hDₑ (PartialSingleton.classifier hDₑ)
  obtain ⟨c₁, c₂, c₃⟩ := q₁₀ (Relative.modest_closedUnderFiniteProducts.{0, v} K₁)
  exact ⟨NativeComparison.sigmaTruth_native, ⟨s₃, r₁, r₁₁, r₁₂⟩, ⟨s₁, s₂⟩,
    ⟨s₄, s₅, s₆, s₇, a₁₄, a₁₅⟩,
    ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, c₁, c₂, c₃, q₁₁, q₁₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀,
      fun L P => q₁₃ Relative.bot_mem_sigma Relative.two_overt L P, q₁₄,
      fun L => r₁₆ L, r₂, q₁₅⟩⟩

end EffectiveDomainTheory
