import EffectiveDomainTheory.ObservedAlgebraic
import EffectiveDomainTheory.ObservedContinuous
import EffectiveDomainTheory.ContinuousComparison
import EffectiveDomainTheory.PointHomObjects
import EffectiveDomainTheory.SearchableSquareCompat
import EffectiveDomainTheory.SearchableRecognition
import EffectiveDomainTheory.SearchableHomObjects
import EffectiveDomainTheory.RelativeAdequacy
import EffectiveDomainTheory.RelativeObservedCovers
import EffectiveDomainTheory.RelativePartialMaps

/-!
# Theorem B (semantic and realizability adequacy)

The manuscript says that Theorem B combines Theorems 4.21, 4.26, 4.30, 4.32, 4.33, 4.50,
5.17, 5.20 and 5.22, Corollary 5.23 and Propositions 4.7 and 5.24. This file collects those
results into three statements. Each conjunct restates a declaration proved earlier. Nothing
new is constructed here.

* `theoremB_semantic`. The locally ordered equivalences `Kl(T̂) ≃ AlgED_Σ`,
  `Kar Kl(T̂) ≃ Cont_Σ` and `Cov_Σ ≃ EDcpo_Σ` (Theorems 4.21, 4.26, 4.30). The
  adjunction `FΣ ⊣ PtΣ` (Theorem 4.32). Its hom-isomorphism is an order isomorphism, and it is
  an isomorphism of internal Ω-categories (`ObservedDcpo.effectivePointHomIso`). The induced
  monad is `JΣ` (`pointMonadIso`). The comparison restricts to `CΣ ≃ Spl(AΣ)`
  (Theorem 4.33).
* `theoremB_searchable`. This is the searchable comparison for any dominance and any class `M`
  of admissible bases.
  * Kleisli splitting is the composite of completion with the point comparison, up to the
    canonical isomorphism (`splittingComparison`).
  * The three edges of the square are equivalences.
  * Kleisli splitting is fully faithful, so it preserves composition and reflects equality of
    maps.
  * Completion and Kleisli splitting preserve finite products. When `M` contains `1` and is
    closed under binary products, so do the edges of the square.
  * Arrows are the trace homomorphisms of the positive observations, and points are the
    `Σ`-characters (Theorem 4.50).
  * When `⊥ ∈ Σ` and `2` is overt, the splitting of `1 + B` is the lifted algebra, compatibly
    with the unit.
  * On arrows the comparison is an isomorphism of internal Ω-categories
    `EDcpoΣ(D_P, D_Q) ≅ Rnd_P(B, PtΣ D_Q)`. So it holds for families over every parameter and
    commutes with substitution (`SearchableHomObjects`).
* `theoremB_realizability`. This is the `RT(B, A)` part.
  * Tracked observed directed-cover presentations characterize all effective dcpos and their
    maps (Theorem 5.17). Tracked partial maps are the modest part of `ParΣ(R)` (Theorem 5.20).
  * Tracked searchable modest presentations characterize `Search_Σ,mod` and `A_Σ,sp`. The
    square commutes up to the canonical comparison (Corollary 5.18, Theorem 5.22).
  * The edges preserve finite products.
  * In the algebraic fragment, an algebra whose canonical compact part has an overt, modest,
    positive basis is a tracked Kleisli splitting (Corollary 5.23).

The intrinsic recognition of Corollary 5.23 in general form is
`SearchablePresentation.mem_splitOf_of_hasPositiveBasisIn` and `canonicalSplittingIso`.
Proposition 5.24 is `semanticIsoOfIso`, `splittingIsoOfIso` and `traceIsoOfIso`, with
`trackedChangeIso` in `RT(B, A)`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad CategoryTheory.Idempotents
open EffectiveTopos.Partiality IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- **Theorem B, semantic adequacy.** These are the locally ordered equivalences
`Kl(T̂) ≃ AlgED_Σ`, `Kar Kl(T̂) ≃ Cont_Σ` and `Cov_Σ ≃ EDcpo_Σ`, and the enriched adjunction
`FΣ ⊣ PtΣ` with induced monad `JΣ`. The comparison restricts to an equivalence
`CΣ ≃ Spl(AΣ)`. -/
theorem theoremB_semantic (hD : IsDominance ρ σ) :
    (∀ {X Y : ObservedKleisli ρ σ} (f g : X ⟶ Y),
      (algebraicEquiv (ρ := ρ) (σ := σ)).functor.map f ≤ algebraicEquiv.functor.map g ↔
        f ≤ g) ∧
    (∀ {X Y : Karoubi (ObservedKleisli ρ σ)} (f g : X ⟶ Y),
      (continuousEquiv (ρ := ρ) (σ := σ)).functor.map f ≤ continuousEquiv.functor.map g ↔
        f ≤ g) ∧
    (∀ {X Y : ObservedPresentation ρ σ} (f g : X ⟶ Y),
      ObservedPresentation.covEquivEffective.functor.map f ≤
          ObservedPresentation.covEquivEffective.functor.map g ↔ f ≤ g) ∧
    (∀ (P : OmegaCat ρ) (D : EffectiveDcpo ρ σ),
      (effectivePointAdj hD).homEquiv P D = (effectivePointHomIso hD P D).toEquiv) ∧
    (∀ (P : OmegaCat ρ) (D : ObservedDcpo ρ σ),
      Nonempty (ObservedDcpo.homObject
          (ObservedPreorder.freeObs (ObservedPreorder.canonical (σ := σ) P)) D ≅
        OmegaCat.functorObject P (ObservedPreorder.ptCat (ObservedPreorder.underlying D)))) ∧
    Nonempty ((effectivePointAdj hD).toMonad ≅ Admitted.monad ρ σ) ∧
    Nonempty (CanonicalRetract ρ σ ≌ (Admitted.doctrine ρ σ).SplitCategory) :=
  ⟨fun f g => kleisliToAlgebraic_order f g, fun f g => karoubiToContinuous_order f g,
    fun f g => ObservedPresentation.covEquivEffective_order f g,
    fun P D => effectivePointAdj_homEquiv hD P D,
    fun P D => ⟨ObservedDcpo.effectivePointHomIso hD P D⟩, ⟨pointMonadIso hD⟩,
    ⟨canonicalEquiv hD⟩⟩

namespace SearchablePresentation

open ApproximationPresentation ObservationAlgebra

/-- **Theorem B, searchable comparison.** This holds for any dominance and any class `M` of
bases.
* Kleisli splitting is completion followed by the point comparison, up to the canonical
  isomorphism.
* The edges of the square are equivalences.
* Kleisli splitting reflects equality of maps and preserves finite products.
* Positive observations are trace homomorphisms on arrows and `Σ`-characters on points.
* The comparison is compatible with domain lifting and with substitution in parameters. -/
theorem theoremB_searchable (hD : IsDominance ρ σ) (M : ObjectProperty C) :
    Nonempty (kleisliSplitting hD ≅ toEffective hD ⋙ pointComparison hD) ∧
    (kleisliSplitting hD).Full ∧ (kleisliSplitting hD).Faithful ∧
    (semanticOf hD M).IsEquivalence ∧ (splittingOf hD M).IsEquivalence ∧
    (pointsOf hD M).IsEquivalence ∧
    Nonempty (splittingOf hD M ≅ semanticOf hD M ⋙ pointsOf hD M) ∧
    PreservesFiniteProducts (toEffective hD) ∧ PreservesFiniteProducts (kleisliSplitting hD) ∧
    (ClosedUnderFiniteProducts M →
      HasFiniteProducts (ApOf hD M) ∧
      PreservesFiniteProducts (ObjectProperty.ι (fun P : SearchablePresentation hD =>
        M P.pres.B.carrier) ⋙ toEffective hD) ∧
      PreservesFiniteProducts (ObjectProperty.ι (fun P : SearchablePresentation hD =>
        M P.pres.B.carrier) ⋙ kleisliSplitting hD)) ∧
    (∀ P Q : SearchablePresentation hD, Nonempty ((P ⟶ Q) ≃
      {h : (Q.pres.traceLocus σ : C) ⟶ (P.pres.traceLocus σ : C) //
        IsHom (traceLocus_isObservation hD) (traceLocus_isObservation hD) h})) ∧
    (∀ P : SearchablePresentation hD, Nonempty (((kleisliSplitting hD).obj P).A ≅
      sigmaSpec (traceLocus_isObservation (R := P.pres) hD))) ∧
    (∀ (hbot : σ.Factors (Truth.bot ρ)) (hover : Overt ρ σ (Two.obj ρ).carrier)
      (L : ∀ A : C, PartialMapClassifier ρ σ A) (P : SearchablePresentation hD),
      Nonempty ((kleisliSplitting hD).obj (onePlus hD hbot hover P) ≅
        (Partial.algebraMonad hD L).obj ((kleisliSplitting hD).obj P))) ∧
    (∀ P Q : SearchablePresentation hD,
      Nonempty (ObservedDcpo.homObject (observedOf P) (observedOf Q) ≅
        P.pres.roundedMapObject hD P.searchable (observedOf Q)) ∧
      ∀ {Γ Δ : C} (s : Δ ⟶ Γ)
        (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier),
        familyEquiv P Q Δ (s ≫ φ) = s ≫ familyEquiv P Q Γ φ) :=
  ⟨⟨splittingComparison hD⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨squareComparison hD M⟩, inferInstance, inferInstance,
    fun hM => ⟨ApOf.hasFiniteProducts hD hM, ApOf.preservesFiniteProducts_semantic hD hM,
      ApOf.preservesFiniteProducts_splitting hD hM⟩,
    fun _ _ => ⟨observationEquiv hD⟩, fun P => ⟨splittingSpecIso hD P⟩,
    fun hbot hover L P => ⟨onePlusSplittingIso hD hbot hover P L⟩,
    fun P Q => ⟨⟨homObjectIso P Q⟩, fun s φ => familyEquiv_subst P Q s φ⟩⟩

end SearchablePresentation

end EffectiveDomainTheory

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open SearchablePresentation

variable {A : Type u} (p : RelativePCA A)

/-- **Theorem B, realizability adequacy** in `RT(B, A)`.
* Tracked observed directed-cover presentations characterize all effective dcpos and their maps
  (Theorem 5.17).
* Tracked partial maps are the modest part of `ParΣ(R)` (Theorem 5.20).
* Tracked searchable modest presentations characterize `Search_Σ,mod` and `A_Σ,sp`. The square
  commutes up to the canonical comparison, and its edges preserve finite products
  (Corollary 5.18, Theorem 5.22).
* In the algebraic fragment, the presentation is recognized by the canonical compact part
  (Corollary 5.23). -/
theorem theoremB_realizability :
    Nonempty (TrackedCov.{u, v} p ≌ RTEffectiveDcpo.{u, v} p) ∧
    (ExternalPartial.realizeModest (p := p)).IsEquivalence ∧
    Nonempty (ApTrk.{u, v} p ≌ ApMod.{u, v} p) ∧
    Nonempty (ApTrk.{u, v} p ≌ SearchMod.{u, v} p) ∧
    Nonempty (ApTrk.{u, v} p ≌ SplitMod.{u, v} p) ∧
    Nonempty (trackedApprox.{u, v} p ⋙ splittingOf _ (modest.{u, v} p) ≅
      (trackedApprox.{u, v} p ⋙ semanticOf _ (modest.{u, v} p)) ⋙
        pointsOf _ (modest.{u, v} p)) ∧
    HasFiniteProducts (ApTrk.{u, v} p) ∧
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTSearchable.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        toEffective _) ∧
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTSearchable.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        kleisliSplitting _) ∧
    (∀ {X : (Admitted.doctrine (truthRepresentation.{u, v} (p := p))
        (sigmaTruth.{u, v} p)).Algebra}
      {t : X.A ⟶ (Admitted.doctrine _ (sigmaTruth.{u, v} p)).obj X.A},
      OmegaFunctor.IsAdjoint t X.a → Admitted.HasPositiveBasisIn (modest.{u, v} p) X →
      ∃ Y : ApTrk.{u, v} p,
        Nonempty ((kleisliSplitting (rosoliniDominance.{u, v} (p := p))).obj (interpretAp p Y) ≅
          X)) :=
  ⟨⟨trackedCovEquiv p⟩, inferInstance, ⟨trackedApproxEquiv p⟩, ⟨trackedSemanticEquiv p⟩,
    ⟨trackedSplittingEquiv p⟩, ⟨trackedSquare p⟩, inferInstance, inferInstance, inferInstance,
    fun h hX => exists_tracked_canonical p h hX⟩

end EffectiveDomainTheory.Relative
