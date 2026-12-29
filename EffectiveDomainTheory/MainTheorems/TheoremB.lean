import EffectiveDomainTheory.DomainTheory.ObservedAlgebraic
import EffectiveDomainTheory.DomainTheory.ObservedContinuous
import EffectiveDomainTheory.DomainTheory.ContinuousComparison
import EffectiveDomainTheory.DomainTheory.PointHomObjects
import EffectiveDomainTheory.Realizers.EffectiveBasisSquareCompat
import EffectiveDomainTheory.Realizers.EffectiveBasisRecognition
import EffectiveDomainTheory.Realizers.EffectiveBasisHomObjects
import EffectiveDomainTheory.Realizers.RelativeAdequacy
import EffectiveDomainTheory.Realizers.RelativeObservedCovers
import EffectiveDomainTheory.Realizers.RelativePartialMaps
import EffectiveDomainTheory.Realizers.RelativeLifting

/-!
# Theorem B (semantic and numerical presentations)

The manuscript, *Synthetic Computability via Effective Domain Theory*, makes the
comparison of Theorem B on effective bases explicit in Theorems 19.3, 19.10 and 20.1, and treats
arbitrary carriers and the recognition by compact elements in Theorems 26.5 and 29.1 and Corollary
29.2. This file collects the results behind Theorem B into three statements: Theorems 15.3, 15.8,
16.4, 18.1, 18.2, 21.2, 26.5, 27.1 and 29.1, Corollary 29.2 and Propositions 11.4 and 29.3. Each
conjunct restates a declaration proved earlier. Nothing new is constructed here. The theorem itself,
stated in `Eff` part by part, is `TheoremBEff`.

* `theoremB_semantic`. The locally ordered equivalences `Kl(T̂) ≃ AlgED_Σ`,
  `Kar Kl(T̂) ≃ Cont_Σ` and `Cov_Σ ≃ EDcpo_Σ` (Theorems 15.3, 15.8, 16.4). The
  adjunction `FΣ ⊣ PtΣ` (Theorem 18.1). Its hom-isomorphism is an order isomorphism, and it is
  an isomorphism of internal Ω-categories (`ObservedDcpo.effectivePointHomIso`). The induced
  monad is `JΣ` (`pointMonadIso`). The comparison restricts to `CΣ ≃ Spl(AΣ)`
  (Theorem 18.2).
* `theoremB_effectiveBases`. This is the comparison of effective bases for any dominance and any
  class `M` of admissible bases.
  * Kleisli splitting is the composite of completion with the point comparison, up to the
    canonical isomorphism (`splittingComparison`).
  * The three edges of the square are equivalences.
  * Kleisli splitting is fully faithful, so it preserves composition and reflects equality of
    maps.
  * Completion and Kleisli splitting preserve finite products. When `M` contains `1` and is
    closed under binary products, so do the edges of the square.
  * Arrows are the trace homomorphisms of the semidecidable observations, and points are the
    `Σ`-characters (Theorem 21.2).
  * When `⊥ ∈ Σ` and `2` is overt, the splitting of `1 + B` is the lifted algebra, compatibly
    with the unit.
  * On arrows the comparison is an isomorphism of internal Ω-categories
    `EDcpoΣ(D_P, D_Q) ≅ Rnd_P(B, PtΣ D_Q)`. So it holds for families over every parameter and
    commutes with substitution (`EffectiveBasisHomObjects`).
* `theoremB_realizability`. This is the `RT(B, A)` part.
  * Tracked observed directed-cover presentations characterize all effective dcpos and their
    maps (Theorem 26.5). Tracked partial maps are the modest part of `ParΣ(R)` (Theorem 27.1).
  * Tracked modest effective bases characterize `Search_Σ,mod` and `A_Σ,sp`. The
    square commutes up to the canonical comparison (Corollary 26.6, Theorem 29.1).
  * The edges preserve finite products.
  * In the algebraic fragment, an algebra whose canonical compact part has an overt, modest,
    semidecidable basis is a tracked Kleisli splitting (Corollary 29.2).

The intrinsic recognition of Corollary 29.2 in general form is
`EffectiveBasis.mem_splitOf_of_hasSemidecidableBasisIn` and `canonicalSplittingIso`.
Proposition 29.3 is `semanticIsoOfIso`, `splittingIsoOfIso` and `traceIsoOfIso`, with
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
    Nonempty (CanonicalRetract ρ σ ≌ (Admitted.submonad ρ σ).SplitCategory) :=
  ⟨fun f g => kleisliToAlgebraic_order f g, fun f g => karoubiToContinuous_order f g,
    fun f g => ObservedPresentation.covEquivEffective_order f g,
    fun P D => effectivePointAdj_homEquiv hD P D,
    fun P D => ⟨ObservedDcpo.effectivePointHomIso hD P D⟩, ⟨pointMonadIso hD⟩,
    ⟨canonicalEquiv hD⟩⟩

namespace EffectiveBasis

open AbstractBasis ObservationAlgebra

/-- **Theorem B, comparison of effective bases.** This holds for any dominance and any class `M` of
bases.
* Kleisli splitting is completion followed by the point comparison, up to the canonical
  isomorphism.
* The edges of the square are equivalences.
* Kleisli splitting reflects equality of maps and preserves finite products.
* Semidecidable observations are trace homomorphisms on arrows and `Σ`-characters on points.
* The comparison is compatible with domain lifting, including unit and multiplication, and with
  substitution in parameters. -/
theorem theoremB_effectiveBases (hD : IsDominance ρ σ) (M : ObjectProperty C) :
    Nonempty (kleisliSplitting hD ≅ toEffective hD ⋙ pointComparison hD) ∧
    (kleisliSplitting hD).Full ∧ (kleisliSplitting hD).Faithful ∧
    (semanticOf hD M).IsEquivalence ∧ (splittingOf hD M).IsEquivalence ∧
    (pointsOf hD M).IsEquivalence ∧
    Nonempty (splittingOf hD M ≅ semanticOf hD M ⋙ pointsOf hD M) ∧
    PreservesFiniteProducts (toEffective hD) ∧ PreservesFiniteProducts (kleisliSplitting hD) ∧
    (ClosedUnderFiniteProducts M →
      HasFiniteProducts (ApOf hD M) ∧
      PreservesFiniteProducts (ObjectProperty.ι (fun P : EffectiveBasis hD =>
        M P.pres.B.carrier) ⋙ toEffective hD) ∧
      PreservesFiniteProducts (ObjectProperty.ι (fun P : EffectiveBasis hD =>
        M P.pres.B.carrier) ⋙ kleisliSplitting hD)) ∧
    (∀ P Q : EffectiveBasis hD, Nonempty ((P ⟶ Q) ≃
      {h : (Q.pres.traceLocus σ : C) ⟶ (P.pres.traceLocus σ : C) //
        IsHom (traceLocus_isObservation hD) (traceLocus_isObservation hD) h})) ∧
    (∀ P : EffectiveBasis hD, Nonempty (((kleisliSplitting hD).obj P).A ≅
      sigmaSpec (traceLocus_isObservation (R := P.pres) hD))) ∧
    (∀ (hbot : σ.Factors (Truth.bot ρ)) (hover : Overt ρ σ (Two.obj ρ).carrier)
      (L : ∀ A : C, PartialMapClassifier ρ σ A) (P : EffectiveBasis hD),
      Nonempty ((kleisliSplitting hD).obj (onePlus hD hbot hover P) ≅
        (Partial.algebraMonad hD L).obj ((kleisliSplitting hD).obj P)) ∧
      (splittingComparison hD).hom.app P ≫
          (Partial.pointAlgebra hD).map (Partial.etaObs (P.pres.observed hD)) ≫
            (pointComparison hD).map (onePlusEffectiveIso hD hbot hover P).inv ≫
              (splittingComparison hD).inv.app (onePlus hD hbot hover P) ≫
                (onePlusSplittingIso hD hbot hover P L).hom =
        (Partial.algebraMonad hD L).η.app ((kleisliSplitting hD).obj P)) ∧
    (∀ L : ∀ A : C, PartialMapClassifier ρ σ A,
      Nonempty ((Partial.observedMonad ρ σ).toFunctor ⋙ Partial.pointAlgebra hD ≅
        Partial.pointAlgebra hD ⋙ (Partial.algebraMonad hD L).toFunctor) ∧
      ∀ X : ObservedDcpo ρ σ,
        (Partial.pointAlgebra hD).map (Partial.etaObs X) ≫ (Partial.comparisonIso hD L X).hom =
          (Partial.algebraMonad hD L).η.app ((Partial.pointAlgebra hD).obj X) ∧
        (Partial.pointAlgebra hD).map (Partial.multObs X) ≫ (Partial.comparisonIso hD L X).hom =
          (Partial.comparisonIso hD L (Partial.observed X)).hom ≫
            (Partial.algebraMonad hD L).map (Partial.comparisonIso hD L X).hom ≫
              (Partial.algebraMonad hD L).μ.app ((Partial.pointAlgebra hD).obj X)) ∧
    (∀ P Q : EffectiveBasis hD,
      Nonempty (ObservedDcpo.homObject (observedOf P) (observedOf Q) ≅
        P.pres.approximableMapObject hD P.isEffective (observedOf Q)) ∧
      ∀ {Γ Δ : C} (s : Δ ⟶ Γ)
        (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier),
        familyEquiv P Q Δ (s ≫ φ) = s ≫ familyEquiv P Q Γ φ) :=
  ⟨⟨splittingComparison hD⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨squareComparison hD M⟩, inferInstance, inferInstance,
    fun hM => ⟨ApOf.hasFiniteProducts hD hM, ApOf.preservesFiniteProducts_semantic hD hM,
      ApOf.preservesFiniteProducts_splitting hD hM⟩,
    fun _ _ => ⟨observationEquiv hD⟩, fun P => ⟨splittingSpecIso hD P⟩,
    fun hbot hover L P => ⟨⟨onePlusSplittingIso hD hbot hover P L⟩,
      onePlusSplittingIso_eta hD hbot hover P L⟩,
    fun L => ⟨⟨Partial.comparisonNatIso hD L⟩, fun X =>
      ⟨Partial.comparisonIso_eta hD L X, Partial.comparisonIso_mult hD L X⟩⟩,
    fun P Q => ⟨⟨homObjectIso P Q⟩, fun s φ => familyEquiv_subst P Q s φ⟩⟩

end EffectiveBasis

end EffectiveDomainTheory

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open EffectiveBasis

variable {A : Type u} (p : RelativePCA A)

/-- **Theorem B, realizability adequacy** in `RT(B, A)`.
* Tracked observed directed-cover presentations characterize all effective dcpos and their maps
  (Theorem 26.5).
* Tracked partial maps are the modest part of `ParΣ(R)` (Theorem 27.1).
* Tracked modest effective bases characterize `Search_Σ,mod` and `A_Σ,sp`. The square
  commutes up to the canonical comparison, and its edges preserve finite products
  (Corollary 26.6, Theorem 29.1).
* In the algebraic fragment, the presentation is recognized by the canonical compact part
  (Corollary 29.2), and empty-cover tracked presentations are the algebraic effective dcpos
  (Theorem 26.5, algebraic clause).
* The comparisons are compatible with substitution in parameters: for tracked covers
  (`trackedFamilyEquiv_subst`) and for effective bases (`familyEquiv_subst`).
* Semidecidable observations: arrows are trace homomorphisms and points are `Σ`-characters.
* Domain lifting: every effective basis lifts to `1 + B`, whose Kleisli splitting is
  `L̃Σ A_r`. Here `⊥ ∈ Σ` and the overtness of `2` are discharged (`bot_mem_sigma`,
  `two_overt`). The unit clause, and the naturality, unit and multiplication of the partiality
  comparison, carry no hypothesis: they are the clauses of `theoremB_effectiveBases` at
  `rosoliniDominance`. When `A` has two distinct elements, the lift of a tracked
  modest presentation is again tracked and modest, naturally in tracked approximable relations
  (`liftedSplittingIso`, `trackedLiftComparison`). Over the one-element pca this fails
  (`Relative.not_modest_onePlus_unit`). -/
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
      ObjectProperty.ι (fun P : RTEffectiveBasis.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        toEffective _) ∧
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTEffectiveBasis.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        kleisliSplitting _) ∧
    (∀ {X : (Admitted.submonad (truthRepresentation.{u, v} (p := p))
        (sigmaTruth.{u, v} p)).Algebra}
      {t : X.A ⟶ (Admitted.submonad _ (sigmaTruth.{u, v} p)).obj X.A},
      OmegaFunctor.IsAdjoint t X.a → Admitted.HasSemidecidableBasisIn (modest.{u, v} p) X →
      ∃ Y : ApTrk.{u, v} p,
        Nonempty ((kleisliSplitting (rosoliniDominance.{u, v} (p := p))).obj (interpretAp p Y) ≅
          X)) ∧
    Nonempty (EmptyCoverTrackedCov.{u, v} p ≌ RTAlgebraicEffectiveDcpo.{u, v} p) ∧
    (∀ (X Y : TrackedCovPresentation.{u, v} p) {Γ Δ : RealizabilityObject.{u, max u v} p}
      (s : Δ ⟶ Γ) (φ : Γ ⟶ (ObservedDcpo.homObject (interpretCov p X).completion
        (interpretCov p Y).completion).carrier),
      trackedFamilyEquiv X Y Δ (s ≫ φ) = s ≫ trackedFamilyEquiv X Y Γ φ) ∧
    (∀ P Q : RTEffectiveBasis.{u, v} p,
      Nonempty (ObservedDcpo.homObject (observedOf P) (observedOf Q) ≅
        P.pres.approximableMapObject rosoliniDominance P.isEffective (observedOf Q)) ∧
      ∀ {Γ Δ : RealizabilityObject.{u, max u v} p} (s : Δ ⟶ Γ)
        (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier),
        familyEquiv P Q Δ (s ≫ φ) = s ≫ familyEquiv P Q Γ φ) ∧
    (∀ P Q : RTEffectiveBasis.{u, v} p, Nonempty ((P ⟶ Q) ≃
      {h : (Q.pres.traceLocus (sigmaTruth.{u, v} p) : RealizabilityObject.{u, max u v} p) ⟶
          (P.pres.traceLocus (sigmaTruth.{u, v} p) : RealizabilityObject.{u, max u v} p) //
        ObservationAlgebra.IsHom
          (AbstractBasis.traceLocus_isObservation rosoliniDominance)
          (AbstractBasis.traceLocus_isObservation rosoliniDominance) h})) ∧
    (∀ (L : ∀ Y : RealizabilityObject.{u, max u v} p,
        PartialMapClassifier truthRepresentation.{u, v} (sigmaTruth.{u, v} p) Y),
      (∀ P : RTEffectiveBasis.{u, v} p,
        Nonempty ((kleisliSplitting rosoliniDominance).obj
            (onePlus rosoliniDominance bot_mem_sigma two_overt P) ≅
          (Partial.algebraMonad rosoliniDominance L).obj
            ((kleisliSplitting rosoliniDominance).obj P)))) ∧
    (∀ [Nontrivial A] (L : ∀ Y : RealizabilityObject.{u, max u v} p,
        PartialMapClassifier truthRepresentation.{u, v} (sigmaTruth.{u, v} p) Y),
      (∀ Y : ApTrk.{u, v} p,
        Nonempty ((kleisliSplitting (rosoliniDominance.{u, v} (p := p))).obj
            (interpretAp p (liftedPresentation Y)) ≅
          (Partial.algebraMonad rosoliniDominance L).obj
            ((kleisliSplitting rosoliniDominance).obj (interpretAp p Y)))) ∧
      Nonempty (liftTracked.{u, v} L ⋙ (trackedSplittingEquiv.{u, v} p).functor ≅
        (trackedSplittingEquiv.{u, v} p).functor ⋙ liftSplit L)) :=
  ⟨⟨trackedCovEquiv p⟩, inferInstance, ⟨trackedApproxEquiv p⟩, ⟨trackedSemanticEquiv p⟩,
    ⟨trackedSplittingEquiv p⟩, ⟨trackedSquare p⟩, inferInstance, inferInstance, inferInstance,
    fun h hX => exists_tracked_canonical p h hX, ⟨emptyCoverEquiv p⟩,
    fun X Y _ _ s φ => trackedFamilyEquiv_subst X Y s φ,
    fun P Q => ⟨⟨homObjectIso P Q⟩, fun s φ => familyEquiv_subst P Q s φ⟩,
    fun _ _ => ⟨observationEquiv _⟩,
    fun L P => ⟨onePlusSplittingIso _ bot_mem_sigma two_overt P L⟩,
    fun L => ⟨fun Y => ⟨liftedSplittingIso L Y⟩, ⟨trackedLiftComparison L⟩⟩⟩

end EffectiveDomainTheory.Relative
