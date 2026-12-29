import EffectiveDomainTheory.Realizers.RelativeLifting

/-!
# Domain lifting of completions, naturally (Corollary 26.6, Theorem 29.1)

RelativeLifting shows that Kleisli splitting carries lifting of tracked presentations to the monad
`L̃Σ` on algebras, naturally in tracked approximable relations. This file proves the same for the
semantic completions `D_r`:

* `EffectiveDcpo.lift` is domain lifting `D ↦ D⊥` on effective dcpos, and `Pt(D⊥) ≅ LΣ Pt D` is
  natural in `D` (`EffectiveDcpo.liftPointsIso`).
* The completions of modest bases are closed under it (`Relative.liftSearch`), and `Pt` carries it
  to `L̃Σ` (`Relative.liftSearchPoints`).
* Completion carries lifting of tracked presentations to domain lifting, naturally in tracked
  approximable relations (`Relative.trackedSemanticLift`). Under the square of Theorem 29.1 this is
  the comparison for Kleisli splitting (`Relative.trackedSquare_lift`). The argument is general
  (`commuteOfSquare`).
* Lifting of tracked presentations is the presentation with basis `1 + B`
  (`Relative.liftTrackedIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

section Square

/-! ## Endofunctors along a square of equivalences -/

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒯 : Type u₁} [Category.{v₁} 𝒯] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
variable {𝒜 : Type u₃} [Category.{v₃} 𝒜]
variable {K : 𝒯 ⥤ 𝒜} {S : 𝒯 ⥤ 𝒮} {P : 𝒮 ⥤ 𝒜} [P.Full] [P.Faithful] (e : K ≅ S ⋙ P)
variable {l : 𝒯 ⥤ 𝒯} {l' : 𝒮 ⥤ 𝒮} {l'' : 𝒜 ⥤ 𝒜} (α : l ⋙ K ≅ K ⋙ l'') (β : l' ⋙ P ≅ P ⋙ l'')

/-- Let `K ≅ P S` with `P` full and faithful. When `K` and `P` commute with given endofunctors, so
does `S`. -/
def commuteOfSquare : l ⋙ S ≅ S ⋙ l' :=
  Functor.fullyFaithfulCancelRight P
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft l e.symm ≪≫ α ≪≫
      Functor.isoWhiskerRight e l'' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft S β.symm ≪≫ (Functor.associator _ _ _).symm)

/-- The square carries the comparison for `S` to the comparison for `K`. -/
theorem commuteOfSquare_hom_app (X : 𝒯) :
    e.hom.app (l.obj X) ≫ P.map ((commuteOfSquare e α β).hom.app X) ≫ β.hom.app (S.obj X) =
      α.hom.app X ≫ l''.map (e.hom.app X) := by
  simp [commuteOfSquare]

end Square

namespace EffectiveDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- **Domain lifting** `D ↦ D⊥` on effective dcpos (Theorem 22.2). -/
def lift : EffectiveDcpo ρ σ ⥤ EffectiveDcpo ρ σ :=
  toObservedDcpo ⋙ (Partial.observedMonad ρ σ).toFunctor ⋙ ofObservedDcpo

/-- `Pt(D⊥) ≅ LΣ Pt D` as algebras, naturally in the effective dcpo `D` (Corollary 23.2). -/
def liftPointsIso (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A) :
    lift ⋙ pointComparison hD ≅
      pointComparison hD ⋙ (Partial.algebraMonad hD L).toFunctor :=
  NatIso.ofComponents (fun D => Partial.comparisonIso hD L (toObservedDcpo.obj D))
    fun f => Partial.comparisonIso_natural hD L (toObservedDcpo.map f)

/-- **Theorem 22.2**, last assertion: the completion of `1 + B` is the lift of the completion of
`B`. -/
def onePlusLiftIso {hD : IsDominance ρ σ} (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) (P : EffectiveBasis hD) :
    (EffectiveBasis.toEffective hD).obj (EffectiveBasis.onePlus hD hbot hover P) ≅
      lift.obj ((EffectiveBasis.toEffective hD).obj P) :=
  EffectiveBasis.onePlusEffectiveIso hD hbot hover P

end EffectiveDcpo

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveBasis

variable {A : Type u} {p : RelativePCA A} [Nontrivial A]

/-- The completions of modest effective bases are closed under domain lifting. -/
theorem search_lift (D : SearchMod.{u, v} p) : ∃ P : RTEffectiveBasis.{u, v} p,
    modest.{u, v} p P.pres.B.carrier ∧
      Nonempty ((toEffective (rosoliniDominance.{u, v} (p := p))).obj P ≅
        EffectiveDcpo.lift.obj D.obj) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := D.property
  have i := EffectiveDcpo.onePlusLiftIso (hD := rosoliniDominance.{u, v} (p := p))
    bot_mem_sigma two_overt P
  exact ⟨onePlus _ bot_mem_sigma two_overt P, IsModestObject.onePlus hP,
    ⟨i.trans (EffectiveDcpo.lift.mapIso e)⟩⟩

variable (p) in
/-- Domain lifting on `Search_Σ,mod`. -/
def liftSearch : SearchMod.{u, v} p ⥤ SearchMod.{u, v} p :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ EffectiveDcpo.lift) search_lift

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation.{u, v} (sigmaTruth.{u, v} p) Y)

/-- `Pt` carries domain lifting on `Search_Σ,mod` to `L̃Σ` on `A_Σ,sp`, naturally. -/
def liftSearchPoints : liftSearch.{u, v} p ⋙ pointsOf _ (modest.{u, v} p) ≅
    pointsOf _ (modest.{u, v} p) ⋙ liftSplit L :=
  NatIso.ofComponents
    (fun D => ObjectProperty.isoMk _ ((EffectiveDcpo.liftPointsIso rosoliniDominance L).app D.obj))
    fun f => ObjectProperty.hom_ext _
      ((EffectiveDcpo.liftPointsIso rosoliniDominance L).hom.naturality f.hom)

variable (p) in
/-- The square of Theorem 29.1 (`trackedSquare`), as a comparison of the two equivalences. -/
def trackedEquivSquare : (trackedSplittingEquiv.{u, v} p).functor ≅
    (trackedSemanticEquiv.{u, v} p).functor ⋙ pointsOf _ (modest.{u, v} p) :=
  trackedSquare.{u, v} p

/-- **Corollary 26.6 and Theorem 29.1**, domain lifting: completion carries lifting of tracked
presentations to domain lifting `D ↦ D⊥`, naturally in tracked approximable relations. -/
def trackedSemanticLift : liftTracked.{u, v} L ⋙ (trackedSemanticEquiv.{u, v} p).functor ≅
    (trackedSemanticEquiv.{u, v} p).functor ⋙ liftSearch.{u, v} p :=
  commuteOfSquare (trackedEquivSquare.{u, v} p) (trackedLiftComparison L) (liftSearchPoints L)

/-- **The square of Theorem 29.1 is compatible with domain lifting**: under it the comparison for
the completions `D_r` is the comparison for the splittings `A_r`. -/
theorem trackedSquare_lift (Y : ApTrk.{u, v} p) :
    (trackedEquivSquare.{u, v} p).hom.app ((liftTracked L).obj Y) ≫
        (pointsOf _ (modest.{u, v} p)).map ((trackedSemanticLift L).hom.app Y) ≫
          (liftSearchPoints L).hom.app ((trackedSemanticEquiv.{u, v} p).functor.obj Y) =
      (trackedLiftComparison L).hom.app Y ≫
        (liftSplit L).map ((trackedEquivSquare.{u, v} p).hom.app Y) :=
  commuteOfSquare_hom_app (trackedEquivSquare.{u, v} p) (trackedLiftComparison L)
    (liftSearchPoints L) Y

/-- **Lifting of tracked presentations adjoins a least basis element**: on objects it is the tracked
presentation with basis `1 + B`. -/
def liftTrackedIso (Y : ApTrk.{u, v} p) : (liftTracked L).obj Y ≅ liftedPresentation Y :=
  (trackedSplittingEquiv.{u, v} p).functor.preimageIso
    ((trackedLiftComparison L).app Y ≪≫ (ObjectProperty.isoMk _ (liftedSplittingIso L Y)).symm)

end Relative

end EffectiveDomainTheory
