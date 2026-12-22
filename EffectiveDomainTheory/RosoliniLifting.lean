import EffectiveDomainTheory.RosoliniLattice
import EffectiveDomainTheory.LiftedCoordinates
import EffectiveDomainTheory.SearchableSquareCompat

/-!
# Domain lifting over the Rosolini object (Theorem 4.53, §4.12.1, Theorem 5.22)

The `1 + B` clause of Theorem 4.53, the coordinate lemmas of §4.12.1 and the domain-lifting
clause of Theorem 5.22 use two facts about `Σ`: `⊥ ∈ Σ`, and the chain `2` is overt. For an
arbitrary dominance these are hypotheses (`hbot`, `hover`). For the Rosolini object they are
Lemma 2.4 and Lemma 2.13 (`IsRosolini.bot_mem`, `IsRosolini.overt_two`). This file states the
results for the Rosolini object with no further hypothesis:

* `IsRosolini.isSearchable_onePlus`, `IsRosolini.liftObservedIso`: **Theorem 4.53**, `1 + B`
  clause.
* `IsRosolini.toLift_mem_points`, `IsRosolini.admissible_extent_toLift`,
  `IsRosolini.admissible_value_toLift`, `IsRosolini.admissible_memberFamily_ofLift`: §4.12.1.
* `IsRosolini.onePlusSplittingIso`: **Theorem 5.22**, domain lifting.
* `Relative.isSearchable_onePlus`, `Relative.liftObservedIso`: Theorem 4.53 in `RT(B, A)`, for
  its realizability `Σ`. Theorem 5.22's lifting clause in `RT(B, A)` is
  `Relative.liftedSplittingIso` (`RelativeLifting`), which discharges the same two facts with
  `Relative.bot_mem_sigma` and `Relative.two_overt`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open ObservedDcpo (pts)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace IsRosolini

variable {𝒩 : NumeralObject C}

/-- **Theorem 4.53** for the Rosolini object: `(1 + B, ρ̃)` is a searchable presentation. -/
theorem isSearchable_onePlus (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    {R : ApproximationPresentation ρ} (hR : R.IsSearchable σ) : R.onePlus.IsSearchable σ :=
  hR.onePlus hD h.bot_mem h.overt_two

/-- **Theorem 4.53**, last assertion, for the Rosolini object: the rounded completion of `1 + B`
with its observations is the observed lift `((D_r)⊥, ⟨O_r⁺⟩)`. -/
def liftObservedIso (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    (R : ApproximationPresentation ρ) (hR : R.IsSearchable σ) :
    R.onePlus.observed hD ≅ Partial.observed (R.observed hD) :=
  R.observedIso hD h.bot_mem h.overt_two hR

/-- §4.12.1 for the Rosolini object: a rounded ideal of `1 + B` with semidecidable membership is
an effective point of the lift. -/
theorem toLift_mem_points (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    {R : ApproximationPresentation ρ} (hR : R.IsSearchable σ)
    {J : Γ ⟶ R.onePlus.rounded.carrier} (hJ : Admissible ρ σ (R.onePlus.memberFamily J)) :
    (pts (Partial.observed (R.observed hD))).Factors (J ≫ R.toLift) :=
  ApproximationPresentation.toLift_mem_points hD h.bot_mem h.overt_two hR hJ

/-- §4.12.1 for the Rosolini object: semidecidable membership gives a semidecision of
definedness. -/
theorem admissible_extent_toLift (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    {R : ApproximationPresentation ρ} (hR : R.IsSearchable σ)
    {J : Γ ⟶ R.onePlus.rounded.carrier} (hJ : Admissible ρ σ (R.onePlus.memberFamily J)) :
    Admissible ρ σ (Partial.extent (L := omegaLift ρ) (J ≫ R.toLift)) :=
  ApproximationPresentation.admissible_extent_toLift hD h.bot_mem h.overt_two hR hJ

/-- §4.12.1 for the Rosolini object: semidecidable membership gives a semidecision of every
observation made after definition. -/
theorem admissible_value_toLift (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    {R : ApproximationPresentation ρ} (hR : R.IsSearchable σ)
    {J : Γ ⟶ R.onePlus.rounded.carrier} (hJ : Admissible ρ σ (R.onePlus.memberFamily J))
    {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : (R.obs σ).Factors U) :
    Admissible ρ σ (Points.value (Partial.obj (omegaLift ρ) R.rounded) (J ≫ R.toLift)
      (U ≫ Partial.positive R.rounded)) :=
  ApproximationPresentation.admissible_value_toLift hD h.bot_mem h.overt_two hR hJ hU

/-- §4.12.1 for the Rosolini object, conversely: a semidecision of an extent and of the value
under it supply all the lifted coordinates. -/
theorem admissible_memberFamily_ofLift (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    {R : ApproximationPresentation ρ} (hR : R.IsSearchable σ)
    {s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj}
    (hs : Admissible ρ σ (Partial.extent (L := omegaLift ρ) s))
    (hx : ∀ ⦃T : C⦄ (k : T ⟶ Γ) (x : T ⟶ R.rounded.carrier),
      k ≫ s = x ≫ (omegaLift ρ R.rounded.carrier).defined → Admissible ρ σ (R.memberFamily x)) :
    Admissible ρ σ (R.onePlus.memberFamily (s ≫ R.ofLift)) :=
  ApproximationPresentation.admissible_memberFamily_ofLift hD h.bot_mem h.overt_two hR hs hx

/-- **Theorem 5.22**, domain lifting, for the Rosolini object: the Kleisli splitting of `1 + B` is
the lifted algebra `L̃Σ A_r`. -/
def onePlusSplittingIso (h : IsRosolini ρ σ 𝒩) (hD : IsDominance ρ σ)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) (P : SearchablePresentation hD) :
    (SearchablePresentation.kleisliSplitting hD).obj
        (SearchablePresentation.onePlus hD h.bot_mem h.overt_two P) ≅
      (Partial.algebraMonad hD L).obj ((SearchablePresentation.kleisliSplitting hD).obj P) :=
  SearchablePresentation.onePlusSplittingIso hD h.bot_mem h.overt_two P L

end IsRosolini

/-! ## The case `RT(B, A)` -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

variable {A : Type u} {p : RelativePCA A}

/-- **Theorem 4.53 in `RT(B, A)`**: `(1 + B, ρ̃)` is a searchable presentation. -/
theorem isSearchable_onePlus {R : ApproximationPresentation (truthRepresentation.{u, v} (p := p))}
    (hR : R.IsSearchable (sigmaTruth.{u, v} p)) : R.onePlus.IsSearchable (sigmaTruth.{u, v} p) :=
  hR.onePlus rosoliniDominance bot_mem_sigma two_overt

/-- **Theorem 4.53**, last assertion, in `RT(B, A)`. -/
def liftObservedIso (R : ApproximationPresentation (truthRepresentation.{u, v} (p := p)))
    (hR : R.IsSearchable (sigmaTruth.{u, v} p)) :
    R.onePlus.observed rosoliniDominance ≅ Partial.observed (R.observed rosoliniDominance) :=
  R.observedIso rosoliniDominance bot_mem_sigma two_overt hR

end Relative

end EffectiveDomainTheory
