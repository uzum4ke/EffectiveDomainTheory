import EffectiveDomainTheory.PartialFunctions.ChuRepresentation

/-!
# Automatic extension from full observations (§31)

Theorem 31.3 characterizes the maps `Pt D → Pt E` that extend to effective maps `D → E` by an
observation transpose. The text after it isolates the content of automatic continuity: if the
restriction `R_D : O_D → Σ^{Pt D}` is an isomorphism, then every map `Pt D → Pt E` has the
required transpose, so it extends uniquely.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.ObservedDcpo

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open ObservedPreorder (underlying)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {hD : IsDominance ρ σ} {D E : ObservedDcpo ρ σ}

/-- **§31: if `R_D` is an isomorphism, every map `Pt D → Pt E` extends to a unique effective
map `D → E`.** Its observation transpose is `Σ^f` conjugated by the restriction maps. -/
theorem exists_unique_extension_of_isIso (hDs : HasEffectiveBasis hD D)
    (hEs : HasEffectiveBasis hD E) [IsIso (ObservedPreorder.restrictObs (underlying D))]
    (f : ((underlying D).points : C) ⟶ ((underlying E).points : C)) :
    ∃! F : D ⟶ E, ptMap' F = f := by
  obtain ⟨F, hF⟩ := (extends_iff hDs hEs f).mpr
    ⟨ObservedPreorder.restrictObs (underlying E) ≫ Code.pre f ≫
        inv (ObservedPreorder.restrictObs (underlying D)), by
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  exact ⟨F, hF, fun F' hF' => eq_of_ptMap_eq hDs (hF'.trans hF.symm)⟩

end EffectiveDomainTheory.ObservedDcpo
