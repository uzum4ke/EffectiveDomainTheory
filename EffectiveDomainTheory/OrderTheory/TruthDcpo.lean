import EffectiveDomainTheory.Foundations.TruthValues
import EffectiveDomainTheory.OrderTheory.Dcpo

/-! # Truth values as a dcpo -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Truth

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)

def idealSup : Ideal.obj (obj ρ) ⟶ obj ρ :=
  OmegaFunctor.ofArrow (indexedJoin ρ (Ideal.family (obj ρ))) (by
    intro T I J h
    apply (indexedJoin_le ..).mpr
    intro S e p hp
    exact (indexedJoin_le ..).mp ((obj ρ).refl (J ≫ indexedJoin ρ (Ideal.family (obj ρ))))
      e p ((Ideal.relates_iff ..).mp h e p hp))

theorem idealSup_adj : OmegaFunctor.IsAdjoint (idealSup ρ) (Ideal.yoneda (obj ρ)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I p
  change (obj ρ).relates (I ≫ indexedJoin ρ (Ideal.family (obj ρ))) p ↔
    (Ideal.obj (obj ρ)).relates I (p ≫ (Ideal.yoneda (obj ρ)).arrow)
  rw [indexedJoin_le, Ideal.relates_iff]
  simp only [← Category.assoc, Ideal.mem_yoneda]

def dcpo : Ideal.Algebra ρ := Ideal.algebraOfSup (idealSup ρ) (separated ρ) (idealSup_adj ρ)

end EffectiveDomainTheory.Truth
