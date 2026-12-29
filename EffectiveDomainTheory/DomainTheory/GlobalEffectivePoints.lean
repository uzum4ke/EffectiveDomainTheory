import EffectiveDomainTheory.PartialFunctions.PointsObservations

/-!
# Global effective points (Example 19.13, `ED(1, D) ≅ E(1, Pt D)`)

*Example 19.13.* "The global *effective* points, namely `ED(Eff)(1, D) ≅ Eff(1, Pt D)`, are the
lower semicomputable extended real values with nonempty rational lower cut."

The bijection holds for every observed dcpo `D` over a dominance. Global elements of the hom
object `C(1, D)` are the effective maps `1 → D` (`ObservedDcpo.nameEquiv`), and evaluation at the
point is an isomorphism `C(1, D) ≅ Pt D` (Proposition 31.2, `ObservedDcpo.pointsIso`):

* `ObservedDcpo.globalPointsEquiv`: `(1 ⟶ D) ≃ (1 ⟶ Pt D)`;
* `ObservedDcpo.globalPointsEquiv_arrow`: the point is the value of the map at the point of `1`.

The `Eff` instance for the rational-cut domain is `Relative.lowerRealGlobalPoints_eff`
(DomainTheoryEff).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace ObservedDcpo

variable (hD : IsDominance ρ σ) (D : ObservedDcpo ρ σ)

/-- **Example 19.13, `ED(1, D) ≅ E(1, Pt D)`**: the effective maps from the terminal effective
dcpo are the global effective points. -/
def globalPointsEquiv : (terminal ⟶ D) ≃ (𝟙_ C ⟶ pointsFunctor.obj D) where
  toFun f := nameEquiv f ≫ (pointsIso hD D).hom.arrow
  invFun p := nameEquiv.symm (p ≫ (pointsIso hD D).inv.arrow)
  left_inv f := by
    dsimp only
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.hom_inv_id, OmegaFunctor.arrow_id,
      Category.comp_id, Equiv.symm_apply_apply]
  right_inv p := by
    dsimp only
    rw [Equiv.apply_symm_apply, Category.assoc, ← OmegaFunctor.arrow_comp, Iso.inv_hom_id,
      OmegaFunctor.arrow_id]
    exact Category.comp_id p

/-- The global effective point of an effective map `1 → D` is its value at the point of `1`. -/
theorem globalPointsEquiv_arrow (f : terminal ⟶ D) :
    globalPointsEquiv hD D f ≫ (pts D).arrow =
      (toUnit (𝟙_ C) : 𝟙_ C ⟶ (terminal (ρ := ρ) (σ := σ)).dcpo.A.carrier) ≫ f.map.f.arrow := by
  change (homName f ≫ (evalPoint hD D).arrow) ≫ (ObservedPreorder.underlying D).points.arrow = _
  have h1 := evalPoint_arrow hD D (homName f)
  have h2 := valueAt_homName (X := terminal (ρ := ρ) (σ := σ)) (Y := D) f (𝟙 _) (toUnit (𝟙_ C))
  rw [Category.id_comp] at h2
  rw [Category.assoc]
  exact h1.trans h2

end ObservedDcpo

end EffectiveDomainTheory
