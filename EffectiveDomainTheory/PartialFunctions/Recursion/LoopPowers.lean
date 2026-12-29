import EffectiveDomainTheory.PartialFunctions.Recursion.ExecutionTrace

/-!
# The powers of the loop branch need not be compatible (§34)

The execution formula joins only the complete paths `c ∘ bⁿ ∘ a`. The powers `bⁿ : U ⇀ U` alone
need not have a common extension. We take `U = N` and a feedback map whose loop branch is the
successor, `b(u) = u + 1`. Then `b⁰(0) = 0` and `b¹(0) = 1`, so a partial map extending both `b⁰`
and `b¹` exists only over a degenerate topos.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.FiniteReturns

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic
open PartialMapClassifier (bind bind_value unit_bind bind_unit pairWith pairWith_value)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {X Y : C} {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable [HasFiniteCoproducts C]

variable (𝒩) in
/-- The feedback map on `X + N` that acts on `N` by the successor and never leaves it. -/
def successorLoop (g : X ⟶ (L (Y ⨿ 𝒩.N)).obj) : X ⨿ 𝒩.N ⟶ (L (Y ⨿ 𝒩.N)).obj :=
  coprod.desc g (𝒩.succ ≫ coprod.inr ≫ (L (Y ⨿ 𝒩.N)).defined)

/-- The loop branch of `successorLoop` is the total map `u ↦ u + 1`. -/
theorem branchB_successorLoop (g : X ⟶ (L (Y ⨿ 𝒩.N)).obj) :
    branchB hD hb (successorLoop 𝒩 g) = 𝒩.succ ≫ (L 𝒩.N).defined := by
  have h := (nextMap_value hD hb (coprod.inr ≫ successorLoop 𝒩 g) (𝟙 𝒩.N) 𝒩.succ).mpr (by
    rw [successorLoop, coprod.inr_desc, Category.id_comp, Category.assoc])
  rwa [Category.id_comp] at h

/-- **§34: the powers `bⁿ` alone can be incompatible.** For the successor loop, `b⁰` and `b¹`
have a common extension only when the topos is degenerate. -/
theorem degenerate_of_common_extension (g : X ⟶ (L (Y ⨿ 𝒩.N)).obj)
    {h : 𝒩.N ⟶ (L 𝒩.N).obj}
    (h₀ : ExtLE (lift (𝒩.zeroAt 𝒩.N) (𝟙 𝒩.N) ≫
      power 𝒩 hD (branchB hD hb (successorLoop 𝒩 g))) h)
    (h₁ : ExtLE (lift (𝒩.zeroAt 𝒩.N ≫ 𝒩.succ) (𝟙 𝒩.N) ≫
      power 𝒩 hD (branchB hD hb (successorLoop 𝒩 g))) h) :
    Truth.Degenerate ρ (𝟙_ C) := by
  let b := branchB hD hb (successorLoop 𝒩 g)
  have k₀ : 𝒩.zero ≫ lift (𝒩.zeroAt 𝒩.N) (𝟙 𝒩.N) ≫ power 𝒩 hD b =
      𝒩.zero ≫ (L 𝒩.N).defined := by
    rw [power_zero, Category.id_comp]
  have k₁ : 𝒩.zero ≫ lift (𝒩.zeroAt 𝒩.N ≫ 𝒩.succ) (𝟙 𝒩.N) ≫ power 𝒩 hD b =
      (𝒩.zero ≫ 𝒩.succ) ≫ (L 𝒩.N).defined := by
    rw [power_succ, power_zero, Category.id_comp, unit_bind]
    simp only [b, branchB_successorLoop, Category.assoc]
  have e₀ := h₀ _ _ k₀
  have e₁ := h₁ _ _ k₁
  have e : 𝒩.zero = 𝒩.zero ≫ 𝒩.succ := (cancel_mono _).mp (e₀.symm.trans e₁)
  refine 𝒩.degenerate_of_zero_eq_succ ρ (n := 𝒩.zero) ?_
  rw [← e, NumeralObject.zeroAt, toUnit_unit, Category.id_comp]

end EffectiveDomainTheory.FiniteReturns
