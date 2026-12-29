import EffectiveDomainTheory.DomainTheory.RationalCuts
import EffectiveDomainTheory.Extensions.SetDcpos
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-!
# The rational-cut domain in sets

This file works in the model in sets, which the manuscript does not use. It is an extension (see the
Extensions section of `docs/standalone-index.md`), and its numbers refer to the earlier manuscript,
*Synthetic Algorithmic Information and Randomness*.
The rationals of Set, with `Σ = Ω`, satisfy the hypotheses of `RationalOrder`
(`SetModel.rationalOrder`), so the rational-cut domain of Set is not algebraic
(`SetModel.rationalCuts_not_isAlgebraic`). Example 19.13 of the manuscript is the same statement in
`Eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace SetModel

/-- In Set the terminal context is not degenerate. -/
theorem not_degenerate : ¬ Truth.Degenerate truthRepresentation.{u} (𝟙_ (Type u)) := fun h =>
  (holds_iff _).mp (h (𝟙 _) (TypeCat.ofHom fun _ => ULift.up False)) PUnit.unit

/-- Strict inequality of the rationals, as a subobject of `ℚ × ℚ`. -/
abbrev ratLt : Subobject (ℚ ⊗ ℚ) := classified (X := ℚ ⊗ ℚ) fun p : ℚ × ℚ => p.1 < p.2

theorem ratLt_iff {Γ : Type} (a b : Γ ⟶ ℚ) : ratLt.Factors (lift a b) ↔ ∀ γ, a γ < b γ := by
  rw [factors_classified]
  exact Iff.rfl

/-- **Example 19.13** in Set: the rationals with `Σ = Ω` satisfy the hypotheses. -/
def rationalOrder : RationalOrder truthRepresentation.{0} sigma.{0} where
  Q := ofOrder ℚ
  lt := ratLt
  le_of_lt h := (ofOrder_relates _ _).mpr fun γ => le_of_lt ((ratLt_iff _ _).mp h γ)
  lt_of_le_of_lt h h' := (ratLt_iff _ _).mpr fun γ =>
    lt_of_le_of_lt ((ofOrder_relates _ _).mp h γ) ((ratLt_iff _ _).mp h' γ)
  lt_of_lt_of_le h h' := (ratLt_iff _ _).mpr fun γ =>
    lt_of_lt_of_le ((ratLt_iff _ _).mp h γ) ((ofOrder_relates _ _).mp h' γ)
  irrefl a h _ e _ := (holds_iff _).mpr fun s => absurd ((ratLt_iff _ _).mp h (e s)) (lt_irrefl _)
  total a b P h₁ h₂ := by
    apply (factors_iff_points P (𝟙 _)).mpr
    intro γ
    rcases le_total (a γ) (b γ) with hab | hba
    · exact h₁ (point γ) ((ofOrder_relates _ _).mpr fun _ => hab)
    · exact h₂ (point γ) ((ofOrder_relates _ _).mpr fun _ => hba)
  exists_lt b := Locally.here ⟨TypeCat.ofHom fun γ => b γ - 1,
    (ratLt_iff _ _).mpr fun γ => sub_one_lt (b γ)⟩
  exists_gt a := Locally.here ⟨TypeCat.ofHom fun γ => a γ + 1,
    (ratLt_iff _ _).mpr fun γ => lt_add_one (a γ)⟩
  dense {_ a b} h := Locally.here ⟨TypeCat.ofHom fun γ => (a γ + b γ) / 2,
    (ratLt_iff _ _).mpr fun γ => left_lt_add_div_two.mpr ((ratLt_iff _ _).mp h γ),
    (ratLt_iff _ _).mpr fun γ => add_div_two_lt_right.mpr ((ratLt_iff _ _).mp h γ)⟩
  overt := overt ℚ
  classified := by
    rw [sigma_eq_top]
    exact admissible_all _ _
  zero := point 0

/-- Example 19.13 in Set: the rational-cut domain is not algebraic. -/
theorem rationalCuts_not_isAlgebraic :
    ¬ Ideal.IsAlgebraic rationalOrder.presentation.completion :=
  rationalOrder.not_isAlgebraic not_degenerate

end SetModel

end EffectiveDomainTheory
