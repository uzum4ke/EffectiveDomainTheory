import EffectiveDomainTheory.DomainTheory.RelativeRationals
import EffectiveDomainTheory.PartialFunctions.RelativeEnumeration

/-!
# Semidecidable lower cuts without a greatest element (Example 19.13)

An inhabited lower cut `I ⊆ Q` is rounded when `q ∈ I ⇒ ∃ r ∈ I. q < r`. For a semidecidable cut
the absence of a greatest element already implies this. Given `q ∈ I`, the existence of a larger
member is semidecidable, by overtness of `Q`. If it failed, decidable comparison would make `q` a
greatest element. So it holds, because semidecidable truth values are `¬¬`-stable (Lemma 35.3).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace RationalOrder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (O : RationalOrder ρ σ)

/-- `¬∃a [F(a) ∧ ∀b (F(b) ⇒ b ≤ a)]`: no member of the family is a greatest element, in any
context. -/
def HasNoGreatest (F : Subobject (O.Q.carrier ⊗ J)) : Prop :=
  ∀ ⦃T : C⦄ (j : T ⟶ J) (a : T ⟶ O.Q.carrier), Family.Holds F a j →
    (∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ O.Q.carrier), Family.Holds F b (e ≫ j) →
      O.Q.relates b (e ≫ a)) → Truth.Degenerate ρ T

/-- `∃b [F(b, j) ∧ a < b]`, in the context of `a` and `j`. -/
def larger (F : Subobject (O.Q.carrier ⊗ J)) (j : Γ ⟶ J) (a : Γ ⟶ O.Q.carrier) : Subobject Γ :=
  existsOn O.Q.carrier (pull (lift (fst _ _) (snd _ _ ≫ j)) F ⊓
    pull (lift (snd _ _ ≫ a) (fst _ _)) O.lt)

omit [MonoidalClosed C] in
theorem factors_larger (F : Subobject (O.Q.carrier ⊗ J)) (j : Γ ⟶ J) (a : Γ ⟶ O.Q.carrier)
    (e : Δ ⟶ Γ) : (O.larger F j a).Factors e ↔ Locally Δ (fun _ d => ∃ b : _ ⟶ O.Q.carrier,
      Family.Holds F b (d ≫ e ≫ j) ∧ O.lt.Factors (lift (d ≫ e ≫ a) b)) := by
  rw [larger, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, Category.assoc]

omit [MonoidalClosed C] in
/-- The existence of a larger member of a semidecidable family is semidecidable. -/
theorem admissible_larger (hD : IsDominance ρ σ) {F : Subobject (O.Q.carrier ⊗ J)}
    (hF : Admissible ρ σ F) (j : Γ ⟶ J) (a : Γ ⟶ O.Q.carrier) :
    Admissible ρ σ (O.larger F j a) :=
  O.overt Γ _ (admissible_inf hD (admissible_pullback ρ σ _ hF)
    (admissible_pullback ρ σ _ O.classified))

/-- **Example 19.13.** A semidecidable inhabited lower cut without a greatest element is rounded. -/
theorem isCut_of_hasNoGreatest {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
    {F : Subobject (O.Q.carrier ⊗ J)} (hF : Admissible ρ σ F)
    (inhabited : ∀ {T : C} (j : T ⟶ J),
      Locally T (fun _ e => ∃ a : _ ⟶ O.Q.carrier, Family.Holds F a (e ≫ j)))
    (lower : ∀ {T : C} (j : T ⟶ J) {a b : T ⟶ O.Q.carrier},
      O.Q.relates a b → Family.Holds F b j → Family.Holds F a j)
    (hg : O.HasNoGreatest F) : O.IsCut F where
  inhabited := inhabited
  lower := lower
  noGreatest {T} j a ha := by
    have hn : (Truth.neg ρ (Truth.neg ρ (O.larger F j a))).Factors (𝟙 T) := by
      rw [Truth.holds_neg]
      intro S e he
      rw [Category.comp_id, Truth.holds_neg] at he
      refine hg (e ≫ j) (e ≫ a) (Family.reindex e ha) fun S' d b hb => ?_
      have h := O.lt_or_le (d ≫ e ≫ a) b (pull (lift b (d ≫ e ≫ a)) O.Q.matrix)
        (fun S'' c hlt => (he (c ≫ d) ((O.factors_larger F j a _).mpr
          (Locally.here ⟨c ≫ b, by
            simpa only [Category.id_comp, Category.assoc] using Family.reindex c hb, by
            simpa only [Category.id_comp, Category.assoc] using hlt⟩))).factors _ _)
        (fun S'' c hle => by
          rw [holds_pull, comp_lift]
          exact hle)
      rw [holds_pull, Category.id_comp] at h
      exact h
    have h := (O.factors_larger F j a (𝟙 T)).mp
      (hM.of_not_not (O.admissible_larger hM.dominance hF j a) hn)
    exact h.map fun _ e ⟨b, hb, hab⟩ => ⟨b, by simpa only [Category.id_comp] using hb, by
      simpa only [Category.id_comp] using hab⟩

/-- A cut has no greatest element. -/
theorem IsCut.hasNoGreatest {F : Subobject (O.Q.carrier ⊗ J)} (h : O.IsCut F) :
    O.HasNoGreatest F := fun _ j _ ha hmax =>
  Truth.Degenerate.of_locally ((h.noGreatest j ha).map fun _ e ⟨b, hb, hab⟩ =>
    O.irrefl b (O.lt_of_le_of_lt (hmax e b hb) hab))

end RationalOrder

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **Example 19.13 in `Eff`**: a semidecidable family of inhabited lower cuts of the rationals is
rounded exactly when no member has a greatest element. -/
theorem isCut_iff_hasNoGreatest_eff {J : RealizabilityObject.{0, v} K₁}
    {F : Subobject ((ratOrder.{0, v} K₁).Q.carrier ⊗ J)}
    (hF : Admissible truthRepresentation (sigmaTruth.{0, v} K₁) F)
    (inhabited : ∀ {T : RealizabilityObject.{0, v} K₁} (j : T ⟶ J),
      Locally T (fun _ e => ∃ a : _ ⟶ (ratOrder.{0, v} K₁).Q.carrier, Family.Holds F a (e ≫ j)))
    (lower : ∀ {T : RealizabilityObject.{0, v} K₁} (j : T ⟶ J)
      {a b : T ⟶ (ratOrder.{0, v} K₁).Q.carrier},
      (ratOrder.{0, v} K₁).Q.relates a b → Family.Holds F b j → Family.Holds F a j) :
    (ratOrder.{0, v} K₁).IsCut F ↔ (ratOrder.{0, v} K₁).HasNoGreatest F :=
  ⟨RationalOrder.IsCut.hasNoGreatest _, RationalOrder.isCut_of_hasNoGreatest _
    NativeComparison.isNumerical_native.modelPrinciples hF inhabited lower⟩

end Relative

end EffectiveDomainTheory
