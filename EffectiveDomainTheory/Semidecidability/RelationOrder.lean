import EffectiveDomainTheory.Semidecidability.SemidecidableRelations
import EffectiveDomainTheory.Foundations.IndexedLogic

/-!
# Order and identities for semidecidable composition (§6)

Composition over an overt middle object is monotone in both relations. If equality of an
overt object is available among the semidecidable relations, it is a two-sided identity:
quantification over the middle variable is removed by substituting along the equality.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {X Y Z T : C}

/-- The composite relation at generalized elements. -/
theorem holds_semidecidableCompose (D : IsDominance ρ σ) (hY : Overt ρ σ Y)
    (R : SemidecidableRelation ρ σ X Y) (S : SemidecidableRelation ρ σ Y Z)
    (x : T ⟶ X) (z : T ⟶ Z) :
    (semidecidableCompose D hY R S).val.Factors (lift x z) ↔ Locally T (fun U e =>
      ∃ y : U ⟶ Y, R.val.Factors (lift (e ≫ x) y) ∧ S.val.Factors (lift y (e ≫ z))) := by
  change (existsOn Y (pull (leftRelationProjection X Y Z) R.val ⊓
    pull (rightRelationProjection X Y Z) S.val)).Factors (lift x z) ↔ _
  rw [holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc]

/-- Composition of semidecidable relations is monotone in both arguments. -/
theorem semidecidableCompose_mono (D : IsDominance ρ σ) (hY : Overt ρ σ Y)
    {R R' : SemidecidableRelation ρ σ X Y} {S S' : SemidecidableRelation ρ σ Y Z}
    (hR : R.val ≤ R'.val) (hS : S.val ≤ S'.val) :
    (semidecidableCompose D hY R S).val ≤ (semidecidableCompose D hY R' S').val := by
  refine le_iff_holds.mpr fun T w hw => ?_
  rw [← lift_comp_fst_snd w, holds_semidecidableCompose] at hw ⊢
  exact hw.map fun _ _ ⟨y, h, k⟩ => ⟨y, le_iff_holds.mp hR _ h, le_iff_holds.mp hS _ k⟩

/-- Equality of `X`, as a relation. -/
abbrev equalityRelation (X : C) : Subobject (X ⊗ X) := Subobject.mk (lift (𝟙 X) (𝟙 X))

omit [Regular C] in
theorem holds_equalityRelation (x y : T ⟶ X) :
    (equalityRelation X).Factors (lift x y) ↔ x = y := by
  refine (Subobject.mk_factors_iff _ _).trans ?_
  change (∃ a : T ⟶ X, a ≫ lift (𝟙 X) (𝟙 X) = lift x y) ↔ _
  simp only [comp_lift, Category.comp_id]
  constructor
  · rintro ⟨a, ha⟩
    have h₁ := congrArg (· ≫ fst X X) ha
    have h₂ := congrArg (· ≫ snd X X) ha
    simp only [lift_fst, lift_snd] at h₁ h₂
    exact h₁.symm.trans h₂
  · rintro rfl
    exact ⟨x, rfl⟩

private theorem holds_locally_transport {P : Subobject (X ⊗ Y)} {w : T ⟶ X ⊗ Y}
    (h : Locally T (fun _ e => P.Factors (e ≫ w))) : P.Factors w :=
  (locally_holds_iff P w).mp h

/-- An equality relation available in the dominance is a left identity. -/
theorem semidecidableCompose_equality_left (D : IsDominance ρ σ) (hX : Overt ρ σ X)
    (E : SemidecidableRelation ρ σ X X) (hE : E.val = equalityRelation X)
    (R : SemidecidableRelation ρ σ X Y) : semidecidableCompose D hX E R = R := by
  refine Subtype.ext (eq_of_holds fun T w => ?_)
  rw [← lift_comp_fst_snd w, holds_semidecidableCompose]
  simp only [hE, holds_equalityRelation]
  constructor
  · intro h
    refine holds_locally_transport (h.map ?_)
    rintro _ e ⟨_, rfl, h⟩
    rwa [comp_lift]
  · intro h
    refine Locally.here ⟨w ≫ fst X Y, Category.id_comp _, ?_⟩
    rwa [Category.id_comp]

/-- An equality relation available in the dominance is a right identity. -/
theorem semidecidableCompose_equality_right (D : IsDominance ρ σ) (hY : Overt ρ σ Y)
    (E : SemidecidableRelation ρ σ Y Y) (hE : E.val = equalityRelation Y)
    (R : SemidecidableRelation ρ σ X Y) : semidecidableCompose D hY R E = R := by
  refine Subtype.ext (eq_of_holds fun T w => ?_)
  rw [← lift_comp_fst_snd w, holds_semidecidableCompose]
  simp only [hE, holds_equalityRelation]
  constructor
  · intro h
    refine holds_locally_transport (h.map ?_)
    rintro _ e ⟨_, h, rfl⟩
    rwa [comp_lift]
  · intro h
    refine Locally.here ⟨w ≫ snd X Y, ?_, (Category.id_comp _).symm⟩
    rwa [Category.id_comp]

end EffectiveDomainTheory
