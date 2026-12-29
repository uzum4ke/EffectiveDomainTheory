import EffectiveDomainTheory.OrderTheory.Distributors

/-!
# Represented Ω-presheaves

Families of predicates are represented by Ω^P. The two presheaf variances
use the actions of P and its enriched opposite, not an external function
space on global points. Their hom-values are internally quantified inclusions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ A J : C} {ρ : SubobjectRepresentableBy Ω}

namespace Family

abbrev Holds (F : Subobject (A ⊗ J)) (a : Γ ⟶ A) (j : Γ ⟶ J) : Prop :=
  F.Factors (lift a j)

omit [Regular C] [MonoidalClosed C] in
theorem holds_iff (F : Subobject (A ⊗ J)) (a : Γ ⟶ A) (j : Γ ⟶ J) :
    F.Factors (lift a j) ↔ Holds F a j := Iff.rfl

omit [Regular C] [MonoidalClosed C] in
theorem reindex {F : Subobject (A ⊗ J)} {a : Γ ⟶ A} {j : Γ ⟶ J}
    (e : Δ ⟶ Γ) (h : Holds F a j) : Holds F (e ≫ a) (e ≫ j) := by
  change F.Factors (lift (e ≫ a) (e ≫ j))
  rw [← comp_lift]
  exact holds_precomp h e

omit [MonoidalClosed C] in
theorem reflect {F : Subobject (A ⊗ J)} {a : Γ ⟶ A} {j : Γ ⟶ J}
    (e : Δ ⟶ Γ) [IsRegularEpi e] (h : Holds F (e ≫ a) (e ≫ j)) : Holds F a j := by
  change F.Factors (lift (e ≫ a) (e ≫ j)) at h
  rw [← comp_lift] at h
  exact holds_of_cover e h

/-- Substitution in the parameter of a represented Ω-family. -/
abbrev changeParam (F : Subobject (A ⊗ J)) (f : Γ ⟶ J) := pull (A ◁ f) F

omit [MonoidalClosed C] in
theorem changeParam_comp (F : Subobject (A ⊗ J)) (f : Γ ⟶ J) (g : Δ ⟶ Γ) :
    changeParam (changeParam F f) g = changeParam F (g ≫ f) := by
  simp only [changeParam, pull, ← Subobject.pullback_comp, ← whiskerLeft_comp]

omit [MonoidalClosed C] in
@[simp] theorem holds_changeParam (F : Subobject (A ⊗ J)) (f : Γ ⟶ J)
    (a : Δ ⟶ A) (g : Δ ⟶ Γ) : Holds (changeParam F f) a g ↔ Holds F a (g ≫ f) := by
  simp only [Holds, holds_pull, lift_whiskerLeft]

def universal (ρ : SubobjectRepresentableBy Ω) (A : C) : Subobject (A ⊗ Power (Ω := Ω) A) :=
  family ρ (𝟙 _)

theorem universal_at (g : Γ ⟶ Power (Ω := Ω) A) :
    changeParam (universal ρ A) g = family ρ g := by
  simpa only [changeParam, pull, universal, Category.comp_id] using
    (family_substitute ρ g (𝟙 (Power (Ω := Ω) A))).symm

theorem universal_classify (F : Subobject (A ⊗ Γ)) :
    changeParam (universal ρ A) (classify ρ F) = F := by
  exact (universal_at _).trans (family_classify ..)

def restrict (ρ : SubobjectRepresentableBy Ω) (S : Subobject (Power (Ω := Ω) A)) :
    Subobject (A ⊗ (S : C)) :=
  changeParam (universal ρ A) S.arrow

/-- Represent a family satisfying the indicated locus by an actual arrow into it. -/
def encode (S : Subobject (Power (Ω := Ω) A)) (F : Subobject (A ⊗ Γ))
    (h : S.Factors (classify ρ F)) : Γ ⟶ (S : C) :=
  S.factorThru (classify ρ F) h

@[simp] theorem restrict_encode (S : Subobject (Power (Ω := Ω) A)) (F : Subobject (A ⊗ Γ))
    (h : S.Factors (classify ρ F)) :
    changeParam (restrict ρ S) (encode S F h) = F := by
  unfold restrict
  rw [changeParam_comp, encode, Subobject.factorThru_arrow]
  exact universal_classify F

theorem restrict_classify (S : Subobject (Power (Ω := Ω) A)) (a : Γ ⟶ (S : C)) :
    classify ρ (changeParam (restrict ρ S) a) = a ≫ S.arrow := by
  rw [restrict, changeParam_comp, universal_at]
  exact (powerEquiv ρ A Γ).symm_apply_apply _

theorem restrict_ext {S : Subobject (Power (Ω := Ω) A)} {a b : Γ ⟶ (S : C)}
    (h : changeParam (restrict ρ S) a = changeParam (restrict ρ S) b) : a = b :=
  (cancel_mono S.arrow).mp (by simpa only [restrict_classify] using congrArg (classify ρ) h)

def inclusionMatrix (ρ : SubobjectRepresentableBy Ω) (F : Subobject (A ⊗ J)) :
    Subobject (J ⊗ J) :=
  includesOn ρ A (changeParam F (fst J J)) (changeParam F (snd J J))

theorem holds_inclusion (F : Subobject (A ⊗ J)) (j k : Γ ⟶ J) :
    (inclusionMatrix ρ F).Factors (lift j k) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ A),
      Holds F a (e ≫ j) → Holds F a (e ≫ k) := by
  unfold inclusionMatrix
  rw [holds_includesOn]
  simp only [Holds, holds_pull, lift_whiskerLeft, Category.assoc, lift_fst, lift_snd]

abbrev inclusionCategory (ρ : SubobjectRepresentableBy Ω) (F : Subobject (A ⊗ J)) : OmegaCat ρ :=
  OmegaCat.ofMatrix (inclusionMatrix ρ F)
    (by intro T x; exact (holds_inclusion F x x).mpr (fun _ _ _ h => h))
    (by
      intro T x y z h k
      exact (holds_inclusion F x z).mpr fun _ e a ha =>
        (holds_inclusion F y z).mp k e a ((holds_inclusion F x y).mp h e a ha))

theorem inclusion_relates (F : Subobject (A ⊗ J)) (j k : Γ ⟶ J) :
    (inclusionCategory ρ F).relates j k ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ A),
      Holds F a (e ≫ j) → Holds F a (e ≫ k) := by
  unfold OmegaCat.relates
  rw [OmegaCat.matrix_ofMatrix]
  exact holds_inclusion F j k

theorem restrict_separated (S : Subobject (Power (Ω := Ω) A)) :
    (inclusionCategory ρ (restrict ρ S)).IsSeparated := by
  intro T j k h k'
  apply restrict_ext
  apply Matrix.eq_of_pairs
  intro U a u
  change Holds (changeParam (restrict ρ S) j) a u ↔
    Holds (changeParam (restrict ρ S) k) a u
  simp only [holds_changeParam]
  exact ⟨(inclusion_relates ..).mp h u a, (inclusion_relates ..).mp k' u a⟩

end Family

namespace OmegaCat

abbrev opposite (P : OmegaCat ρ) : OmegaCat ρ :=
  let a := P.carrier
  ofMatrix (pull (lift (snd a a) (fst a a)) P.matrix)
    (by intro T x; simpa only [holds_pull, comp_lift, lift_fst, lift_snd] using P.refl x)
    (by
      intro T x y z h k
      simp only [holds_pull, comp_lift, lift_fst, lift_snd] at h k ⊢
      exact P.trans k h)

@[simp] theorem opposite_relates (P : OmegaCat ρ) (x y : Γ ⟶ P.carrier) :
    P.opposite.relates x y ↔ P.relates y x := by
  have hm : P.opposite.matrix = pull (lift (snd P.carrier P.carrier) (fst _ _)) P.matrix :=
    ρ.homEquiv.apply_symm_apply _
  unfold relates
  rw [hm, holds_pull, comp_lift, lift_fst, lift_snd]

end OmegaCat

namespace Presheaf

variable (P : OmegaCat ρ)

def lowerCondition (F : Subobject (P.carrier ⊗ J)) : Subobject J :=
  let A := P.carrier
  let ab := fst (A ⊗ A) J
  let j := snd (A ⊗ A) J
  includesOn ρ (A ⊗ A) (pull ab P.matrix ⊓ pull (lift (ab ≫ snd A A) j) F)
    (pull (lift (ab ≫ fst A A) j) F)

theorem holds_lower (F : Subobject (P.carrier ⊗ J)) (j : Γ ⟶ J) :
    (lowerCondition P F).Factors j ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a b : T ⟶ P.carrier),
      P.relates a b → Family.Holds F b (e ≫ j) → Family.Holds F a (e ≫ j) := by
  unfold lowerCondition
  rw [holds_includesOn]
  constructor
  · intro h T e a b hab hb
    have step := h e (lift a b)
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_fst_assoc] at step
    exact step ⟨hab, hb⟩
  · intro h T e ab hs
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_fst_assoc] at hs ⊢
    exact h e (ab ≫ fst _ _) (ab ≫ snd _ _) (by
      simpa only [OmegaCat.relates, lift_comp_fst_snd] using hs.1) hs.2

abbrev lowerLocus : Subobject (Power (Ω := Ω) P.carrier) :=
  lowerCondition P (Family.universal ρ P.carrier)

abbrev lowerFamily := Family.restrict ρ (lowerLocus P)

abbrev lowerObject : OmegaCat ρ := Family.inclusionCategory ρ (lowerFamily P)

abbrev upperObject : OmegaCat ρ := lowerObject P.opposite

theorem lower_closed {I : Γ ⟶ (lowerObject P).carrier} {a b : Γ ⟶ P.carrier}
    (hab : P.relates a b) (hb : Family.Holds (lowerFamily P) b I) :
    Family.Holds (lowerFamily P) a I := by
  have h := (holds_lower P (Family.universal ρ P.carrier) (I ≫ (lowerLocus P).arrow)).mp
    (Subobject.factors_comp_arrow I)
  simp only [lowerFamily, Family.restrict, Family.holds_changeParam] at hb ⊢
  simpa only [Category.id_comp] using h (𝟙 Γ) a b hab (by simpa only [Category.id_comp] using hb)

/-- Represent the complete statement of the presheaf action on any encoded family. -/
theorem lower_classify_iff (F : Subobject (P.carrier ⊗ Γ)) :
    (lowerLocus P).Factors (classify ρ F) ↔
      ∀ ⦃T : C⦄ (j : T ⟶ Γ) (a b : T ⟶ P.carrier),
        P.relates a b → Family.Holds F b j → Family.Holds F a j := by
  rw [lowerLocus, holds_lower]
  have hF {T : C} (x : T ⟶ P.carrier) (j : T ⟶ Γ) :
      Family.Holds (Family.universal ρ P.carrier) x (j ≫ classify ρ F) ↔
        Family.Holds F x j := by
    rw [← Family.holds_changeParam, Family.universal_classify]
  simp only [hF]

end Presheaf

end EffectiveDomainTheory
