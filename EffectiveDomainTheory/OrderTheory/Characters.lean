import EffectiveDomainTheory.OrderTheory.InternalFrames

/-!
# Characters of an internal frame

The character object is a subobject of Ω^L cut out by preservation of
the unit, tensor and internally indexed joins. The quantification is
over the internal power object, with no choice of global representatives.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Character

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ A : C} {ρ : SubobjectRepresentableBy Ω}
variable (L : InternalFrame ρ)

structure IsCharacter (F : Subobject (L.obj.carrier ⊗ Γ)) : Prop where
  top {T : C} (g : T ⟶ Γ) : Family.Holds F (toUnit T ≫ L.top) g
  meet {T : C} (g : T ⟶ Γ) (x y : T ⟶ L.obj.carrier) :
    Family.Holds F (lift x y ≫ L.meet) g ↔ Family.Holds F x g ∧ Family.Holds F y g
  join {T : C} (g : T ⟶ Γ) (S : T ⟶ Power (Ω := Ω) L.obj.carrier) :
    Family.Holds F (S ≫ L.join) g ↔ Locally T (fun V e =>
      ∃ a : V ⟶ L.obj.carrier, Family.Holds (Family.universal ρ L.obj.carrier) a (e ≫ S) ∧
        Family.Holds F a (e ≫ g))

theorem monotone {F : Subobject (L.obj.carrier ⊗ Γ)} (χ : IsCharacter L F) (g : Δ ⟶ Γ)
    {x y : Δ ⟶ L.obj.carrier} (hxy : L.obj.relates x y) (hx : Family.Holds F x g) :
    Family.Holds F y g := by
  have hm := L.meet_spec (lift x y ≫ L.meet) x y
  have he : lift x y ≫ L.meet = x :=
    L.separated ((hm.mp (L.obj.refl _)).1) ((L.meet_spec x x y).mpr ⟨L.obj.refl x, hxy⟩)
  exact ((χ.meet g x y).mp (by rw [he]; exact hx)).2

private abbrev equivalenceOn (X : C) (F G : Subobject (X ⊗ Γ)) :=
  includesOn ρ X F G ⊓ includesOn ρ X G F

private theorem equivalenceOn_holds (F G : Subobject (A ⊗ Γ)) (g : Δ ⟶ Γ) :
    (equivalenceOn (ρ := ρ) A F G).Factors g ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (a : T ⟶ A), Family.Holds F a (e ≫ g) ↔
        Family.Holds G a (e ≫ g) := by
  rw [equivalenceOn, holds_inf, holds_includesOn, holds_includesOn]
  exact ⟨fun ⟨h,k⟩ _ e a => ⟨h e a, k e a⟩, fun h =>
    ⟨fun _ e a => (h e a).mp, fun _ e a => (h e a).mpr⟩⟩

private def atTop (F : Subobject (L.obj.carrier ⊗ Γ)) : Subobject Γ :=
  pull (lift (toUnit Γ ≫ L.top) (𝟙 Γ)) F

private def atMeet (F : Subobject (L.obj.carrier ⊗ Γ)) : Subobject Γ :=
  let A := L.obj.carrier
  let ab := fst (A ⊗ A) Γ
  let j := snd (A ⊗ A) Γ
  equivalenceOn (ρ := ρ) (A ⊗ A) (pull (lift (ab ≫ L.meet) j) F)
    (pull (lift (ab ≫ fst A A) j) F ⊓ pull (lift (ab ≫ snd A A) j) F)

private def joinRHS (F : Subobject (L.obj.carrier ⊗ Γ)) :
    Subobject (Power (Ω := Ω) L.obj.carrier ⊗ Γ) :=
  let A := L.obj.carrier
  let S := Power (Ω := Ω) A
  let a := fst A (S ⊗ Γ)
  let sj := snd A (S ⊗ Γ)
  existsOn A (pull (lift a (sj ≫ fst S Γ)) (Family.universal ρ A) ⊓
    pull (lift a (sj ≫ snd S Γ)) F)

private def atJoin (F : Subobject (L.obj.carrier ⊗ Γ)) : Subobject Γ :=
  let S := Power (Ω := Ω) L.obj.carrier
  equivalenceOn (ρ := ρ) S (pull (lift (fst S Γ ≫ L.join) (snd S Γ)) F) (joinRHS L F)

private theorem joinRHS_holds (F : Subobject (L.obj.carrier ⊗ Γ))
    (S : Δ ⟶ Power (Ω := Ω) L.obj.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (joinRHS L F) S j ↔ Locally Δ (fun T e =>
      ∃ a : T ⟶ L.obj.carrier, Family.Holds (Family.universal ρ L.obj.carrier) a (e ≫ S) ∧
        Family.Holds F a (e ≫ j)) := by
  change (joinRHS L F).Factors (lift S j) ↔ _
  rw [joinRHS, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc]

private def condition (F : Subobject (L.obj.carrier ⊗ Γ)) : Subobject Γ :=
  atTop L F ⊓ (atMeet L F ⊓ atJoin L F)

private theorem condition_holds (F : Subobject (L.obj.carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    (condition L F).Factors g ↔ IsCharacter L (Family.changeParam F g) := by
  rw [condition, holds_inf, holds_inf, atMeet, atJoin,
    equivalenceOn_holds, equivalenceOn_holds]
  constructor
  · rintro ⟨ht, hm, hj⟩
    constructor
    · intro T j
      have hh := holds_precomp ht j
      simpa only [atTop, holds_pull, comp_lift, Category.assoc, Category.comp_id, comp_toUnit_assoc,
        Family.holds_changeParam, lift_whiskerLeft] using hh
    · intro T j a b
      simpa only [Family.holds_changeParam, Family.Holds, holds_inf, holds_pull, comp_lift,
        lift_fst, lift_snd, lift_fst_assoc, lift_whiskerLeft] using hm j (lift a b)
    · intro T j S
      have hh := hj j S
      rw [joinRHS_holds] at hh
      simpa only [Family.holds_changeParam, Family.Holds, holds_pull, comp_lift, lift_fst_assoc,
        lift_snd, Category.assoc, lift_whiskerLeft] using hh
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have ht := h.top (𝟙 Δ)
      simpa only [atTop, holds_pull, comp_lift, Category.assoc, Category.comp_id, Category.id_comp,
        comp_toUnit_assoc, Family.holds_changeParam, lift_whiskerLeft] using ht
    · intro T j ab
      have hh := h.meet j (ab ≫ fst _ _) (ab ≫ snd _ _)
      simpa only [Family.holds_changeParam, Family.Holds, lift_comp_fst_snd, holds_inf, holds_pull,
        comp_lift, lift_fst, lift_snd, lift_fst_assoc, lift_whiskerLeft] using hh
    · intro T j S
      rw [joinRHS_holds]
      simpa only [Family.holds_changeParam, Family.Holds, holds_pull, comp_lift, lift_fst_assoc,
        lift_snd, Category.assoc, lift_whiskerLeft] using h.join j S

abbrev locus : Subobject (Power (Ω := Ω) L.obj.carrier) :=
  condition L (Family.universal ρ L.obj.carrier)

abbrev family := Family.restrict ρ (locus L)

abbrev obj : OmegaCat ρ := Family.inclusionCategory ρ (family L)

abbrev Holds (a : Γ ⟶ L.obj.carrier) (χ : Γ ⟶ (obj L).carrier) :=
  Family.Holds (family L) a χ

theorem relates_iff (χ ψ : Γ ⟶ (obj L).carrier) :
    (obj L).relates χ ψ ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ L.obj.carrier),
      Holds L a (e ≫ χ) → Holds L a (e ≫ ψ) :=
  Family.inclusion_relates _ χ ψ

theorem isCharacter (χ : Γ ⟶ (obj L).carrier) :
    IsCharacter L (Family.changeParam (family L) χ) := by
  rw [family, Family.restrict, Family.changeParam_comp]
  exact (condition_holds ..).mp (Subobject.factors_comp_arrow χ)

def encode (F : Subobject (L.obj.carrier ⊗ Γ)) (h : IsCharacter L F) : Γ ⟶ (obj L).carrier :=
  Family.encode (locus L) F ((condition_holds ..).mpr (by rw [Family.universal_classify]; exact h))

@[simp] theorem holds_encode (F : Subobject (L.obj.carrier ⊗ Γ)) (h : IsCharacter L F)
    (a : Δ ⟶ L.obj.carrier) (j : Δ ⟶ Γ) :
    Holds L a (j ≫ encode L F h) ↔ Family.Holds F a j := by
  change Family.Holds (family L) a (j ≫ encode L F h) ↔ _
  rw [← Family.holds_changeParam, encode, Family.restrict_encode]

end EffectiveDomainTheory.Character
