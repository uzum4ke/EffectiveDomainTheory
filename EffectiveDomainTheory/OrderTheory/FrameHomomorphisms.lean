import EffectiveDomainTheory.OrderTheory.InternalFrames

/-! # Internal frame maps and indexed image -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω A B Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace Family

abbrev image (f : A ⟶ B) (S : Subobject (A ⊗ Γ)) : Subobject (B ⊗ Γ) :=
  (Subobject.«exists» (f ▷ Γ)).obj S

theorem holds_image (f : A ⟶ B) (S : Subobject (A ⊗ Γ)) (b : Δ ⟶ B) (g : Δ ⟶ Γ) :
    Holds (image f S) b g ↔ Locally Δ (fun T e => ∃ a : T ⟶ A,
      a ≫ f = e ≫ b ∧ Holds S a (e ≫ g)) := by
  change ((Subobject.«exists» (f ▷ Γ)).obj S).Factors (lift b g) ↔ _
  rw [holds_exists]
  constructor
  · intro h
    refine h.map fun _ e ⟨a, ha, hS⟩ => ⟨a ≫ fst A Γ, ?_, ?_⟩
    · simpa only [Category.assoc, whiskerRight_fst, lift_fst] using
        congrArg (· ≫ fst B Γ) ha
    · have h₂ : a ≫ snd A Γ = e ≫ g := by
        simpa only [Category.assoc, whiskerRight_snd, lift_snd] using
          congrArg (· ≫ snd B Γ) ha
      change S.Factors (lift (a ≫ fst A Γ) (e ≫ g))
      rwa [← h₂, lift_comp_fst_snd]
  · intro h
    exact h.map fun _ e ⟨a, ha, hS⟩ => ⟨lift a (e ≫ g),
      by rw [lift_whiskerRight, comp_lift, ha], hS⟩

theorem image_intro (f : A ⟶ B) {S : Subobject (A ⊗ Γ)} {a : Δ ⟶ A} {g : Δ ⟶ Γ}
    (h : Holds S a g) : Holds (image f S) (a ≫ f) g := by
  apply (holds_image ..).mpr
  apply Locally.here
  exact ⟨a, (Category.id_comp _).symm, by simpa only [Category.id_comp] using h⟩

@[simp] theorem image_id (S : Subobject (A ⊗ Γ)) : image (𝟙 A) S = S := by
  rw [image, id_whiskerRight]
  have gc := (Subobject.existsPullbackAdj (𝟙 (A ⊗ Γ))).gc
  refine le_antisymm ((gc S S).mpr ?_) (by simpa only [Subobject.pullback_id] using gc.le_u_l S)
  rw [Subobject.pullback_id]

theorem image_comp {D : C} (f : A ⟶ B) (g : B ⟶ D) (S : Subobject (A ⊗ Γ)) :
    image (f ≫ g) S = image g (image f S) := by
  rw [image, image, image, comp_whiskerRight, Subobject.exists_comp]

end Family

variable [MonoidalClosed C]

namespace Upper

theorem union_eq_join (P : OmegaCat ρ) (S : Subobject ((obj P).carrier ⊗ Γ)) :
    classify ρ S ≫ join P = union P S := by
  apply ext P
  intro T e p
  simp only [← Category.assoc e, join, mem_union]
  have h {V : C} (U : V ⟶ (obj P).carrier) (u : V ⟶ Γ) :
      Family.Holds (Family.universal ρ (obj P).carrier) U (u ≫ classify ρ S) ↔
        Family.Holds S U u := by
    rw [← Family.holds_changeParam, Family.universal_classify]
  simp only [← Category.assoc, h]

theorem mem_union_image (P : OmegaCat ρ) (f : A ⟶ (obj P).carrier) (S : Subobject (A ⊗ Γ))
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Mem P p (j ≫ union P (Family.image f S)) ↔ Locally Δ (fun T e =>
      ∃ a : T ⟶ A, Family.Holds S a (e ≫ j) ∧ Mem P (e ≫ p) (a ≫ f)) := by
  rw [mem_union]
  constructor
  · intro h
    refine h.bind fun _ e ⟨U, hU, hp⟩ => ?_
    exact ((Family.holds_image ..).mp hU).map fun _ d ⟨a, ha, hS⟩ =>
      ⟨a, by simpa only [Category.assoc] using hS,
        by rw [ha]; simpa only [Category.assoc] using Family.reindex d hp⟩
  · intro h
    exact h.map fun _ e ⟨a, ha, hp⟩ => ⟨a ≫ f, Family.image_intro f ha, hp⟩

end Upper

namespace InternalFrame

theorem joinFamily_universal (L : InternalFrame ρ) (s : Γ ⟶ Power (Ω := Ω) L.obj.carrier) :
    L.joinFamily (Family.changeParam (Family.universal ρ L.obj.carrier) s) = s ≫ L.join := by
  rw [joinFamily, Family.universal_at]
  have h : classify ρ (family ρ s) = s := (powerEquiv ρ L.obj.carrier Γ).symm_apply_apply _
  rw [h]

structure Hom (L M : InternalFrame ρ) where
  arrow : L.obj ⟶ M.obj
  map_top : L.top ≫ arrow.arrow = M.top
  map_meet : L.meet ≫ arrow.arrow = (arrow.arrow ⊗ₘ arrow.arrow) ≫ M.meet
  map_join {Γ : C} (S : Subobject (L.obj.carrier ⊗ Γ)) :
    L.joinFamily S ≫ arrow.arrow = M.joinFamily (Family.image arrow.arrow S)

namespace Hom

variable {L M N : InternalFrame ρ}

@[ext] theorem ext {f g : Hom L M} (h : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  cases h
  rfl

def id (L : InternalFrame ρ) : Hom L L where
  arrow := 𝟙 L.obj
  map_top := by rw [OmegaFunctor.arrow_id, Category.comp_id]
  map_meet := by rw [OmegaFunctor.arrow_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
  map_join S := by rw [OmegaFunctor.arrow_id, Category.comp_id, Family.image_id]

def comp (f : Hom L M) (g : Hom M N) : Hom L N where
  arrow := f.arrow ≫ g.arrow
  map_top := by rw [OmegaFunctor.arrow_comp, ← Category.assoc, f.map_top, g.map_top]
  map_meet := by
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, f.map_meet, Category.assoc, g.map_meet,
      ← Category.assoc, tensorHom_comp_tensorHom]
  map_join S := by
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, f.map_join, g.map_join, Family.image_comp]

end Hom

instance : Category.{max u v} (InternalFrame ρ) where
  Hom L M := Hom L M
  id L := Hom.id L
  comp f g := Hom.comp f g
  id_comp := by intro L M f; apply Hom.ext; exact Category.id_comp f.arrow
  comp_id := by intro L M f; apply Hom.ext; exact Category.comp_id f.arrow
  assoc := by intro L M N O f g h; apply Hom.ext; exact Category.assoc f.arrow g.arrow h.arrow

end InternalFrame

end EffectiveDomainTheory
