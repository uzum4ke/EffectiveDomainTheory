import EffectiveDomainTheory.OrderTheory.Characters
import EffectiveDomainTheory.OrderTheory.FrameHomomorphisms

/-!
# The upper-predicate/character transposition (§8.1)

A frame map L → Up(P) and an Ω-functor P → Char(L) are opposite
currying directions of the same internal Ω-valued matrix.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ A B : C} {ρ : SubobjectRepresentableBy Ω}

namespace Family

def transpose (F : Subobject (A ⊗ B)) : Subobject (B ⊗ A) :=
  pull (lift (snd B A) (fst B A)) F

@[simp] theorem holds_transpose (F : Subobject (A ⊗ B)) (a : Γ ⟶ A) (b : Γ ⟶ B) :
    Holds (transpose F) b a ↔ Holds F a b := by
  simp only [Holds, transpose, holds_pull, comp_lift, lift_fst, lift_snd]

end Family

namespace InternalFrame

variable {L : InternalFrame ρ} {P : OmegaCat ρ}

abbrev forwardMatrix (f : L ⟶ up P) :=
  Family.transpose (Family.changeParam (Upper.family P) f.arrow.arrow)

@[simp] theorem holds_forwardMatrix (f : L ⟶ up P)
    (a : Γ ⟶ L.obj.carrier) (p : Γ ⟶ P.carrier) :
    Family.Holds (forwardMatrix f) a p ↔ Upper.Mem P p (a ≫ f.arrow.arrow) := by
  simp only [forwardMatrix, Family.holds_transpose, Family.holds_changeParam]

private theorem forward_isCharacter (f : L ⟶ up P) :
    Character.IsCharacter L (forwardMatrix f) where
  top := by
    intro T p
    rw [holds_forwardMatrix, Category.assoc, f.map_top]
    exact Upper.mem_top P p _
  meet := by
    intro T p a b
    simp only [holds_forwardMatrix]
    rw [Category.assoc, f.map_meet, ← Category.assoc, lift_map, Upper.mem_meet]
  join := by
    intro T p s
    let S := Family.changeParam (Family.universal ρ L.obj.carrier) s
    have hs : (s ≫ L.join) ≫ f.arrow.arrow = Upper.union P (Family.image f.arrow.arrow S) := by
      rw [← L.joinFamily_universal s, f.map_join]
      exact Upper.union_eq_join ..
    rw [holds_forwardMatrix, hs]
    have hh := Upper.mem_union_image P f.arrow.arrow S p (𝟙 T)
    simpa only [Category.id_comp, Category.comp_id, S, Family.holds_changeParam,
      holds_forwardMatrix]
      using hh

def transposeToCharacters (f : L ⟶ up P) : P ⟶ Character.obj L :=
  OmegaFunctor.ofArrow (Character.encode L (forwardMatrix f) (forward_isCharacter f)) (by
    intro T p q h
    apply (Character.relates_iff ..).mpr
    intro U e a ha
    simp only [← Category.assoc e, Character.holds_encode, holds_forwardMatrix] at ha ⊢
    exact Upper.upper P (P.reindex e h) ha)

@[simp] theorem holds_transposeToCharacters (f : L ⟶ up P)
    (a : Γ ⟶ L.obj.carrier) (p : Γ ⟶ P.carrier) :
    Character.Holds L a (p ≫ (transposeToCharacters f).arrow) ↔
      Upper.Mem P p (a ≫ f.arrow.arrow) :=
  (Character.holds_encode L (forwardMatrix f) (forward_isCharacter f) a p).trans
    (holds_forwardMatrix f a p)

abbrev backwardMatrix (f : P ⟶ Character.obj L) :=
  Family.transpose (Family.changeParam (Character.family L) f.arrow)

@[simp] theorem holds_backwardMatrix (f : P ⟶ Character.obj L)
    (p : Γ ⟶ P.carrier) (a : Γ ⟶ L.obj.carrier) :
    Family.Holds (backwardMatrix f) p a ↔ Character.Holds L a (p ≫ f.arrow) := by
  simp only [backwardMatrix, Family.holds_transpose, Family.holds_changeParam]

private theorem backward_isUpper (f : P ⟶ Character.obj L) :
    Upper.IsUpper P (backwardMatrix f) := by
  intro T a p q h hp
  rw [holds_backwardMatrix] at hp ⊢
  have hh := (Character.relates_iff ..).mp (f.map_rel h) (𝟙 T) a
  simp only [Category.id_comp] at hh
  exact hh hp

private def transposeUpperArrow (f : P ⟶ Character.obj L) : L.obj ⟶ Upper.obj P :=
  OmegaFunctor.ofArrow (Upper.encode P (backwardMatrix f) (backward_isUpper f)) (by
    intro T a b h
    apply (Upper.relates_iff ..).mpr
    intro U e p hp
    simp only [← Category.assoc e, Upper.mem_encode, holds_backwardMatrix] at hp ⊢
    have hc := Character.isCharacter L (p ≫ f.arrow)
    have hm := Character.monotone L hc (𝟙 U) (L.obj.reindex e h)
    simpa only [Family.holds_changeParam, Category.id_comp] using hm (by
      simpa only [Family.holds_changeParam, Category.id_comp] using hp))

private theorem mem_transposeUpperArrow (f : P ⟶ Character.obj L)
    (p : Γ ⟶ P.carrier) (a : Γ ⟶ L.obj.carrier) :
    Upper.Mem P p (a ≫ (transposeUpperArrow f).arrow) ↔ Character.Holds L a (p ≫ f.arrow) :=
  (Upper.mem_encode P (backwardMatrix f) (backward_isUpper f) p a).trans
    (holds_backwardMatrix f p a)

def transposeToUpper (f : P ⟶ Character.obj L) : L ⟶ up P where
  arrow := transposeUpperArrow f
  map_top := by
    apply Upper.ext
    intro T e p
    rw [← Category.assoc, mem_transposeUpperArrow]
    have hc := Character.isCharacter L (p ≫ f.arrow)
    have h := hc.top (𝟙 T)
    have he : e = toUnit T := Subsingleton.elim _ _
    simp only [Family.holds_changeParam, Category.id_comp] at h
    rw [he]
    exact ⟨fun _ => Upper.mem_top P p _, fun _ => h⟩
  map_meet := by
    apply Upper.ext
    intro T e p
    rw [← Category.assoc, mem_transposeUpperArrow]
    have he := lift_comp_fst_snd e
    nth_rw 1 2 [← he]
    rw [← Category.assoc, lift_map, Upper.mem_meet]
    simp only [mem_transposeUpperArrow]
    simpa only [Family.holds_changeParam, Category.id_comp] using
      (Character.isCharacter L (p ≫ f.arrow)).meet (𝟙 T) (e ≫ fst _ _) (e ≫ snd _ _)
  map_join := by
    intro T S
    apply Upper.ext
    intro U e p
    change Upper.Mem P p (e ≫ L.joinFamily S ≫ (transposeUpperArrow f).arrow) ↔
      Upper.Mem P p (e ≫ classify ρ (Family.image (transposeUpperArrow f).arrow S) ≫ Upper.join P)
    have hU := Upper.union_eq_join P (Family.image (transposeUpperArrow f).arrow S)
    rw [← Category.assoc e, mem_transposeUpperArrow, hU, Upper.mem_union_image]
    change Character.Holds L (e ≫ classify ρ S ≫ L.join) (p ≫ f.arrow) ↔ _
    have hc := (Character.isCharacter L (p ≫ f.arrow)).join (𝟙 U) (e ≫ classify ρ S)
    have hs {W : C} (a : W ⟶ L.obj.carrier) (j : W ⟶ U) :
        Family.Holds (Family.universal ρ L.obj.carrier) a (j ≫ e ≫ classify ρ S) ↔
          Family.Holds S a (j ≫ e) := by
      rw [← Category.assoc j e, ← Family.holds_changeParam, Family.universal_classify]
    simpa only [Family.holds_changeParam, Category.id_comp, Category.comp_id, Category.assoc, hs,
      mem_transposeUpperArrow, Character.Holds] using hc

@[simp] theorem mem_transposeToUpper (f : P ⟶ Character.obj L)
    (p : Γ ⟶ P.carrier) (a : Γ ⟶ L.obj.carrier) :
    Upper.Mem P p (a ≫ (transposeToUpper f).arrow.arrow) ↔ Character.Holds L a (p ≫ f.arrow) :=
  mem_transposeUpperArrow f p a

theorem transpose_upper_characters (f : L ⟶ up P) :
    transposeToUpper (transposeToCharacters f) = f := by
  apply Hom.ext
  apply OmegaFunctor.ext
  apply Upper.ext
  intro T a p
  rw [mem_transposeToUpper, holds_transposeToCharacters]

theorem transpose_characters_upper (f : P ⟶ Character.obj L) :
    transposeToCharacters (transposeToUpper f) = f := by
  apply OmegaFunctor.ext
  apply Family.restrict_ext
  apply Matrix.eq_of_pairs
  intro T a p
  change Family.Holds (Family.changeParam (Character.family L)
    (transposeToCharacters (transposeToUpper f)).arrow) a p ↔
      Family.Holds (Family.changeParam (Character.family L) f.arrow) a p
  simp only [Family.holds_changeParam, holds_transposeToCharacters, mem_transposeToUpper]

/-- The adjunction's hom equivalence, written with the frame arrow in
the unopposed direction. -/
def upperCharacterEquiv : (L ⟶ up P) ≃ (P ⟶ Character.obj L) where
  toFun := transposeToCharacters
  invFun := transposeToUpper
  left_inv := transpose_upper_characters
  right_inv := transpose_characters_upper

end InternalFrame

end EffectiveDomainTheory
