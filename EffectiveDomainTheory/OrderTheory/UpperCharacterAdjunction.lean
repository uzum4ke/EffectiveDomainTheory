import EffectiveDomainTheory.OrderTheory.CharacterDuality
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Opposites

/-! # The dual adjunction between upper presheaves and frame characters -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v

namespace EffectiveDomainTheory.InternalFrame

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory Opposite

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}
variable {P Q : OmegaCat ρ} {L M : InternalFrame ρ}

@[simp] theorem Hom.arrow_id (L : InternalFrame ρ) : (𝟙 L : L ⟶ L).arrow = 𝟙 L.obj := rfl

@[simp] theorem Hom.arrow_comp {L M N : InternalFrame ρ} (f : L ⟶ M) (g : M ⟶ N) :
    (f ≫ g).arrow = f.arrow ≫ g.arrow := rfl

private theorem upper_hom_ext {f g : L ⟶ up P}
    (h : ∀ ⦃T : C⦄ (p : T ⟶ P.carrier) (a : T ⟶ L.obj.carrier),
      Upper.Mem P p (a ≫ f.arrow.arrow) ↔ Upper.Mem P p (a ≫ g.arrow.arrow)) : f = g := by
  apply Hom.ext
  apply OmegaFunctor.ext
  apply Upper.ext
  intro T e p
  exact h p e

private theorem character_hom_ext {f g : P ⟶ Character.obj L}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ L.obj.carrier) (p : T ⟶ P.carrier),
      Character.Holds L a (p ≫ f.arrow) ↔ Character.Holds L a (p ≫ g.arrow)) : f = g := by
  apply OmegaFunctor.ext
  apply Family.restrict_ext
  apply Matrix.eq_of_pairs
  intro T a p
  change Family.Holds (Family.changeParam (Character.family L) f.arrow) a p ↔
    Family.Holds (Family.changeParam (Character.family L) g.arrow) a p
  exact (Family.holds_changeParam ..).trans ((h a p).trans (Family.holds_changeParam ..).symm)

def upperPullback (f : P ⟶ Q) : up Q ⟶ up P :=
  transposeToUpper (f ≫ transposeToCharacters (𝟙 (up Q)))

@[simp] theorem mem_upperPullback (f : P ⟶ Q)
    (p : Γ ⟶ P.carrier) (U : Γ ⟶ (Upper.obj Q).carrier) :
    Upper.Mem P p (U ≫ (upperPullback f).arrow.arrow) ↔ Upper.Mem Q (p ≫ f.arrow) U := by
  refine (mem_transposeToUpper (f ≫ transposeToCharacters (𝟙 (up Q))) p U).trans ?_
  rw [OmegaFunctor.arrow_comp, ← Category.assoc p, holds_transposeToCharacters,
    Hom.arrow_id, OmegaFunctor.arrow_id, Category.comp_id]

def characterPullback (f : L ⟶ M) : Character.obj M ⟶ Character.obj L :=
  transposeToCharacters (f ≫ transposeToUpper (𝟙 (Character.obj M)))

@[simp] theorem holds_characterPullback (f : L ⟶ M)
    (a : Γ ⟶ L.obj.carrier) (χ : Γ ⟶ (Character.obj M).carrier) :
    Character.Holds L a (χ ≫ (characterPullback f).arrow) ↔
      Character.Holds M (a ≫ f.arrow.arrow) χ := by
  simp only [characterPullback, holds_transposeToCharacters, Hom.arrow_comp,
    OmegaFunctor.arrow_comp,
    ← Category.assoc a, mem_transposeToUpper, OmegaFunctor.arrow_id, Category.comp_id]

def upperFunctor (ρ : SubobjectRepresentableBy Ω) : OmegaCat ρ ⥤ (InternalFrame ρ)ᵒᵖ where
  obj P := op (up P)
  map f := (upperPullback f).op
  map_id P := by
    apply Quiver.Hom.unop_inj
    apply upper_hom_ext
    intro T p U
    simp only [mem_upperPullback, Quiver.Hom.unop_op, CategoryTheory.unop_id,
      Hom.arrow_id, OmegaFunctor.arrow_id, Category.comp_id]
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply upper_hom_ext
    intro T p U
    rw [CategoryTheory.unop_comp]
    simp only [Quiver.Hom.unop_op, Hom.arrow_comp, OmegaFunctor.arrow_comp, ← Category.assoc,
      mem_upperPullback]

def characterFunctor (ρ : SubobjectRepresentableBy Ω) : (InternalFrame ρ)ᵒᵖ ⥤ OmegaCat ρ where
  obj L := Character.obj L.unop
  map f := characterPullback f.unop
  map_id L := by
    apply character_hom_ext
    intro T a χ
    simp only [CategoryTheory.unop_id, holds_characterPullback, Hom.arrow_id,
      OmegaFunctor.arrow_id, Category.comp_id]
  map_comp f g := by
    apply character_hom_ext
    intro T a χ
    rw [CategoryTheory.unop_comp]
    simp only [holds_characterPullback, Hom.arrow_comp, OmegaFunctor.arrow_comp, ← Category.assoc]

/-- Restriction on upper predicates is left adjoint, contravariantly,
to restriction on frame characters. Both naturalities are evaluated
in arbitrary contexts. -/
def upperCharacterAdjunction (ρ : SubobjectRepresentableBy Ω) :
    upperFunctor ρ ⊣ characterFunctor ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P L =>
        { toFun := fun f => transposeToCharacters f.unop
          invFun := fun g => (transposeToUpper g).op
          left_inv f := Quiver.Hom.unop_inj (transpose_upper_characters f.unop)
          right_inv := transpose_characters_upper }
      homEquiv_naturality_left_symm := by
        intro X P L f g
        apply Quiver.Hom.unop_inj
        apply upper_hom_ext
        intro T p a
        change Upper.Mem X p (a ≫ (transposeToUpper (f ≫ g)).arrow.arrow) ↔
          Upper.Mem X p (a ≫ ((transposeToUpper g) ≫ upperPullback f).arrow.arrow)
        simp only [mem_transposeToUpper, Hom.arrow_comp, OmegaFunctor.arrow_comp,
          ← Category.assoc p, ← Category.assoc a, mem_upperPullback]
      homEquiv_naturality_right := by
        intro P L M f g
        apply character_hom_ext
        intro T a p
        change Character.Holds M.unop a (p ≫ (transposeToCharacters (g.unop ≫ f.unop)).arrow) ↔
          Character.Holds M.unop a
            (p ≫ (transposeToCharacters f.unop ≫ characterPullback g.unop).arrow)
        simp only [holds_transposeToCharacters, Hom.arrow_comp, OmegaFunctor.arrow_comp,
          ← Category.assoc a, ← Category.assoc p, holds_characterPullback] }

end EffectiveDomainTheory.InternalFrame
