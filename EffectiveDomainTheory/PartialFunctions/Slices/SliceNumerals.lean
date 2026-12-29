import EffectiveDomainTheory.PartialFunctions.Slices.SlicePullback
import EffectiveDomainTheory.Foundations.NumeralObjects

/-!
# The natural numbers object under reindexing (§33.2)

If `0 : 1 → N`, `s : N → N` is a natural numbers object of `E`, then `N × S → S`, with zero
`s ↦ (0, s)` and successor `(n, s) ↦ (n + 1, s)`, is a natural numbers object of the slice
`E/S` (`Slice.numerals`). Recursion over `S` is iteration with parameters in `S`
(`NumeralObject.iter`); the recursive map lies over `S` because its composite with the
projection to `S` satisfies the recursion equations of the projection itself.

For `u : T → S`, pullback `u* : E/S → E/T` preserves the natural numbers object, one of the
preservation properties of the logical functor `u*` stated in §33.2. Under `u*`, the natural
numbers object of `E/S` is carried to that of `E/T` by a comparison isomorphism over `T`
(`Slice.numeralsIso`) commuting with zero and successor, and the image under `u*` of the
terminal object, zero and successor is itself a natural numbers object of `E/T`
(`Slice.isNNO_reindex`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos

/-! ## Transport of a natural numbers object along an isomorphism -/

section Transport

variable {D : Type*} [Category D] {one N one' N' : D} {t : IsTerminal one}
  {zero : one ⟶ N} {succ : N ⟶ N}

/-- Data isomorphic to a natural numbers object form a natural numbers object. -/
theorem isNNO_ofIso (h : IsNaturalNumbersObject t zero succ) (t' : IsTerminal one')
    (e : N ≅ N') (zero' : one' ⟶ N') (succ' : N' ⟶ N')
    (hz : t.from one' ≫ zero ≫ e.hom = zero') (hs : succ ≫ e.hom = e.hom ≫ succ') :
    IsNaturalNumbersObject t' zero' succ' := by
  have hs' : succ' = e.inv ≫ succ ≫ e.hom := by rw [hs, Iso.inv_hom_id_assoc]
  refine ⟨fun X z s => ⟨e.inv ≫ h.lift X (t'.from one ≫ z) s, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [← hz, Category.assoc, Category.assoc, e.hom_inv_id_assoc, h.zero_rec, ← Category.assoc,
      t'.hom_ext (t.from one' ≫ t'.from one) (𝟙 one'), Category.id_comp]
  · rw [hs', Category.assoc, Category.assoc, e.hom_inv_id_assoc, h.succ_rec, Category.assoc]
  · rintro g ⟨hgz, hgs⟩
    rw [Iso.eq_inv_comp]
    refine h.unique X _ s _ ?_ ?_
    · rw [← hgz, ← hz, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        t.hom_ext (t'.from one ≫ t.from one') (𝟙 one), Category.id_comp, Category.assoc]
    · rw [← Category.assoc, hs, Category.assoc, hgs, Category.assoc]

end Transport

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] (𝒩 : NumeralObject C)

/-! ## The natural numbers object of a slice -/

section Numerals

variable (S : C)

/-- Iteration with parameters in `S`, from a section `z` of `X → S` and an endomorphism `s`
of `X` over `S`, lies over `S`. -/
theorem iter_comp_hom {X : Over S} (z : 𝟙_ (Over S) ⟶ X) (s : X ⟶ X) :
    𝒩.iter (Γ := S) z.left s.left ≫ X.hom = snd 𝒩.N S := by
  have h₁ : 𝒩.iter (Γ := S) z.left s.left ≫ X.hom = 𝒩.iter (𝟙 S) (𝟙 S) := by
    refine 𝒩.iter_unique _ _ _ (fun T γ => ?_) (fun T n γ => ?_)
    · rw [← Category.assoc, 𝒩.iter_zero, Category.assoc, Over.w z]
      rfl
    · rw [← Category.assoc, 𝒩.iter_succ, Category.assoc, Category.assoc, Over.w s,
        Category.comp_id]
  have h₂ : snd 𝒩.N S = 𝒩.iter (𝟙 S) (𝟙 S) :=
    𝒩.iter_unique _ _ _ (fun T γ => by simp) (fun T n γ => by simp)
  rw [h₁, h₂]

omit [Regular C] [MonoidalClosed C] in
/-- `(0, γ)` factors through the zero section `s ↦ (0, s)`. -/
theorem lift_zeroAt_comp {T : C} (γ : T ⟶ S) :
    lift (𝒩.zeroAt T) γ = γ ≫ lift (𝒩.zeroAt S) (𝟙 S) := by
  simp

omit [Regular C] [MonoidalClosed C] in
/-- `(n + 1, γ)` is the successor over `S` applied to `(n, γ)`. -/
theorem lift_succ_comp {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ S) :
    lift (n ≫ 𝒩.succ) γ = lift n γ ≫ (𝒩.succ ▷ S) := by
  simp

/-- The natural numbers object `N_S = N × S → S` of `E/S`: zero is `s ↦ (0, s)` and successor
is `(n, s) ↦ (n + 1, s)`. -/
def numerals : NumeralObject (Over S) where
  N := Over.mk (snd 𝒩.N S)
  zero := Over.homMk (lift (𝒩.zeroAt S) (𝟙 S)) (by
    change lift (𝒩.zeroAt S) (𝟙 S) ≫ snd 𝒩.N S = 𝟙 S
    simp)
  succ := Over.homMk (𝒩.succ ▷ S) (by simp)
  isNNO := by
    refine ⟨fun X z s =>
      ⟨Over.homMk (𝒩.iter (Γ := S) z.left s.left) (iter_comp_hom 𝒩 S z s), ⟨?_, ?_⟩, ?_⟩⟩
    · ext
      change lift (𝒩.zeroAt S) (𝟙 S) ≫ 𝒩.iter (Γ := S) z.left s.left = z.left
      rw [𝒩.iter_zero, Category.id_comp]
    · ext
      change (𝒩.succ ▷ S) ≫ 𝒩.iter (Γ := S) z.left s.left =
        𝒩.iter (Γ := S) z.left s.left ≫ s.left
      have h := 𝒩.iter_succ (Γ := S) z.left s.left (fst 𝒩.N S) (snd 𝒩.N S)
      rw [lift_succ_comp, CartesianMonoidalCategory.lift_fst_snd] at h
      simpa only [Category.id_comp] using h
    · rintro g ⟨hz, hs⟩
      ext
      change g.left = 𝒩.iter (Γ := S) z.left s.left
      refine 𝒩.iter_unique _ _ _ (fun T γ => ?_) (fun T n γ => ?_)
      · rw [lift_zeroAt_comp, Category.assoc]
        exact congrArg (γ ≫ ·) (congrArg CommaMorphism.left hz)
      · rw [lift_succ_comp, Category.assoc]
        exact congrArg (lift n γ ≫ ·) (congrArg CommaMorphism.left hs)

@[simp] theorem numerals_N_left : (numerals 𝒩 S).N.left = 𝒩.N ⊗ S := rfl

@[simp] theorem numerals_N_hom : (numerals 𝒩 S).N.hom = snd 𝒩.N S := rfl

@[simp] theorem numerals_zero_left :
    (numerals 𝒩 S).zero.left = lift (𝒩.zeroAt S) (𝟙 S) := rfl

@[simp] theorem numerals_succ_left : (numerals 𝒩 S).succ.left = 𝒩.succ ▷ S := rfl

end Numerals

/-! ## Reindexing preserves the natural numbers object -/

section Reindex

variable {S T : C} (u : T ⟶ S)

/-- The underlying comparison `u*(N × S) ≅ N × T`. -/
def numeralsLeftIso :
    ((reindex u).obj (numerals 𝒩 S).N).left ≅ 𝒩.N ⊗ T where
  hom := lift (pullback.fst _ _ ≫ fst 𝒩.N S) (pullback.snd _ _)
  inv := pullback.lift (𝒩.N ◁ u) (snd 𝒩.N T) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, pullback.lift_fst, whiskerLeft_snd, Category.id_comp]
        rw [← Category.assoc, lift_snd]
        have := pullback.condition (f := (numerals 𝒩 S).N.hom) (g := u)
        simpa using this.symm
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The comparison `u* N_S ≅ N_T` over `T`. -/
def numeralsIso : (reindex u).obj (numerals 𝒩 S).N ≅ (numerals 𝒩 T).N :=
  Over.isoMk (numeralsLeftIso 𝒩 u) (by simp [numeralsLeftIso])

@[simp] theorem numeralsIso_hom_left :
    (numeralsIso 𝒩 u).hom.left = (numeralsLeftIso 𝒩 u).hom := rfl

@[simp] theorem numeralsIso_inv_left :
    (numeralsIso 𝒩 u).inv.left = (numeralsLeftIso 𝒩 u).inv := rfl

/-- The comparison commutes with successor. -/
@[reassoc]
theorem reindex_succ_numeralsIso :
    (reindex u).map (numerals 𝒩 S).succ ≫ (numeralsIso 𝒩 u).hom =
      (numeralsIso 𝒩 u).hom ≫ (numerals 𝒩 T).succ := by
  ext
  apply CartesianMonoidalCategory.hom_ext <;> simp [numeralsLeftIso]

/-- Reindexing preserves the terminal object. -/
def isTerminal_reindex : IsTerminal ((reindex u).obj (𝟙_ (Over S))) :=
  isTerminalTensorUnit.isTerminalObj (reindex u) _

/-- The comparison carries zero to zero. -/
theorem reindex_zero_numeralsIso :
    (reindex u).map (numerals 𝒩 S).zero ≫ (numeralsIso 𝒩 u).hom =
      isTerminalTensorUnit.from _ ≫ (numerals 𝒩 T).zero := by
  ext
  apply CartesianMonoidalCategory.hom_ext
  · simp [numeralsLeftIso]
  · simp [numeralsLeftIso]
    rfl

/-- **Reindexing preserves the natural numbers object.** The image under `u*` of the natural
numbers object of `E/S` is a natural numbers object of `E/T`. -/
theorem isNNO_reindex :
    IsNaturalNumbersObject (isTerminal_reindex u) ((reindex u).map (numerals 𝒩 S).zero)
      ((reindex u).map (numerals 𝒩 S).succ) :=
  isNNO_ofIso (numerals 𝒩 T).isNNO (isTerminal_reindex u) (numeralsIso 𝒩 u).symm _ _
    (by
      rw [Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, reindex_zero_numeralsIso])
    (by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, reindex_succ_numeralsIso,
      Iso.inv_hom_id_assoc])

end Reindex

end EffectiveDomainTheory.Slice
