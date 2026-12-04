import EffectiveDomainTheory.Overtness

/-! # Positive relations

Convolution quantifies over a presented overt middle object. Its substitution
and reassociation laws come from the corresponding equations of regular images.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {P Q T U X Y Z W : C}

/-- Reassociating three predicates over two independent intermediate contexts.
The square identifies the two projections of the common witness context. -/
theorem positiveExists_interchange (D : IsDominance ρ σ)
    {a : U ⟶ X} {b : U ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (sq : IsPullback a b p q) (ha : PreservesPositive ρ σ a) (hb : PreservesPositive ρ σ b)
    (hp : PreservesPositive ρ σ p) (hq : PreservesPositive ρ σ q)
    (R : PositivePredicate ρ σ X) (S : PositivePredicate ρ σ U) (T : PositivePredicate ρ σ Y) :
    positiveExists p hp (positiveInf D R
      (positiveExists a ha (positiveInf D S (positivePullback b T)))) =
    positiveExists q hq (positiveInf D
      (positiveExists b hb (positiveInf D (positivePullback a R) S)) T) := by
  apply Subtype.ext
  change (Subobject.«exists» p).obj (R.val ⊓
    (Subobject.«exists» a).obj (S.val ⊓ (Subobject.pullback b).obj T.val)) =
    (Subobject.«exists» q).obj
      ((Subobject.«exists» b).obj ((Subobject.pullback a).obj R.val ⊓ S.val) ⊓ T.val)
  rw [inf_comm R.val, ← Regular.exists_inf_pullback_eq_exists_inf,
    ← Subobject.exists_comp, sq.w, Subobject.exists_comp,
    ← Regular.exists_inf_pullback_eq_exists_inf]
  congr 2
  ac_rfl

section Cartesian

variable [CartesianMonoidalCategory C]

abbrev PositiveRelation (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X Y : C) :=
  PositivePredicate ρ σ (X ⊗ Y)

/-- The `X,Y` projection from a witness context with endpoints `X,Z`. -/
abbrev leftRelationProjection (X Y Z : C) : Y ⊗ (X ⊗ Z) ⟶ X ⊗ Y :=
  lift (snd _ _ ≫ fst _ _) (fst _ _)

/-- The `Y,Z` projection from a witness context with endpoints `X,Z`. -/
abbrev rightRelationProjection (X Y Z : C) : Y ⊗ (X ⊗ Z) ⟶ Y ⊗ Z :=
  lift (fst _ _) (snd _ _ ≫ snd _ _)

def positiveCompose (D : IsDominance ρ σ) (hY : Overt ρ σ Y)
    (R : PositiveRelation ρ σ X Y) (S : PositiveRelation ρ σ Y Z) :
    PositiveRelation ρ σ X Z :=
  positiveExists (snd Y (X ⊗ Z)) (hY (X ⊗ Z)) (positiveInf D
    (positivePullback (leftRelationProjection X Y Z) R)
    (positivePullback (rightRelationProjection X Y Z) S))

theorem positiveCompose_substitute (D : IsDominance ρ σ) (hY : Overt ρ σ Y) (g : T ⟶ X ⊗ Z)
    (R : PositiveRelation ρ σ X Y) (S : PositiveRelation ρ σ Y Z) :
    positivePullback g (positiveCompose D hY R S) =
      positiveExists (snd Y T) (hY T) (positiveInf D
        (positivePullback ((Y ◁ g) ≫ leftRelationProjection X Y Z) R)
        (positivePullback ((Y ◁ g) ≫ rightRelationProjection X Y Z) S)) := by
  unfold positiveCompose
  rw [positiveExists_substitute (projection_pullback Y g) (hY (X ⊗ Z)) (hY T)]
  apply Subtype.ext
  change (Subobject.«exists» (snd Y T)).obj
    ((Subobject.pullback (Y ◁ g)).obj
      ((Subobject.pullback (leftRelationProjection X Y Z)).obj R.val ⊓
        (Subobject.pullback (rightRelationProjection X Y Z)).obj S.val)) = _
  rw [Subobject.inf_pullback, ← Subobject.pullback_comp, ← Subobject.pullback_comp]
  rfl

/-- The two parenthesizations of a threefold convolution quantify the same
conjunction over the same two intermediate objects. -/
theorem positiveCompose_assoc (D : IsDominance ρ σ)
    (hY : Overt ρ σ Y) (hZ : Overt ρ σ Z)
    (R : PositiveRelation ρ σ X Y) (S : PositiveRelation ρ σ Y Z)
    (T : PositiveRelation ρ σ Z W) :
    positiveCompose D hY R (positiveCompose D hZ S T) =
      positiveCompose D hZ (positiveCompose D hY R S) T := by
  let E := X ⊗ W
  let A := Y ⊗ E
  let B := Z ⊗ E
  let p := snd Y E
  let q := snd Z E
  let a := Y ◁ q
  let b := snd Y B
  let gY := rightRelationProjection X Y W
  let gZ := leftRelationProjection X Z W
  let kY := lift (b ≫ fst Z E) (a ≫ gY)
  let middle := lift (fst Y B) (b ≫ fst Z E)
  have sqY : IsPullback kY a (snd Z (Y ⊗ W)) gY := by
    apply IsPullback.mk' (lift_snd _ _)
    · intro V u v hu hv
      apply CartesianMonoidalCategory.hom_ext
      · simpa [a, B, q] using congrArg (· ≫ fst Y E) hv
      · apply CartesianMonoidalCategory.hom_ext
        · simpa only [kY, Category.assoc, lift_fst] using congrArg (· ≫ fst Z (Y ⊗ W)) hu
        · simpa only [a, q, Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd Y E) hv
    · intro V u v hu
      let k := lift (v ≫ fst Y E) (lift (u ≫ fst Z (Y ⊗ W)) (v ≫ snd Y E))
      have ha : k ≫ a = v := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [k, a, q]
      refine ⟨k, ?_, ha⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp [b, B, k]
      · simpa only [kY, Category.assoc, lift_snd, ← Category.assoc k a, ha] using hu.symm
  have leftMid : kY ≫ leftRelationProjection Y Z W = middle := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [kY, middle, a, q, gY, E, B]
  have leftLast : kY ≫ rightRelationProjection Y Z W = b ≫ rightRelationProjection X Z W := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [kY, a, q, b, gY, E, B]
  have rightFirst : (Y ◁ gZ) ≫ leftRelationProjection X Y Z =
      a ≫ leftRelationProjection X Y W := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [gZ, a, q, E]
  have rightMid : (Y ◁ gZ) ≫ rightRelationProjection X Y Z = middle := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [gZ, middle, b, E, B]
  let r := positivePullback (leftRelationProjection X Y W) R
  let s := positivePullback middle S
  let t := positivePullback (rightRelationProjection X Z W) T
  have ha := (hZ.projection (Y ⊗ W)) sqY
  have hl : positiveCompose D hY R (positiveCompose D hZ S T) =
      positiveExists p (hY E)
        (positiveInf D r (positiveExists a ha (positiveInf D s (positivePullback b t)))) := by
    apply Subtype.ext
    change (Subobject.«exists» p).obj (r.val ⊓ (Subobject.pullback gY).obj
      ((Subobject.«exists» _).obj ((Subobject.pullback _).obj S.val ⊓
        (Subobject.pullback _).obj T.val))) = _
    rw [EffectiveTopos.subobject_exists_beckChevalley sqY, Subobject.inf_pullback,
      ← Subobject.pullback_comp, ← Subobject.pullback_comp, leftMid, leftLast,
      Subobject.pullback_comp]
    rfl
  have hr : positiveCompose D hZ (positiveCompose D hY R S) T =
      positiveExists q (hZ E)
        (positiveInf D (positiveExists b (hY B) (positiveInf D (positivePullback a r) s)) t) := by
    apply Subtype.ext
    change (Subobject.«exists» q).obj ((Subobject.pullback gZ).obj
      ((Subobject.«exists» _).obj ((Subobject.pullback _).obj R.val ⊓
        (Subobject.pullback _).obj S.val)) ⊓ t.val) = _
    rw [EffectiveTopos.subobject_exists_beckChevalley (projection_pullback Y gZ),
      Subobject.inf_pullback, ← Subobject.pullback_comp, ← Subobject.pullback_comp,
      rightFirst, rightMid, Subobject.pullback_comp]
    rfl
  exact hl.trans ((positiveExists_interchange D (projection_pullback Y q) ha
    (hY B) (hY E) (hZ E) r s t).trans hr.symm)

end Cartesian

end EffectiveDomainTheory
