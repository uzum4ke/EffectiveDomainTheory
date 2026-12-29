import EffectiveDomainTheory.Semidecidability.Overtness

/-! # Semidecidable relations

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
theorem semidecidableExists_interchange (D : IsDominance ρ σ)
    {a : U ⟶ X} {b : U ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (sq : IsPullback a b p q) (ha : PreservesSemidecidable ρ σ a)
    (hb : PreservesSemidecidable ρ σ b)
    (hp : PreservesSemidecidable ρ σ p) (hq : PreservesSemidecidable ρ σ q)
    (R : SemidecidablePredicate ρ σ X) (S : SemidecidablePredicate ρ σ U)
    (T : SemidecidablePredicate ρ σ Y) :
    semidecidableExists p hp (semidecidableInf D R
      (semidecidableExists a ha (semidecidableInf D S (semidecidablePullback b T)))) =
    semidecidableExists q hq (semidecidableInf D
      (semidecidableExists b hb (semidecidableInf D (semidecidablePullback a R) S)) T) := by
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

abbrev SemidecidableRelation (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X Y : C) :=
  SemidecidablePredicate ρ σ (X ⊗ Y)

/-- The `X,Y` projection from a witness context with endpoints `X,Z`. -/
abbrev leftRelationProjection (X Y Z : C) : Y ⊗ (X ⊗ Z) ⟶ X ⊗ Y :=
  lift (snd _ _ ≫ fst _ _) (fst _ _)

/-- The `Y,Z` projection from a witness context with endpoints `X,Z`. -/
abbrev rightRelationProjection (X Y Z : C) : Y ⊗ (X ⊗ Z) ⟶ Y ⊗ Z :=
  lift (fst _ _) (snd _ _ ≫ snd _ _)

def semidecidableCompose (D : IsDominance ρ σ) (hY : Overt ρ σ Y)
    (R : SemidecidableRelation ρ σ X Y) (S : SemidecidableRelation ρ σ Y Z) :
    SemidecidableRelation ρ σ X Z :=
  semidecidableExists (snd Y (X ⊗ Z)) (hY (X ⊗ Z)) (semidecidableInf D
    (semidecidablePullback (leftRelationProjection X Y Z) R)
    (semidecidablePullback (rightRelationProjection X Y Z) S))

theorem semidecidableCompose_substitute (D : IsDominance ρ σ) (hY : Overt ρ σ Y) (g : T ⟶ X ⊗ Z)
    (R : SemidecidableRelation ρ σ X Y) (S : SemidecidableRelation ρ σ Y Z) :
    semidecidablePullback g (semidecidableCompose D hY R S) =
      semidecidableExists (snd Y T) (hY T) (semidecidableInf D
        (semidecidablePullback ((Y ◁ g) ≫ leftRelationProjection X Y Z) R)
        (semidecidablePullback ((Y ◁ g) ≫ rightRelationProjection X Y Z) S)) := by
  unfold semidecidableCompose
  rw [semidecidableExists_substitute (projection_pullback Y g) (hY (X ⊗ Z)) (hY T)]
  apply Subtype.ext
  change (Subobject.«exists» (snd Y T)).obj
    ((Subobject.pullback (Y ◁ g)).obj
      ((Subobject.pullback (leftRelationProjection X Y Z)).obj R.val ⊓
        (Subobject.pullback (rightRelationProjection X Y Z)).obj S.val)) = _
  rw [Subobject.inf_pullback, ← Subobject.pullback_comp, ← Subobject.pullback_comp]
  rfl

/-- The two parenthesizations of a threefold convolution quantify the same
conjunction over the same two intermediate objects. -/
theorem semidecidableCompose_assoc (D : IsDominance ρ σ)
    (hY : Overt ρ σ Y) (hZ : Overt ρ σ Z)
    (R : SemidecidableRelation ρ σ X Y) (S : SemidecidableRelation ρ σ Y Z)
    (T : SemidecidableRelation ρ σ Z W) :
    semidecidableCompose D hY R (semidecidableCompose D hZ S T) =
      semidecidableCompose D hZ (semidecidableCompose D hY R S) T := by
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
  let r := semidecidablePullback (leftRelationProjection X Y W) R
  let s := semidecidablePullback middle S
  let t := semidecidablePullback (rightRelationProjection X Z W) T
  have ha := (hZ.projection (Y ⊗ W)) sqY
  have hl : semidecidableCompose D hY R (semidecidableCompose D hZ S T) =
      semidecidableExists p (hY E)
        (semidecidableInf D r
          (semidecidableExists a ha (semidecidableInf D s (semidecidablePullback b t)))) := by
    apply Subtype.ext
    change (Subobject.«exists» p).obj (r.val ⊓ (Subobject.pullback gY).obj
      ((Subobject.«exists» _).obj ((Subobject.pullback _).obj S.val ⊓
        (Subobject.pullback _).obj T.val))) = _
    rw [EffectiveTopos.subobject_exists_beckChevalley sqY, Subobject.inf_pullback,
      ← Subobject.pullback_comp, ← Subobject.pullback_comp, leftMid, leftLast,
      Subobject.pullback_comp]
    rfl
  have hr : semidecidableCompose D hZ (semidecidableCompose D hY R S) T =
      semidecidableExists q (hZ E)
        (semidecidableInf D (semidecidableExists b (hY B)
          (semidecidableInf D (semidecidablePullback a r) s)) t) := by
    apply Subtype.ext
    change (Subobject.«exists» q).obj ((Subobject.pullback gZ).obj
      ((Subobject.«exists» _).obj ((Subobject.pullback _).obj R.val ⊓
        (Subobject.pullback _).obj S.val)) ⊓ t.val) = _
    rw [EffectiveTopos.subobject_exists_beckChevalley (projection_pullback Y gZ),
      Subobject.inf_pullback, ← Subobject.pullback_comp, ← Subobject.pullback_comp,
      rightFirst, rightMid, Subobject.pullback_comp]
    rfl
  exact hl.trans ((semidecidableExists_interchange D (projection_pullback Y q) ha
    (hY B) (hY E) (hZ E) r s t).trans hr.symm)

end Cartesian

end EffectiveDomainTheory
