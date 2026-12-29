import EffectiveDomainTheory.PartialFunctions.Slices.SliceRegular
import EffectiveDomainTheory.Foundations.IndexedLogic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Subobjects in a slice (§33.2)

A subobject of `X → S` in `E/S` is the same as a subobject of `X` in `E`: monomorphisms over
`S` are those with monic underlying map, and a generalized element over `S` factors through a
subobject exactly when its underlying map does. Pullback, top and the subobject of a mono are
computed in `E`. The finite products of `E/S` are the fibre products over `S`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] {S : C}

/-- Finite products in `E/S` are fibre products. -/
instance cartesianMonoidal [Regular C] (S : C) : CartesianMonoidalCategory (Over S) :=
  Over.cartesianMonoidalCategory S

/-- `Subobject.mk_factors_iff` with the factoring map typed by the source of the mono. -/
theorem mk_factors_iff' {D : Type*} [Category D] {A B Z : D} (m : A ⟶ B) [Mono m]
    (g : Z ⟶ B) : (Subobject.mk m).Factors g ↔ ∃ h : Z ⟶ A, h ≫ m = g :=
  Subobject.mk_factors_iff m g

/-- A map over `S` with monic underlying map is monic. -/
theorem mono_of_left {X Y : Over S} (f : X ⟶ Y) [Mono f.left] : Mono f :=
  Over.mono_of_mono_left f

/-- The underlying subobject in `E` of a subobject over `S`. -/
def lower {X : Over S} (P : Subobject X) : Subobject X.left :=
  Subobject.mk P.arrow.left

/-- The subobject over `S` of a subobject of the underlying object. -/
def raise {X : Over S} (Q : Subobject X.left) : Subobject X :=
  haveI := mono_of_left (Over.homMk Q.arrow rfl : Over.mk (Q.arrow ≫ X.hom) ⟶ X)
  Subobject.mk (Over.homMk Q.arrow rfl : Over.mk (Q.arrow ≫ X.hom) ⟶ X)

/-- An arbitrary map into the underlying object, as a map over `S`. -/
abbrev over {X : Over S} {T : C} (g : T ⟶ X.left) : Over.mk (g ≫ X.hom) ⟶ X :=
  Over.homMk g rfl

@[simp] theorem over_left {X : Over S} {T : C} (g : T ⟶ X.left) : (over g).left = g := rfl

theorem factors_lower {X Y : Over S} (P : Subobject X) (f : Y ⟶ X) :
    (lower P).Factors f.left ↔ P.Factors f := by
  rw [lower, mk_factors_iff', factors_iff_arrow]
  constructor
  · rintro ⟨h, hh⟩
    have w : h ≫ (P : Over S).hom = Y.hom := by
      have e : (P : Over S).hom = P.arrow.left ≫ X.hom := (Over.w P.arrow).symm
      rw [e, ← Category.assoc, hh, Over.w f]
    exact ⟨Over.homMk h w, Over.OverMorphism.ext hh⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.left, (Over.comp_left _ _ _ _ _).symm⟩

theorem factors_raise {X Y : Over S} (Q : Subobject X.left) (f : Y ⟶ X) :
    (raise Q).Factors f ↔ Q.Factors f.left := by
  rw [raise, mk_factors_iff', factors_iff_arrow]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.left, rfl⟩
  · rintro ⟨h, hh⟩
    have w : h ≫ Q.arrow ≫ X.hom = Y.hom := by rw [reassoc_of% hh, Over.w f]
    exact ⟨Over.homMk h w, Over.OverMorphism.ext hh⟩

theorem factors_lower_iff {X : Over S} (P : Subobject X) {T : C} (g : T ⟶ X.left) :
    (lower P).Factors g ↔ P.Factors (over g) :=
  factors_lower P (over g)

@[simp] theorem raise_lower {X : Over S} (P : Subobject X) : raise (lower P) = P :=
  eq_of_holds fun _ f => by rw [factors_raise, factors_lower]

@[simp] theorem lower_raise {X : Over S} (Q : Subobject X.left) : lower (raise Q) = Q :=
  eq_of_holds fun _ g => by rw [factors_lower_iff, factors_raise, over_left]

/-- Subobjects over `S` are subobjects of the underlying object. -/
def subobjectEquiv (X : Over S) : Subobject X ≃o Subobject X.left where
  toFun := lower
  invFun := raise
  left_inv := raise_lower
  right_inv := lower_raise
  map_rel_iff' {P Q} := by
    simp only [Equiv.coe_fn_mk, le_iff_holds]
    constructor
    · intro h _ f hP
      exact (factors_lower Q f).mp (h _ ((factors_lower P f).mpr hP))
    · intro h _ g hP
      exact (factors_lower_iff Q g).mpr (h _ ((factors_lower_iff P g).mp hP))

variable [Regular C]

theorem lower_pull {X Y : Over S} (f : Y ⟶ X) (P : Subobject X) :
    lower (pull f P) = pull f.left (lower P) :=
  eq_of_holds fun _ g => by
    rw [factors_lower_iff, holds_pull, holds_pull, ← factors_lower]
    exact Iff.rfl

theorem raise_pull {X Y : Over S} (f : Y ⟶ X) (Q : Subobject X.left) :
    raise (pull f.left Q) = pull f (raise Q) := by
  rw [← lower_raise Q, ← lower_pull, raise_lower, raise_lower]

omit [Regular C] in
@[simp] theorem lower_top (X : Over S) : lower (⊤ : Subobject X) = ⊤ :=
  eq_of_holds fun _ g => by simp only [factors_lower_iff, holds_top]

@[simp] theorem lower_inf {X : Over S} (P Q : Subobject X) :
    lower (P ⊓ Q) = lower P ⊓ lower Q :=
  eq_of_holds fun _ g => by simp only [factors_lower_iff, holds_inf]

omit [Regular C] in
theorem lower_mk {X Y : Over S} (m : Y ⟶ X) [Mono m] :
    lower (Subobject.mk m) = Subobject.mk m.left :=
  eq_of_holds fun _ g => by
    rw [factors_lower_iff, mk_factors_iff', mk_factors_iff']
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h.left, by rw [← Over.comp_left, hh, over_left]⟩
    · rintro ⟨h, hh⟩
      have w : h ≫ Y.hom = g ≫ X.hom := by rw [← Over.w m, ← Category.assoc, hh]
      exact ⟨Over.homMk h w, Over.OverMorphism.ext hh⟩

omit [Regular C] in
theorem eq_iff_left {X Y : Over S} {f g : X ⟶ Y} : f = g ↔ f.left = g.left :=
  ⟨fun h => h ▸ rfl, Over.OverMorphism.ext⟩

end EffectiveDomainTheory.Slice
