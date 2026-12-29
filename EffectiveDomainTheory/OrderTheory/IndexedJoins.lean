import EffectiveDomainTheory.OrderTheory.FrameHomomorphisms

/-!
# Internally indexed joins (§7)

An internally indexed family in context `Γ` consists of an index object `p : X ⟶ Γ` over the
context and a map `u : X ⟶ L`. Its join is the join of its image. We verify the universal
property of this join, and prove the statement of §7 that a monotone map preserves the joins
of all subobjects exactly when it preserves all internally indexed joins.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω A B X Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω}

namespace Family

/-- The image of an indexed family `u : X ⟶ A` whose index object lies over `Γ`. -/
abbrev range (p : X ⟶ Γ) (u : X ⟶ A) : Subobject (A ⊗ Γ) :=
  (Subobject.«exists» (lift u p)).obj ⊤

theorem holds_range (p : X ⟶ Γ) (u : X ⟶ A) (a : Δ ⟶ A) (g : Δ ⟶ Γ) :
    Holds (range p u) a g ↔ Locally Δ (fun T e =>
      ∃ x : T ⟶ X, x ≫ p = e ≫ g ∧ x ≫ u = e ≫ a) := by
  change ((Subobject.«exists» (lift u p)).obj ⊤).Factors (lift a g) ↔ _
  rw [holds_exists]
  constructor
  · intro h
    refine h.map fun _ e ⟨x, hx, _⟩ => ⟨x, ?_, ?_⟩
    · simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd A Γ) hx
    · simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst A Γ) hx
  · intro h
    exact h.map fun _ e ⟨x, hp, hu⟩ => ⟨x, by rw [comp_lift, comp_lift, hp, hu], holds_top _⟩

theorem range_intro (p : X ⟶ Γ) (u : X ⟶ A) (x : Δ ⟶ X) : Holds (range p u) (x ≫ u) (x ≫ p) :=
  (holds_range ..).mpr (Locally.here ⟨x, (Category.id_comp _).symm, (Category.id_comp _).symm⟩)

/-- The image of a composite is the image of the image. -/
theorem image_range (p : X ⟶ Γ) (u : X ⟶ A) (f : A ⟶ B) :
    image f (range p u) = range p (u ≫ f) := by
  rw [image, range, range, ← Subobject.exists_comp, lift_whiskerRight]

/-- Every subobject is the image of its inclusion. -/
theorem range_arrow (S : Subobject (A ⊗ Γ)) :
    range (S.arrow ≫ snd A Γ) (S.arrow ≫ fst A Γ) = S := by
  rw [range, ← comp_lift, lift_fst_snd, Category.comp_id]
  apply le_antisymm
  · refine ((Subobject.existsPullbackAdj S.arrow).gc _ _).mpr (le_iff_holds.mpr fun T x _ => ?_)
    exact (holds_pull ..).mpr ((factors_iff_arrow ..).mpr ⟨x, rfl⟩)
  · apply Subobject.le_of_factors
    exact (holds_exists ..).mpr (Locally.here ⟨𝟙 _, rfl, holds_top _⟩)

end Family

variable [MonoidalClosed C]

namespace InternalFrame

variable {L M : InternalFrame ρ}

/-- The join of an internally indexed family is the join of its image. -/
def indexedJoin (L : InternalFrame ρ) (p : X ⟶ Γ) (u : X ⟶ L.obj.carrier) :
    Γ ⟶ L.obj.carrier :=
  L.joinFamily (Family.range p u)

/-- The universal property of the join of an indexed family. -/
theorem indexedJoin_spec (L : InternalFrame ρ) (p : X ⟶ Γ) (u : X ⟶ L.obj.carrier)
    (y : Γ ⟶ L.obj.carrier) :
    L.obj.relates (L.indexedJoin p u) y ↔ L.obj.relates u (p ≫ y) := by
  rw [indexedJoin, joinFamily_spec]
  constructor
  · intro h
    simpa only [Category.id_comp] using h p u (by
      simpa only [Category.id_comp] using Family.range_intro p u (𝟙 X))
  · intro h T e x hx
    obtain ⟨S, d, hd, z, hp, hu⟩ := (Family.holds_range ..).mp hx
    have hz := L.obj.reindex z h
    rw [hu, ← Category.assoc, hp, Category.assoc] at hz
    exact holds_of_cover d (by
      simpa only [OmegaCat.relates, Family.Holds, comp_lift, Category.assoc] using hz)

/-- §7: preservation of the joins of all subobjects is equivalent to preservation of all
internally indexed joins. -/
theorem preservesJoins_iff_indexedJoins (f : L.obj ⟶ M.obj) :
    (∀ ⦃Γ : C⦄ (S : Subobject (L.obj.carrier ⊗ Γ)),
      L.joinFamily S ≫ f.arrow = M.joinFamily (Family.image f.arrow S)) ↔
    ∀ ⦃X Γ : C⦄ (p : X ⟶ Γ) (u : X ⟶ L.obj.carrier),
      L.indexedJoin p u ≫ f.arrow = M.indexedJoin p (u ≫ f.arrow) := by
  constructor
  · intro h X Γ p u
    rw [indexedJoin, h, Family.image_range, indexedJoin]
  · intro h Γ S
    have hS := h (S.arrow ≫ snd _ _) (S.arrow ≫ fst _ _)
    have hr := Family.range_arrow S
    rwa [indexedJoin, indexedJoin, ← Family.image_range (S.arrow ≫ snd _ _) (S.arrow ≫ fst _ _), hr]
      at hS

/-- A frame homomorphism preserves every internally indexed join. -/
theorem Hom.map_indexedJoin (f : Hom L M) (p : X ⟶ Γ) (u : X ⟶ L.obj.carrier) :
    L.indexedJoin p u ≫ f.arrow.arrow = M.indexedJoin p (u ≫ f.arrow.arrow) :=
  (preservesJoins_iff_indexedJoins f.arrow).mp (fun _ => f.map_join) p u

end InternalFrame

end EffectiveDomainTheory
