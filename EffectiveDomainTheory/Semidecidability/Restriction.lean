import EffectiveDomainTheory.Semidecidability.Lifting

/-! # Restriction structure of classified partial maps -/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory

/-- The four restriction equations, with composition written in diagram order. -/
structure Restriction (K : Type u) [Category.{v} K] where
  bar {X Y : K} : (X ⟶ Y) → (X ⟶ X)
  defined {X Y : K} (f : X ⟶ Y) : bar f ≫ f = f
  commute {X Y Z : K} (f : X ⟶ Y) (g : X ⟶ Z) : bar f ≫ bar g = bar g ≫ bar f
  restrict {X Y Z : K} (f : X ⟶ Y) (g : X ⟶ Z) : bar (bar f ≫ g) = bar f ≫ bar g
  compose {X Y Z : K} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ bar g = bar (f ≫ g) ≫ f

namespace PartialMapClassifier

open CategoryTheory.Limits EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {X Y T : C} (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- The restriction has the original domain and returns its inclusion. -/
def restrictToDomain (f : X ⟶ (L Y).obj) : X ⟶ (L X).obj :=
  let sq := IsPullback.of_hasPullback (L Y).defined f
  let m := pullback.snd (L Y).defined f
  (L X).name m m ((L Y).admissible_pullback_span sq)

theorem restrict_value (f : X ⟶ (L Y).obj) (x y : T ⟶ X) :
    x ≫ restrictToDomain L f = y ≫ (L X).defined ↔
      x = y ∧ ∃ z : T ⟶ Y, x ≫ f = z ≫ (L Y).defined := by
  let sq := IsPullback.of_hasPullback (L Y).defined f
  unfold restrictToDomain
  rw [(L X).value_iff ((L X).name_pullback ..)]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨rfl, ⟨a ≫ pullback.fst _ _, (L Y).value_iff sq _ _ |>.mpr ⟨a, rfl, rfl⟩⟩⟩
  · rintro ⟨rfl, z, hz⟩
    obtain ⟨a, ha, _⟩ := ((L Y).value_iff sq _ _).mp hz
    exact ⟨a, ha, ha⟩

abbrev PartialCategory := Kleisli (liftingMonad D L)

/-- Identify arrows of the partial-map category with the classified spans. -/
def partialHomEquiv (X Y : C) :
    PartialMap ρ σ X Y ≃
      ((Kleisli.mk (liftingMonad D L) X) ⟶ (Kleisli.mk (liftingMonad D L) Y)) :=
  (partialMapEquiv L X Y).trans
    { toFun := fun a => ⟨a⟩
      invFun := fun a => a.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem kleisli_comp {A B E : PartialCategory D L} (f : A ⟶ B) (g : B ⟶ E) :
    (f ≫ g).of = f.of ≫ bind D L g.of := by
  change f.of ≫ bind D L (g.of ≫ (L (L E.of).obj).defined) ≫ bind D L (𝟙 _) = _
  rw [bind_assoc, Category.assoc, unit_bind, Category.comp_id]

def restriction : Restriction (PartialCategory D L) where
  bar f := ⟨restrictToDomain L f.of⟩
  defined f := by
    apply Kleisli.hom_ext
    apply (L _).hom_ext
    intro T x z
    rw [kleisli_comp, ← Category.assoc, bind_value]
    change (∃ y, x ≫ restrictToDomain L _ = y ≫ _ ∧ _) ↔ _
    simp only [restrict_value]
    constructor
    · rintro ⟨y, ⟨rfl, _⟩, h⟩
      exact h
    · intro h
      exact ⟨x, ⟨rfl, ⟨z, h⟩⟩, h⟩
  commute f g := by
    apply Kleisli.hom_ext
    apply (L _).hom_ext
    intro T x z
    rw [kleisli_comp, kleisli_comp, ← Category.assoc, ← Category.assoc, bind_value, bind_value]
    change (∃ _, _ ≫ restrictToDomain L _ = _ ≫ _ ∧ _ ≫ restrictToDomain L _ = _ ≫ _) ↔
      (∃ _, _ ≫ restrictToDomain L _ = _ ≫ _ ∧ _ ≫ restrictToDomain L _ = _ ≫ _)
    simp only [restrict_value]
    constructor
    · rintro ⟨y, ⟨rfl, hf⟩, hz, hg⟩
      exact ⟨x, ⟨rfl, hg⟩, hz, hf⟩
    · rintro ⟨y, ⟨rfl, hg⟩, hz, hf⟩
      exact ⟨x, ⟨rfl, hf⟩, hz, hg⟩
  restrict f g := by
    apply Kleisli.hom_ext
    apply (L _).hom_ext
    intro T x z
    rw [kleisli_comp, kleisli_comp]
    change x ≫ restrictToDomain L (restrictToDomain L f.of ≫ bind D L g.of) = z ≫ _ ↔
      x ≫ (restrictToDomain L f.of ≫ bind D L (restrictToDomain L g.of)) = z ≫ _
    rw [restrict_value]
    simp only [← Category.assoc x, bind_value, restrict_value]
    constructor
    · rintro ⟨rfl, w, y, ⟨rfl, hf⟩, hg⟩
      exact ⟨x, ⟨rfl, hf⟩, rfl, ⟨w, hg⟩⟩
    · rintro ⟨y, ⟨rfl, hf⟩, rfl, w, hg⟩
      exact ⟨rfl, w, x, ⟨rfl, hf⟩, hg⟩
  compose f g := by
    apply Kleisli.hom_ext
    apply (L _).hom_ext
    intro T x z
    rw [kleisli_comp, kleisli_comp, ← Category.assoc, ← Category.assoc, bind_value, bind_value]
    simp only [restrict_value, kleisli_comp, ← Category.assoc x, bind_value]
    constructor
    · rintro ⟨y, hf, rfl, w, hg⟩
      exact ⟨x, ⟨rfl, w, y, hf, hg⟩, hf⟩
    · rintro ⟨y, ⟨rfl, w, a, ha, hg⟩, hf⟩
      have he := (cancel_mono _).mp (ha.symm.trans hf)
      exact ⟨z, hf, rfl, w, he ▸ hg⟩

end EffectiveDomainTheory.PartialMapClassifier
