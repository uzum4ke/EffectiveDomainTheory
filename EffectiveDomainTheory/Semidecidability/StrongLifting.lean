import EffectiveDomainTheory.Semidecidability.Lifting
import EffectiveTopos.Topos.Partiality.StrongMonad

/-! # Strength of dominance-classified partiality

The total parameter is paired with the value on exactly the original domain. -/

noncomputable section

universe u v

namespace EffectiveDomainTheory.PartialMapClassifier

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {T U V W X Y Z : C}
variable (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

omit [CartesianMonoidalCategory C] in
theorem map_pullback (f : X ⟶ Y) : IsPullback f (L X).defined (L Y).defined
    ((liftingFunctor D L).map f) := by
  apply IsPullback.mk' (unit_bind D L (f ≫ (L Y).defined)).symm
  · intro W a b _ he
    exact (cancel_mono _).mp he
  · intro W y x h
    obtain ⟨a, ha, hy⟩ := (bind_value D L (f ≫ (L Y).defined) x y).mp h.symm
    exact ⟨a, (cancel_mono (L Y).defined).mp (by simpa only [Category.assoc] using hy), ha.symm⟩

private instance whiskerDefined_mono (X Y : C) : Mono (X ◁ (L Y).defined) :=
  (InternalLogic.projection_pullback X (L Y).defined).mono_fst_of_mono inferInstance

def strength (X Y : C) : X ⊗ (L Y).obj ⟶ (L (X ⊗ Y)).obj := by
  let sq := (InternalLogic.projection_pullback X (L Y).defined).flip
  exact (L (X ⊗ Y)).name (X ◁ (L Y).defined) (𝟙 _) (by
    rw [← Subobject.pullback_obj_mk sq]
    exact admissible_pullback ρ σ _ (L Y).admissible)

theorem strength_pullback (X Y : C) : IsPullback (𝟙 (X ⊗ Y)) (X ◁ (L Y).defined)
    (L (X ⊗ Y)).defined (strength L X Y) := by
  unfold strength
  apply name_pullback

def pairWith (a : W ⟶ X) (g : W ⟶ (L Y).obj) : W ⟶ (L (X ⊗ Y)).obj :=
  lift a g ≫ strength L X Y

theorem pairWith_pullback {g : W ⟶ (L Y).obj} {m : U ⟶ W} {v : U ⟶ Y}
    (sq : IsPullback v m (L Y).defined g) (a : W ⟶ X) :
    IsPullback (lift (m ≫ a) v) m (L (X ⊗ Y)).defined (pairWith L a g) := by
  let b := lift (m ≫ a) v
  have outer : IsPullback (b ≫ snd _ _) m (L Y).defined (lift a g ≫ snd _ _) := by
    simpa only [b, lift_snd] using sq
  have step : IsPullback b m (X ◁ (L Y).defined) (lift a g) :=
    IsPullback.of_right outer (by ext <;> simp [b, sq.w])
      (InternalLogic.projection_pullback X (L Y).defined).flip
  simpa only [pairWith, b, Category.comp_id] using
    step.paste_horiz (strength_pullback L X Y)

theorem pairWith_value (a : W ⟶ X) (g : W ⟶ (L Y).obj) (w : V ⟶ W) (z : V ⟶ X ⊗ Y) :
    w ≫ pairWith L a g = z ≫ (L (X ⊗ Y)).defined ↔
      w ≫ a = z ≫ fst _ _ ∧ w ≫ g = (z ≫ snd _ _) ≫ (L Y).defined := by
  unfold pairWith
  rw [← Category.assoc, (L (X ⊗ Y)).value_iff (strength_pullback L X Y)]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by simpa only [Category.comp_id, Category.assoc, whiskerLeft_fst, lift_fst] using
      (congrArg (· ≫ fst _ _) hk).symm,
      by simpa only [Category.comp_id, Category.assoc, whiskerLeft_snd, lift_snd] using
        (congrArg (· ≫ snd _ _) hk).symm⟩
  · rintro ⟨hx, hy⟩
    refine ⟨z, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, Category.comp_id _⟩
    · simpa only [Category.assoc, lift_fst, whiskerLeft_fst] using hx.symm
    · simpa only [Category.assoc, lift_snd, whiskerLeft_snd] using hy.symm

theorem pairWith_natural (a : W ⟶ X) (g : W ⟶ (L Y).obj) (u : X ⟶ T) (v : Y ⟶ Z) :
    pairWith L a g ≫ (liftingFunctor D L).map (u ⊗ₘ v) =
      pairWith L (a ≫ u) (g ≫ (liftingFunctor D L).map v) := by
  let sq := IsPullback.of_hasPullback (L Y).defined g
  have lhs := (pairWith_pullback L sq a).paste_horiz (map_pullback D L (u ⊗ₘ v))
  have rhs := pairWith_pullback L (sq.paste_horiz (map_pullback D L v)) (a ≫ u)
  apply (L (T ⊗ Z)).name_unique lhs
  simpa only [← Category.assoc, lift_map] using rhs

theorem pairWith_assoc (a : W ⟶ X) (b : W ⟶ Y) (g : W ⟶ (L Z).obj) :
    pairWith L (lift a b) g ≫ (liftingFunctor D L).map (α_ X Y Z).hom =
      pairWith L a (pairWith L b g) := by
  let sq := IsPullback.of_hasPullback (L Z).defined g
  have lhs := (pairWith_pullback L sq (lift a b)).paste_horiz
    (map_pullback D L (α_ X Y Z).hom)
  have rhs := pairWith_pullback L (pairWith_pullback L sq b) a
  apply (L (X ⊗ (Y ⊗ Z))).name_unique lhs
  convert rhs using 2
  ext <;> simp

theorem strength_bind (a : W ⟶ X) (g : W ⟶ (L Y).obj) (h : Y ⟶ (L Z).obj) :
    pairWith L a (g ≫ bind D L h) =
      pairWith L a g ≫ bind D L (pairWith L (fst X Y) (snd X Y ≫ h)) := by
  apply (L (X ⊗ Z)).hom_ext
  intro V w z
  rw [pairWith_value, ← Category.assoc w g, bind_value, ← Category.assoc w, bind_value]
  constructor
  · rintro ⟨hx, y, hy, hz⟩
    refine ⟨lift (w ≫ a) y, (pairWith_value L a g w _).mpr ?_,
      (pairWith_value L _ _ _ _).mpr ?_⟩
    · simp only [lift_fst, lift_snd]
      exact ⟨trivial, hy⟩
    · simpa only [lift_fst, ← Category.assoc, lift_snd] using And.intro hx hz
  · rintro ⟨xy, hxy, hz⟩
    obtain ⟨hx, hy⟩ := (pairWith_value L _ _ _ _).mp hxy
    obtain ⟨hx', hy'⟩ := (pairWith_value L _ _ _ _).mp hz
    exact ⟨hx.trans hx', xy ≫ snd _ _, hy, by simpa only [Category.assoc] using hy'⟩

def liftingStrength : TensorialStrength (liftingMonad D L) where
  app := strength L
  natural {X X' Y Y'} f g := by
    simpa only [pairWith, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using
      pairWith_natural D L (fst X (L Y).obj) (snd X (L Y).obj) f g
  unit X Y := by
    simpa only [Category.id_comp] using (strength_pullback L X Y).w.symm
  unitor Y := by
    have h := (strength_pullback L (𝟙_ C) Y).paste_horiz (map_pullback D L (λ_ Y).hom)
    apply (L Y).name_unique (by simpa only [Category.id_comp] using h)
    rw [leftUnitor_hom, leftUnitor_hom]
    exact (InternalLogic.projection_pullback _ _).flip
  associator X Y Z := by
    let a := fst (X ⊗ Y) (L Z).obj ≫ fst X Y
    let b := fst (X ⊗ Y) (L Z).obj ≫ snd X Y
    let g := snd (X ⊗ Y) (L Z).obj
    have ab : lift a b = fst (X ⊗ Y) (L Z).obj := by ext <;> simp [a, b]
    have bg : (α_ X Y (L Z).obj).hom ≫ snd _ _ = lift b g := by ext <;> simp [b, g]
    have step : lift a (pairWith L b g) =
        (α_ X Y (L Z).obj).hom ≫ (X ◁ strength L Y Z) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [a]
      · simp only [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc _ (snd _ _), bg]
        rfl
    have h := pairWith_assoc D L a b g
    change pairWith L (lift a b) g ≫ _ = lift a (pairWith L b g) ≫ _ at h
    rw [step, ab] at h
    simpa only [pairWith, g, lift_fst_snd, Category.id_comp, Category.assoc] using h
  multiplication X Y := by
    let a := fst X (L (L Y).obj).obj
    let g := snd X (L (L Y).obj).obj
    have lhs : lift a (g ≫ bind D L (𝟙 (L Y).obj)) =
        X ◁ (liftingMonad D L).μ.app Y := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, whiskerLeft_fst]; rfl
      · rw [lift_snd, whiskerLeft_snd]; rfl
    have rhs : (liftingFunctor D L).map (strength L X Y) ≫
        (liftingMonad D L).μ.app _ = bind D L (strength L X Y) := by
      change bind D L (strength L X Y ≫ (L (L (X ⊗ Y)).obj).defined) ≫
        bind D L (𝟙 (L (X ⊗ Y)).obj) = _
      rw [bind_assoc, Category.assoc, unit_bind, Category.comp_id]
    change _ = strength L X (L Y).obj ≫
      (liftingFunctor D L).map (strength L X Y) ≫ (liftingMonad D L).μ.app _
    rw [rhs]
    simpa only [pairWith, lhs, a, g, lift_fst_snd, Category.comp_id, Category.id_comp] using
      strength_bind D L a g (𝟙 (L Y).obj)

end EffectiveDomainTheory.PartialMapClassifier
