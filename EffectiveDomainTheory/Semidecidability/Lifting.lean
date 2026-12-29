import EffectiveDomainTheory.Semidecidability.PartialMapClassifier
import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# The lifting monad and partial maps

Binding uses pullback of the continuation's domain and composition with the
universal domain inclusion. All laws are checked in arbitrary test contexts.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.PartialMapClassifier

open CategoryTheory CategoryTheory.Limits EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {U V T W X Y Z : C}
variable (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- Name a partial map using its canonical domain representative. -/
def classify (p : PartialMap ρ σ X Y) : X ⟶ (L Y).obj :=
  (L Y).name p.domain.arrow p.value (by simpa only [Subobject.mk_arrow] using p.admissible)

theorem classify_pullback (p : PartialMap ρ σ X Y) :
    IsPullback p.value p.domain.arrow (L Y).defined (classify L p) :=
  (L Y).name_pullback ..

theorem classify_ofSpan (m : U ⟶ X) [Mono m] (v : U ⟶ Y)
    (h : Admissible ρ σ (Subobject.mk m)) :
    classify L (PartialMap.ofSpan m h v) = (L Y).name m v h := by
  apply (L Y).name_unique _ ((L Y).name_pullback m v h)
  exact (classify_pullback L (PartialMap.ofSpan m h v)).of_iso
    (Subobject.underlyingIso m) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [PartialMap.ofSpan]) (by simp [PartialMap.ofSpan]) (by simp) (by simp)

def partialMapEquiv (X Y : C) : PartialMap ρ σ X Y ≃ (X ⟶ (L Y).obj) :=
  Equiv.ofBijective (classify L) ⟨by
    intro a b h
    let s := classify_pullback L a
    have t := classify_pullback L b
    rw [← h] at t
    let e := s.isoIsPullback _ _ t
    apply PartialMap.ext_of_iso _ _ e
    · exact IsPullback.isoIsPullback_hom_snd _ _ s t
    · exact IsPullback.isoIsPullback_hom_fst _ _ s t,
  by
    intro g
    let s := IsPullback.of_hasPullback (L Y).defined g
    let h := (L Y).admissible_pullback_span s
    refine ⟨PartialMap.ofSpan _ h (pullback.fst _ _), ?_⟩
    rw [classify_ofSpan]
    exact (L Y).name_unique ((L Y).name_pullback ..) s⟩

/-- Reindexing is pullback of the domain and restriction of the value. -/
def reindex (p : PartialMap ρ σ X Y) (f : W ⟶ X) : PartialMap ρ σ W Y :=
  ⟨(Subobject.pullback f).obj p.domain, admissible_pullback ρ σ f p.admissible,
    Subobject.pullbackπ f p.domain ≫ p.value⟩

theorem classify_reindex (p : PartialMap ρ σ X Y) (f : W ⟶ X) :
    classify L (reindex p f) = f ≫ classify L p :=
  (L Y).name_unique (classify_pullback L _) ((Subobject.isPullback f p.domain).paste_horiz
    (classify_pullback L p))

def bind (f : X ⟶ (L Y).obj) : (L X).obj ⟶ (L Y).obj := by
  let square := IsPullback.of_hasPullback (L Y).defined f
  let h := (L Y).admissible_pullback_span square
  exact (L Y).name (pullback.snd (L Y).defined f ≫ (L X).defined) (pullback.fst _ _)
    (D.comp _ _ h (L X).admissible)

theorem bind_value (f : X ⟶ (L Y).obj) (w : W ⟶ (L X).obj) (y : W ⟶ Y) :
    w ≫ bind D L f = y ≫ (L Y).defined ↔
      ∃ x : W ⟶ X, w = x ≫ (L X).defined ∧ x ≫ f = y ≫ (L Y).defined := by
  unfold bind
  rw [(L Y).value_iff ((L Y).name_pullback ..)]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a ≫ pullback.snd _ _, (Category.assoc ..).symm,
      by rw [Category.assoc, Category.assoc, pullback.condition]⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨pullback.lift y x hx.symm, by simp, by simp⟩

@[simp] theorem unit_bind (f : X ⟶ (L Y).obj) : (L X).defined ≫ bind D L f = f := by
  apply (L Y).hom_ext
  intro W w y
  rw [← Category.assoc, bind_value]
  constructor
  · rintro ⟨x, h, hx⟩
    exact (cancel_mono _).mp h ▸ hx
  · exact fun h => ⟨w, rfl, h⟩

@[simp] theorem bind_unit (X : C) : bind D L (L X).defined = 𝟙 _ := by
  apply (L X).hom_ext
  intro W w x
  rw [bind_value, Category.comp_id]
  exact ⟨fun ⟨_, h, h'⟩ => h.trans h', fun h => ⟨x, h, rfl⟩⟩

theorem bind_assoc (f : X ⟶ (L Y).obj) (g : Y ⟶ (L Z).obj) :
    bind D L f ≫ bind D L g = bind D L (f ≫ bind D L g) := by
  apply (L Z).hom_ext
  intro W w z
  rw [← Category.assoc, bind_value, bind_value]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨x, hx, he⟩ := (bind_value D L f w y).mp hy
    exact ⟨x, hx, by rw [← Category.assoc, bind_value]; exact ⟨y, he, hz⟩⟩
  · rintro ⟨x, hx, he⟩
    rw [← Category.assoc, bind_value] at he
    obtain ⟨y, hy, hz⟩ := he
    exact ⟨y, (bind_value D L f w y).mpr ⟨x, hx, hy⟩, hz⟩

/-- Kleisli composition has exactly the pullback-composite domain and value. -/
theorem bind_pullback {f : X ⟶ (L Y).obj} {g : Y ⟶ (L Z).obj}
    {m : U ⟶ X} {n : V ⟶ Y} [Mono m] [Mono n] {v : U ⟶ Y} {u : V ⟶ Z}
    (s : IsPullback v m (L Y).defined f) (t : IsPullback u n (L Z).defined g) :
    IsPullback (pullback.fst n v ≫ u) (pullback.snd n v ≫ m) (L Z).defined
      (f ≫ bind D L g) := by
  let i := pullback.snd n v ≫ m
  let k := pullback.fst n v ≫ u
  have h := D.comp (pullback.snd n v) m
    (by rw [← Subobject.pullback_obj_mk (IsPullback.of_hasPullback n v)]
        exact admissible_pullback _ _ _ ((L Z).admissible_pullback_span t))
    ((L Y).admissible_pullback_span s)
  let a := (L Z).name i k h
  have ha := (L Z).name_pullback i k h
  suffices f ≫ bind D L g = a by rw [this]; exact ha
  apply (L Z).hom_ext
  intro T x z
  rw [← Category.assoc, bind_value, (L Z).value_iff ha]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨b, rfl, rfl⟩ := ((L Y).value_iff s _ _).mp hy
    obtain ⟨c, hc, rfl⟩ := ((L Z).value_iff t _ _).mp hz
    exact ⟨pullback.lift c b hc, by simp [i], by simp [k]⟩
  · rintro ⟨b, rfl, rfl⟩
    let c := b ≫ pullback.snd n v
    refine ⟨c ≫ v, ((L Y).value_iff s _ _).mpr ⟨c, Category.assoc .., rfl⟩,
      ((L Z).value_iff t _ _).mpr ⟨b ≫ pullback.fst n v, ?_, Category.assoc ..⟩⟩
    simp only [c, Category.assoc, pullback.condition]

abbrev liftingFunctor : C ⥤ C where
  obj A := (L A).obj
  map f := bind D L (f ≫ (L _).defined)
  map_id _ := by simp
  map_comp f g := by rw [bind_assoc]; simp

abbrev liftingMonad : Monad C where
  toFunctor := liftingFunctor D L
  η := { app := fun X => (L X).defined, naturality := fun X Y f => by
           change f ≫ (L Y).defined = (L X).defined ≫ bind D L _
           rw [unit_bind] }
  μ := { app := fun X => bind D L (𝟙 (L X).obj), naturality := fun X Y f => by
           change bind D L (bind D L (f ≫ (L Y).defined) ≫ (L (L Y).obj).defined) ≫
             bind D L (𝟙 (L Y).obj) = bind D L (𝟙 (L X).obj) ≫ bind D L (f ≫ (L Y).defined)
           rw [bind_assoc, bind_assoc, Category.assoc, unit_bind, Category.id_comp]
           exact congrArg (bind D L) (Category.comp_id _) }
  assoc X := by
    change bind D L (bind D L (𝟙 (L X).obj) ≫ (L (L X).obj).defined) ≫
      bind D L (𝟙 (L X).obj) = bind D L (𝟙 (L (L X).obj).obj) ≫ bind D L (𝟙 (L X).obj)
    rw [bind_assoc, bind_assoc, Category.assoc, unit_bind, Category.id_comp]
    exact congrArg (bind D L) (Category.comp_id _)
  left_unit X := unit_bind D L _
  right_unit X := by
    change bind D L ((L X).defined ≫ (L (L X).obj).defined) ≫ bind D L (𝟙 _) =
      𝟙 (L X).obj
    rw [bind_assoc, Category.assoc, unit_bind, Category.comp_id, bind_unit]

end EffectiveDomainTheory.PartialMapClassifier
