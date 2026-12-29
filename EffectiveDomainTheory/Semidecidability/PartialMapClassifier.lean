import EffectiveDomainTheory.Semidecidability.Rosolini

/-!
# Dominance-classified partial elements

The lift is the locus of partial singletons with classified support in the power
object. The graph argument generalizes EffectiveTopos's partial singleton classifier
from realizability objects to the internal logic of a cartesian closed regular category
with a subobject classifier.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality

namespace EffectiveDomainTheory

universe u v

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}

/-- The universal admissible mono at `Y`. Its pullbacks are precisely the partial maps to `Y`. -/
structure PartialMapClassifier (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (Y : C) where
  obj : C
  defined : Y ⟶ obj
  mono_defined : Mono defined
  admissible : Admissible ρ σ (Subobject.mk defined)
  universal {U X : C} (m : U ⟶ X) [Mono m] (v : U ⟶ Y) :
    Admissible ρ σ (Subobject.mk m) → ∃! name : X ⟶ obj, IsPullback v m defined name

attribute [instance] PartialMapClassifier.mono_defined

namespace PartialMapClassifier

variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {U X Y : C} (L : PartialMapClassifier ρ σ Y)

def name (m : U ⟶ X) [Mono m] (v : U ⟶ Y)
    (h : Admissible ρ σ (Subobject.mk m)) : X ⟶ L.obj :=
  Classical.choose (L.universal m v h)

theorem name_pullback (m : U ⟶ X) [Mono m] (v : U ⟶ Y)
    (h : Admissible ρ σ (Subobject.mk m)) : IsPullback v m L.defined (L.name m v h) :=
  (Classical.choose_spec (L.universal m v h)).1

theorem name_unique {m : U ⟶ X} [Mono m] {v : U ⟶ Y}
    {a b : X ⟶ L.obj} (ha : IsPullback v m L.defined a)
    (hb : IsPullback v m L.defined b) : a = b := by
  have hm : Admissible ρ σ (Subobject.mk m) := by
    rw [← Subobject.pullback_obj_mk ha]
    exact admissible_pullback ρ σ a L.admissible
  have h := (Classical.choose_spec (L.universal m v hm)).2
  exact (h a ha).trans (h b hb).symm

theorem admissible_pullback_span {a : X ⟶ L.obj} {m : U ⟶ X} [Mono m] {v : U ⟶ Y}
    (square : IsPullback v m L.defined a) : Admissible ρ σ (Subobject.mk m) := by
  rw [← Subobject.pullback_obj_mk square]
  exact admissible_pullback ρ σ a L.admissible

/-- Two classifiers of the same spans agree over the universal domain mono. -/
def comparisonIso (K : PartialMapClassifier ρ σ Y) : L.obj ≅ K.obj where
  hom := K.name L.defined (𝟙 Y) L.admissible
  inv := L.name K.defined (𝟙 Y) K.admissible
  hom_inv_id := L.name_unique (by
    simpa only [Category.id_comp] using
      (K.name_pullback L.defined (𝟙 Y) L.admissible).paste_horiz
        (L.name_pullback K.defined (𝟙 Y) K.admissible)) IsPullback.of_id_fst
  inv_hom_id := K.name_unique (by
    simpa only [Category.id_comp] using
      (L.name_pullback K.defined (𝟙 Y) K.admissible).paste_horiz
        (K.name_pullback L.defined (𝟙 Y) L.admissible)) IsPullback.of_id_fst

theorem comparisonIso_pullback (K : PartialMapClassifier ρ σ Y) :
    IsPullback (𝟙 Y) L.defined K.defined (L.comparisonIso K).hom :=
  K.name_pullback L.defined (𝟙 Y) L.admissible

theorem comparisonIso_name (K : PartialMapClassifier ρ σ Y) (m : U ⟶ X) [Mono m]
    (v : U ⟶ Y) (h : Admissible ρ σ (Subobject.mk m)) :
    L.name m v h ≫ (L.comparisonIso K).hom = K.name m v h := by
  apply K.name_unique _ (K.name_pullback m v h)
  simpa only [Category.comp_id] using
    (L.name_pullback m v h).paste_horiz (L.comparisonIso_pullback K)

/-- Extensionality uses arbitrary test contexts, including the actual domains. -/
theorem hom_ext {a b : X ⟶ L.obj}
    (h : ∀ {T : C} (x : T ⟶ X) (y : T ⟶ Y),
      x ≫ a = y ≫ L.defined ↔ x ≫ b = y ≫ L.defined) : a = b := by
  let s := IsPullback.of_hasPullback L.defined a
  apply L.name_unique s
  apply IsPullback.mk' ((h _ _).mp s.w.symm).symm
  · intro W x y hx hy
    exact s.hom_ext hx hy
  · intro W y x hb
    have ha := ((h x y).mpr hb.symm).symm
    exact ⟨s.lift y x ha, s.lift_fst .., s.lift_snd ..⟩

theorem value_iff {m : U ⟶ X} [Mono m] {v : U ⟶ Y} {a : X ⟶ L.obj}
    (h : IsPullback v m L.defined a) {T : C} (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ a = y ≫ L.defined ↔ ∃ w : T ⟶ U, w ≫ m = x ∧ w ≫ v = y := by
  constructor
  · exact fun e => ⟨h.lift y x e.symm, h.lift_snd .., h.lift_fst ..⟩
  · rintro ⟨w, rfl, rfl⟩
    simp only [Category.assoc, h.w]

end PartialMapClassifier

namespace PartialSingleton

open InternalLogic

variable [CartesianMonoidalCategory C] [MonoidalClosed C]
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {U V X Y Z : C}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev membership (ρ : SubobjectRepresentableBy Ω) (Y : C) : Subobject (Y ⊗ Power (Ω := Ω) Y) :=
  family ρ (𝟙 (Power (Ω := Ω) Y))

abbrev familyProjection (g : X ⟶ Power (Ω := Ω) Y) : (family ρ g : C) ⟶ X :=
  (family ρ g).arrow ≫ snd Y X

private theorem fiberSquare (g : X ⟶ Power (Ω := Ω) Y) :
    ∃ k, IsPullback k (familyProjection (ρ := ρ) g)
      (familyProjection (ρ := ρ) (𝟙 (Power (Ω := Ω) Y))) g := by
  have hg := (family_substitute ρ g (𝟙 _))
  rw [Category.comp_id] at hg
  let e := Subobject.isoOfEq _ _ hg
  let R := membership ρ Y
  let k := e.hom ≫ Subobject.pullbackπ (Y ◁ g) R
  have hm : IsPullback k (family ρ g).arrow R.arrow (Y ◁ g) :=
    (Subobject.isPullback (Y ◁ g) R).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [k]) (by simp [e, R, membership]) (by simp) (by simp)
  exact ⟨k, hm.paste_vert (projection_pullback Y g)⟩

private def singletonLocus (ρ : SubobjectRepresentableBy Ω) (r : U ⟶ V) : Subobject V :=
  forallAlong ρ (pullback.fst r r ≫ r)
    (equalizerSubobject (pullback.fst r r) (pullback.snd r r))

private theorem singletonLocus_factors {r : U ⟶ V} {g : X ⟶ V} {a : Z ⟶ U} {m : Z ⟶ X}
    (square : IsPullback a m r g) : (singletonLocus ρ r).Factors g ↔ Mono m := by
  rw [singletonLocus, factors_forallAlong, equalizerSubobject_factors_iff]
  let k := pullback.fst r r ≫ r
  constructor
  · intro h
    refine ⟨fun {T} x y hxy => square.hom_ext ?_ hxy⟩
    have hw : (x ≫ a) ≫ r = (y ≫ a) ≫ r := by
      rw [Category.assoc, Category.assoc, square.w, ← Category.assoc x, hxy, Category.assoc]
    let l := pullback.lift (x ≫ a) (y ≫ a) hw
    have hl : l ≫ k = (x ≫ m) ≫ g := by
      change l ≫ pullback.fst r r ≫ r = _
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, square.w, Category.assoc]
    change pullback.fst k g ≫ pullback.fst r r = pullback.fst k g ≫ pullback.snd r r at h
    simpa only [← Category.assoc, pullback.lift_fst, l, pullback.lift_snd] using
      congrArg (pullback.lift l (x ≫ m) hl ≫ ·) h
  · intro hm
    let x := pullback.fst k g ≫ pullback.fst r r
    let y := pullback.fst k g ≫ pullback.snd r r
    let t := pullback.snd k g
    have hx : x ≫ r = t ≫ g := by
      simpa only [x, Category.assoc] using pullback.condition (f := k) (g := g)
    have hy : y ≫ r = t ≫ g := by
      rw [← hx]
      simp only [x, y, Category.assoc, pullback.condition]
    have he : square.lift x t hx = square.lift y t hy :=
      (cancel_mono m).mp ((square.lift_snd ..).trans (square.lift_snd ..).symm)
    exact (square.lift_fst x t hx).symm.trans
      ((congrArg (· ≫ a) he).trans (square.lift_fst y t hy))

private def support (ρ : SubobjectRepresentableBy Ω) (Y : C) :
    Subobject (Power (Ω := Ω) Y) :=
  (Subobject.«exists» (familyProjection (ρ := ρ) (𝟙 (Power (Ω := Ω) Y)))).obj ⊤

private theorem support_substitute (g : X ⟶ Power (Ω := Ω) Y) :
    (Subobject.pullback g).obj (support ρ Y) = imageSubobject (familyProjection (ρ := ρ) g) := by
  obtain ⟨k, sq⟩ := fiberSquare (ρ := ρ) g
  rw [support, EffectiveTopos.subobject_exists_beckChevalley sq, Subobject.pullback_top,
    Subobject.exists_eq_imageSubobject, imageSubobject_iso_comp]

private def locus (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (Y : C) :
    Subobject (Power (Ω := Ω) Y) :=
  singletonLocus ρ (familyProjection (ρ := ρ) (𝟙 (Power (Ω := Ω) Y))) ⊓
    (Subobject.pullback (ρ.homEquiv.symm (support ρ Y))).obj σ

private theorem locus_factors (g : X ⟶ Power (Ω := Ω) Y) :
    (locus ρ σ Y).Factors g ↔ Mono (familyProjection (ρ := ρ) g) ∧
      Admissible ρ σ (imageSubobject (familyProjection (ρ := ρ) g)) := by
  obtain ⟨k, sq⟩ := fiberSquare (ρ := ρ) g
  rw [locus, Subobject.inf_factors, singletonLocus_factors sq, pullback_factors_iff,
    admissible_iff_factor]
  have he : g ≫ ρ.homEquiv.symm (support ρ Y) =
      ρ.homEquiv.symm (imageSubobject (familyProjection (ρ := ρ) g)) := by
    apply ρ.homEquiv.injective
    rw [classified_comp, ρ.homEquiv.apply_symm_apply, ρ.homEquiv.apply_symm_apply,
      support_substitute]
  rw [he, factors_iff_arrow]

abbrev Lift (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (Y : C) : C := locus ρ σ Y

private abbrev relation (g : X ⟶ Lift ρ σ Y) :=
  family ρ (g ≫ (locus ρ σ Y).arrow)

private def names (g : X ⟶ Lift ρ σ Y) (m : U ⟶ X) [Mono m] (v : U ⟶ Y) : Prop :=
  relation g = Subobject.mk (lift v m)

private theorem names_unique {g h : X ⟶ Lift ρ σ Y} {m : U ⟶ X} [Mono m] {v : U ⟶ Y}
    (hg : names g m v) (hh : names h m v) : g = h :=
  (cancel_mono (locus ρ σ Y).arrow).mp ((powerEquiv ρ Y X).injective (hg.trans hh.symm))

private def name (m : U ⟶ X) [Mono m] (v : U ⟶ Y)
    (hm : Admissible ρ σ (Subobject.mk m)) : X ⟶ Lift ρ σ Y :=
  (locus ρ σ Y).factorThru (classify ρ (Subobject.mk (lift v m))) (by
    rw [locus_factors]
    let good (P : Subobject (Y ⊗ X)) := Mono (P.arrow ≫ snd _ _) ∧
      Admissible ρ σ (imageSubobject (P.arrow ≫ snd _ _))
    change good (family ρ (classify ρ _))
    rw [family_classify]
    unfold good
    have he : (Subobject.mk (lift v m)).arrow ≫ snd _ _ =
        (Subobject.underlyingIso (lift v m)).hom ≫ m := by
      rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, lift_snd]
    rw [he, imageSubobject_iso_comp, imageSubobject_mono]
    exact ⟨inferInstance, hm⟩)

private theorem name_names (m : U ⟶ X) [Mono m] (v : U ⟶ Y)
    (hm : Admissible ρ σ (Subobject.mk m)) : names (name m v hm) m v := by
  simp only [names, relation, name, Subobject.factorThru_arrow, family_classify]

private theorem exists_span (g : X ⟶ Lift ρ σ Y) :
    ∃ (U : C) (m : U ⟶ X) (_ : Mono m) (v : U ⟶ Y),
      Admissible ρ σ (Subobject.mk m) ∧ names g m v := by
  let R := relation g
  obtain ⟨hm, ha⟩ := (locus_factors (g ≫ _)).mp (Subobject.factors_comp_arrow g)
  let m := R.arrow ≫ snd _ _
  have : Mono m := hm
  change Admissible _ _ (imageSubobject m) at ha
  rw [imageSubobject_mono] at ha
  refine ⟨_, m, this, R.arrow ≫ fst _ _, ha, ?_⟩
  change R = Subobject.mk _
  have e : lift (R.arrow ≫ fst _ _) m = R.arrow := by ext <;> simp [m]
  simp only [e, Subobject.mk_arrow]

private theorem names_baseChange {g : X ⟶ Lift ρ σ Y} {m : U ⟶ X} [Mono m] {v : U ⟶ Y}
    (h : names g m v) {k : V ⟶ U} {d : V ⟶ Z} [Mono d] {f : Z ⟶ X}
    (square : IsPullback k d m f) : names (f ≫ g) d (k ≫ v) := by
  change family ρ ((f ≫ g) ≫ _) = _
  rw [Category.assoc, family_substitute, show family ρ (g ≫ (locus ρ σ Y).arrow) = _ from h]
  apply Subobject.pullback_obj_mk (f' := k)
  apply IsPullback.mk'
  · ext <;> simp [square.w]
  · intro T a b hk hd
    apply square.hom_ext hk
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hd
  · intro T a b hab
    have hd : a ≫ m = (b ≫ snd _ _) ≫ f := by
      simpa only [Category.assoc, lift_snd, whiskerLeft_snd] using congrArg (· ≫ snd _ _) hab
    have hv : a ≫ v = b ≫ fst _ _ := by
      simpa only [Category.assoc, lift_fst, whiskerLeft_fst] using congrArg (· ≫ fst _ _) hab
    let z := square.lift a (b ≫ snd _ _) hd
    refine ⟨z, square.lift_fst .., CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, lift_fst, ← Category.assoc, square.lift_fst]
      exact hv
    · simpa only [Category.assoc, lift_snd] using square.lift_snd a (b ≫ snd _ _) hd

private def unit (D : IsDominance ρ σ) (Y : C) : Y ⟶ Lift ρ σ Y :=
  name (𝟙 Y) (𝟙 Y) (by simpa only [← Subobject.top_eq_id] using D.total Y)

private theorem unit_names (D : IsDominance ρ σ) (v : X ⟶ Y) :
    names (v ≫ unit D Y) (𝟙 X) v := by
  have h : names (unit D Y) (𝟙 Y) (𝟙 Y) := name_names ..
  simpa only [Category.comp_id] using names_baseChange h (IsPullback.of_id_snd (f := v))

private theorem names_pullback (D : IsDominance ρ σ) {g : X ⟶ Lift ρ σ Y}
    {m : U ⟶ X} [Mono m] {v : U ⟶ Y} (h : names g m v) : IsPullback v m (unit D Y) g := by
  have self : IsPullback (𝟙 U) (𝟙 U) m m := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have hv := names_baseChange h self
  rw [Category.id_comp] at hv
  apply IsPullback.mk' (names_unique (unit_names D v) hv)
  · intro T a b _ he
    exact (cancel_mono m).mp he
  · intro T y x he
    have hh : names (x ≫ g) (𝟙 T) y := he ▸ unit_names D y
    have hf : (relation (x ≫ g)).Factors (lift y (𝟙 T)) :=
      hh.symm ▸ Subobject.mk_factors_self _
    change (family ρ ((x ≫ g) ≫ _)).Factors _ at hf
    rw [Category.assoc, family_substitute, pullback_factors_iff,
      show family ρ (g ≫ (locus ρ σ Y).arrow) = _ from h, lift_whiskerLeft, Category.id_comp] at hf
    obtain ⟨w, hw⟩ := hf
    change w ≫ lift v m = lift y x at hw
    exact ⟨w, by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hw,
      by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hw⟩

private theorem pullback_names (D : IsDominance ρ σ) {g : X ⟶ Lift ρ σ Y}
    {m : U ⟶ X} [Mono m] {v : U ⟶ Y} (square : IsPullback v m (unit D Y) g) :
    names g m v := by
  obtain ⟨V, n, hn, w, _, h⟩ := exists_span g
  unfold names at h ⊢
  rw [h]
  apply Subobject.mk_eq_mk_of_comm _ _ ((names_pullback D h).isoIsPullback _ _ square)
  apply CartesianMonoidalCategory.hom_ext <;> simp

private instance (D : IsDominance ρ σ) (Y : C) : Mono (unit D Y) := by
  constructor
  intro T a b h
  have ha := unit_names D a
  have hb : names (a ≫ unit D Y) (𝟙 T) b := h.symm ▸ unit_names D b
  let i := Subobject.isoOfMkEqMk _ _ (ha.symm.trans hb)
  have hw : i.hom ≫ lift b (𝟙 T) = lift a (𝟙 T) := Subobject.ofMkLEMk_comp _
  have hw' : i.hom = 𝟙 T := by
    simpa only [Category.assoc, lift_snd, Category.comp_id] using congrArg (· ≫ snd _ _) hw
  simpa only [hw', Category.id_comp, Category.assoc, lift_fst] using
    (congrArg (· ≫ fst _ _) hw).symm

/-- The classifier exists for every dominance, not only in the effective topos. -/
def classifier (D : IsDominance ρ σ) (Y : C) : PartialMapClassifier ρ σ Y where
  obj := Lift ρ σ Y
  defined := unit D Y
  mono_defined := inferInstance
  admissible := by
    obtain ⟨U, m, hm, v, ha, h⟩ := exists_span (𝟙 (Lift ρ σ Y))
    have e := Subobject.pullback_obj_mk (names_pullback D h)
    rw [Subobject.pullback_id] at e
    exact e.symm ▸ ha
  universal := by
    intro U X m _ v hm
    exact ⟨name m v hm, names_pullback D (name_names m v hm), fun _ h =>
      names_unique (pullback_names D h) (name_names m v hm)⟩

end PartialSingleton

end EffectiveDomainTheory
