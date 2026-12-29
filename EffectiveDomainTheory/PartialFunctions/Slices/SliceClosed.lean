import EffectiveDomainTheory.PartialFunctions.Slices.SliceClassifier
import EffectiveDomainTheory.OrderTheory.Presheaves

/-!
# Exponentials in a slice (§33.2)

The slice `E/S` is cartesian closed. For `p : X → S` and `q : Y → S`, the exponential is the
object of pairs `(s, R)` with `s : S` and `R ⊆ X × Y` a relation which lives over `s` and is
total and single valued on the fibre `X_s`:

* `(x, y) ∈ R` implies `p x = s` and `q y = s`;
* `p x = s` implies `∃ y. (x, y) ∈ R`;
* `(x, y) ∈ R` and `(x, y') ∈ R` imply `y = y'`.

It is a subobject of `S × P(X × Y)` in `E`, built from the bounded quantifiers of the internal
logic. A map `X ×_S Z → Y` over `S` corresponds to its graph, and conversely a functional
relation has a unique value map, since its projection is monic and regular epic.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]

/-! ## The diagonal -/

omit [Regular C] in
instance mono_lift_id (Z : C) : Mono (lift (𝟙 Z) (𝟙 Z)) where
  right_cancellation a b h := by
    simpa only [Category.assoc, lift_fst, Category.comp_id] using congrArg (· ≫ fst Z Z) h

/-- The diagonal of an object, the equality predicate. -/
def diag (Z : C) : Subobject (Z ⊗ Z) := Subobject.mk (lift (𝟙 Z) (𝟙 Z))

omit [Regular C] in
theorem factors_diag {Z T : C} (a b : T ⟶ Z) : (diag Z).Factors (lift a b) ↔ a = b := by
  rw [diag, mk_factors_iff']
  constructor
  · rintro ⟨k, hk⟩
    have h₁ := congrArg (· ≫ fst Z Z) hk
    have h₂ := congrArg (· ≫ snd Z Z) hk
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id] at h₁ h₂
    rw [← h₁, ← h₂]
  · rintro rfl
    exact ⟨a, by rw [comp_lift, Category.comp_id]⟩

variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω) {S : C}

namespace Exp

variable (X Y : Over S)

/-- Relations from `X` to `Y`: the power object of `X × Y` in `E`. -/
abbrev rel (_ρ : SubobjectRepresentableBy Ω) (X Y : Over S) : C :=
  Power (Ω := Ω) (X.left ⊗ Y.left)

/-- The ambient object `S × P(X × Y)`. -/
abbrev ambient (ρ : SubobjectRepresentableBy Ω) (X Y : Over S) : C := S ⊗ rel ρ X Y

/-- Membership `(x, y) ∈ R`. -/
abbrev Mem {V : C} (x : V ⟶ X.left) (y : V ⟶ Y.left) (R : V ⟶ rel ρ X Y) : Prop :=
  (Family.universal ρ (X.left ⊗ Y.left)).Factors (lift (lift x y) R)

theorem mem_reindex {V W : C} (e : V ⟶ W) {x : W ⟶ X.left} {y : W ⟶ Y.left}
    {R : W ⟶ rel ρ X Y} (h : Mem ρ X Y x y R) : Mem ρ X Y (e ≫ x) (e ≫ y) (e ≫ R) := by
  have := holds_precomp h e
  rwa [comp_lift, comp_lift] at this

theorem mem_reflect {V W : C} (e : V ⟶ W) [IsRegularEpi e] {x : W ⟶ X.left}
    {y : W ⟶ Y.left} {R : W ⟶ rel ρ X Y} (h : Mem ρ X Y (e ≫ x) (e ≫ y) (e ≫ R)) :
    Mem ρ X Y x y R := by
  rw [Mem, ← comp_lift, ← comp_lift] at h
  exact holds_of_cover e h

/-- A relation in context `W`, over `s`, total and single valued on the fibre over `s`. -/
structure IsFun {W : C} (s : W ⟶ S) (R : W ⟶ rel ρ X Y) : Prop where
  over {V : C} (e : V ⟶ W) (x : V ⟶ X.left) (y : V ⟶ Y.left) :
    Mem ρ X Y x y (e ≫ R) → x ≫ X.hom = e ≫ s ∧ y ≫ Y.hom = e ≫ s
  total {V : C} (e : V ⟶ W) (x : V ⟶ X.left) :
    x ≫ X.hom = e ≫ s →
      Locally V (fun _ d => ∃ y : _ ⟶ Y.left, Mem ρ X Y (d ≫ x) y (d ≫ e ≫ R))
  unique {V : C} (e : V ⟶ W) (x : V ⟶ X.left) (y y' : V ⟶ Y.left) :
    Mem ρ X Y x y (e ≫ R) → Mem ρ X Y x y' (e ≫ R) → y = y'

/-- The clause `(x, y) ∈ R ⇒ p x = s ∧ q y = s`. -/
def overLocus : Subobject (ambient ρ X Y) :=
  let A := X.left ⊗ Y.left
  let E := ambient ρ X Y
  let s : A ⊗ E ⟶ S := snd A E ≫ fst S _
  includesOn ρ A (pull (A ◁ snd S _) (Family.universal ρ A))
    (pull (lift (fst A E ≫ fst _ _ ≫ X.hom) s) (diag S) ⊓
      pull (lift (fst A E ≫ snd _ _ ≫ Y.hom) s) (diag S))

/-- The clause `p x = s ⇒ ∃ y. (x, y) ∈ R`. -/
def totalLocus : Subobject (ambient ρ X Y) :=
  let E := ambient ρ X Y
  let B := X.left ⊗ E
  includesOn ρ X.left (pull (lift (fst X.left E ≫ X.hom) (snd X.left E ≫ fst S _)) (diag S))
    (existsOn Y.left (pull (lift (lift (snd Y.left B ≫ fst X.left E) (fst Y.left B))
      (snd Y.left B ≫ snd X.left E ≫ snd S _)) (Family.universal ρ (X.left ⊗ Y.left))))

/-- The clause `(x, y) ∈ R ∧ (x, y') ∈ R ⇒ y = y'`. -/
def uniqueLocus : Subobject (ambient ρ X Y) :=
  let E := ambient ρ X Y
  let K := X.left ⊗ (Y.left ⊗ Y.left)
  let r := snd K E ≫ snd S _
  let x := fst K E ≫ fst _ _
  let y := fst K E ≫ snd _ _ ≫ fst _ _
  let y' := fst K E ≫ snd _ _ ≫ snd _ _
  let U := Family.universal ρ (X.left ⊗ Y.left)
  includesOn ρ K (pull (lift (lift x y) r) U ⊓ pull (lift (lift x y') r) U)
    (pull (lift y y') (diag Y.left))

/-- The functional relations over points of `S`. -/
def funLocus : Subobject (ambient ρ X Y) :=
  overLocus ρ X Y ⊓ totalLocus ρ X Y ⊓ uniqueLocus ρ X Y

variable {X Y}

theorem factors_overLocus {W : C} (z : W ⟶ ambient ρ X Y) :
    (overLocus ρ X Y).Factors z ↔ ∀ ⦃V : C⦄ (e : V ⟶ W) (x : V ⟶ X.left) (y : V ⟶ Y.left),
      Mem ρ X Y x y (e ≫ z ≫ snd _ _) →
        x ≫ X.hom = e ≫ z ≫ fst _ _ ∧ y ≫ Y.hom = e ≫ z ≫ fst _ _ := by
  rw [overLocus, holds_includesOn]
  simp only [holds_pull, holds_inf, comp_lift, lift_whiskerLeft, lift_fst_assoc, lift_snd_assoc,
    factors_diag, Category.assoc]
  constructor
  · intro h V e x y hm
    have := h e (lift x y)
    simp only [lift_fst_assoc, lift_snd_assoc] at this
    exact this hm
  · intro h V e a hm
    rw [← lift_comp_fst_snd a] at hm
    simpa only [Category.assoc] using h e _ _ hm

theorem factors_totalLocus {W : C} (z : W ⟶ ambient ρ X Y) :
    (totalLocus ρ X Y).Factors z ↔ ∀ ⦃V : C⦄ (e : V ⟶ W) (x : V ⟶ X.left),
      x ≫ X.hom = e ≫ z ≫ fst _ _ →
        Locally V (fun _ d => ∃ y : _ ⟶ Y.left, Mem ρ X Y (d ≫ x) y (d ≫ e ≫ z ≫ snd _ _)) := by
  rw [totalLocus, holds_includesOn]
  simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, factors_diag,
    Category.assoc, holds_existsOn, lift_fst]

theorem factors_uniqueLocus {W : C} (z : W ⟶ ambient ρ X Y) :
    (uniqueLocus ρ X Y).Factors z ↔ ∀ ⦃V : C⦄ (e : V ⟶ W) (x : V ⟶ X.left)
      (y y' : V ⟶ Y.left), Mem ρ X Y x y (e ≫ z ≫ snd _ _) →
        Mem ρ X Y x y' (e ≫ z ≫ snd _ _) → y = y' := by
  rw [uniqueLocus, holds_includesOn]
  simp only [holds_pull, holds_inf, comp_lift, lift_fst_assoc, lift_snd_assoc, factors_diag,
    Category.assoc]
  constructor
  · intro h V e x y y' hy hy'
    have := h e (lift x (lift y y'))
    simp only [lift_snd_assoc, lift_fst, lift_snd] at this
    exact this ⟨hy, hy'⟩
  · rintro h V e k ⟨hy, hy'⟩
    exact h e _ _ _ hy hy'

theorem factors_funLocus {W : C} (z : W ⟶ ambient ρ X Y) :
    (funLocus ρ X Y).Factors z ↔ IsFun ρ X Y (z ≫ fst _ _) (z ≫ snd _ _) := by
  rw [funLocus, holds_inf, holds_inf, factors_overLocus, factors_totalLocus,
    factors_uniqueLocus]
  constructor
  · rintro ⟨⟨ho, ht⟩, hu⟩
    refine ⟨fun e x y hm => ?_, fun e x hx => ?_, fun e x y y' hy hy' => ?_⟩
    · simpa only [Category.assoc] using ho e x y (by simpa only [Category.assoc] using hm)
    · simpa only [Category.assoc] using ht e x (by simpa only [Category.assoc] using hx)
    · exact hu e x y y' (by simpa only [Category.assoc] using hy)
        (by simpa only [Category.assoc] using hy')
  · intro h
    refine ⟨⟨fun V e x y hm => ?_, fun V e x hx => ?_⟩, fun V e x y y' hy hy' => ?_⟩
    · simpa only [Category.assoc] using h.over e x y (by simpa only [Category.assoc] using hm)
    · simpa only [Category.assoc] using h.total e x (by simpa only [Category.assoc] using hx)
    · exact h.unique e x y y' (by simpa only [Category.assoc] using hy)
        (by simpa only [Category.assoc] using hy')

/-! ## The exponential object -/

variable {ρ}
variable (X Y : Over S)

variable (ρ) in
/-- The exponential `Y^X` over `S`: functional relations over points of `S`. -/
def obj : Over S := Over.mk ((funLocus ρ X Y).arrow ≫ fst S (rel ρ X Y))

variable {X Y} {Z : Over S}

/-! ### From maps to functional relations -/

/-- The graph `{((x, f(x, z)), z)}` of a map `X ×_S Z → Y`. -/
def graphMap (f : X ⊗ Z ⟶ Y) : (X ⊗ Z).left ⟶ (X.left ⊗ Y.left) ⊗ Z.left :=
  lift (lift (pullback.fst X.hom Z.hom) f.left) (pullback.snd X.hom Z.hom)

instance (f : X ⊗ Z ⟶ Y) : Mono (graphMap f) where
  right_cancellation a b h := by
    apply pullback.hom_ext
    · simpa only [graphMap, Category.assoc, lift_fst_assoc, lift_fst] using
        congrArg (· ≫ fst _ _ ≫ fst _ _) h
    · simpa only [graphMap, Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h

/-- The graph of a map as a family of relations parametrized by `Z`. -/
def graphRel (f : X ⊗ Z ⟶ Y) : Subobject ((X.left ⊗ Y.left) ⊗ Z.left) :=
  Subobject.mk (graphMap f)

omit [MonoidalClosed C] in
theorem factors_graphRel (f : X ⊗ Z ⟶ Y) {V : C} (x : V ⟶ X.left) (y : V ⟶ Y.left)
    (e : V ⟶ Z.left) : (graphRel f).Factors (lift (lift x y) e) ↔
      ∃ w : V ⟶ (X ⊗ Z).left, w ≫ pullback.fst _ _ = x ∧ w ≫ pullback.snd _ _ = e ∧
        w ≫ f.left = y := by
  rw [graphRel, mk_factors_iff']
  constructor
  · rintro ⟨w, hw⟩
    have h₁ := congrArg (· ≫ fst _ _ ≫ fst _ _) hw
    have h₂ := congrArg (· ≫ fst _ _ ≫ snd _ _) hw
    have h₃ := congrArg (· ≫ snd _ _) hw
    simp only [graphMap, Category.assoc, lift_fst, lift_snd, lift_fst_assoc] at h₁ h₂ h₃
    exact ⟨w, h₁, h₃, h₂⟩
  · rintro ⟨w, h₁, h₃, h₂⟩
    exact ⟨w, by simp only [graphMap, comp_lift, h₁, h₂, h₃]⟩

variable (ρ) in
/-- The relation named by a map. -/
def name (f : X ⊗ Z ⟶ Y) : Z.left ⟶ rel ρ X Y := classify ρ (graphRel f)

theorem mem_name (f : X ⊗ Z ⟶ Y) {V : C} (x : V ⟶ X.left) (y : V ⟶ Y.left)
    (e : V ⟶ Z.left) : Mem ρ X Y x y (e ≫ name ρ f) ↔ (graphRel f).Factors (lift (lift x y) e) := by
  change Family.Holds (Family.universal ρ _) (lift x y) (e ≫ classify ρ (graphRel f)) ↔ _
  rw [← Family.holds_changeParam, Family.universal_classify]

theorem isFun_name (f : X ⊗ Z ⟶ Y) : IsFun ρ X Y Z.hom (name ρ f) where
  over e x y hm := by
    obtain ⟨w, h₁, h₃, h₂⟩ := (factors_graphRel f x y e).mp ((mem_name f x y e).mp hm)
    have hw : (pullback.fst X.hom Z.hom ≫ X.hom) = pullback.snd X.hom Z.hom ≫ Z.hom :=
      pullback.condition
    have hf : f.left ≫ Y.hom = pullback.fst X.hom Z.hom ≫ X.hom := Over.w f
    refine ⟨?_, ?_⟩
    · rw [← h₁, ← h₃, Category.assoc, Category.assoc, hw]
    · rw [← h₂, ← h₃, Category.assoc, Category.assoc, hf, hw]
  total e x hx := Locally.here (by
    refine ⟨pullback.lift x e hx ≫ f.left, ?_⟩
    rw [Category.id_comp, Category.id_comp, mem_name, factors_graphRel]
    exact ⟨pullback.lift x e hx, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, rfl⟩)
  unique e x y y' hy hy' := by
    obtain ⟨w, h₁, h₃, rfl⟩ := (factors_graphRel f x y e).mp ((mem_name f x y e).mp hy)
    obtain ⟨w', h₁', h₃', rfl⟩ := (factors_graphRel f x y' e).mp ((mem_name f x y' e).mp hy')
    rw [pullback.hom_ext (h₁.trans h₁'.symm) (h₃.trans h₃'.symm)]

theorem factors_funLocus_name (f : X ⊗ Z ⟶ Y) :
    (funLocus ρ X Y).Factors (lift Z.hom (name ρ f)) := by
  rw [factors_funLocus ρ, lift_fst, lift_snd]
  exact isFun_name f

variable (ρ) in
/-- Currying: a map `X ×_S Z → Y` over `S` as a map `Z → Y^X` over `S`. -/
def curry (f : X ⊗ Z ⟶ Y) : Z ⟶ obj ρ X Y :=
  Over.homMk ((funLocus ρ X Y).factorThru (lift Z.hom (name ρ f))
    (factors_funLocus_name f)) (by
    change _ ≫ (funLocus ρ X Y).arrow ≫ fst S _ = Z.hom
    rw [Subobject.factorThru_arrow_assoc, lift_fst])

@[reassoc (attr := simp)] theorem curry_left_arrow (f : X ⊗ Z ⟶ Y) :
    (curry ρ f).left ≫ (funLocus ρ X Y).arrow = lift Z.hom (name ρ f) :=
  Subobject.factorThru_arrow _ _ (factors_funLocus_name f)

/-! ### From functional relations to maps -/

/-- The point of `S × P(X × Y)` named by a map into the exponential. -/
abbrev point (g : Z ⟶ obj ρ X Y) : Z.left ⟶ ambient ρ X Y := g.left ≫ (funLocus ρ X Y).arrow

theorem point_fst (g : Z ⟶ obj ρ X Y) : point g ≫ fst _ _ = Z.hom := by
  rw [Category.assoc]
  exact Over.w g

theorem isFun_point (g : Z ⟶ obj ρ X Y) : IsFun ρ X Y Z.hom (point g ≫ snd _ _) := by
  rw [← point_fst g]
  exact (factors_funLocus ρ (point g)).mp (Subobject.factors_comp_arrow _)

/-- The value relation `{((x, z), y) | (x, y) ∈ R_z}` on `X ×_S Z`. -/
def valueRel (g : Z ⟶ obj ρ X Y) : Subobject ((X ⊗ Z).left ⊗ Y.left) :=
  pull (lift (lift (fst _ _ ≫ pullback.fst X.hom Z.hom) (snd _ _))
    (fst _ _ ≫ pullback.snd X.hom Z.hom ≫ point g ≫ snd _ _))
    (Family.universal ρ (X.left ⊗ Y.left))

theorem factors_valueRel (g : Z ⟶ obj ρ X Y) {V : C} (w : V ⟶ (X ⊗ Z).left)
    (y : V ⟶ Y.left) : (valueRel g).Factors (lift w y) ↔
      Mem ρ X Y (w ≫ pullback.fst _ _) y (w ≫ pullback.snd _ _ ≫ point g ≫ snd _ _) := by
  rw [valueRel, holds_pull, comp_lift, comp_lift, lift_fst_assoc, lift_snd, lift_fst_assoc]

/-- The projection of the value relation to `X ×_S Z`. -/
abbrev source (g : Z ⟶ obj ρ X Y) : (valueRel g : C) ⟶ (X ⊗ Z).left :=
  (valueRel g).arrow ≫ fst _ _

/-- The value component of the value relation. -/
abbrev value (g : Z ⟶ obj ρ X Y) : (valueRel g : C) ⟶ Y.left := (valueRel g).arrow ≫ snd _ _

theorem mem_of_factors (g : Z ⟶ obj ρ X Y) {V : C} (t : V ⟶ (valueRel g : C)) :
    Mem ρ X Y (t ≫ source g ≫ pullback.fst _ _) (t ≫ value g)
      (t ≫ source g ≫ pullback.snd _ _ ≫ point g ≫ snd _ _) := by
  have h := (factors_valueRel g (t ≫ source g) (t ≫ value g)).mp (by
    rw [← comp_lift, lift_comp_fst_snd]
    exact Subobject.factors_comp_arrow _)
  simpa only [Category.assoc] using h

instance (g : Z ⟶ obj ρ X Y) : Mono (source g) where
  right_cancellation {V} a b hab := by
    have ha := mem_of_factors g a
    have hb := mem_of_factors g b
    simp only [← Category.assoc, hab] at ha
    simp only [Category.assoc] at ha hb
    have hv : a ≫ value g = b ≫ value g := by
      have := (isFun_point g).unique (b ≫ source g ≫ pullback.snd _ _)
        (b ≫ source g ≫ pullback.fst _ _) (a ≫ value g) (b ≫ value g)
      simp only [Category.assoc] at this
      exact this ha hb
    apply (cancel_mono (valueRel g).arrow).mp
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using hab
    · simpa only [Category.assoc] using hv

instance (g : Z ⟶ obj ρ X Y) : IsRegularEpi (source g) := by
  have hx : pullback.fst X.hom Z.hom ≫ X.hom = pullback.snd X.hom Z.hom ≫ Z.hom :=
    pullback.condition
  obtain ⟨V, d, hd, y, hy⟩ := (isFun_point g).total (pullback.snd X.hom Z.hom)
    (pullback.fst X.hom Z.hom) hx
  obtain ⟨m, hm⟩ : ∃ m : V ⟶ (valueRel g : C), m ≫ source g = d := by
    refine ⟨(valueRel g).factorThru (lift d y) ((factors_valueRel g d y).mpr ?_), ?_⟩
    · simpa only [Category.assoc] using hy
    · simp only [source, Subobject.factorThru_arrow_assoc, lift_fst]
  have : IsRegularEpi (m ≫ source g) := by rw [hm]; exact hd
  have : StrongEpi (source g) := strongEpi_of_strongEpi m (source g)
  infer_instance

/-- The underlying map of the uncurried map, the unique value of the relation. -/
def uncurryLeft (g : Z ⟶ obj ρ X Y) : (X ⊗ Z).left ⟶ Y.left :=
  uniqueValue (source g) (value g)

theorem mem_iff_eq (g : Z ⟶ obj ρ X Y) {V : C} (w : V ⟶ (X ⊗ Z).left) (y : V ⟶ Y.left) :
    Mem ρ X Y (w ≫ pullback.fst _ _) y (w ≫ pullback.snd _ _ ≫ point g ≫ snd _ _) ↔
      y = w ≫ uncurryLeft g := by
  constructor
  · intro h
    let t := (valueRel g).factorThru (lift w y) ((factors_valueRel g w y).mpr h)
    have ht₁ : t ≫ source g = w := by simp only [t, Subobject.factorThru_arrow_assoc, lift_fst]
    have ht₂ : t ≫ value g = y := by simp only [t, Subobject.factorThru_arrow_assoc, lift_snd]
    rw [← ht₁, ← ht₂, Category.assoc, uncurryLeft, uniqueValue_spec]
  · rintro rfl
    have hx : (w ≫ pullback.fst X.hom Z.hom) ≫ X.hom =
        (w ≫ pullback.snd X.hom Z.hom) ≫ Z.hom := by
      simp only [Category.assoc, pullback.condition]
    obtain ⟨V', d, hd, y', hy'⟩ := (isFun_point g).total (w ≫ pullback.snd _ _)
      (w ≫ pullback.fst _ _) (by simpa only [point_fst] using hx)
    have hy'' : Mem ρ X Y ((d ≫ w) ≫ pullback.fst _ _) y'
        ((d ≫ w) ≫ pullback.snd _ _ ≫ point g ≫ snd _ _) := by
      simpa only [Category.assoc] using hy'
    have hyv : y' = (d ≫ w) ≫ uncurryLeft g := by
      let t := (valueRel g).factorThru (lift (d ≫ w) y') ((factors_valueRel g _ y').mpr hy'')
      have ht₁ : t ≫ source g = d ≫ w := by
        simp only [t, Subobject.factorThru_arrow_assoc, lift_fst]
      have ht₂ : t ≫ value g = y' := by
        simp only [t, Subobject.factorThru_arrow_assoc, lift_snd]
      rw [← ht₁, ← ht₂, Category.assoc, uncurryLeft, uniqueValue_spec]
    rw [hyv] at hy''
    apply mem_reflect ρ X Y d
    simpa only [Category.assoc] using hy''

theorem uncurryLeft_over (g : Z ⟶ obj ρ X Y) :
    uncurryLeft g ≫ Y.hom = pullback.fst X.hom Z.hom ≫ X.hom := by
  have h := (isFun_point g).over (pullback.snd X.hom Z.hom) (pullback.fst X.hom Z.hom)
    (uncurryLeft g) (by
      have := (mem_iff_eq g (𝟙 _) (uncurryLeft g)).mpr (Category.id_comp _).symm
      simpa only [Category.id_comp] using this)
  rw [h.1, h.2]

variable (ρ) in
/-- Uncurrying: a map `Z → Y^X` over `S` as a map `X ×_S Z → Y` over `S`. -/
def uncurry (g : Z ⟶ obj ρ X Y) : X ⊗ Z ⟶ Y :=
  Over.homMk (uncurryLeft g) (uncurryLeft_over g)

@[simp] theorem uncurry_left (g : Z ⟶ obj ρ X Y) : (uncurry ρ g).left = uncurryLeft g := rfl

/-! ### The adjunction -/

theorem point_curry (f : X ⊗ Z ⟶ Y) : point (curry ρ f) = lift Z.hom (name ρ f) :=
  curry_left_arrow f

theorem family_name_eq (f : X ⊗ Z ⟶ Y) : family ρ (name ρ f) = graphRel f :=
  family_classify ρ _

theorem uncurry_curry (f : X ⊗ Z ⟶ Y) : uncurry ρ (curry ρ f) = f := by
  apply Over.OverMorphism.ext
  change uncurryLeft (curry ρ f) = f.left
  have h := (mem_iff_eq (curry ρ f) (𝟙 _) f.left).mp (by
    rw [point_curry, lift_snd, Category.id_comp, Category.id_comp, mem_name, factors_graphRel]
    exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩)
  rw [h, Category.id_comp]

theorem graphRel_uncurry (g : Z ⟶ obj ρ X Y) :
    graphRel (uncurry ρ g) = family ρ (point g ≫ snd _ _) := by
  apply eq_of_holds
  intro V t
  rw [← lift_comp_fst_snd t, ← lift_comp_fst_snd (t ≫ fst _ _)]
  set x := (t ≫ fst _ _) ≫ fst _ _
  set y := (t ≫ fst _ _) ≫ snd _ _
  set e := t ≫ snd _ _
  rw [← Family.universal_at]
  change _ ↔ Family.Holds (Family.changeParam _ _) (lift x y) e
  rw [Family.holds_changeParam, factors_graphRel]
  change (∃ w, _ ∧ _ ∧ w ≫ uncurryLeft g = y) ↔ Mem ρ X Y x y (e ≫ point g ≫ snd _ _)
  constructor
  · rintro ⟨w, h₁, h₃, h₂⟩
    have := (mem_iff_eq g w (w ≫ uncurryLeft g)).mpr rfl
    rwa [h₁, h₂, ← Category.assoc, h₃] at this
  · intro h
    have hx := ((isFun_point g).over e x y h).1
    refine ⟨pullback.lift x e hx, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
    refine ((mem_iff_eq g _ y).mp ?_).symm
    rwa [pullback.lift_fst, pullback.lift_snd_assoc]

theorem curry_uncurry (g : Z ⟶ obj ρ X Y) : curry ρ (uncurry ρ g) = g := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (funLocus ρ X Y).arrow).mp
  change point (curry ρ (uncurry ρ g)) = point g
  rw [point_curry]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, point_fst]
  · rw [lift_snd, name, graphRel_uncurry]
    exact (powerEquiv ρ _ _).symm_apply_apply _

variable (ρ X) in
/-- The currying bijection `(X ×_S Z → Y) ≃ (Z → Y^X)` over `S`. -/
def homEquiv (Z Y : Over S) : (X ⊗ Z ⟶ Y) ≃ (Z ⟶ obj ρ X Y) where
  toFun := curry ρ
  invFun := uncurry ρ
  left_inv := uncurry_curry
  right_inv := curry_uncurry

omit [MonoidalClosed C] in
theorem graphRel_whisker {Z' : Over S} (h : Z' ⟶ Z) (f : X ⊗ Z ⟶ Y) :
    graphRel (X ◁ h ≫ f) = pull ((X.left ⊗ Y.left) ◁ h.left) (graphRel f) := by
  apply eq_of_holds
  intro V t
  rw [← lift_comp_fst_snd t, ← lift_comp_fst_snd (t ≫ fst _ _), holds_pull, lift_whiskerLeft,
    factors_graphRel, factors_graphRel]
  set x := (t ≫ fst _ _) ≫ fst _ _
  set y := (t ≫ fst _ _) ≫ snd _ _
  set e := t ≫ snd _ _
  constructor
  · rintro ⟨w, h₁, h₃, h₂⟩
    refine ⟨w ≫ (X ◁ h).left, ?_, ?_, ?_⟩
    · rw [Category.assoc, Over.whiskerLeft_left_fst, h₁]
    · rw [Category.assoc, Over.whiskerLeft_left_snd, ← Category.assoc, h₃]
    · rw [Category.assoc, ← Over.comp_left, h₂]
  · rintro ⟨w', h₁, h₃, h₂⟩
    have hx : x ≫ X.hom = e ≫ Z'.hom := by
      rw [← Over.w h, ← Category.assoc, ← h₃, ← h₁, Category.assoc, Category.assoc,
        pullback.condition]
    have hw : pullback.lift x e hx ≫ (X ◁ h).left = w' := by
      apply pullback.hom_ext
      · rw [Category.assoc, Over.whiskerLeft_left_fst, pullback.lift_fst, h₁]
      · rw [Category.assoc, Over.whiskerLeft_left_snd, pullback.lift_snd_assoc, h₃]
    refine ⟨pullback.lift x e hx, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
    rw [Over.comp_left, ← Category.assoc, hw, h₂]

theorem curry_natural {Z' : Over S} (h : Z' ⟶ Z) (f : X ⊗ Z ⟶ Y) :
    curry ρ (X ◁ h ≫ f) = h ≫ curry ρ f := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (funLocus ρ X Y).arrow).mp
  rw [Over.comp_left, Category.assoc]
  change point (curry ρ (X ◁ h ≫ f)) = h.left ≫ point (curry ρ f)
  rw [point_curry, point_curry, comp_lift]
  congr 1
  · exact (Over.w h).symm
  · apply (powerEquiv ρ _ _).injective
    change family ρ (name ρ (X ◁ h ≫ f)) = family ρ (h.left ≫ name ρ f)
    rw [family_name_eq, family_substitute, family_name_eq, graphRel_whisker]

end Exp

/-- `X ×_S - ⊣ (-)^X` in `E/S`. -/
@[instance_reducible] def closed (X : Over S) : Closed X where
  rightAdj := Adjunction.rightAdjointOfEquiv (F := tensorLeft X)
    (fun Z Y => Exp.homEquiv ρ X Z Y) (fun _ _ _ h f => Exp.curry_natural h f)
  adj := Adjunction.adjunctionOfEquivRight _ _

variable (S) in
/-- **The slice `E/S` is cartesian closed.** -/
@[instance_reducible] def monoidalClosed : MonoidalClosed (Over S) where
  closed X := closed ρ X

end EffectiveDomainTheory.Slice
