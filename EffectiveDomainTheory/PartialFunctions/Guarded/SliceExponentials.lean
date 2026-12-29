import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExponentials

/-!
# Exponentials in the slices of inverse diagrams (Theorem 34.19(i))

In the slice over a diagram `D`, the exponential of `g : B → D` by `f : A → D` uses, at an element
`d ∈ Dₙ`, the same compatible families of maps as in `InverseDiagram.expo`, between the fibres over
the restrictions `d|ₖ` (`k ≤ n`):

  `(Bᴬ)_d = {(uₖ : A_{d|ₖ} → B_{d|ₖ})_{k ≤ n} | uₖ commute with the restrictions}`.

An element over `d` is one partial map `u : A ⇀ B` in `E`, with domain `{a | f a = d|_{stage a}}`,
which lies over `D` and commutes with restriction. These are the elements of one object of `E`,
uniformly in `d`, because partial maps with truth-valued extent are classified
(`InverseDiagram.Slice.families`, `InverseDiagram.Slice.Family`). Dependent products and equalizers
in `E` construct these families uniformly.

* **The elements** of the exponential over `d` are the compatible families over `d`
  (`InverseDiagram.Slice.expo_existsUnique`); restriction restricts `d` and forgets the components
  above the new stage (`InverseDiagram.Slice.expo_res`);
* **evaluation** `(Bᴬ) ×_D A → B` uses `uₙ` (`InverseDiagram.Slice.ev`), and **currying**
  restricts the parameter to each earlier stage (`InverseDiagram.Slice.curry`); they are inverse
  (`InverseDiagram.Slice.curry_ev`, `InverseDiagram.Slice.eq_curry`);
* **local cartesian closure**: in every slice, `A ×_D −` is left adjoint to the exponential
  (`InverseDiagram.Slice.expAdj`, `InverseDiagram.Slice.locallyCartesianClosed`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

namespace Slice

/-! ## Compatible finite families over a point of `D` -/

section Families

variable (D A B : InverseDiagram 𝒩 X)

/-- The context `(d, u)` of a family over the point `d` of `D`. -/
abbrev SliceContext : C := D.total ⊗ PartialMaps ρ A B

/-- `{((a, b), (d, u)) | u(a) = b}`. -/
def valueLocus : Subobject ((A.total ⊗ B.total) ⊗ SliceContext ρ D A B) :=
  equalizerSubobject
    (FunctionValue.app (snd _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _))
    ((fst _ _ ≫ snd _ _) ≫ (omegaLift ρ B.total).defined)

/-- `{(a, (d, u)) | u(a) is defined}`. -/
def definedLocus : Subobject (A.total ⊗ SliceContext ρ D A B) :=
  pull (FunctionValue.app (snd _ _ ≫ snd _ _) (fst _ _))
    (Subobject.mk (omegaLift ρ B.total).defined)

variable {D A B} (f : A ⟶ D) (g : B ⟶ D)

/-- `{(a, (d, u)) | f a = d|_{stage a}}`. -/
def prefixLocus : Subobject (A.total ⊗ SliceContext ρ D A B) :=
  pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ f.arrow)) (resLocus D)

/-- `{((a, b), _) | g b = f a}`. -/
def overLocus : Subobject ((A.total ⊗ B.total) ⊗ SliceContext ρ D A B) :=
  equalizerSubobject ((fst _ _ ≫ snd _ _) ≫ g.arrow) ((fst _ _ ≫ fst _ _) ≫ f.arrow)

/-- **The compatible finite families** `(uₖ : A_{d|ₖ} → B_{d|ₖ})_{k ≤ n}` over the points `d` of
`D`, as a predicate on `(d, u)`. -/
def families : Subobject (SliceContext ρ D A B) :=
  (includesOn ρ A.total (definedLocus ρ D A B) (prefixLocus ρ f) ⊓
    includesOn ρ A.total (prefixLocus ρ f) (definedLocus ρ D A B)) ⊓
  (includesOn ρ (A.total ⊗ B.total) (valueLocus ρ D A B) (overLocus ρ f g) ⊓
    includesOn ρ ((A.total ⊗ B.total) ⊗ (A.total ⊗ B.total))
      (pull (lift (fst _ _ ≫ fst _ _) (snd _ _)) (valueLocus ρ D A B) ⊓
        (pull (lift (fst _ _ ≫ snd _ _) (snd _ _)) (valueLocus ρ D A B) ⊓
          pull (fst _ _ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) (resLocus A)))
      (pull (fst _ _ ≫ lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)) (resLocus B)))

/-- The conditions on a compatible family `(uₖ)_{k ≤ n}` over `d`, at generalized elements. -/
structure Family (d : T ⟶ D.total) (u : T ⟶ PartialMaps ρ A B) : Prop where
  /-- The family is defined exactly on the elements over the restrictions of `d`. -/
  defined_iff : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
    (∃ b, Applies ρ (e ≫ u) a b) ↔ D.Res (e ≫ d) (a ≫ A.stage) (a ≫ f.arrow)
  /-- It is a family of maps over `D`. -/
  over : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total), Applies ρ (e ≫ u) a b →
    b ≫ g.arrow = a ≫ f.arrow
  /-- The components commute with the restriction maps. -/
  natural : ∀ ⦃S : C⦄ (e : S ⟶ T) (a a' : S ⟶ A.total) (b b' : S ⟶ B.total),
    Applies ρ (e ≫ u) a b → Applies ρ (e ≫ u) a' b' → A.Res a (a' ≫ A.stage) a' →
      B.Res b (b' ≫ B.stage) b'

variable {f g}

theorem factors_valueLocus (a : T ⟶ A.total) (b : T ⟶ B.total) (d : T ⟶ D.total)
    (u : T ⟶ PartialMaps ρ A B) :
    (valueLocus ρ D A B).Factors (lift (lift a b) (lift d u)) ↔ Applies ρ u a b := by
  rw [valueLocus, equalizerSubobject_factors_iff, FunctionValue.comp_app, lift_snd_assoc, lift_snd,
    lift_fst_assoc, lift_fst, ← Category.assoc, lift_fst_assoc, lift_snd]
  rfl

theorem factors_prefixLocus (a : T ⟶ A.total) (d : T ⟶ D.total) (u : T ⟶ PartialMaps ρ A B) :
    (prefixLocus ρ f).Factors (lift a (lift d u)) ↔ D.Res d (a ≫ A.stage) (a ≫ f.arrow) := by
  rw [prefixLocus, holds_pull, comp_lift, lift_snd_assoc, lift_fst, lift_fst_assoc,
    factors_resLocus, stage_comp]

theorem factors_definedLocus (a : T ⟶ A.total) (d : T ⟶ D.total) (u : T ⟶ PartialMaps ρ A B) :
    (definedLocus ρ D A B).Factors (lift a (lift d u)) ↔ ∃ b, Applies ρ u a b := by
  rw [definedLocus, holds_pull, FunctionValue.comp_app, lift_snd_assoc, lift_snd, lift_fst,
    Subobject.mk_factors_iff]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩

theorem factors_overLocus (a : T ⟶ A.total) (b : T ⟶ B.total) (c : T ⟶ SliceContext ρ D A B) :
    (overLocus ρ f g).Factors (lift (lift a b) c) ↔ b ≫ g.arrow = a ≫ f.arrow := by
  rw [overLocus, equalizerSubobject_factors_iff]
  simp only [Category.assoc, lift_fst_assoc, lift_snd_assoc]

theorem factors_families (d : T ⟶ D.total) (u : T ⟶ PartialMaps ρ A B) :
    (families ρ f g).Factors (lift d u) ↔ Family ρ f g d u := by
  simp only [families, holds_inf, holds_includesOn, comp_lift]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨fun S e a => ⟨fun h => ?_, fun h => ?_⟩, fun S e a b h => ?_,
      fun S e a a' b b' h h' hr => ?_⟩
    · exact (factors_prefixLocus ρ a _ _).mp (h₁ e a ((factors_definedLocus ρ a _ _).mpr h))
    · exact (factors_definedLocus ρ a _ _).mp (h₂ e a ((factors_prefixLocus ρ a _ _).mpr h))
    · exact (factors_overLocus ρ a b _).mp (h₃ e (lift a b) ((factors_valueLocus ρ a b _ _).mpr h))
    · have k := h₄ e (lift (lift a b) (lift a' b'))
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
        factors_resLocus, factors_valueLocus] at k
      exact k ⟨h, h', hr⟩
  · intro h
    refine ⟨⟨fun S e a ha => ?_, fun S e a ha => ?_⟩, fun S e p hp => ?_, fun S e q hq => ?_⟩
    · exact (factors_prefixLocus ρ a _ _).mpr
        ((h.defined_iff e a).mp ((factors_definedLocus ρ a _ _).mp ha))
    · exact (factors_definedLocus ρ a _ _).mpr
        ((h.defined_iff e a).mpr ((factors_prefixLocus ρ a _ _).mp ha))
    · obtain ⟨a, b, rfl⟩ := exists_eq_lift p
      exact (factors_overLocus ρ a b _).mpr (h.over e a b ((factors_valueLocus ρ a b _ _).mp hp))
    · obtain ⟨p, p', rfl⟩ := exists_eq_lift q
      obtain ⟨a, b, rfl⟩ := exists_eq_lift p
      obtain ⟨a', b', rfl⟩ := exists_eq_lift p'
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
        factors_resLocus, factors_valueLocus] at hq ⊢
      exact h.natural e a a' b b' hq.1 hq.2.1 hq.2.2

variable (f) in
/-- **Comprehension over a point of `D`**: a natural functional relation between the elements of
`A` over the restrictions of `d` and those of `B` is the graph of a partial map. -/
theorem exists_applies (d : T ⟶ D.total)
    (F : ∀ ⦃S : C⦄, (S ⟶ T) → (S ⟶ A.total) → (S ⟶ B.total) → Prop)
    (hcomp : ∀ ⦃S S' : C⦄ (d' : S' ⟶ S) {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → F (d' ≫ e) (d' ≫ a) (d' ≫ b))
    (hex : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
      D.Res (e ≫ d) (a ≫ A.stage) (a ≫ f.arrow) → ∃ b, F e a b)
    (hunique : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b b' : S ⟶ B.total},
      F e a b → F e a b' → b = b')
    (hdom : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → D.Res (e ≫ d) (a ≫ A.stage) (a ≫ f.arrow)) :
    ∃ u : T ⟶ PartialMaps ρ A B, ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Applies ρ (e ≫ u) a b ↔ F e a b := by
  let P : Subobject (A.total ⊗ T) := pull (lift (snd _ _ ≫ d) (fst _ _ ≫ f.arrow)) (resLocus D)
  have hP : ∀ {S : C} (a : S ⟶ A.total) (e : S ⟶ T), P.Factors (lift a e) ↔
      D.Res (e ≫ d) (a ≫ A.stage) (a ≫ f.arrow) := by
    intro S a e
    simp only [P, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, factors_resLocus,
      stage_comp]
  have hg := (hP (P.arrow ≫ fst _ _) (P.arrow ≫ snd _ _)).mp (by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
    exact Subobject.factors_self P)
  obtain ⟨g, hg⟩ := hex _ _ hg
  refine ⟨FunctionValue.lam ((omegaLift ρ B.total).name P.arrow g (admissible_all _ _)),
    fun S e a b => ?_⟩
  rw [Applies, FunctionValue.app_lam,
    (omegaLift ρ B.total).value_iff ((omegaLift ρ B.total).name_pullback P.arrow g _)]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have k := hcomp w hg
    rwa [← Category.assoc, ← Category.assoc, hw, lift_fst, lift_snd] at k
  · intro h
    have hw := Subobject.factorThru_arrow P (lift a e) ((hP a e).mpr (hdom h))
    refine ⟨_, hw, hunique ?_ h⟩
    have k := hcomp (P.factorThru (lift a e) ((hP a e).mpr (hdom h))) hg
    rwa [← Category.assoc, ← Category.assoc, hw, lift_fst, lift_snd] at k

end Families

/-! ## The exponential over `D` -/

section Expo

variable {D A B : InverseDiagram 𝒩 X} (f : A ⟶ D) (g : B ⟶ D)

/-- The total object of the exponential over `D`. -/
abbrev expoTotal : C := (families ρ f g : C)

/-- The point `d` of `D` under a family. -/
def expoPoint : expoTotal ρ f g ⟶ D.total := (families ρ f g).arrow ≫ fst _ _

/-- The partial map of a family. -/
def expoMap : expoTotal ρ f g ⟶ PartialMaps ρ A B := (families ρ f g).arrow ≫ snd _ _

variable {f g}

theorem expo_family (w : T ⟶ expoTotal ρ f g) :
    Family ρ f g (w ≫ expoPoint ρ f g) (w ≫ expoMap ρ f g) := by
  rw [← factors_families]
  have e : lift (w ≫ expoPoint ρ f g) (w ≫ expoMap ρ f g) = w ≫ (families ρ f g).arrow := by
    simp only [expoPoint, expoMap, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [e]
  exact Subobject.factors_comp_arrow w

theorem expo_ext {w w' : T ⟶ expoTotal ρ f g} (h₁ : w ≫ expoPoint ρ f g = w' ≫ expoPoint ρ f g)
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Applies ρ (e ≫ w ≫ expoMap ρ f g) a b ↔ Applies ρ (e ≫ w' ≫ expoMap ρ f g) a b) :
    w = w' := by
  have h₄ := applies_ext ρ h₃
  apply (cancel_mono (families ρ f g).arrow).mp
  have e : ∀ w : T ⟶ expoTotal ρ f g, w ≫ (families ρ f g).arrow =
      lift (w ≫ expoPoint ρ f g) (w ≫ expoMap ρ f g) := by
    intro w
    simp only [expoPoint, expoMap, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [e, e, h₁, h₄]

theorem exists_expo {d : T ⟶ D.total} {u : T ⟶ PartialMaps ρ A B} (h : Family ρ f g d u) :
    ∃ w : T ⟶ expoTotal ρ f g, w ≫ expoPoint ρ f g = d ∧ w ≫ expoMap ρ f g = u := by
  have hw := Subobject.factorThru_arrow (families ρ f g) _ ((factors_families ρ d u).mpr h)
  refine ⟨(families ρ f g).factorThru _ ((factors_families ρ d u).mpr h), ?_, ?_⟩
  · rw [expoPoint, ← Category.assoc, hw, lift_fst]
  · rw [expoMap, ← Category.assoc, hw, lift_snd]

variable (f g) in
/-- Restriction restricts the point and forgets the components above the new stage. -/
def ExpoRes ⦃T : C⦄ (w : T ⟶ expoTotal ρ f g) (m : T ⟶ 𝒩.N) (w' : T ⟶ expoTotal ρ f g) :
    Prop :=
  D.Res (w ≫ expoPoint ρ f g) m (w' ≫ expoPoint ρ f g) ∧
    ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Applies ρ (e ≫ w' ≫ expoMap ρ f g) a b ↔
        𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ m)) ∧ Applies ρ (e ≫ w ≫ expoMap ρ f g) a b

variable (f g) in
theorem isRestriction_expo :
    IsRestriction (expoTotal ρ f g) (expoPoint ρ f g ≫ D.stage) (expoPoint ρ f g ≫ D.base)
      (ExpoRes ρ f g) where
  comp S T e w w' m h := by
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨?_, fun S' d a b => ?_⟩
    · rw [Category.assoc, Category.assoc]
      exact h₁.comp e
    · have k := h₂ (d ≫ e) a b
      simpa only [Category.assoc] using k
  ex T w m h := by
    have hw := expo_family ρ w
    rw [← Category.assoc] at h
    obtain ⟨d', hd'⟩ := exists_res h
    obtain ⟨u, hu⟩ := exists_applies ρ f (B := B) d'
      (fun S e a b => 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ m)) ∧
        Applies ρ (e ≫ w ≫ expoMap ρ f g) a b)
      (fun S S' d e a b hF => ⟨by
        rw [Category.assoc, Category.assoc]
        exact 𝒩.le_precomp hF.1 d, by
        rw [Category.assoc]
        exact hF.2.comp ρ d⟩)
      (fun S e a ha => by
        obtain ⟨b, hb⟩ := (hw.defined_iff e a).mpr ((hd'.comp e).trans ha)
        refine ⟨b, ?_, hb⟩
        have k := ha.le
        rwa [(hd'.comp e).stage] at k)
      (fun S e a b b' hF hF' => hF.2.unique ρ hF'.2)
      (fun S e a b hF => by
        exact (hd'.comp e).through hF.1 ((hw.defined_iff e a).mp ⟨b, hF.2⟩))
    have hdom : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
        (∃ b, Applies ρ (e ≫ u) a b) ↔ D.Res (e ≫ d') (a ≫ A.stage) (a ≫ f.arrow) := by
      intro S e a
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨hle, hb'⟩ := (hu e a b).mp hb
        exact (hd'.comp e).through hle ((hw.defined_iff e a).mp ⟨b, hb'⟩)
      · intro ha
        obtain ⟨b, hb⟩ := (hw.defined_iff e a).mpr ((hd'.comp e).trans ha)
        refine ⟨b, (hu e a b).mpr ⟨?_, hb⟩⟩
        have k := ha.le
        rwa [(hd'.comp e).stage] at k
    obtain ⟨w', h₁, h₂⟩ := exists_expo ρ (f := f) (g := g) (d := d') (u := u)
      ⟨hdom, fun S e a b hb => hw.over e a b ((hu e a b).mp hb).2,
        fun S e a a' b b' hb hb' hr =>
          hw.natural e a a' b b' ((hu e a b).mp hb).2 ((hu e a' b').mp hb').2 hr⟩
    exact ⟨w', by rw [h₁]; exact hd', fun S e a b => by rw [h₂]; exact hu e a b⟩
  unique T w b c m h h' := expo_ext ρ (h.1.unique h'.1)
    fun S e a b => (h.2 e a b).trans (h'.2 e a b).symm
  le T w w' m h := by
    rw [← Category.assoc]
    exact h.1.le
  stage T w w' m h := by
    rw [← Category.assoc]
    exact h.1.stage
  base T w w' m h := by
    rw [← Category.assoc, ← Category.assoc]
    exact h.1.base
  refl T w := by
    refine ⟨by rw [← Category.assoc]; exact Res.refl _, fun S e a b =>
      ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩⟩
    have hr := ((expo_family ρ w).defined_iff e a).mp ⟨b, h⟩
    have k := hr.le
    simp only [Category.assoc] at k ⊢
    exact k
  trans T w w' w'' m k h h' := by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₁', h₂'⟩ := h'
    have hle : 𝒩.le.Factors (lift k m) := by
      have := h₁'.le
      rwa [h₁.stage] at this
    refine ⟨h₁.trans h₁', fun S e a b => ?_⟩
    rw [h₂' e a b, h₂ e a b]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, 𝒩.le_trans h.1 (𝒩.le_precomp hle e), h.2⟩⟩

variable (f g) in
/-- **The exponential `Bᴬ` in the slice over `D`.** -/
def expo : InverseDiagram 𝒩 X := ofRelation (isRestriction_expo ρ f g)

variable (f g) in
/-- The exponential lies over `D`, at the points of its families. -/
def expoHom : expo ρ f g ⟶ D where
  arrow := expoPoint ρ f g
  stage := rfl
  base := rfl
  natural _ w w' m h := ((ofRelation_res (isRestriction_expo ρ f g) w m w').mp h).1

theorem expoHom_arrow : (expoHom ρ f g).arrow = expoPoint ρ f g := rfl

/-- `Val w a b` says that the family `w = (uₖ)_{k ≤ n}` has `uₖ(a) = b`, for `a` at stage `k`. -/
def Val (w : T ⟶ (expo ρ f g).total) (a : T ⟶ A.total) (b : T ⟶ B.total) : Prop :=
  Applies ρ (w ≫ expoMap ρ f g) a b

variable {w w' : T ⟶ (expo ρ f g).total} {a a' : T ⟶ A.total} {b b' : T ⟶ B.total}
variable {m : T ⟶ 𝒩.N}

theorem Val.comp (h : Val ρ w a b) (e : S ⟶ T) : Val ρ (e ≫ w) (e ≫ a) (e ≫ b) := by
  rw [Val, Category.assoc]
  exact Applies.comp ρ h e

theorem Val.unique (h : Val ρ w a b) (h' : Val ρ w a b') : b = b' := Applies.unique ρ h h'

theorem val_family (w : T ⟶ (expo ρ f g).total) :
    Family ρ f g (w ≫ (expoHom ρ f g).arrow) (w ≫ expoMap ρ f g) := expo_family ρ w

/-- A family over `d` has a component at every element over a restriction of `d`. -/
theorem exists_val (h : D.Res (w ≫ (expoHom ρ f g).arrow) (a ≫ A.stage) (a ≫ f.arrow)) :
    ∃ b, Val ρ w a b := by
  have k := ((val_family ρ w).defined_iff (𝟙 T) a).mpr (by rw [Category.id_comp]; exact h)
  rwa [Category.id_comp] at k

theorem Val.dom (h : Val ρ w a b) :
    D.Res (w ≫ (expoHom ρ f g).arrow) (a ≫ A.stage) (a ≫ f.arrow) := by
  have k := ((val_family ρ w).defined_iff (𝟙 T) a).mp ⟨b, by rw [Category.id_comp]; exact h⟩
  rwa [Category.id_comp] at k

theorem Val.over (h : Val ρ w a b) : b ≫ g.arrow = a ≫ f.arrow :=
  (val_family ρ w).over (𝟙 T) a b (by rw [Category.id_comp]; exact h)

theorem Val.stage (h : Val ρ w a b) : b ≫ B.stage = a ≫ A.stage := by
  rw [← stage_comp g, Val.over ρ h, stage_comp]

/-- The components commute with restriction: `uₖ(a|ₖ) = uⱼ(a)|ₖ`. -/
theorem Val.res (h : Val ρ w a b) (ha : A.Res a m a') :
    ∃ b', Val ρ w a' b' ∧ B.Res b m b' := by
  have hd := Val.dom ρ h
  obtain ⟨b', hb'⟩ := exists_val ρ (w := w) (a := a')
    (by rw [ha.stage]; exact hd.trans (f.natural ha))
  refine ⟨b', hb', ?_⟩
  have k := (val_family ρ w).natural (𝟙 T) a a' b b' (by rw [Category.id_comp]; exact h)
    (by rw [Category.id_comp]; exact hb') (by rw [ha.stage]; exact ha)
  rwa [Val.stage ρ hb', ha.stage] at k

theorem val_ext (h₁ : w ≫ (expoHom ρ f g).arrow = w' ≫ (expoHom ρ f g).arrow)
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Val ρ (e ≫ w) a b → Val ρ (e ≫ w') a b) : w = w' := by
  refine expo_ext ρ h₁ fun S e a b => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine ⟨h₃ e a b, fun h => ?_⟩
  have hd := Val.dom ρ (w := e ≫ w') h
  obtain ⟨b', hb'⟩ := exists_val ρ (w := e ≫ w) (a := a)
    (by rw [Category.assoc, h₁, ← Category.assoc]; exact hd)
  rw [Val.unique ρ (w := e ≫ w') h (h₃ e a b' hb')]
  exact hb'

/-- **The elements of `Bᴬ` over `d` are the compatible finite families** over the restrictions of
`d`, in every context. -/
theorem expo_existsUnique (d : T ⟶ D.total)
    (F : ∀ ⦃S : C⦄, (S ⟶ T) → (S ⟶ A.total) → (S ⟶ B.total) → Prop)
    (hcomp : ∀ ⦃S S' : C⦄ (d' : S' ⟶ S) {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → F (d' ≫ e) (d' ≫ a) (d' ≫ b))
    (hex : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
      D.Res (e ≫ d) (a ≫ A.stage) (a ≫ f.arrow) → ∃ b, F e a b)
    (hunique : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b b' : S ⟶ B.total},
      F e a b → F e a b' → b = b')
    (hdom : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → D.Res (e ≫ d) (a ≫ A.stage) (a ≫ f.arrow))
    (hover : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → b ≫ g.arrow = a ≫ f.arrow)
    (hnatural : ∀ ⦃S : C⦄ {e : S ⟶ T} {a a' : S ⟶ A.total} {b b' : S ⟶ B.total} {m : S ⟶ 𝒩.N},
      F e a b → A.Res a m a' → F e a' b' → B.Res b m b') :
    ∃! w : T ⟶ (expo ρ f g).total, w ≫ (expoHom ρ f g).arrow = d ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
        Val ρ (e ≫ w) a b ↔ F e a b := by
  obtain ⟨u, hu⟩ := exists_applies ρ f d F hcomp hex hunique hdom
  have hstage : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → b ≫ B.stage = a ≫ A.stage := fun S e a b h => by
    rw [← stage_comp g, hover h, stage_comp]
  obtain ⟨w, h₁, h₃⟩ := exists_expo ρ (f := f) (g := g) (d := d) (u := u)
    ⟨fun S e a => ⟨fun ⟨b, hb⟩ => hdom ((hu e a b).mp hb), fun ha => by
        obtain ⟨b, hb'⟩ := hex e a ha
        exact ⟨b, (hu e a b).mpr hb'⟩⟩,
      fun S e a b hb => hover ((hu e a b).mp hb),
      fun S e a a' b b' hb hb' hr => by
        rw [hstage ((hu e a' b').mp hb')]
        exact hnatural ((hu e a b).mp hb) hr ((hu e a' b').mp hb')⟩
  have hw : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Val ρ (e ≫ w) a b ↔ F e a b := by
    intro S e a b
    rw [Val, Category.assoc, h₃]
    exact hu e a b
  refine ⟨w, ⟨h₁, hw⟩, fun w' ⟨h₁', hw'⟩ => ?_⟩
  exact val_ext ρ (h₁'.trans h₁.symm) fun S e a b h => (hw e a b).mpr ((hw' e a b).mp h)

/-- **Restriction restricts the point and forgets the components above the new stage.** -/
theorem expo_res : (expo ρ f g).Res w m w' ↔
    D.Res (w ≫ (expoHom ρ f g).arrow) m (w' ≫ (expoHom ρ f g).arrow) ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total), Val ρ (e ≫ w') a b ↔
        𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ m)) ∧ Val ρ (e ≫ w) a b := by
  refine (ofRelation_res (isRestriction_expo ρ f g) w m w').trans ?_
  simp only [Val, Category.assoc]
  exact Iff.rfl

theorem val_of_res (h : (expo ρ f g).Res w m w') (hv : Val ρ w' a b) : Val ρ w a b := by
  have k := ((expo_res ρ).mp h).2 (𝟙 T) a b
  simp only [Category.id_comp] at k
  exact (k.mp hv).2

/-! ### Evaluation -/

variable (f g) in
theorem exists_ev : ∃ b : (fibre (expoHom ρ f g) f).total ⟶ B.total,
    Val ρ (pullback.fst (expoHom ρ f g).arrow f.arrow) (pullback.snd _ _) b := by
  refine exists_val ρ ?_
  rw [pullback.condition, ← stage_comp f]
  exact Res.refl _

variable (f g) in
/-- The arrow of evaluation, `((uₖ)_{k ≤ n}, a) ↦ uₙ(a)`. -/
def evArrow : (fibre (expoHom ρ f g) f).total ⟶ B.total := (exists_ev ρ f g).choose

theorem val_evArrow (p : T ⟶ (fibre (expoHom ρ f g) f).total) :
    Val ρ (p ≫ pullback.fst _ _) (p ≫ pullback.snd _ _) (p ≫ evArrow ρ f g) :=
  Val.comp ρ (exists_ev ρ f g).choose_spec p

variable (f g) in
/-- **Evaluation** `Bᴬ ×_D A → B`, which uses the component `uₙ` at stage `n`. -/
def ev : fibre (expoHom ρ f g) f ⟶ B where
  arrow := evArrow ρ f g
  stage := by
    have h : evArrow ρ f g ≫ B.stage = _ := Val.stage ρ (exists_ev ρ f g).choose_spec
    rw [h, fibre_stage]
    rfl
  base := by
    have h : evArrow ρ f g ≫ g.arrow = _ := Val.over ρ (exists_ev ρ f g).choose_spec
    rw [← base_comp g, h, base_comp, fibre_base]
    rfl
  natural T p p' m h := by
    obtain ⟨h₁, h₂⟩ := (fibre_res _ _ _ _ _).mp h
    obtain ⟨b', hb', hr⟩ := Val.res ρ (val_evArrow ρ p) h₂
    rwa [hb'.unique ρ (val_of_res ρ h₁ (val_evArrow ρ p'))] at hr

theorem ev_arrow : (ev ρ f g).arrow = evArrow ρ f g := rfl

variable (f g) in
/-- Evaluation lies over `D`. -/
theorem ev_over : ev ρ f g ≫ g = fibreSnd (expoHom ρ f g) f ≫ f :=
  hom_ext (Val.over ρ (exists_ev ρ f g).choose_spec)

end Expo

/-! ### Currying -/

section Curry

variable {D A B Z : InverseDiagram 𝒩 X} {f : A ⟶ D} {g : B ⟶ D} {h : Z ⟶ D}
variable (k : fibre h f ⟶ B)

/-- `uₖ(a) = k(z|ₖ, a)`, for `a` at stage `k` over the restriction of the point of `z`. -/
def CurryRel (z : T ⟶ Z.total) ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total) :
    Prop :=
  ∃ (z' : S ⟶ Z.total) (hz : z' ≫ h.arrow = a ≫ f.arrow),
    Z.Res (e ≫ z) (a ≫ A.stage) z' ∧ b = pullback.lift z' a hz ≫ k.arrow

variable (hk : k ≫ g = fibreSnd h f ≫ f)

include hk in
theorem exists_curry : ∃! w : Z.total ⟶ (expo ρ f g).total, w ≫ (expoHom ρ f g).arrow = h.arrow ∧
      ∀ ⦃S : C⦄ (e : S ⟶ Z.total) (a : S ⟶ A.total) (b : S ⟶ B.total),
        Val ρ (e ≫ w) a b ↔ CurryRel k (𝟙 Z.total) e a b := by
  refine expo_existsUnique ρ h.arrow (CurryRel k (𝟙 Z.total)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro S S' d e a b ⟨z', hz, hr, rfl⟩
    refine ⟨d ≫ z', by rw [Category.assoc, hz, Category.assoc], ?_, ?_⟩
    · rw [Category.assoc, Category.assoc]
      exact hr.comp d
    · rw [← Category.assoc]
      congr 1
      exact pullback.hom_ext (by simp) (by simp)
  · intro S e a ha
    obtain ⟨z', hz'⟩ := exists_res (A := Z) (a := e ≫ 𝟙 Z.total) (m := a ≫ A.stage)
      (by
        have k := ha.le
        rw [stage_comp] at k
        rwa [Category.comp_id])
    have hz : z' ≫ h.arrow = a ≫ f.arrow := (h.natural hz').unique (by
      rw [Category.assoc, Category.id_comp]
      exact ha)
    exact ⟨_, z', hz, hz', rfl⟩
  · rintro S e a b b' ⟨z₁, hz₁, hr₁, rfl⟩ ⟨z₂, hz₂, hr₂, rfl⟩
    obtain rfl := hr₁.unique hr₂
    rfl
  · rintro S e a b ⟨z', hz, hr, rfl⟩
    have k := h.natural hr
    rwa [hz, Category.assoc, Category.id_comp] at k
  · rintro S e a b ⟨z', hz, hr, rfl⟩
    rw [Category.assoc, ← comp_arrow, hk, comp_arrow, ← Category.assoc]
    change (pullback.lift z' a hz ≫ pullback.snd h.arrow f.arrow) ≫ f.arrow = _
    rw [pullback.lift_snd]
  · rintro S e a a' b b' m ⟨z₁, hz₁, hr₁, rfl⟩ ha ⟨z₂, hz₂, hr₂, rfl⟩
    refine k.natural ((fibre_res _ _ _ _ _).mpr ⟨?_, ?_⟩)
    · change Z.Res (pullback.lift z₁ a hz₁ ≫ pullback.fst _ _) m
        (pullback.lift z₂ a' hz₂ ≫ pullback.fst _ _)
      rw [pullback.lift_fst, pullback.lift_fst]
      rw [ha.stage] at hr₂
      exact hr₁.through ha.le hr₂
    · change A.Res (pullback.lift z₁ a hz₁ ≫ pullback.snd _ _) m
        (pullback.lift z₂ a' hz₂ ≫ pullback.snd _ _)
      rw [pullback.lift_snd, pullback.lift_snd]
      exact ha

/-- The arrow of currying. -/
def curryArrow : Z.total ⟶ (expo ρ f g).total := (exists_curry ρ k hk).choose

theorem curryArrow_point : curryArrow ρ k hk ≫ (expoHom ρ f g).arrow = h.arrow :=
  (exists_curry ρ k hk).choose_spec.1.1

theorem val_curryArrow (z : T ⟶ Z.total) (a : T ⟶ A.total) (b : T ⟶ B.total) :
    Val ρ (z ≫ curryArrow ρ k hk) a b ↔ CurryRel k z (𝟙 T) a b := by
  refine ((exists_curry ρ k hk).choose_spec.1.2 z a b).trans ?_
  simp only [CurryRel, Category.comp_id, Category.id_comp]

/-- **Currying** sends `z ∈ Zₙ` to the family `a ↦ k(z|ₖ, a)`, for `a` over a restriction of the
point of `z`. -/
def curry : Z ⟶ expo ρ f g where
  arrow := curryArrow ρ k hk
  stage := by
    rw [← stage_comp (expoHom ρ f g), curryArrow_point, h.stage]
  base := by
    rw [← base_comp (expoHom ρ f g), curryArrow_point, h.base]
  natural T z z' m hr := by
    have hp := curryArrow_point ρ k hk
    rw [expo_res]
    refine ⟨by rw [Category.assoc, hp, Category.assoc, hp]; exact h.natural hr,
      fun S e a b => ?_⟩
    rw [← Category.assoc, ← Category.assoc, val_curryArrow, val_curryArrow]
    constructor
    · rintro ⟨z₁, hz₁, hr₁, rfl⟩
      rw [Category.id_comp] at hr₁
      have hle := hr₁.le
      rw [Category.assoc, hr.stage] at hle
      refine ⟨hle, z₁, hz₁, ?_, rfl⟩
      rw [Category.id_comp]
      exact (hr.comp e).trans hr₁
    · rintro ⟨hle, z₁, hz₁, hr₁, rfl⟩
      rw [Category.id_comp] at hr₁
      refine ⟨z₁, hz₁, ?_, rfl⟩
      rw [Category.id_comp]
      exact (hr.comp e).through hle hr₁

theorem curry_arrow : (curry ρ k hk).arrow = curryArrow ρ k hk := rfl

/-- Currying lies over `D`. -/
theorem curry_over : curry ρ k hk ≫ expoHom ρ f g = h :=
  hom_ext (curryArrow_point ρ k hk)

/-- The components of the curried family: `uₖ(a) = k(z|ₖ, a)`. -/
theorem val_curry {z z' : T ⟶ Z.total} {a : T ⟶ A.total} (hr : Z.Res z (a ≫ A.stage) z')
    (hz : z' ≫ h.arrow = a ≫ f.arrow) :
    Val ρ (z ≫ (curry ρ k hk).arrow) a (pullback.lift z' a hz ≫ k.arrow) :=
  (val_curryArrow ρ k hk z a _).mpr ⟨z', hz, by rwa [Category.id_comp], rfl⟩

/-- The map `Z ×_D A → Bᴬ ×_D A` induced by a map `Z → Bᴬ` over `D`. -/
def fibreMap {Z' : InverseDiagram 𝒩 X} {h' : Z' ⟶ D} (φ : Z ⟶ Z') (hφ : φ ≫ h' = h) :
    fibre h f ⟶ fibre h' f :=
  fibreLift (fibreFst h f ≫ φ) (fibreSnd h f) (by
    rw [Category.assoc, hφ, fibre_condition])

@[reassoc (attr := simp)]
theorem fibreMap_fst {Z' : InverseDiagram 𝒩 X} {h' : Z' ⟶ D} (φ : Z ⟶ Z') (hφ : φ ≫ h' = h) :
    (fibreMap (f := f) φ hφ).arrow ≫ pullback.fst h'.arrow f.arrow =
      pullback.fst h.arrow f.arrow ≫ φ.arrow :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibreMap_snd {Z' : InverseDiagram 𝒩 X} {h' : Z' ⟶ D} (φ : Z ⟶ Z') (hφ : φ ≫ h' = h) :
    (fibreMap (f := f) φ hφ).arrow ≫ pullback.snd h'.arrow f.arrow = pullback.snd h.arrow f.arrow :=
  pullback.lift_snd _ _ _

/-- **The `β`-equation.** -/
theorem curry_ev : fibreMap (curry ρ k hk) (curry_over ρ k hk) ≫ ev ρ f g = k := by
  apply hom_ext
  rw [comp_arrow, ev_arrow]
  have e := val_evArrow ρ (f := f) (g := g) (fibreMap (curry ρ k hk) (curry_over ρ k hk)).arrow
  rw [fibreMap_fst, fibreMap_snd] at e
  have hr : Z.Res (pullback.fst h.arrow f.arrow) (pullback.snd h.arrow f.arrow ≫ A.stage)
      (pullback.fst h.arrow f.arrow) := by
    rw [← stage_comp f, ← pullback.condition, stage_comp]
    exact Res.refl _
  rw [e.unique ρ (val_curry ρ k hk hr pullback.condition)]
  conv_rhs => rw [← Category.id_comp k.arrow]
  congr 1
  exact pullback.lift_fst_snd h.arrow f.arrow

variable {k hk} in
/-- **The `η`-equation**: currying is the only solution of the `β`-equation. -/
theorem eq_curry {φ : Z ⟶ expo ρ f g} (hφ : φ ≫ expoHom ρ f g = h)
    (hk' : fibreMap φ hφ ≫ ev ρ f g = k) : φ = curry ρ k hk := by
  apply hom_ext
  refine val_ext ρ (by rw [← comp_arrow, ← comp_arrow, hφ, curry_over]) fun S z a b hv => ?_
  have hd := Val.dom ρ hv
  rw [Category.assoc, ← comp_arrow, hφ] at hd
  obtain ⟨z', hz'⟩ := exists_res (A := Z) (a := z) (m := a ≫ A.stage) (by
    have k := hd.le
    rwa [stage_comp] at k)
  have hz : z' ≫ h.arrow = a ≫ f.arrow := (h.natural hz').unique hd
  have hφz : (z' ≫ φ.arrow) ≫ (expoHom ρ f g).arrow = a ≫ f.arrow := by
    rw [Category.assoc, ← comp_arrow, hφ, hz]
  have h₀ := val_evArrow ρ (f := f) (g := g) (pullback.lift (z' ≫ φ.arrow) a hφz)
  rw [pullback.lift_fst, pullback.lift_snd] at h₀
  have h₁ := val_of_res ρ (φ.natural hz') h₀
  rw [hv.unique ρ h₁]
  have e : pullback.lift (z' ≫ φ.arrow) a hφz ≫ evArrow ρ f g =
      pullback.lift z' a hz ≫ k.arrow := by
    rw [← hk', comp_arrow, ← Category.assoc, ev_arrow]
    congr 1
    exact pullback.hom_ext (by simp) (by simp)
  rw [e]
  exact val_curry ρ k hk hz' hz

theorem fibreMap_comp {Z' Z'' : InverseDiagram 𝒩 X} {h' : Z' ⟶ D} {h'' : Z'' ⟶ D} (ψ : Z' ⟶ Z)
    (φ : Z ⟶ Z'') (hψ : ψ ≫ h = h') (hφ : φ ≫ h'' = h) :
    fibreMap (f := f) (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ]) =
      fibreMap ψ hψ ≫ fibreMap φ hφ := by
  apply hom_ext
  apply pullback.hom_ext <;> simp

/-- Currying is natural in `Z`. -/
theorem comp_curry {Z' : InverseDiagram 𝒩 X} {h' : Z' ⟶ D} (ψ : Z' ⟶ Z) (hψ : ψ ≫ h = h') :
    ψ ≫ curry ρ k hk = curry ρ (fibreMap ψ hψ ≫ k) (by
      rw [Category.assoc, hk, ← Category.assoc]
      congr 1
      exact fibreLift_snd _ _ _) := by
  refine eq_curry ρ (by rw [Category.assoc, curry_over, hψ]) ?_
  rw [fibreMap_comp ψ (curry ρ k hk) hψ (curry_over ρ k hk), Category.assoc, curry_ev]

end Curry

/-! ## Local cartesian closure -/

section Adjunction

variable {D : InverseDiagram 𝒩 X} (A : Over D)

/-- `A ×_D Z` is the fibre product of diagrams, as an object over `D`. -/
def prodIso (Z : Over D) :
    (Over.pullback A.hom ⋙ Over.map A.hom).obj Z ≅ Over.mk (fibreSnd Z.hom A.hom ≫ A.hom) :=
  Over.isoMk ((isPullback_fibre Z.hom A.hom).isoPullback.symm) (by simp)

theorem prodIso_inv_left (Z : Over D) :
    (prodIso A Z).inv.left = (isPullback_fibre Z.hom A.hom).isoPullback.hom := rfl

theorem prodIso_hom_left (Z : Over D) :
    (prodIso A Z).hom.left = (isPullback_fibre Z.hom A.hom).isoPullback.inv := rfl

/-- The exponential `Bᴬ` in the slice over `D`, as an object over `D`. -/
abbrev expoOver (B : Over D) : Over D := Over.mk (expoHom ρ A.hom B.hom)

theorem prodIso_inv_w {Z B : Over D} (φ : (Over.pullback A.hom ⋙ Over.map A.hom).obj Z ⟶ B) :
    ((prodIso A Z).inv.left ≫ φ.left) ≫ B.hom = fibreSnd Z.hom A.hom ≫ A.hom := by
  rw [Category.assoc, Over.w φ, Over.w (prodIso A Z).inv]
  rfl

theorem fibreMap_ev_w {Z B : Over D} (ψ : Z ⟶ expoOver ρ A B) :
    (fibreMap (f := A.hom) ψ.left (Over.w ψ) ≫ ev ρ A.hom B.hom) ≫ B.hom =
      (Over.mk (fibreSnd Z.hom A.hom ≫ A.hom)).hom := by
  rw [Category.assoc, ev_over, ← Category.assoc]
  congr 1
  exact fibreLift_snd _ _ _

/-- **Maps `A ×_D Z → B` over `D` are maps `Z → Bᴬ` over `D`**, by currying. -/
def homEquiv (Z B : Over D) :
    ((Over.pullback A.hom ⋙ Over.map A.hom).obj Z ⟶ B) ≃ (Z ⟶ expoOver ρ A B) where
  toFun φ := Over.homMk (curry ρ _ (prodIso_inv_w A φ)) (curry_over ρ _ _)
  invFun ψ := (prodIso A Z).hom ≫
    Over.homMk (fibreMap ψ.left (Over.w ψ) ≫ ev ρ A.hom B.hom) (fibreMap_ev_w ρ A ψ)
  left_inv φ := by
    apply Over.OverMorphism.ext
    change (prodIso A Z).hom.left ≫ (fibreMap (curry ρ _ (prodIso_inv_w A φ))
      (curry_over ρ _ _) ≫ ev ρ A.hom B.hom) = φ.left
    rw [curry_ev, ← Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left,
      Category.id_comp]
  right_inv ψ := by
    apply Over.OverMorphism.ext
    dsimp only [Over.homMk_left]
    refine (eq_curry ρ (Over.w ψ) ?_).symm
    dsimp only [Over.comp_left, Over.homMk_left]
    rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
    rfl

theorem homEquiv_naturality {Z' Z B : Over D} (χ : Z' ⟶ Z)
    (φ : (Over.pullback A.hom ⋙ Over.map A.hom).obj Z ⟶ B) :
    homEquiv ρ A Z' B ((Over.pullback A.hom ⋙ Over.map A.hom).map χ ≫ φ) =
      χ ≫ homEquiv ρ A Z B φ := by
  apply Over.OverMorphism.ext
  change curry ρ _ _ = χ.left ≫ curry ρ _ _
  rw [comp_curry ρ _ _ χ.left (Over.w χ)]
  have e : (prodIso A Z').inv.left ≫ ((Over.pullback A.hom ⋙ Over.map A.hom).map χ ≫ φ).left =
      fibreMap (f := A.hom) χ.left (Over.w χ) ≫ (prodIso A Z).inv.left ≫ φ.left := by
    rw [Over.comp_left, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [prodIso_inv_left, prodIso_inv_left]
    apply pullback.hom_ext
    · simp [fibreMap, fibreLift_fst]
    · simp [fibreMap, fibreLift_snd]
  congr 1

/-- The exponential functor `B ↦ Bᴬ` on the slice over `D`. -/
def expoFunctor : Over D ⥤ Over D :=
  Adjunction.rightAdjointOfEquiv (homEquiv ρ A) fun _ _ _ χ φ => homEquiv_naturality ρ A χ φ

/-- **Exponentials in the slice over `D`**: `A ×_D − ⊣ (−)ᴬ`. -/
def expAdj : Over.pullback A.hom ⋙ Over.map A.hom ⊣ expoFunctor ρ A :=
  Adjunction.adjunctionOfEquivRight _ _

theorem expoFunctor_obj (B : Over D) : (expoFunctor ρ A).obj B = expoOver ρ A B := rfl

variable (X 𝒩) in
include ρ in
/-- **Inverse diagrams are locally cartesian closed**: in every slice, `A ×_D −` has a right
adjoint. -/
theorem locallyCartesianClosed (D : InverseDiagram 𝒩 X) (A : Over D) :
    (Over.pullback A.hom ⋙ Over.map A.hom).IsLeftAdjoint :=
  ⟨_, ⟨expAdj ρ A⟩⟩

end Adjunction

end Slice

end InverseDiagram

end EffectiveDomainTheory
