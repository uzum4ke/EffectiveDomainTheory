import EffectiveDomainTheory.PartialFunctions.Guarded.InverseDiagrams
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Finite limits and constant diagrams (§34.6)

* **Constant diagrams** (`InverseDiagram.constant`). An object `p : P → X` gives the diagram `ΔP`
  over `X` with total object `N × P` and `(n, p)|ₘ = (m, p)`. It is functorial in `P`. A morphism
  `ΔP → A` is determined by a family of compatible elements. The diagram `ΔX` is terminal over `X`
  (`InverseDiagram.topIsTerminal`).
* **Fibre products** (`InverseDiagram.fibre`) have the fibre products of the totals with
  componentwise restriction. So inverse diagrams over `X` have finite limits, formed componentwise
  (`InverseDiagram.hasFiniteLimits`).
* **Products.** The elements of `A × B` are the pairs of elements with the same stage over the same
  base point (`InverseDiagram.pair`), restricted componentwise (`InverseDiagram.prod_res`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C]
variable {P Q S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Constant diagrams -/

section Constant

/-- Restriction in a constant diagram: `(n, p)|ₘ = (m, p)`. -/
def ConstantRes (P : C) ⦃T : C⦄ (a : T ⟶ 𝒩.N ⊗ P) (m : T ⟶ 𝒩.N) (b : T ⟶ 𝒩.N ⊗ P) : Prop :=
  𝒩.le.Factors (lift m (a ≫ fst _ _)) ∧ b = lift m (a ≫ snd _ _)

theorem isRestriction_constant (p : P ⟶ X) :
    IsRestriction (𝒩.N ⊗ P) (fst _ _) (snd _ _ ≫ p) (ConstantRes (𝒩 := 𝒩) P) where
  comp S T e a b m h := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc]
      exact 𝒩.le_precomp h.1 e
    · rw [h.2, comp_lift, Category.assoc]
  ex T a m h := ⟨_, h, rfl⟩
  unique T a b c m h h' := h.2.trans h'.2.symm
  le T a b m h := h.1
  stage T a b m h := by rw [h.2, lift_fst]
  base T a b m h := by rw [h.2, lift_snd_assoc, Category.assoc]
  refl T a := ⟨𝒩.le_refl _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  trans T a b c m k h h' := by
    obtain ⟨h₁, h₂⟩ := h'
    rw [h.2, lift_fst] at h₁
    exact ⟨𝒩.le_trans h₁ h.1, by rw [h₂, h.2, lift_snd]⟩

variable (𝒩) in
/-- **The constant diagram** `ΔP` on an object over `X`. -/
def constant (p : P ⟶ X) : InverseDiagram 𝒩 X := ofRelation (isRestriction_constant p)

variable (p : P ⟶ X) (q : Q ⟶ X)

theorem constant_res (a : T ⟶ (constant 𝒩 p).total) (m : T ⟶ 𝒩.N)
    (b : T ⟶ (constant 𝒩 p).total) :
    (constant 𝒩 p).Res a m b ↔ ConstantRes P a m b :=
  ofRelation_res (isRestriction_constant p) a m b

variable {p q}

/-- `Δ` on arrows over `X`. -/
def constantMap (f : P ⟶ Q) (hf : f ≫ q = p) : constant 𝒩 p ⟶ constant 𝒩 q where
  arrow := (𝒩.N ◁ f : 𝒩.N ⊗ P ⟶ 𝒩.N ⊗ Q)
  stage := whiskerLeft_fst _ _
  base := by
    change (𝒩.N ◁ f) ≫ snd _ _ ≫ q = snd _ _ ≫ p
    rw [whiskerLeft_snd_assoc, hf]
  natural T a b m h := by
    rw [constant_res] at h ⊢
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, whiskerLeft_fst]
      exact h.1
    · rw [h.2, lift_whiskerLeft, Category.assoc, Category.assoc, whiskerLeft_snd]

@[simp] theorem constantMap_arrow (f : P ⟶ Q) (hf : f ≫ q = p) :
    (constantMap (𝒩 := 𝒩) f hf).arrow = 𝒩.N ◁ f := rfl

variable (X 𝒩) in
/-- **Constant diagrams** are functorial in the object over `X`. -/
def constantFunctor : Over X ⥤ InverseDiagram 𝒩 X where
  obj P := constant 𝒩 P.hom
  map f := constantMap f.left (Over.w f)
  map_id _ := hom_ext (whiskerLeft_id _ _)
  map_comp _ _ := hom_ext (whiskerLeft_comp _ _ _)

/-- A morphism into a constant diagram is an arrow over `X` which does not change under
restriction. -/
def toConstant (A : InverseDiagram 𝒩 X) (k : A.total ⟶ P) (hk : k ≫ p = A.base)
    (h : ∀ ⦃T : C⦄ {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N}, A.Res a m b → b ≫ k = a ≫ k) :
    A ⟶ constant 𝒩 p where
  arrow := (lift A.stage k : A.total ⟶ 𝒩.N ⊗ P)
  stage := lift_fst _ _
  base := by
    change lift A.stage k ≫ snd _ _ ≫ p = _
    rw [lift_snd_assoc, hk]
  natural T a b m hr := by
    rw [constant_res]
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, lift_fst]
      exact hr.le
    · rw [comp_lift, hr.stage, Category.assoc, lift_snd, h hr]

@[simp] theorem toConstant_arrow (A : InverseDiagram 𝒩 X) (k : A.total ⟶ P) (hk h) :
    (toConstant (p := p) A k hk h).arrow = lift A.stage k := rfl

end Constant

variable (X 𝒩) in
/-- The terminal diagram over `X` is `ΔX`. -/
def top : InverseDiagram 𝒩 X := constant 𝒩 (𝟙 X)

/-- The morphism to the terminal diagram. -/
def toTop (A : InverseDiagram 𝒩 X) : A ⟶ top X 𝒩 :=
  toConstant A A.base (Category.comp_id _) fun _ _ _ _ h => h.base

theorem toTop_unique {A : InverseDiagram 𝒩 X} (f g : A ⟶ top X 𝒩) : f = g := by
  apply hom_ext
  have h : ∀ k : A ⟶ top X 𝒩, (k.arrow : A.total ⟶ 𝒩.N ⊗ X) = lift A.stage A.base := by
    intro k
    have h₁ : (k.arrow : A.total ⟶ 𝒩.N ⊗ X) ≫ fst _ _ = A.stage := k.stage
    have h₂ : (k.arrow : A.total ⟶ 𝒩.N ⊗ X) ≫ snd _ _ ≫ 𝟙 X = A.base := k.base
    rw [Category.comp_id] at h₂
    rw [← h₁, ← h₂, ← comp_lift, lift_fst_snd]
    exact (Category.comp_id _).symm
  exact (h f).trans (h g).symm

variable (X 𝒩) in
/-- **The diagram `ΔX` is terminal.** -/
def topIsTerminal : IsTerminal (top X 𝒩) :=
  IsTerminal.ofUniqueHom toTop fun _ _ => toTop_unique _ _

/-! ## Fibre products -/

section Fibre

variable {A B D E : InverseDiagram 𝒩 X} (f : A ⟶ E) (g : B ⟶ E)

/-- Restriction in a fibre product, componentwise. -/
def FibreRes ⦃T : C⦄ (w : T ⟶ pullback f.arrow g.arrow) (m : T ⟶ 𝒩.N)
    (w' : T ⟶ pullback f.arrow g.arrow) : Prop :=
  A.Res (w ≫ pullback.fst _ _) m (w' ≫ pullback.fst _ _) ∧
    B.Res (w ≫ pullback.snd _ _) m (w' ≫ pullback.snd _ _)

theorem fibre_stage :
    pullback.snd f.arrow g.arrow ≫ B.stage = pullback.fst f.arrow g.arrow ≫ A.stage := by
  rw [← g.stage, ← f.stage, pullback.condition_assoc]

theorem fibre_base :
    pullback.snd f.arrow g.arrow ≫ B.base = pullback.fst f.arrow g.arrow ≫ A.base := by
  rw [← g.base, ← f.base, pullback.condition_assoc]

theorem isRestriction_fibre : IsRestriction (pullback f.arrow g.arrow)
    (pullback.fst _ _ ≫ A.stage) (pullback.fst _ _ ≫ A.base) (FibreRes f g) where
  comp S T e a b m h := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc]
      exact h.1.comp e
    · rw [Category.assoc, Category.assoc]
      exact h.2.comp e
  ex T w m h := by
    obtain ⟨a, ha⟩ := exists_res (A := A) (a := w ≫ pullback.fst _ _) (m := m)
      (by rwa [Category.assoc])
    obtain ⟨b, hb⟩ := exists_res (A := B) (a := w ≫ pullback.snd _ _) (m := m)
      (by rwa [Category.assoc, fibre_stage])
    have e : a ≫ f.arrow = b ≫ g.arrow := by
      have h₁ := f.natural ha
      rw [Category.assoc, pullback.condition, ← Category.assoc] at h₁
      exact h₁.unique (g.natural hb)
    refine ⟨pullback.lift a b e, ?_, ?_⟩
    · rwa [pullback.lift_fst]
    · rwa [pullback.lift_snd]
  unique T a b c m h h' := pullback.hom_ext (h.1.unique h'.1) (h.2.unique h'.2)
  le T a b m h := by
    rw [← Category.assoc]
    exact h.1.le
  stage T a b m h := by
    rw [← Category.assoc]
    exact h.1.stage
  base T a b m h := by
    rw [← Category.assoc, ← Category.assoc]
    exact h.1.base
  refl T a := by
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc]
      exact Res.refl _
    · rw [← fibre_stage, ← Category.assoc]
      exact Res.refl _
  trans T a b c m k h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- **The fibre product of inverse diagrams**, formed componentwise. -/
def fibre : InverseDiagram 𝒩 X := ofRelation (isRestriction_fibre f g)

theorem fibre_res (w : T ⟶ (fibre f g).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (fibre f g).total) :
    (fibre f g).Res w m w' ↔ FibreRes f g w m w' :=
  ofRelation_res (isRestriction_fibre f g) w m w'

/-- The first projection. -/
def fibreFst : fibre f g ⟶ A where
  arrow := pullback.fst f.arrow g.arrow
  stage := rfl
  base := rfl
  natural _ a b m h := ((fibre_res f g a m b).mp h).1

/-- The second projection. -/
def fibreSnd : fibre f g ⟶ B where
  arrow := pullback.snd f.arrow g.arrow
  stage := fibre_stage f g
  base := fibre_base f g
  natural _ a b m h := ((fibre_res f g a m b).mp h).2

theorem fibre_condition : fibreFst f g ≫ f = fibreSnd f g ≫ g := hom_ext pullback.condition

variable {f g}

/-- The morphism into a fibre product with given components. -/
def fibreLift (h : D ⟶ A) (k : D ⟶ B) (w : h ≫ f = k ≫ g) : D ⟶ fibre f g where
  arrow := (pullback.lift h.arrow k.arrow (congrArg Hom.arrow w) :
    D.total ⟶ pullback f.arrow g.arrow)
  stage := (pullback.lift_fst_assoc _ _ _ _).trans h.stage
  base := (pullback.lift_fst_assoc _ _ _ _).trans h.base
  natural T a b m hr := by
    rw [fibre_res]
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]
      exact h.natural hr
    · rw [Category.assoc, Category.assoc, pullback.lift_snd]
      exact k.natural hr

theorem fibreLift_fst (h : D ⟶ A) (k : D ⟶ B) (w : h ≫ f = k ≫ g) :
    fibreLift h k w ≫ fibreFst f g = h := hom_ext (pullback.lift_fst _ _ _)

theorem fibreLift_snd (h : D ⟶ A) (k : D ⟶ B) (w : h ≫ f = k ≫ g) :
    fibreLift h k w ≫ fibreSnd f g = k := hom_ext (pullback.lift_snd _ _ _)

theorem fibre_hom_ext {h k : D ⟶ fibre f g} (h₁ : h ≫ fibreFst f g = k ≫ fibreFst f g)
    (h₂ : h ≫ fibreSnd f g = k ≫ fibreSnd f g) : h = k :=
  hom_ext (pullback.hom_ext (congrArg Hom.arrow h₁) (congrArg Hom.arrow h₂))

variable (f g) in
/-- The fibre product has the universal property of a pullback. -/
theorem isPullback_fibre : IsPullback (fibreFst f g) (fibreSnd f g) f g :=
  ⟨⟨fibre_condition f g⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => fibreLift s.fst s.snd s.condition)
    (fun _ => fibreLift_fst _ _ _) (fun _ => fibreLift_snd _ _ _)
    (fun s _ h₁ h₂ => fibre_hom_ext (h₁.trans (fibreLift_fst _ _ s.condition).symm)
      (h₂.trans (fibreLift_snd _ _ s.condition).symm))⟩⟩

end Fibre

/-- **Inverse diagrams over `X` have finite limits.** -/
instance hasFiniteLimits : HasFiniteLimits (InverseDiagram 𝒩 X) :=
  have : HasTerminal (InverseDiagram 𝒩 X) := (topIsTerminal X 𝒩).hasTerminal
  have : ∀ {A B E : InverseDiagram 𝒩 X} {f : A ⟶ E} {g : B ⟶ E}, HasLimit (cospan f g) :=
    (isPullback_fibre _ _).hasPullback
  have : HasPullbacks (InverseDiagram 𝒩 X) := hasPullbacks_of_hasLimit_cospan _
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-! ## Products -/

section Products

variable {A B D E : InverseDiagram 𝒩 X}

/-- The limit cone of two diagrams: the fibre product over the terminal diagram. -/
def prodCone (A B : InverseDiagram 𝒩 X) : LimitCone (pair A B) where
  cone := BinaryFan.mk (fibreFst (toTop A) (toTop B)) (fibreSnd (toTop A) (toTop B))
  isLimit := BinaryFan.isLimitMk
    (fun s => fibreLift s.fst s.snd (toTop_unique _ _))
    (fun _ => fibreLift_fst _ _ _) (fun _ => fibreLift_snd _ _ _)
    (fun _ _ h₁ h₂ => fibre_hom_ext (h₁.trans (fibreLift_fst _ _ _).symm)
      (h₂.trans (fibreLift_snd _ _ _).symm))

/-- **The cartesian structure of inverse diagrams over `X`.** -/
instance cartesian : CartesianMonoidalCategory (InverseDiagram 𝒩 X) :=
  .ofChosenFiniteProducts ⟨asEmptyCone (top X 𝒩), topIsTerminal X 𝒩⟩ prodCone

/-- The fibre product of totals which carries `A × B`. -/
theorem prod_isPullback (A B : InverseDiagram 𝒩 X) :
    IsPullback (fst A B).arrow (snd A B).arrow (toTop A).arrow (toTop B).arrow :=
  IsPullback.of_hasPullback (toTop A).arrow (toTop B).arrow

theorem prod_hom_ext {w w' : T ⟶ (A ⊗ B).total} (h₁ : w ≫ (fst A B).arrow = w' ≫ (fst A B).arrow)
    (h₂ : w ≫ (snd A B).arrow = w' ≫ (snd A B).arrow) : w = w' :=
  (prod_isPullback A B).hom_ext h₁ h₂

/-- **The elements of a product** are the pairs with the same stage over the same base point. -/
def pair (a : T ⟶ A.total) (b : T ⟶ B.total) (hs : a ≫ A.stage = b ≫ B.stage)
    (hb : a ≫ A.base = b ≫ B.base) : T ⟶ (A ⊗ B).total :=
  (prod_isPullback A B).lift a b (by
    change a ≫ lift A.stage A.base = b ≫ lift B.stage B.base
    rw [comp_lift, comp_lift, hs, hb])

@[simp, reassoc] theorem pair_fst (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    pair a b hs hb ≫ (fst A B).arrow = a := (prod_isPullback A B).lift_fst _ _ _

@[simp, reassoc] theorem pair_snd (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    pair a b hs hb ≫ (snd A B).arrow = b := (prod_isPullback A B).lift_snd _ _ _

theorem fst_stage (w : T ⟶ (A ⊗ B).total) :
    (w ≫ (fst A B).arrow) ≫ A.stage = w ≫ (A ⊗ B).stage := stage_comp (fst A B) w

theorem snd_stage (w : T ⟶ (A ⊗ B).total) :
    (w ≫ (snd A B).arrow) ≫ B.stage = w ≫ (A ⊗ B).stage := stage_comp (snd A B) w

theorem fst_base (w : T ⟶ (A ⊗ B).total) :
    (w ≫ (fst A B).arrow) ≫ A.base = w ≫ (A ⊗ B).base := base_comp (fst A B) w

theorem snd_base (w : T ⟶ (A ⊗ B).total) :
    (w ≫ (snd A B).arrow) ≫ B.base = w ≫ (A ⊗ B).base := base_comp (snd A B) w

@[simp] theorem pair_stage (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    pair a b hs hb ≫ (A ⊗ B).stage = a ≫ A.stage := by rw [← fst_stage, pair_fst]

@[simp] theorem pair_base (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    pair a b hs hb ≫ (A ⊗ B).base = a ≫ A.base := by rw [← fst_base, pair_fst]

theorem comp_pair (e : S ⟶ T) (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    e ≫ pair a b hs hb = pair (e ≫ a) (e ≫ b)
      (by rw [Category.assoc, hs, Category.assoc]) (by rw [Category.assoc, hb, Category.assoc]) :=
  prod_hom_ext (by rw [Category.assoc, pair_fst, pair_fst])
    (by rw [Category.assoc, pair_snd, pair_snd])

/-- **Restriction in a product is componentwise.** -/
theorem prod_res (w : T ⟶ (A ⊗ B).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (A ⊗ B).total) :
    (A ⊗ B).Res w m w' ↔ A.Res (w ≫ (fst A B).arrow) m (w' ≫ (fst A B).arrow) ∧
      B.Res (w ≫ (snd A B).arrow) m (w' ≫ (snd A B).arrow) :=
  fibre_res (toTop A) (toTop B) w m w'

theorem res_pair {a a' : T ⟶ A.total} {b b' : T ⟶ B.total} {m : T ⟶ 𝒩.N} (ha : A.Res a m a')
    (hb : B.Res b m b') (hs hb' hs' hb'') :
    (A ⊗ B).Res (pair a b hs hb') m (pair a' b' hs' hb'') := by
  rw [prod_res, pair_fst, pair_fst, pair_snd, pair_snd]
  exact ⟨ha, hb⟩

theorem comp_lift_arrow (f : D ⟶ A) (g : D ⟶ B) (d : T ⟶ D.total) :
    d ≫ (lift f g).arrow = pair (d ≫ f.arrow) (d ≫ g.arrow)
      (by rw [stage_comp, stage_comp]) (by rw [base_comp, base_comp]) := by
  apply prod_hom_ext
  · rw [pair_fst, Category.assoc, ← comp_arrow, lift_fst]
  · rw [pair_snd, Category.assoc, ← comp_arrow, lift_snd]

theorem pair_whiskerLeft (f : B ⟶ E) (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    pair a b hs hb ≫ (A ◁ f).arrow = pair a (b ≫ f.arrow)
      (by rw [stage_comp, hs]) (by rw [base_comp, hb]) := by
  apply prod_hom_ext
  · rw [pair_fst, Category.assoc, ← comp_arrow, whiskerLeft_fst, pair_fst]
  · rw [pair_snd, Category.assoc, ← comp_arrow, whiskerLeft_snd, comp_arrow, pair_snd_assoc]

theorem pair_whiskerRight (f : A ⟶ E) (a : T ⟶ A.total) (b : T ⟶ B.total) (hs hb) :
    pair a b hs hb ≫ (f ▷ B).arrow = pair (a ≫ f.arrow) b
      (by rw [stage_comp, hs]) (by rw [base_comp, hb]) := by
  apply prod_hom_ext
  · rw [pair_fst, Category.assoc, ← comp_arrow, whiskerRight_fst, comp_arrow, pair_fst_assoc]
  · rw [pair_snd, Category.assoc, ← comp_arrow, whiskerRight_snd, pair_snd]

end Products

end InverseDiagram

end EffectiveDomainTheory
