import EffectiveDomainTheory.PartialFunctions.Recursion.TraceHistories
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Internal inverse diagrams on the numerals (§34.6)

The order `m ≤ n ⇔ ∃d. d + m = n` on numerals (`NumeralObject.le`) has zero as least element, and
`m + 1 ≤ n` holds exactly when `n = k + 1` with `m ≤ k` (`NumeralObject.exists_pred_of_succ_le`).

* **Inverse diagrams** (`InverseDiagram`). An internal inverse diagram over `X` is one object `A`
  over `N × X`, with one restriction arrow `{(a, m) | m ≤ stage a} → A` over `X`, satisfying the
  identity and the composition equations. No external sequence of objects occurs. We write
  `A.Res a m b` for `b = a|ₘ`, at generalized elements. For `X = 1` this is the category `Seq(E)` of
  the manuscript. For general `X` it is its slice over the constant diagram `ΔX`, as is proved in
  `InverseSlices`.
* **Construction from a natural relation** (`InverseDiagram.ofRelation`). A restriction arrow is
  given by a functional relation between generalized elements which is stable under substitution.
* **The stages.** The forgetful functor to objects over `N × X` (`InverseDiagram.forget`) has a left
  adjoint (`InverseDiagram.freeAdj`), the diagram `{(d, m) | m ≤ stage d}`. Hence limits of inverse
  diagrams are formed componentwise (`InverseDiagram.preservesLimits_forget`,
  `InverseDiagram.preservesLimits_stageAt`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {A B D S T U X Γ Δ : C}

/-! ## The order on numerals -/

namespace NumeralObject

variable (𝒩 : NumeralObject C)

theorem add_assoc (a b c : T ⟶ 𝒩.N) :
    lift (lift a b ≫ 𝒩.add) c ≫ 𝒩.add = lift a (lift b c ≫ 𝒩.add) ≫ 𝒩.add := by
  let f : 𝒩.N ⊗ (𝒩.N ⊗ 𝒩.N) ⟶ 𝒩.N :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add) (snd _ _ ≫ snd _ _) ≫ 𝒩.add
  let g : 𝒩.N ⊗ (𝒩.N ⊗ 𝒩.N) ⟶ 𝒩.N := lift (fst _ _) (snd _ _ ≫ 𝒩.add) ≫ 𝒩.add
  have hf : ∀ {T : C} (a b c : T ⟶ 𝒩.N),
      lift a (lift b c) ≫ f = lift (lift a b ≫ 𝒩.add) c ≫ 𝒩.add := by
    intro T a b c
    simp only [f, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd]
  have hg : ∀ {T : C} (a b c : T ⟶ 𝒩.N),
      lift a (lift b c) ≫ g = lift a (lift b c ≫ 𝒩.add) ≫ 𝒩.add := by
    intro T a b c
    simp only [g, comp_lift_assoc, lift_fst, lift_snd_assoc]
  have k := 𝒩.induction_eq (f := f) (g := g)
    (fun T γ => by
      obtain ⟨b, c, rfl⟩ := exists_eq_lift γ
      rw [hf, hg, zero_add, zero_add])
    (fun T n γ ih => by
      obtain ⟨b, c, rfl⟩ := exists_eq_lift γ
      rw [hf, hg] at ih ⊢
      rw [succ_add, succ_add, succ_add, ih]) a (lift b c)
  rwa [hf, hg] at k

/-- The order `i ≤ k`, which is `i < k + 1`. -/
def le : Subobject (𝒩.N ⊗ 𝒩.N) := pull (𝒩.N ◁ 𝒩.succ) 𝒩.lt

theorem factors_le_iff_lt (i k : T ⟶ 𝒩.N) :
    𝒩.le.Factors (lift i k) ↔ 𝒩.lt.Factors (lift i (k ≫ 𝒩.succ)) := by
  rw [le, holds_pull, lift_whiskerLeft]

/-- `i ≤ k ⇔ ∃d. d + i = k`. -/
theorem factors_le (i k : T ⟶ 𝒩.N) : 𝒩.le.Factors (lift i k) ↔
    Locally T (fun S e => ∃ d : S ⟶ 𝒩.N, lift d (e ≫ i) ≫ 𝒩.add = e ≫ k) := by
  rw [factors_le_iff_lt, factors_lt]
  have h : ∀ {S : C} (e : S ⟶ T) (d : S ⟶ 𝒩.N),
      lift d (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add = e ≫ k ≫ 𝒩.succ ↔
        lift d (e ≫ i) ≫ 𝒩.add = e ≫ k := by
    intro S e d
    rw [← Category.assoc e i, add_succ, ← Category.assoc e k, cancel_mono]
  simp only [h]

theorem le_precomp {i k : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i k)) (e : S ⟶ T) :
    𝒩.le.Factors (lift (e ≫ i) (e ≫ k)) := by
  rw [← comp_lift]
  exact holds_precomp h e

theorem le_refl (k : T ⟶ 𝒩.N) : 𝒩.le.Factors (lift k k) :=
  (𝒩.factors_le_iff_lt k k).mpr (𝒩.lt_succ_self k)

theorem zero_le (k : T ⟶ 𝒩.N) : 𝒩.le.Factors (lift (𝒩.zeroAt T) k) :=
  (𝒩.factors_le_iff_lt _ k).mpr (𝒩.zero_lt_succ k)

theorem le_trans {i j k : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i j))
    (h' : 𝒩.le.Factors (lift j k)) : 𝒩.le.Factors (lift i k) := by
  rw [factors_le]
  refine ((𝒩.factors_le _ _).mp h).bind fun S e ⟨d, hd⟩ =>
    ((𝒩.factors_le _ _).mp (𝒩.le_precomp h' e)).map fun U a ⟨d', hd'⟩ =>
      ⟨lift d' (a ≫ d) ≫ 𝒩.add, ?_⟩
  have k₁ : lift (a ≫ d) ((a ≫ e) ≫ i) ≫ 𝒩.add = a ≫ e ≫ j := by
    rw [Category.assoc, ← comp_lift, Category.assoc, hd]
  rw [add_assoc, k₁, hd', Category.assoc]

theorem succ_le_succ_iff (i k : T ⟶ 𝒩.N) :
    𝒩.le.Factors (lift (i ≫ 𝒩.succ) (k ≫ 𝒩.succ)) ↔ 𝒩.le.Factors (lift i k) := by
  rw [factors_le, factors_le]
  have h : ∀ {S : C} (e : S ⟶ T) (d : S ⟶ 𝒩.N),
      lift d (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add = e ≫ k ≫ 𝒩.succ ↔
        lift d (e ≫ i) ≫ 𝒩.add = e ≫ k := by
    intro S e d
    rw [← Category.assoc e i, add_succ, ← Category.assoc e k, cancel_mono]
  simp only [h]

theorem le_succ {i k : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i k)) :
    𝒩.le.Factors (lift i (k ≫ 𝒩.succ)) :=
  (𝒩.factors_le_iff_lt _ _).mpr (𝒩.lt_succ_of_lt ((𝒩.factors_le_iff_lt _ _).mp h))

/-- A numeral above a successor is a successor. -/
theorem exists_pred_of_succ_le {i n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift (i ≫ 𝒩.succ) n)) :
    ∃ k : T ⟶ 𝒩.N, n = k ≫ 𝒩.succ ∧ 𝒩.le.Factors (lift i k) := by
  have hn : (Subobject.mk 𝒩.succ).Factors n := (locally_holds_iff _ _).mp
    (((𝒩.factors_le _ _).mp h).map fun S e ⟨d, hd⟩ => (Subobject.mk_factors_iff _ _).mpr
      ⟨lift d (e ≫ i) ≫ 𝒩.add, by rw [← hd, ← Category.assoc, add_succ]; rfl⟩)
  obtain ⟨k, rfl⟩ := (Subobject.mk_factors_iff _ _).mp hn
  exact ⟨k, rfl, (𝒩.succ_le_succ_iff i k).mp h⟩

variable (ρ) in
theorem degenerate_of_succ_le_zero {i : T ⟶ 𝒩.N}
    (h : 𝒩.le.Factors (lift (i ≫ 𝒩.succ) (𝒩.zeroAt T))) : Truth.Degenerate ρ T := by
  obtain ⟨k, hk, -⟩ := 𝒩.exists_pred_of_succ_le h
  exact 𝒩.degenerate_of_zero_eq_succ ρ hk

variable (ρ) in
include ρ in
/-- **Case analysis on a numeral** in a context: it is zero or a successor. -/
theorem cases_on (n : T ⟶ 𝒩.N) {R : Subobject Γ} {w : T ⟶ Γ}
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ n = 𝒩.zeroAt S → R.Factors (e ≫ w))
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N), e ≫ n = k ≫ 𝒩.succ → R.Factors (e ≫ w)) :
    R.Factors w :=
  (𝒩.isDisjointUnion ρ).cases n
    (fun S e x hx => h0 e (by rw [hx, toUnit_unique x (toUnit S)])) hs

variable (ρ) in
include ρ in
/-- Two arrows agree when they agree where a given numeral is zero and where it is a successor. -/
theorem hom_ext_on (n : T ⟶ 𝒩.N) {f g : T ⟶ D}
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ n = 𝒩.zeroAt S → e ≫ f = e ≫ g)
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N), e ≫ n = k ≫ 𝒩.succ → e ≫ f = e ≫ g) :
    f = g :=
  (𝒩.isDisjointUnion ρ).hom_ext_cases n
    (fun S e x hx => h0 e (by rw [hx, toUnit_unique x (toUnit S)])) hs

variable (ρ) in
include ρ in
/-- A numeral below zero is zero. -/
theorem eq_zero_of_le_zero {n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift n (𝒩.zeroAt T))) :
    n = 𝒩.zeroAt T := by
  refine 𝒩.hom_ext_on ρ n (fun S e he => by rw [he, comp_zeroAt]) (fun S e k he => ?_)
  have k' := 𝒩.le_precomp h e
  rw [he, comp_zeroAt] at k'
  exact FiniteSums.eq_of_degenerate (𝒩.degenerate_of_succ_le_zero ρ k') _ _

/-- `{(a, m) | m ≤ s(a)}`. -/
def below (s : A ⟶ 𝒩.N) : Subobject (A ⊗ 𝒩.N) := pull (lift (snd _ _) (fst _ _ ≫ s)) 𝒩.le

theorem factors_below (s : A ⟶ 𝒩.N) (a : T ⟶ A) (m : T ⟶ 𝒩.N) :
    (𝒩.below s).Factors (lift a m) ↔ 𝒩.le.Factors (lift m (a ≫ s)) := by
  rw [below, holds_pull, comp_lift, lift_snd, lift_fst_assoc]

/-- `b` is the value at `(a, m)` of an arrow `r : {(a, m) | m ≤ s(a)} → A`. -/
def Restricts (s : A ⟶ 𝒩.N) (r : (𝒩.below s : C) ⟶ A) (a : T ⟶ A) (m : T ⟶ 𝒩.N)
    (b : T ⟶ A) : Prop :=
  ∃ w : T ⟶ (𝒩.below s : C), w ≫ (𝒩.below s).arrow = lift a m ∧ w ≫ r = b

end NumeralObject

/-- **Definition by cases.** Over a disjoint union, a natural property which has a solution on
each summand has one which solves it on both. -/
theorem FiniteSums.IsDisjointUnion.exists_cases {Z₁ Z₂ : C} {i : Z₁ ⟶ U} {j : Z₂ ⟶ U}
    (h : IsDisjointUnion ρ i j) (z : T ⟶ U)
    {P₁ P₂ : ∀ ⦃S : C⦄, (S ⟶ T) → (S ⟶ D) → Prop}
    (hP₁ : ∀ ⦃S S' : C⦄ (e : S ⟶ T) (d : S' ⟶ S) (b : S ⟶ D), P₁ e b → P₁ (d ≫ e) (d ≫ b))
    (hP₂ : ∀ ⦃S S' : C⦄ (e : S ⟶ T) (d : S' ⟶ S) (b : S ⟶ D), P₂ e b → P₂ (d ≫ e) (d ≫ b))
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ Z₁), e ≫ z = x ≫ i → ∃ b, P₁ e b)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Z₂), e ≫ z = y ≫ j → ∃ b, P₂ e b) :
    ∃ b : T ⟶ D, (∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ Z₁), e ≫ z = x ≫ i → P₁ e (e ≫ b)) ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Z₂), e ≫ z = y ≫ j → P₂ e (e ≫ b) := by
  have sq₁ := IsPullback.of_hasPullback z i
  have sq₂ := IsPullback.of_hasPullback z j
  obtain ⟨b₁, hb₁⟩ := h₁ _ _ sq₁.w
  obtain ⟨b₂, hb₂⟩ := h₂ _ _ sq₂.w
  obtain ⟨b, hb, hb'⟩ := (h.of_isPullback sq₁ sq₂).exists_desc b₁ b₂
  refine ⟨b, fun S e x hx => ?_, fun S e y hy => ?_⟩
  · have k := hP₁ _ (sq₁.lift e x hx) _ hb₁
    rwa [sq₁.lift_fst, ← hb, ← Category.assoc, sq₁.lift_fst] at k
  · have k := hP₂ _ (sq₂.lift e y hy) _ hb₂
    rwa [sq₂.lift_fst, ← hb', ← Category.assoc, sq₂.lift_fst] at k

/-! ## Inverse diagrams -/

/-- **An internal inverse diagram over `X` on the natural-number order**: one object over `N × X`
with restriction maps for `m ≤ n`, satisfying the identity and composition equations. -/
structure InverseDiagram (𝒩 : NumeralObject C) (X : C) where
  /-- The total object `{(n, x, a) | a ∈ A_{n,x}}`. -/
  total : C
  /-- The stage of an element. -/
  stage : total ⟶ 𝒩.N
  /-- The base point of an element. -/
  base : total ⟶ X
  /-- The restriction maps `r_{mn} : A_n → A_m` for `m ≤ n`, as one arrow. -/
  restrict : (𝒩.below stage : C) ⟶ total
  restrict_stage : restrict ≫ stage = (𝒩.below stage).arrow ≫ snd _ _
  restrict_base : restrict ≫ base = (𝒩.below stage).arrow ≫ fst _ _ ≫ base
  /-- The identity equation `r_{nn} a = a`. -/
  restrict_self : ∀ ⦃T : C⦄ (a : T ⟶ total), 𝒩.Restricts stage restrict a (a ≫ stage) a
  /-- The composition equation `r_{km} (r_{mn} a) = r_{kn} a`. -/
  restrict_trans : ∀ ⦃T : C⦄ {a b c : T ⟶ total} {m k : T ⟶ 𝒩.N},
    𝒩.Restricts stage restrict a m b → 𝒩.Restricts stage restrict b k c →
      𝒩.Restricts stage restrict a k c

namespace InverseDiagram

variable {𝒩 : NumeralObject C}

section Restriction

variable (A : InverseDiagram 𝒩 X)

/-- `A.Res a m b` says that `b` is the restriction `a|ₘ` of `a` to the stage `m`. -/
def Res (a : T ⟶ A.total) (m : T ⟶ 𝒩.N) (b : T ⟶ A.total) : Prop :=
  𝒩.Restricts A.stage A.restrict a m b

variable {A} {a b c : T ⟶ A.total} {m k : T ⟶ 𝒩.N}

theorem exists_res (h : 𝒩.le.Factors (lift m (a ≫ A.stage))) : ∃ b, A.Res a m b :=
  have h' := (𝒩.factors_below A.stage a m).mpr h
  ⟨_, (𝒩.below A.stage).factorThru _ h', Subobject.factorThru_arrow _ _ _, rfl⟩

theorem Res.le (h : A.Res a m b) : 𝒩.le.Factors (lift m (a ≫ A.stage)) := by
  obtain ⟨w, hw, -⟩ := h
  rw [← 𝒩.factors_below, ← hw]
  exact Subobject.factors_comp_arrow w

theorem Res.unique (h : A.Res a m b) (h' : A.Res a m c) : b = c := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  rw [(cancel_mono _).mp (hw.trans hw'.symm)]

theorem Res.comp (h : A.Res a m b) (e : S ⟶ T) : A.Res (e ≫ a) (e ≫ m) (e ≫ b) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨e ≫ w, by rw [Category.assoc, hw, comp_lift], Category.assoc _ _ _⟩

theorem Res.stage (h : A.Res a m b) : b ≫ A.stage = m := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [Category.assoc, A.restrict_stage, ← Category.assoc, hw, lift_snd]

theorem Res.base (h : A.Res a m b) : b ≫ A.base = a ≫ A.base := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [Category.assoc, A.restrict_base, ← Category.assoc, hw, lift_fst_assoc]

theorem Res.refl (a : T ⟶ A.total) : A.Res a (a ≫ A.stage) a := A.restrict_self a

theorem Res.trans (h : A.Res a m b) (h' : A.Res b k c) : A.Res a k c := A.restrict_trans h h'

/-- Restriction to a smaller stage factors through every intermediate stage. -/
theorem Res.through (h : A.Res a m b) (hk : 𝒩.le.Factors (lift k m)) (h' : A.Res a k c) :
    A.Res b k c := by
  obtain ⟨c', hc'⟩ := exists_res (a := b) (m := k) (by rwa [h.stage])
  rwa [(h.trans hc').unique h'] at hc'

/-- Restriction to the stage of the element is the identity. -/
theorem Res.eq_self (h : A.Res a m b) (hm : m = a ≫ A.stage) : b = a := by
  subst hm
  exact h.unique (Res.refl a)

/-- The restriction relation may be verified locally. -/
theorem res_of_cover (e : S ⟶ T) [IsRegularEpi e] (h : A.Res (e ≫ a) (e ≫ m) (e ≫ b)) :
    A.Res a m b := by
  have hle : 𝒩.le.Factors (lift m (a ≫ A.stage)) := holds_of_cover e (by
    rw [comp_lift, ← Category.assoc]
    exact h.le)
  obtain ⟨b', hb'⟩ := exists_res hle
  have := (hb'.comp e).unique h
  rwa [(cancel_epi e).mp this] at hb'

end Restriction

/-! ### Construction from a natural relation -/

section Relation

variable (A : C) (s : A ⟶ 𝒩.N) (p : A ⟶ X)
variable (R : ∀ ⦃T : C⦄, (T ⟶ A) → (T ⟶ 𝒩.N) → (T ⟶ A) → Prop)

/-- The relations between generalized elements which are restrictions of an inverse diagram. -/
structure IsRestriction : Prop where
  comp : ∀ ⦃S T : C⦄ (e : S ⟶ T) {a b : T ⟶ A} {m : T ⟶ 𝒩.N}, R a m b →
    R (e ≫ a) (e ≫ m) (e ≫ b)
  ex : ∀ ⦃T : C⦄ (a : T ⟶ A) (m : T ⟶ 𝒩.N), 𝒩.le.Factors (lift m (a ≫ s)) → ∃ b, R a m b
  unique : ∀ ⦃T : C⦄ {a b c : T ⟶ A} {m : T ⟶ 𝒩.N}, R a m b → R a m c → b = c
  le : ∀ ⦃T : C⦄ {a b : T ⟶ A} {m : T ⟶ 𝒩.N}, R a m b → 𝒩.le.Factors (lift m (a ≫ s))
  stage : ∀ ⦃T : C⦄ {a b : T ⟶ A} {m : T ⟶ 𝒩.N}, R a m b → b ≫ s = m
  base : ∀ ⦃T : C⦄ {a b : T ⟶ A} {m : T ⟶ 𝒩.N}, R a m b → b ≫ p = a ≫ p
  refl : ∀ ⦃T : C⦄ (a : T ⟶ A), R a (a ≫ s) a
  trans : ∀ ⦃T : C⦄ {a b c : T ⟶ A} {m k : T ⟶ 𝒩.N}, R a m b → R b k c → R a k c

variable {A s p R}

theorem IsRestriction.generic_le : 𝒩.le.Factors (lift ((𝒩.below s).arrow ≫ snd _ _)
    (((𝒩.below s).arrow ≫ fst _ _) ≫ s)) := by
  rw [← 𝒩.factors_below, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_self _

/-- The restriction arrow of a natural functional relation, by its value at the generic element. -/
def IsRestriction.arrow (h : IsRestriction A s p R) : (𝒩.below s : C) ⟶ A :=
  (h.ex _ _ generic_le).choose

theorem IsRestriction.arrow_spec (h : IsRestriction A s p R) :
    R ((𝒩.below s).arrow ≫ fst _ _) ((𝒩.below s).arrow ≫ snd _ _) h.arrow :=
  (h.ex _ _ generic_le).choose_spec

theorem IsRestriction.restricts_iff (h : IsRestriction A s p R) (a : T ⟶ A) (m : T ⟶ 𝒩.N)
    (b : T ⟶ A) : 𝒩.Restricts s h.arrow a m b ↔ R a m b := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have k := h.comp w h.arrow_spec
    rwa [← Category.assoc, ← Category.assoc, hw, lift_fst, lift_snd] at k
  · intro k
    have hb := (𝒩.factors_below s a m).mpr (h.le k)
    let w := (𝒩.below s).factorThru _ hb
    have hw : w ≫ (𝒩.below s).arrow = lift a m := Subobject.factorThru_arrow _ _ _
    refine ⟨w, hw, ?_⟩
    have k' := h.comp w h.arrow_spec
    rw [← Category.assoc, ← Category.assoc, hw, lift_fst, lift_snd] at k'
    exact h.unique k' k

/-- **The inverse diagram given by a natural functional relation.** -/
def ofRelation (h : IsRestriction A s p R) : InverseDiagram 𝒩 X where
  total := A
  stage := s
  base := p
  restrict := h.arrow
  restrict_stage := h.stage h.arrow_spec
  restrict_base := (h.base h.arrow_spec).trans (Category.assoc _ _ _)
  restrict_self _ a := (h.restricts_iff _ _ _).mpr (h.refl a)
  restrict_trans _ _ _ _ _ _ h₁ h₂ := (h.restricts_iff _ _ _).mpr
    (h.trans ((h.restricts_iff _ _ _).mp h₁) ((h.restricts_iff _ _ _).mp h₂))

@[simp] theorem ofRelation_total (h : IsRestriction A s p R) : (ofRelation h).total = A := rfl

@[simp] theorem ofRelation_stage (h : IsRestriction A s p R) : (ofRelation h).stage = s := rfl

@[simp] theorem ofRelation_base (h : IsRestriction A s p R) : (ofRelation h).base = p := rfl

theorem ofRelation_res (h : IsRestriction A s p R) (a : T ⟶ A) (m : T ⟶ 𝒩.N) (b : T ⟶ A) :
    (ofRelation h).Res a m b ↔ R a m b := h.restricts_iff a m b

end Relation

/-! ### The category of inverse diagrams -/

/-- A morphism of inverse diagrams over `X`: an arrow over `N × X` which commutes with
restriction. -/
@[ext] structure Hom (A B : InverseDiagram 𝒩 X) where
  /-- The arrow of total objects. -/
  arrow : A.total ⟶ B.total
  stage : arrow ≫ B.stage = A.stage
  base : arrow ≫ B.base = A.base
  natural : ∀ ⦃T : C⦄ {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N}, A.Res a m b →
    B.Res (a ≫ arrow) m (b ≫ arrow)

instance : Category (InverseDiagram 𝒩 X) where
  Hom := Hom
  id A := ⟨𝟙 _, Category.id_comp _, Category.id_comp _, fun _ _ _ _ h => by
    rwa [Category.comp_id, Category.comp_id]⟩
  comp f g := ⟨f.arrow ≫ g.arrow, by rw [Category.assoc, g.stage, f.stage],
    by rw [Category.assoc, g.base, f.base], fun _ _ _ _ h => by
      rw [← Category.assoc, ← Category.assoc]
      exact g.natural (f.natural h)⟩
  id_comp f := Hom.ext (Category.id_comp f.arrow)
  comp_id f := Hom.ext (Category.comp_id f.arrow)
  assoc f g h := Hom.ext (Category.assoc f.arrow g.arrow h.arrow)

variable {A B E F : InverseDiagram 𝒩 X}

@[ext] theorem hom_ext {f g : A ⟶ B} (h : f.arrow = g.arrow) : f = g := Hom.ext h

@[simp] theorem id_arrow (A : InverseDiagram 𝒩 X) : Hom.arrow (𝟙 A) = 𝟙 A.total := rfl

@[simp, reassoc] theorem comp_arrow (f : A ⟶ B) (g : B ⟶ E) :
    Hom.arrow (f ≫ g) = f.arrow ≫ g.arrow := rfl

theorem stage_comp (f : A ⟶ B) (a : T ⟶ A.total) :
    (a ≫ f.arrow) ≫ B.stage = a ≫ A.stage := by rw [Category.assoc, f.stage]

theorem base_comp (f : A ⟶ B) (a : T ⟶ A.total) : (a ≫ f.arrow) ≫ B.base = a ≫ A.base := by
  rw [Category.assoc, f.base]

/-- The restriction relation is reflected by monic morphisms. -/
theorem Res.of_mono (f : A ⟶ B) [Mono f.arrow] {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N}
    (h : B.Res (a ≫ f.arrow) m (b ≫ f.arrow)) : A.Res a m b := by
  obtain ⟨b', hb'⟩ := exists_res (A := A) (a := a) (m := m) (by rw [← stage_comp f]; exact h.le)
  rwa [(cancel_mono f.arrow).mp ((f.natural hb').unique h)] at hb'

/-- An isomorphism of total objects which is a morphism is an isomorphism of diagrams. -/
def isoOfArrow (f : A ⟶ B) (g : B.total ⟶ A.total) (h₁ : f.arrow ≫ g = 𝟙 _)
    (h₂ : g ≫ f.arrow = 𝟙 _) : A ≅ B where
  hom := f
  inv := ⟨g, by rw [← f.stage, ← Category.assoc, h₂, Category.id_comp],
    by rw [← f.base, ← Category.assoc, h₂, Category.id_comp], fun T a b m h => by
      have : Mono f.arrow := mono_of_mono_fac h₁
      refine Res.of_mono f ?_
      rwa [Category.assoc, Category.assoc, h₂, Category.comp_id, Category.comp_id]⟩
  hom_inv_id := hom_ext h₁
  inv_hom_id := hom_ext h₂

/-! ### The stages of a diagram -/

variable (𝒩 X) in
/-- The object over `N × X` of an inverse diagram: its family of stages. -/
@[simps] def forget : InverseDiagram 𝒩 X ⥤ Over (𝒩.N ⊗ X) where
  obj A := Over.mk (lift A.stage A.base)
  map f := Over.homMk f.arrow (by
    change f.arrow ≫ lift _ _ = lift _ _
    rw [comp_lift, f.stage, f.base])

instance : (forget X 𝒩).Faithful where
  map_injective h := hom_ext (congrArg Over.Hom.left h)

/-- The stage at `n : T → N` over `x : T → X`, as an object over `T`. -/
abbrev stageAt (n : T ⟶ 𝒩.N) (x : T ⟶ X) : InverseDiagram 𝒩 X ⥤ Over T :=
  forget X 𝒩 ⋙ Over.pullback (lift n x)

section Free

variable (P : Over (𝒩.N ⊗ X))

/-- The stage of an element of an object over `N × X`. -/
abbrev overStage : P.left ⟶ 𝒩.N := P.hom ≫ fst _ _

/-- Restriction in the free diagram: `(d, n)|ₘ = (d, m)`. -/
def FreeRes ⦃T : C⦄ (a : T ⟶ (𝒩.below (overStage P) : C)) (m : T ⟶ 𝒩.N)
    (b : T ⟶ (𝒩.below (overStage P) : C)) : Prop :=
  𝒩.le.Factors (lift m (a ≫ (𝒩.below (overStage P)).arrow ≫ snd _ _)) ∧
    b ≫ (𝒩.below (overStage P)).arrow =
      lift (a ≫ (𝒩.below (overStage P)).arrow ≫ fst _ _) m

theorem isRestriction_free : IsRestriction (𝒩.below (overStage P) : C)
    ((𝒩.below (overStage P)).arrow ≫ snd _ _)
    ((𝒩.below (overStage P)).arrow ≫ fst _ _ ≫ P.hom ≫ snd _ _) (FreeRes P) where
  comp S T e a b m h := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, ← comp_lift]
      exact holds_precomp h.1 e
    · rw [Category.assoc, h.2, comp_lift, Category.assoc]
  ex T a m h := by
    have k : (𝒩.below (overStage P)).Factors
        (lift (a ≫ (𝒩.below (overStage P)).arrow ≫ fst _ _) m) := by
      rw [𝒩.factors_below]
      refine 𝒩.le_trans h ?_
      rw [← 𝒩.factors_below, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
      exact Subobject.factors_comp_arrow a
    exact ⟨_, h, Subobject.factorThru_arrow _ _ k⟩
  unique T a b c m h h' := (cancel_mono _).mp (h.2.trans h'.2.symm)
  le T a b m h := h.1
  stage T a b m h := by rw [← Category.assoc, h.2, lift_snd]
  base T a b m h := by
    rw [← Category.assoc, h.2, lift_fst_assoc, Category.assoc, Category.assoc]
  refl T a := ⟨𝒩.le_refl _, by
    rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]⟩
  trans T a b c m k h h' := by
    obtain ⟨h₁, h₂⟩ := h'
    rw [← Category.assoc, h.2, lift_snd] at h₁
    exact ⟨𝒩.le_trans h₁ h.1, by rw [h₂, ← Category.assoc b, h.2, lift_fst]⟩

/-- The free inverse diagram `{(d, m) | m ≤ stage d}` on an object over `N × X`. -/
def free : InverseDiagram 𝒩 X := ofRelation (isRestriction_free P)

theorem free_res (a : T ⟶ (free P).total) (m : T ⟶ 𝒩.N) (b : T ⟶ (free P).total) :
    (free P).Res a m b ↔ FreeRes P a m b := ofRelation_res (isRestriction_free P) a m b

/-- The unit `d ↦ (d, stage d)`. -/
def freeUnit : P.left ⟶ (free P).total :=
  (𝒩.below (overStage P)).factorThru (lift (𝟙 _) (overStage P))
    ((𝒩.factors_below _ _ _).mpr (by rw [Category.id_comp]; exact 𝒩.le_refl _))

theorem freeUnit_arrow : freeUnit P ≫ (𝒩.below (overStage P)).arrow =
    lift (𝟙 _) (overStage P) := Subobject.factorThru_arrow _ _ _

/-- Every element of the free diagram is a restriction of a unit. -/
theorem free_res_unit (w : T ⟶ (free P).total) :
    (free P).Res ((w ≫ (𝒩.below (overStage P)).arrow ≫ fst _ _) ≫ freeUnit P)
      (w ≫ (𝒩.below (overStage P)).arrow ≫ snd _ _) w := by
  rw [free_res]
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (freeUnit P), freeUnit_arrow, lift_snd,
      ← 𝒩.factors_below, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
    exact Subobject.factors_comp_arrow w
  · rw [Category.assoc, ← Category.assoc (freeUnit P), freeUnit_arrow, lift_fst,
      Category.comp_id, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

/-- The extension `(d, m) ↦ k(d)|ₘ` of an arrow over `N × X`. -/
def freeLift {A : InverseDiagram 𝒩 X} (k : P ⟶ (forget X 𝒩).obj A) : free P ⟶ A := by
  have hs : k.left ≫ A.stage = overStage P := by
    have h := Over.w k
    change k.left ≫ lift A.stage A.base = P.hom at h
    rw [overStage, ← h, Category.assoc, lift_fst]
  have hp : k.left ≫ A.base = P.hom ≫ snd _ _ := by
    have h := Over.w k
    change k.left ≫ lift A.stage A.base = P.hom at h
    rw [← h, Category.assoc, lift_snd]
  have hle : 𝒩.le.Factors (lift ((𝒩.below (overStage P)).arrow ≫ snd _ _)
      ((((𝒩.below (overStage P)).arrow ≫ fst _ _) ≫ k.left) ≫ A.stage)) := by
    rw [Category.assoc _ k.left, hs]
    exact IsRestriction.generic_le
  let g := (exists_res hle).choose
  have hg : A.Res (((𝒩.below (overStage P)).arrow ≫ fst _ _) ≫ k.left)
      ((𝒩.below (overStage P)).arrow ≫ snd _ _) g := (exists_res hle).choose_spec
  exact
    { arrow := g
      stage := hg.stage
      base := by
        rw [hg.base, Category.assoc, hp, Category.assoc]
        rfl
      natural := fun T a b m h => by
        obtain ⟨h₁, h₂⟩ := (free_res P a m b).mp h
        have ha := hg.comp a
        have hb := hg.comp b
        have e₁ : b ≫ ((𝒩.below (overStage P)).arrow ≫ fst _ _) ≫ k.left =
            a ≫ ((𝒩.below (overStage P)).arrow ≫ fst _ _) ≫ k.left := by
          rw [← Category.assoc b, ← Category.assoc b, h₂, lift_fst, Category.assoc a]
        have e₂ : b ≫ (𝒩.below (overStage P)).arrow ≫ snd _ _ = m := by
          rw [← Category.assoc, h₂, lift_snd]
        rw [e₁, e₂] at hb
        exact ha.through h₁ hb }

theorem freeLift_res {A : InverseDiagram 𝒩 X} (k : P ⟶ (forget X 𝒩).obj A) :
    A.Res (((𝒩.below (overStage P)).arrow ≫ fst _ _) ≫ k.left)
      ((𝒩.below (overStage P)).arrow ≫ snd _ _) (freeLift P k).arrow := by
  have hs : k.left ≫ A.stage = overStage P := by
    have h := Over.w k
    change k.left ≫ lift A.stage A.base = P.hom at h
    rw [overStage, ← h, Category.assoc, lift_fst]
  exact (exists_res (A := A) (by
    rw [Category.assoc _ k.left, hs]
    exact IsRestriction.generic_le)).choose_spec

theorem freeUnit_lift {A : InverseDiagram 𝒩 X} (k : P ⟶ (forget X 𝒩).obj A) :
    freeUnit P ≫ (freeLift P k).arrow = k.left := by
  have h := (freeLift_res P k).comp (freeUnit P)
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, freeUnit_arrow, lift_fst, lift_snd,
    Category.id_comp] at h
  refine h.eq_self ?_
  have h := Over.w k
  change k.left ≫ lift A.stage A.base = P.hom at h
  rw [overStage, ← h, Category.assoc, lift_fst]

/-- The universal property of the free inverse diagram. -/
def freeEquiv (A : InverseDiagram 𝒩 X) : (free P ⟶ A) ≃ (P ⟶ (forget X 𝒩).obj A) where
  toFun g := Over.homMk (freeUnit P ≫ g.arrow) (by
    change (freeUnit P ≫ g.arrow) ≫ lift A.stage A.base = P.hom
    have hu : freeUnit P ≫ (free P).stage = overStage P := by
      change freeUnit P ≫ (𝒩.below (overStage P)).arrow ≫ snd _ _ = _
      rw [← Category.assoc, freeUnit_arrow, lift_snd]
    have hv : freeUnit P ≫ (free P).base = P.hom ≫ snd _ _ := by
      change freeUnit P ≫ (𝒩.below (overStage P)).arrow ≫ fst _ _ ≫ P.hom ≫ snd _ _ = _
      rw [← Category.assoc, freeUnit_arrow, lift_fst_assoc, Category.id_comp]
    rw [comp_lift, stage_comp, base_comp, hu, hv, overStage, ← comp_lift, lift_fst_snd,
      Category.comp_id])
  invFun k := freeLift P k
  left_inv g := by
    apply hom_ext
    have h := freeLift_res P (A := A) (Over.homMk (freeUnit P ≫ g.arrow) (by
      change (freeUnit P ≫ g.arrow) ≫ lift A.stage A.base = P.hom
      have hu : freeUnit P ≫ (free P).stage = overStage P := by
        change freeUnit P ≫ (𝒩.below (overStage P)).arrow ≫ snd _ _ = _
        rw [← Category.assoc, freeUnit_arrow, lift_snd]
      have hv : freeUnit P ≫ (free P).base = P.hom ≫ snd _ _ := by
        change freeUnit P ≫ (𝒩.below (overStage P)).arrow ≫ fst _ _ ≫ P.hom ≫ snd _ _ = _
        rw [← Category.assoc, freeUnit_arrow, lift_fst_assoc, Category.id_comp]
      rw [comp_lift, stage_comp, base_comp, hu, hv, overStage, ← comp_lift, lift_fst_snd,
        Category.comp_id]))
    have h' := g.natural (free_res_unit P (𝟙 (free P).total))
    rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc] at h'
    exact h.unique h'
  right_inv k := Over.OverMorphism.ext (freeUnit_lift P k)

end Free

variable (𝒩 X) in
/-- **The free diagram is left adjoint to the family of stages.** -/
def freeAdj : Adjunction.leftAdjointOfEquiv (G := forget X 𝒩) (F_obj := free)
    (fun P A => freeEquiv P A) (fun P _ _ g f => Over.OverMorphism.ext
      (Category.assoc (freeUnit P) f.arrow g.arrow).symm) ⊣ forget X 𝒩 :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- **Limits of inverse diagrams are formed componentwise**: the family of stages preserves them. -/
instance preservesLimits_forget : PreservesLimits (forget X 𝒩) :=
  (freeAdj X 𝒩).rightAdjoint_preservesLimits

/-- The stage at a generalized numeral, over a generalized point of `X`, preserves limits. -/
instance preservesLimits_stageAt (n : T ⟶ 𝒩.N) (x : T ⟶ X) : PreservesLimits (stageAt n x) :=
  have : PreservesLimits (Over.pullback (lift n x)) :=
    (Over.mapPullbackAdj (lift n x)).rightAdjoint_preservesLimits
  inferInstance

end InverseDiagram

end EffectiveDomainTheory
