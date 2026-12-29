import EffectiveDomainTheory.PartialFunctions.CountableObjects

/-!
# ω-cpos, countable bases and domains in Bauer's sense (§35.2)

The definitions are properties of the internal order; no program numbering is part of them.

* An **ω-cpo** is a separated internal poset in which every increasing sequence, in every context,
  has a supremum (`NumeralObject.IsOmegaCpo`).
* A **countable base** `B ⊆ P` is a countable subobject with decidable induced order such that
  every element is the supremum of an increasing sequence of members of `B`
  (`NumeralObject.IsCountableBase`).
* A **countably generated ω-cppo** is a pointed ω-cpo with a countable base
  (`NumeralObject.IsCountablyGenerated`); a **domain** is one with a base of compact elements
  (`NumeralObject.IsDomain`).

The object of increasing sequences is `NumeralObject.increasing`. Its elements in a context are the
increasing sequences there (`NumeralObject.terms`, `NumeralObject.ofIncreasing`).

**Upward runs.** Let `u₀, u₁, …` be proposals and let `act` be a decidable set of active stages.
The run starts at `⊥` and moves to the proposal `uₙ` when the stage `n` is active and `uₙ` is
above the present value (`NumeralObject.IsRun`, `NumeralObject.exists_run`). It is increasing for
every `act` and `u`. If the active proposals are exactly the terms of an increasing sequence `c`,
the run and `c` have the same upper bounds, hence the same supremum
(`NumeralObject.IsRun.isChainSup`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {B S T W X Y Z Γ Δ : C}

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## Definitions -/

/-- An **ω-cpo**: an internal poset in which increasing sequences have suprema, in every
context. -/
structure IsOmegaCpo (P : OmegaCat ρ) : Prop where
  /-- The order is antisymmetric. -/
  separated : P.IsSeparated
  /-- Suprema of increasing sequences. -/
  exists_sup : ∀ ⦃Γ : C⦄ (a : 𝒩.N ⊗ Γ ⟶ P.carrier), 𝒩.IsIncreasing P a →
    ∃ s : Γ ⟶ P.carrier, 𝒩.IsChainSup P a s

omit 𝒩 [MonoidalClosed C] in
/-- A **pointed** internal order has a least element. -/
def IsPointed (P : OmegaCat ρ) : Prop :=
  ∃ b : 𝟙_ C ⟶ P.carrier, ∀ ⦃T : C⦄ (x : T ⟶ P.carrier), P.relates (toUnit T ≫ b) x

/-- `b ≪ b`: if `b ≤ ⋁ₙ aₙ` for an increasing sequence `a`, then `b ≤ aₙ` for some `n`. -/
def IsCompact (P : OmegaCat ρ) (b : Γ ⟶ P.carrier) : Prop :=
  ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : 𝒩.N ⊗ T ⟶ P.carrier) (s : T ⟶ P.carrier), 𝒩.IsIncreasing P a →
    𝒩.IsChainSup P a s → P.relates (e ≫ b) s →
      Locally T (fun S d => ∃ n : S ⟶ 𝒩.N, P.relates (d ≫ e ≫ b) (lift n d ≫ a))

variable [HasFiniteCoproducts C]

/-- A **countable base** with decidable induced order: every element is the supremum of an
increasing sequence of basic elements. -/
structure IsCountableBase (P : OmegaCat ρ) (B : Subobject P.carrier) : Prop where
  /-- The base is countable. -/
  countable : 𝒩.IsCountable (B : C)
  /-- Its induced order is decidable. -/
  decidable : Truth.IsDecidable ρ (P.induced B.arrow).matrix
  /-- Every element is the supremum of an increasing sequence of basic elements. -/
  generates : ∀ ⦃Γ : C⦄ (x : Γ ⟶ P.carrier), Locally Γ (fun S e => ∃ b : 𝒩.N ⊗ S ⟶ (B : C),
    𝒩.IsIncreasing P (b ≫ B.arrow) ∧ 𝒩.IsChainSup P (b ≫ B.arrow) (e ≫ x))

/-- A **countably generated ω-cppo**. -/
structure IsCountablyGenerated (P : OmegaCat ρ) : Prop where
  /-- Suprema of increasing sequences. -/
  cpo : 𝒩.IsOmegaCpo P
  /-- A least element. -/
  pointed : IsPointed P
  /-- A countable base with decidable induced order. -/
  base : ∃ B : Subobject P.carrier, 𝒩.IsCountableBase P B

/-- A **domain**: a countably generated ω-cppo with a base of compact elements. -/
structure IsDomain (P : OmegaCat ρ) : Prop where
  /-- Suprema of increasing sequences. -/
  cpo : 𝒩.IsOmegaCpo P
  /-- A least element. -/
  pointed : IsPointed P
  /-- A countable base of compact elements. -/
  base : ∃ B : Subobject P.carrier, 𝒩.IsCountableBase P B ∧ 𝒩.IsCompact P B.arrow

variable {𝒩}

theorem IsDomain.isCountablyGenerated {P : OmegaCat ρ} (h : 𝒩.IsDomain P) :
    𝒩.IsCountablyGenerated P :=
  ⟨h.cpo, h.pointed, let ⟨B, hB, _⟩ := h.base; ⟨B, hB⟩⟩

omit [HasFiniteCoproducts C]

/-! ## The object of increasing sequences -/

variable (𝒩) in
/-- The object of increasing sequences of `P`, inside `Pᴺ`. -/
def increasing (P : OmegaCat ρ) : Subobject ((ihom 𝒩.N).obj P.carrier) :=
  forallOn ρ 𝒩.N (pull (lift (app (snd _ _) (fst _ _)) (app (snd _ _) (fst _ _ ≫ 𝒩.succ))) P.matrix)

theorem factors_increasing {P : OmegaCat ρ} (φ : T ⟶ (ihom 𝒩.N).obj P.carrier) :
    (𝒩.increasing P).Factors φ ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      P.relates (app (e ≫ φ) n) (app (e ≫ φ) (n ≫ 𝒩.succ)) := by
  rw [increasing, holds_forallOn]
  simp only [holds_pull, comp_lift, comp_app, lift_fst, lift_snd, lift_fst_assoc]

theorem factors_increasing_lam {P : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ P.carrier} :
    (𝒩.increasing P).Factors (lam a) ↔ 𝒩.IsIncreasing P a := by
  rw [factors_increasing]
  simp only [app_lam]
  exact ⟨fun h T n γ => h γ n, fun h T γ n => h n γ⟩

/-- The sequence named by an element of the object of increasing sequences. -/
def terms {P : OmegaCat ρ} (φ : T ⟶ (𝒩.increasing P : C)) : 𝒩.N ⊗ T ⟶ P.carrier :=
  app (snd _ _ ≫ φ ≫ (𝒩.increasing P).arrow) (fst _ _)

theorem lift_terms {P : OmegaCat ρ} (φ : T ⟶ (𝒩.increasing P : C)) (n : S ⟶ 𝒩.N) (t : S ⟶ T) :
    lift n t ≫ terms φ = app (t ≫ φ ≫ (𝒩.increasing P).arrow) n := by
  rw [terms, comp_app, lift_fst, lift_snd_assoc]

theorem whiskerLeft_terms {P : OmegaCat ρ} (φ : T ⟶ (𝒩.increasing P : C)) (e : S ⟶ T) :
    𝒩.N ◁ e ≫ terms φ = terms (e ≫ φ) := hom_ext_lift fun V n s => by
  rw [← Category.assoc, lift_whiskerLeft, lift_terms, lift_terms, Category.assoc, Category.assoc]

theorem terms_increasing {P : OmegaCat ρ} (φ : T ⟶ (𝒩.increasing P : C)) :
    𝒩.IsIncreasing P (terms φ) := fun S n t => by
  rw [lift_terms, lift_terms]
  exact (factors_increasing _).mp (Subobject.factors_comp_arrow φ) t n

/-- The element of the object of increasing sequences named by an increasing sequence. -/
def ofIncreasing {P : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ P.carrier} (h : 𝒩.IsIncreasing P a) :
    Γ ⟶ (𝒩.increasing P : C) :=
  (𝒩.increasing P).factorThru (lam a) (factors_increasing_lam.mpr h)

@[simp] theorem terms_ofIncreasing {P : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ P.carrier}
    (h : 𝒩.IsIncreasing P a) : terms (ofIncreasing h) = a := hom_ext_lift fun V n s => by
  rw [lift_terms, ofIncreasing, Subobject.factorThru_arrow, app_lam]

/-! ## The comparison of two terms of an increasing sequence -/

/-- The terms of an increasing sequence are comparable. -/
theorem IsIncreasing.comparable {P : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ P.carrier}
    (h : 𝒩.IsIncreasing P a) (m n : T ⟶ 𝒩.N) (γ : T ⟶ Γ)
    (hn : (Truth.neg ρ P.matrix).Factors (lift (lift m γ ≫ a) (lift n γ ≫ a))) :
    P.relates (lift n γ ≫ a) (lift m γ ≫ a) := by
  refine total_cases ρ m n (fun S e d hd => ?_) (fun S e d hd => ?_)
  · refine Truth.Degenerate.factors (Truth.degenerate_of_neg (holds_precomp hn e) ?_) _ _
    have k := h.le_add d (e ≫ m) (e ≫ γ)
    rw [hd] at k
    simpa only [comp_lift, comp_lift_assoc] using k
  · have k := h.le_add d (e ≫ n) (e ≫ γ)
    rw [hd] at k
    simpa only [comp_lift, comp_lift_assoc] using k

/-- The supremum of a sequence which is constant from some stage on. -/
theorem IsIncreasing.le_of_le {P : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ P.carrier}
    (h : 𝒩.IsIncreasing P a) (m n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) (z : T ⟶ P.carrier)
    (hm : P.relates (lift m γ ≫ a) z)
    (hz : ∀ ⦃S : C⦄ (e : S ⟶ T) (d : S ⟶ 𝒩.N),
      P.relates (lift (lift d (e ≫ m) ≫ 𝒩.add) (e ≫ γ) ≫ a) (e ≫ z)) :
    P.relates (lift n γ ≫ a) z := by
  refine total_cases ρ m n (fun S e d hd => ?_) (fun S e d hd => ?_)
  · have k := hz e d
    rw [hd] at k
    simpa only [comp_lift, comp_lift_assoc] using k
  · have k := h.le_add d (e ≫ n) (e ≫ γ)
    rw [hd] at k
    simp only [← comp_lift, Category.assoc] at k
    rw [comp_lift]
    exact P.trans k (P.reindex e hm)

/-! ## Upward runs -/

/-- `q` is the **upward run** of the proposals `u` along the active stages `act`: it starts at `b`,
moves to `uₙ` when the stage is active and `qₙ ≤ uₙ`, and stays otherwise. -/
structure IsRun (Q : OmegaCat ρ) (b : 𝟙_ C ⟶ Q.carrier) (act : Subobject (𝒩.N ⊗ W))
    (u q : 𝒩.N ⊗ W ⟶ Q.carrier) : Prop where
  /-- The run starts at `b`. -/
  zero : ∀ ⦃T : C⦄ (w : T ⟶ W), lift (𝒩.zeroAt T) w ≫ q = toUnit T ≫ b
  /-- It moves to an active proposal above the present value. -/
  move : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (w : T ⟶ W),
    (act ⊓ pull (lift q u) Q.matrix).Factors (lift n w) →
      lift (n ≫ 𝒩.succ) w ≫ q = lift n w ≫ u
  /-- It stays otherwise. -/
  stay : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (w : T ⟶ W),
    (Truth.neg ρ (act ⊓ pull (lift q u) Q.matrix)).Factors (lift n w) →
      lift (n ≫ 𝒩.succ) w ≫ q = lift n w ≫ q

/-- The run exists when the stages and the order are decidable. -/
theorem exists_run {Q : OmegaCat ρ} (b : 𝟙_ C ⟶ Q.carrier) {act : Subobject (𝒩.N ⊗ W)}
    (hact : Truth.IsDecidable ρ act) (hQ : Truth.IsDecidable ρ Q.matrix)
    (u : 𝒩.N ⊗ W ⟶ Q.carrier) : ∃ q : 𝒩.N ⊗ W ⟶ Q.carrier, IsRun Q b act u q := by
  let P : Subobject ((𝒩.N ⊗ W) ⊗ Q.carrier) :=
    pull (fst _ _) act ⊓ pull (lift (snd _ _) (fst _ _ ≫ u)) Q.matrix
  have hP : Truth.IsDecidable ρ P := (hact.pull _).inf (hQ.pull _)
  let q := 𝒩.recP (toUnit W ≫ b) (Truth.cond hP (fst _ _ ≫ u) (snd _ _))
  have hq : ∀ {T : C} (x : T ⟶ 𝒩.N ⊗ W), P.Factors (lift x (x ≫ q)) ↔
      (act ⊓ pull (lift q u) Q.matrix).Factors x := by
    intro T x
    simp only [P, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_fst_assoc]
  refine ⟨q, fun T w => ?_, fun T n w h => ?_, fun T n w h => ?_⟩
  · rw [𝒩.recP_zero, ← Category.assoc, comp_toUnit]
  · rw [𝒩.recP_succ, Truth.cond_pos hP _ _ ((hq _).mpr h), lift_fst_assoc]
  · rw [𝒩.recP_succ, Truth.cond_neg hP _ _ ?_, lift_snd]
    rw [Truth.holds_neg] at h ⊢
    intro S e he
    refine h e ((hq _).mp ?_)
    rwa [comp_lift, ← Category.assoc] at he

namespace IsRun

variable {Q : OmegaCat ρ} {b : 𝟙_ C ⟶ Q.carrier} {act : Subobject (𝒩.N ⊗ W)}
variable {u q : 𝒩.N ⊗ W ⟶ Q.carrier}

/-- Runs are stable under substitution. -/
theorem substitute (h : IsRun Q b act u q) (f : Z ⟶ W) :
    IsRun Q b (pull (𝒩.N ◁ f) act) (𝒩.N ◁ f ≫ u) (𝒩.N ◁ f ≫ q) := by
  have hP : pull (𝒩.N ◁ f) act ⊓ pull (lift (𝒩.N ◁ f ≫ q) (𝒩.N ◁ f ≫ u)) Q.matrix =
      pull (𝒩.N ◁ f) (act ⊓ pull (lift q u) Q.matrix) := eq_of_holds fun T x => by
    simp only [holds_inf, holds_pull, comp_lift, Category.assoc]
  refine ⟨fun T w => ?_, fun T n w k => ?_, fun T n w k => ?_⟩
  · rw [← Category.assoc, lift_whiskerLeft, h.zero]
  · rw [hP, holds_pull, lift_whiskerLeft] at k
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft, h.move n _ k]
  · rw [hP, ← Truth.pull_neg, holds_pull, lift_whiskerLeft] at k
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft, h.stay n _ k]

variable (hact : Truth.IsDecidable ρ act) (hQ : Truth.IsDecidable ρ Q.matrix)
include hact hQ

private theorem decidable_test : Truth.IsDecidable ρ (act ⊓ pull (lift q u) Q.matrix) :=
  hact.inf (hQ.pull _)

/-- **A run is increasing**, whatever the proposals are. -/
theorem increasing (h : IsRun Q b act u q) : 𝒩.IsIncreasing Q q := fun T n w => by
  refine (decidable_test hact hQ (u := u) (q := q)).by_cases (lift n w)
    (fun S e he => ?_) (fun S e he => ?_)
  · have k := he
    rw [holds_inf, holds_pull, comp_lift] at k
    rw [comp_lift] at he
    simp only [comp_lift, ← Category.assoc] at k ⊢
    rw [h.move _ _ he]
    exact k.2
  · rw [comp_lift] at he
    simp only [comp_lift, ← Category.assoc]
    rw [h.stay _ _ he]
    exact Q.refl _

variable {c : 𝒩.N ⊗ W ⟶ Q.carrier} {P : OmegaCat ρ}

/-- Every upper bound of the active proposals above `b` bounds the run. -/
theorem le_of_upper (h : IsRun Q b act u q) (f : Q ⟶ P)
    (hb : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier), P.relates (toUnit T ≫ b ≫ f.arrow) x)
    (sound : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (w : T ⟶ W), act.Factors (lift n w) →
      Locally T (fun S d => ∃ k : S ⟶ 𝒩.N, d ≫ lift n w ≫ u = lift k (d ≫ w) ≫ c))
    (w : T ⟶ W) (z : T ⟶ P.carrier)
    (hz : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      P.relates (lift n (e ≫ w) ≫ c ≫ f.arrow) (e ≫ z)) (n : T ⟶ 𝒩.N) :
    P.relates (lift n w ≫ q ≫ f.arrow) z := by
  let A : Subobject (𝒩.N ⊗ T) := pull (lift (𝒩.N ◁ w ≫ q ≫ f.arrow) (snd _ _ ≫ z)) P.matrix
  have hA : ∀ {S : C} (n : S ⟶ 𝒩.N) (t : S ⟶ T), A.Factors (lift n t) ↔
      P.relates (lift n (t ≫ w) ≫ q ≫ f.arrow) (t ≫ z) := by
    intro S n t
    rw [holds_pull, comp_lift, ← Category.assoc, lift_whiskerLeft, lift_snd_assoc]
  have key := (hA n (𝟙 T)).mp (𝒩.induction A (fun S t => (hA _ t).mpr ?_)
    (fun S n t ih => ?_) n (𝟙 T))
  · simpa only [Category.id_comp] using key
  · rw [← Category.assoc, h.zero, Category.assoc]
    exact hb _
  · refine (decidable_test hact hQ (u := u) (q := q)).by_cases (lift n (t ≫ w)) (fun V e he => ?_)
      (fun V e he => ?_)
    · rw [comp_lift, hA, ← Category.assoc, ← Category.assoc]
      rw [comp_lift] at he
      rw [Category.assoc e t w, h.move _ _ he]
      have ha := ((holds_inf ..).mp he).1
      obtain ⟨U, d, hd, k, hk⟩ := sound _ _ ha
      refine P.reflect d ?_
      rw [← Category.assoc, hk, Category.assoc]
      have k' := hz (d ≫ e ≫ t) k
      simpa only [Category.assoc] using k'
    · rw [comp_lift, hA, ← Category.assoc, ← Category.assoc]
      rw [comp_lift] at he
      rw [Category.assoc e t w, h.stay _ _ he]
      have k' := P.reindex e ((hA n t).mp ih)
      simpa only [comp_lift_assoc, Category.assoc] using k'

/-- The present value of the run is comparable with the terms of `c`. -/
private theorem comparable (h : IsRun Q b act u q)
    (hb : ∀ ⦃T : C⦄ (x : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) x)
    (hc : 𝒩.IsIncreasing Q c)
    (sound : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (w : T ⟶ W), act.Factors (lift n w) →
      Locally T (fun S d => ∃ k : S ⟶ 𝒩.N, d ≫ lift n w ≫ u = lift k (d ≫ w) ≫ c))
    (j k : T ⟶ 𝒩.N) (w : T ⟶ W)
    (hn : (Truth.neg ρ Q.matrix).Factors (lift (lift j w ≫ q) (lift k w ≫ c))) :
    Q.relates (lift k w ≫ c) (lift j w ≫ q) := by
  let m : 𝒩.N ⊗ (𝒩.N ⊗ W) ⟶ 𝒩.N ⊗ W := lift (fst _ _) (snd _ _ ≫ snd _ _)
  have hm : ∀ {T : C} (j k : T ⟶ 𝒩.N) (w : T ⟶ W), lift j (lift k w) ≫ m = lift j w := by
    intro T j k w
    simp only [m, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  have key := 𝒩.induction_imp ρ (Γ := 𝒩.N ⊗ W)
    (pull (lift (m ≫ q) (snd _ _ ≫ c)) (Truth.neg ρ Q.matrix))
    (pull (lift (snd _ _ ≫ c) (m ≫ q)) Q.matrix)
    (fun T γ hγ => ?_) (fun T n γ ih hγ => ?_) j (lift k w) ?_
  · rw [holds_pull, comp_lift, lift_snd_assoc, ← Category.assoc, hm] at key
    exact key
  · obtain ⟨k, w, rfl⟩ : ∃ (k : T ⟶ 𝒩.N) (w : T ⟶ W), γ = lift k w :=
      ⟨γ ≫ fst _ _, γ ≫ snd _ _, (lift_comp_fst_snd γ).symm⟩
    rw [holds_pull, comp_lift, lift_snd_assoc, ← Category.assoc, hm, h.zero] at hγ
    exact Truth.Degenerate.factors (Truth.degenerate_of_neg hγ (hb _)) _ _
  · obtain ⟨k, w, rfl⟩ : ∃ (k : T ⟶ 𝒩.N) (w : T ⟶ W), γ = lift k w :=
      ⟨γ ≫ fst _ _, γ ≫ snd _ _, (lift_comp_fst_snd γ).symm⟩
    rw [holds_pull, comp_lift, lift_snd_assoc, ← Category.assoc, hm] at hγ ⊢
    refine (decidable_test hact hQ (u := u) (q := q)).by_cases (lift n w)
      (fun V e he => ?_) (fun V e he => ?_)
    · have hγ := holds_precomp hγ e
      rw [comp_lift] at he
      simp only [comp_lift, ← Category.assoc] at hγ ⊢
      rw [h.move _ _ he] at hγ ⊢
      obtain ⟨U, d, hd, k', hk'⟩ := sound _ _ ((holds_inf ..).mp he).1
      refine Q.reflect d ?_
      have hγ := holds_precomp hγ d
      rw [comp_lift, hk'] at hγ
      rw [hk']
      simp only [comp_lift_assoc] at hγ ⊢
      exact hc.comparable _ _ _ hγ
    · have hγ := holds_precomp hγ e
      rw [comp_lift] at he
      simp only [comp_lift, ← Category.assoc] at hγ ⊢
      rw [h.stay _ _ he] at hγ ⊢
      have k' := ih e (by
        simp only [holds_pull, comp_lift, ← Category.assoc, hm, lift_snd]
        exact hγ)
      simp only [holds_pull, comp_lift, ← Category.assoc, hm, lift_snd] at k'
      exact k'
  · rw [holds_pull, comp_lift, lift_snd_assoc, ← Category.assoc, hm]
    exact hn

/-- Every term of `c` is reached by the run. -/
theorem reaches (h : IsRun Q b act u q)
    (hb : ∀ ⦃T : C⦄ (x : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) x)
    (hc : 𝒩.IsIncreasing Q c)
    (sound : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (w : T ⟶ W), act.Factors (lift n w) →
      Locally T (fun S d => ∃ k : S ⟶ 𝒩.N, d ≫ lift n w ≫ u = lift k (d ≫ w) ≫ c))
    (complete : ∀ ⦃T : C⦄ (k : T ⟶ 𝒩.N) (w : T ⟶ W), Locally T (fun S d => ∃ j : S ⟶ 𝒩.N,
      act.Factors (lift j (d ≫ w)) ∧ lift j (d ≫ w) ≫ u = d ≫ lift k w ≫ c))
    (k : T ⟶ 𝒩.N) (w : T ⟶ W) : Locally T (fun S d => ∃ j : S ⟶ 𝒩.N,
      Q.relates (d ≫ lift k w ≫ c) (lift j (d ≫ w) ≫ q)) := by
  refine (complete k w).bind fun S d ⟨j, hj, hu⟩ => ?_
  let F : Subobject (𝒩.N ⊗ (Q.carrier ⊗ W)) :=
    pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ q)) Q.matrix
  have hF : ∀ {T : C} (j : T ⟶ 𝒩.N) (x : T ⟶ Q.carrier ⊗ W), F.Factors (lift j x) ↔
      Q.relates (x ≫ fst _ _) (lift j (x ≫ snd _ _) ≫ q) := by
    intro T j x
    simp only [F, holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc]
  have key := (decidable_test hact hQ (u := u) (q := q)).locally_cases (lift j (d ≫ w)) F
    (lift (d ≫ lift k w ≫ c) (d ≫ w))
    (fun V e he => Locally.here ⟨(e ≫ j) ≫ 𝒩.succ, (hF _ _).mpr ?_⟩)
    (fun V e he => Locally.here ⟨e ≫ j, (hF _ _).mpr ?_⟩)
  · refine key.map fun V e ⟨j', hj'⟩ => ⟨j', ?_⟩
    have k := (hF _ _).mp hj'
    simpa only [Category.assoc, lift_fst, lift_snd] using k
  · simp only [Category.id_comp, Category.assoc, lift_fst, lift_snd]
    rw [comp_lift] at he
    have k := h.move _ _ he
    simp only [Category.assoc] at k
    rw [k, ← comp_lift, Category.assoc, hu]
    exact Q.refl _
  · simp only [Category.id_comp, Category.assoc, lift_fst, lift_snd]
    have hn : (Truth.neg ρ Q.matrix).Factors
        (lift (lift (e ≫ j) (e ≫ d ≫ w) ≫ q) (lift (e ≫ d ≫ k) (e ≫ d ≫ w) ≫ c)) := by
      rw [Truth.holds_neg] at he ⊢
      intro U a ha
      refine he a ?_
      rw [holds_inf, holds_pull]
      refine ⟨holds_precomp (holds_precomp hj e) a, ?_⟩
      have hu' := congrArg (fun t => a ≫ e ≫ t) hu
      simp only [comp_lift, comp_lift_assoc] at ha hu' ⊢
      rw [hu']
      exact ha
    have k' := h.comparable hact hQ hb hc sound _ _ _ hn
    simpa only [comp_lift_assoc, comp_lift] using k'

/-- **A run along the terms of an increasing sequence `c` has the supremum of `c`.** -/
theorem isChainSup (h : IsRun Q b act u q) (f : Q ⟶ P)
    (hb : ∀ ⦃T : C⦄ (x : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) x)
    (hb' : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier), P.relates (toUnit T ≫ b ≫ f.arrow) x)
    (hc : 𝒩.IsIncreasing Q c)
    (sound : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (w : T ⟶ W), act.Factors (lift n w) →
      Locally T (fun S d => ∃ k : S ⟶ 𝒩.N, d ≫ lift n w ≫ u = lift k (d ≫ w) ≫ c))
    (complete : ∀ ⦃T : C⦄ (k : T ⟶ 𝒩.N) (w : T ⟶ W), Locally T (fun S d => ∃ j : S ⟶ 𝒩.N,
      act.Factors (lift j (d ≫ w)) ∧ lift j (d ≫ w) ≫ u = d ≫ lift k w ≫ c))
    {s : W ⟶ P.carrier} (hs : 𝒩.IsChainSup P (c ≫ f.arrow) s) :
    𝒩.IsChainSup P (q ≫ f.arrow) s := fun T w z => by
  rw [hs]
  constructor
  · intro k S e n
    exact h.le_of_upper hact hQ f hb' sound (e ≫ w) (e ≫ z) (fun V d m => by
      have k' := k (d ≫ e) m
      simpa only [Category.assoc] using k') n
  · intro k S e n
    obtain ⟨V, d, hd, j, hj⟩ := h.reaches hact hQ hb hc sound complete n (e ≫ w)
    refine P.reflect d ?_
    have k₁ := f.map_rel hj
    have k₂ := k (d ≫ e) j
    simp only [Category.assoc] at k₁ k₂ ⊢
    exact P.trans k₁ k₂

end IsRun

end NumeralObject

end EffectiveDomainTheory
