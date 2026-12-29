import EffectiveDomainTheory.Foundations.NumeralObjects
import EffectiveDomainTheory.Foundations.DecidableLogic

/-!
# Finite subsets (§30)

The finite data of §30 are finite partial graphs `N ⇀ N` and finite subsets of `N`. With a
natural numbers object both are finite subsets in the sense of Kuratowski. For an object `X`,
the codes `A : P X` reachable from `∅` in `n` steps of adjoining one element form

  `reach(0) = {∅}`,  `reach(n + 1) = {A ∪ {x} | A ∈ reach(n), x ∈ X}`

(`FinitePower.reach`, by iteration in `P(P X)`). The finite subsets are `⋃ₙ reach(n)`
(`FinitePower.finite`). The empty set is finite and adjoining an element preserves finiteness.
Finite subsets satisfy induction on `∅` and `A ∪ {x}` (`FinitePower.induction`).

Disjunction is the impredicative one of `Truth.disj`, so no coproducts are assumed.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T X : C}

omit [Regular C] [MonoidalClosed C] in
theorem factors_graph_id (a b : T ⟶ X) : (graph (𝟙 X)).Factors (lift a b) ↔ a = b := by
  rw [graph, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k ≫ lift (𝟙 X) (𝟙 X) : T ⟶ X ⊗ X) = lift a b := hk
    have h₁ := congrArg (· ≫ fst X X) hk'
    have h₂ := congrArg (· ≫ snd X X) hk'
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    rw [← h₁, ← h₂]
  · rintro rfl
    exact ⟨a, show a ≫ lift (𝟙 _) (𝟙 _) = _ by rw [comp_lift, Category.comp_id]⟩

namespace FinitePower

/-! ## Membership in codes -/

variable (ρ) in
/-- Membership `x ∈ A` of a generalized element in a code `A : P X`. -/
abbrev Mem (x : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) : Prop :=
  Family.Holds (Family.universal ρ X) x A

theorem mem_classify (F : Subobject (X ⊗ Γ)) (x : T ⟶ X) (e : T ⟶ Γ) :
    Mem ρ x (e ≫ classify ρ F) ↔ Family.Holds F x e := by
  change Family.Holds (Family.universal ρ X) x (e ≫ classify ρ F) ↔ _
  rw [← Family.holds_changeParam, Family.universal_classify]

theorem Mem.reindex {x : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X} (h : Mem ρ x A) (e : S ⟶ T) :
    Mem ρ (e ≫ x) (e ≫ A) :=
  Family.reindex e h

/-- Codes are determined by their members. -/
theorem ext {A B : T ⟶ Power (Ω := Ω) X}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), Mem ρ x (e ≫ A) ↔ Mem ρ x (e ≫ B)) : A = B := by
  apply (powerEquiv ρ X T).injective
  change family ρ A = family ρ B
  rw [← Family.universal_at, ← Family.universal_at]
  apply eq_of_holds
  intro S y
  have hy : y = lift (y ≫ fst X T) (y ≫ snd X T) := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  rw [hy]
  change Family.Holds _ _ _ ↔ Family.Holds _ _ _
  rw [Family.holds_changeParam, Family.holds_changeParam]
  exact h _ _

/-! ## The empty code and adjoining an element -/

variable (ρ X) in
/-- The empty subset `∅ : 1 → P X`. -/
def empty : 𝟙_ C ⟶ Power (Ω := Ω) X := classify ρ (Truth.falsum ρ (X ⊗ 𝟙_ C))

theorem mem_empty (x : T ⟶ X) (e : T ⟶ 𝟙_ C) :
    Mem ρ x (e ≫ empty ρ X) ↔ Truth.Degenerate ρ T := by
  rw [empty, mem_classify]
  exact Truth.holds_falsum ρ _

/-- `y ∈ A`, in the context `(A, x)`. -/
private abbrev memLeft (ρ : SubobjectRepresentableBy Ω) (X : C) :
    Subobject (X ⊗ (Power (Ω := Ω) X ⊗ X)) :=
  pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Family.universal ρ X)

/-- `y = x`, in the context `(A, x)`. -/
private abbrev eqRight (X : C) : Subobject (X ⊗ (Power (Ω := Ω) X ⊗ X)) :=
  pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (graph (𝟙 X))

variable (ρ X) in
/-- `A ∪ {x}`, the code of `y ∈ A ∨ y = x`. -/
def adjoin : Power (Ω := Ω) X ⊗ X ⟶ Power (Ω := Ω) X :=
  classify ρ (Truth.disj ρ (memLeft ρ X) (eqRight X))

private theorem factors_memLeft (y : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    (memLeft ρ X).Factors (lift y (lift A x)) ↔ Mem ρ y A := by
  simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc]

private theorem factors_eqRight (y : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    (eqRight X).Factors (lift y (lift A x)) ↔ y = x := by
  simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  exact factors_graph_id y x

theorem mem_adjoin_iff (y : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    Mem ρ y (lift A x ≫ adjoin ρ X) ↔
      (Truth.disj ρ (memLeft ρ X) (eqRight X)).Factors (lift y (lift A x)) := by
  rw [adjoin, mem_classify]

theorem mem_adjoin_of_mem {y : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X} (x : T ⟶ X) (h : Mem ρ y A) :
    Mem ρ y (lift A x ≫ adjoin ρ X) :=
  (mem_adjoin_iff y A x).mpr (Truth.disj_inl _ ((factors_memLeft y A x).mpr h))

theorem mem_adjoin_self (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    Mem ρ x (lift A x ≫ adjoin ρ X) :=
  (mem_adjoin_iff x A x).mpr (Truth.disj_inr _ ((factors_eqRight x A x).mpr rfl))

/-- Elimination of `y ∈ A ∪ {x}` into a predicate on the context. -/
theorem mem_adjoin_cases {y : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X} {x : T ⟶ X}
    (h : Mem ρ y (lift A x ≫ adjoin ρ X)) (R : Subobject T)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A) → R.Factors e)
    (h2 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ y = e ≫ x → R.Factors e) : R.Factors (𝟙 T) :=
  Truth.disj_elim ((mem_adjoin_iff y A x).mp h) R
    (fun S e he => h1 e ((factors_memLeft (e ≫ y) (e ≫ A) (e ≫ x)).mp (by
      rwa [comp_lift, comp_lift] at he)))
    (fun S e he => h2 e ((factors_eqRight (e ≫ y) (e ≫ A) (e ≫ x)).mp (by
      rwa [comp_lift, comp_lift] at he)))

/-- `[y ∈ A ∪ {x}] = [y ∈ A] ∨ [y = x]`, as predicates on the context. -/
theorem pull_mem_adjoin (y : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    pull (lift y (lift A x ≫ adjoin ρ X)) (Family.universal ρ X) =
      Truth.disj ρ (pull (lift y A) (Family.universal ρ X)) (pull (lift y x) (graph (𝟙 X))) := by
  apply eq_of_holds
  intro S e
  rw [holds_pull, comp_lift, ← Category.assoc, comp_lift]
  change Mem ρ (e ≫ y) (lift (e ≫ A) (e ≫ x) ≫ adjoin ρ X) ↔ _
  rw [mem_adjoin_iff, Truth.holds_disj, Truth.holds_disj]
  simp only [comp_lift, holds_pull, factors_graph_id, Category.assoc, lift_fst, lift_snd,
    lift_snd_assoc]

theorem comp_adjoin (e : S ⟶ T) (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    e ≫ lift A x ≫ adjoin ρ X = lift (e ≫ A) (e ≫ x) ≫ adjoin ρ X := by
  rw [← Category.assoc, comp_lift]

/-! ## Finitely many steps -/

/-- `B = ∅`, a family of codes with no parameter. -/
private abbrev initialFamily (ρ : SubobjectRepresentableBy Ω) (X : C) :
    Subobject (Power (Ω := Ω) X ⊗ 𝟙_ C) :=
  pull (lift (fst _ _) (snd _ _ ≫ empty ρ X)) (graph (𝟙 (Power (Ω := Ω) X)))

variable (ρ X) in
/-- `{∅} : 1 → P(P X)`. -/
def initial : 𝟙_ C ⟶ Power (Ω := Ω) (Power (Ω := Ω) X) := classify ρ (initialFamily ρ X)

theorem mem_initial (B : T ⟶ Power (Ω := Ω) X) (e : T ⟶ 𝟙_ C) :
    Mem ρ B (e ≫ initial ρ X) ↔ B = toUnit T ≫ empty ρ X := by
  rw [initial, mem_classify]
  change (initialFamily ρ X).Factors (lift B e) ↔ _
  simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc]
  rw [factors_graph_id, toUnit_unique e (toUnit T)]

/-- `A ∈ 𝒜 ∧ A ∪ {x} = B`, in the variables `((A, x), (B, 𝒜))`. -/
private abbrev stepBody (ρ : SubobjectRepresentableBy Ω) (X : C) :
    Subobject ((Power (Ω := Ω) X ⊗ X) ⊗
      (Power (Ω := Ω) X ⊗ Power (Ω := Ω) (Power (Ω := Ω) X))) :=
  pull (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)) (Family.universal ρ (Power (Ω := Ω) X)) ⊓
    pull (lift (fst _ _ ≫ adjoin ρ X) (snd _ _ ≫ fst _ _)) (graph (𝟙 (Power (Ω := Ω) X)))

variable (ρ X) in
/-- `𝒜 ↦ {A ∪ {x} | A ∈ 𝒜, x ∈ X}`. -/
def step : Power (Ω := Ω) (Power (Ω := Ω) X) ⟶ Power (Ω := Ω) (Power (Ω := Ω) X) :=
  classify ρ (existsOn (Power (Ω := Ω) X ⊗ X) (stepBody ρ X))

theorem mem_step (B : T ⟶ Power (Ω := Ω) X) (𝒜 : T ⟶ Power (Ω := Ω) (Power (Ω := Ω) X)) :
    Mem ρ B (𝒜 ≫ step ρ X) ↔ Locally T (fun S e => ∃ (A : S ⟶ Power (Ω := Ω) X) (x : S ⟶ X),
      Mem ρ A (e ≫ 𝒜) ∧ lift A x ≫ adjoin ρ X = e ≫ B) := by
  rw [step, mem_classify]
  change (existsOn _ (stepBody ρ X)).Factors (lift B 𝒜) ↔ _
  rw [holds_existsOn]
  constructor
  · refine fun h => h.map fun S e ⟨a, ha⟩ => ⟨a ≫ fst _ _, a ≫ snd _ _, ?_⟩
    rw [holds_inf, holds_pull, holds_pull] at ha
    simp only [comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd] at ha
    refine ⟨ha.1, ?_⟩
    have k := (factors_graph_id _ _).mp ha.2
    rw [← k, ← comp_lift, lift_fst_snd, Category.comp_id]
  · refine fun h => h.map fun S e ⟨A, x, hA, hB⟩ => ⟨lift A x, ?_⟩
    rw [holds_inf, holds_pull, holds_pull]
    simp only [comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
    exact ⟨hA, (factors_graph_id _ _).mpr hB⟩

variable (𝒩 : NumeralObject C)

variable (ρ X) in
/-- `reach(n)`: the codes obtained from `∅` by adjoining `n` elements. -/
def reach : 𝒩.N ⟶ Power (Ω := Ω) (Power (Ω := Ω) X) :=
  lift (𝟙 _) (toUnit _) ≫ 𝒩.iter (initial ρ X) (step ρ X)

theorem comp_reach (m : T ⟶ 𝒩.N) :
    m ≫ reach ρ X 𝒩 = lift m (toUnit T) ≫ 𝒩.iter (initial ρ X) (step ρ X) := by
  rw [reach, ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit]

theorem reach_zero (T : C) : 𝒩.zeroAt T ≫ reach ρ X 𝒩 = toUnit T ≫ initial ρ X := by
  rw [comp_reach, NumeralObject.iter_zero]

theorem reach_succ (n : T ⟶ 𝒩.N) :
    (n ≫ 𝒩.succ) ≫ reach ρ X 𝒩 = n ≫ reach ρ X 𝒩 ≫ step ρ X := by
  rw [comp_reach, NumeralObject.iter_succ, ← Category.assoc n, comp_reach, Category.assoc]

theorem mem_reach_zero (A : T ⟶ Power (Ω := Ω) X) :
    Mem ρ A (𝒩.zeroAt T ≫ reach ρ X 𝒩) ↔ A = toUnit T ≫ empty ρ X := by
  rw [reach_zero, mem_initial]

theorem mem_reach_succ (A : T ⟶ Power (Ω := Ω) X) (n : T ⟶ 𝒩.N) :
    Mem ρ A ((n ≫ 𝒩.succ) ≫ reach ρ X 𝒩) ↔ Locally T (fun S e =>
      ∃ (B : S ⟶ Power (Ω := Ω) X) (x : S ⟶ X),
        Mem ρ B (e ≫ n ≫ reach ρ X 𝒩) ∧ lift B x ≫ adjoin ρ X = e ≫ A) := by
  rw [reach_succ, ← Category.assoc, mem_step]

/-! ## Finite subsets -/

variable (ρ X) in
/-- The finite subsets `⋃ₙ reach(n) ⊆ P X`. -/
def finite : Subobject (Power (Ω := Ω) X) :=
  existsOn 𝒩.N (pull (lift (snd _ _) (fst _ _ ≫ reach ρ X 𝒩))
    (Family.universal ρ (Power (Ω := Ω) X)))

theorem factors_finite (A : T ⟶ Power (Ω := Ω) X) :
    (finite ρ X 𝒩).Factors A ↔
      Locally T (fun S e => ∃ n : S ⟶ 𝒩.N, Mem ρ (e ≫ A) (n ≫ reach ρ X 𝒩)) := by
  rw [finite, holds_existsOn]
  simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd]

theorem finite_of_mem_reach {A : T ⟶ Power (Ω := Ω) X} {n : T ⟶ 𝒩.N}
    (h : Mem ρ A (n ≫ reach ρ X 𝒩)) : (finite ρ X 𝒩).Factors A :=
  (factors_finite 𝒩 A).mpr (Locally.here ⟨n, by rwa [Category.id_comp]⟩)

theorem empty_finite (T : C) : (finite ρ X 𝒩).Factors (toUnit T ≫ empty ρ X) :=
  finite_of_mem_reach 𝒩 (n := 𝒩.zeroAt T) ((mem_reach_zero 𝒩 _).mpr rfl)

theorem adjoin_finite {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A)
    (x : T ⟶ X) : (finite ρ X 𝒩).Factors (lift A x ≫ adjoin ρ X) := by
  apply (locally_holds_iff _ _).mp
  refine ((factors_finite 𝒩 A).mp hA).map fun S e ⟨n, hn⟩ => ?_
  rw [comp_adjoin]
  apply finite_of_mem_reach 𝒩 (n := n ≫ 𝒩.succ)
  rw [mem_reach_succ]
  exact Locally.here ⟨e ≫ A, e ≫ x, by rwa [Category.id_comp], by rw [Category.id_comp]⟩

/-- **Induction on finite subsets**: a predicate holding of `∅` and preserved by adjoining an
element holds of every finite subset. -/
theorem induction (R : Subobject (Power (Ω := Ω) X ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), R.Factors (lift (toUnit T ≫ empty ρ X) γ))
    (hs : ∀ ⦃T : C⦄ (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) (γ : T ⟶ Γ),
      (finite ρ X 𝒩).Factors A → R.Factors (lift A γ) →
        R.Factors (lift (lift A x ≫ adjoin ρ X) γ))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (γ : T ⟶ Γ) :
    R.Factors (lift A γ) := by
  -- `Q(n, γ) ⇔ ∀A [A ∈ reach(n) ⇒ R(A, γ)]`.
  let Q : Subobject (𝒩.N ⊗ Γ) := forallOn ρ (Power (Ω := Ω) X)
    (implies ρ (pull (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ reach ρ X 𝒩))
        (Family.universal ρ (Power (Ω := Ω) X)))
      (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) R))
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ), Q.Factors (lift n γ) ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (A : S ⟶ Power (Ω := Ω) X),
        Mem ρ A (e ≫ n ≫ reach ρ X 𝒩) → R.Factors (lift A (e ≫ γ)) := by
    intro T n γ
    simp only [Q, holds_forallOn, holds_implies, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_fst_assoc, lift_snd_assoc, Category.assoc]
    constructor
    · intro h S e A hA
      simpa only [Category.id_comp] using h e A (𝟙 S) (by simpa only [Category.id_comp] using hA)
    · intro h S e A S' d hd
      have k := h (d ≫ e) (d ≫ A) (by simpa only [Category.assoc] using hd)
      simpa only [Category.assoc] using k
  have hall : ∀ {T' : C} (n : T' ⟶ 𝒩.N) (γ' : T' ⟶ Γ), Q.Factors (lift n γ') := fun n γ' =>
    𝒩.induction Q
    (fun T γ => (hQ _ γ).mpr fun S e A hA => by
      rw [← Category.assoc, 𝒩.comp_zeroAt, mem_reach_zero] at hA
      rw [hA]
      exact h0 _)
    (fun T n γ hn => (hQ _ γ).mpr fun S e A hA => by
      rw [← Category.assoc (e) (n ≫ 𝒩.succ), ← Category.assoc e n, mem_reach_succ] at hA
      apply (locally_holds_iff R _).mp
      refine hA.map fun S' d ⟨B, x, hB, hBA⟩ => ?_
      have hR := (hQ n γ).mp hn (d ≫ e) B (by simpa only [Category.assoc] using hB)
      have k := hs B x (d ≫ e ≫ γ)
        (finite_of_mem_reach 𝒩 (n := d ≫ e ≫ n) (by simpa only [Category.assoc] using hB))
        (by simpa only [Category.assoc] using hR)
      rw [hBA] at k
      rw [comp_lift]
      exact k) n γ'
  apply (locally_holds_iff R _).mp
  refine ((factors_finite 𝒩 A).mp hA).map fun S e ⟨n, hn⟩ => ?_
  have k := (hQ n (e ≫ γ)).mp (hall n (e ≫ γ)) (𝟙 S) (e ≫ A) (by rwa [Category.id_comp])
  rw [comp_lift]
  simpa only [Category.id_comp] using k

end FinitePower

end EffectiveDomainTheory
