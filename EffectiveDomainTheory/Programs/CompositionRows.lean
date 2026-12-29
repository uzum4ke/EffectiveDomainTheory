import EffectiveDomainTheory.PartialFunctions.CompositionMatrix
import EffectiveDomainTheory.Foundations.NumeralSearch

/-!
# The rows of the composition matrix are principal ideals (display (41.4))

*Display (41.4).* "For finite graphs `a, b, c`, the matrix `M((a, b), c) ⇔ c ⊆ a ∘ b` is
decidable. Each row is a principal ideal of finite graphs, and the matrix is monotone in both
input graphs."

The composite `a ∘ b` of two finite graphs is a finite graph. Its code is the comprehension
`{p | ∃k [(p₁, k) ∈ a ∧ (k, p₂) ∈ b]}` (`FunctionObject.relComp`). It is finite by induction on
`a`: `∅ ∘ b = ∅`, and `(a ∪ {x}) ∘ b = (a ∘ b) ∪ fan(x, b)`, where
`fan(x, b) = {(x₁, q) | (x₂, q) ∈ b}` is finite by induction on `b`, deciding `x₂ = y₁` at each
adjoined pair `y`. The composite of functional codes is functional.

* `FunctionObject.compGraph`: `(a, b) ↦ a ∘ b`, a map `G × G → G`.
* `FunctionObject.factors_compMatrix_iff`: `M((a, b), c) ⇔ c ⊆ a ∘ b`.
* `FunctionObject.compMatrix_row_principal`: **each row is the principal ideal** `↓(a ∘ b)`
  of finite graphs (`Ideal.yoneda`).
* `FunctionObject.compMatrix_mono`: **the matrix is monotone in both input graphs**, since each
  step `K(p, (a, b))` is (`stepFamily_mono`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {Γ S T : C}

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

/-! ## Codes of composites and fans -/

variable (ρ) in
/-- `{(p, (A, B)) | ∃k [(p₁, k) ∈ A ∧ (k, p₂) ∈ B]}`. -/
def relCompFamily :
    Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N))) :=
  existsOn 𝒩.N
    (pull (lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _ ≫ fst _ _))
        (Family.universal ρ (𝒩.N ⊗ 𝒩.N)) ⊓
      pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _ ≫ snd _ _))
        (Family.universal ρ (𝒩.N ⊗ 𝒩.N)))

variable (ρ) in
/-- The code of the relational composite `A ∘ B = {p | ∃k [(p₁, k) ∈ A ∧ (k, p₂) ∈ B]}`. -/
def relComp :
    Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
  classify ρ (relCompFamily ρ 𝒩)

theorem mem_relComp (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    Mem ρ p (lift A B ≫ relComp ρ 𝒩) ↔ Locally T (fun S e => ∃ k : S ⟶ 𝒩.N,
      Mem ρ (lift (e ≫ p ≫ fst _ _) k) (e ≫ A) ∧ Mem ρ (lift k (e ≫ p ≫ snd _ _)) (e ≫ B)) := by
  rw [relComp, mem_classify]
  change (relCompFamily ρ 𝒩).Factors (lift p (lift A B)) ↔ _
  rw [relCompFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_fst_assoc, lift_snd_assoc,
    lift_snd, Category.assoc]

theorem comp_relComp (e : S ⟶ T) (A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    e ≫ lift A B ≫ relComp ρ 𝒩 = lift (e ≫ A) (e ≫ B) ≫ relComp ρ 𝒩 := by
  rw [← Category.assoc, comp_lift]

variable (ρ) in
/-- `{(p, (x, B)) | p₁ = x₁ ∧ (x₂, p₂) ∈ B}`. -/
def fanFamily : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N))) :=
  pull (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _)) (InternalLogic.graph (𝟙 𝒩.N)) ⊓
    pull (lift (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
      (Family.universal ρ (𝒩.N ⊗ 𝒩.N))

variable (ρ) in
/-- The code of `fan(x, B) = {(x₁, q) | (x₂, q) ∈ B}`. -/
def fan : (𝒩.N ⊗ 𝒩.N) ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
  classify ρ (fanFamily ρ 𝒩)

theorem mem_fan (p x : T ⟶ 𝒩.N ⊗ 𝒩.N) (B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    Mem ρ p (lift x B ≫ fan ρ 𝒩) ↔
      p ≫ fst _ _ = x ≫ fst _ _ ∧ Mem ρ (lift (x ≫ snd _ _) (p ≫ snd _ _)) B := by
  rw [fan, mem_classify]
  change (fanFamily ρ 𝒩).Factors (lift p (lift x B)) ↔ _
  rw [fanFamily, holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, factors_graph_id]
  simp only [comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd]

theorem comp_fan (e : S ⟶ T) (x : T ⟶ 𝒩.N ⊗ 𝒩.N) (B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    e ≫ lift x B ≫ fan ρ 𝒩 = lift (e ≫ x) (e ≫ B) ≫ fan ρ 𝒩 := by
  rw [← Category.assoc, comp_lift]

/-! ## Case analysis on memberships -/

private theorem mem_of_adjoin_cases {X Z : C} {y x : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X}
    (h : Mem ρ y (lift A x ≫ adjoin ρ X)) {z : T ⟶ Z} {B : T ⟶ Power (Ω := Ω) Z}
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A) → Mem ρ (e ≫ z) (e ≫ B))
    (h2 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ y = e ≫ x → Mem ρ (e ≫ z) (e ≫ B)) : Mem ρ z B := by
  have k := mem_adjoin_cases h (pull (lift z B) (Family.universal ρ Z))
    (fun S e he => (holds_pull ..).mpr (by rw [comp_lift]; exact h1 e he))
    (fun S e he => (holds_pull ..).mpr (by rw [comp_lift]; exact h2 e he))
  rwa [holds_pull, Category.id_comp] at k

private theorem mem_of_union_cases {X Z : C} {y : T ⟶ X} {A A' : T ⟶ Power (Ω := Ω) X}
    (h : Mem ρ y (lift A A' ≫ union ρ X)) {z : T ⟶ Z} {B : T ⟶ Power (Ω := Ω) Z}
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A) → Mem ρ (e ≫ z) (e ≫ B))
    (h2 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A') → Mem ρ (e ≫ z) (e ≫ B)) :
    Mem ρ z B := by
  have k := mem_union_cases h (pull (lift z B) (Family.universal ρ Z))
    (fun S e he => (holds_pull ..).mpr (by rw [comp_lift]; exact h1 e he))
    (fun S e he => (holds_pull ..).mpr (by rw [comp_lift]; exact h2 e he))
  rwa [holds_pull, Category.id_comp] at k

private theorem mem_of_locally_code {X : C} {z : T ⟶ X} {B : T ⟶ Power (Ω := Ω) X}
    (h : Locally T (fun _ e => Mem ρ (e ≫ z) (e ≫ B))) : Mem ρ z B := by
  obtain ⟨S, e, he, h⟩ := h
  exact holds_of_cover e (by rw [comp_lift]; exact h)

/-! ## Fans -/

theorem fan_empty (x : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    lift x (toUnit T ≫ empty ρ (𝒩.N ⊗ 𝒩.N)) ≫ fan ρ 𝒩 = toUnit T ≫ empty ρ (𝒩.N ⊗ 𝒩.N) := by
  refine FinitePower.ext (ρ := ρ) fun S e q => ?_
  rw [comp_fan, mem_fan, ← Category.assoc e (toUnit T), mem_empty, mem_empty]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨FiniteSums.eq_of_degenerate h _ _, h⟩⟩

theorem mem_fan_adjoin_eq {x y q : T ⟶ 𝒩.N ⊗ 𝒩.N} {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (h : x ≫ snd _ _ = y ≫ fst _ _) :
    Mem ρ q (lift x (lift B y ≫ adjoin ρ _) ≫ fan ρ 𝒩) ↔
      Mem ρ q (lift (lift x B ≫ fan ρ 𝒩) (lift (x ≫ fst _ _) (y ≫ snd _ _)) ≫ adjoin ρ _) := by
  constructor
  · intro hq
    obtain ⟨hq₁, hq₂⟩ := (mem_fan 𝒩 _ _ _).mp hq
    refine mem_of_adjoin_cases hq₂ (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_adjoin]
      apply mem_adjoin_of_mem
      rw [comp_fan, mem_fan]
      refine ⟨by simp only [Category.assoc, hq₁], ?_⟩
      simpa only [comp_lift, Category.assoc] using he
    · rw [comp_adjoin]
      have hs := congrArg (· ≫ snd _ _) he
      simp only [comp_lift, Category.assoc, lift_snd] at hs
      have hq : e ≫ q = e ≫ lift (x ≫ fst _ _) (y ≫ snd _ _) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp only [Category.assoc, lift_fst, hq₁])
          (by simp only [Category.assoc, lift_snd]; exact hs)
      rw [hq]
      exact mem_adjoin_self _ _
  · intro hq
    refine mem_of_adjoin_cases hq (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_fan, mem_fan] at he
      rw [comp_fan, comp_adjoin, mem_fan]
      exact ⟨he.1, mem_adjoin_of_mem _ he.2⟩
    · rw [comp_fan, comp_adjoin, mem_fan, he]
      refine ⟨by simp only [Category.assoc, lift_fst], ?_⟩
      have hp : lift ((e ≫ x) ≫ snd _ _) ((e ≫ lift (x ≫ fst _ _) (y ≫ snd _ _)) ≫ snd _ _) =
          e ≫ y :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp only [lift_fst, Category.assoc, h])
          (by simp only [lift_snd, Category.assoc])
      rw [hp]
      exact mem_adjoin_self _ _

theorem mem_fan_adjoin_ne {x y q : T ⟶ 𝒩.N ⊗ 𝒩.N} {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (h : (Truth.neg ρ (InternalLogic.graph (𝟙 𝒩.N))).Factors (lift (x ≫ snd _ _) (y ≫ fst _ _))) :
    Mem ρ q (lift x (lift B y ≫ adjoin ρ _) ≫ fan ρ 𝒩) ↔ Mem ρ q (lift x B ≫ fan ρ 𝒩) := by
  constructor
  · intro hq
    obtain ⟨hq₁, hq₂⟩ := (mem_fan 𝒩 _ _ _).mp hq
    refine mem_of_adjoin_cases hq₂ (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_fan, mem_fan]
      refine ⟨by simp only [Category.assoc, hq₁], ?_⟩
      simpa only [comp_lift, Category.assoc] using he
    · have hf := congrArg (· ≫ fst _ _) he
      simp only [comp_lift, Category.assoc, lift_fst] at hf
      refine (Truth.degenerate_of_neg (holds_precomp h e) ?_).factors _ _
      rw [comp_lift, factors_graph_id]
      simpa only [Category.assoc] using hf
  · intro hq
    obtain ⟨hq₁, hq₂⟩ := (mem_fan 𝒩 _ _ _).mp hq
    exact (mem_fan 𝒩 _ _ _).mpr ⟨hq₁, mem_adjoin_of_mem _ hq₂⟩

theorem fan_adjoin_eq (x y : T ⟶ 𝒩.N ⊗ 𝒩.N) (B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N))
    (h : x ≫ snd _ _ = y ≫ fst _ _) :
    lift x (lift B y ≫ adjoin ρ _) ≫ fan ρ 𝒩 =
      lift (lift x B ≫ fan ρ 𝒩) (lift (x ≫ fst _ _) (y ≫ snd _ _)) ≫ adjoin ρ _ :=
  FinitePower.ext (ρ := ρ) fun S e q => by
    simpa only [comp_fan, comp_adjoin, comp_lift, Category.assoc] using
      mem_fan_adjoin_eq 𝒩 (q := q) (x := e ≫ x) (y := e ≫ y) (B := e ≫ B)
        (by simp only [Category.assoc, h])

theorem fan_adjoin_ne (x y : T ⟶ 𝒩.N ⊗ 𝒩.N) (B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N))
    (h : (Truth.neg ρ (InternalLogic.graph (𝟙 𝒩.N))).Factors (lift (x ≫ snd _ _) (y ≫ fst _ _))) :
    lift x (lift B y ≫ adjoin ρ _) ≫ fan ρ 𝒩 = lift x B ≫ fan ρ 𝒩 :=
  FinitePower.ext (ρ := ρ) fun S e q => by
    have h' := holds_precomp h e
    rw [comp_lift] at h'
    simpa only [comp_fan, comp_adjoin, comp_lift, Category.assoc] using
      mem_fan_adjoin_ne 𝒩 (q := q) (x := e ≫ x) (y := e ≫ y) (B := e ≫ B)
        (by simpa only [Category.assoc] using h')

theorem fan_finite {x : T ⟶ 𝒩.N ⊗ 𝒩.N} {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hB : (finite ρ _ 𝒩).Factors B) : (finite ρ _ 𝒩).Factors (lift x B ≫ fan ρ 𝒩) := by
  let R : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ (𝒩.N ⊗ 𝒩.N)) :=
    pull (lift (snd _ _) (fst _ _) ≫ fan ρ 𝒩) (finite ρ _ 𝒩)
  have hR : ∀ {T : C} (B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) (x : T ⟶ 𝒩.N ⊗ 𝒩.N),
      R.Factors (lift B x) ↔ (finite ρ _ 𝒩).Factors (lift x B ≫ fan ρ 𝒩) := by
    intro T B x
    rw [holds_pull, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  refine (hR B x).mp (FinitePower.induction 𝒩 R (fun T γ => ?_) (fun T A y γ _ hA => ?_) hB x)
  · rw [hR, fan_empty]
    exact empty_finite 𝒩 T
  · rw [hR] at hA ⊢
    refine Truth.IsDecidable.by_cases (FiniteGraph.isDecidable_eqN (ρ := ρ) 𝒩)
      (lift (γ ≫ snd _ _) (y ≫ fst _ _))
      (R := finite ρ _ 𝒩) (w := lift γ (lift A y ≫ adjoin ρ _) ≫ fan ρ 𝒩)
      (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_lift, factors_graph_id] at he
      rw [comp_fan, comp_adjoin, fan_adjoin_eq 𝒩 _ _ _ (by simpa only [Category.assoc] using he)]
      exact adjoin_finite 𝒩 (by rw [← comp_fan]; exact holds_precomp hA e) _
    · rw [comp_lift] at he
      rw [comp_fan, comp_adjoin, fan_adjoin_ne 𝒩 _ _ _ (by simpa only [Category.assoc] using he),
        ← comp_fan]
      exact holds_precomp hA e

/-! ## Finiteness and functionality of composites -/

theorem relComp_empty (B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    lift (toUnit T ≫ empty ρ (𝒩.N ⊗ 𝒩.N)) B ≫ relComp ρ 𝒩 = toUnit T ≫ empty ρ (𝒩.N ⊗ 𝒩.N) := by
  refine FinitePower.ext (ρ := ρ) fun S e q => ?_
  rw [comp_relComp, mem_relComp, ← Category.assoc e (toUnit T), mem_empty]
  constructor
  · intro h
    exact Truth.Degenerate.of_locally (h.map fun S' d ⟨k, hk, _⟩ => by
      rwa [← Category.assoc d, ← Category.assoc d, mem_empty] at hk)
  · intro h
    obtain ⟨k⟩ := FiniteSums.exists_hom_of_degenerate h 𝒩.N
    exact Locally.here ⟨k, h.factors _ _, h.factors _ _⟩

theorem mem_relComp_adjoin {q x : T ⟶ 𝒩.N ⊗ 𝒩.N} {A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} :
    Mem ρ q (lift (lift A x ≫ adjoin ρ _) B ≫ relComp ρ 𝒩) ↔
      Mem ρ q (lift (lift A B ≫ relComp ρ 𝒩) (lift x B ≫ fan ρ 𝒩) ≫ union ρ _) := by
  constructor
  · intro hq
    refine mem_of_locally_code (((mem_relComp 𝒩 _ _ _).mp hq).map fun S e ⟨k, h1, h2⟩ => ?_)
    rw [comp_adjoin] at h1
    refine mem_of_adjoin_cases h1 (fun S' d hd => ?_) (fun S' d hd => ?_)
    · simp only [comp_union, comp_relComp, comp_fan]
      apply mem_union_left
      rw [mem_relComp]
      have h2' := Mem.reindex h2 d
      rw [comp_lift] at hd h2'
      exact Locally.here ⟨d ≫ k, by simpa only [Category.id_comp, Category.assoc] using hd,
        by simpa only [Category.id_comp, Category.assoc] using h2'⟩
    · simp only [comp_union, comp_relComp, comp_fan]
      apply mem_union_right
      rw [mem_fan]
      have hf := congrArg (· ≫ fst _ _) hd
      have hs := congrArg (· ≫ snd _ _) hd
      simp only [comp_lift, Category.assoc, lift_fst, lift_snd] at hf hs
      have h2' := Mem.reindex h2 d
      rw [comp_lift, hs] at h2'
      exact ⟨by simpa only [Category.assoc] using hf, by simpa only [Category.assoc] using h2'⟩
  · intro hq
    refine mem_of_union_cases hq (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_relComp, mem_relComp] at he
      rw [comp_relComp, mem_relComp]
      refine he.map fun S' d ⟨k, h1, h2⟩ => ⟨k, ?_, h2⟩
      simp only [comp_adjoin]
      exact mem_adjoin_of_mem _ h1
    · rw [comp_fan, mem_fan] at he
      rw [comp_relComp, mem_relComp]
      refine Locally.here ⟨(e ≫ x) ≫ snd _ _, ?_, by simpa only [Category.id_comp] using he.2⟩
      simp only [Category.id_comp, comp_adjoin]
      have hp : lift ((e ≫ q) ≫ fst _ _) ((e ≫ x) ≫ snd _ _) = e ≫ x :=
        CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, he.1]) (by rw [lift_snd])
      rw [hp]
      exact mem_adjoin_self _ _

theorem relComp_adjoin (A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) (x : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    lift (lift A x ≫ adjoin ρ _) B ≫ relComp ρ 𝒩 =
      lift (lift A B ≫ relComp ρ 𝒩) (lift x B ≫ fan ρ 𝒩) ≫ union ρ _ :=
  FinitePower.ext (ρ := ρ) fun S e q => by
    simpa only [comp_relComp, comp_adjoin, comp_union, comp_fan] using
      mem_relComp_adjoin 𝒩 (q := q) (x := e ≫ x) (A := e ≫ A) (B := e ≫ B)

/-- The composite of finite codes is finite. -/
theorem relComp_finite {A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (hA : (finite ρ _ 𝒩).Factors A)
    (hB : (finite ρ _ 𝒩).Factors B) : (finite ρ _ 𝒩).Factors (lift A B ≫ relComp ρ 𝒩) := by
  let R : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :=
    implies ρ (pull (snd _ _) (finite ρ _ 𝒩)) (pull (relComp ρ 𝒩) (finite ρ _ 𝒩))
  have hR : ∀ {T : C} (A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)),
      R.Factors (lift A B) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T), (finite ρ _ 𝒩).Factors (e ≫ B) →
        (finite ρ _ 𝒩).Factors (lift (e ≫ A) (e ≫ B) ≫ relComp ρ 𝒩) := by
    intro T A B
    simp only [R, holds_implies, holds_pull, lift_snd, comp_lift]
  have k := FinitePower.induction 𝒩 R (fun T γ => ?_) (fun T A y γ _ hA => ?_) hA B
  · simpa only [Category.id_comp] using (hR A B).mp k (𝟙 T) (by rwa [Category.id_comp])
  · refine (hR _ γ).mpr fun S e _ => ?_
    rw [← Category.assoc e (toUnit T), comp_toUnit, relComp_empty]
    exact empty_finite 𝒩 S
  · refine (hR _ γ).mpr fun S e he => ?_
    rw [← Category.assoc, comp_lift, relComp_adjoin]
    exact union_finite 𝒩 ((hR A γ).mp hA e he) (fan_finite 𝒩 he)

/-- The composite of functional codes is functional. -/
theorem relComp_functional {A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (hA : IsFunctional ρ 𝒩 A)
    (hB : IsFunctional ρ 𝒩 B) : IsFunctional ρ 𝒩 (lift A B ≫ relComp ρ 𝒩) := by
  intro S e p q hp hq h₁
  suffices (equalizerSubobject (q ≫ snd _ _) (p ≫ snd _ _)).Factors (𝟙 S) by
    rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at this
  rw [comp_relComp, mem_relComp] at hp
  obtain ⟨S₁, d₁, hd₁, k, hk1, hk2⟩ := hp
  apply holds_of_cover d₁
  have hq' := Mem.reindex hq d₁
  rw [comp_relComp, comp_relComp, mem_relComp] at hq'
  obtain ⟨S₂, d₂, hd₂, k', hk1', hk2'⟩ := hq'
  apply holds_of_cover d₂
  rw [equalizerSubobject_factors_iff]
  have hk1d := Mem.reindex hk1 d₂
  have hk2d := Mem.reindex hk2 d₂
  rw [comp_lift] at hk1d hk2d
  have e₁ : k' = d₂ ≫ k := by
    have := hA (d₂ ≫ d₁ ≫ e) (lift (d₂ ≫ d₁ ≫ p ≫ fst _ _) (d₂ ≫ k))
      (lift (d₂ ≫ d₁ ≫ q ≫ fst _ _) k') (by simpa only [Category.assoc] using hk1d)
      (by simpa only [Category.assoc] using hk1')
      (by simp only [lift_fst, h₁])
    simpa only [lift_snd] using this
  have := hB (d₂ ≫ d₁ ≫ e) (lift (d₂ ≫ k) (d₂ ≫ d₁ ≫ p ≫ snd _ _))
    (lift k' (d₂ ≫ d₁ ≫ q ≫ snd _ _)) (by simpa only [Category.assoc] using hk2d)
    (by simpa only [Category.assoc] using hk2') (by simp only [lift_fst, e₁])
  simpa only [lift_snd, Category.assoc, Category.comp_id] using this

/-! ## The rows of the composition matrix -/

variable (ρ) in
/-- The composite graph `(a, b) ↦ a ∘ b`, a map `G × G → G`. -/
def compGraph : (witnessCat ρ 𝒩).carrier ⟶ (FiniteGraph.obj ρ 𝒩).carrier :=
  ofCode 𝒩 (A := lift (fst (FiniteGraph.obj ρ 𝒩).carrier (FiniteGraph.obj ρ 𝒩).carrier ≫
      code ρ 𝒩) (snd (FiniteGraph.obj ρ 𝒩).carrier (FiniteGraph.obj ρ 𝒩).carrier ≫ code ρ 𝒩) ≫
      relComp ρ 𝒩)
    (relComp_finite 𝒩 (code_finite 𝒩 _) (code_finite 𝒩 _))
    (relComp_functional 𝒩 (code_functional 𝒩 _) (code_functional 𝒩 _))

theorem compGraph_code :
    compGraph ρ 𝒩 ≫ code ρ 𝒩 =
      lift (fst (FiniteGraph.obj ρ 𝒩).carrier (FiniteGraph.obj ρ 𝒩).carrier ≫ code ρ 𝒩)
        (snd (FiniteGraph.obj ρ 𝒩).carrier (FiniteGraph.obj ρ 𝒩).carrier ≫ code ρ 𝒩) ≫
        relComp ρ 𝒩 :=
  ofCode_code 𝒩 _ _

/-- **Display (41.4)**: `M((a, b), c) ⇔ c ⊆ a ∘ b`. -/
theorem factors_compMatrix_iff (c : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (w : T ⟶ (witnessCat ρ 𝒩).carrier) :
    (compMatrix ρ 𝒩).Factors (lift c w) ↔
      (FiniteGraph.obj ρ 𝒩).relates c (w ≫ compGraph ρ 𝒩) := by
  rw [factors_compMatrix, relates_iff]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun p =>
    imp_congr_right fun _ => ?_
  rw [Category.assoc, compGraph_code, comp_relComp, comp_relComp, mem_relComp,
    factors_stepFamily]
  simp only [Category.assoc]

/-- **Display (41.4): each row is a principal ideal of finite graphs**, the principal ideal
`↓(a ∘ b)`. -/
theorem compMatrix_row_principal (c : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (w : T ⟶ (witnessCat ρ 𝒩).carrier) :
    (compMatrix ρ 𝒩).Factors (lift c w) ↔
      Ideal.Mem (FiniteGraph.obj ρ 𝒩) c
        ((w ≫ compGraph ρ 𝒩) ≫ (Ideal.yoneda (FiniteGraph.obj ρ 𝒩)).arrow) := by
  rw [Ideal.mem_yoneda, factors_compMatrix_iff]

/-- **Display (41.4): the matrix is monotone in both input graphs.** -/
theorem compMatrix_mono (c : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    {w w' : T ⟶ (witnessCat ρ 𝒩).carrier} (h : (witnessCat ρ 𝒩).relates w w')
    (hw : (compMatrix ρ 𝒩).Factors (lift c w)) : (compMatrix ρ 𝒩).Factors (lift c w') := by
  rw [factors_compMatrix] at hw ⊢
  exact fun S e p hp => stepFamily_mono 𝒩 p (OmegaCat.reindex _ e h) (hw e p hp)

end FunctionObject

end EffectiveDomainTheory
