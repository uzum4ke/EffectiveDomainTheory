import EffectiveDomainTheory.PartialFunctions.CompositionMatrix

/-!
# The composition matrix (41.4) is decidable (§41.2)

§41.2: "For finite graphs `a, b, c`, the matrix `M((a, b), c) ⇔ c ⊆ a ∘ b` (41.4) is decidable."

* `FinitePower.existsMem`: the bounded existential `∃x ∈ A. φ(x, γ)` over a code `A`. On finite
  subsets it is a finite disjunction. It is refuted at `∅`
  (`FinitePower.isDecidable_existsMem_empty`), and
  `∃x ∈ A ∪ {y}. φ ⇔ (∃x ∈ A. φ) ∨ φ(y)` (`FinitePower.pull_existsMem_adjoin`). So a finite
  disjunction of decidable predicates is decidable (`FinitePower.existsMem_decidable`).
* The intermediate value of `K(p, (a, b)) ⇔ ∃k [(p₁, k) ∈ a ∧ (k, p₂) ∈ b]` ranges over the
  pairs of the finite graph `a`: `K(p, (a, b)) ⇔ ∃q ∈ a [q₁ = p₁ ∧ (q₂, p₂) ∈ b]`
  (`FunctionObject.stepFamily_iff_existsMem`). So `K` is decidable
  (`FunctionObject.isDecidable_stepFamily`), with no overtness hypothesis.
* **(41.4) is decidable** (`FunctionObject.isDecidable_compMatrix`):
  `M(c, (a, b)) ⇔ ∀p ∈ c. K(p, (a, b))` is a finite conjunction of decidable predicates. That `M`
  computes composition is `FunctionObject.mem_comp_iff`.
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
variable {Γ S T X : C}

namespace FinitePower

/-! ## Bounded existential quantification -/

variable (ρ) in
/-- `∃x ∈ A. φ(x, γ)`, in the variables `(A, γ)`. -/
def existsMem (φ : Subobject (X ⊗ Γ)) : Subobject (Power (Ω := Ω) X ⊗ Γ) :=
  existsOn X (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Family.universal ρ X) ⊓
    pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) φ)

theorem holds_existsMem (φ : Subobject (X ⊗ Γ)) (A : T ⟶ Power (Ω := Ω) X) (γ : T ⟶ Γ) :
    (existsMem ρ φ).Factors (lift A γ) ↔
      Locally T (fun S e => ∃ x : S ⟶ X, Mem ρ x (e ≫ A) ∧ φ.Factors (lift x (e ≫ γ))) := by
  rw [existsMem, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc]

/-- `∃x ∈ ∅. φ` is refuted, hence decidable. -/
theorem isDecidable_existsMem_empty (φ : Subobject (X ⊗ Γ)) (γ : T ⟶ Γ) :
    Truth.IsDecidable ρ (pull (lift (toUnit T ≫ empty ρ X) γ) (existsMem ρ φ)) :=
  (Truth.isDecidable_iff _).mpr fun T' x r _ h0 => by
    simpa only [Category.id_comp] using h0 (𝟙 T') fun V d hd => by
      rw [holds_pull, comp_lift, holds_existsMem] at hd
      apply (Truth.holds_falsum ρ (𝟙 V)).mp
      apply (locally_holds_iff _ _).mp
      refine hd.map fun V' d' ⟨y, hy, _⟩ => ?_
      apply (Truth.holds_falsum ρ _).mpr
      simp only [← Category.assoc] at hy
      exact (mem_empty _ _).mp hy

/-- `∃x ∈ A ∪ {y}. φ ⇔ (∃x ∈ A. φ) ∨ φ(y)`. -/
theorem pull_existsMem_adjoin (φ : Subobject (X ⊗ Γ)) (A : T ⟶ Power (Ω := Ω) X) (y : T ⟶ X)
    (γ : T ⟶ Γ) :
    pull (lift (lift A y ≫ adjoin ρ X) γ) (existsMem ρ φ) =
      Truth.disj ρ (pull (lift A γ) (existsMem ρ φ)) (pull (lift y γ) φ) := by
  apply eq_of_holds
  intro S e
  rw [holds_pull, comp_lift, comp_adjoin, holds_existsMem]
  constructor
  · intro h
    apply (locally_holds_iff _ _).mp
    refine h.map fun V d ⟨x, hx, hφ⟩ => ?_
    rw [comp_adjoin] at hx
    have k := mem_adjoin_cases hx
      (pull (d ≫ e) (Truth.disj ρ (pull (lift A γ) (existsMem ρ φ)) (pull (lift y γ) φ)))
      (fun V' d' hd' => by
        rw [holds_pull]
        refine Truth.disj_inl _ ?_
        rw [holds_pull, comp_lift, holds_existsMem]
        refine Locally.here ⟨d' ≫ x, by simpa only [Category.id_comp, Category.assoc] using hd',
          ?_⟩
        have k := holds_precomp hφ d'
        simpa only [comp_lift, Category.id_comp, Category.assoc] using k)
      (fun V' d' hd' => by
        rw [holds_pull]
        refine Truth.disj_inr _ ?_
        rw [holds_pull, comp_lift]
        have k := holds_precomp hφ d'
        rw [comp_lift, hd'] at k
        simpa only [Category.assoc] using k)
    rw [holds_pull, Category.id_comp] at k
    exact k
  · intro h
    have k := Truth.disj_elim h
      (pull (lift (lift (e ≫ A) (e ≫ y) ≫ adjoin ρ X) (e ≫ γ)) (existsMem ρ φ))
      (fun V d hd => by
        rw [holds_pull, comp_lift, holds_existsMem] at hd
        rw [holds_pull, comp_lift, comp_adjoin, holds_existsMem]
        refine hd.map fun V' d' ⟨x, hx, hφ⟩ => ⟨x, ?_, by simpa only [Category.assoc] using hφ⟩
        rw [comp_adjoin]
        exact mem_adjoin_of_mem _ (by simpa only [Category.assoc] using hx))
      (fun V d hd => by
        rw [holds_pull, comp_lift] at hd
        rw [holds_pull, comp_lift, comp_adjoin, holds_existsMem]
        refine Locally.here ⟨d ≫ e ≫ y, ?_,
          by simpa only [Category.id_comp, Category.assoc] using hd⟩
        rw [Category.id_comp]
        exact mem_adjoin_self _ _)
    rw [holds_pull, Category.id_comp, holds_existsMem] at k
    exact k

variable (𝒩 : NumeralObject C)

/-- **A finite disjunction of decidable predicates is decidable**: `∃x ∈ A. φ` for finite `A`. -/
theorem existsMem_decidable {φ : Subobject (X ⊗ Γ)}
    (hφ : ∀ ⦃T : C⦄ (x : T ⟶ X) (γ : T ⟶ Γ), Truth.IsDecidable ρ (pull (lift x γ) φ))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (γ : T ⟶ Γ) :
    Truth.IsDecidable ρ (pull (lift A γ) (existsMem ρ φ)) := by
  let R : Subobject (Power (Ω := Ω) X ⊗ Γ) :=
    pull (Truth.name ρ (existsMem ρ φ)) (Truth.decidable ρ)
  have hR : ∀ {T : C} (A : T ⟶ Power (Ω := Ω) X) (γ : T ⟶ Γ),
      R.Factors (lift A γ) ↔ Truth.IsDecidable ρ (pull (lift A γ) (existsMem ρ φ)) := by
    intro T A γ
    rw [holds_pull, Truth.IsDecidable, Truth.name_pull]
  exact (hR A γ).mp (induction 𝒩 R (fun T γ => (hR _ γ).mpr (isDecidable_existsMem_empty φ γ))
    (fun T A y γ _ hA' => (hR _ γ).mpr (by
      rw [pull_existsMem_adjoin]
      exact ((hR A γ).mp hA').disj (hφ y γ))) hA γ)

end FinitePower

/-! ## The composition matrix -/

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- `q₁ = p₁ ∧ (q₂, p₂) ∈ b`, in the variables `(q, (p, b))`. -/
def stepWitness :
    Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ (FiniteGraph.obj ρ 𝒩).carrier)) :=
  pull (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _)) (InternalLogic.graph (𝟙 𝒩.N)) ⊓
    pull (lift (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _))
      (snd _ _ ≫ snd _ _ ≫ code ρ 𝒩)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N))

theorem factors_stepWitness (q p : T ⟶ 𝒩.N ⊗ 𝒩.N) (b : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    (stepWitness ρ 𝒩).Factors (lift q (lift p b)) ↔
      q ≫ fst _ _ = p ≫ fst _ _ ∧
        Mem ρ (lift (q ≫ snd _ _) (p ≫ snd _ _)) (b ≫ code ρ 𝒩) := by
  simp only [stepWitness, holds_inf, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc,
    factors_graph_id]

/-- `q₁ = p₁ ∧ (q₂, p₂) ∈ b` is decidable: equality of numerals and membership in a finite graph
are. -/
theorem isDecidable_stepWitness : Truth.IsDecidable ρ (stepWitness ρ 𝒩) := by
  refine Truth.IsDecidable.inf ((isDecidable_eqN 𝒩).pull _) ?_
  rw [Truth.IsDecidable, Truth.name_pull]
  have k := decidable_mem (ρ := ρ)
    (T := (𝒩.N ⊗ 𝒩.N) ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ (FiniteGraph.obj ρ 𝒩).carrier)) 𝒩 (decidable_eqPair 𝒩)
    (code_finite 𝒩 (snd _ _ ≫ snd _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _))
  simpa only [Category.assoc] using k

/-- **The intermediate value ranges over the finite graph `a`**:
`K(p, (a, b)) ⇔ ∃q ∈ a [q₁ = p₁ ∧ (q₂, p₂) ∈ b]`. -/
theorem stepFamily_iff_existsMem (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (w : T ⟶ (witnessCat ρ 𝒩).carrier) :
    (stepFamily ρ 𝒩).Factors (lift p w) ↔
      (existsMem ρ (stepWitness ρ 𝒩)).Factors
        (lift (w ≫ fst _ _ ≫ code ρ 𝒩) (lift p (w ≫ snd _ _))) := by
  rw [factors_stepFamily, holds_existsMem]
  constructor
  · refine fun h => h.map fun S e ⟨k, hk₁, hk₂⟩ => ⟨lift (e ≫ p ≫ fst _ _) k,
      by simpa only [Category.assoc] using hk₁, ?_⟩
    rw [comp_lift, factors_stepWitness]
    refine ⟨by rw [lift_fst, Category.assoc], ?_⟩
    simpa only [lift_snd, Category.assoc] using hk₂
  · refine fun h => h.map fun S e ⟨q, hq, hw⟩ => ?_
    rw [comp_lift, factors_stepWitness] at hw
    obtain ⟨h₁, h₂⟩ := hw
    have hq' : lift (e ≫ p ≫ fst _ _) (q ≫ snd _ _) = q := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, h₁, Category.assoc]
      · rw [lift_snd]
    refine ⟨q ≫ snd _ _, ?_, by simpa only [Category.assoc] using h₂⟩
    rw [hq']
    simpa only [Category.assoc] using hq

/-- **`K` is decidable**, with no overtness hypothesis on `N`. -/
theorem isDecidable_stepFamily : Truth.IsDecidable ρ (stepFamily ρ 𝒩) := by
  have e : stepFamily ρ 𝒩 = pull (lift (snd _ _ ≫ fst _ _ ≫ code ρ 𝒩)
      (lift (fst _ _) (snd _ _ ≫ snd _ _))) (existsMem ρ (stepWitness ρ 𝒩)) := by
    apply eq_of_holds
    intro T z
    have hz : z = lift (z ≫ fst _ _) (z ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hz, holds_pull, stepFamily_iff_existsMem, comp_lift, comp_lift]
    simp only [lift_fst, lift_snd_assoc, Category.assoc]
  rw [e]
  have hA : (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors
      (snd ((𝒩.N ⊗ 𝒩.N)) (witnessCat ρ 𝒩).carrier ≫ fst _ _ ≫ code ρ 𝒩) := by
    have k := code_finite 𝒩 (snd ((𝒩.N ⊗ 𝒩.N)) (witnessCat ρ 𝒩).carrier ≫ fst _ _)
    rwa [Category.assoc] at k
  exact existsMem_decidable 𝒩 (fun _ x γ => (isDecidable_stepWitness 𝒩).pull (lift x γ)) hA _

/-- **(41.4) is decidable**: `M(c, (a, b)) ⇔ ∀p ∈ c. K(p, (a, b))` is a finite conjunction of
decidable predicates. -/
theorem isDecidable_compMatrix : Truth.IsDecidable ρ (compMatrix ρ 𝒩) := by
  rw [Truth.IsDecidable, compMatrix, Truth.name_pull]
  apply forallMem_decidable 𝒩 _ (code_finite 𝒩 (fst _ _)) (snd _ _)
  intro T x γ
  have k := (isDecidable_stepFamily 𝒩).pull (lift x γ)
  rwa [Truth.IsDecidable, Truth.name_pull] at k

end FunctionObject

end EffectiveDomainTheory
