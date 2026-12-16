import EffectiveDomainTheory.TotalityExample

/-!
# The finite-information matrix of composition (§6.1.1)

§6.1.1 checks the composite `f ∘ g` of two elements of `F` by its finite-information matrix:
"a finite output graph is produced precisely when a finite graph of the inner function and a
finite graph of the outer function contain all the required intermediate values. The
intermediate-value witnesses form an overt finite-data object."

* The witnesses are pairs `(a, b)` of finite partial graphs, the Ω-category `G × G`
  (`FunctionObject.witnessCat`). It is overt (`FunctionObject.overt_witnesses`).
* `K(p, (a, b)) ⇔ ∃k [(p₁, k) ∈ a ∧ (k, p₂) ∈ b]` (`FunctionObject.stepFamily`) says that `a`
  and `b` supply an intermediate value for the pair `p`. It is upward closed in `(a, b)`.
* The matrix `M(c, (a, b)) ⇔ ∀p ∈ c. K(p, (a, b))` (`FunctionObject.compMatrix`) is a bounded
  universal over the finite graph `c` of a `Σ`-predicate: membership in finite graphs is
  decidable, and the existential ranges over the overt `N`. So `M` is `Σ`-classified
  (`FunctionObject.admissible_compMatrix`).
* **The matrix computes composition** (`FunctionObject.mem_comp_iff`):
  `c ∈ f ∘ g ⇔ ∃a ∈ g, b ∈ f. M(c, (a, b))`. A finite subgraph of `R_{f ∘ g}` has, for each of
  its finitely many pairs, an intermediate value with witnesses in `g` and in `f`
  (`FunctionObject.mem_graph_comp`, `FunctionObject.mem_graph`). The finitely many witness
  pairs are bounded by one member of the product ideal `g × f` of `G × G`
  (`FinitePower.exists_bound`, `Ideal.mem_productIdeal`).

No program index is assigned to `f` or `g`: the witnesses are finite graphs of their ideals.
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
variable {Γ S T : C}

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- The witnesses `(a, b)`: pairs of finite partial graphs, `G × G`. -/
abbrev witnessCat : OmegaCat ρ := (FiniteGraph.obj ρ 𝒩).product (FiniteGraph.obj ρ 𝒩)

variable (ρ) in
/-- `K(p, (a, b)) ⇔ ∃k [(p₁, k) ∈ a ∧ (k, p₂) ∈ b]`. -/
def stepFamily : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (witnessCat ρ 𝒩).carrier) :=
  existsOn 𝒩.N
    (pull (lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _))
        (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ code ρ 𝒩)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N)) ⊓
      pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _))
        (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ code ρ 𝒩)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N)))

theorem factors_stepFamily (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (w : T ⟶ (witnessCat ρ 𝒩).carrier) :
    (stepFamily ρ 𝒩).Factors (lift p w) ↔ Locally T (fun S e => ∃ k : S ⟶ 𝒩.N,
      Mem ρ (lift (e ≫ p ≫ fst _ _) k) (e ≫ w ≫ fst _ _ ≫ code ρ 𝒩) ∧
        Mem ρ (lift k (e ≫ p ≫ snd _ _)) (e ≫ w ≫ snd _ _ ≫ code ρ 𝒩)) := by
  rw [stepFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_fst_assoc, lift_snd_assoc,
    Category.assoc]

/-- `K(p, -)` is upward closed. -/
theorem stepFamily_mono (p : T ⟶ 𝒩.N ⊗ 𝒩.N) {w w' : T ⟶ (witnessCat ρ 𝒩).carrier}
    (h : (witnessCat ρ 𝒩).relates w w') (hw : (stepFamily ρ 𝒩).Factors (lift p w)) :
    (stepFamily ρ 𝒩).Factors (lift p w') := by
  rw [factors_stepFamily] at hw ⊢
  obtain ⟨h₁, h₂⟩ := (OmegaCat.product_relates _ _).mp h
  refine hw.map fun S e ⟨k, hk₁, hk₂⟩ => ⟨k, ?_, ?_⟩
  · have k₁ := (relates_iff 𝒩 _ _).mp h₁ e _ (by simpa only [Category.assoc] using hk₁)
    simpa only [Category.assoc] using k₁
  · have k₂ := (relates_iff 𝒩 _ _).mp h₂ e _ (by simpa only [Category.assoc] using hk₂)
    simpa only [Category.assoc] using k₂

variable (ρ) in
/-- **The finite-information matrix of composition**, `M(c, (a, b)) ⇔ ∀p ∈ c. K(p, (a, b))`. -/
def compMatrix : Subobject ((FiniteGraph.obj ρ 𝒩).carrier ⊗ (witnessCat ρ 𝒩).carrier) :=
  pull (lift (fst _ _ ≫ code ρ 𝒩) (snd _ _)) (forallMem ρ (stepFamily ρ 𝒩))

theorem factors_compMatrix (c : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (w : T ⟶ (witnessCat ρ 𝒩).carrier) :
    (compMatrix ρ 𝒩).Factors (lift c w) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ c ≫ code ρ 𝒩) → (stepFamily ρ 𝒩).Factors (lift p (e ≫ w)) := by
  rw [compMatrix, holds_pull, comp_lift, lift_fst_assoc, lift_snd, holds_forallMem]

section Matrix

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

include hD hbot hN in
/-- **The intermediate-value witnesses form an overt object.** -/
theorem overt_witnesses : Overt ρ σ (witnessCat ρ 𝒩).carrier :=
  (isPositiveBasis 𝒩 hD hbot hN).overt.product (isPositiveBasis 𝒩 hD hbot hN).overt

include hD hbot in
/-- Membership of a pair in a finite partial graph is `Σ`-classified. -/
private theorem admissible_mem_code {Y : C} (x : Y ⟶ 𝒩.N ⊗ 𝒩.N)
    (g : Y ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    Admissible ρ σ (pull (lift x (g ≫ code ρ 𝒩)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N))) := by
  have h₁ := decidable_mem 𝒩 (decidable_eqPair 𝒩) (code_finite 𝒩 g) x
  have h₂ : σ.Factors (lift x (g ≫ code ρ 𝒩) ≫ Truth.name ρ (Family.universal ρ _)) := by
    rw [← Subobject.factorThru_arrow _ _ h₁]
    exact holds_precomp (Two.sigma_factors_decidable hD hbot) _
  rw [← Truth.name_pull, Truth.sigma_iff_admissible, Truth.homEquiv_name] at h₂
  exact h₂

include hD hbot hN in
/-- `K` is `Σ`-classified: an existential over the overt `N` of decidable memberships. -/
theorem admissible_stepFamily : Admissible ρ σ (stepFamily ρ 𝒩) := by
  apply hN
  apply admissible_inf hD
  · have h := admissible_mem_code 𝒩 hD hbot
      (Y := 𝒩.N ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ (witnessCat ρ 𝒩).carrier))
      (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _))
      (snd _ _ ≫ snd _ _ ≫ fst (FiniteGraph.obj ρ 𝒩).carrier (FiniteGraph.obj ρ 𝒩).carrier)
    simpa only [Category.assoc] using h
  · have h := admissible_mem_code 𝒩 hD hbot
      (Y := 𝒩.N ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ (witnessCat ρ 𝒩).carrier))
      (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _))
      (snd _ _ ≫ snd _ _ ≫ snd (FiniteGraph.obj ρ 𝒩).carrier (FiniteGraph.obj ρ 𝒩).carrier)
    simpa only [Category.assoc] using h

include hD hbot hN in
/-- **The matrix `M` is `Σ`-classified**: a bounded universal over a finite graph of the
`Σ`-predicate `K`. -/
theorem admissible_compMatrix : Admissible ρ σ (compMatrix ρ 𝒩) := by
  have hK := admissible_stepFamily 𝒩 hD hbot hN
  have h := forallMem_sigma 𝒩 hD (φ := stepFamily ρ 𝒩)
    (fun _ x γ => holds_precomp ((Truth.sigma_iff_admissible _).mpr (by
      rwa [Truth.homEquiv_name])) (lift x γ))
    (code_finite 𝒩 (fst _ _)) (snd (FiniteGraph.obj ρ 𝒩).carrier (witnessCat ρ 𝒩).carrier)
  rw [← Truth.name_pull, Truth.sigma_iff_admissible, Truth.homEquiv_name] at h
  exact h

/-- **§6.1.1: the matrix computes composition.** A finite graph `c` lies below `f ∘ g` exactly
when finite graphs `a ∈ g` and `b ∈ f` contain all the required intermediate values. -/
theorem mem_comp_iff (f g : T ⟶ carrier ρ 𝒩) (c : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    (pres ρ 𝒩).Mem c (lift f g ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow) ↔
      Locally T (fun S e => ∃ a b : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier,
        (pres ρ 𝒩).Mem a (e ≫ g) ∧ (pres ρ 𝒩).Mem b (e ≫ f) ∧
          (compMatrix ρ 𝒩).Factors (lift (e ≫ c) (lift a b))) := by
  constructor
  · intro h
    rw [mem_iff_le_graph] at h
    let I : T ⟶ (Ideal.obj (witnessCat ρ 𝒩)).carrier :=
      lift (g ≫ (pres ρ 𝒩).locus.arrow) (f ≫ (pres ρ 𝒩).locus.arrow) ≫
        Ideal.productIdeal (FiniteGraph.obj ρ 𝒩) (FiniteGraph.obj ρ 𝒩)
    have hI : ∀ {S : C} (e : S ⟶ T) (w : S ⟶ (witnessCat ρ 𝒩).carrier),
        Ideal.Mem (witnessCat ρ 𝒩) w (e ≫ I) ↔
          (pres ρ 𝒩).Mem (w ≫ fst _ _) (e ≫ g) ∧ (pres ρ 𝒩).Mem (w ≫ snd _ _) (e ≫ f) := by
      intro S e w
      simp only [I, comp_lift_assoc, Ideal.mem_productIdeal, ApproximationPresentation.Mem,
        Category.assoc]
    have hb := exists_bound 𝒩 (stepFamily ρ 𝒩) (fun _ x _ _ hab hx => stepFamily_mono 𝒩 x hab hx)
      (code_finite 𝒩 c) I (fun S e p hp => ?_)
    · refine hb.map fun S e ⟨w, hw, hwK⟩ =>
        ⟨w ≫ fst _ _, w ≫ snd _ _, ((hI e w).mp hw).1, ((hI e w).mp hw).2, ?_⟩
      rw [lift_comp_fst_snd, compMatrix, holds_pull, comp_lift, lift_fst_assoc, lift_snd]
      simpa only [Category.assoc] using hwK
    · have hp' := h e p hp
      have hp'' : Mem ρ (lift (p ≫ fst _ _) (p ≫ snd _ _))
          ((lift (e ≫ f) (e ≫ g) ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow) ≫ graph ρ 𝒩) := by
        rw [lift_comp_fst_snd]
        simpa only [comp_lift_assoc, Category.assoc] using hp'
      obtain ⟨k, hk₁, hk₂⟩ := (mem_graph_comp 𝒩 hD hbot hN _ _ _ _).mp hp''
      rw [mem_graph] at hk₁
      refine hk₁.bind fun S₁ d₁ ⟨a, ha, hpa⟩ => ?_
      have hk₂' := hk₂.reindex d₁
      rw [← Category.assoc, mem_graph] at hk₂'
      refine hk₂'.map fun S₂ d₂ ⟨b, hb, hpb⟩ => ⟨lift (d₂ ≫ a) b, ?_, ?_⟩
      · rw [← Category.assoc, hI]
        refine ⟨?_, ?_⟩
        · simpa only [lift_fst, Category.assoc] using ApproximationPresentation.Mem.reindex ha d₂
        · simpa only [lift_snd, Category.assoc] using hb
      · rw [factors_stepFamily]
        refine Locally.here ⟨d₂ ≫ d₁ ≫ k, ?_, ?_⟩
        · have k₁ := hpa.reindex d₂
          simpa only [comp_lift, lift_fst_assoc, Category.assoc, Category.id_comp] using k₁
        · simpa only [comp_lift, lift_snd_assoc, Category.assoc, Category.id_comp] using hpb
  · intro h
    obtain ⟨T', d, hd, a, b, ha, hb, hM⟩ := h
    have := hd
    apply ApproximationPresentation.Mem.reflect d
    rw [mem_iff_le_graph]
    intro S e p hp
    have hK := (factors_compMatrix 𝒩 _ _).mp hM e p (by simpa only [Category.assoc] using hp)
    rw [factors_stepFamily] at hK
    apply mem_of_locally
    refine hK.map fun V d' ⟨k, hk₁, hk₂⟩ => ?_
    have hg : Mem ρ (lift ((d' ≫ p) ≫ fst _ _) k) ((d' ≫ e ≫ d ≫ g) ≫ graph ρ 𝒩) := by
      have k₁ := mem_graph_of_mem 𝒩 (ApproximationPresentation.Mem.reindex ha (d' ≫ e))
        (p := lift ((d' ≫ p) ≫ fst _ _) k)
        (by simpa only [lift_fst_assoc, Category.assoc] using hk₁)
      simpa only [Category.assoc] using k₁
    have hf : Mem ρ (lift k ((d' ≫ p) ≫ snd _ _)) ((d' ≫ e ≫ d ≫ f) ≫ graph ρ 𝒩) := by
      have k₂ := mem_graph_of_mem 𝒩 (ApproximationPresentation.Mem.reindex hb (d' ≫ e))
        (p := lift k ((d' ≫ p) ≫ snd _ _))
        (by simpa only [lift_snd_assoc, Category.assoc] using hk₂)
      simpa only [Category.assoc] using k₂
    have hc := (mem_graph_comp 𝒩 hD hbot hN _ _ _ _).mpr ⟨k, hg, hf⟩
    rw [lift_comp_fst_snd] at hc
    simpa only [comp_lift_assoc, Category.assoc] using hc

end Matrix

end FunctionObject

end EffectiveDomainTheory
