import EffectiveDomainTheory.FunctionPoints

/-!
# Effective points from families of graphs (§41, (41.1))

(41.1) defines the numerical presentation by `q(e) = {g ∈ G | g ⊆ graph(φ_e)}`: the ideal of finite
subgraphs of a graph given by a `Σ`-classified family. This file makes the construction for an
arbitrary single-valued family `K ⊆ (N × N) × Z` in a topos.

* `FunctionObject.familyGraph K hK : Z ⟶ Fun`: the partial graph `{(n, m) | K((n, m), z)}`.
* `FunctionObject.ofFamily K hK : Z ⟶ F`: the ideal of its finite subgraphs, with
  `(n, m) ∈ R_{ofFamily(z)} ⇔ K((n, m), z)` (`mem_graph_ofFamily`).
* **Finite graph containment is a finite conjunction of `K`-tests** (`mem_ofFamily`). When `K` is
  `Σ`-classified, the ideal is `Σ`-classified, an effective point (`ofFamily_points`,
  `ofFamilyPt`).

`FunctionObject.ofPartial` is the case of the graph of a `Σ`-partial family.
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
variable {S T Z : C}

namespace FunctionObject

open FinitePower FiniteGraph
open ObservedDcpo (pts)

variable (𝒩 : NumeralObject C)

/-- A family of graphs `K ⊆ (N × N) × Z` is **single valued** when each member is the graph of a
partial function. -/
def SingleValued (K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)) : Prop :=
  ∀ ⦃T : C⦄ (n m m' : T ⟶ 𝒩.N) (z : T ⟶ Z), K.Factors (lift (lift n m) z) →
    K.Factors (lift (lift n m') z) → m = m'

variable {𝒩}

variable (ρ) in
/-- The partial graph `{(n, m) | K((n, m), z)}`. -/
def familyGraph (K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)) (hK : SingleValued 𝒩 K) :
    Z ⟶ (functionalLocus ρ 𝒩 : C) :=
  (functionalLocus ρ 𝒩).factorThru (classify ρ K)
    ((factors_functionalLocus 𝒩 _).mpr fun S e p q hp hq hpq => by
      rw [mem_classify] at hp hq
      change K.Factors _ at hp hq
      rw [← lift_comp_fst_snd p] at hp
      rw [← lift_comp_fst_snd q, hpq] at hq
      exact (hK _ _ _ _ hp hq).symm)

theorem mem_familyGraph {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K)
    (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (z : T ⟶ Z) :
    Mem ρ p (z ≫ familyGraph ρ K hK ≫ (functionalLocus ρ 𝒩).arrow) ↔ K.Factors (lift p z) := by
  rw [familyGraph, Subobject.factorThru_arrow, mem_classify]

variable (ρ) in
/-- **The ideal of finite subgraphs** of the members of a single-valued family. -/
def ofFamily (K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)) (hK : SingleValued 𝒩 K) : Z ⟶ carrier ρ 𝒩 :=
  familyGraph ρ K hK ≫ subgraphs ρ 𝒩

theorem mem_graph_ofFamily {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K)
    (z : T ⟶ Z) (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((z ≫ ofFamily ρ K hK) ≫ graph ρ 𝒩) ↔ K.Factors (lift (lift n m) z) := by
  rw [ofFamily, Category.assoc, Category.assoc, subgraphs_graph, mem_familyGraph]

theorem ofFamily_reindex {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K)
    (z : T ⟶ Z) (e : S ⟶ T) : e ≫ z ≫ ofFamily ρ K hK = (e ≫ z) ≫ ofFamily ρ K hK :=
  (Category.assoc _ _ _).symm

/-- **Finite graph containment is a finite conjunction of membership tests.** -/
theorem mem_ofFamily {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K)
    (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) (z : T ⟶ Z) :
    (pres ρ 𝒩).Mem g (z ≫ ofFamily ρ K hK) ↔
      (FinitePower.forallMem ρ K).Factors (lift (g ≫ FiniteGraph.code ρ 𝒩) z) := by
  rw [ofFamily, ← Category.assoc, mem_subgraphs, FinitePower.holds_forallMem]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun p => imp_congr Iff.rfl ?_
  simp only [Category.assoc]
  rw [← Category.assoc e z, mem_familyGraph]

variable (hD : IsDominance ρ σ)

include hD in
/-- **The ideal of finite subgraphs of a `Σ`-classified family is `Σ`-classified**: an effective
point of `F`. -/
theorem ofFamily_points (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K) (hK' : Admissible ρ σ K) :
    (pts (observed σ 𝒩 hD)).Factors (ofFamily ρ K hK) := by
  have e : pts (observed σ 𝒩 hD) = (pres ρ 𝒩).sigmaRounded σ :=
    ApproximationPresentation.points_eq hD (isSearchable 𝒩 hD hbot hN)
  rw [e, ApproximationPresentation.factors_sigmaRounded_iff]
  have hσ : ∀ ⦃T : C⦄ (x : T ⟶ 𝒩.N ⊗ 𝒩.N) (γ : T ⟶ Z),
      σ.Factors (lift x γ ≫ Truth.name ρ K) := by
    intro T x γ
    refine holds_precomp ?_ _
    rw [Truth.sigma_iff_admissible, Truth.homEquiv_name]
    exact hK'
  have hall := FinitePower.forallMem_sigma 𝒩 hD hσ (code_finite 𝒩 (fst _ _)) (snd _ Z)
  have hm : (pres ρ 𝒩).memberFamily (ofFamily ρ K hK) =
      ρ.homEquiv (lift (fst _ _ ≫ FiniteGraph.code ρ 𝒩) (snd _ _) ≫
        Truth.name ρ (FinitePower.forallMem ρ K)) := by
    rw [← Truth.name_pull, Truth.homEquiv_name]
    apply eq_of_holds
    intro T k
    rw [← lift_comp_fst_snd k]
    refine (ApproximationPresentation.holds_memberFamily (R := pres ρ 𝒩) (ofFamily ρ K hK) _
      _).trans ?_
    rw [mem_ofFamily, holds_pull, comp_lift, lift_fst_assoc, lift_snd]
  rw [hm, ← Truth.sigma_iff_admissible]
  exact hall

variable (σ) in
/-- A `Σ`-classified single-valued family of graphs as a family of effective points of `F`. -/
def ofFamilyPt (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)) (hK : SingleValued 𝒩 K) (hK' : Admissible ρ σ K) :
    Z ⟶ (pts (observed σ 𝒩 hD) : C) :=
  (pts (observed σ 𝒩 hD)).factorThru (ofFamily ρ K hK) (ofFamily_points hD hbot hN hK hK')

theorem ofFamilyPt_arrow (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K) (hK' : Admissible ρ σ K) :
    ofFamilyPt σ hD hbot hN K hK hK' ≫ (pts (observed σ 𝒩 hD)).arrow = ofFamily ρ K hK :=
  Subobject.factorThru_arrow _ _ _

theorem mem_graph_ofFamilyPt (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    {K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z)} (hK : SingleValued 𝒩 K) (hK' : Admissible ρ σ K)
    (z : T ⟶ Z) (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((z ≫ ofFamilyPt σ hD hbot hN K hK hK' ≫ (pts (observed σ 𝒩 hD)).arrow) ≫
      graph ρ 𝒩) ↔ K.Factors (lift (lift n m) z) := by
  rw [ofFamilyPt_arrow]
  exact mem_graph_ofFamily hK z n m

end FunctionObject

end EffectiveDomainTheory
