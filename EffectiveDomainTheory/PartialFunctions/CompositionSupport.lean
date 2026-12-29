import EffectiveDomainTheory.PartialFunctions.CompositionMatrix

/-!
# The successful witnesses of a composition have arbitrary support (§30)

The output test of a composite is a union over pairs `(a, b)` of finite graphs (§30, before the
composition matrix). The subfamily of successful pairs can have any truth value as its support.
For a truth value `P` in a context `Γ` take `c = {(0, 0)}`, the outer function with graph `c` and
the inner function with graph `{(i, j) ∈ c | P}`. Then a successful pair exists exactly when `P`
holds (`FunctionObject.exists_successful_pair_iff`).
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

/-- The pair `(0, 0)`. -/
abbrev origin (T : C) : T ⟶ 𝒩.N ⊗ 𝒩.N := lift (𝒩.zeroAt T) (𝒩.zeroAt T)

omit [Regular C] [MonoidalClosed C] in
theorem comp_origin (e : S ⟶ T) : e ≫ origin 𝒩 T = origin 𝒩 S := by
  rw [comp_lift, NumeralObject.comp_zeroAt]

variable (ρ) in
/-- The relation `{(i, j) ∈ {(0, 0)} | P}`. -/
def supported (P : Subobject Γ) : Γ ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
  classify ρ (pull (lift (fst _ _) (origin 𝒩 _)) (InternalLogic.graph (𝟙 _)) ⊓ pull (snd _ _) P)

theorem mem_supported (P : Subobject Γ) (x : T ⟶ 𝒩.N ⊗ 𝒩.N) (e : T ⟶ Γ) :
    Mem ρ x (e ≫ supported ρ 𝒩 P) ↔ x = origin 𝒩 T ∧ P.Factors e := by
  rw [supported, mem_classify, Family.Holds, holds_inf, holds_pull, holds_pull, comp_lift,
    lift_fst, lift_snd, comp_origin, factors_graph_id]

theorem supported_functional (P : Subobject Γ) :
    IsFunctional ρ 𝒩 (supported ρ 𝒩 P) := fun S e p q hp hq _ => by
  rw [((mem_supported 𝒩 P p e).mp hp).1, ((mem_supported 𝒩 P q e).mp hq).1]

variable (ρ) in
/-- The element of the function object with the graph `{(i, j) ∈ {(0, 0)} | P}`. -/
def supportedPoint (P : Subobject Γ) : Γ ⟶ carrier ρ 𝒩 :=
  (functionalLocus ρ 𝒩).factorThru _
    ((factors_functionalLocus 𝒩 _).mpr (supported_functional 𝒩 P)) ≫ subgraphs ρ 𝒩

theorem supportedPoint_graph (P : Subobject Γ) :
    supportedPoint ρ 𝒩 P ≫ graph ρ 𝒩 = supported ρ 𝒩 P := by
  have h := congrArg OmegaFunctor.arrow (graphIso ρ 𝒩).inv_hom_id
  rw [OmegaFunctor.arrow_comp, graphIso_hom_arrow, graphIso_inv_arrow,
    OmegaFunctor.arrow_id] at h
  rw [supportedPoint, ← graphArrow_arrow, Category.assoc, ← Category.assoc (subgraphs ρ 𝒩), h]
  rw [Category.id_comp, Subobject.factorThru_arrow]

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

include hD hbot hN in
/-- **§30: the successful subfamily can have an arbitrary truth value as its support.** Let
`c = {(0, 0)}`, let the outer function have the graph `c`, and let the inner function have the
graph `{(i, j) ∈ c | P}`. A pair `(a, b)` of finite graphs of the inner and outer function with
`c ⊆ b ∘ a` exists exactly when `P` holds. -/
theorem exists_successful_pair_iff (P : Subobject Γ) (e : T ⟶ Γ) :
    Locally T (fun S d => ∃ a b : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier,
      (pres ρ 𝒩).Mem a (d ≫ e ≫ supportedPoint ρ 𝒩 P) ∧
        (pres ρ 𝒩).Mem b (d ≫ e ≫ supportedPoint ρ 𝒩 ⊤) ∧
          (compMatrix ρ 𝒩).Factors
            (lift (d ≫ origin 𝒩 T ≫ FiniteGraph.single 𝒩) (lift a b))) ↔ P.Factors e := by
  rw [← mem_comp_iff 𝒩 hD hbot hN, mem_iff_le_graph]
  constructor
  · intro h
    have k := h (𝟙 T) (origin 𝒩 T) (by
      rw [Category.id_comp, Category.assoc, mem_single_iff])
    rw [Category.id_comp, mem_graph_comp] at k
    obtain ⟨n, hn, -⟩ := k
    rw [Category.assoc, supportedPoint_graph, mem_supported] at hn
    exact hn.2
  · intro h S d p hp
    rw [Category.assoc, ← Category.assoc d, mem_single_iff, comp_origin] at hp
    subst hp
    have e₁ : d ≫ (lift (e ≫ supportedPoint ρ 𝒩 ⊤) (e ≫ supportedPoint ρ 𝒩 P) ≫
        (comp σ 𝒩 hD hbot hN).map.f.arrow) ≫ graph ρ 𝒩 =
          (lift ((d ≫ e) ≫ supportedPoint ρ 𝒩 ⊤) ((d ≫ e) ≫ supportedPoint ρ 𝒩 P) ≫
            (comp σ 𝒩 hD hbot hN).map.f.arrow) ≫ graph ρ 𝒩 := by
      simp only [← Category.assoc, comp_lift]
    rw [e₁, mem_graph_comp]
    refine ⟨𝒩.zeroAt S, ?_, ?_⟩
    · rw [Category.assoc, supportedPoint_graph, mem_supported]
      exact ⟨rfl, holds_precomp h d⟩
    · rw [Category.assoc, supportedPoint_graph, mem_supported]
      exact ⟨rfl, holds_top _⟩

end FunctionObject

end EffectiveDomainTheory
