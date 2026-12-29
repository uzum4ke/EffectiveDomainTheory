import EffectiveDomainTheory.Programs.CompositionRows
import EffectiveDomainTheory.Programs.RawApplication
import EffectiveDomainTheory.Programs.ParameterTraces
import EffectiveDomainTheory.Semidecidability.SemidecidabilityEff

/-!
# Part VI in `Eff`: composition rows, implemented domains and named stages

The manuscript states display (41.4) and Propositions 40.10 and 43.4 in the effective topos. Their
proofs in the library hold with the model principles or for every register realization. This file
states them in `Eff = RT(K₁, K₁)`.

`Σ` is the `Σ` of `RT(K₁, K₁)`, the semidecidable truth values of `Eff`
(`NativeComparison.sigmaTruth_native`), with the dominance `rosoliniDominance`. The model principles
of `Eff` are `IsNumerical.modelPrinciples` at `NativeComparison.isNumerical_native`.

* Display (41.4): `compMatrix_row_principal_eff`, `compMatrix_mono_eff`.
* Proposition 40.10: `rawApplication_domain` is stated in `Eff` (RawApplication);
  `implemented_domain_eff`.
* Proposition 43.4: `exists_namedStages_eff`, `parameterImplementation_eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic Descent

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "𝒩ₑ" => modelNumerals.{0, v} K₁
local notation "R₀" => NativeComparison.registerRealization

/-! ## Display (41.4) -/

/-- **Display (41.4) in `Eff`**: `M((a, b), c) ⇔ c ⊆ a ∘ b`, and each row is the principal ideal
`↓(a ∘ b)` of finite graphs. -/
theorem compMatrix_row_principal_eff {T : Effₑ}
    (c : T ⟶ (FiniteGraph.obj ρₑ 𝒩ₑ).carrier)
    (w : T ⟶ (FunctionObject.witnessCat ρₑ 𝒩ₑ).carrier) :
    ((FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w) ↔
      (FiniteGraph.obj ρₑ 𝒩ₑ).relates c (w ≫ FunctionObject.compGraph ρₑ 𝒩ₑ)) ∧
    ((FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w) ↔
      Ideal.Mem (FiniteGraph.obj ρₑ 𝒩ₑ) c
        ((w ≫ FunctionObject.compGraph ρₑ 𝒩ₑ) ≫
          (Ideal.yoneda (FiniteGraph.obj ρₑ 𝒩ₑ)).arrow)) :=
  ⟨FunctionObject.factors_compMatrix_iff 𝒩ₑ c w, FunctionObject.compMatrix_row_principal 𝒩ₑ c w⟩

/-- **Display (41.4) in `Eff`**: the matrix is monotone in both input graphs. -/
theorem compMatrix_mono_eff {T : Effₑ} (c : T ⟶ (FiniteGraph.obj ρₑ 𝒩ₑ).carrier)
    {w w' : T ⟶ (FunctionObject.witnessCat ρₑ 𝒩ₑ).carrier}
    (h : (FunctionObject.witnessCat ρₑ 𝒩ₑ).relates w w')
    (hw : (FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w)) :
    (FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w') :=
  FunctionObject.compMatrix_mono 𝒩ₑ c h hw

/-! ## Proposition 40.10 -/

/-- **Proposition 40.10 in `Eff`, second sentence.** For `q : N → X` with projective source and a
cover `r : D ↠ Y`, a presented semantic operation `U : X ⇀ Y` has an implementation `f : N ⇀ D`
whose domain is the pullback of the operation's domain, separately from raw convergence. -/
theorem implemented_domain_eff {N X D Y : Effₑ} (hN : RegularProjective N) (q : N ⟶ X)
    (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (partialClassifier_eff Y).obj) :
    ∃ f : N ⟶ (partialClassifier_eff D).obj, Adequate hDₑ partialClassifier_eff q r U f ∧
      domainOf partialClassifier_eff f =
        (Subobject.pullback q).obj (domainOf partialClassifier_eff U) ∧
      ∀ ⦃W : Effₑ⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y),
        n ≫ f = d ≫ (partialClassifier_eff D).defined →
          (n ≫ q) ≫ U = y ≫ (partialClassifier_eff Y).defined → d ≫ r = y :=
  implemented_domain partialClassifier_eff hN q r U

/-! ## Proposition 43.4 -/

/-- A fixed choice of the recursive tests on codes of finite graphs for the registers of `Eff`. -/
def codeData_eff : CodeData.{v} R₀ := (nonempty_codeData R₀).some

/-- **Proposition 43.4 in `Eff`, the stream on names**: a `Σ`-predicate on indices and a
partitioned parameter object has one total recursive staged semidecision `θ(ε(x), e, s)` on
parameter names, extensional at every name when the predicate is saturated along `q`. -/
theorem exists_namedStages_eff {V : Assembly.{0, v} K₁} [V.IsPartitioned]
    {K : Subobject ((𝒩ₑ).N ⊗ Assembly.quotientObject V)} (hK : Admissible ρₑ σₑ K)
    (hs : Saturated (programCover.{v} R₀) K) :
    ∃ θ : ℕ → ℕ, Oracle.TotalIn (Registers.Syntax.oracle none) θ ∧ NamedStages K θ ∧
      ∀ x : V, Extensional none θ (Assembly.realizer V x) := by
  obtain ⟨θ, hθ, hθK⟩ := exists_namedStages R₀ hK
  exact ⟨θ, hθ, hθK, fun x => hθK.extensional R₀ hs x⟩

/-- **Proposition 43.4 in `Eff`.** A `Σ`-predicate `K` on `N × Γ` saturated along `q` has a
partitioned parameter cover `c` and a single total recursive stream on its names for the pullback
of `K`. The trace and its extension implement the parameterized instance of Theorem 36.3
(`CodeData.factors_iff_trace`, `CodeData.factors_trace_enum`), and the construction descends
along `c`. -/
theorem parameterImplementation_eff {Γ : Effₑ} {K : Subobject ((𝒩ₑ).N ⊗ Γ)}
    (hK : Admissible ρₑ σₑ K) (hs : Saturated (programCover.{v} R₀) K) :
    ∃ (V : Assembly.{0, v} K₁) (_ : V.IsPartitioned) (c : Assembly.quotientObject V ⟶ Γ)
      (_ : IsRegularEpi c) (θ : ℕ → ℕ), Oracle.TotalIn (Registers.Syntax.oracle none) θ ∧
        NamedStages (pull ((𝒩ₑ).N ◁ c) K) θ ∧
        (∀ x : V, Extensional none θ (Assembly.realizer V x)) ∧
        codeData_eff.trace (pull ((𝒩ₑ).N ◁ c) K) =
          pull (Gr.{v} K₁ ◁ c) (codeData_eff.trace K) ∧
        K = (Subobject.«exists» ((𝒩ₑ).N ◁ c)).obj (pull ((𝒩ₑ).N ◁ c) K) ∧
        codeData_eff.trace K = (Subobject.«exists» (Gr.{v} K₁ ◁ c)).obj
          (codeData_eff.trace (pull ((𝒩ₑ).N ◁ c) K)) :=
  codeData_eff.exists_parameterImplementation hK hs

end EffectiveDomainTheory.Relative
