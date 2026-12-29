import EffectiveDomainTheory.DomainTheory.ObservationExamplesEff
import EffectiveDomainTheory.DomainTheory.RowCovers
import EffectiveDomainTheory.PartialFunctions.CompositionSupport
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveDomainTheory.PartialFunctions.LiftedDecisions
import EffectiveDomainTheory.PartialFunctions.PartialFunctionsEff
import EffectiveDomainTheory.PartialFunctions.Recursion.LoopPowers

/-!
# Counterexamples of the running text in `Eff`

The running text of the manuscript has several negative remarks. The library proves each one over
any elementary topos in the form "this holds only over a degenerate topos". This file states them
in `Eff = RT(K₁, K₁)`, which is not degenerate (`not_degenerate_eff`).

* §15: a map need not preserve compact elements (`exists_map_not_compact_eff`).
* §16: the section `y_D` need not be Scott-continuous (`yoneda_not_scott_eff`), and a completion
  for covers can have directed limits that come from no ideal of generators
  (`limit_not_value_eff`, `canonical_not_isRegularEpi_eff`).
* §30: the successful witnesses of a composition can have any support
  (`exists_successful_pair_iff_eff`).
* §32: definedness on `D⊥` has no effective decision (`not_exists_defined_complement_eff`,
  `not_exists_defined_decision_eff`).
* §34: the powers `bⁿ` of the loop branch can be incompatible (`powers_incompatible_eff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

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

/-! ## §15 and §16 -/

/-- **§15 in `Eff`**: effective maps need not send compact elements to compact elements. The
point `∞ : 1 → Idl ω` is effective, the element of `1` is compact, and `∞` is not. -/
theorem exists_map_not_compact_eff :
    ∃ (E : ObservedDcpo ρₑ σₑ) (f : ObservedDcpo.terminal ⟶ E)
      (x : 𝟙_ Effₑ ⟶ (ObservedDcpo.terminal (ρ := ρₑ) (σ := σₑ)).dcpo.A.carrier),
      (Ideal.compactLocus (ObservedDcpo.terminal (ρ := ρₑ) (σ := σₑ)).dcpo).Factors x ∧
        ¬ (Ideal.compactLocus E.dcpo).Factors (x ≫ f.map.f.arrow) := by
  refine ⟨chainDomain 𝒩ₑ hDₑ,
    infinityMap 𝒩ₑ hDₑ bot_mem_sigma modelNumerals_overt, toUnit (𝟙_ Effₑ),
    terminal_compact _, fun h => not_degenerate_eff ?_⟩
  rw [infinityMap_value] at h
  exact degenerate_of_infinity_compact 𝒩ₑ h

/-- **§16 in `Eff`**: the section `y_D` of the supremum map need not be Scott-continuous. -/
theorem yoneda_not_scott_eff :
    ¬ ∃ g : chainDcpo ρₑ 𝒩ₑ ⟶ Ideal.completionMonad.free.obj (chainDcpo ρₑ 𝒩ₑ).A,
      g.f = Ideal.yoneda (chainDcpo ρₑ 𝒩ₑ).A := fun h =>
  not_degenerate_eff (degenerate_of_yoneda_scott 𝒩ₑ h)

/-- **§16 in `Eff`**: the limit `w` in the completion for the row covers is the value of no
ideal of generators. -/
theorem limit_not_value_eff :
    ¬ ∃ I : 𝟙_ Effₑ ⟶ (Ideal.obj (RowCovers.rows ρₑ 𝒩ₑ)).carrier,
      I ≫ (RowCovers.canonical ρₑ 𝒩ₑ).arrow = RowCovers.limit ρₑ 𝒩ₑ := fun ⟨I, hI⟩ =>
  not_degenerate_eff (RowCovers.degenerate_of_value_limit (I := I) 𝒩ₑ (by
    rw [hI, toUnit_unit, Category.id_comp]))

/-- **§16 in `Eff`**: a completion for covers need not be a quotient of the ideal completion on
its generators. -/
theorem canonical_not_isRegularEpi_eff :
    ¬ IsRegularEpi (RowCovers.canonical ρₑ 𝒩ₑ).arrow := fun h =>
  not_degenerate_eff (RowCovers.degenerate_of_isRegularEpi 𝒩ₑ h)

/-! ## §30 -/

/-- **§30 in `Eff`**: for every truth value `P` the successful pairs of witnesses of a composite
at `{(0, 0)}` can have the support `P`. -/
theorem exists_successful_pair_iff_eff {Γ T : Effₑ} (P : Subobject Γ) (e : T ⟶ Γ) :
    Locally T (fun S d => ∃ a b : S ⟶ (FiniteGraph.obj ρₑ 𝒩ₑ).carrier,
      (FunctionObject.pres ρₑ 𝒩ₑ).Mem a (d ≫ e ≫ FunctionObject.supportedPoint ρₑ 𝒩ₑ P) ∧
        (FunctionObject.pres ρₑ 𝒩ₑ).Mem b
          (d ≫ e ≫ FunctionObject.supportedPoint ρₑ 𝒩ₑ ⊤) ∧
          (FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors
            (lift (d ≫ FunctionObject.origin 𝒩ₑ T ≫ FiniteGraph.single 𝒩ₑ) (lift a b))) ↔
      P.Factors e :=
  FunctionObject.exists_successful_pair_iff 𝒩ₑ hDₑ bot_mem_sigma modelNumerals_overt P e

/-! ## §32 -/

/-- **§32 in `Eff`**: definedness on `D⊥` has no complementary observation when `D` has a
global element, in particular when `D` has an effective global point. -/
theorem not_exists_defined_complement_eff (D : ObservedDcpo ρₑ σₑ)
    (x : 𝟙_ Effₑ ⟶ D.dcpo.A.carrier) :
    ¬ ∃ V : 𝟙_ Effₑ ⟶ (Upper.obj (Partial.observed D).dcpo.A).carrier,
      (∀ ⦃T : Effₑ⦄ (s : T ⟶ (Partial.observed D).dcpo.A.carrier),
        Upper.Mem (Partial.observed D).dcpo.A s
            ((toUnit T ≫ Upper.top D.dcpo.A) ≫ Partial.plus D.dcpo.A) →
          Upper.Mem (Partial.observed D).dcpo.A s (toUnit T ≫ V) → Truth.Degenerate ρₑ T) ∧
        ∀ ⦃T : Effₑ⦄ (s : T ⟶ (Partial.observed D).dcpo.A.carrier),
          Locally T (fun S d =>
            Upper.Mem (Partial.observed D).dcpo.A (d ≫ s)
                ((toUnit S ≫ Upper.top D.dcpo.A) ≫ Partial.plus D.dcpo.A) ∨
              Upper.Mem (Partial.observed D).dcpo.A (d ≫ s) (toUnit S ≫ V)) := by
  rintro ⟨V, hdisj, hcover⟩
  refine not_degenerate_eff (Partial.degenerate_of_defined_complement D
    x (V := V) (fun T e s h h' => ?_) fun T e s => ?_)
  · rw [toUnit_unique e (toUnit T)] at h'
    exact hdisj s h h'
  · refine (hcover s).map fun S d h => h.imp_right fun k => ?_
    have he : toUnit S ≫ V = d ≫ e ≫ V := by
      rw [← Category.assoc, toUnit_unique (d ≫ e) (toUnit S)]
    exact he ▸ k

/-- **§32 in `Eff`**: definedness on `D⊥` has no effective Boolean decision when `D` has a
global element, in particular when `D` has an effective global point. -/
theorem not_exists_defined_decision_eff (D : ObservedDcpo ρₑ σₑ)
    (x : 𝟙_ Effₑ ⟶ D.dcpo.A.carrier) :
    ¬ ∃ d : Partial.observed D ⟶ DiscreteDcpo.two σₑ hDₑ,
      ∀ ⦃T : Effₑ⦄ (s : T ⟶ (Partial.observed D).dcpo.A.carrier),
        Truth.Holds ρₑ (s ≫ d.map.f.arrow ≫ (Truth.decidable ρₑ).arrow) ↔
          ∃ y : T ⟶ D.dcpo.A.carrier,
            s = y ≫ (omegaLift ρₑ D.dcpo.A.carrier).defined := fun ⟨d, hd⟩ =>
  not_degenerate_eff
    (Partial.degenerate_of_defined_decision D hDₑ x d hd)

/-! ## §34 -/

/-- **§34 in `Eff`**: no partial map extends all powers `bⁿ` of the loop branch of the feedback
map `successorLoop`. -/
theorem powers_incompatible_eff {X Y : Effₑ}
    (g : X ⟶ (partialClassifier_eff (Y ⨿ (𝒩ₑ).N)).obj) :
    ¬ ∃ h : (𝒩ₑ).N ⟶ (partialClassifier_eff (𝒩ₑ).N).obj, ∀ n : 𝟙_ Effₑ ⟶ (𝒩ₑ).N,
      FiniteReturns.ExtLE (lift (toUnit _ ≫ n) (𝟙 _) ≫ FiniteReturns.power 𝒩ₑ hDₑ
        (FiniteReturns.branchB hDₑ bot_mem_sigma (FiniteReturns.successorLoop 𝒩ₑ g))) h := by
  rintro ⟨h, hh⟩
  refine not_degenerate_eff (FiniteReturns.degenerate_of_common_extension hDₑ bot_mem_sigma g
    (hh (𝒩ₑ).zero) ?_)
  have k := hh ((𝒩ₑ).zero ≫ (𝒩ₑ).succ)
  rwa [← Category.assoc] at k

end EffectiveDomainTheory.Relative
