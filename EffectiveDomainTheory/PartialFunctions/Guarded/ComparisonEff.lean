import EffectiveDomainTheory.PartialFunctions.Guarded.ComparisonExample
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.Realizers.EndpointRetraction
import EffectiveDomainTheory.Semidecidability.RelativeNative
import EffectiveDomainTheory.Semidecidability.RosoliniLattice

/-!
# The two monads on the topos of trees over `Eff` (§34.6)

`StagedMonad`, `InternalAdmission` and `StagedComparison` construct `J^st`, `J^int` and
`κ : J^st → J^int` over any base topos with numerals. Over `Eff = RT(K₁, K₁)` the two monads differ
at `A = ▷ΔΣ`.

* **The internal unit on `▷ΔΣ` has no retraction** (`Relative.not_split_internalUnit_eff`): a
  retraction would give a map `Ω → Σ` fixing both endpoints.
* **The family `I^p` does not come from `J^st`** (`Relative.not_staged_pointIdeal_eff`), so `κ` is
  not invertible at `▷ΔΣ` (`Relative.kappa_not_isIso_eff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject InverseDiagram

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

variable (X : RealizabilityObject.{0, v} K₁)

/-- Inverse diagrams over `X` are cartesian closed (Construction 34.18). -/
local instance : MonoidalClosed (InverseDiagram (modelNumerals.{0, v} K₁) X) :=
  InverseDiagram.monoidalClosed truthRepresentation.{0, v} X (modelNumerals.{0, v} K₁)

/-- The slices of `Eff` are cartesian closed. -/
local instance (S : RealizabilityObject.{0, v} K₁) : MonoidalClosed (Over S) :=
  Slice.monoidalClosed truthRepresentation.{0, v} S

/-- `⊤ ∈ Σ` in `Eff`. -/
theorem top_mem_sigma_eff :
    (sigmaTruth.{0, v} K₁).Factors (Truth.top truthRepresentation.{0, v}) :=
  isRosolini.top_mem

/-- The diagram `▷ΔΣ` of posets over `X`. -/
abbrev shiftedSigma_eff :
    OmegaCat (InverseDiagram.truthRepresentation X (modelNumerals.{0, v} K₁)
      truthRepresentation.{0, v}) :=
  laterConst X (modelNumerals.{0, v} K₁)
    (SemidecidableUpper.sigma truthRepresentation.{0, v} (sigmaTruth.{0, v} K₁))

/-- No map `Ω → Σ` of `Eff` fixes both endpoints. In particular `Σ ≠ Ω`. -/
theorem sigmaTruth_ne_top_eff : sigmaTruth.{0, v} K₁ ≠ ⊤ := by
  intro h
  refine not_exists_fixing_endpoints.{0, v} (p := K₁) ?_
  have k : (sigmaTruth.{0, v} K₁).Factors (𝟙 (truthValues.{0, v} K₁)) := by
    rw [h]
    exact Subobject.top_factors _
  refine ⟨(sigmaTruth.{0, v} K₁).factorThru _ k, ?_, ?_⟩
  · rw [Subobject.factorThru_arrow, Category.comp_id]
  · rw [Subobject.factorThru_arrow, Category.comp_id]

/-- **The internal unit `▷ΔΣ → J^int(▷ΔΣ)` has no retraction in `Eff`**: one would give a map
`Ω → Σ` fixing both endpoints, contradicting modesty of `Σ`. -/
theorem not_split_internalUnit_eff (x : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶ X) :
    ¬ ∃ r : (internalSubmonad X (modelNumerals.{0, v} K₁) truthRepresentation.{0, v}
        (sigmaTruth.{0, v} K₁)).obj (shiftedSigma_eff X) ⟶ shiftedSigma_eff X,
      (internalSubmonad X (modelNumerals.{0, v} K₁) truthRepresentation.{0, v}
        (sigmaTruth.{0, v} K₁)).unit (shiftedSigma_eff X) ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  exact not_exists_fixing_endpoints.{0, v} (p := K₁)
    (exists_fixing_endpoints bot_mem_sigma.{0, v} top_mem_sigma_eff.{v} x r hr)

/-- **The internally admitted family `I^p` is not stagewise admitted in `Eff`.** -/
theorem not_staged_pointIdeal_eff (x : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶ X) :
    ¬ ∃ J : const X (modelNumerals.{0, v} K₁) (truthValues.{0, v} K₁) ⟶
        (stagedIdeals (sigmaTruth.{0, v} K₁) (shiftedSigma_eff X)).carrier,
      J ≫ kappaIdeal (sigmaTruth.{0, v} K₁) (shiftedSigma_eff X) =
        sigmaPointIdeal X (modelNumerals.{0, v} K₁) bot_mem_sigma.{0, v} top_mem_sigma_eff.{v} :=
  fun h => sigmaTruth_ne_top_eff (eq_top_of_kappa _ _ x h)

/-- **`κ` is not invertible at `▷ΔΣ` in `Eff`.** -/
theorem kappa_not_isIso_eff (x : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶ X) :
    ¬ IsIso (kappa (sigmaTruth.{0, v} K₁) (shiftedSigma_eff X)).arrow := by
  intro h
  let J := internalSubmonad X (modelNumerals.{0, v} K₁) truthRepresentation.{0, v}
    (sigmaTruth.{0, v} K₁)
  let I := sigmaPointIdeal X (modelNumerals.{0, v} K₁) bot_mem_sigma.{0, v} top_mem_sigma_eff.{v}
  refine not_staged_pointIdeal_eff X x
    ⟨J.restrict I (sigmaPointIdeal_admitted _ _) ≫ inv (kappa _ _).arrow, ?_⟩
  rw [← kappa_incl, Category.assoc, IsIso.inv_hom_id_assoc]
  exact J.restrict_arrow _ _

end EffectiveDomainTheory.Relative
