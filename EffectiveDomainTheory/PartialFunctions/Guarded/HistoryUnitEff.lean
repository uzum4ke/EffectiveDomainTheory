import EffectiveDomainTheory.PartialFunctions.Guarded.ComparisonEff
import EffectiveDomainTheory.PartialFunctions.Guarded.HistoryUnit

/-!
# The internal ideal unit on `Hist Σ` over `Eff` (§36)

**The internal unit `Hist Σ → J^int(Hist Σ)` has no retraction**
(`Relative.not_split_historyUnit_eff`), although the stages of `Hist Σ` are algebras of `JΣ`. The
diagram `▷ΔΣ` is an order retract of `Hist Σ`, and a retraction for `Hist Σ` would give one for
`▷ΔΣ`, contradicting the calculation at stage one (`Relative.not_split_internalUnit_eff`).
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

local instance : MonoidalClosed (InverseDiagram (modelNumerals.{0, v} K₁) X) :=
  InverseDiagram.monoidalClosed truthRepresentation.{0, v} X (modelNumerals.{0, v} K₁)

local instance (S : RealizabilityObject.{0, v} K₁) : MonoidalClosed (Over S) :=
  Slice.monoidalClosed truthRepresentation.{0, v} S

/-- The diagram `Hist Σ` of posets over `X`. -/
abbrev sigmaHistories_eff :
    OmegaCat (InverseDiagram.truthRepresentation X (modelNumerals.{0, v} K₁)
      truthRepresentation.{0, v}) :=
  histories X (modelNumerals.{0, v} K₁)
    (SemidecidableUpper.sigma truthRepresentation.{0, v} (sigmaTruth.{0, v} K₁))

/-- **The internal unit `Hist Σ → J^int(Hist Σ)` has no retraction in `Eff`.** -/
theorem not_split_historyUnit_eff (x : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶ X) :
    ¬ ∃ a : (internalSubmonad X (modelNumerals.{0, v} K₁) truthRepresentation.{0, v}
        (sigmaTruth.{0, v} K₁)).obj (sigmaHistories_eff X) ⟶ sigmaHistories_eff X,
      (internalSubmonad X (modelNumerals.{0, v} K₁) truthRepresentation.{0, v}
        (sigmaTruth.{0, v} K₁)).unit (sigmaHistories_eff X) ≫ a = 𝟙 _ := by
  rintro ⟨a, ha⟩
  exact not_split_internalUnit_eff X x ⟨_, exists_retraction_later
    (OmegaCat.induced_separated (Truth.separated truthRepresentation.{0, v})
      (sigmaTruth.{0, v} K₁).arrow)
    (Endpoint.sigmaBot_isBottom bot_mem_sigma.{0, v}) (sigmaTruth.{0, v} K₁) a ha⟩

end EffectiveDomainTheory.Relative
