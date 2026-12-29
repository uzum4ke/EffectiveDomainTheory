import EffectiveDomainTheory.Semidecidability.OracleEnumeration
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveDomainTheory.Programs.ExtensionalDecisions

/-!
# The model principles in the oracle realizability toposes

This file is an extension (see the Extensions section of `docs/standalone-index.md`): the
manuscript has no oracles. It comes from §6.6.2 of the earlier manuscript, *Synthetic Algorithmic
Information and Randomness*: "They are validated in the effective topos and its oracle versions".

The algebra `K₁^Z` is numerical (`Oracle.isNumerical`), so the model principles hold in
`RT(K₁^Z, K₁^Z)` for every `Z ⊆ ℕ` (`Oracle.modelPrinciples`), and with them the theorems of
§§35–37 and 39.3: `Oracle.syntheticModel`, `Oracle.intrinsicTheory`, `Oracle.halting_undecidable`
and `Oracle.indexTheory`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace Oracle

/-- **The model principles hold in the oracle realizability topos `RT(K₁^Z, K₁^Z)`.** -/
theorem modelPrinciples (Z : Set ℕ) :
    ModelPrinciples truthRepresentation (Relative.sigmaTruth.{0, v} (algebra Z).absolute)
      (Relative.modelNumerals.{0, v} (algebra Z).absolute) :=
  (isNumerical Z).modelPrinciples

variable (Z : Set ℕ)

/-- The partial-map classifiers of `RT(K₁^Z, K₁^Z)`. -/
abbrev partialMaps (Y : RealizabilityObject.{0, v} (algebra Z).absolute) :
    PartialMapClassifier truthRepresentation
      (Relative.sigmaTruth.{0, v} (algebra Z).absolute) Y :=
  PartialSingleton.classifier (modelPrinciples Z).dominance Y

/-- **Theorem 35.5 in `RT(K₁^Z, K₁^Z)`.** -/
theorem syntheticModel : SyntheticModel truthRepresentation.{0, v}
    (Relative.modelNumerals.{0, v} (algebra Z).absolute) :=
  (modelPrinciples Z).syntheticModel

/-- **The intrinsic theory of §§35–37 in `RT(K₁^Z, K₁^Z)`.** -/
theorem intrinsicTheory : IntrinsicTheory (modelPrinciples.{v} Z) (partialMaps Z) :=
  (modelPrinciples Z).intrinsicTheory (partialMaps Z)

/-- **Halting is undecidable in `RT(K₁^Z, K₁^Z)`.** -/
theorem halting_undecidable :
    ¬ ∃ b, IsHaltingDecision (modelPrinciples.{v} Z) (partialMaps Z) b :=
  (intrinsicTheory.{v} Z).halting_undecidable
    (Relative.not_degenerate_unit.{0, v} (algebra Z).absolute)

/-- **§39.3 in the oracle-effective toposes.** -/
theorem indexTheory (Z : Set ℕ) : IndexTheory (modelPrinciples.{v} Z) (partialMaps Z) :=
  (modelPrinciples Z).indexTheory (partialMaps Z)

end Oracle

end EffectiveDomainTheory
