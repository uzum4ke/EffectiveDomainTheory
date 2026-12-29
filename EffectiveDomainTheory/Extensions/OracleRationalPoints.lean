import EffectiveDomainTheory.DomainTheory.RationalPoints

/-!
# Global effective points of the rational-cut domain relative to an oracle

This file is an extension (see the Extensions section of `docs/standalone-index.md`): the
manuscript has no oracles. It is Example 4.45 of the earlier manuscript, *Synthetic Algorithmic
Information and Randomness*, with its Proposition 7.31. The manuscript's statement in `Eff` is
`effGlobalPoints`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject Relative

/-- Example 19.13 in `RT(K₁^Z)`, by the oracle relativization of the earlier manuscript
(Proposition 7.31 of *Synthetic Algorithmic Information and Randomness*): the global effective
points correspond to the extended reals that are lower semicomputable relative to `Z`, with
nonempty rational lower cut. -/
def oracleGlobalPoints (Z : Set ℕ) :
    {I : globalOne.{0, 0} (Oracle.algebra Z).absolute ⟶
        (ratOrder.{0, 0} (Oracle.algebra Z).absolute).presentation.rounded.carrier //
        (Points.points (sigmaTruth.{0, 0} (Oracle.algebra Z).absolute)
          (ratOrder.{0, 0} (Oracle.algebra Z).absolute).presentation.rounded
          ((ratOrder.{0, 0} (Oracle.algebra Z).absolute).presentation.obs
            (sigmaTruth.{0, 0} (Oracle.algebra Z).absolute))).Factors I} ≃
      {x : EReal // x ≠ ⊥ ∧ LowerSemicomputable (some Z) x} :=
  globalPointsEReal (Oracle.registerRealization Z)

end EffectiveDomainTheory
