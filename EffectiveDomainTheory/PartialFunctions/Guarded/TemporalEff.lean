import EffectiveDomainTheory.PartialFunctions.Guarded.TemporalTheory
import EffectiveDomainTheory.PartialFunctions.Recursion.RecursionWitnesses
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# The temporal indexed theory in `Eff` (Construction 34.18, Theorem 34.19)

`TemporalTheory` constructs the temporal indexed theory of inverse diagrams in any regular
cartesian closed category with a subobject classifier, finite coproducts and a natural numbers
object, and proves Theorem 34.19 there. This file states both in `Eff = RT(K₁, K₁)`, over every
object `X` of `Eff`, with its natural numbers object `Relative.modelNumerals`. Nothing new is
constructed here.

* `Relative.temporalTheory_eff`: **Construction 34.18 in `Eff`**: `C(X) = T/Prior X`,
  `u^{C*} = (Prior u)*`, `F_X = p_X*`;
* `Relative.temporalTheorem_eff`: **Theorem 34.19 in `Eff`**, one field for each clause
  (`InverseDiagram.TemporalTheorem`).
-/

noncomputable section

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **Construction 34.18 in `Eff`**: the temporal indexed theory of inverse diagrams over an object
`X` of `Eff`. -/
abbrev temporalTheory_eff (X : RealizabilityObject.{0, v} K₁) :
    Indexed.PreIntrospectiveTheory (InverseDiagram (modelNumerals.{0, v} K₁) X) :=
  InverseDiagram.temporalTheory X (modelNumerals.{0, v} K₁)

/-- **Theorem 34.19 in `Eff`**: over every object `X` of `Eff`, the temporal theory is locally
introspective, its displayed homs are represented by `R_X(Bᴬ)`, its global interpretation is the
identity, its indexed global-element object at `A` is `▷A` with name map `next_A`, and guarded
equations have unique solutions, natural in the parameter. The same rule holds in every slice,
coherently under pullback, and gives the guarded Conway identities and the guarded cartesian
trace. -/
theorem temporalTheorem_eff (X : RealizabilityObject.{0, v} K₁) :
    InverseDiagram.TemporalTheorem (truthRepresentation.{0, v} (p := K₁)) X
      (modelNumerals.{0, v} K₁) :=
  InverseDiagram.temporalTheorem _ X _

end EffectiveDomainTheory.Relative
