import EffectiveDomainTheory.Semidecidability.RelativeNative
import EffectiveTopos.Topos.Partiality.Comparison

/-!
# The reference comparison of `RT(K₁, K₁)`

This file is an extension: the manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

§5.6 identifies `RT(K₁, K₁)` with the effective topos. Upstream `EffectiveTopos` presents `K₁`
in two ways: by its verified machine algebra, whose exact completion is `NativeExactCompletion`,
and by its reference Kleene algebra, whose exact completion is `ReferenceExactCompletion`. The
two are equivalent by `nativeReferenceEquivalence`, and upstream transports `Σ`, admissibility
and the Rosolini lift along it.

`RT(K₁, K₁)` is literally `NativeExactCompletion`, and `RelativeNative` and `EffectiveToposModel`
show that its relative `Σ` and its generic lift are the native ones. This file composes the two
comparisons. The manuscript does not use the reference numbering. The file records that Part I's
`Σ`, semidecidability and partial-map classifier of `RT(K₁, K₁)` match those of the reference
model under the upstream equivalence.

* `sigmaReferenceIso`: the equivalence carries the relative `Σ` of `RT(K₁, K₁)` to the reference
  `Σ`.
* `semidecidable_reference_iff`: a mono is relatively semidecidable in `RT(K₁, K₁)` exactly when
  its image is admissible for the reference dominance.
* `referenceLiftIso`: the equivalence carries the generic lift `L Y` of Part I to the reference
  lift of the image of `Y`.
* `reference_bind`: this comparison preserves Kleisli extension, so sequential execution and
  not only the lift objects is preserved.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.NativeComparison

open CategoryTheory EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Partiality
open EffectiveTopos.RealizabilityObject EffectiveDomainTheory.EffectiveToposModel

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
local notation "F" => nativeReferenceEquivalence.functor

/-- **The relative `Σ` of `RT(K₁, K₁)` is carried to the reference `Σ`.** -/
def sigmaReferenceIso :
    (F).obj (Relative.sigmaTruth.{0, v} K₁ : NativeExactCompletion.{v}) ≅
      (referenceSigma.{v} : ReferenceExactCompletion.{v}) :=
  (F).mapIso (eqToIso (congrArg (fun S : Subobject _ => (S : NativeExactCompletion.{v}))
    sigmaTruth_native.{v})) ≪≫ sigmaComparison

/-- **Relative semidecidability in `RT(K₁, K₁)` is reference admissibility.** -/
theorem semidecidable_reference_iff {U X : NativeExactCompletion.{v}} (m : U ⟶ X) [Mono m] :
    ReferenceAdmissible (Subobject.mk ((F).map m)) ↔
      Relative.Semidecidable.{0, v} (p := K₁) (Subobject.mk m) :=
  (map_admissible_iff m).trans (semidecidable_native_iff _).symm

/-- **The generic lift of `RT(K₁, K₁)` is carried to the reference lift.** -/
def referenceLiftIso (Y : NativeExactCompletion.{v}) :
    (F).obj (PartialSingleton.Lift truthRepresentation semidecidableTruth Y) ≅
      Lift referenceSigma ((F).obj Y) :=
  (F).mapIso (genericLiftIso Y) ≪≫ liftComparisonIso Y

/-- **The reference comparison preserves Kleisli extension of the generic lift.** -/
theorem reference_bind {X Y : NativeExactCompletion.{v}} (f : X ⟶ RosoliniLift Y) :
    (F).map (PartialMapClassifier.bind rosoliniDominance nativeClassifier f) ≫ compareLift Y =
      compareLift X ≫ liftBind referenceDominance ((F).map f ≫ compareLift Y) := by
  rw [native_bind]
  exact compareLift_bind f

end EffectiveDomainTheory.NativeComparison
