import EffectiveDomainTheory.Semidecidability.Overtness
import EffectiveDomainTheory.Semidecidability.StrongLifting
import EffectiveTopos.Topos.Partiality.SemidecidableLogic

/-! # The effective-topos instance

The finite-hit stream program, the Rosolini dominance law, and numerical search
are imported from EffectiveTopos. The comparison is on classified spans, not only
on truth values or global points.
-/

noncomputable section

universe u

namespace EffectiveDomainTheory.EffectiveToposModel

open EffectiveTopos EffectiveTopos.Partiality EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

abbrev E := NativeExactCompletion.{u}

theorem sigma_is_finiteHit_image :
    semidecidableTruth.{u} =
      rosoliniImage (finiteHitAlong truthRepresentation
        (Assembly.quotientMap (Assembly.fst streams Assembly.naturalNumbers))
        (Assembly.quotientMap (Assembly.evaluation Assembly.naturalNumbers bits))
        (Subobject.mk (bitPoint true))) := by
  change imageSubobject streamObservation = imageSubobject _
  exact congrArg (fun f => imageSubobject f)
    (truthRepresentation.homEquiv.eq_symm_apply.mpr streamObservation_exists)

theorem nat_overt : Overt truthRepresentation semidecidableTruth.{u} naturalNumbers := by
  intro X
  rw [← braiding_hom_fst naturalNumbers X]
  exact (preservesSemidecidable_iso (β_ naturalNumbers X).hom).comp semidecidable_exists_nat

abbrev nativeClassifier (Y : E.{u}) :
    PartialMapClassifier truthRepresentation semidecidableTruth Y where
  obj := RosoliniLift Y
  defined := liftUnit rosoliniDominance Y
  mono_defined := inferInstance
  admissible := unit_domain rosoliniDominance Y
  universal := by
    intro U X m _ v hm
    exact existsUnique_classifying rosoliniDominance m hm v

/-- The generic lift classifies exactly the same domains and values as the native lift. -/
def genericLiftIso (Y : E.{u}) :
    PartialSingleton.Lift truthRepresentation semidecidableTruth Y ≅ RosoliniLift Y :=
  (PartialSingleton.classifier rosoliniDominance Y).comparisonIso (nativeClassifier Y)

theorem native_bind {X Y : E.{u}} (f : X ⟶ RosoliniLift Y) :
    PartialMapClassifier.bind rosoliniDominance nativeClassifier f =
      liftBind rosoliniDominance f := by
  apply (nativeClassifier Y).hom_ext
  intro T x y
  exact (PartialMapClassifier.bind_value rosoliniDominance nativeClassifier f x y).trans
    (EffectiveTopos.Partiality.bind_value rosoliniDominance f x y).symm

theorem native_composite {U V X Y Z : E.{u}} (m : U ⟶ X) [Mono m] (n : V ⟶ Y) [Mono n]
    (v : U ⟶ Y) (w : V ⟶ Z) (hm : Semidecidable (Subobject.mk m))
    (hn : Semidecidable (Subobject.mk n)) :
    IsPullback (pullback.fst n v ≫ w) (pullback.snd n v ≫ m) (liftUnit rosoliniDominance Z)
      ((nativeClassifier Y).name m v hm ≫
        liftBind rosoliniDominance ((nativeClassifier Z).name n w hn)) := by
  rw [← native_bind]
  exact PartialMapClassifier.bind_pullback rosoliniDominance nativeClassifier
    ((nativeClassifier Y).name_pullback m v hm) ((nativeClassifier Z).name_pullback n w hn)

end EffectiveDomainTheory.EffectiveToposModel
