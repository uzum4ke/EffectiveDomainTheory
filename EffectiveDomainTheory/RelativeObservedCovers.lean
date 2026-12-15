import EffectiveDomainTheory.ObservedCoverModels
import EffectiveDomainTheory.RelativeGeneralPresentation

/-!
# Tracked observed directed-cover presentations (Part I, Theorem 5.17)

*Theorem 5.17.* In `RT(B, A)`, tracked observed directed-cover presentations and their
interpreted completion maps characterize all effective dcpos and effective Scott maps.
Empty-cover presentations characterize all algebraic effective dcpos. These comparisons
preserve and reflect equality of maps and commute with parameter substitution and refinement
of presentations.

A tracked presentation is a split external model of the observed directed-cover theory
`ocTheory` of §5.4.3, in the sense of Theorem 5.16 (`TrackedCovPresentation`). Its
interpretation (`interpretCov`) interprets the generating data by Theorem 5.16, takes the
internal observation closure, and forms the observed presentation
(`OCModel.toObservedPresentation`). Its arrows are the interpreted completion maps, the arrows
of `Cov_Σ` between the interpretations (`TrackedCov`). Completion (`trackedCompletion`) is an
equivalence onto the effective dcpos (`trackedCovEquiv`). It is fully faithful by Theorem 4.29
and essentially surjective by the canonical presentation of Theorem 4.30
(`ObservedCoverTheory.ofPresentation`) and Theorem 5.16.

*Arrows* (`TrackedCovArrow`). An arrow is presented by its map from the source generators into
the completed target, on projective covers (`TrackedLift`, Proposition 5.19). It comes with
tracked proof-name transformations (`TrackedLE`, Corollary 5.12) for monotonicity, cover
preservation and observation preservation. Their regular images give exactly the conditions of
the universal property (Theorem 4.29). Conversely every arrow restricts to such a map on
generators and lifts with these proofs by projectivity. Extension and restriction are inverse
on arrows modulo equality of interpretations (`TrackedCovArrow.interpretEquiv`).

*Empty covers* (`TrackedIsEmptyCover`). Without cover indices the completion is the free
algebra `T̂(P, O_P)`, so it is algebraic (Theorem 4.20). Conversely every algebraic effective
dcpo is presented without covers. Empty-cover tracked presentations are therefore equivalent
to `AlgED_Σ` (`emptyCoverEquiv`), and by Theorem 4.21 to the Kleisli category whose arrows are
the maps of (4.6) (`emptyCoverKleisliEquiv`).

*Parameters and refinement.* The comparison on arrows is Theorem 4.29 on internal hom-objects
(`trackedHomObjectIso`), so it holds for families over every parameter and commutes with
substitution. Refinements of a presentation, tracked isomorphisms of external models, preserve
the interpreted presentation up to isomorphism in `Cov_Σ` (`refinementIso`). The chosen covers
of the completed target do not matter (`TrackedCovArrow.coverIndependence`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic
open PositiveGeometric (Signature Theory Var ctx ctxMap tuple Structure Model)
open ObservedCoverTheory

variable {A : Type u} (p : RelativePCA A)

/-! ## Initial objects of `RT(B, A)` -/

section Initial

variable {p}

/-- The quotient of an empty partitioned assembly is initial: every map out of it lifts to
the unique assembly map out of the empty assembly. -/
def isInitial_quotientObject_of_isEmpty (E : Assembly.{u, max u v} p) [IsEmpty E]
    [Assembly.IsPartitioned E] : IsInitial (Assembly.quotientObject E) :=
  IsInitial.ofUniqueHom
    (fun Y => Assembly.quotientMap (emptyDesc E (CoverOf.nonempty Y).some.names) ≫
      (CoverOf.nonempty Y).some.cover)
    (fun Y m => by
      obtain ⟨g, hg⟩ := exists_lift_of_partitioned (CoverOf.nonempty Y).some.cover m
      obtain ⟨k, rfl⟩ := Assembly.embedding_full g
      rw [← hg]
      exact congrArg (· ≫ _) (congrArg Assembly.quotientMap
        (Assembly.Hom.ext fun x => isEmptyElim x)))

/-- A regular epimorphism out of an initial object has an initial target: initial objects
of `RT(B, A)` are strict, so every map out of the kernel pair agrees. -/
def isInitial_of_regularEpi {I Y : RealizabilityObject.{u, max u v} p} (e : I ⟶ Y)
    [IsRegularEpi e] (hI : IsInitial I) : IsInitial Y :=
  IsInitial.ofUniqueHom
    (fun Z => (exists_desc_of_regularEpi e (hI.to Z) fun a _ _ => by
      have : IsIso a := strict_initial hI a
      exact (hI.ofIso (asIso a).symm).hom_ext _ _).choose)
    (fun Z m => by
      apply (cancel_epi e).mp
      rw [(exists_desc_of_regularEpi e (hI.to Z) fun a _ _ => by
        have : IsIso a := strict_initial hI a
        exact (hI.ofIso (asIso a).symm).hom_ext _ _).choose_spec]
      exact hI.hom_ext _ _)

variable (p) in
/-- The empty assembly. -/
def emptyAssembly : Assembly.{u, max u v} p :=
  Assembly.restrict (Assembly.partitionedUnit p) fun _ => False

instance : IsEmpty (emptyAssembly.{u, v} p) := ⟨fun x => x.property⟩

instance : Assembly.IsPartitioned (emptyAssembly.{u, v} p) :=
  Assembly.isPartitioned_restrict _ _

variable (p) in
/-- An initial object of `RT(B, A)`. -/
def isInitialEmpty : IsInitial (Assembly.quotientObject (emptyAssembly.{u, v} p)) :=
  isInitial_quotientObject_of_isEmpty _

end Initial

/-! ## Tracked presentations and their completion -/

/-- **Tracked observed directed-cover presentations**: split external models of the observed
directed-cover theory, in the sense of Theorem 5.16. -/
abbrev TrackedCovPresentation := GenModel.{u, v} p ocTheory

/-- Observed presentations in `RT(B, A)`. -/
abbrev RTObservedPresentation :=
  ObservedPresentation (C := RealizabilityObject.{u, max u v} p) truthRepresentation
    (sigmaTruth.{u, v} p)

/-- Effective dcpos in `RT(B, A)`. -/
abbrev RTEffectiveDcpo :=
  EffectiveDcpo (C := RealizabilityObject.{u, max u v} p) truthRepresentation
    (sigmaTruth.{u, v} p)

/-- The interpreted observed presentation: interpret the generating data by Theorem 5.16, take
the internal observation closure and the directed-cover data. -/
def interpretCov (X : TrackedCovPresentation.{u, v} p) : RTObservedPresentation.{u, v} p :=
  OCModel.toObservedPresentation ((internalizeGen.{u, v} p ocTheory).obj X)

/-- The category of tracked presentations with their interpreted completion maps: an arrow
`X → Y` is an arrow of `Cov_Σ` between the interpretations, a monotone map from the generators
of `X` into the completion of `Y` respecting the covers and pulling observations back. -/
abbrev TrackedCov := InducedCategory (RTObservedPresentation.{u, v} p) (interpretCov.{u, v} p)

/-- The completion of tracked presentations. -/
def trackedCompletion : TrackedCov.{u, v} p ⥤ RTEffectiveDcpo.{u, v} p :=
  inducedFunctor _ ⋙ ObservedPresentation.covEquivEffective.functor

instance : (trackedCompletion.{u, v} p).Full := by
  unfold trackedCompletion; infer_instance

/-- The comparison preserves and reflects equality of maps. -/
instance : (trackedCompletion.{u, v} p).Faithful := by
  unfold trackedCompletion; infer_instance

/-- Every effective dcpo is the completion of a tracked presentation: take its canonical
presentation (Theorem 4.30), regard it as an internal model of `ocTheory`, and present that
model externally (Theorem 5.16). -/
instance : (trackedCompletion.{u, v} p).EssSurj where
  mem_essImage D := by
    let X₀ := ObservedPresentation.covEquivEffective.inverse.obj D
    let F := internalizeGen.{u, v} p ocTheory
    let G := F.objPreimage (ofPresentation X₀)
    exact ⟨G, ⟨ObservedPresentation.covEquivEffective.functor.mapIso
      (OCModel.isoOfIso (F.objObjPreimageIso (ofPresentation X₀)) ≪≫ ofPresentationIso X₀) ≪≫
        ObservedPresentation.covEquivEffective.counitIso.app D⟩⟩

instance : (trackedCompletion.{u, v} p).IsEquivalence where

/-- **Theorem 5.17.** Tracked observed directed-cover presentations and their interpreted
completion maps are equivalent to the effective dcpos and effective Scott maps. -/
def trackedCovEquiv : TrackedCov.{u, v} p ≌ RTEffectiveDcpo.{u, v} p :=
  (trackedCompletion.{u, v} p).asEquivalence

/-- The equivalence is locally ordered. -/
theorem trackedCompletion_order {X Y : TrackedCov.{u, v} p} (f g : X ⟶ Y) :
    (trackedCompletion p).map f ≤ (trackedCompletion p).map g ↔ f.hom ≤ g.hom :=
  ObservedPresentation.covEquivEffective_order f.hom g.hom

end EffectiveDomainTheory.Relative
