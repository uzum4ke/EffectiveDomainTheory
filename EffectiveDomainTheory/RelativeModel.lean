import EffectiveDomainTheory.RelativeSigma

/-!
# `RT(B, A)` as a model of the generic finite-hit interface (Theorem 4.15)

The generic theory is stated for an arbitrary topos with a Rosolini object, given as the image
of the generic observation `finiteHit ρ N 1 : 2ᴺ → Ω` (`EffectiveDomainTheory.Rosolini`).
This file identifies the realizability Σ of `RT(B, A)` with that image:

* `streamObservation_exists`: the realizability observation is the internal existential along
  `N` of the pullback of `true` along evaluation.
* `streamObjectIso_finiteHit`: through the exponential comparison `2ᴺ ≅ streams`, the generic
  `finiteHit` is the realizability observation.
* `isRosoliniDominant`: Theorem 4.15 in the generic vocabulary. The canonical Rosolini object
  `rosoliniImage (finiteHit ρ N 1)` of `RT(B, A)` is a dominance.
* `numerals_overt_generic`: `N` is overt for this Rosolini object.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Programs
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} (p : RelativePCA A)

instance (b : Bool) : Mono (bitPoint.{u, v} p b) := globalOneIsTerminal.mono_from _

/-- The subobject `true ↪ 2`. -/
abbrev trueBit : Subobject (bitObject.{u, v} p) := Subobject.mk (bitPoint p true)

instance : Mono (Assembly.constPoint (Assembly.partitionedUnit.{u, max u v} p)
    (bitAssemblyPoint.{u, v} p true)) :=
  Assembly.mono_of_injective _ fun _ _ _ => Subsingleton.elim _ _

variable {p}

/-- Along an isomorphism, the existential undoes the pullback. -/
theorem exists_pullback_of_isIso {C : Type*} [Category C] [HasPullbacks C] [HasImages C]
    {X Y : C} (f : X ⟶ Y) [IsIso f] (S : Subobject Y) :
    (Subobject.«exists» f).obj ((Subobject.pullback f).obj S) = S := by
  obtain ⟨T, rfl⟩ : ∃ T, (Subobject.map f).obj T = S :=
    ⟨(Subobject.map (inv f)).obj S, (Subobject.mapIsoToOrderIso (asIso f)).right_inv S⟩
  rw [Subobject.exists_iso_map, Subobject.pullback_map_self]

/-- The observation of a stream is the existential, along `N`, of the pullback of `true` along
evaluation. It is internal: it holds in every context, not only at global points. -/
theorem streamObservation_exists :
    classifiedSubobject (streamObservation.{u, v} p) =
      (Subobject.«exists» (Assembly.quotientMap (Assembly.fst (streams.{u, v} p)
        (numerals.{u, v} p)))).obj ((Subobject.pullback (Assembly.quotientMap
          (Assembly.evaluation (numerals.{u, v} p) (bits.{u, v} p)))).obj (trueBit p)) := by
  unfold trueBit bitPoint assemblyPoint
  rw [mk_quotientMap_eq, denoteRaw_pullback,
    ← denoteRaw_meet_realizes, denoteRaw_exists _ _ (meet_left p _ _)]
  change denoteRaw (fun a s => a ∈ (hitTruth p s).down) = _
  apply le_antisymm
  · apply (denoteRaw_le_iff _ _).mpr
    refine ⟨p.abstract (0 : Fin 1) (fun _ => p.k)
      (Term.pair p.toPartialCombinatoryAlgebra (.var 0) (.atom p.k)),
      RelativePCA.abstract_mem _ (fun _ => p.k_mem)
        (RelativePCA.AtomsIn.pair trivial p.k_mem), ?_⟩
    rintro _ s ⟨a, _, rfl, ha, n, rfl, hn⟩
    refine ⟨p.pair (p.pair a (numeral p n)) p.k, by
      simp [p.app_abstract, PartialCombinatoryAlgebra.evaluate], (s, ULift.up n), rfl,
      _, _, rfl, ⟨a, _, rfl, ha, rfl⟩, PUnit.unit, rfl, ?_⟩
    exact ULift.ext hn.symm
  · apply (denoteRaw_le_iff _ _).mpr
    refine ⟨p.compose p.second (p.compose p.first p.second), by permitted, ?_⟩
    rintro _ s ⟨a, _, rfl, ha, ⟨s', n⟩, rfl, _, _, rfl, ⟨a', _, rfl, ha', rfl⟩, u, hu, hev⟩
    refine ⟨numeral p n.down, by simp [p.app_compose], n.down, rfl, ?_⟩
    exact (congrArg ULift.down hev).symm

/-- Through `2ᴺ ≅ streams`, the generic observation `finiteHit ρ N 1` is the realizability
observation. -/
theorem streamObjectIso_finiteHit :
    (streamObjectIso.{u, v} p).hom ≫
        finiteHit truthRepresentation (numeralObject.{u, v} p) (trueBit.{u, v} p) =
      streamObservation p := by
  apply truthRepresentation.homEquiv.injective
  rw [finiteHit_in_context, MonoidalClosed.uncurry_eq, streamObjectIso,
    Assembly.embeddedExponentialIso_evaluation, Assembly.embeddedEvaluation]
  change _ = classifiedSubobject _
  rw [streamObservation_exists]
  let φ := (β_ (numeralObject.{u, v} p) (streamObject.{u, v} p)).hom ≫
    (Assembly.productComparisonIso (streams.{u, v} p) (numerals.{u, v} p)).inv
  have hφ : φ ≫ Assembly.quotientMap (Assembly.fst (streams.{u, v} p) (numerals.{u, v} p)) =
      snd (numeralObject p) (streamObject p) := by
    have : (Assembly.productComparisonIso (streams.{u, v} p) (numerals.{u, v} p)).inv ≫
        Assembly.quotientMap (Assembly.fst _ _) = productFst _ _ := by
      rw [Iso.inv_comp_eq]
      exact (RealizabilityObject.pairLift_fst _ _).symm
    simp only [φ, Category.assoc, this]
    exact braiding_hom_fst _ _
  rw [← Category.assoc, Subobject.pullback_comp, ← hφ, Subobject.exists_comp]
  exact congrArg _ (exists_pullback_of_isIso φ _)

/-- **Theorem 4.15** in the generic vocabulary: the canonical Rosolini object of `RT(B, A)`,
the image of `finiteHit ρ N 1`, is the realizability Σ. -/
theorem rosoliniImage_finiteHit :
    rosoliniImage (finiteHit truthRepresentation (numeralObject.{u, v} p) (trueBit.{u, v} p)) =
      sigmaTruth.{u, v} p := by
  rw [rosoliniImage, ← imageSubobject_iso_comp (streamObjectIso.{u, v} p).hom]
  simp only [streamObjectIso_finiteHit]
  rfl

/-- **Theorem 4.15**: the canonical Rosolini object of `RT(B, A)` is a dominance. -/
theorem isRosoliniDominant :
    IsRosoliniDominant truthRepresentation (numeralObject.{u, v} p) (trueBit.{u, v} p) := by
  unfold IsRosoliniDominant
  rw [rosoliniImage_finiteHit]
  exact rosoliniDominance

/-- **Theorem 4.15**: `N` is overt for the canonical Rosolini object of `RT(B, A)`. -/
theorem numerals_overt_generic :
    Overt truthRepresentation
      (rosoliniImage (finiteHit truthRepresentation (numeralObject.{u, v} p) (trueBit.{u, v} p)))
      (numeralObject.{u, v} p) := by
  rw [rosoliniImage_finiteHit]
  exact numerals_overt

end EffectiveDomainTheory.Relative
