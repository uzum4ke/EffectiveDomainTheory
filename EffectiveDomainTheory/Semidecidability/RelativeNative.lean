import EffectiveDomainTheory.Semidecidability.RelativeModel
import EffectiveDomainTheory.Semidecidability.EffectiveToposModel
import EffectiveTopos.Topos.NaturalNumbersUniqueness

/-!
# `RT(K₁, K₁)` is the effective topos, with the same `Σ` (§4)

§4 says that for `B = A = K₁` the relative construction is Hyland's effective topos `Eff`.
Upstream `EffectiveTopos` builds `Eff` as `NativeExactCompletion`, the exact completion of
assemblies over its verified machine algebra `TuringMachine.nativeAlgebra`, with every element
permitted. This is literally `RT(K₁, K₁)` for that algebra, so every relative construction of
Part IV applies to it. Upstream defines Σ there from its own stream and numeral objects, whose names
are raw numbers. The relative Σ uses Curry numerals and Boolean combinators. This file shows
the two agree.

* `finiteHit_comparison`, `rosoliniImage_finiteHit_eq`: in any cartesian closed regular
  category, the image of the generic finite-hit map `2ᴺ → Ω` does not change when `N` and
  `2` are replaced by isomorphic objects carrying the same `true`.
* `embeddedExponentialIso_finiteHit`: for assemblies `X`, `Y` the generic finite-hit map is the
  existential along `X` of `true` pulled back along evaluation, read on the assembly
  exponential `Y^X`.
* `semidecidableTruth_finiteHit`: upstream's Σ is the Rosolini image of `finiteHit` on its
  numerals and bits.
* `numeralIso`: the relative numerals and upstream's numerals are isomorphic natural numbers
  objects (`IsNaturalNumbersObject.iso`). `bitIso`: the two Boolean objects are isomorphic
  coproducts `1 + 1`, matching `true`.
* `sigmaTruth_native`: **the relative Σ of `RT(K₁, K₁)` is upstream's Σ.** Consequently
  `semidecidable_native_iff`: relative and native semidecidability agree.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

/-! ### Invariance of the finite-hit image -/

section Generic

variable {C : Type w} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)

/-- Reindexing `2ᴺ` along `φ : N ≅ N'` and a map of Booleans that pulls `true` back to `true`
carries the finite-hit observation of `N'` to that of `N`. -/
theorem finiteHit_comparison {N N' Bit Bit' : C} (φ : N ≅ N') (β : Bit ⟶ Bit')
    {T : Subobject Bit} {T' : Subobject Bit'} (hT : (Subobject.pullback β).obj T' = T) :
    ((ihom N).map β ≫ (MonoidalClosed.pre φ.inv).app Bit') ≫ finiteHit ρ N' T' =
      finiteHit ρ N T := by
  apply ρ.homEquiv.injective
  rw [finiteHit_in_context]
  have hu : MonoidalClosed.uncurry ((ihom N).map β ≫ (MonoidalClosed.pre φ.inv).app Bit') =
      φ.inv ▷ _ ≫ (ihom.ev N).app Bit ≫ β := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, ← Category.assoc,
      whisker_exchange, Category.assoc, ihom.ev_naturality]
  have hs : φ.inv ▷ ((ihom N).obj Bit) ≫ snd N ((ihom N).obj Bit) =
      snd N' ((ihom N).obj Bit) := whiskerRight_snd _ _
  rw [hu, Subobject.pullback_comp, Subobject.pullback_comp, hT, ← hs, Subobject.exists_comp,
    Relative.exists_pullback_of_isIso]
  exact (ρ.homEquiv.apply_symm_apply _).symm

/-- The Rosolini image is invariant under isomorphic choices of `N` and of `2` with `true`. -/
theorem rosoliniImage_finiteHit_eq {N N' Bit Bit' : C} (φ : N ≅ N') (β : Bit ≅ Bit')
    {T : Subobject Bit} {T' : Subobject Bit'} (hT : (Subobject.pullback β.hom).obj T' = T) :
    rosoliniImage (finiteHit ρ N T) = rosoliniImage (finiteHit ρ N' T') := by
  have hT' : (Subobject.pullback β.inv).obj T = T' := by
    rw [← hT, ← Subobject.pullback_comp, β.inv_hom_id, Subobject.pullback_id]
  apply le_antisymm
  · rw [← finiteHit_comparison ρ φ β.hom hT]
    exact imageSubobject_comp_le _ _
  · rw [← finiteHit_comparison ρ φ.symm β.inv hT']
    exact imageSubobject_comp_le _ _

end Generic

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

variable {A : Type u} {p : RelativePCA A}

/-- On an assembly exponential `Y^X`, the generic finite-hit map is `∃ x, ev(s, x) ∈ T`. -/
theorem embeddedExponentialIso_finiteHit (X Y : Assembly.{u, max u v} p)
    (T : Subobject (Assembly.quotientObject Y)) :
    (Assembly.embeddedExponentialIso X Y).hom ≫
        finiteHit truthRepresentation (Assembly.quotientObject X) T =
      finiteHitAlong truthRepresentation
        (Assembly.quotientMap (Assembly.fst (Assembly.exponential X Y) X))
        (Assembly.quotientMap (Assembly.evaluation X Y)) T := by
  apply truthRepresentation.homEquiv.injective
  rw [finiteHit_in_context, MonoidalClosed.uncurry_eq, Assembly.embeddedExponentialIso_evaluation,
    Assembly.embeddedEvaluation, finiteHitAlong, Equiv.apply_symm_apply]
  let φ := (β_ (Assembly.quotientObject X)
      (Assembly.quotientObject (Assembly.exponential X Y))).hom ≫
    (Assembly.productComparisonIso (Assembly.exponential X Y) X).inv
  have hφ : φ ≫ Assembly.quotientMap (Assembly.fst (Assembly.exponential X Y) X) =
      snd (Assembly.quotientObject X) (Assembly.quotientObject (Assembly.exponential X Y)) := by
    have : (Assembly.productComparisonIso (Assembly.exponential X Y) X).inv ≫
        Assembly.quotientMap (Assembly.fst _ _) = productFst _ _ := by
      rw [Iso.inv_comp_eq]
      exact (RealizabilityObject.pairLift_fst _ _).symm
    simp only [φ, Category.assoc, this]
    exact braiding_hom_fst _ _
  rw [← Category.assoc, Subobject.pullback_comp, ← hφ, Subobject.exists_comp]
  exact congrArg _ (exists_pullback_of_isIso φ _)

end Relative

namespace NativeComparison

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Partiality
open EffectiveTopos.RealizabilityObject Relative

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- Upstream's Σ is the Rosolini image of the generic finite-hit map on its numerals. -/
theorem semidecidableTruth_finiteHit :
    semidecidableTruth.{v} =
      rosoliniImage (finiteHit truthRepresentation naturalNumbers.{v}
        (Subobject.mk (bitPoint.{v} true))) := by
  have h : Partiality.streamObservation.{v} =
      Partiality.streamObjectIso.hom ≫ finiteHit truthRepresentation naturalNumbers.{v}
        (Subobject.mk (bitPoint.{v} true)) := by
    rw [Partiality.streamObjectIso, embeddedExponentialIso_finiteHit.{0, v}]
    exact truthRepresentation.homEquiv.eq_symm_apply.mpr Partiality.streamObservation_exists
  unfold semidecidableTruth
  simp only [h]
  exact imageSubobject_iso_comp _ _

/-- The relative numerals and upstream's numerals: isomorphic natural numbers objects. -/
def numeralIso : numeralObject.{0, v} K₁ ≅ naturalNumbers.{v} :=
  (numeralObject_isNNO.{0, v} K₁).iso naturalNumbers_isNNO.{v}

/-- The relative Booleans and upstream's Booleans: both are `1 + 1` on the same terminal. -/
def bitIso : Relative.bitObject.{0, v} K₁ ≅ (Partiality.bitObject : NativeExactCompletion.{v}) :=
  (Relative.bitCoproduct.{0, v} K₁).coconePointUniqueUpToIso Partiality.bitCoproduct.{v}

theorem bitPoint_bitIso (b : Bool) :
    Relative.bitPoint.{0, v} K₁ b ≫ bitIso.{v}.hom = Partiality.bitPoint b := by
  cases b
  · exact (Relative.bitCoproduct.{0, v} K₁).comp_coconePointUniqueUpToIso_hom
      Partiality.bitCoproduct.{v} ⟨WalkingPair.left⟩
  · exact (Relative.bitCoproduct.{0, v} K₁).comp_coconePointUniqueUpToIso_hom
      Partiality.bitCoproduct.{v} ⟨WalkingPair.right⟩

theorem pullback_trueBit :
    (Subobject.pullback bitIso.{v}.hom).obj (Subobject.mk (Partiality.bitPoint true)) =
      trueBit.{0, v} K₁ :=
  Subobject.pullback_obj_mk (IsPullback.of_horiz_isIso (fst := 𝟙 (globalOne.{0, v} K₁))
    (snd := Relative.bitPoint.{0, v} K₁ true) ⟨by rw [Category.id_comp, bitPoint_bitIso]⟩)

/-- **§4**: for `B = A = K₁` the relative `Σ` is the Σ of the effective topos. -/
theorem sigmaTruth_native : sigmaTruth.{0, v} K₁ = semidecidableTruth.{v} := by
  rw [← rosoliniImage_finiteHit, semidecidableTruth_finiteHit]
  exact rosoliniImage_finiteHit_eq truthRepresentation numeralIso bitIso pullback_trueBit

/-- Relative semidecidability in `RT(K₁, K₁)` is semidecidability in `Eff`. -/
theorem semidecidable_native_iff {X : NativeExactCompletion.{v}} (P : Subobject X) :
    Relative.Semidecidable.{0, v} (p := K₁) P ↔ Partiality.Semidecidable P := by
  rw [Relative.Semidecidable, sigmaTruth_native]

end NativeComparison

end EffectiveDomainTheory
