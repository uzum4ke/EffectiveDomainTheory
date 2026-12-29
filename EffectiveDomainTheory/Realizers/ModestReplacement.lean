import EffectiveDomainTheory.DomainTheory.ProfileBases
import EffectiveDomainTheory.Realizers.RelativeAdequacy
import EffectiveDomainTheory.Realizers.RelativeRoundedPoints

/-!
# Every effective basis is isomorphic to a modest one

*§29, "Replacing an effective basis by a modest one".*

* `mono_precomposition`: precomposition with a cover `P ↠ Z` embeds `M^Z` in `M^P`, since products
  preserve the cover.
* `IsModestObject.power`: `M^Z` is modest for **any** object `Z` and modest `M`. For a partitioned
  cover `P ↠ Z`, the exponential `M^P` is the assembly of tracked functions `|P| → |M|`, in which a
  tracker determines at most one function because `M` is modest.
* `profile_modest`: the object of profiles `M ↪ Σ^B × Σ^B` of an effective basis is modest.
* `exists_modest_basis`: every effective basis `(B, r)` in `RT(B, A)` is isomorphic in `Ap_Σ` to an
  effective basis with a modest carrier.
* `modestBasesEquiv`: the inclusion `Ap_Σ,mod ⊆ Ap_Σ` is an equivalence.
* `split_iff_modest`, `search_iff_modest`: `A_Σ,sp` and the rounded completions in `EDcpoΣ` have the
  same objects, whether `(B, r)` ranges over all effective bases or over the modest ones.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality
open EffectiveBasis IndexedLogic InternalLogic

/-! ## `M^Z` is modest for every `Z` -/

section Precomposition

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C]

/-- Precomposition with a cover `q : P ↠ Z` embeds `M^Z` in `M^P`. -/
theorem mono_precomposition {P Z : C} (q : P ⟶ Z) [IsRegularEpi q] (M : C) :
    Mono ((MonoidalClosed.pre q).app M) where
  right_cancellation {T} f g h := by
    have hq : IsRegularEpi (q ▷ T) :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback
        (firstProjection_pullback T q).flip (show IsRegularEpi q from inferInstance)
    apply MonoidalClosed.uncurry_injective
    apply (cancel_epi (q ▷ T)).mp
    have key : ∀ k : T ⟶ (ihom Z).obj M,
        MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre q).app M) =
          q ▷ T ≫ MonoidalClosed.uncurry k := by
      intro k
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
    rw [← key f, ← key g, h]

/-- `M^Z` is a subobject of `M^P` for a cover `P ↠ Z`. -/
theorem exists_mono_precomposition {P Z : C} (q : P ⟶ Z) (hq : IsRegularEpi q) (M : C) :
    ∃ m : (ihom Z).obj M ⟶ (ihom P).obj M, Mono m := ⟨_, mono_precomposition q M⟩

end Precomposition

variable {A : Type u} {p : RelativePCA A}

/-- For an assembly `P` the exponential `M^P` is presented by the assembly of tracked functions
`|P| → |M|`. A tracker determines at most one function, by modesty of `M`. -/
theorem IsModestObject.power_assembly {M : RealizabilityObject.{u, max u v} p}
    (hM : IsModestObject M) (P : Assembly.{u, max u v} p) :
    IsModestObject ((ihom (Assembly.quotientObject P)).obj M) := by
  obtain ⟨X, _, ⟨e⟩⟩ := hM
  exact ⟨Assembly.exponential P X, inferInstance,
    ⟨Assembly.embeddedExponentialIso P X ≪≫ (ihom (Assembly.quotientObject P)).mapIso e⟩⟩

/-- **§29.** `M^Z` is modest for any object `Z` and modest `M`. -/
theorem IsModestObject.power {M : RealizabilityObject.{u, max u v} p} (hM : IsModestObject M)
    (Z : RealizabilityObject.{u, max u v} p) : IsModestObject ((ihom Z).obj M) := by
  obtain ⟨P, q, hq, hP⟩ : ∃ (P : RealizabilityObject.{u, max u v} p) (q : P ⟶ Z),
      IsRegularEpi q ∧ IsModestObject ((ihom P).obj M) := by
    obtain ⟨W⟩ := RealizabilityObject.exists_partitionedPresentation Z
    exact ⟨_, W.quotient, inferInstance, hM.power_assembly W.base⟩
  obtain ⟨m, _⟩ := exists_mono_precomposition q hq M
  exact IsModestObject.of_mono m hP

/-! ## The modest basis -/

variable [Nontrivial A]

/-- `Σ^X` is modest for every object `X`. -/
theorem sigmaPower_modest (X : RealizabilityObject.{u, max u v} p) :
    IsModestObject (sigmaPower (Ω := truthValues.{u, v} p) (sigmaTruth.{u, v} p) X :
      RealizabilityObject.{u, max u v} p) :=
  (IsModestObject.power sigma_modest X).of_iso (Subobject.underlyingIso _).symm

/-- **§29.** The object of profiles of an effective basis is modest. -/
theorem profile_modest (P : RTEffectiveBasis.{u, v} p) :
    IsModestObject P.profile.pres.B.carrier :=
  IsModestObject.of_mono (AbstractBasis.profileImage P.isEffective).arrow
    (IsModestObject.prod (sigmaPower_modest _) (sigmaPower_modest _))

/-- **§29, "Replacing an effective basis by a modest one".** Every effective basis is isomorphic,
by semidecidable approximable matrices, to one with a modest carrier. -/
theorem exists_modest_basis (P : RTEffectiveBasis.{u, v} p) :
    ∃ Q : RTEffectiveBasis.{u, v} p, IsModestObject Q.pres.B.carrier ∧ Nonempty (P ≅ Q) :=
  ⟨P.profile, profile_modest P, ⟨P.profileIso⟩⟩

instance : (ObjectProperty.ι fun P : RTEffectiveBasis.{u, v} p =>
    IsModestObject P.pres.B.carrier).EssSurj where
  mem_essImage P := ⟨⟨P.profile, profile_modest P⟩, ⟨P.profileIso.symm⟩⟩

instance : (ObjectProperty.ι fun P : RTEffectiveBasis.{u, v} p =>
    IsModestObject P.pres.B.carrier).IsEquivalence where

variable (p) in
/-- The inclusion of `Ap_Σ,mod` in the category of all effective bases is an equivalence. -/
def modestBasesEquiv : ApMod.{u, v} p ≌ RTEffectiveBasis.{u, v} p :=
  (ObjectProperty.ι fun P : RTEffectiveBasis.{u, v} p =>
    IsModestObject P.pres.B.carrier).asEquivalence

/-- **§29.** The essential image `A_Σ,sp` of the splittings `A_r` is the same for all effective
bases and for the modest ones. -/
theorem split_iff_modest
    (X : (Admitted.monad (truthRepresentation (p := p)) (sigmaTruth.{u, v} p)).Algebra) :
    (∃ P : RTEffectiveBasis.{u, v} p, Nonempty ((kleisliSplitting _).obj P ≅ X)) ↔
      ∃ P : RTEffectiveBasis.{u, v} p, IsModestObject P.pres.B.carrier ∧
        Nonempty ((kleisliSplitting _).obj P ≅ X) :=
  ⟨fun ⟨P, ⟨e⟩⟩ => ⟨P.profile, profile_modest P,
    ⟨((kleisliSplitting _).mapIso P.profileIso).symm ≪≫ e⟩⟩, fun ⟨P, _, h⟩ => ⟨P, h⟩⟩

/-- **§29.** The rounded completions of effective bases in `EDcpoΣ` are, up to isomorphism, those
of the modest ones. -/
theorem search_iff_modest
    (D : EffectiveDcpo (truthRepresentation (p := p)) (sigmaTruth.{u, v} p)) :
    (∃ P : RTEffectiveBasis.{u, v} p, Nonempty ((toEffective _).obj P ≅ D)) ↔
      ∃ P : RTEffectiveBasis.{u, v} p, IsModestObject P.pres.B.carrier ∧
        Nonempty ((toEffective _).obj P ≅ D) :=
  ⟨fun ⟨P, ⟨e⟩⟩ => ⟨P.profile, profile_modest P,
    ⟨((toEffective _).mapIso P.profileIso).symm ≪≫ e⟩⟩, fun ⟨P, _, h⟩ => ⟨P, h⟩⟩

end EffectiveDomainTheory.Relative
