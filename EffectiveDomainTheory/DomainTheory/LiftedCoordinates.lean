import EffectiveDomainTheory.DomainTheory.LiftedPresentation
import EffectiveDomainTheory.DomainTheory.LiftedPoints

/-!
# Lifted coordinates on an effective basis (§22.1)

For an effective basis `(B, r)`, a point of the lifted completion is a rounded ideal `J`
of `1 + B` (Theorem 22.2, `AbstractBasis.observedIso`). This file checks the monad
comparison of §22.1 at these coordinates.

* `AbstractBasis.onePlus_star_mem` (in `LiftedPresentation`): `J` contains `∗`.
* `AbstractBasis.toLift_defined_iff`: the definedness of `J` is `∃b J(b̄)`.
* `AbstractBasis.mem_plus_toLift`: an observation of the defined value with
  rounded trace `S` is `∃b [J(b̄) ∧ S(b)]`.
* `AbstractBasis.exists_extent`: for `B = 1` with principal approximation, `J(∗) = ⊤` and
  `J(•̄) = p` give `p_J = p` for arbitrary `p : Ω`.
* `AbstractBasis.toLift_mem_points`, `admissible_extent_toLift`,
  `admissible_value_toLift`: a semidecidable membership predicate for `J` supplies
  semidecisions of the definedness and of every observation made after definition.
* `AbstractBasis.admissible_memberFamily_ofLift`: conversely, a semidecision of an
  extent, together with a semidecidable membership predicate for the value under the extent,
  supplies all the lifted coordinates.

The semidecision statements are read through the isomorphism of Theorem 22.2 and the
description `PtΣ(D_r) = D_r ×_{Ω^B} Σ^B` of Theorem 19.10, applied to `r` and to `r̃` on `1 + B`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace AbstractBasis

open OnePlus
open ObservedDcpo (pts)

variable {R : AbstractBasis ρ}

/-! ## Definedness and observations at coordinates -/

/-- §22.1: the definedness of a point `J` of the lifted completion is `∃b J(b̄)`. -/
theorem toLift_defined_iff (J : Γ ⟶ R.onePlus.rounded.carrier) :
    (∃ I : Γ ⟶ R.rounded.carrier, J ≫ R.toLift = I ≫ (omegaLift ρ R.rounded.carrier).defined) ↔
      Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier, R.onePlus.Mem (b ≫ bar R.B) (e ≫ J)) :=
  Iff.trans ⟨fun ⟨I, hI⟩ => ((toLift_value J I).mp hI).1, exists_toLift_value⟩
    (factors_extentSub J)

/-- §22.1: an observation of the defined value of `J` with rounded trace `S` is
`∃b [J(b̄) ∧ S(b)]`. -/
theorem mem_plus_toLift (J : Γ ⟶ R.onePlus.rounded.carrier)
    {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : R.scottLocus.Factors U) :
    Upper.Mem (Partial.obj (omegaLift ρ) R.rounded) (J ≫ R.toLift)
        (U ≫ Partial.plus R.rounded) ↔
      Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier,
        R.onePlus.Mem (b ≫ bar R.B) (e ≫ J) ∧ Upper.Mem R.B b (e ≫ U ≫ R.traceMap.arrow)) := by
  rw [Partial.mem_plus]
  constructor
  · intro h
    refine h.bind fun T e ⟨I, hI, hIU⟩ => ?_
    have hval := ((toLift_value (e ≫ J) I).mp ((Category.assoc _ _ _).trans hI)).2
    have hU' : (e ≫ U) ≫ R.traceMap.arrow ≫ R.extensionMap.arrow = e ≫ U :=
      R.traceMap_extensionMap (Subobject.factors_of_factors_right e hU)
    rw [← hU', ← Category.assoc, mem_extensionMap] at hIU
    refine hIU.map fun S d ⟨b, hb, hbS⟩ => ⟨b, ?_, ?_⟩
    · have k := (hval d b).mp hb
      simpa only [Category.assoc] using k
    · simpa only [Category.assoc] using hbS
  · intro h
    refine h.bind fun T e ⟨b, hb, hbS⟩ => ?_
    have hext : R.extentSub.Factors (e ≫ J) := (factors_extentSub (e ≫ J)).mpr
      (Locally.here ⟨b, by rw [Category.id_comp]; exact hb⟩)
    obtain ⟨I, hI⟩ := exists_toLift_value hext
    have hval := ((toLift_value (e ≫ J) I).mp hI).2
    refine Locally.here ⟨I, ?_, ?_⟩
    · rw [Category.id_comp, ← Category.assoc]
      exact hI
    · have hU' : (e ≫ U) ≫ R.traceMap.arrow ≫ R.extensionMap.arrow = e ≫ U :=
        R.traceMap_extensionMap (Subobject.factors_of_factors_right e hU)
      rw [Category.id_comp, ← hU', ← Category.assoc, mem_extensionMap]
      refine Locally.here ⟨b, ?_, ?_⟩
      · rw [Category.id_comp]
        have k := (hval (𝟙 T) b).mpr (by rw [Category.id_comp]; exact hb)
        rwa [Category.id_comp] at k
      · simpa only [Category.id_comp, Category.assoc] using hbS

/-! ## Arbitrary extents -/

/-- §22.1: **every truth value is an extent.** Let `B = 1` with principal approximation. For a
truth value `p` in a context `Γ` there is a rounded ideal `J` of `1 + B` with `J(∗) = ⊤` and
`J(•̄) = p`, and its extent is `p_J = p`. -/
theorem exists_extent (P : Subobject Γ) :
    ∃ J : Γ ⟶ (algebraic ρ (OmegaCat.unitCategory ρ)).onePlus.rounded.carrier,
      (∀ ⦃T : C⦄ (e : T ⟶ Γ), (algebraic ρ (OmegaCat.unitCategory ρ)).onePlus.Mem
        (toUnit T ≫ star (OmegaCat.unitCategory ρ)) (e ≫ J)) ∧
      (∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ (OmegaCat.unitCategory ρ).carrier),
        (algebraic ρ (OmegaCat.unitCategory ρ)).onePlus.Mem
          (b ≫ bar (OmegaCat.unitCategory ρ)) (e ≫ J) ↔ P.Factors e) ∧
      pull J (algebraic ρ (OmegaCat.unitCategory ρ)).extentSub = P := by
  let R : AbstractBasis ρ := algebraic ρ (OmegaCat.unitCategory ρ)
  let v : (P : C) ⟶ R.rounded.carrier := toUnit _ ≫ R.basic.arrow
  have hs := (omegaLift ρ R.rounded.carrier).name_pullback P.arrow v (admissible_all _ _)
  let s := (omegaLift ρ R.rounded.carrier).name P.arrow v (admissible_all _ _)
  have key : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ (OmegaCat.unitCategory ρ).carrier),
      R.onePlus.Mem (b ≫ bar (OmegaCat.unitCategory ρ)) (e ≫ s ≫ R.ofLift) ↔ P.Factors e := by
    intro T e b
    rw [← Category.assoc]
    refine (bar_mem_ofLift (R := R) b (e ≫ s)).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨I, hI, -⟩
      obtain ⟨w, hw, -⟩ := ((omegaLift ρ _).value_iff hs e I).mp hI
      exact (factors_iff_arrow _ _).mpr ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := (factors_iff_arrow _ _).mp h
      refine ⟨w ≫ v, ((omegaLift ρ _).value_iff hs e _).mpr ⟨w, hw, rfl⟩, ?_⟩
      rw [← Category.assoc]
      exact (mem_basic (R := R) _ _).mpr ((Ideal.mem_yoneda ..).mpr
        (OmegaCat.unitCategory_relates _ _))
  refine ⟨s ≫ R.ofLift, fun T e => onePlus_star_mem _, key, eq_of_holds fun T e => ?_⟩
  rw [holds_pull, factors_extentSub]
  constructor
  · rintro ⟨V, d, hd, b, hb⟩
    rw [← Category.assoc] at hb
    exact holds_of_cover d ((key (d ≫ e) b).mp hb)
  · intro h
    refine Locally.here ⟨toUnit T, ?_⟩
    rw [Category.id_comp]
    exact (key e _).mpr h

/-! ## Semidecisions at coordinates -/

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
  (hover : Overt ρ σ (Two.obj ρ).carrier) (hR : R.IsEffective σ)

include hbot hover hR in
/-- §22.1: a rounded ideal `J` of `1 + B` with semidecidable membership is an effective point
of the lift `(D_r)⊥`. -/
theorem toLift_mem_points {J : Γ ⟶ R.onePlus.rounded.carrier}
    (hJ : Admissible ρ σ (R.onePlus.memberFamily J)) :
    (pts (Partial.observed (R.observed hD))).Factors (J ≫ R.toLift) := by
  have h1 : (pts (R.onePlus.observed hD)).Factors J := by
    change (Points.points σ R.onePlus.rounded (R.onePlus.obs σ)).Factors J
    rw [points_eq hD (hR.onePlus hD hbot hover), factors_sigmaRounded_iff]
    exact hJ
  have e : J ≫ R.toLift = ((pts (R.onePlus.observed hD)).factorThru J h1 ≫
      ObservedDcpo.pointsFunctor.map (R.observedIso hD hbot hover hR).hom) ≫
        (pts (Partial.observed (R.observed hD))).arrow := by
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, observedIso_hom_arrow,
      Subobject.factorThru_arrow_assoc]
  rw [e]
  exact Subobject.factors_comp_arrow _

include hD hbot hover hR in
/-- §22.1: a semidecidable membership predicate for `J` supplies a semidecision of its
definedness `∃b J(b̄)`. -/
theorem admissible_extent_toLift {J : Γ ⟶ R.onePlus.rounded.carrier}
    (hJ : Admissible ρ σ (R.onePlus.memberFamily J)) :
    Admissible ρ σ (Partial.extent (L := omegaLift ρ) (J ≫ R.toLift)) :=
  ((Partial.factors_points_observed_iff (R.observed hD) hD _).mp
    (toLift_mem_points hD hbot hover hR hJ)).1

include hD hbot hover hR in
/-- §22.1: a semidecidable membership predicate for `J` supplies a semidecision of every
observation `∃b [J(b̄) ∧ S(b)]` made after definition. -/
theorem admissible_value_toLift {J : Γ ⟶ R.onePlus.rounded.carrier}
    (hJ : Admissible ρ σ (R.onePlus.memberFamily J))
    {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : (R.obs σ).Factors U) :
    Admissible ρ σ (Points.value (Partial.obj (omegaLift ρ) R.rounded) (J ≫ R.toLift)
      (U ≫ Partial.plus R.rounded)) := by
  have hpt := toLift_mem_points hD hbot hover hR hJ
  have h := ObservedDcpo.points_value (X := Partial.observed (R.observed hD))
    ((pts (Partial.observed (R.observed hD))).factorThru _ hpt)
    (Partial.plus_mem_observed (R.observed hD) hU)
  rw [Subobject.factorThru_arrow] at h
  exact h

include hD hbot hover hR in
/-- §22.1, conversely: a semidecision of an extent, together with a semidecidable membership
predicate for the value under that extent, supplies all the lifted coordinates
`J(∗) = ⊤` and `J(b̄) = ∃a : p. x(a)(b)`. -/
theorem admissible_memberFamily_ofLift {s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj}
    (hs : Admissible ρ σ (Partial.extent (L := omegaLift ρ) s))
    (hx : ∀ ⦃T : C⦄ (k : T ⟶ Γ) (x : T ⟶ R.rounded.carrier),
      k ≫ s = x ≫ (omegaLift ρ R.rounded.carrier).defined → Admissible ρ σ (R.memberFamily x)) :
    Admissible ρ σ (R.onePlus.memberFamily (s ≫ R.ofLift)) := by
  have hpt : (pts (Partial.observed (R.observed hD))).Factors s :=
    (Partial.factors_points_observed_iff (R.observed hD) hD s).mpr ⟨hs, fun T k x hk => by
      change (Points.points σ R.rounded (R.obs σ)).Factors x
      rw [points_eq hD hR, factors_sigmaRounded_iff]
      exact hx k x hk⟩
  have e : s ≫ R.ofLift = ((pts (Partial.observed (R.observed hD))).factorThru s hpt ≫
      ObservedDcpo.pointsFunctor.map (R.observedIso hD hbot hover hR).inv) ≫
        (pts (R.onePlus.observed hD)).arrow := by
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, observedIso_inv_arrow,
      Subobject.factorThru_arrow_assoc]
  have h : (pts (R.onePlus.observed hD)).Factors (s ≫ R.ofLift) := by
    rw [e]
    exact Subobject.factors_comp_arrow _
  change (Points.points σ R.onePlus.rounded (R.onePlus.obs σ)).Factors _ at h
  rw [points_eq hD (hR.onePlus hD hbot hover), factors_sigmaRounded_iff] at h
  exact h

end AbstractBasis

end EffectiveDomainTheory
