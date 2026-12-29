import EffectiveDomainTheory.DomainTheory.DiscreteObservations
import EffectiveDomainTheory.DomainTheory.NablaCoversEff

/-!
# An effective dcpo on `2` with one effective point (§38, "Why retain the semantic map?")

Point data can fail to distinguish maps. Take the discrete dcpo `D = 2` with

  `O_D = {U : 2 → Ω ∣ U(0) ∈ Σ}`.

* `DiscreteDcpo.zeroObs`, `DiscreteDcpo.factors_zeroObs_iff`, `DiscreteDcpo.twoZero`: evaluation at
  `0` verifies the closure conditions of an observation structure.
* `DiscreteDcpo.twoZero_zero_mem`: the point `0` is effective.
* `DiscreteDcpo.all_semidecidable_of_one_mem`: `1` is not. The observations `(⊥, r)` for variable `r : Ω`
  would put every truth value in `Σ`.
* `DiscreteDcpo.twoZero_points`: so `PtΣ D = {0}`, when it is internally false that every truth
  value lies in `Σ`.
* `DiscreteDcpo.zeroMap`, `DiscreteDcpo.zeroMap_ne_id`, `DiscreteDcpo.pointsFunctor_zeroMap`: the
  identity and the constant-zero map are distinct effective endomorphisms of `D` with the same map
  of effective points.
* `Relative.not_all_semidecidable_eff`: in `Eff` it is internally false that every truth value lies
  in `Σ`. `Relative.twoZero_points_eff`, `Relative.zeroMap_eff`,
  `Relative.pointsFunctor_not_faithful_eff`: the example in `Eff`, so `PtΣ` is not faithful.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaCat

namespace DiscreteDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## The observations `U(0) ∈ Σ` -/

variable (ρ σ) in
/-- `O_D = {U ∣ U(0) ∈ Σ}`. -/
def zeroObs : Subobject (Upper.obj (discrete ρ (Two.obj ρ).carrier)).carrier :=
  pull (lift (𝟙 _) (toUnit _))
    (Points.sigmaLocus (P := discrete ρ (Two.obj ρ).carrier) (σ := σ) (Two.zero ρ))

theorem factors_zeroObs_iff (U : Γ ⟶ (Upper.obj (discrete ρ (Two.obj ρ).carrier)).carrier) :
    (zeroObs ρ σ).Factors U ↔ Admissible ρ σ
      (Points.value (discrete ρ (Two.obj ρ).carrier) (toUnit Γ ≫ Two.zero ρ) U) := by
  rw [zeroObs, holds_pull, comp_lift, Category.comp_id, comp_toUnit]
  exact Points.holds_sigmaLocus _ _ _

theorem globalFamily_zeroObs : globalFamily (zeroObs ρ σ) =
    Points.sigmaLocus (P := discrete ρ (Two.obj ρ).carrier) (σ := σ) (Two.zero ρ) :=
  Matrix.eq_of_pairs fun T U j => by
    change Family.Holds _ U j ↔ Family.Holds _ U j
    rw [holds_globalFamily, factors_zeroObs_iff, Points.holds_sigmaLocus,
      toUnit_unique j (toUnit T)]

/-- Evaluation at `0` verifies the closure conditions. -/
theorem zeroObs_isObservation (hD : IsDominance ρ σ) :
    IsObservationStructure σ (discrete ρ (Two.obj ρ).carrier) (zeroObs ρ σ) := by
  rw [IsObservationStructure, globalFamily_zeroObs]
  exact Points.sigmaLocus_isObservation hD _

variable (σ) in
/-- **§38.** The discrete dcpo `2` with `O_D = {U ∣ U(0) ∈ Σ}`. -/
def twoZero (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := dcpo ρ (Two.obj ρ).carrier
  obs := zeroObs ρ σ
  isObservation := zeroObs_isObservation hD
  scott _ U _ := isScott U

/-! ## The effective points -/

variable (hD : IsDominance ρ σ)

theorem factors_twoZero_pts_iff (x : Γ ⟶ (Two.obj ρ).carrier) :
    (ObservedDcpo.pts (twoZero σ hD)).Factors x ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (U : T ⟶ (Upper.obj (discrete ρ (Two.obj ρ).carrier)).carrier),
        (zeroObs ρ σ).Factors U →
          Admissible ρ σ (Points.value (discrete ρ (Two.obj ρ).carrier) (e ≫ x) U) :=
  Points.factors_points_iff (P := discrete ρ (Two.obj ρ).carrier) (O := zeroObs ρ σ) x

/-- The point `0` is effective. -/
theorem twoZero_zero_mem : (ObservedDcpo.pts (twoZero σ hD)).Factors (Two.zero ρ) :=
  (factors_twoZero_pts_iff hD _).mpr fun T e U hU => by
    rw [toUnit_unique e (toUnit T)]
    exact (factors_zeroObs_iff U).mp hU

/-- The observation `(⊥, r)`: `U(x) = [x = 1] ∧ r`. -/
def oneTest (r : Γ ⟶ Ω) : Γ ⟶ (Upper.obj (discrete ρ (Two.obj ρ).carrier)).carrier :=
  Upper.encode _ (pull (fst _ _ ≫ (Truth.decidable ρ).arrow) (Truth.value ρ) ⊓
    pull (snd _ _ ≫ r) (Truth.value ρ)) (by
      intro T j p q h hp
      rw [(discrete_relates ..).mp h] at hp
      exact hp)

theorem mem_oneTest (r : Γ ⟶ Ω) (x : T ⟶ (Two.obj ρ).carrier) (e : T ⟶ Γ) :
    Upper.Mem (discrete ρ (Two.obj ρ).carrier) x (e ≫ oneTest r) ↔
      Truth.Holds ρ (x ≫ (Truth.decidable ρ).arrow) ∧ Truth.Holds ρ (e ≫ r) := by
  rw [oneTest, Upper.mem_encode]
  simp only [Family.Holds, holds_inf, holds_pull, lift_fst_assoc, lift_snd_assoc]

/-- `(⊥, r)` is an observation for every truth value `r`, when `⊥ ∈ Σ`. -/
theorem oneTest_mem (hbot : σ.Factors (Truth.bot ρ)) (r : Γ ⟶ Ω) :
    (zeroObs ρ σ).Factors (oneTest (ρ := ρ) r) := by
  rw [factors_zeroObs_iff]
  have e : Points.value (discrete ρ (Two.obj ρ).carrier) (toUnit Γ ≫ Two.zero ρ) (oneTest r) =
      ρ.homEquiv (toUnit Γ ≫ Truth.bot ρ) := eq_of_holds fun T k => by
    rw [Points.factors_value, mem_oneTest, ← Truth.pull_value, holds_pull, Category.assoc,
      Category.assoc, Two.zero_arrow]
    change Truth.Holds ρ _ ∧ _ ↔ Truth.Holds ρ _
    refine and_iff_left_of_imp fun h => ?_
    rw [← Category.assoc, Truth.holds_bot] at h
    exact h (𝟙 _) _ |> fun k' => by simpa only [Category.id_comp] using k'
  rw [e, admissible_homEquiv_iff']
  exact holds_precomp hbot _

/-- **§38.** If `1` were effective in a context, the observations `(⊥, r)` for variable `r : Ω`
would put every truth value over this context in `Σ`. -/
theorem all_semidecidable_of_one_mem (hbot : σ.Factors (Truth.bot ρ))
    (h : (ObservedDcpo.pts (twoZero σ hD)).Factors (toUnit Γ ≫ Two.one ρ))
    (e : T ⟶ Γ) (r : T ⟶ Ω) : σ.Factors r := by
  have k := (factors_twoZero_pts_iff hD _).mp h e _ (oneTest_mem hbot r)
  have e1 : Points.value (discrete ρ (Two.obj ρ).carrier) (e ≫ toUnit Γ ≫ Two.one ρ)
      (oneTest r) = ρ.homEquiv r := eq_of_holds fun S d => by
    rw [Points.factors_value, mem_oneTest, ← Truth.pull_value, holds_pull]
    refine and_iff_right ?_
    simpa only [Category.assoc] using Two.holds_one (ρ := ρ) (d ≫ e ≫ toUnit Γ)
  rwa [e1, admissible_homEquiv_iff'] at k

instance mono_zero : Mono (Two.zero ρ) := ⟨fun a b _ => toUnit_unique a b⟩

theorem factors_mk_zero_iff (x : T ⟶ (Two.obj ρ).carrier) :
    (Subobject.mk (Two.zero ρ)).Factors x ↔ x = toUnit T ≫ Two.zero ρ := by
  refine (Subobject.mk_factors_iff _ _).trans ⟨?_, fun h => ⟨toUnit T, h.symm⟩⟩
  rintro ⟨t, ht⟩
  exact ht.symm.trans (congrArg (· ≫ Two.zero ρ) (toUnit_unique t (toUnit T)))

/-- **§38.** `PtΣ D = {0}`, when it is internally false that every truth value lies in `Σ`. -/
theorem twoZero_points (hbot : σ.Factors (Truth.bot ρ))
    (hall : ∀ ⦃S : C⦄, (∀ ⦃T : C⦄ (_ : T ⟶ S) (r : T ⟶ Ω), σ.Factors r) → Truth.Degenerate ρ S) :
    ObservedDcpo.pts (twoZero σ hD) = Subobject.mk (Two.zero ρ) := by
  refine eq_of_holds fun T x => ⟨fun h => ?_, fun h => ?_⟩
  · refine (Subobject.mk_factors_iff _ _).mpr ⟨toUnit T, (Two.eq_zero_of_not fun S e he => ?_).symm⟩
    refine hall fun V d r => all_semidecidable_of_one_mem hD hbot ?_ d r
    have h1 : e ≫ x = toUnit S ≫ Two.one ρ :=
      Two.eq_one_of_holds (by rwa [Category.assoc])
    have h2 := holds_precomp h e
    exact (congrArg (ObservedDcpo.pts (twoZero σ hD)).Factors h1).mp h2
  · obtain ⟨t, ht⟩ := (Subobject.mk_factors_iff _ _).mp h
    exact (congrArg (ObservedDcpo.pts (twoZero σ hD)).Factors ht).mp
      (holds_precomp (twoZero_zero_mem hD) t)

/-! ## Two endomorphisms with the same point map -/

/-- Every arrow out of an object `A` is a Scott map from the discrete dcpo on `A`. -/
def desc {A : C} {X : Ideal.Algebra ρ} (g : A ⟶ X.A.carrier) : dcpo ρ A ⟶ X where
  f := OmegaFunctor.ofArrow g fun T x y h => by
    rw [(discrete_relates ..).mp h]
    exact X.A.refl _
  h := by
    let f : discrete ρ A ⟶ X.A := OmegaFunctor.ofArrow g fun T x y h => by
      rw [(discrete_relates ..).mp h]
      exact X.A.refl _
    change Ideal.completionFunctor.map f ≫ X.a = supHom ρ A ≫ f
    have hn : f ≫ Ideal.yoneda X.A = Ideal.yoneda (discrete ρ A) ≫ Ideal.completionFunctor.map f :=
      Ideal.completionMonad.η.naturality f
    have hu : Ideal.yoneda X.A ≫ X.a = 𝟙 _ := X.unit
    have hi : supHom ρ A ≫ Ideal.yoneda (discrete ρ A) = 𝟙 _ := (idealIso ρ A).hom_inv_id
    calc Ideal.completionFunctor.map f ≫ X.a
        = (supHom ρ A ≫ Ideal.yoneda (discrete ρ A)) ≫ Ideal.completionFunctor.map f ≫ X.a := by
          rw [hi, Category.id_comp]
      _ = supHom ρ A ≫ (Ideal.yoneda (discrete ρ A) ≫ Ideal.completionFunctor.map f) ≫ X.a := by
          simp only [Category.assoc]
      _ = supHom ρ A ≫ f ≫ Ideal.yoneda X.A ≫ X.a := by rw [← hn, Category.assoc]
      _ = supHom ρ A ≫ f := by rw [hu, Category.comp_id]

@[simp] theorem desc_arrow {A : C} {X : Ideal.Algebra ρ} (g : A ⟶ X.A.carrier) :
    (desc g).f.arrow = g := rfl

variable (ρ) in
/-- The constant-zero map of `2`, as a Scott map. -/
def zeroScott : dcpo ρ (Two.obj ρ).carrier ⟶ dcpo ρ (Two.obj ρ).carrier :=
  desc (X := dcpo ρ (Two.obj ρ).carrier) (toUnit _ ≫ Two.zero ρ)

theorem comp_zeroScott (x : Γ ⟶ (Two.obj ρ).carrier) :
    x ≫ (zeroScott ρ).f.arrow = toUnit Γ ≫ Two.zero ρ := by
  change x ≫ toUnit _ ≫ Two.zero ρ = _
  rw [← Category.assoc, toUnit_unique (x ≫ toUnit _) (toUnit Γ)]

theorem zeroScott_preserves (V : Γ ⟶ (Upper.obj (discrete ρ (Two.obj ρ).carrier)).carrier)
    (hV : (zeroObs ρ σ).Factors V) :
    (zeroObs ρ σ).Factors (V ≫ Upper.comap (P := discrete ρ (Two.obj ρ).carrier)
      (Q := discrete ρ (Two.obj ρ).carrier) (zeroScott ρ).f) := by
  rw [factors_zeroObs_iff] at hV ⊢
  refine (iff_of_eq (congrArg (Admissible ρ σ) ?_)).mpr hV
  refine (Points.value_comap (P := discrete ρ (Two.obj ρ).carrier)
    (Q := discrete ρ (Two.obj ρ).carrier) (zeroScott ρ).f _ _).symm.trans ?_
  exact congrArg (fun x => Points.value (discrete ρ (Two.obj ρ).carrier) x V)
    (comp_zeroScott (toUnit Γ ≫ Two.zero ρ))

/-- **§38.** The constant-zero map is an effective endomorphism of `D`. -/
def zeroMap : twoZero σ hD ⟶ twoZero σ hD :=
  ⟨zeroScott ρ, fun _ V hV => zeroScott_preserves V hV⟩

/-- **§38.** The constant-zero map is not the identity of `D`. -/
theorem zeroMap_ne_id (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) : zeroMap hD ≠ 𝟙 (twoZero σ hD) := by
  intro h
  have h1 : (zeroMap hD).map.f.arrow = 𝟙 (Two.obj ρ).carrier :=
    congrArg (fun F : twoZero σ hD ⟶ twoZero σ hD => F.map.f.arrow) h
  have h2 : Two.one ρ ≫ (zeroScott ρ).f.arrow = Two.one ρ :=
    (congrArg (Two.one ρ ≫ ·) h1).trans (Category.comp_id _)
  rw [comp_zeroScott] at h2
  refine hnd (Two.degenerate_of_one_le_zero ?_)
  rw [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp] at h2 ⊢
  rw [Category.id_comp, h2]
  exact (Two.obj ρ).refl _

/-- **§38.** The identity and the constant-zero map have the same map of effective points. -/
theorem pointsFunctor_zeroMap (hbot : σ.Factors (Truth.bot ρ))
    (hall : ∀ ⦃S : C⦄, (∀ ⦃T : C⦄ (_ : T ⟶ S) (r : T ⟶ Ω), σ.Factors r) → Truth.Degenerate ρ S) :
    ObservedDcpo.pointsFunctor.map (zeroMap hD) =
      ObservedDcpo.pointsFunctor.map (𝟙 (twoZero σ hD)) := by
  have h0 : (ObservedDcpo.pts (twoZero σ hD)).arrow = toUnit _ ≫ Two.zero ρ :=
    (factors_mk_zero_iff _).mp ((congrArg (fun P : Subobject (Two.obj ρ).carrier =>
      P.Factors (ObservedDcpo.pts (twoZero σ hD)).arrow) (twoZero_points hD hbot hall)).mp
        (Subobject.factors_self (ObservedDcpo.pts (twoZero σ hD))))
  apply (cancel_mono (ObservedDcpo.pts (twoZero σ hD)).arrow).mp
  rw [CategoryTheory.Functor.map_id, Category.id_comp, ObservedDcpo.pointsFunctor_map_arrow]
  refine (comp_zeroScott _).trans h0.symm

/-- **§38.** So `PtΣ` is not faithful: point data can fail to distinguish maps. -/
theorem pointsFunctor_not_faithful (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hnd : ¬ Truth.Degenerate ρ (𝟙_ C))
    (hall : ∀ ⦃S : C⦄, (∀ ⦃T : C⦄ (_ : T ⟶ S) (r : T ⟶ Ω), σ.Factors r) → Truth.Degenerate ρ S) :
    ¬ (ObservedDcpo.pointsFunctor : ObservedDcpo ρ σ ⥤ C).Faithful := fun h =>
  zeroMap_ne_id hD hnd (h.map_injective (pointsFunctor_zeroMap hD hbot hall))

end DiscreteDcpo

/-! ## The example in `Eff` -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)

/-- **§38.** In `Eff` it is internally false that every truth value lies in `Σ`: a context over
which this holds is degenerate. -/
theorem not_all_semidecidable_eff ⦃S : Effₑ⦄
    (h : ∀ ⦃T : Effₑ⦄ (_ : T ⟶ S) (r : T ⟶ RealizabilityObject.truthValues.{0, v} K₁),
      (σₑ).Factors r) : Truth.Degenerate ρₑ S := by
  refine Nabla.degenerate_iff.mpr ⟨fun a => sigma_arrow_not_iso_eff ?_⟩
  have k := h (toUnit _ ≫ globalOneIsTerminal.from (𝟙_ Effₑ) ≫ a) (𝟙 _)
  exact ⟨(σₑ).factorThru _ k, (cancel_mono (σₑ).arrow).mp (by
    rw [Category.assoc, Subobject.factorThru_arrow, Category.id_comp, Category.comp_id]),
    Subobject.factorThru_arrow _ _ k⟩

/-- **§38.** In `Eff`, the effective dcpo `2` with `O_D = {U ∣ U(0) ∈ Σ}` has `PtΣ D = {0}`. -/
theorem twoZero_points_eff :
    ObservedDcpo.pts (DiscreteDcpo.twoZero σₑ hDₑ) = Subobject.mk (Two.zero ρₑ) :=
  DiscreteDcpo.twoZero_points hDₑ bot_mem_sigma not_all_semidecidable_eff

/-- **§38.** In `Eff`, the identity and the constant-zero map are distinct effective endomorphisms
of `D` with the same map of effective points. -/
theorem zeroMap_eff :
    DiscreteDcpo.zeroMap hDₑ ≠ 𝟙 (DiscreteDcpo.twoZero σₑ hDₑ) ∧
      ObservedDcpo.pointsFunctor.map (DiscreteDcpo.zeroMap hDₑ) =
        ObservedDcpo.pointsFunctor.map (𝟙 (DiscreteDcpo.twoZero σₑ hDₑ)) :=
  ⟨DiscreteDcpo.zeroMap_ne_id hDₑ not_degenerate_eff,
    DiscreteDcpo.pointsFunctor_zeroMap hDₑ bot_mem_sigma not_all_semidecidable_eff⟩

/-- **§38, "Why retain the semantic map?"** In `Eff`, the functor `PtΣ` on effective dcpos is not
faithful: point data can fail to distinguish maps. -/
theorem pointsFunctor_not_faithful_eff :
    ¬ (ObservedDcpo.pointsFunctor : ObservedDcpo ρₑ σₑ ⥤ Effₑ).Faithful :=
  DiscreteDcpo.pointsFunctor_not_faithful hDₑ bot_mem_sigma not_degenerate_eff
    not_all_semidecidable_eff

end Relative

end EffectiveDomainTheory
