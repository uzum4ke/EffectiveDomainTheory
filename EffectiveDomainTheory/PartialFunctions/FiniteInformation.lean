import EffectiveDomainTheory.PartialFunctions.ChuRepresentation
import EffectiveDomainTheory.DomainTheory.RationalCuts

/-!
# The intrinsic finite-information theorem (Theorem 32.1)

Let `(B, r)` be an effective basis and `D_r` its observed rounded completion.

* `RO_Σ(B, r)` (`AbstractBasis.roundedObs`) is the object of upper predicates
  `S : B → Σ`, a subobject of `UΣ B = Pos(B, Σ)`, satisfying `S(b) ⇔ ∃a [ρ(a, b) ∧ S(a)]`
  (`factors_roundedObs_iff`).
* Restriction to the basic-point family `β_D : B → P_D` is `R_D` followed by `Σ^{β_D}`
  (`basicRestrict`, `basicRestrict_locus`). Read in `Up(B)` it is the trace `tr = κ*` of
  Proposition 19.6 (`basicRestrict_toUpper`), so it lands in `RO_Σ(B, r)`.
* **Theorem 32.1.** Restriction is an isomorphism of Ω-categories `O_D ≅ RO_Σ(B, r)`
  (`finiteInfoIso`). Its inverse sends `S` to `U_S(I) ⇔ ∃b [I(b) ∧ S(b)]` (32.1), as an equation
  of truth values in every context (`value_finiteInfoIso_inv`, `mem_finiteInfoIso_inv`). For an
  effective point `I` both conjuncts are `Σ`-classified and `B` is overt, so the right side is
  a `Σ`-classified existential (`admissible_finiteInfo_conj`, `admissible_finiteInfo`), and it is
  the value of the pairing `Obs_D(I, U_S)` (`observe_finiteInfoIso_inv`).
* **Regular images.** For an observation `U` the witness object
  `W_U = {(I, b) ∈ P_D × B | I(b) ∧ U(r(b))}` (`witness`) has image exactly the subobject of
  `P_D` classified by `R_D(U)` (`ObservedPreorder.classifiedObs`) under the projection to `P_D`
  (`image_witness`). No section of the epimorphism `W_U ↠ R_D(U)` is chosen.
* Example 19.13, the rational cuts, satisfies the theorem although it has no compact elements
  (`RationalOrder.finiteInfoIso`).
* **General `D` with an effective basis.** For `iD : D ≅ D_r` the basic-point family is
  `β_D = P(iD⁻¹) ∘ β` (`basicPointOf`), and the same statements hold for `D`
  (`finiteInfoIsoOf`, `finiteInfoIsoOf_hom_locus`, `mem_finiteInfoIsoOf_inv`, `image_witnessOf`).

All statements are for families in an arbitrary parameter context `Γ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Semidecidable upper predicates as upper presheaves -/

namespace SemidecidableUpper

theorem mem_comp_toUpper {P : OmegaCat ρ} (e : Δ ⟶ Γ) (u : Γ ⟶ (obj σ P).carrier)
    (p : Δ ⟶ P.carrier) :
    Upper.Mem P p (e ≫ u ≫ toUpper σ P) ↔ Truth.Holds ρ (value σ (e ≫ u) p) := by
  rw [← Category.assoc, mem_toUpper]

theorem holds_evalAt_iff {P : OmegaCat ρ} (d : Δ ⟶ T) (e : T ⟶ Γ)
    (u : Γ ⟶ (obj σ P).carrier) (x : T ⟶ P.carrier) :
    Truth.Holds ρ (d ≫ OmegaCat.evalAt x (e ≫ u ≫ (locus σ P).arrow) ≫ σ.arrow) ↔
      Upper.Mem P (d ≫ x) ((d ≫ e) ≫ u ≫ toUpper σ P) := by
  rw [mem_comp_toUpper]
  have h := comp_value σ d (e ≫ u) x
  simp only [value, Category.assoc] at h ⊢
  rw [h]

/-- The pointwise order of `UΣ P` is the inclusion order of upper presheaves in `Up(P)`. -/
theorem relates_iff_toUpper {P : OmegaCat ρ} (u v : Γ ⟶ (obj σ P).carrier) :
    (obj σ P).relates u v ↔ (Upper.obj P).relates (u ≫ toUpper σ P) (v ≫ toUpper σ P) := by
  rw [pointwise_relates, Upper.relates_iff]
  constructor
  · intro h T e x hx
    have h' := (Truth.relates_iff ρ _ _).mp ((induced_relates ..).mp (h e x)) (𝟙 T)
    rw [holds_evalAt_iff, holds_evalAt_iff] at h'
    simpa only [Category.id_comp] using h' (by simpa only [Category.id_comp] using hx)
  · intro h T e x
    apply (induced_relates ..).mpr
    apply (Truth.relates_iff ρ _ _).mpr
    intro T' d hd
    rw [holds_evalAt_iff] at hd ⊢
    exact h (d ≫ e) (d ≫ x) hd

end SemidecidableUpper

/-! ## `RO_Σ(B, r)` and restriction to basic points -/

namespace AbstractBasis

open Points ObservedDcpo ObservedPreorder EffectiveDomainTheory.SemidecidableUpper

variable (R : AbstractBasis ρ)

/-- `RO_Σ(B, r)`: the upper predicates `S : B → Σ` (elements of `UΣ B`) whose upper presheaf
is rounded, `S(b) ⇔ ∃a [ρ(a, b) ∧ S(a)]`. -/
def roundedObs (σ : Subobject Ω) : Subobject (SemidecidableUpper.obj σ R.B).carrier :=
  pull (toUpper σ R.B) R.roundedLocus

theorem factors_roundedObs_iff (u : Γ ⟶ (SemidecidableUpper.obj σ R.B).carrier) :
    (R.roundedObs σ).Factors u ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      Truth.Holds ρ (SemidecidableUpper.value σ (e ≫ u) b) ↔ Locally T (fun S d =>
        ∃ a : S ⟶ R.B.carrier, R.Approx a (d ≫ b) ∧
          Truth.Holds ρ (SemidecidableUpper.value σ (d ≫ e ≫ u) a)) := by
  rw [roundedObs, holds_pull, factors_roundedLocus_iff, isRounded_iff]
  simp only [familyOf, Family.holds_changeParam, mem_comp_toUpper]
  constructor
  · intro h T e b
    refine (h b e).trans ⟨fun k => k.map fun S d ⟨a, ha, hab⟩ => ⟨a, hab, ?_⟩,
      fun k => k.map fun S d ⟨a, hab, ha⟩ => ⟨a, ?_, hab⟩⟩
    · simpa only [Category.assoc] using ha
    · simpa only [Category.assoc] using ha
  · intro h T b e
    refine (h e b).trans ⟨fun k => k.map fun S d ⟨a, hab, ha⟩ => ⟨a, ?_, hab⟩,
      fun k => k.map fun S d ⟨a, ha, hab⟩ => ⟨a, hab, ?_⟩⟩
    · simpa only [Category.assoc] using ha
    · simpa only [Category.assoc] using ha

theorem roundedObs_toUpper_factors :
    R.roundedLocus.Factors ((R.roundedObs σ).arrow ≫ toUpper σ R.B) :=
  (holds_pull ..).mp (Subobject.factors_self (R.roundedObs σ))

variable {R} {hD : IsDominance ρ σ}

open ObservedPreorder (underlying)

/-- The basic-point map `β_D : B → P_D`, `b ↦ r(b)`, on underlying objects. -/
def basicPointArrow (hR : R.IsEffective σ) :
    R.B.carrier ⟶ ((underlying (R.observedCompletion hD)).points : C) :=
  (R.basicPoint hD hR).arrow

@[reassoc (attr := simp)] theorem basicPointArrow_points (hR : R.IsEffective σ) :
    basicPointArrow (hD := hD) hR ≫ (underlying (R.observedCompletion hD)).points.arrow =
      R.basic.arrow :=
  basicPoint_arrow_points hR

/-- The pairing of observations of `D_r` with the basic points, `(b, U) ↦ Obs_D(β_D(b), U)`. -/
def basicPairing (hR : R.IsEffective σ) :
    R.B.carrier ⊗ ((underlying (R.observedCompletion hD)).obs : C) ⟶ (σ : C) :=
  lift (snd _ _) (fst _ _ ≫ basicPointArrow hR) ≫
    observe σ (underlying (R.observedCompletion hD)).carrier
      (underlying (R.observedCompletion hD)).obs

theorem lift_basicPairing (hR : R.IsEffective σ) (b : T ⟶ R.B.carrier)
    (U : T ⟶ ((underlying (R.observedCompletion hD)).obs : C)) :
    lift b U ≫ basicPairing hR = lift U (b ≫ basicPointArrow hR) ≫
      observe σ (underlying (R.observedCompletion hD)).carrier
        (underlying (R.observedCompletion hD)).obs := by
  rw [basicPairing, ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc]

theorem holds_basicPairing (hR : R.IsEffective σ) (b : T ⟶ R.B.carrier)
    (U : T ⟶ ((underlying (R.observedCompletion hD)).obs : C)) :
    Truth.Holds ρ (lift b U ≫ basicPairing hR ≫ σ.arrow) ↔
      Upper.Mem R.rounded (b ≫ R.basic.arrow) (U ≫ (R.obs σ).arrow) := by
  rw [← Category.assoc, lift_basicPairing, Category.assoc, holds_observe, Category.assoc,
    basicPointArrow_points]
  exact Iff.rfl

theorem basicPairing_monotone (hR : R.IsEffective σ) :
    SemidecidableUpper.IsMonotoneFamily σ R.B (basicPairing (hD := hD) hR) := by
  intro T e p q hpq
  apply (Truth.relates_iff ρ _ _).mpr
  intro T' d hd
  rw [← Category.assoc, comp_lift] at hd ⊢
  rw [holds_basicPairing] at hd ⊢
  simp only [Category.assoc] at hd ⊢
  exact Upper.upper R.rounded
    (by simpa only [Category.assoc] using R.basic.map_rel (R.B.reindex d hpq)) hd

/-- Restriction to the basic-point family, `U ↦ (b ↦ U(r(b)))`, an element of `UΣ B`. -/
def basicRestrict (hR : R.IsEffective σ) :
    ((underlying (R.observedCompletion hD)).obs : C) ⟶ (SemidecidableUpper.obj σ R.B).carrier :=
  SemidecidableUpper.encode σ R.B (basicPairing hR) (basicPairing_monotone hR)

theorem value_basicRestrict (hR : R.IsEffective σ)
    (e : Δ ⟶ ((underlying (R.observedCompletion hD)).obs : C)) (b : Δ ⟶ R.B.carrier) :
    SemidecidableUpper.value σ (e ≫ basicRestrict hR) b = lift b e ≫ basicPairing hR ≫ σ.arrow :=
  SemidecidableUpper.value_encode ..

/-- **Restriction to the basic-point family** is `Σ^{β_D} ∘ R_D : O_D → Σ^{P_D} → Σ^B`. -/
theorem basicRestrict_locus (hR : R.IsEffective σ) :
    basicRestrict hR ≫ (SemidecidableUpper.locus σ R.B).arrow =
      restrictObs (underlying (R.observedCompletion hD)) ≫
        Code.pre (basicPointArrow hR) := by
  rw [basicRestrict, SemidecidableUpper.encode, Subobject.factorThru_arrow]
  apply Code.ext
  intro T e b
  rw [Code.curry_ev, ← Category.assoc e, Code.pre_ev, restrictObs_ev, basicPairing,
    ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc]

theorem mem_basicRestrict (hR : R.IsEffective σ)
    (U : Γ ⟶ ((underlying (R.observedCompletion hD)).obs : C)) (e : T ⟶ Γ)
    (b : T ⟶ R.B.carrier) :
    Upper.Mem R.B b (e ≫ U ≫ basicRestrict hR ≫ toUpper σ R.B) ↔
      Upper.Mem R.rounded (b ≫ R.basic.arrow) (e ≫ U ≫ (R.obs σ).arrow) := by
  rw [← Category.assoc e, mem_comp_toUpper, value_basicRestrict, holds_basicPairing,
    Category.assoc]

/-- Read in `Up(B)`, restriction to the basic points is the trace `tr = κ*` of
Proposition 19.6: this is the trace isomorphism interpreted through Proposition 31.2. -/
theorem basicRestrict_toUpper (hR : R.IsEffective σ) :
    basicRestrict (hD := hD) hR ≫ toUpper σ R.B = (R.obs σ).arrow ≫ R.traceMap.arrow := by
  apply Upper.ext
  intro T e b
  rw [mem_comp_toUpper, value_basicRestrict, holds_basicPairing]
  have h := R.mem_traceMap b (e ≫ (R.obs σ).arrow)
  rw [Category.assoc] at h
  exact h.symm

theorem obs_scott (U : Γ ⟶ (R.obs σ : C)) : R.scottLocus.Factors (U ≫ (R.obs σ).arrow) :=
  (Upper.factors_scottLocus (D := R.completion) _).mpr
    ((R.factors_obs_iff _).mp (Subobject.factors_comp_arrow U)).1

/-- Roundedness is restriction of Scott openness along `r(b) = ⋁_{a ∈ r(b)} r(a)`. -/
theorem basicRestrict_factors (hR : R.IsEffective σ) :
    (R.roundedObs σ).Factors (basicRestrict (hD := hD) hR) := by
  apply (holds_pull ..).mpr
  rw [basicRestrict_toUpper]
  simpa only [Category.id_comp] using R.roundedLocus_traceMap (R.obs_scott (𝟙 _))

variable (R) in
/-- The displayed existential `U_S = ⟨S⟩`, as a map `RO_Σ(B, r) → O_D`: it is a Scott open, has
trace `S`, and lies in `O_D`. -/
def extendObs (σ : Subobject Ω) : (R.roundedObs σ : C) ⟶ (R.obs σ : C) :=
  (R.obs σ).factorThru ((R.roundedObs σ).arrow ≫ toUpper σ R.B ≫ R.extensionMap.arrow) (by
    refine (R.factors_obs_iff _).mpr ⟨(Upper.factors_scottLocus _).mp ?_, ?_⟩
    · simpa only [Category.assoc] using
        R.scottLocus_extensionMap ((R.roundedObs σ).arrow ≫ toUpper σ R.B)
    · have e := R.extensionMap_traceMap_apply (R.roundedObs_toUpper_factors (σ := σ))
      simp only [Category.assoc] at e ⊢
      rw [e]
      exact (factors_uppers _).mpr ⟨_, rfl⟩)

@[reassoc (attr := simp)] theorem extendObs_arrow :
    R.extendObs σ ≫ (R.obs σ).arrow =
      (R.roundedObs σ).arrow ≫ toUpper σ R.B ≫ R.extensionMap.arrow :=
  Subobject.factorThru_arrow _ _ _

/-- **Theorem 32.1.** Restriction to the basic-point family is an isomorphism of Ω-categories
`O_D ≅ RO_Σ(B, r)`, with inverse `S ↦ U_S` (32.1). -/
def finiteInfoIso (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    (Upper.obj R.rounded).induced (R.obs σ).arrow ≅
      (SemidecidableUpper.obj σ R.B).induced (R.roundedObs σ).arrow where
  hom := OmegaFunctor.ofArrow
    ((R.roundedObs σ).factorThru (basicRestrict (hD := hD) hR) (basicRestrict_factors hR))
    (by
      intro T x y hxy
      rw [induced_relates, Category.assoc, Category.assoc, Subobject.factorThru_arrow,
        relates_iff_toUpper, Category.assoc, Category.assoc, basicRestrict_toUpper (hD := hD)]
      have h := R.traceMap.map_rel ((induced_relates ..).mp hxy)
      simpa only [Category.assoc] using h)
  inv := OmegaFunctor.ofArrow (R.extendObs σ)
    (by
      intro T x y hxy
      rw [induced_relates, Category.assoc, Category.assoc, extendObs_arrow]
      have h := R.extensionMap.map_rel ((relates_iff_toUpper _ _).mp
        ((induced_relates ..).mp hxy))
      simpa only [Category.assoc] using h)
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply (cancel_mono (R.obs σ).arrow).mp
    change (_ ≫ R.extendObs σ) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, extendObs_arrow, ← Category.assoc, ← Category.assoc,
      Subobject.factorThru_arrow, Category.assoc, ← Category.assoc (basicRestrict hR),
      basicRestrict_toUpper (hD := hD), Category.id_comp]
    simpa only [Category.id_comp, Category.assoc] using R.traceMap_extensionMap (R.obs_scott (𝟙 _))
  inv_hom_id := by
    apply OmegaFunctor.ext
    apply (cancel_mono ((R.roundedObs σ).arrow ≫ toUpper σ R.B)).mp
    change (R.extendObs σ ≫ _) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, ← Category.assoc _ (R.roundedObs σ).arrow, Subobject.factorThru_arrow,
      basicRestrict_toUpper (hD := hD), ← Category.assoc, extendObs_arrow, Category.id_comp]
    simpa only [Category.assoc] using
      R.extensionMap_traceMap_apply (R.roundedObs_toUpper_factors (σ := σ))

theorem finiteInfoIso_hom_arrow (hR : R.IsEffective σ) :
    (finiteInfoIso hD hR).hom.arrow ≫ (R.roundedObs σ).arrow = basicRestrict (hD := hD) hR :=
  Subobject.factorThru_arrow _ _ (basicRestrict_factors hR)

/-- Theorem 32.1: the isomorphism is restriction to the basic-point family,
`Σ^{β_D} ∘ R_D`. -/
theorem finiteInfoIso_hom_locus (hR : R.IsEffective σ) :
    (finiteInfoIso hD hR).hom.arrow ≫ (R.roundedObs σ).arrow ≫
      (SemidecidableUpper.locus σ R.B).arrow =
      restrictObs (underlying (R.observedCompletion hD)) ≫
        Code.pre (basicPointArrow hR) := by
  rw [← Category.assoc, finiteInfoIso_hom_arrow, basicRestrict_locus]

/-- Theorem 32.1: in `Up(B)` the isomorphism is the trace of Proposition 19.6. -/
theorem finiteInfoIso_hom_toUpper (hR : R.IsEffective σ) :
    (finiteInfoIso hD hR).hom.arrow ≫ (R.roundedObs σ).arrow ≫ toUpper σ R.B =
      (R.obs σ).arrow ≫ R.traceMap.arrow := by
  rw [← Category.assoc, finiteInfoIso_hom_arrow, basicRestrict_toUpper]

theorem finiteInfoIso_inv_arrow (hR : R.IsEffective σ) :
    (finiteInfoIso hD hR).inv.arrow ≫ (R.obs σ).arrow =
      (R.roundedObs σ).arrow ≫ toUpper σ R.B ≫ R.extensionMap.arrow :=
  extendObs_arrow

/-- (32.1): `U_S(I) ⇔ ∃b [I(b) ∧ S(b)]`, an equation of truth values in every context and for
every rounded ideal `I`. -/
theorem value_finiteInfoIso_inv (hR : R.IsEffective σ) (S : Γ ⟶ (R.roundedObs σ : C))
    (I : Γ ⟶ R.rounded.carrier) :
    Points.value R.rounded I (S ≫ (finiteInfoIso hD hR).inv.arrow ≫ (R.obs σ).arrow) =
      existsOn R.B.carrier (R.memberFamily I ⊓
        R.familyOf (S ≫ (R.roundedObs σ).arrow ≫ toUpper σ R.B)) := by
  rw [R.value_scott I (by
    rw [← Category.assoc]
    exact R.obs_scott _)]
  congr 3
  rw [finiteInfoIso_inv_arrow]
  have e := R.extensionMap_traceMap_apply (R.roundedObs_toUpper_factors (σ := σ))
  simp only [Category.assoc] at e ⊢
  rw [e]

theorem mem_finiteInfoIso_inv (hR : R.IsEffective σ) (S : Γ ⟶ (R.roundedObs σ : C))
    (I : Γ ⟶ R.rounded.carrier) :
    Upper.Mem R.rounded I (S ≫ (finiteInfoIso hD hR).inv.arrow ≫ (R.obs σ).arrow) ↔
      Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier, R.Mem b (e ≫ I) ∧
        Truth.Holds ρ (SemidecidableUpper.value σ (e ≫ S ≫ (R.roundedObs σ).arrow) b)) := by
  have h := (factors_value I (S ≫ (finiteInfoIso hD hR).inv.arrow ≫ (R.obs σ).arrow)
    (𝟙 Γ)).symm
  simp only [Category.id_comp] at h
  rw [h, value_finiteInfoIso_inv, holds_existsOn]
  simp only [Category.comp_id, factors_memberFamily_inf]
  refine ⟨fun k => k.map fun T e ⟨b, hb, hS⟩ => ⟨b, hb, ?_⟩,
    fun k => k.map fun T e ⟨b, hb, hS⟩ => ⟨b, hb, ?_⟩⟩
  · rwa [← Category.assoc S, mem_comp_toUpper] at hS
  · rwa [← Category.assoc S, mem_comp_toUpper]

/-- For every effective point `I`, both conjuncts of (32.1) are `Σ`-classified. -/
theorem admissible_finiteInfo_conj (hR : R.IsEffective σ) (S : Γ ⟶ (R.roundedObs σ : C))
    (x : Γ ⟶ ((underlying (R.observedCompletion hD)).points : C)) :
    Admissible ρ σ (R.memberFamily (x ≫ (underlying (R.observedCompletion hD)).points.arrow) ⊓
      R.familyOf (S ≫ (R.roundedObs σ).arrow ≫ toUpper σ R.B)) := by
  refine admissible_inf hD ?_ ((SemidecidableUpper.admissible_changeParam_iff _).mpr
    ((factors_uppers _).mpr ⟨S ≫ (R.roundedObs σ).arrow, Category.assoc _ _ _⟩))
  have hx : (R.sigmaRounded σ).Factors (x ≫ (Points.points σ R.rounded (R.obs σ)).arrow) := by
    rw [← points_eq hD hR]
    exact Subobject.factors_comp_arrow x
  exact (R.factors_sigmaRounded_iff _).mp hx

/-- **Theorem 32.1**, last clause: at every effective point the right side of (32.1) is a
`Σ`-classified existential over the overt object `B`. -/
theorem admissible_finiteInfo (hR : R.IsEffective σ) (S : Γ ⟶ (R.roundedObs σ : C))
    (x : Γ ⟶ ((underlying (R.observedCompletion hD)).points : C)) :
    Admissible ρ σ (existsOn R.B.carrier
      (R.memberFamily (x ≫ (underlying (R.observedCompletion hD)).points.arrow) ⊓
        R.familyOf (S ≫ (R.roundedObs σ).arrow ≫ toUpper σ R.B))) :=
  hR.overt _ _ (admissible_finiteInfo_conj hR S x)

/-- At an effective point the pairing `Obs_D(I, U_S) ∈ Σ` names the existential of (32.1). -/
theorem observe_finiteInfoIso_inv (hR : R.IsEffective σ) (S : Γ ⟶ (R.roundedObs σ : C))
    (x : Γ ⟶ ((underlying (R.observedCompletion hD)).points : C)) :
    lift (S ≫ (finiteInfoIso hD hR).inv.arrow) x ≫
        observe σ (underlying (R.observedCompletion hD)).carrier
          (underlying (R.observedCompletion hD)).obs ≫ σ.arrow =
      ρ.homEquiv.symm (existsOn R.B.carrier
        (R.memberFamily (x ≫ (underlying (R.observedCompletion hD)).points.arrow) ⊓
          R.familyOf (S ≫ (R.roundedObs σ).arrow ≫ toUpper σ R.B))) := by
  refine (observe_value (S ≫ (finiteInfoIso hD hR).inv.arrow) x).trans
    (congrArg ρ.homEquiv.symm ?_)
  have h := value_finiteInfoIso_inv (hD := hD) hR S
    (x ≫ (underlying (R.observedCompletion hD)).points.arrow)
  rw [← Category.assoc S] at h
  exact h

end AbstractBasis

/-! ## Regular images: the witness object -/

namespace ObservedPreorder

open Points

/-- The subobject of `P_X` classified by `R_X(U) : P_X → Σ`, for `U` in context `Γ`. -/
def classifiedObs (X : ObservedPreorder ρ σ) (U : Γ ⟶ (X.obs : C)) :
    Subobject ((X.points : C) ⊗ Γ) :=
  ρ.homEquiv ((lift (fst _ _) (snd _ _ ≫ U ≫ restrictObs X) ≫
    (ihom.ev (X.points : C)).app (σ : C)) ≫ σ.arrow)

theorem factors_classifiedObs (X : ObservedPreorder ρ σ) (U : Γ ⟶ (X.obs : C))
    (k : T ⟶ (X.points : C) ⊗ Γ) :
    (classifiedObs X U).Factors k ↔
      Upper.Mem X.carrier (k ≫ fst _ _ ≫ X.points.arrow) (k ≫ snd _ _ ≫ U ≫ X.obs.arrow) := by
  rw [classifiedObs, ← Truth.pull_value, holds_pull, ← Category.assoc, ← Category.assoc,
    comp_lift]
  change Truth.Holds ρ _ ↔ _
  have h := restrictObs_ev X (k ≫ snd _ _ ≫ U) (k ≫ fst _ _)
  simp only [Category.assoc] at h
  rw [h, Category.assoc, holds_observe]
  simp only [Category.assoc]

end ObservedPreorder

namespace AbstractBasis

open Points ObservedDcpo ObservedPreorder EffectiveDomainTheory.SemidecidableUpper
open ObservedPreorder (underlying)

variable {R : AbstractBasis ρ} {hD : IsDominance ρ σ}

/-- The witness object `W_U = {(I, b) ∈ P_D × B | I(b) ∧ U(r(b))}` of an observation `U` of
`D_r` in context `Γ`. -/
def witness (U : Γ ⟶ ((underlying (R.observedCompletion hD)).obs : C)) :
    Subobject ((((underlying (R.observedCompletion hD)).points : C) ⊗ R.B.carrier) ⊗ Γ) :=
  pull (lift (fst _ _ ≫ fst _ _ ≫ (underlying (R.observedCompletion hD)).points.arrow)
      (fst _ _ ≫ snd _ _)) R.coordinateFamily ⊓
    pull (lift (fst _ _ ≫ snd _ _ ≫ R.basic.arrow) (snd _ _ ≫ U ≫ (R.obs σ).arrow))
      (Upper.family R.rounded)

theorem factors_witness (U : Γ ⟶ ((underlying (R.observedCompletion hD)).obs : C))
    (k : T ⟶ (((underlying (R.observedCompletion hD)).points : C) ⊗ R.B.carrier) ⊗ Γ) :
    (witness U).Factors k ↔
      R.Mem (k ≫ fst _ _ ≫ snd _ _)
          (k ≫ fst _ _ ≫ fst _ _ ≫ (underlying (R.observedCompletion hD)).points.arrow) ∧
        Upper.Mem R.rounded ((k ≫ fst _ _ ≫ snd _ _) ≫ R.basic.arrow)
          (k ≫ snd _ _ ≫ U ≫ (R.obs σ).arrow) := by
  rw [witness, holds_inf, holds_pull, holds_pull, comp_lift, comp_lift]
  refine and_congr ((R.holds_coordinateFamily _ _).trans ?_) ?_
  · exact Iff.rfl
  · simp only [Category.assoc]

/-- **The image equation.** The projection `W_U → P_D` has image exactly the subobject
classified by `R_D(U)`. The witnesses `b` are retained on the left; no section of the
epimorphism onto the image is chosen. -/
theorem image_witness (U : Γ ⟶ ((underlying (R.observedCompletion hD)).obs : C)) :
    (Subobject.«exists» (fst ((underlying (R.observedCompletion hD)).points : C)
        R.B.carrier ▷ Γ)).obj (witness U) =
      classifiedObs (underlying (R.observedCompletion hD)) U := by
  apply eq_of_holds
  intro T k
  rw [holds_exists, factors_classifiedObs]
  have hU : (R.obs σ).Factors (k ≫ snd _ _ ≫ U ≫ (R.obs σ).arrow) := by
    rw [← Category.assoc, ← Category.assoc]
    exact Subobject.factors_comp_arrow _
  refine Iff.trans ?_ (mem_obs_iff_basic hU _).symm
  constructor
  · intro h
    refine h.map fun S e ⟨a, ha, hW⟩ => ⟨a ≫ fst _ _ ≫ snd _ _, ?_⟩
    rw [factors_witness] at hW
    have h1 : a ≫ fst _ _ ≫ fst _ _ = e ≫ k ≫ fst _ _ := by
      have := congrArg (· ≫ fst _ _) ha
      simpa only [Category.assoc, whiskerRight_fst] using this
    have h2 : a ≫ snd _ _ = e ≫ k ≫ snd _ _ := by
      have := congrArg (· ≫ snd _ _) ha
      simpa only [Category.assoc, whiskerRight_snd] using this
    refine ⟨?_, ?_⟩
    · have := hW.1
      rw [← Category.assoc a (fst _ _) (fst _ _ ≫ _), ← Category.assoc (a ≫ fst _ _),
        Category.assoc a, h1] at this
      simpa only [Category.assoc] using this
    · have := hW.2
      rw [← Category.assoc a (snd _ _), h2] at this
      simpa only [Category.assoc] using this
  · intro h
    refine h.map fun S e ⟨b, hb, hm⟩ =>
      ⟨lift (lift (e ≫ k ≫ fst _ _) b) (e ≫ k ≫ snd _ _), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [factors_witness]
      simp only [lift_fst_assoc, lift_snd_assoc, lift_snd]
      exact ⟨by simpa only [Category.assoc] using hb, by simpa only [Category.assoc] using hm⟩

end AbstractBasis

/-! ## A general domain with an effective basis -/

namespace ObservedDcpo

theorem iso_hom_inv_arrow {D E : ObservedDcpo ρ σ} (i : D ≅ E) :
    i.hom.map.f.arrow ≫ i.inv.map.f.arrow = 𝟙 _ :=
  congrArg (fun F : D ⟶ D => F.map.f.arrow) i.hom_inv_id

theorem iso_inv_hom_arrow {D E : ObservedDcpo ρ σ} (i : D ≅ E) :
    i.inv.map.f.arrow ≫ i.hom.map.f.arrow = 𝟙 _ :=
  congrArg (fun F : E ⟶ E => F.map.f.arrow) i.inv_hom_id

/-- An isomorphism `D ≅ E` induces an isomorphism of the Ω-categories of observations by inverse
image, `F ↦ F*`. -/
def obsOmegaIso {D E : ObservedDcpo ρ σ} (i : D ≅ E) :
    (Upper.obj E.dcpo.A).induced E.obs.arrow ≅ (Upper.obj D.dcpo.A).induced D.obs.arrow :=
  OmegaCat.inducedIsoOfInverse E.obs D.obs (Upper.comapHom i.hom.map.f)
    (Upper.comapHom i.inv.map.f)
    (by rw [Upper.comapHom_arrow, ← obsMap_arrow]; exact Subobject.factors_comp_arrow _)
    (by rw [Upper.comapHom_arrow, ← obsMap_arrow]; exact Subobject.factors_comp_arrow _)
    (by
      rw [Upper.comapHom_arrow, Upper.comapHom_arrow, ← Upper.comap_comp,
        show i.inv.map.f ≫ i.hom.map.f = 𝟙 E.dcpo.A from
          congrArg (fun F : E ⟶ E => F.map.f) i.inv_hom_id, Upper.comap_id, Category.comp_id])
    (by
      rw [Upper.comapHom_arrow, Upper.comapHom_arrow, ← Upper.comap_comp,
        show i.hom.map.f ≫ i.inv.map.f = 𝟙 D.dcpo.A from
          congrArg (fun F : D ⟶ D => F.map.f) i.hom_inv_id, Upper.comap_id, Category.comp_id])

theorem obsOmegaIso_hom_arrow_obs {D E : ObservedDcpo ρ σ} (i : D ≅ E) :
    (obsOmegaIso i).hom.arrow ≫ D.obs.arrow = E.obs.arrow ≫ Upper.comap i.hom.map.f :=
  OmegaCat.inducedIsoOfInverse_hom_arrow ..

theorem obsOmegaIso_hom_arrow {D E : ObservedDcpo ρ σ} (i : D ≅ E) :
    (obsOmegaIso i).hom.arrow = obsMap i.hom :=
  (cancel_mono D.obs.arrow).mp ((OmegaCat.inducedIsoOfInverse_hom_arrow ..).trans
    (obsMap_arrow i.hom).symm)

theorem obsOmegaIso_inv_arrow {D E : ObservedDcpo ρ σ} (i : D ≅ E) :
    (obsOmegaIso i).inv.arrow = obsMap i.inv :=
  (cancel_mono E.obs.arrow).mp ((OmegaCat.inducedIsoOfInverse_inv_arrow ..).trans
    (obsMap_arrow i.inv).symm)

end ObservedDcpo

namespace Code

omit [Regular C] in
theorem pre_comp {A A' A'' Z : C} (a : A' ⟶ A) (b : A'' ⟶ A') :
    pre (Z := Z) a ≫ pre b = pre (b ≫ a) :=
  ext fun _ e x => by
    rw [← Category.assoc e, pre_ev, pre_ev, pre_ev, Category.assoc]

end Code

namespace AbstractBasis

open Points ObservedDcpo ObservedPreorder EffectiveDomainTheory.SemidecidableUpper
open ObservedPreorder (underlying)

variable {R : AbstractBasis ρ} {hD : IsDominance ρ σ} {D : ObservedDcpo ρ σ}

/-- The basic-point family `β_D = P(iD⁻¹) ∘ β : B → P_D` of an effective basis
`iD : D ≅ D_r`. -/
def basicPointOf (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) :
    R.B.carrier ⟶ ((underlying D).points : C) :=
  basicPointArrow hR ≫ ptMap' iD.inv

theorem basicPointOf_points (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) :
    basicPointOf hR iD ≫ (underlying D).points.arrow ≫ iD.hom.map.f.arrow = R.basic.arrow := by
  rw [basicPointOf, Category.assoc, ← Category.assoc (ptMap' iD.inv), ptMap'_arrow,
    Category.assoc, ← Category.assoc (basicPointArrow hR)]
  change (basicPointArrow hR ≫ (underlying (R.observedCompletion hD)).points.arrow) ≫
    iD.inv.map.f.arrow ≫ iD.hom.map.f.arrow = _
  rw [iso_inv_hom_arrow, Category.comp_id, basicPointArrow_points]

/-- Membership in `D` is membership in `D_r` after transport along `iD`. -/
theorem mem_iff_completion (iD : D ≅ R.observedCompletion hD) (U : T ⟶ (D.obs : C))
    (x : T ⟶ D.dcpo.A.carrier) :
    Upper.Mem D.dcpo.A x (U ≫ D.obs.arrow) ↔
      Upper.Mem R.rounded (x ≫ iD.hom.map.f.arrow) ((U ≫ obsMap iD.inv) ≫ (R.obs σ).arrow) := by
  have h : (U ≫ obsMap iD.inv) ≫ (R.obs σ).arrow = (U ≫ D.obs.arrow) ≫ Upper.comap iD.inv.map.f :=
    by rw [Category.assoc, Category.assoc]; exact congrArg (U ≫ ·) (obsMap_arrow iD.inv)
  rw [h, Upper.mem_comap, Category.assoc, iso_hom_inv_arrow, Category.comp_id]

theorem mem_basicPointOf_iff (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD)
    (U : T ⟶ (D.obs : C)) (b : T ⟶ R.B.carrier) :
    Upper.Mem D.dcpo.A (b ≫ basicPointOf hR iD ≫ (underlying D).points.arrow) (U ≫ D.obs.arrow) ↔
      Upper.Mem R.rounded (b ≫ R.basic.arrow) ((U ≫ obsMap iD.inv) ≫ (R.obs σ).arrow) := by
  rw [mem_iff_completion iD, Category.assoc, Category.assoc, basicPointOf_points]

/-- **Theorem 32.1** for an effective basis `iD : D ≅ D_r`: restriction to the basic-point
family is an isomorphism of Ω-categories `O_D ≅ RO_Σ(B, r)`. -/
def finiteInfoIsoOf (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) :
    (Upper.obj D.dcpo.A).induced D.obs.arrow ≅
      (SemidecidableUpper.obj σ R.B).induced (R.roundedObs σ).arrow :=
  (obsOmegaIso iD).symm ≪≫ finiteInfoIso hD hR

theorem finiteInfoIsoOf_hom_arrow (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) :
    (finiteInfoIsoOf hR iD).hom.arrow = obsMap iD.inv ≫ (finiteInfoIso hD hR).hom.arrow := by
  rw [finiteInfoIsoOf, Iso.trans_hom, OmegaFunctor.arrow_comp, Iso.symm_hom,
    obsOmegaIso_inv_arrow]

theorem finiteInfoIsoOf_inv_arrow (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) :
    (finiteInfoIsoOf hR iD).inv.arrow =
      (finiteInfoIso hD hR).inv.arrow ≫ (obsOmegaIso iD).hom.arrow := by
  rw [finiteInfoIsoOf, Iso.trans_inv, OmegaFunctor.arrow_comp, Iso.symm_inv]

/-- Theorem 32.1: the isomorphism is restriction to the basic-point family,
`Σ^{β_D} ∘ R_D : O_D → Σ^{P_D} → Σ^B`. -/
theorem finiteInfoIsoOf_hom_locus (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) :
    (finiteInfoIsoOf hR iD).hom.arrow ≫ (R.roundedObs σ).arrow ≫
      (SemidecidableUpper.locus σ R.B).arrow =
      restrictObs (underlying D) ≫ Code.pre (basicPointOf hR iD) := by
  rw [finiteInfoIsoOf_hom_arrow, Category.assoc, finiteInfoIso_hom_locus, ← Category.assoc,
    restrictObs_naturality (toObservedPreorder.map iD.inv), Category.assoc, Code.pre_comp]
  rfl

/-- (32.1) for `D`: `U_S(I) ⇔ ∃b [I(b) ∧ S(b)]`, where `I(b)` is membership of `b` in the rounded
ideal `iD(I)`. -/
theorem mem_finiteInfoIsoOf_inv (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD)
    (S : Γ ⟶ (R.roundedObs σ : C)) (I : Γ ⟶ D.dcpo.A.carrier) :
    Upper.Mem D.dcpo.A I (S ≫ (finiteInfoIsoOf hR iD).inv.arrow ≫ D.obs.arrow) ↔
      Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier, R.Mem b (e ≫ I ≫ iD.hom.map.f.arrow) ∧
        Truth.Holds ρ (SemidecidableUpper.value σ (e ≫ S ≫ (R.roundedObs σ).arrow) b)) := by
  rw [finiteInfoIsoOf_inv_arrow, Category.assoc, obsOmegaIso_hom_arrow_obs,
    ← Category.assoc (finiteInfoIso hD hR).inv.arrow, ← Category.assoc S, Upper.mem_comap]
  exact (mem_finiteInfoIso_inv (hD := hD) hR S (I ≫ iD.hom.map.f.arrow)).trans Iff.rfl

/-- Theorem 32.1, last clause, for `D`: at every effective point the right side of (32.1) is a
`Σ`-classified existential over the overt object `B`. -/
theorem admissible_finiteInfoOf (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD)
    (S : Γ ⟶ (R.roundedObs σ : C)) (x : Γ ⟶ ((underlying D).points : C)) :
    Admissible ρ σ (existsOn R.B.carrier
      (R.memberFamily (x ≫ (underlying D).points.arrow ≫ iD.hom.map.f.arrow) ⊓
        R.familyOf (S ≫ (R.roundedObs σ).arrow ≫ toUpper σ R.B))) := by
  have h := admissible_finiteInfo (hD := hD) hR S (x ≫ ptMap' iD.hom)
  rwa [Category.assoc, ptMap'_arrow] at h

/-- The witness object `W_U = {(I, b) ∈ P_D × B | I(b) ∧ U(r(b))}` of an observation `U` of `D`
in context `Γ`, for an effective basis `iD : D ≅ D_r`. -/
def witnessOf (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD) (U : Γ ⟶ (D.obs : C)) :
    Subobject ((((underlying D).points : C) ⊗ R.B.carrier) ⊗ Γ) :=
  pull (lift (fst _ _ ≫ fst _ _ ≫ (underlying D).points.arrow ≫ iD.hom.map.f.arrow)
      (fst _ _ ≫ snd _ _)) R.coordinateFamily ⊓
    pull (lift (fst _ _ ≫ snd _ _ ≫ basicPointOf hR iD ≫ (underlying D).points.arrow)
      (snd _ _ ≫ U ≫ D.obs.arrow)) (Upper.family D.dcpo.A)

theorem factors_witnessOf (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD)
    (U : Γ ⟶ (D.obs : C)) (k : T ⟶ (((underlying D).points : C) ⊗ R.B.carrier) ⊗ Γ) :
    (witnessOf hR iD U).Factors k ↔
      R.Mem (k ≫ fst _ _ ≫ snd _ _)
          (k ≫ fst _ _ ≫ fst _ _ ≫ (underlying D).points.arrow ≫ iD.hom.map.f.arrow) ∧
        Upper.Mem D.dcpo.A ((k ≫ fst _ _ ≫ snd _ _) ≫ basicPointOf hR iD ≫
          (underlying D).points.arrow) (k ≫ snd _ _ ≫ U ≫ D.obs.arrow) := by
  rw [witnessOf, holds_inf, holds_pull, holds_pull, comp_lift, comp_lift]
  refine and_congr ((R.holds_coordinateFamily _ _).trans ?_) ?_
  · exact Iff.rfl
  · simp only [Category.assoc]

/-- **The image equation** for `D`: the projection `W_U → P_D` has image exactly the subobject
classified by `R_D(U)`. -/
theorem image_witnessOf (hR : R.IsEffective σ) (iD : D ≅ R.observedCompletion hD)
    (U : Γ ⟶ (D.obs : C)) :
    (Subobject.«exists» (fst ((underlying D).points : C) R.B.carrier ▷ Γ)).obj
        (witnessOf hR iD U) = classifiedObs (underlying D) U := by
  apply eq_of_holds
  intro T k
  rw [holds_exists, factors_classifiedObs]
  have hU : (R.obs σ).Factors (((k ≫ snd _ _ ≫ U) ≫ obsMap iD.inv) ≫ (R.obs σ).arrow) :=
    Subobject.factors_comp_arrow _
  have key := (mem_iff_completion iD (k ≫ snd _ _ ≫ U)
    (k ≫ fst _ _ ≫ (underlying D).points.arrow)).trans (mem_obs_iff_basic hU _)
  have e : k ≫ snd _ _ ≫ U ≫ D.obs.arrow = (k ≫ snd _ _ ≫ U) ≫ D.obs.arrow := by
    simp only [Category.assoc]
  refine Iff.trans ?_ ((Iff.of_eq (congrArg _ e)).trans key).symm
  constructor
  · intro h
    refine h.map fun S e ⟨a, ha, hW⟩ => ⟨a ≫ fst _ _ ≫ snd _ _, ?_, ?_⟩
    · have h1 : a ≫ fst _ _ ≫ fst _ _ = e ≫ k ≫ fst _ _ := by
        have := congrArg (· ≫ fst _ _) ha
        simpa only [Category.assoc, whiskerRight_fst] using this
      have := ((factors_witnessOf hR iD U a).mp hW).1
      rw [← Category.assoc a (fst _ _) (fst _ _ ≫ _), ← Category.assoc (a ≫ fst _ _),
        Category.assoc a, h1] at this
      simpa only [Category.assoc] using this
    · have h2 : a ≫ snd _ _ = e ≫ k ≫ snd _ _ := by
        have := congrArg (· ≫ snd _ _) ha
        simpa only [Category.assoc, whiskerRight_snd] using this
      have h3 := (mem_basicPointOf_iff hR iD (a ≫ snd _ _ ≫ U) (a ≫ fst _ _ ≫ snd _ _)).mp
        (by simpa only [Category.assoc] using ((factors_witnessOf hR iD U a).mp hW).2)
      simp only [Category.assoc] at h3
      rw [← Category.assoc a (snd _ _), h2] at h3
      simpa only [Category.assoc] using h3
  · intro h
    refine h.map fun S e ⟨b, hb, hm⟩ =>
      ⟨lift (lift (e ≫ k ≫ fst _ _) b) (e ≫ k ≫ snd _ _), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [factors_witnessOf]
      simp only [lift_fst_assoc, lift_snd_assoc, lift_snd]
      refine ⟨by simpa only [Category.assoc] using hb, ?_⟩
      have h3 := (mem_basicPointOf_iff hR iD (e ≫ k ≫ snd _ _ ≫ U) b).mpr
        (by simpa only [Category.assoc] using hm)
      simpa only [Category.assoc] using h3

end AbstractBasis

/-- Theorem 32.1 needs no compact elements or literal finite sets: the rational-cut domain of
Example 19.13 is continuous without being algebraic (`RationalOrder.not_isAlgebraic`), and its
observations are still the rounded `Σ`-valued predicates on the basic rationals. -/
def RationalOrder.finiteInfoIso (O : RationalOrder ρ σ) (hD : IsDominance ρ σ) :
    (Upper.obj O.presentation.rounded).induced (O.presentation.obs σ).arrow ≅
      (SemidecidableUpper.obj σ O.presentation.B).induced (O.presentation.roundedObs σ).arrow :=
  AbstractBasis.finiteInfoIso hD O.isEffective

end EffectiveDomainTheory
