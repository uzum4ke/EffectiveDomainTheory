import EffectiveDomainTheory.DomainTheory.AdmittedIdeals
import EffectiveDomainTheory.DomainTheory.SubmonadAlgebras

/-!
# The universal property of the restriction (§10, Proposition 10.5)

Among internal, parameter-stable submonads of ordinary ideal completion, `JΣ` is the
largest for which `Σ` admits the selected ideal suprema computed through `i : Σ ↪ Ω`.
Equivalently, `JΣ` is terminal among such submonads equipped with an algebra on `Σ` for
which `i` preserves the selected suprema.

The supremum in `Ω` of the image of an ideal `I` of `Σ` is `∃p [I(p) ∧ i(p)]`, the pairing
`χ_I(id_Σ)`. For `I ∈ JΣ Σ` it lies in `Σ` by definition; it is the least upper bound in
`Σ`, and the union identity gives the algebra laws.

Conversely, let `M` be a submonad for which these suprema lie in `Σ`. For `I ∈ M P` and a
semidecidable upper predicate `u`, both in an arbitrary context, the slice ideal `I × {u}` of
`P × disc(UΣ P)` is selected, and so is its lower image under evaluation
`(p, u) ↦ u(p)`. Its supremum computed in `Ω` is `χ_I(u)`, so `χ_I(u) ∈ Σ` and `I ∈ JΣ P`.
The parameter `u` is carried by the slice closure: this is the internal parameter
dependence of the submonads. The factorization `M → JΣ` is unique because `JΣ ↪ Idl` is
monic, and its monad equations are reflected by that inclusion.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace SemidecidableUpper

variable (σ : Subobject Ω)

/-- The semidecidable upper predicate `id_Σ` of `Σ`, in context `Γ`. -/
def identity (ρ : SubobjectRepresentableBy Ω) (Γ : C) : Γ ⟶ (obj σ (sigma ρ σ)).carrier :=
  encode σ (sigma ρ σ) (fst _ _) (by
    intro T e p q h
    simpa only [lift_fst_assoc] using (OmegaCat.induced_relates ..).mp h)

@[simp] theorem value_identity (e : Δ ⟶ Γ) (p : Δ ⟶ (sigma ρ σ).carrier) :
    value σ (e ≫ identity σ ρ Γ) p = p ≫ σ.arrow := by
  rw [identity, value_encode, lift_fst_assoc]

theorem comp_identity (e : Δ ⟶ Γ) : e ≫ identity σ ρ Γ = identity σ ρ Δ := by
  apply SemidecidableUpper.ext
  intro T d p
  rw [← Category.assoc, value_identity, value_identity]

/-- The supremum computed in `Ω` of the image under `i` of an ideal of `Σ`:
`∃p [I(p) ∧ i(p)] = χ_I(id_Σ)`. -/
def omegaSup (I : Γ ⟶ (Ideal.obj (sigma ρ σ)).carrier) : Γ ⟶ Ω :=
  lift (identity σ ρ Γ) I ≫ pairing σ (sigma ρ σ)

theorem comp_omegaSup (e : Δ ⟶ Γ) (I : Γ ⟶ (Ideal.obj (sigma ρ σ)).carrier) :
    e ≫ omegaSup σ I = omegaSup σ (e ≫ I) := by
  rw [omegaSup, omegaSup, comp_lift_pairing, comp_identity]

theorem holds_omegaSup (I : Γ ⟶ (Ideal.obj (sigma ρ σ)).carrier) :
    Truth.Holds ρ (omegaSup σ I) ↔ Locally Γ (fun T e => ∃ p : T ⟶ (σ : C),
      Ideal.Mem (sigma ρ σ) p (e ≫ I) ∧ Truth.Holds ρ (p ≫ σ.arrow)) := by
  rw [omegaSup, holds_pairing]
  simp only [value_identity]

/-- `∃p [I(p) ∧ i(p)]` is the least upper bound in `Ω` of the image of `I`. -/
theorem omegaSup_le (I : Γ ⟶ (Ideal.obj (sigma ρ σ)).carrier) (x : Γ ⟶ Ω) :
    (Truth.obj ρ).relates (omegaSup σ I) x ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ (σ : C)),
      Ideal.Mem (sigma ρ σ) p (e ≫ I) → (Truth.obj ρ).relates (p ≫ σ.arrow) (e ≫ x) := by
  rw [Truth.relates_iff]
  constructor
  · intro h T e p hp
    rw [Truth.relates_iff]
    intro U d hpd
    have hs : Truth.Holds ρ ((d ≫ e) ≫ omegaSup σ I) := by
      rw [comp_omegaSup, holds_omegaSup]
      exact Locally.here ⟨d ≫ p, by
        simpa only [Category.id_comp, Category.assoc] using Ideal.mem_reindex _ hp d,
        by simpa only [Category.id_comp, Category.assoc] using hpd⟩
    simpa only [Category.assoc] using h (d ≫ e) hs
  · intro h T d hs
    rw [comp_omegaSup, holds_omegaSup] at hs
    obtain ⟨U, k, hk, p, hp, hpσ⟩ := hs
    have := hk
    apply holds_of_cover k
    have hh := (Truth.relates_iff ρ _ _).mp (h (k ≫ d) p (by simpa only [Category.assoc] using hp))
      (𝟙 U) (by simpa only [Category.id_comp] using hpσ)
    simpa only [Category.id_comp, Category.assoc] using hh

/-- Evaluation `(p, u) ↦ u(p)`, with the predicate held fixed as a discrete parameter. -/
def evaluation (P : OmegaCat ρ) : P.product (OmegaCat.discrete ρ (obj σ P).carrier) ⟶ sigma ρ σ :=
  OmegaFunctor.ofArrow
    (OmegaCat.evalAt (P := P) (Q := sigma ρ σ) (fst _ _) (snd _ _ ≫ (locus σ P).arrow)) (by
      intro T x y h
      have h' := (OmegaCat.product_relates ..).mp h
      have he := (OmegaCat.discrete_relates ..).mp h'.2
      apply (OmegaCat.induced_relates ..).mpr
      have hv := value_mono σ (x ≫ snd _ _) h'.1
      have he' : y ≫ snd P.carrier (obj σ P).carrier ≫ (locus σ P).arrow =
          x ≫ snd P.carrier (obj σ P).carrier ≫ (locus σ P).arrow := by
        rw [← Category.assoc, ← he, Category.assoc]
      simp only [OmegaCat.comp_evalAt, Category.assoc]
      rw [he']
      simpa only [value, Category.assoc] using hv)

/-- Slicing `id_Σ ∘ ev` at `u` recovers `u`. -/
theorem sliceAt_evaluation (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) :
    sliceAt σ P (comap σ (evaluation σ P) (identity σ ρ Γ)) u = u := by
  apply SemidecidableUpper.ext
  intro T e p
  rw [value_sliceAt, value_comap, value_identity]
  simp only [evaluation, OmegaFunctor.ofArrow, OmegaCat.comp_evalAt, lift_fst, lift_snd_assoc,
    value, Category.assoc]

end SemidecidableUpper

/-! ## `Σ` is a `JΣ`-algebra -/

namespace Admitted

open SemidecidableUpper

variable (σ : Subobject Ω)

/-- For `I ∈ JΣ Σ`, the supremum `χ_I(id_Σ)` computed in `Ω` lies in `Σ`. -/
theorem omegaSup_factors (I : Γ ⟶ (Ideal.obj (sigma ρ σ)).carrier)
    (hI : (locus σ (sigma ρ σ)).Factors I) : σ.Factors (omegaSup σ I) := by
  have h := (factors_iff σ _ I).mp hI (𝟙 Γ) (identity σ ρ Γ)
  rw [omegaSup]
  simpa only [Category.id_comp] using h

@[irreducible] private def sigmaSupArrow (ρ : SubobjectRepresentableBy Ω) :
    ((submonad ρ σ).obj (sigma ρ σ)).carrier ⟶ (sigma ρ σ).carrier :=
  σ.factorThru _ (omegaSup_factors σ _ (Subobject.factors_self (locus σ (sigma ρ σ))))

private theorem sigmaSupArrow_spec (I : Γ ⟶ ((submonad ρ σ).obj (sigma ρ σ)).carrier) :
    I ≫ sigmaSupArrow σ ρ ≫ σ.arrow = omegaSup σ (I ≫ (locus σ (sigma ρ σ)).arrow) := by
  rw [sigmaSupArrow, Subobject.factorThru_arrow, comp_omegaSup]

/-- The supremum map `JΣ Σ → Σ`, `I ↦ χ_I(id_Σ)`. -/
def sigmaSup (ρ : SubobjectRepresentableBy Ω) : (submonad ρ σ).obj (sigma ρ σ) ⟶ sigma ρ σ :=
  OmegaFunctor.ofArrow (P := (submonad ρ σ).obj (sigma ρ σ)) (Q := sigma ρ σ)
    (sigmaSupArrow σ ρ) (by
    intro T I J h
    have hIJ : (Ideal.obj (sigma ρ σ)).relates (I ≫ (locus σ (sigma ρ σ)).arrow)
        (J ≫ (locus σ (sigma ρ σ)).arrow) := (OmegaCat.induced_relates ..).mp h
    apply (OmegaCat.induced_relates (Truth.obj ρ) σ.arrow _ _).mpr
    rw [Category.assoc, sigmaSupArrow_spec σ I, Category.assoc, sigmaSupArrow_spec σ J]
    exact pairing_mono σ (sigma ρ σ) (identity σ ρ T) hIJ)

/-- `i` computes the selected suprema of `Σ`: `i (⋁ I) = ∃p [I(p) ∧ i(p)]`. -/
theorem sigmaSup_spec (I : Γ ⟶ ((submonad ρ σ).obj (sigma ρ σ)).carrier) :
    I ≫ (sigmaSup σ ρ).arrow ≫ σ.arrow = omegaSup σ (I ≫ (locus σ (sigma ρ σ)).arrow) :=
  sigmaSupArrow_spec σ I

theorem sigmaSup_adjoint (ρ : SubobjectRepresentableBy Ω) :
    OmegaFunctor.IsAdjoint (sigmaSup σ ρ) ((submonad ρ σ).unit (sigma ρ σ)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I x
  have hI : (I ≫ (sigmaSup σ ρ).arrow) ≫ σ.arrow =
      omegaSup σ (I ≫ (locus σ (sigma ρ σ)).arrow) := by
    rw [Category.assoc]
    exact sigmaSup_spec σ I
  have e₁ : (sigma ρ σ).relates (I ≫ (sigmaSup σ ρ).arrow) x ↔
      (Truth.obj ρ).relates (omegaSup σ (I ≫ (locus σ (sigma ρ σ)).arrow)) (x ≫ σ.arrow) := by
    have h := OmegaCat.induced_relates (Truth.obj ρ) σ.arrow (I ≫ (sigmaSup σ ρ).arrow) x
    rw [hI] at h
    exact h
  have e₂ := omegaSup_le σ (I ≫ (locus σ (sigma ρ σ)).arrow) (x ≫ σ.arrow)
  have e₃ := IdealSubmonad.relates_iff (submonad ρ σ) (sigma ρ σ) I
    (x ≫ ((submonad ρ σ).unit (sigma ρ σ)).arrow)
  refine e₁.trans (e₂.trans (Iff.trans ?_ e₃.symm))
  constructor
  · intro h U e a ha
    have ha' : Ideal.Mem (sigma ρ σ) a (e ≫ I ≫ (locus σ (sigma ρ σ)).arrow) := by
      have hh := ha
      change Ideal.Mem (sigma ρ σ) a ((e ≫ I) ≫ (locus σ (sigma ρ σ)).arrow) at hh
      rwa [Category.assoc] at hh
    have hr : (Truth.obj ρ).relates (a ≫ σ.arrow) ((e ≫ x) ≫ σ.arrow) := by
      rw [Category.assoc]
      exact h e a ha'
    have hm := ((submonad ρ σ).mem_unit (sigma ρ σ) a (e ≫ x)).mpr
      ((OmegaCat.induced_relates (Truth.obj ρ) σ.arrow a (e ≫ x)).mpr hr)
    rwa [Category.assoc] at hm
  · intro h U e a ha
    have ha' : (submonad ρ σ).Mem (sigma ρ σ) a (e ≫ I) := by
      change Ideal.Mem (sigma ρ σ) a ((e ≫ I) ≫ (locus σ (sigma ρ σ)).arrow)
      rwa [Category.assoc]
    have hm := h e a ha'
    rw [← Category.assoc] at hm
    have hr := (OmegaCat.induced_relates (Truth.obj ρ) σ.arrow a (e ≫ x)).mp
      (((submonad ρ σ).mem_unit (sigma ρ σ) a (e ≫ x)).mp hm)
    rwa [Category.assoc] at hr

/-- Proposition 10.5: `Σ` is a `JΣ`-algebra, with structure map the supremum computed in
`Ω` through `i`. -/
def sigmaAlgebra (ρ : SubobjectRepresentableBy Ω) : (submonad ρ σ).Algebra :=
  (submonad ρ σ).algebraOfSup (sigmaSup σ ρ)
    (OmegaCat.induced_separated (Truth.separated ρ) σ.arrow) (sigmaSup_adjoint σ ρ)

@[simp] theorem sigmaAlgebra_A (ρ : SubobjectRepresentableBy Ω) :
    (sigmaAlgebra σ ρ).A = sigma ρ σ := rfl

@[simp] theorem sigmaAlgebra_a (ρ : SubobjectRepresentableBy Ω) :
    (sigmaAlgebra σ ρ).a = sigmaSup σ ρ := rfl

end Admitted

/-! ## Proposition 10.5 -/

namespace IdealSubmonad

open SemidecidableUpper

variable (D : IdealSubmonad ρ) (σ : Subobject Ω)

/-- `Σ` admits the selected suprema computed through `i : Σ ↪ Ω`: for every selected ideal
`I` of `Σ`, in every context, `∃p [I(p) ∧ i(p)] ∈ Σ`. -/
def AdmitsSigmaSups : Prop :=
  ∀ ⦃Γ : C⦄ (I : Γ ⟶ (D.obj (sigma ρ σ)).carrier),
    σ.Factors (omegaSup σ (I ≫ (D.locus (sigma ρ σ)).arrow))

/-- A structure map on `Σ` whose suprema are computed through `i` makes `Σ` admit the
selected suprema. -/
theorem admitsSigmaSups_of_sup (a : D.obj (sigma ρ σ) ⟶ sigma ρ σ)
    (ha : ∀ ⦃Γ : C⦄ (I : Γ ⟶ (D.obj (sigma ρ σ)).carrier),
      I ≫ a.arrow ≫ σ.arrow = omegaSup σ (I ≫ (D.locus (sigma ρ σ)).arrow)) :
    D.AdmitsSigmaSups σ := by
  intro Γ I
  rw [← ha, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

/-- `JΣ` admits the selected suprema of `Σ`. -/
theorem admitted_admitsSigmaSups : (Admitted.submonad ρ σ).AdmitsSigmaSups σ :=
  admitsSigmaSups_of_sup _ σ (Admitted.sigmaSup σ ρ) (fun _ I => Admitted.sigmaSup_spec σ I)

variable {D σ}

/-- `sliceArrow` is the selected slice ideal `I × {a}`. -/
private theorem sliceArrow_locus (P : OmegaCat ρ) {A : C} (I : Γ ⟶ (D.obj P).carrier)
    (a : Γ ⟶ A) :
    lift I a ≫ D.sliceArrow P A ≫ (D.locus _).arrow =
      lift (I ≫ (D.locus P).arrow) a ≫ Scott.sliceIdeal P A := by
  rw [sliceArrow, restrict_arrow, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

/-- Proposition 10.5: a submonad for which `Σ` admits the selected suprema computed through
`i` is contained in `JΣ`. For `I ∈ M P` and `u`, the lower image of `I × {u}` under
evaluation is a selected ideal of `Σ` whose supremum in `Ω` is `χ_I(u)`. -/
theorem locus_le_admitted (h : D.AdmitsSigmaSups σ) (P : OmegaCat ρ) :
    D.locus P ≤ Admitted.locus σ P := by
  rw [le_iff_holds]
  intro Γ I hI
  apply (Admitted.factors_iff σ P I).mpr
  intro T e u
  let J : T ⟶ (D.obj P).carrier := D.restrict (e ≫ I) (Subobject.factors_of_factors_right e hI)
  have hJ : J ≫ (D.locus P).arrow = e ≫ I := D.restrict_arrow _ _
  let K : T ⟶ (D.obj (sigma ρ σ)).carrier :=
    lift J u ≫ D.sliceArrow P (SemidecidableUpper.obj σ P).carrier ≫ (D.map (evaluation σ P)).arrow
  have hm : (D.map (evaluation σ P)).arrow ≫ (D.locus (sigma ρ σ)).arrow =
      (D.locus _).arrow ≫ (Ideal.completionFunctor.map (evaluation σ P)).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl (evaluation σ P))
  have hK : K ≫ (D.locus (sigma ρ σ)).arrow =
      (lift (e ≫ I) u ≫ Scott.sliceIdeal P (SemidecidableUpper.obj σ P).carrier) ≫
        (Ideal.completionFunctor.map (evaluation σ P)).arrow := by
    simp only [K, Category.assoc, hm]
    rw [← Category.assoc (D.sliceArrow _ _), ← Category.assoc (lift J u), sliceArrow_locus, hJ,
      Category.assoc]
  have hs := h K
  rw [hK, omegaSup, Admitted.pairing_lowerImage, Admitted.pairing_slice,
    sliceAt_evaluation] at hs
  exact hs

/-- Proposition 10.5, maximality: `Σ` admits the selected suprema computed through `i`
exactly for the submonads contained in `JΣ`. -/
theorem admitsSigmaSups_iff : D.AdmitsSigmaSups σ ↔ ∀ P, D.locus P ≤ Admitted.locus σ P := by
  constructor
  · exact fun h P => locus_le_admitted h P
  · intro h Γ I
    have hI : (Admitted.locus σ (sigma ρ σ)).Factors (I ≫ (D.locus (sigma ρ σ)).arrow) :=
      Subobject.factors_of_le _ (h _) (Subobject.factors_comp_arrow I)
    exact Admitted.omegaSup_factors σ _ hI

/-- The factorization of `M ↪ Idl` through `JΣ ↪ Idl`, componentwise. -/
def toAdmittedApp (h : D.AdmitsSigmaSups σ) (P : OmegaCat ρ) :
    D.obj P ⟶ (Admitted.submonad ρ σ).obj P :=
  (Admitted.submonad ρ σ).corestrict (D.incl P)
    (Subobject.factors_of_le _ (locus_le_admitted h P) (Subobject.factors_self _))

@[reassoc (attr := simp)] theorem toAdmittedApp_incl (h : D.AdmitsSigmaSups σ)
    (P : OmegaCat ρ) :
    toAdmittedApp h P ≫ (Admitted.submonad ρ σ).incl P = D.incl P :=
  (Admitted.submonad ρ σ).corestrict_incl _ _

/-- Proposition 10.5, terminality: the monad morphism `M → JΣ` over ordinary ideal
completion. -/
def toAdmitted (h : D.AdmitsSigmaSups σ) : MonadHom D.monad (Admitted.monad ρ σ) where
  app := toAdmittedApp h
  naturality P Q f := by
    apply (Admitted.submonad ρ σ).hom_ext
    change (D.map f ≫ toAdmittedApp h Q) ≫ (Admitted.submonad ρ σ).incl Q =
      (toAdmittedApp h P ≫ (Admitted.submonad ρ σ).map f) ≫ (Admitted.submonad ρ σ).incl Q
    simp only [Category.assoc, toAdmittedApp_incl, map_incl, toAdmittedApp_incl_assoc]
  app_η P := by
    apply (Admitted.submonad ρ σ).hom_ext
    change (D.unit P ≫ toAdmittedApp h P) ≫ (Admitted.submonad ρ σ).incl P =
      (Admitted.submonad ρ σ).unit P ≫ (Admitted.submonad ρ σ).incl P
    simp only [Category.assoc, toAdmittedApp_incl, unit_incl]
  app_μ P := by
    apply (Admitted.submonad ρ σ).hom_ext
    change (D.mult P ≫ toAdmittedApp h P) ≫ (Admitted.submonad ρ σ).incl P =
      ((D.map (toAdmittedApp h P) ≫ toAdmittedApp h ((Admitted.submonad ρ σ).obj P)) ≫
        (Admitted.submonad ρ σ).mult P) ≫ (Admitted.submonad ρ σ).incl P
    rw [Category.assoc, toAdmittedApp_incl, mult_incl, Category.assoc, Category.assoc,
      (Admitted.submonad ρ σ).mult_incl, toAdmittedApp_incl_assoc,
      ← Category.assoc (D.map (toAdmittedApp h P)), map_incl, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc, toAdmittedApp_incl]

theorem toAdmitted_incl (h : D.AdmitsSigmaSups σ) (P : OmegaCat ρ) :
    (toAdmitted h).app P ≫ (Admitted.inclusion ρ σ).app P = D.inclusion.app P :=
  toAdmittedApp_incl h P

/-- Proposition 10.5, uniqueness: a factorization through `JΣ ↪ Idl` is unique, since the
inclusion is monic. -/
theorem toAdmitted_unique (h : D.AdmitsSigmaSups σ)
    (φ : MonadHom D.monad (Admitted.monad ρ σ))
    (hφ : ∀ P, φ.app P ≫ (Admitted.inclusion ρ σ).app P = D.inclusion.app P) :
    φ = toAdmitted h := by
  apply MonadHom.ext
  funext P
  apply (Admitted.submonad ρ σ).hom_ext
  exact (hφ P).trans (toAdmitted_incl h P).symm

end IdealSubmonad

end EffectiveDomainTheory
