import EffectiveDomainTheory.RoundedSplitting

/-!
# Effective points of a rounded completion (§19: Theorem 19.10, Lemma 19.11)

*Theorem 19.10.* There is a canonical isomorphism over `D_r`,

  `PtΣ(D_r) ≅ D_r ×_{Ω^B} Σ^B`,     (19.5)

and under it observation is `Obs_r(I, S) = ∃^Σ_B b [I(b) ∧ S(b)]`. In particular each basic
point `r(b)` is effectively parametrized by `B`. We prove (19.5) as an equality of subobjects
of `D_r` (`points_eq`), where `D_r → Ω^B` is membership `I ↦ (b ↦ I(b))` and `Σ^B ↪ Ω^B` is
`i^B`. Its generalized elements are the families of rounded ideals whose membership predicate
is `Σ`-classified, jointly in all variables.

*Lemma 19.11.* For a searchable `(B, r)` and a rounded ideal `I`, uniformly in every parameter
context, `I ∈ JΣ B` iff `b ↦ I(b)` factors through `Σ` (`admitted_iff`). Consequently the
fixed subalgebra of `r♯ : JΣ B → JΣ B` is canonically `PtΣ(D_r)` as a subobject of `Idl(B)`
(`fixed_eq_points`), with the same algebra structure (`fixedAlgebraIso`). The rows `r(b)` are
admitted, so `r` corestricts to a `JΣ`-Kleisli arrow `r_J` whose extension is idempotent.

The forward direction of Lemma 19.11 is proved without making the order of `B`
semidecidable. It goes through the effective projection `q_r` of Proposition 19.9 and the
identification `PtΣ(FΣ B) = JΣ B` of Theorem 18.1.

We also record a general fact used for the algebra structures. Any Ω-isomorphism between
the carriers of two algebras of an ideal doctrine is an algebra isomorphism, because algebra
structures are left adjoints of the unit on separated objects.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Auxiliary: isomorphisms from inverse arrows, and algebra isomorphisms -/

namespace OmegaCat

/-- Mutually inverse monotone arrows give an isomorphism of Ω-categories. -/
def isoOfArrows {X Y : OmegaCat ρ} (f : X.carrier ⟶ Y.carrier) (g : Y.carrier ⟶ X.carrier)
    (hf : ∀ ⦃T : C⦄ {x y : T ⟶ X.carrier}, X.relates x y → Y.relates (x ≫ f) (y ≫ f))
    (hg : ∀ ⦃T : C⦄ {x y : T ⟶ Y.carrier}, Y.relates x y → X.relates (x ≫ g) (y ≫ g))
    (hfg : f ≫ g = 𝟙 _) (hgf : g ≫ f = 𝟙 _) : X ≅ Y where
  hom := OmegaFunctor.ofArrow f hf
  inv := OmegaFunctor.ofArrow g hg
  hom_inv_id := OmegaFunctor.ext hfg
  inv_hom_id := OmegaFunctor.ext hgf

end OmegaCat

omit [MonoidalClosed C] in
theorem OmegaFunctor.isAdjoint_of_iso {X Y : OmegaCat ρ} (φ : X ≅ Y) :
    OmegaFunctor.IsAdjoint φ.hom φ.inv := by
  apply (OmegaFunctor.isAdjoint_iff _ _).mpr
  intro T x y
  constructor
  · intro h
    have h' := φ.inv.map_rel h
    rwa [Category.assoc, ← OmegaFunctor.arrow_comp, φ.hom_inv_id, OmegaFunctor.arrow_id,
      Category.comp_id] at h'
  · intro h
    have h' := φ.hom.map_rel h
    rwa [Category.assoc, ← OmegaFunctor.arrow_comp, φ.inv_hom_id, OmegaFunctor.arrow_id,
      Category.comp_id] at h'

namespace IdealDoctrine

variable (D : IdealDoctrine ρ)

/-- An Ω-isomorphism of carriers commutes with algebra structures: both composites are left
adjoint to the unit, and left adjoints into a separated object are unique. -/
theorem algebra_hom_of_iso {X Y : D.Algebra} (φ : X.A ≅ Y.A) :
    D.map φ.hom ≫ Y.a = X.a ≫ φ.hom := by
  have h₁ : OmegaFunctor.IsAdjoint (D.map φ.hom ≫ Y.a) (D.unit Y.A ≫ D.map φ.inv) :=
    Ideal.adjoint_comp (D.adjoint_map (OmegaFunctor.isAdjoint_of_iso φ)) (D.algebra_sup_adjoint Y)
  have h₂ : OmegaFunctor.IsAdjoint (X.a ≫ φ.hom) (φ.inv ≫ D.unit X.A) :=
    Ideal.adjoint_comp (D.algebra_sup_adjoint X) (OmegaFunctor.isAdjoint_of_iso φ)
  have hn : φ.inv ≫ D.unit X.A = D.unit Y.A ≫ D.map φ.inv := D.monad.η.naturality φ.inv
  rw [hn] at h₂
  exact Ideal.leftAdjoint_unique (D.algebra_separated Y) h₁ h₂

/-- An Ω-isomorphism of carriers is an isomorphism of algebras. -/
def algebraIsoOfIso {X Y : D.Algebra} (φ : X.A ≅ Y.A) : X ≅ Y :=
  Monad.Algebra.isoMk φ (D.algebra_hom_of_iso φ)

@[simp] theorem algebraIsoOfIso_hom_f {X Y : D.Algebra} (φ : X.A ≅ Y.A) :
    (D.algebraIsoOfIso φ).hom.f = φ.hom := rfl

/-- The extension of a selected-ideal Kleisli arrow, read in ordinary ideals. -/
theorem extend_incl {P Q : OmegaCat ρ} (f : P ⟶ D.obj Q) :
    D.extend f ≫ D.incl Q = D.incl P ≫ Ideal.extend (f ≫ D.incl Q) := by
  rw [extend, Category.assoc, mult_incl, map_incl_assoc]
  congr 1
  change Ideal.extend (f ≫ Ideal.yoneda _) ≫ Ideal.extend (D.incl Q ≫ Ideal.yoneda _) ≫
    Ideal.extend (𝟙 _) = _
  simp only [Ideal.extend_assoc, Category.assoc, Ideal.yoneda_extend, Category.comp_id]

end IdealDoctrine

/-! ## `Σ^X ⊆ Ω^X` -/

/-- `Σ^X ↪ Ω^X`, the exponential of the dominance inclusion. -/
abbrev sigmaPower (σ : Subobject Ω) (X : C) : Subobject (Power (Ω := Ω) X) :=
  Subobject.mk ((ihom X).map σ.arrow)

/-- A predicate on `X` in context `Γ` factors through `Σ^X` iff it is `Σ`-classified. -/
theorem factors_sigmaPower_iff {X : C} (g : Γ ⟶ Power (Ω := Ω) X) :
    (sigmaPower σ X).Factors g ↔ Admissible ρ σ (family ρ g) := by
  rw [Subobject.mk_factors_iff, admissible_iff_factor]
  have hs : ρ.homEquiv.symm (family ρ g) = MonoidalClosed.uncurry g :=
    ρ.homEquiv.symm_apply_apply _
  rw [hs]
  constructor
  · rintro ⟨h, hh⟩
    let h' : Γ ⟶ (ihom X).obj (σ : C) := h
    have hh' : h' ≫ (ihom X).map σ.arrow = g := hh
    exact ⟨MonoidalClosed.uncurry h', by rw [← MonoidalClosed.uncurry_natural_right, hh']⟩
  · rintro ⟨f, hf⟩
    refine ⟨(MonoidalClosed.curry f : Γ ⟶ (ihom X).obj (σ : C)), ?_⟩
    change MonoidalClosed.curry f ≫ (ihom X).map σ.arrow = g
    rw [← MonoidalClosed.curry_natural_right, hf, MonoidalClosed.curry_uncurry]

namespace ApproximationPresentation

variable (R : ApproximationPresentation ρ)

/-! ## Membership as a map `D_r → Ω^B` -/

/-- The membership family `{(b, s) | b ∈ I(s)}` of a family of rounded ideals. -/
abbrev memberFamily (I : Γ ⟶ R.rounded.carrier) : Subobject (R.B.carrier ⊗ Γ) :=
  Family.changeParam (Ideal.family R.B) (I ≫ R.locus.arrow)

theorem holds_memberFamily (I : Γ ⟶ R.rounded.carrier) (b : Δ ⟶ R.B.carrier) (t : Δ ⟶ Γ) :
    Family.Holds (R.memberFamily I) b t ↔ R.Mem b (t ≫ I) := by
  rw [Family.holds_changeParam]
  simp only [Mem, Category.assoc]

theorem factors_memberFamily (I : Γ ⟶ R.rounded.carrier) (k : Δ ⟶ R.B.carrier ⊗ Γ) :
    (R.memberFamily I).Factors k ↔ R.Mem (k ≫ fst _ _) (k ≫ snd _ _ ≫ I) := by
  have h := R.holds_memberFamily I (k ≫ fst _ _) (k ≫ snd _ _)
  change (R.memberFamily I).Factors (lift (k ≫ fst _ _) (k ≫ snd _ _)) ↔ _ at h
  rw [lift_comp_fst_snd, Category.assoc] at h
  exact h

theorem memberFamily_substitute (I : Γ ⟶ R.rounded.carrier) (g : Δ ⟶ Γ) :
    Family.changeParam (R.memberFamily I) g = R.memberFamily (g ≫ I) := by
  apply Matrix.eq_of_pairs
  intro T b t
  change Family.Holds _ b t ↔ Family.Holds _ b t
  rw [Family.holds_changeParam, holds_memberFamily, holds_memberFamily, Category.assoc]

/-- Membership `D_r → Ω^B`, `I ↦ (b ↦ I(b))`. -/
abbrev membership : R.rounded.carrier ⟶ Power (Ω := Ω) R.B.carrier :=
  R.locus.arrow ≫ (Ideal.locus R.B).arrow

theorem family_membership (I : Γ ⟶ R.rounded.carrier) :
    family ρ (I ≫ R.membership) = R.memberFamily I := by
  rw [memberFamily, Ideal.family, Family.restrict, Family.changeParam_comp, Family.universal_at,
    Category.assoc]

/-- (19.5): `D_r ×_{Ω^B} Σ^B`, the rounded ideals whose membership is `Σ`-valued. -/
def sigmaRounded (σ : Subobject Ω) : Subobject R.rounded.carrier :=
  pull R.membership (sigmaPower σ R.B.carrier)

theorem factors_sigmaRounded_iff (I : Γ ⟶ R.rounded.carrier) :
    (R.sigmaRounded σ).Factors I ↔ Admissible ρ σ (R.memberFamily I) := by
  rw [sigmaRounded, holds_pull, factors_sigmaPower_iff, family_membership]

/-! ## Theorem 19.10 -/

theorem factors_memberFamily_inf (I : Γ ⟶ R.rounded.carrier)
    (V : Γ ⟶ (Upper.obj R.B).carrier) (b : Δ ⟶ R.B.carrier) (t : Δ ⟶ Γ) :
    (R.memberFamily I ⊓ R.familyOf V).Factors (lift b t) ↔
      R.Mem b (t ≫ I) ∧ Upper.Mem R.B b (t ≫ V) := by
  rw [holds_inf]
  exact and_congr (R.holds_memberFamily I b t) (Family.holds_changeParam ..)

/-- The value of an observation of `D_r` is the restricted existential of (19.3). -/
theorem value_scott (I : Γ ⟶ R.rounded.carrier) {U : Γ ⟶ (Upper.obj R.rounded).carrier}
    (hU : R.scottLocus.Factors U) :
    Points.value R.rounded I U =
      existsOn R.B.carrier (R.memberFamily I ⊓ R.familyOf (U ≫ R.traceMap.arrow)) :=
  eq_of_holds fun T k => by
    rw [Points.factors_value, holds_existsOn]
    have e : k ≫ U = (k ≫ U) ≫ R.traceMap.arrow ≫ R.extensionMap.arrow := by
      rw [Category.assoc, R.traceMap_extensionMap hU]
    rw [e, ← Category.assoc _ R.traceMap.arrow, mem_extensionMap]
    simp only [factors_memberFamily_inf, Category.assoc]

/-- The value of a coordinate open is membership. -/
theorem value_coordinate (I : Γ ⟶ R.rounded.carrier) :
    Points.value R.rounded (snd R.B.carrier Γ ≫ I) (fst R.B.carrier Γ ≫ R.coordinate) =
      R.memberFamily I :=
  eq_of_holds fun _ k => by
    rw [Points.factors_value, ← Category.assoc k (fst _ _), mem_coordinate, factors_memberFamily]

variable {R}

/-- **Theorem 19.10**, (19.5): `PtΣ(D_r) = D_r ×_{Ω^B} Σ^B` as subobjects of `D_r`. -/
theorem points_eq (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    Points.points σ R.rounded (R.obs σ) = R.sigmaRounded σ :=
  eq_of_holds fun T I => by
    rw [Points.factors_points_iff, factors_sigmaRounded_iff]
    constructor
    · intro h
      rw [← R.value_coordinate I]
      exact h (snd _ _) (fst _ _ ≫ R.coordinate) (R.coordinate_mem_obs_at hR _)
    · intro h T' e U hU
      rw [R.value_scott (e ≫ I) ((Upper.factors_scottLocus (D := R.completion) U).mpr
        ((R.factors_obs_iff U).mp hU).1)]
      apply hR.overt
      refine admissible_inf hD ?_ ?_
      · rw [← memberFamily_substitute]
        exact admissible_pullback ρ σ _ h
      · exact (Positive.admissible_changeParam_iff _).mpr ((R.factors_obs_iff U).mp hU).2

/-- Theorem 19.10: the canonical isomorphism `PtΣ(D_r) ≅ D_r ×_{Ω^B} Σ^B` over `D_r`. -/
def pointsIso (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    ObservedPreorder.ptCat (R.effective hD).A ≅ R.rounded.induced (R.sigmaRounded σ).arrow :=
  R.rounded.inducedIso (points_eq hD hR)

@[reassoc (attr := simp)] theorem pointsIso_hom_arrow (hD : IsDominance ρ σ)
    (hR : R.IsSearchable σ) :
    (pointsIso hD hR).hom.arrow ≫ (R.sigmaRounded σ).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow :=
  R.rounded.inducedIso_hom_arrow (points_eq hD hR)

/-- Theorem 19.10: under (19.5), `Obs_r(I, S) = ∃^Σ_B b [I(b) ∧ S(b)]`. The left side lands
in `Σ`, and the right side is the restricted existential over the overt basis. -/
theorem observe_eq (u : Γ ⟶ (R.obs σ : C))
    (x : Γ ⟶ (Points.points σ R.rounded (R.obs σ) : C)) :
    lift u x ≫ Points.observe σ R.rounded (R.obs σ) ≫ σ.arrow =
      ρ.homEquiv.symm (existsOn R.B.carrier
        (R.memberFamily (x ≫ (Points.points σ R.rounded (R.obs σ)).arrow) ⊓
          R.familyOf ((u ≫ (R.obs σ).arrow) ≫ R.traceMap.arrow))) := by
  rw [Points.observe_value, R.value_scott]
  exact (Upper.factors_scottLocus (D := R.completion) _).mpr
    ((R.factors_obs_iff _).mp (Subobject.factors_comp_arrow u)).1

variable (R)

/-- The membership family of the basic family is `ρ` itself. -/
theorem memberFamily_basic : R.memberFamily R.basic.arrow = R.relation := by
  apply Matrix.eq_of_pairs
  intro T a b
  change Family.Holds _ a b ↔ R.relation.Factors (lift a b)
  rw [holds_memberFamily, mem_basic, relation_holds]

variable {R}

/-- Theorem 19.10: each basic point `r(b)` is an effective point, uniformly in `b`. -/
theorem basic_mem_points (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Points.points σ R.rounded (R.obs σ)).Factors R.basic.arrow := by
  rw [points_eq hD hR, factors_sigmaRounded_iff, memberFamily_basic]
  exact hR.classified

/-- Theorem 19.10: the basic family `κ : B → PtΣ(D_r)`, an effective parametrization of the
basic points by `B`. -/
def basicPoint (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) : R.B ⟶ ObservedPreorder.ptCat (R.effective hD).A :=
  OmegaCat.inducedLift R.rounded _ R.basic (basic_mem_points hD hR)

@[reassoc (attr := simp)] theorem basicPoint_ptIncl (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    basicPoint hD hR ≫ ObservedPreorder.ptIncl (R.effective hD).A = R.basic :=
  OmegaCat.inducedLift_inductionMap ..

/-! ## Lemma 19.11 -/

/-- Effective maps send effective points to effective points, at generalized elements. -/
theorem _root_.EffectiveDomainTheory.ObservedPreorder.points_map {X Y : ObservedPreorder ρ σ}
    (f : X ⟶ Y) {x : Γ ⟶ X.carrier.carrier} (hx : X.points.Factors x) :
    Y.points.Factors (x ≫ f.map.arrow) := by
  have h := holds_precomp (ObservedPreorder.points_map_factors f) (X.points.factorThru x hx)
  rwa [← Category.assoc, Subobject.factorThru_arrow] at h

/-- **Lemma 19.11.** For a searchable presentation and a family `I` of rounded ideals in any
context, `I ∈ JΣ B` iff its membership `b ↦ I(b)` factors through `Σ`. -/
theorem admitted_iff (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (I : Γ ⟶ R.rounded.carrier) :
    (Admitted.locus σ R.B).Factors (I ≫ R.locus.arrow) ↔ Admissible ρ σ (R.memberFamily I) := by
  have hfree : (R.freeAlgebra σ).A.points = Admitted.locus σ R.B := points_semanticFree hD R.B
  rw [← factors_sigmaRounded_iff, ← points_eq hD hR, ← hfree]
  constructor
  · intro h
    have h' := ObservedPreorder.points_map (R.projEff hD).f h
    change (Points.points σ R.rounded (R.obs σ)).Factors ((I ≫ R.locus.arrow) ≫ R.proj.arrow)
      at h'
    have e : (I ≫ R.locus.arrow) ≫ R.proj.arrow = I := by
      have hc : R.incl ≫ R.proj = 𝟙 R.rounded :=
        congrArg (fun f => f.f) R.inclScott_projScott
      rw [Category.assoc]
      change I ≫ (R.incl ≫ R.proj).arrow = I
      rw [hc, OmegaFunctor.arrow_id, Category.comp_id]
    rwa [e] at h'
  · intro h
    exact ObservedPreorder.points_map (R.inclEff hD hR).f h

/-- Lemma 19.11, proof: every row `r(b)` is admitted. -/
theorem r_admitted (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Admitted.locus σ R.B).Factors R.r.arrow := by
  have h := (admitted_iff hD hR R.basic.arrow).mpr (by rw [memberFamily_basic]; exact hR.classified)
  have e : R.basic.arrow ≫ R.locus.arrow = R.r.arrow := congrArg OmegaFunctor.arrow R.basic_incl
  rwa [e] at h

/-- `r` corestricted to a `JΣ`-Kleisli arrow `r_J : B → JΣ B`. -/
def rJ (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) : R.B ⟶ (Admitted.doctrine ρ σ).obj R.B :=
  (Admitted.doctrine ρ σ).corestrict R.r (r_admitted hD hR)

@[reassoc (attr := simp)] theorem rJ_incl (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    rJ hD hR ≫ (Admitted.doctrine ρ σ).incl R.B = R.r :=
  (Admitted.doctrine ρ σ).corestrict_incl _ _

/-- `r♯` on `JΣ B`, read in `Idl B`. -/
theorem extend_rJ_incl (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Admitted.doctrine ρ σ).extend (rJ hD hR) ≫ (Admitted.doctrine ρ σ).incl R.B =
      (Admitted.doctrine ρ σ).incl R.B ≫ R.ext := by
  rw [IdealDoctrine.extend_incl, rJ_incl]

/-- `r_J ⋆ r_J = r_J`: the ordinary rounded equation is the `JΣ`-Kleisli equation, since the
inclusion in ordinary ideals reflects equality. -/
theorem rJ_idempotent (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    rJ hD hR ≫ (Admitted.doctrine ρ σ).extend (rJ hD hR) = rJ hD hR := by
  apply (Admitted.doctrine ρ σ).hom_ext
  rw [Category.assoc, extend_rJ_incl, rJ_incl_assoc, R.idempotent, rJ_incl]

/-- The induced idempotent `r♯` on the free `JΣ`-algebra `JΣ B`. -/
abbrev extendJ (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Admitted.monad ρ σ).free.obj R.B ⟶ (Admitted.monad ρ σ).free.obj R.B :=
  (Admitted.doctrine ρ σ).extendFree (rJ hD hR)

theorem extendJ_idempotent (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    extendJ hD hR ≫ extendJ hD hR = extendJ hD hR := by
  apply Monad.Algebra.Hom.ext
  change (Admitted.doctrine ρ σ).extend (rJ hD hR) ≫ (Admitted.doctrine ρ σ).extend (rJ hD hR) =
    (Admitted.doctrine ρ σ).extend (rJ hD hR)
  rw [← IdealDoctrine.extend_assoc, rJ_idempotent]

/-- The fixed subalgebra of `r♯` on `JΣ B`. -/
abbrev fixedSplitting (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :=
  (Admitted.doctrine ρ σ).splitFixed (extendJ hD hR) (extendJ_idempotent hD hR)

/-- The fixed subobject of `r♯` in `JΣ B`. -/
abbrev fixedLocus (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    Subobject ((Admitted.doctrine ρ σ).obj R.B).carrier :=
  equalizerSubobject (extendJ hD hR).f.arrow (𝟙 _)

theorem fixedLocus_fixed (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    ((fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow) ≫ R.ext.arrow =
      (fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow := by
  have hf : (fixedLocus hD hR).arrow ≫ (extendJ hD hR).f.arrow = (fixedLocus hD hR).arrow := by
    have hs := Subobject.factors_self (fixedLocus hD hR)
    rwa [equalizerSubobject_factors_iff, Category.comp_id] at hs
  have hi : (extendJ hD hR).f.arrow ≫ (Admitted.locus σ R.B).arrow =
      (Admitted.locus σ R.B).arrow ≫ R.ext.arrow :=
    congrArg OmegaFunctor.arrow (extend_rJ_incl hD hR)
  rw [Category.assoc, ← hi, ← Category.assoc, hf]

/-- The fixed subobject, into `PtΣ(D_r)`. -/
def fixedToPoints (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (fixedLocus hD hR : C) ⟶ (Points.points σ R.rounded (R.obs σ) : C) :=
  (Points.points σ R.rounded (R.obs σ)).factorThru
    (R.locus.factorThru ((fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow)
      ((R.factors_locus _).mpr (fixedLocus_fixed hD hR)))
    (by
      rw [points_eq hD hR, factors_sigmaRounded_iff, ← admitted_iff hD hR,
        Subobject.factorThru_arrow]
      exact Subobject.factors_comp_arrow _)

@[reassoc (attr := simp)] theorem fixedToPoints_arrow (hD : IsDominance ρ σ)
    (hR : R.IsSearchable σ) :
    fixedToPoints hD hR ≫ (Points.points σ R.rounded (R.obs σ)).arrow ≫ R.locus.arrow =
      (fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow := by
  rw [fixedToPoints, Subobject.factorThru_arrow_assoc, Subobject.factorThru_arrow]

theorem points_admitted (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Admitted.locus σ R.B).Factors
      ((Points.points σ R.rounded (R.obs σ)).arrow ≫ R.locus.arrow) := by
  rw [admitted_iff hD hR, ← factors_sigmaRounded_iff, ← points_eq hD hR]
  exact Subobject.factors_self _

/-- `PtΣ(D_r)`, into the fixed subobject. -/
def pointsToFixed (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Points.points σ R.rounded (R.obs σ) : C) ⟶ (fixedLocus hD hR : C) :=
  (fixedLocus hD hR).factorThru
    ((Admitted.locus σ R.B).factorThru _ (points_admitted hD hR))
    (by
      rw [equalizerSubobject_factors_iff, Category.comp_id]
      apply (cancel_mono (Admitted.locus σ R.B).arrow).mp
      have hi : (extendJ hD hR).f.arrow ≫ (Admitted.locus σ R.B).arrow =
          (Admitted.locus σ R.B).arrow ≫ R.ext.arrow :=
        congrArg OmegaFunctor.arrow (extend_rJ_incl hD hR)
      have hfix : R.locus.arrow ≫ R.ext.arrow = R.locus.arrow :=
        congrArg OmegaFunctor.arrow R.incl_ext
      rw [Category.assoc, hi, Subobject.factorThru_arrow_assoc, Category.assoc, hfix,
        Subobject.factorThru_arrow])

@[reassoc (attr := simp)] theorem pointsToFixed_arrow (hD : IsDominance ρ σ)
    (hR : R.IsSearchable σ) :
    pointsToFixed hD hR ≫ (fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ R.locus.arrow := by
  rw [pointsToFixed, Subobject.factorThru_arrow_assoc, Subobject.factorThru_arrow]

/-- **Lemma 19.11.** The fixed subalgebra of `r♯ : JΣ B → JΣ B` is `PtΣ(D_r)`, as a subobject
of `Idl(B)`. -/
theorem fixed_eq_points (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    Subobject.mk ((fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow) =
      Subobject.mk ((Points.points σ R.rounded (R.obs σ)).arrow ≫ R.locus.arrow) :=
  le_antisymm (Subobject.mk_le_mk_of_comm (fixedToPoints hD hR) (fixedToPoints_arrow hD hR))
    (Subobject.mk_le_mk_of_comm (pointsToFixed hD hR) (pointsToFixed_arrow hD hR))

theorem fixedToPoints_pointsToFixed (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    fixedToPoints hD hR ≫ pointsToFixed hD hR = 𝟙 _ := by
  apply (cancel_mono ((fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow)).mp
  rw [Category.assoc, pointsToFixed_arrow, fixedToPoints_arrow, Category.id_comp]

theorem pointsToFixed_fixedToPoints (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    pointsToFixed hD hR ≫ fixedToPoints hD hR = 𝟙 _ := by
  apply (cancel_mono ((Points.points σ R.rounded (R.obs σ)).arrow ≫ R.locus.arrow)).mp
  rw [Category.assoc, fixedToPoints_arrow, pointsToFixed_arrow, Category.id_comp]

/-- The carriers of the fixed subalgebra and of `PtΣ(D_r)` are isomorphic Ω-categories over
`Idl(B)`. -/
def fixedCarrierIso (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (fixedSplitting hD hR).obj.A ≅ ((pointComparison hD).obj (R.effective hD)).A :=
  OmegaCat.isoOfArrows (fixedToPoints hD hR) (pointsToFixed hD hR)
    (by
      intro T x y h
      change (((Admitted.doctrine ρ σ).obj R.B).induced (fixedLocus hD hR).arrow).relates x y at h
      change (R.rounded.induced (Points.points σ R.rounded (R.obs σ)).arrow).relates _ _
      rw [OmegaCat.induced_relates, OmegaCat.induced_relates] at h
      rw [OmegaCat.induced_relates]
      change ((Ideal.obj R.B).induced R.locus.arrow).relates _ _
      rw [OmegaCat.induced_relates]
      simp only [Category.assoc, fixedToPoints_arrow] at h ⊢
      exact h)
    (by
      intro T x y h
      change (R.rounded.induced (Points.points σ R.rounded (R.obs σ)).arrow).relates x y at h
      change (((Admitted.doctrine ρ σ).obj R.B).induced (fixedLocus hD hR).arrow).relates _ _
      rw [OmegaCat.induced_relates] at h
      change ((Ideal.obj R.B).induced R.locus.arrow).relates _ _ at h
      rw [OmegaCat.induced_relates] at h
      rw [OmegaCat.induced_relates, OmegaCat.induced_relates]
      have e : pointsToFixed hD hR ≫ (fixedLocus hD hR).arrow ≫
          ((Admitted.doctrine ρ σ).locus R.B).arrow =
          (Points.points σ R.rounded (R.obs σ)).arrow ≫ R.locus.arrow :=
        pointsToFixed_arrow hD hR
      simp only [Category.assoc, e] at h ⊢
      exact h)
    (fixedToPoints_pointsToFixed hD hR) (pointsToFixed_fixedToPoints hD hR)

/-- **Lemma 19.11.** The fixed subalgebra of `r♯` on `JΣ B` and the `JΣ`-algebra `PtΣ(D_r)`
of Theorem 18.1 are isomorphic as `JΣ`-algebras, compatibly with their inclusions into
`Idl(B)`: both structures compute the supremum, being left adjoint to the unit. -/
def fixedAlgebraIso (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (fixedSplitting hD hR).obj ≅ (pointComparison hD).obj (R.effective hD) :=
  (Admitted.doctrine ρ σ).algebraIsoOfIso (fixedCarrierIso hD hR)

theorem fixedAlgebraIso_hom_arrow (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (fixedAlgebraIso hD hR).hom.f.arrow ≫ (Points.points σ R.rounded (R.obs σ)).arrow ≫
      R.locus.arrow = (fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow :=
  fixedToPoints_arrow hD hR

end ApproximationPresentation

end EffectiveDomainTheory
