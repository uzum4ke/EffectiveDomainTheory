import EffectiveDomainTheory.DomainTheory.EffectivePointAdjunction
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The monad of the effective-point adjunction (Theorem 18.1, continued)

The effective-point pullback for `FΣ P` is exactly Definition 10.2: an ideal `I` is an
effective point of `FΣ P = (Idl P, {u† | u ∈ clΣ(UΣ P)})` iff `χ_I(u) = u†(I) ∈ Σ` for every
semidecidable `u`. The generators suffice because `u ↦ u†` preserves constants, meets and overt
unions, so the observations that are `Σ`-valued at `I` (Lemma 14.3) pull back to an
observation structure containing `UΣ P`.

Hence `PtΣ FΣ ≅ JΣ` over `Idl`. The unit of `FΣ ⊣ PtΣ` is `p ↦ ↓p`. The counit at `D` sends an
ideal of effective points to its supremum in `D`; on a free completion this is union. So the
induced monad is `JΣ` (Theorem 10.3), and the comparison functor `K : EDcpoΣ → Alg(JΣ)` equips
`PtΣ D` with the supremum of its admitted ideals, calculated in `D`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## `u ↦ u†` preserves the observation operations -/

omit [MonoidalClosed C] in
theorem Family.holds_pull_whiskerRight {A B : C} (g : A ⟶ B) (O : Subobject (B ⊗ J))
    (V : Γ ⟶ A) (j : Γ ⟶ J) :
    Family.Holds (pull (g ▷ J) O) V j ↔ Family.Holds O (V ≫ g) j := by
  simp only [Family.Holds, holds_pull, lift_whiskerRight]

/-- Inverse image along `u ↦ u†` carries observation families on `Idl P` back to `P`. -/
theorem IsObservation.dagger {P : OmegaCat ρ}
    {O : Subobject ((Upper.obj (Ideal.obj P)).carrier ⊗ J)}
    (h : IsObservation σ (Ideal.obj P) O) :
    IsObservation σ P (pull (Upper.dagger P ▷ J) O) where
  constant j s := (Family.holds_pull_whiskerRight ..).mpr (by
    rw [Category.assoc, Category.assoc, Upper.constant_dagger]
    exact h.constant j s)
  top j := (Family.holds_pull_whiskerRight ..).mpr (by
    rw [Category.assoc, Upper.top_dagger]
    exact h.top j)
  meet j _ _ hU hV := (Family.holds_pull_whiskerRight ..).mpr (by
    rw [Upper.meet_dagger]
    exact h.meet j ((Family.holds_pull_whiskerRight ..).mp hU)
      ((Family.holds_pull_whiskerRight ..).mp hV))
  union j S hS ho := (Family.holds_pull_whiskerRight ..).mpr (by
    rw [Upper.union_dagger]
    refine h.union j _ (fun T' e U hU => ?_) (ho.image _)
    obtain ⟨W, d, hd, a, ha, hSa⟩ := (Family.holds_image ..).mp hU
    have ha' := (Family.holds_pull_whiskerRight ..).mp (hS _ a hSa)
    rw [ha] at ha'
    exact Family.reflect d (by simpa only [Category.assoc] using ha'))

/-! ## Effective points of `FΣ P` (Definition 10.2) -/

/-- `u†(I) = χ_I(u)`. -/
theorem value_dagger_toUpper {P : OmegaCat ρ} (u : Γ ⟶ (SemidecidableUpper.obj σ P).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    Points.value (Ideal.obj P) I ((u ≫ SemidecidableUpper.toUpper σ P) ≫ Upper.dagger P) =
      ρ.homEquiv (lift u I ≫ SemidecidableUpper.pairing σ P) :=
  eq_of_holds fun _ k => by
    rw [factors_value, ← Category.assoc k, Upper.mem_dagger, ← Truth.holds_comp,
      SemidecidableUpper.comp_lift_pairing, SemidecidableUpper.holds_pairing]
    simp only [← Category.assoc, SemidecidableUpper.mem_toUpper]

/-- **Theorem 18.1:** the effective-point pullback for `FΣ P` is exactly Definition 10.2. -/
theorem points_semanticFree (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    Points.points σ (Ideal.obj P)
      (Upper.daggerObs P (generated σ P (SemidecidableUpper.uppers σ P))) =
      Admitted.locus σ P :=
  eq_of_holds fun T I => by
    rw [factors_points_iff, Admitted.factors_iff]
    constructor
    · intro h T' e u
      have hW : (Upper.daggerObs P (generated σ P (SemidecidableUpper.uppers σ P))).Factors
          ((u ≫ SemidecidableUpper.toUpper σ P) ≫ Upper.dagger P) :=
        Upper.dagger_mem_daggerObs (Subobject.factors_of_le _ (le_generated _)
          ((SemidecidableUpper.factors_uppers _).mpr ⟨u, rfl⟩))
      have h' := h e _ hW
      rwa [value_dagger_toUpper, SemidecidableUpper.admissible_homEquiv_iff] at h'
    · intro h T' e W hW
      obtain ⟨U, hU, rfl⟩ := (Upper.factors_daggerObs _).mp hW
      have hO := (sigmaLocus_isObservation hD (e ≫ I)).dagger
      have hU' : Family.Holds
          (closure σ P (Family.changeParam (globalFamily (SemidecidableUpper.uppers σ P))
            (toUnit T')))
          U (𝟙 T') := by
        rw [← closure_substitute, Family.holds_changeParam, ← globalFamily_generated,
          holds_globalFamily]
        exact hU
      have hc := closure_le hO (fun _ V j hV => by
        rw [Family.holds_changeParam, holds_globalFamily] at hV
        obtain ⟨v, rfl⟩ := (SemidecidableUpper.factors_uppers V).mp hV
        rw [Family.holds_pull_whiskerRight, holds_sigmaLocus, value_dagger_toUpper,
          SemidecidableUpper.admissible_homEquiv_iff]
        simpa only [Category.assoc] using h (j ≫ e) v) hU'
      rw [Family.holds_pull_whiskerRight, holds_sigmaLocus, Category.id_comp] at hc
      exact hc

/-! ## `PtΣ FΣ ≅ JΣ` -/

/-- An equality of subobjects induces an isomorphism of the induced Ω-categories. -/
def OmegaCat.inducedIso (Q : OmegaCat ρ) {S₁ S₂ : Subobject Q.carrier} (h : S₁ = S₂) :
    Q.induced S₁.arrow ≅ Q.induced S₂.arrow := by
  subst h
  exact Iso.refl _

omit [MonoidalClosed C] in
@[reassoc (attr := simp)] theorem OmegaCat.inducedIso_hom_arrow (Q : OmegaCat ρ)
    {S₁ S₂ : Subobject Q.carrier} (h : S₁ = S₂) :
    (Q.inducedIso h).hom.arrow ≫ S₂.arrow = S₁.arrow := by
  subst h
  exact Category.id_comp _

/-- `PtΣ` on maps of observed preorders commutes with the inclusions of points. -/
@[reassoc (attr := simp)] theorem ptFunctor_map_ptIncl {X Y : ObservedPreorder ρ σ} (g : X ⟶ Y) :
    ptFunctor.map g ≫ ptIncl Y = ptIncl X ≫ g.map :=
  OmegaFunctor.ext (pointsFunctor_map_arrow g)

/-- **Theorem 18.1:** `PtΣ FΣ P ≅ JΣ P`, over `Idl P`. -/
def pointFreeIso (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (effectivePoints ρ σ).obj ((semanticFree ρ σ).obj P) ≅ (Admitted.submonad ρ σ).obj P :=
  (Ideal.obj P).inducedIso (points_semanticFree hD P)

@[reassoc (attr := simp)] theorem pointFreeIso_hom_incl (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (pointFreeIso hD P).hom ≫ (Admitted.submonad ρ σ).incl P =
      ptIncl ((semanticFree ρ σ).obj P).A :=
  OmegaFunctor.ext ((Ideal.obj P).inducedIso_hom_arrow (points_semanticFree hD P))

@[reassoc (attr := simp)] theorem pointFreeIso_inv_ptIncl (hD : IsDominance ρ σ)
    (P : OmegaCat ρ) :
    (pointFreeIso hD P).inv ≫ ptIncl ((semanticFree ρ σ).obj P).A =
      (Admitted.submonad ρ σ).incl P :=
  (Iso.inv_comp_eq _).mpr (pointFreeIso_hom_incl hD P).symm

/-! ## Unit and counit of `FΣ ⊣ PtΣ` -/

/-- The unit is `η(p) = ↓p`. -/
theorem unit_ptIncl (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (effectivePointAdj hD).unit.app P ≫ ptIncl ((semanticFree ρ σ).obj P).A =
      Ideal.yoneda P := by
  have h1 : (canonicalAdj hD).unit.app P = pointsLift hD (𝟙 (canonical P)) := by
    rw [← Adjunction.homEquiv_id, canonicalAdj_homEquiv]
    rfl
  apply OmegaFunctor.ext
  rw [effectivePointAdj, Adjunction.comp_unit_app, h1, Monad.adj_unit]
  change ((pointsLift hD (𝟙 (canonical P))).arrow ≫
    pointsFunctor.map (ObservedPreorder.completionMonad.η.app (canonical P))) ≫
      (ObservedPreorder.completionMonad.obj (canonical (σ := σ) P)).points.arrow =
    (Ideal.yoneda P).arrow
  rw [Category.assoc, pointsFunctor_map_arrow, pointsLift_arrow_assoc]
  exact Category.id_comp _

/-- The counit sends an ideal of effective points to its supremum in `D`. -/
theorem counit_map (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ) :
    ((effectivePointAdj hD).counit.app D).f.map =
      Ideal.completionFunctor.map (ptIncl D.A) ≫ D.a.map := by
  have h1 : (canonicalAdj hD).counit.app (ObservedPreorder.completionMonad.forget.obj D) =
      pointsExt (𝟙 _) := by
    rw [← Adjunction.homEquiv_symm_id, canonicalAdj_homEquiv]
    rfl
  rw [effectivePointAdj, Adjunction.comp_counit_app, h1, Monad.adj_counit]
  change Ideal.completionFunctor.map (𝟙 _ ≫ ptIncl D.A) ≫ D.a.map = _
  rw [Category.id_comp]

/-! ## The induced monad is `JΣ` -/

/-- `PtΣ FΣ ≅ JΣ`, naturally. -/
def pointFreeNatIso (hD : IsDominance ρ σ) :
    semanticFree ρ σ ⋙ effectivePoints ρ σ ≅ (Admitted.monad ρ σ).toFunctor :=
  NatIso.ofComponents (pointFreeIso hD) fun {P Q} f => by
    apply (Admitted.submonad ρ σ).hom_ext
    change (ptFunctor.map (ObservedPreorder.completionMonad.map (canonicalFunctor.map f)) ≫
        (pointFreeIso hD Q).hom) ≫ (Admitted.submonad ρ σ).incl Q =
      ((pointFreeIso hD P).hom ≫ (Admitted.submonad ρ σ).map f) ≫ (Admitted.submonad ρ σ).incl Q
    rw [Category.assoc, pointFreeIso_hom_incl, Category.assoc, IdealSubmonad.map_incl,
      ← Category.assoc, pointFreeIso_hom_incl]
    exact ptFunctor_map_ptIncl _

/-- **Theorem 18.1:** the monad induced by `FΣ ⊣ PtΣ` is `JΣ`. -/
def pointMonadIso (hD : IsDominance ρ σ) : (effectivePointAdj hD).toMonad ≅ Admitted.monad ρ σ :=
  MonadIso.mk (pointFreeNatIso hD)
    (fun P => by
      apply (Admitted.submonad ρ σ).hom_ext
      change ((effectivePointAdj hD).unit.app P ≫ (pointFreeIso hD P).hom) ≫
          (Admitted.submonad ρ σ).incl P = (Admitted.submonad ρ σ).unit P ≫ _
      rw [Category.assoc, pointFreeIso_hom_incl, unit_ptIncl, IdealSubmonad.unit_incl])
    (fun P => by
      apply (Admitted.submonad ρ σ).hom_ext
      change (ptFunctor.map ((effectivePointAdj hD).counit.app ((semanticFree ρ σ).obj P)).f ≫
          (pointFreeIso hD P).hom) ≫ (Admitted.submonad ρ σ).incl P =
        ((ptFunctor.map (ObservedPreorder.completionMonad.map
            (canonicalFunctor.map (pointFreeIso hD P).hom)) ≫
          (pointFreeIso hD ((Admitted.monad ρ σ).obj P)).hom) ≫
          (Admitted.submonad ρ σ).mult P) ≫ (Admitted.submonad ρ σ).incl P
      -- The two composites mix `ptFunctor.obj` with `ptCat`, which agree only up to unfolding,
      -- so the steps are glued as terms rather than by `rw`.
      rw [Category.assoc, pointFreeIso_hom_incl]
      let X := ((semanticFree ρ σ).obj ((effectivePoints ρ σ).obj ((semanticFree ρ σ).obj P))).A
      let m := ObservedPreorder.completionMonad.map
        ((canonicalFunctor (σ := σ)).map (pointFreeIso hD P).hom)
      refine (ptFunctor_map_ptIncl _).trans ?_
      refine (congrArg (ptIncl X ≫ ·) (counit_map hD _)).trans ?_
      refine (congrArg (fun t => ptIncl X ≫ Ideal.completionFunctor.map t ≫ Ideal.flatten P)
        (pointFreeIso_hom_incl hD P).symm).trans ?_
      refine (congrArg (ptIncl X ≫ ·) (CategoryTheory.Functor.map_comp_assoc _ _ _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((ptFunctor_map_ptIncl_assoc m _).symm.trans ?_)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ptFunctor.map m ≫ ·) (pointFreeIso_hom_incl_assoc hD _ _).symm).trans ?_
      refine (congrArg (fun t => ptFunctor.map m ≫ (pointFreeIso hD _).hom ≫ t)
        ((Admitted.submonad ρ σ).mult_incl P).symm).trans ?_
      exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)

/-! ## The comparison functor `K` -/

/-- **Theorem 18.1:** the canonical comparison functor `K : EDcpoΣ → Alg(JΣ)`. -/
def pointComparison (hD : IsDominance ρ σ) :
    EffectiveDcpo ρ σ ⥤ (Admitted.monad ρ σ).Algebra :=
  Monad.comparison (effectivePointAdj hD) ⋙
    (Monad.algebraEquivOfIsoMonads (pointMonadIso hD)).functor

@[simp] theorem pointComparison_obj_A (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ) :
    ((pointComparison hD).obj D).A = (effectivePoints ρ σ).obj D := rfl

@[simp] theorem pointComparison_map_f (hD : IsDominance ρ σ) {D E : EffectiveDcpo ρ σ}
    (f : D ⟶ E) : ((pointComparison hD).map f).f = (effectivePoints ρ σ).map f := rfl

/-- `K` equips `PtΣ D` with the supremum of its admitted ideals, calculated in `D`. -/
theorem pointComparison_a (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ) :
    ((pointComparison hD).obj D).a ≫ ptIncl D.A =
      (Admitted.submonad ρ σ).incl _ ≫ Ideal.completionFunctor.map (ptIncl D.A) ≫ D.a.map := by
  change ((pointFreeIso hD _).inv ≫ ptFunctor.map ((effectivePointAdj hD).counit.app D).f) ≫
    ptIncl D.A = _
  let X := ((semanticFree ρ σ).obj ((effectivePoints ρ σ).obj D)).A
  calc _ = (pointFreeIso hD _).inv ≫ ptFunctor.map ((effectivePointAdj hD).counit.app D).f ≫
          ptIncl D.A := Category.assoc _ _ _
    _ = (pointFreeIso hD _).inv ≫ ptIncl X ≫ ((effectivePointAdj hD).counit.app D).f.map :=
        congrArg (_ ≫ ·) (ptFunctor_map_ptIncl _)
    _ = (pointFreeIso hD _).inv ≫ ptIncl X ≫ Ideal.completionFunctor.map (ptIncl D.A) ≫
          D.a.map :=
        congrArg (fun t => (pointFreeIso hD _).inv ≫ ptIncl X ≫ t) (counit_map hD D)
    _ = _ := (Category.assoc _ _ _).symm.trans (pointFreeIso_inv_ptIncl_assoc hD _ _)

end EffectiveDomainTheory
