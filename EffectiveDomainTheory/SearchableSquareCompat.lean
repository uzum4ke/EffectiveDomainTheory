import EffectiveDomainTheory.SearchableSquareProducts
import EffectiveDomainTheory.LiftedAlgebras

/-!
# Positive observations and domain lifting in the adequacy square (Theorem 29.1)

*Positive observations.* The observations of `D_r` are the `Σ`-valued rounded traces `Γ_r`
(Proposition 19.5, Definition 19.6: `obsTraceIso`). The square identifies them on arrows and on
points.

* On arrows: a positive rounded matrix `m` acts on observations by the inverse image of `D_m`
  (`traceHom`). This is a trace homomorphism whose matrix `m(b, c) = h(δ_c)(b)` is `m` itself
  (`matrix_traceHom`). Arrows of `Ap_Σ` are in bijection with trace homomorphisms `Γ_s → Γ_r`
  (`observationEquiv`, Corollary 21.3 composed with Theorem 20.1). The correspondence is
  contravariantly functorial (`traceHom_id`, `traceHom_comp`).
* On points: the Kleisli splitting `A_r` is `Spec_Σ(Γ_r)` (`splittingSpecIso`). This is the
  comparison `A_r ≅ PtΣ D_r` followed by Theorem 21.2. Reading a `Σ`-character through
  `i : Σ ↪ Ω` gives the ideal of `D_r` with the same pairings (`splittingSpecIso_comm`). So
  evaluation of computational points on observations is the pairing of Theorem 21.2.

*Domain lifting.* When `⊥ ∈ Σ` and `2` is overt, `1 + B` is searchable (`onePlus`, Theorem 22.2).
Its completion is the observed lift `(D_r)⊥` (`onePlusEffectiveIso`). Its Kleisli splitting is
the lifted algebra `L̃Σ A_r` of Corollary 23.2 (`onePlusSplittingIso`). The latter is the
transport of the former through the square and through the partiality comparison
`K(D⊥) ≅ L̃Σ(K D)`. Under these identifications the unit of domain lifting is the unit of
`L̃Σ` (`onePlusSplittingIso_eta`). The multiplication is carried likewise by
`Partial.comparisonIso_mult`.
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

namespace SearchablePresentation

open ApproximationPresentation ObservationAlgebra

variable (hD : IsDominance ρ σ)

/-! ## Positive observations -/

section Observations

variable {P Q R : SearchablePresentation hD}

/-- The action of a positive rounded matrix on positive observations: inverse image along
`D_m`, read on rounded traces, `Γ_s → Γ_r`. -/
def traceHom (m : P ⟶ Q) : (Q.pres.traceLocus σ : C) ⟶ (P.pres.traceLocus σ : C) :=
  inverseImage hD ((toEffective hD).map m)

theorem isHom_traceHom (m : P ⟶ Q) :
    IsHom (traceLocus_isObservation hD) (traceLocus_isObservation hD) (traceHom hD m) :=
  isHom_inverseImage hD _ _ _

/-- The matrix of the observation map of `m` is `m`: `m(b, c) = m*(δ_c)(b)`. -/
theorem matrix_traceHom (m : P ⟶ Q) :
    matrix hD P.searchable (traceLocus_isObservation hD) Q.searchable (isHom_traceHom hD m) =
      m.val := by
  have h := positiveDuality_matrix hD P.searchable (traceLocus_isObservation hD) Q.searchable
    (traceLocus_isObservation hD) ((toEffective hD).map m)
  rw [show P.pres.effectiveEquiv Q.pres hD P.searchable Q.searchable ((toEffective hD).map m) = m
    from toEffectiveFullyFaithful.preimage_map m] at h
  exact h

/-- **Theorem 29.1**, positive observations on arrows: positive rounded matrices `P → Q` are in
bijection with the homomorphisms of positive traces `Γ_s → Γ_r` (Theorem 20.1 and
Corollary 21.3). -/
def observationEquiv :
    (P ⟶ Q) ≃ {h : (Q.pres.traceLocus σ : C) ⟶ (P.pres.traceLocus σ : C) //
      IsHom (traceLocus_isObservation hD) (traceLocus_isObservation hD) h} :=
  (toEffectiveFullyFaithful (hD := hD)).homEquiv.trans
    (positiveDuality hD P.searchable (traceLocus_isObservation hD) Q.searchable
      (traceLocus_isObservation hD))

@[simp] theorem observationEquiv_apply (m : P ⟶ Q) :
    (observationEquiv hD m).val = traceHom hD m := rfl

theorem traceHom_id (P : SearchablePresentation hD) : traceHom hD (𝟙 P) = 𝟙 _ := by
  rw [traceHom, CategoryTheory.Functor.map_id]
  exact inverseImage_id hD

theorem traceHom_comp (m : P ⟶ Q) (n : Q ⟶ R) :
    traceHom hD (m ≫ n) = traceHom hD n ≫ traceHom hD m := by
  rw [traceHom, CategoryTheory.Functor.map_comp]
  exact inverseImage_comp hD _ _

variable (P)

/-- **Theorem 29.1**, positive observations on points: the Kleisli splitting `A_r` is
`Spec_Σ(Γ_r)`, through `A_r ≅ PtΣ D_r` (Lemma 19.10) and Theorem 21.2. -/
def splittingSpecIso :
    ((kleisliSplitting hD).obj P).A ≅ sigmaSpec (traceLocus_isObservation (R := P.pres) hD) :=
  (Monad.forget _).mapIso ((splittingComparison hD).app P) ≪≫
    (sigmaSpecIso hD P.searchable (traceLocus_isObservation hD)).symm

/-- Evaluation of a computational point on observations is the pairing of Theorem 21.2: its
`Σ`-character, read in `Ω`, is the character of the corresponding ideal of `D_r`. -/
theorem splittingSpecIso_comm :
    (splittingSpecIso hD P).inv ≫ ((splittingComparison hD).hom.app P).f ≫
        ObservedPreorder.ptIncl (P.pres.effective hD).A =
      postcompose (traceLocus_isObservation hD) ≫
        (specIso hD P.searchable (traceLocus_isObservation hD)).hom := by
  rw [← sigmaSpecIso_comm]
  simp only [splittingSpecIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Category.assoc]
  have h : (Monad.forget _).map ((splittingComparison hD).app P).inv ≫
      ((splittingComparison hD).hom.app P).f = 𝟙 _ := by
    rw [Monad.forget_map, ← Monad.Algebra.comp_f, Iso.app_inv, Iso.inv_hom_id_app]
    rfl
  rw [reassoc_of% h]

end Observations

/-! ## Domain lifting -/

section Lifting

variable (hbot : σ.Factors (Truth.bot ρ)) (hover : Overt ρ σ (Two.obj ρ).carrier)
variable (P : SearchablePresentation hD)

/-- The searchable presentation `1 + B` with a new least basis point (Theorem 22.2). -/
abbrev onePlus : SearchablePresentation hD :=
  ⟨P.pres.onePlus, IsSearchable.onePlus hD hbot hover P.searchable⟩

/-- **Theorem 22.2**, last assertion: the completion of `1 + B` is the observed lift `(D_r)⊥`. -/
def onePlusEffectiveIso :
    (toEffective hD).obj (onePlus hD hbot hover P) ≅
      EffectiveDcpo.ofObservedDcpo.obj (Partial.observed (P.pres.observed hD)) :=
  EffectiveDcpo.ofObservedDcpo.mapIso (P.pres.observedIso hD hbot hover P.searchable)

variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- **Theorem 29.1**, domain lifting: the Kleisli splitting of `1 + B` is the lifted algebra
`L̃Σ A_r` of Corollary 23.2. The isomorphism is the semantic one of Theorem 22.2 carried
through the square and the partiality comparison `K(D⊥) ≅ L̃Σ(K D)`. -/
def onePlusSplittingIso :
    (kleisliSplitting hD).obj (onePlus hD hbot hover P) ≅
      (Partial.algebraMonad hD L).obj ((kleisliSplitting hD).obj P) :=
  (splittingComparison hD).app _ ≪≫
    (pointComparison hD).mapIso (onePlusEffectiveIso hD hbot hover P) ≪≫
    Partial.comparisonIso hD L (P.pres.observed hD) ≪≫
      (Partial.algebraMonad hD L).mapIso ((splittingComparison hD).app P).symm

/-- Under the lifting isomorphisms the unit of domain lifting `D_r → (D_r)⊥` is the unit of
`L̃Σ` at `A_r`. -/
theorem onePlusSplittingIso_eta :
    (splittingComparison hD).hom.app P ≫
        (Partial.pointAlgebra hD).map (Partial.etaObs (P.pres.observed hD)) ≫
          (pointComparison hD).map (onePlusEffectiveIso hD hbot hover P).inv ≫
            (splittingComparison hD).inv.app (onePlus hD hbot hover P) ≫
              (onePlusSplittingIso hD hbot hover P L).hom =
      (Partial.algebraMonad hD L).η.app ((kleisliSplitting hD).obj P) := by
  have hη := Partial.comparisonIso_eta hD L (P.pres.observed hD)
  simp only [onePlusSplittingIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Category.assoc ((Partial.pointAlgebra hD).map _), hη,
    ← (Partial.algebraMonad hD L).η.naturality, ← Category.assoc]
  simp only [Functor.id_map, Iso.hom_inv_id_app, Category.id_comp]

end Lifting

end SearchablePresentation

end EffectiveDomainTheory
