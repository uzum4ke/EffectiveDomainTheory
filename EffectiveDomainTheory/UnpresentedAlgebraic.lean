import EffectiveDomainTheory.RoundedMaps
import EffectiveDomainTheory.ObservedAlgebraic
import EffectiveDomainTheory.ObservationInformation
import EffectiveDomainTheory.SierpinskiDomain

/-!
# Algebraic objects without the algebraic presentation (§4.10, after Theorem 4.46)

This file works in the model in sets, which the standalone manuscript, *Synthetic Computability via
Effective Domain Theory*, does not use. It is an extension (see the Extensions section of
`docs/standalone-index.md`), and its numbers refer to the earlier manuscript *Synthetic Algorithmic
Information and Randomness*. The standalone makes the same remark after Proposition 20.2, and
Example 19.4 witnesses it in `Eff`.

After Theorem 4.46 the manuscript specializes to `r = y_B`. Searchability then means that `B`
is overt with `Σ`-classified order, the completion is `Idl(B)`, effective points are the
semidecidable ideals, and the effective observations are the semidecidable upper traces
(`ApproximationPresentation.algebraic` and the results after it). It adds:

> General effective algebraic objects, as described by Theorem 4.20, need not come with this
> particular kind of presentation.

Like Remark 4.47, this says that something need not hold, so it is witnessed by an example.

* When every predicate is admissible (`σ = ⊤`), the observations of a rounded completion are
  all its Scott opens (`ApproximationPresentation.factors_obs_of_top`). An isomorphism of
  effective dcpos transports this, because inverse image along a dcpo map preserves Scott
  openness (`ApproximationPresentation.factors_obs_of_iso`).
* The chain of truth values is `Idl(2)`, so it is algebraic (`Two.truthFreeIso`,
  `Truth.isAlgebraic`).
* In Set, take the chain `Ω` observed only by the least observation structure `clΣ(∅)`
  (Example 4.22, `SetModel.chainConstant`). It is an algebraic effective dcpo, and by Theorem
  4.20 it is isomorphic to a free `T̂`-algebra. Its Scott open `{p | p}` is not an
  observation. So it is not isomorphic to the completion of any approximation presentation,
  and in particular not to that of any searchable `r = y_B`
  (`SetModel.algebraic_not_presented`).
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

/-! ## Observations of a rounded completion when every predicate is admissible -/

namespace ApproximationPresentation

variable (R : ApproximationPresentation ρ)

/-- When every predicate is admissible (`σ = ⊤`), every Scott open of `D_r` is an
observation: the trace condition of Definition 4.38 is then automatic. -/
theorem factors_obs_of_top (hσ : σ = ⊤) {U : Γ ⟶ (Upper.obj R.rounded).carrier}
    (hU : Upper.IsScott R.completion U) : (R.obs σ).Factors U := by
  subst hσ
  exact (R.factors_obs_iff U).mpr
    ⟨hU, (Positive.factors_uppers_iff _).mpr fun _ _ _ => admissible_all _ _⟩

/-- When every predicate is admissible, an effective dcpo isomorphic to `(D_r, O_r)` is
observed by all its Scott opens. Inverse image along the inverse isomorphism carries a Scott
open `U` of `X` to a Scott open of `D_r`, hence to an observation. Inverse image along the
isomorphism carries that observation back to `U`. -/
theorem factors_obs_of_iso (hD : IsDominance ρ σ) (hσ : σ = ⊤) {X : EffectiveDcpo ρ σ}
    (φ : X ≅ R.effective hD) {U : Γ ⟶ (Upper.obj X.A.carrier).carrier}
    (hU : Upper.IsScott (EffectiveDcpo.dcpo X) U) : X.A.obs.Factors U := by
  have hV : (R.obs σ).Factors (U ≫ Upper.comap φ.inv.f.map) :=
    R.factors_obs_of_top hσ (Upper.IsScott.invImage (EffectiveDcpo.dcpoMap φ.inv) hU)
  have h := φ.hom.f.preserves _ hV
  have e : φ.hom.f.map ≫ φ.inv.f.map = 𝟙 _ := congrArg (fun k => k.f.map) φ.hom_inv_id
  rwa [Category.assoc, ← Upper.comap_comp, e, Upper.comap_id, Category.comp_id] at h

end ApproximationPresentation

/-! ## The chain of truth values is algebraic -/

namespace Two

variable (ρ) in
/-- `Idl(2) ≅ Ω` as dcpos: the chain of truth values is the free dcpo on `2`. An
isomorphism of Ω-categories is a left adjoint, so it preserves ideal suprema. -/
def truthFreeIso : Ideal.completionMonad.free.obj (obj ρ) ≅ Truth.dcpo ρ :=
  Monad.Algebra.isoMk (idealIso ρ)
    (Ideal.leftAdjoint_preservesSup (D := Ideal.completionMonad.free.obj (obj ρ))
      (E := Truth.dcpo ρ) (OmegaFunctor.isAdjoint_of_iso (idealIso ρ)))

end Two

variable (ρ) in
/-- The chain of truth values is algebraic (Theorem 4.20: it is the free dcpo `Idl(2)`). -/
theorem Truth.isAlgebraic : Ideal.IsAlgebraic (Truth.dcpo ρ) :=
  Ideal.IsAlgebraic.of_iso (Two.truthFreeIso ρ) (Ideal.isAlgebraic_free (Two.obj ρ))

/-! ## The witness in Set -/

namespace SetModel

open ApproximationPresentation

/-- The chain observed only by the constants is an algebraic effective dcpo. -/
theorem chainConstant_isAlgebraic : Ideal.IsAlgebraic (EffectiveDcpo.dcpo chainConstant.{u}) :=
  Truth.isAlgebraic truthRepresentation

/-- By Theorem 4.20, the chain observed only by the constants is a free `T̂`-algebra. -/
theorem chainConstant_free :
    ∃ X : ObservedPreorder truthRepresentation.{u} sigma.{u},
      Nonempty (ObservedPreorder.completionMonad.free.obj X ≅ chainConstant.{u}) :=
  (EffectiveDcpo.isAlgebraic_iff_free _).mp chainConstant_isAlgebraic

/-- The chain observed only by the constants is not the completion of any approximation
presentation: its Scott open `{p | p}` would be an observation. -/
theorem chainConstant_not_presented (R : ApproximationPresentation truthRepresentation.{u}) :
    IsEmpty (chainConstant.{u} ≅ R.effective dominance) :=
  ⟨fun φ => holdsPredicate_not_least (σ := sigma) _ not_holds_bot
    (R.factors_obs_of_iso dominance sigma_eq_top φ Truth.isScott_holdsPredicate)⟩

/-- **After Theorem 4.46.** General effective algebraic objects, as described by Theorem 4.20,
need not come with the algebraic presentation `r = y_B`. The chain `Ω` observed only by
`clΣ(∅)` is algebraic and isomorphic to a free `T̂`-algebra. It is not isomorphic to the
completion of any searchable `r = y_B`. -/
theorem algebraic_not_presented :
    ∃ X : EffectiveDcpo truthRepresentation.{u} sigma.{u},
      Ideal.IsAlgebraic (EffectiveDcpo.dcpo X) ∧
      (∃ P : ObservedPreorder truthRepresentation.{u} sigma.{u},
        Nonempty (ObservedPreorder.completionMonad.free.obj P ≅ X)) ∧
      ∀ B : OmegaCat truthRepresentation.{u}, (algebraic truthRepresentation B).IsSearchable sigma →
        IsEmpty (X ≅ (algebraic truthRepresentation B).effective dominance) :=
  ⟨chainConstant, chainConstant_isAlgebraic, chainConstant_free,
    fun B _ => chainConstant_not_presented (algebraic truthRepresentation B)⟩

end SetModel

end EffectiveDomainTheory
