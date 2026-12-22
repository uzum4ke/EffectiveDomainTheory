import EffectiveDomainTheory.SearchableSquareCompat
import EffectiveDomainTheory.SearchableBases

/-!
# Canonical algebraic recognition and change of presentation (Corollary 29.2, Proposition 29.3)

*Corollary 29.2.* Fix a class `M` of basis carriers closed under isomorphism (in `RT(B, A)`,
modesty). An algebraic computational domain `A` (with its left adjoint `t ⊣ a`) has an overt,
positively ordered algebraic basis in `M` exactly when its canonical compact part `K(A)` is
overt, positively ordered and in `M` (`Admitted.hasPositiveBasisIn_iff`). The proof combines
Propositions 12.3 and 21.1: the compact part of `JΣ B` is `B`. The canonical presentation is
`JΣ K(A) ≅ A`. As a searchable presentation it is the algebraic presentation `(K(A), y)`
(`SearchablePresentation.algebraic`). Its Kleisli splitting is `JΣ K(A)`, since `y♯ = id`
(`algebraicSplittingIso`). So `A` lies in `A_Σ,sp` through its canonical presentation
(`canonicalSplittingIso`, `mem_splitOf_of_hasPositiveBasisIn`). These constructions are
invariant under isomorphism, and they do not depend on a choice of generators.

*Proposition 29.3.* Inverse rounded maps `P ≅ Q` induce inverse semantic maps `D_P ≅ D_Q`
(`semanticIsoOfIso`), inverse computational maps `A_P ≅ A_Q` (`splittingIsoOfIso`), and
inverse positive-observation maps `Γ_Q ≅ Γ_P` (`traceIsoOfIso`). They agree under the comparison
of the square (`splittingIsoOfIso_comm`). The clause on fibres of the presentation fibration
is in `EffectiveDomainTheory.RelativeCoding` (`presentationFibres`, `changeFibres`).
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

/-! ## Corollary 29.2 -/

namespace Admitted

variable (M : ObjectProperty C)

/-- `A` admits an overt, positively ordered algebraic basis whose carrier is in `M`. -/
def HasPositiveBasisIn (X : (doctrine ρ σ).Algebra) : Prop :=
  ∃ B : OmegaCat ρ, B.IsSeparated ∧ IsPositiveBasis σ B ∧ M B.carrier ∧
    Nonempty ((doctrine ρ σ).monad.free.obj B ≅ X)

variable {M} {X : (doctrine ρ σ).Algebra} {t : X.A ⟶ (doctrine ρ σ).obj X.A}

/-- **Corollary 29.2**: an algebraic computational domain has an overt, positively ordered
algebraic basis in `M` exactly when its canonical compact part has these properties
(Propositions 12.3 and 21.1). -/
theorem hasPositiveBasisIn_iff (hM : ∀ {Y Z : C}, (Y ≅ Z) → M Y → M Z)
    (h : OmegaFunctor.IsAdjoint t X.a) :
    HasPositiveBasisIn M X ↔ (doctrine ρ σ).IsAlgebraic X ∧
      IsPositiveBasis σ ((doctrine ρ σ).compacts X t) ∧
        M ((doctrine ρ σ).compacts X t).carrier := by
  constructor
  · rintro ⟨B, sep, hB, hMB, ⟨φ⟩⟩
    let θ := (doctrine ρ σ).freeCompactsIso sep ≪≫
      (doctrine ρ σ).compactIso ((doctrine ρ σ).free_adjoint B) h φ
    exact ⟨⟨B, sep, ⟨φ⟩⟩, hB.of_iso θ, hM (asIso θ.hom.arrow) hMB⟩
  · rintro ⟨ha, hK, hMK⟩
    obtain ⟨B, sep, hB, ⟨φ⟩⟩ := (hasPositiveBasis_iff h).mpr ⟨ha, hK⟩
    have hφ := canonicalPresentation h ⟨B, sep, hB, ⟨φ⟩⟩
    exact ⟨_, (doctrine ρ σ).compacts_separated X t, hK, hMK, ⟨hφ⟩⟩

theorem HasPositiveBasisIn.hasPositiveBasis (hX : HasPositiveBasisIn M X) : HasPositiveBasis X :=
  let ⟨B, sep, hB, _, hφ⟩ := hX
  ⟨B, sep, hB, hφ⟩

end Admitted

namespace SearchablePresentation

open ApproximationPresentation

variable (hD : IsDominance ρ σ)

/-- The algebraic presentation `(B, y_B)` of an overt, positively ordered basis, as a searchable
presentation. -/
abbrev algebraic (B : OmegaCat ρ) (hB : IsPositiveBasis σ B) : SearchablePresentation hD :=
  ⟨ApproximationPresentation.algebraic ρ B,
    (algebraic_isSearchable_iff B).mpr ⟨hB.overt, hB.classified⟩⟩

/-- For `r = y_B` the Kleisli idempotent is the identity: `y♯ = id`. -/
theorem extendJ_algebraic (B : OmegaCat ρ)
    (hB : (ApproximationPresentation.algebraic ρ B).IsSearchable σ) :
    extendJ hD hB = 𝟙 _ := by
  apply Monad.Algebra.Hom.ext
  rw [Monad.Algebra.id_f]
  apply (Admitted.doctrine ρ σ).hom_ext
  change (Admitted.doctrine ρ σ).extend (rJ hD hB) ≫ (Admitted.doctrine ρ σ).incl _ = 𝟙 _ ≫ _
  rw [extend_rJ_incl, algebraic_ext, Category.comp_id, Category.id_comp]

/-- The Kleisli splitting of `(B, y_B)` is the free algebra `JΣ B`. -/
def algebraicSplittingIso (B : OmegaCat ρ) (hB : IsPositiveBasis σ B) :
    (kleisliSplitting hD).obj (algebraic hD B hB) ≅ (Admitted.monad ρ σ).free.obj B where
  hom := (fixedSplitting hD (algebraic hD B hB).searchable).inclusion
  inv := (fixedSplitting hD (algebraic hD B hB).searchable).project
  hom_inv_id := (fixedSplitting hD (algebraic hD B hB).searchable).split
  inv_hom_id := ((fixedSplitting hD (algebraic hD B hB).searchable).idempotent).trans
    (extendJ_algebraic hD B _)

variable {M : ObjectProperty C} {X : (Admitted.doctrine ρ σ).Algebra}
  {t : X.A ⟶ (Admitted.doctrine ρ σ).obj X.A}

/-- **Corollary 29.2**: the canonical searchable presentation `(K(A), y)` of an algebraic
computational domain with a positive basis in `M`. -/
abbrev canonical (h : OmegaFunctor.IsAdjoint t X.a) (hX : Admitted.HasPositiveBasisIn M X) :
    SearchablePresentation hD :=
  algebraic hD ((Admitted.doctrine ρ σ).compacts X t)
    ((Admitted.hasPositiveBasis_iff h).mp hX.hasPositiveBasis).2

/-- **Corollary 29.2**: the canonical presentation is `JΣ K(A) ≅ A`. Its Kleisli splitting
recovers `A`. -/
def canonicalSplittingIso (h : OmegaFunctor.IsAdjoint t X.a)
    (hX : Admitted.HasPositiveBasisIn M X) :
    (kleisliSplitting hD).obj (canonical hD h hX) ≅ X :=
  algebraicSplittingIso hD _ _ ≪≫ Admitted.canonicalPresentation h hX.hasPositiveBasis

/-- **Corollary 29.2**: an algebraic computational domain with a positive basis in `M` lies in
`A_Σ,sp` for `M`, through its canonical presentation. -/
theorem mem_splitOf_of_hasPositiveBasisIn (hM : ∀ {Y Z : C}, (Y ≅ Z) → M Y → M Z)
    (h : OmegaFunctor.IsAdjoint t X.a) (hX : Admitted.HasPositiveBasisIn M X) :
    ∃ P : SearchablePresentation hD, M P.pres.B.carrier ∧
      Nonempty ((kleisliSplitting hD).obj P ≅ X) :=
  ⟨canonical hD h hX, ((Admitted.hasPositiveBasisIn_iff hM h).mp hX).2.2,
    ⟨canonicalSplittingIso hD h hX⟩⟩

/-! ## Proposition 29.3 -/

section Change

variable {P Q : SearchablePresentation hD}

/-- **Proposition 29.3**: inverse rounded maps induce inverse semantic maps. -/
def semanticIsoOfIso (e : P ≅ Q) : (toEffective hD).obj P ≅ (toEffective hD).obj Q :=
  (toEffective hD).mapIso e

/-- **Proposition 29.3**: inverse rounded maps induce inverse computational maps. -/
def splittingIsoOfIso (e : P ≅ Q) : (kleisliSplitting hD).obj P ≅ (kleisliSplitting hD).obj Q :=
  (kleisliSplitting hD).mapIso e

/-- **Proposition 29.3**: inverse rounded maps induce inverse positive-observation maps, by
inverse image. -/
def traceIsoOfIso (e : P ≅ Q) : (Q.pres.traceLocus σ : C) ≅ (P.pres.traceLocus σ : C) where
  hom := traceHom hD e.hom
  inv := traceHom hD e.inv
  hom_inv_id := by rw [← traceHom_comp, e.inv_hom_id, traceHom_id]
  inv_hom_id := by rw [← traceHom_comp, e.hom_inv_id, traceHom_id]

/-- The computational change of presentation is `PtΣ` of the semantic one, under the
comparison `A_r ≅ PtΣ D_r`. -/
theorem splittingIsoOfIso_comm (e : P ≅ Q) :
    (splittingIsoOfIso hD e).hom ≫ (splittingComparison hD).hom.app Q =
      (splittingComparison hD).hom.app P ≫ (pointComparison hD).map (semanticIsoOfIso hD e).hom :=
  (splittingComparison hD).hom.naturality e.hom

end Change

end SearchablePresentation

end EffectiveDomainTheory
