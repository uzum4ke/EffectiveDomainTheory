import EffectiveDomainTheory.Realizers.EffectiveBasisSquareCompat
import EffectiveDomainTheory.DomainTheory.SemidecidableBases

/-!
# Canonical algebraic recognition and change of presentation (Corollary 29.2, Proposition 29.3)

*Corollary 29.2.* Fix a class `M` of basis carriers closed under isomorphism (in `RT(B, A)`,
modesty). An algebraic computational domain `A` (with its left adjoint `t ⊣ a`) has an overt,
semidecidably ordered algebraic basis in `M` exactly when its canonical compact part `K(A)` is
overt, semidecidably ordered and in `M` (`Admitted.hasSemidecidableBasisIn_iff`). The proof combines
Propositions 11.4 and 21.1: the compact part of `JΣ B` is `B`. The canonical presentation is
`JΣ K(A) ≅ A`. As an effective basis it is the algebraic presentation `(K(A), y)`
(`EffectiveBasis.algebraic`). Its Kleisli splitting is `JΣ K(A)`, since `y♯ = id`
(`algebraicSplittingIso`). So `A` lies in `A_Σ,sp` through its canonical presentation
(`canonicalSplittingIso`, `mem_splitOf_of_hasSemidecidableBasisIn`). These constructions are
invariant under isomorphism, and they do not depend on a choice of generators.

*Proposition 29.3.* Inverse approximable relations `P ≅ Q` induce inverse semantic maps `D_P ≅ D_Q`
(`semanticIsoOfIso`), inverse computational maps `A_P ≅ A_Q` (`splittingIsoOfIso`), and
inverse semidecidable-observation maps `Γ_Q ≅ Γ_P` (`traceIsoOfIso`). They agree under the
comparison of the square (`splittingIsoOfIso_comm`). The clause on fibres of the presentation
fibration is in `RelativeCoding` (`presentationFibres`, `changeFibres`).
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

/-- `A` admits an overt, semidecidably ordered algebraic basis whose carrier is in `M`. -/
def HasSemidecidableBasisIn (X : (submonad ρ σ).Algebra) : Prop :=
  ∃ B : OmegaCat ρ, B.IsSeparated ∧ IsSemidecidableBasis σ B ∧ M B.carrier ∧
    Nonempty ((submonad ρ σ).monad.free.obj B ≅ X)

variable {M} {X : (submonad ρ σ).Algebra} {t : X.A ⟶ (submonad ρ σ).obj X.A}

/-- **Corollary 29.2**: an algebraic computational domain has an overt, semidecidably ordered
algebraic basis in `M` exactly when its canonical compact part has these properties
(Propositions 11.4 and 21.1). -/
theorem hasSemidecidableBasisIn_iff (hM : ∀ {Y Z : C}, (Y ≅ Z) → M Y → M Z)
    (h : OmegaFunctor.IsAdjoint t X.a) :
    HasSemidecidableBasisIn M X ↔ (submonad ρ σ).IsAlgebraic X ∧
      IsSemidecidableBasis σ ((submonad ρ σ).compacts X t) ∧
        M ((submonad ρ σ).compacts X t).carrier := by
  constructor
  · rintro ⟨B, sep, hB, hMB, ⟨φ⟩⟩
    let θ := (submonad ρ σ).freeCompactsIso sep ≪≫
      (submonad ρ σ).compactIso ((submonad ρ σ).free_adjoint B) h φ
    exact ⟨⟨B, sep, ⟨φ⟩⟩, hB.of_iso θ, hM (asIso θ.hom.arrow) hMB⟩
  · rintro ⟨ha, hK, hMK⟩
    obtain ⟨B, sep, hB, ⟨φ⟩⟩ := (hasSemidecidableBasis_iff h).mpr ⟨ha, hK⟩
    have hφ := canonicalPresentation h ⟨B, sep, hB, ⟨φ⟩⟩
    exact ⟨_, (submonad ρ σ).compacts_separated X t, hK, hMK, ⟨hφ⟩⟩

theorem HasSemidecidableBasisIn.hasSemidecidableBasis (hX : HasSemidecidableBasisIn M X) :
    HasSemidecidableBasis X :=
  let ⟨B, sep, hB, _, hφ⟩ := hX
  ⟨B, sep, hB, hφ⟩

end Admitted

namespace EffectiveBasis

open AbstractBasis

variable (hD : IsDominance ρ σ)

/-- The algebraic presentation `(B, y_B)` of an overt, semidecidably ordered basis, as an effective
basis. -/
abbrev algebraic (B : OmegaCat ρ) (hB : IsSemidecidableBasis σ B) : EffectiveBasis hD :=
  ⟨AbstractBasis.algebraic ρ B,
    (algebraic_isEffective_iff B).mpr ⟨hB.overt, hB.classified⟩⟩

/-- For `r = y_B` the Kleisli idempotent is the identity: `y♯ = id`. -/
theorem extendJ_algebraic (B : OmegaCat ρ)
    (hB : (AbstractBasis.algebraic ρ B).IsEffective σ) :
    extendJ hD hB = 𝟙 _ := by
  apply Monad.Algebra.Hom.ext
  rw [Monad.Algebra.id_f]
  apply (Admitted.submonad ρ σ).hom_ext
  change (Admitted.submonad ρ σ).extend (rJ hD hB) ≫ (Admitted.submonad ρ σ).incl _ = 𝟙 _ ≫ _
  rw [extend_rJ_incl, algebraic_ext, Category.comp_id, Category.id_comp]

/-- The Kleisli splitting of `(B, y_B)` is the free algebra `JΣ B`. -/
def algebraicSplittingIso (B : OmegaCat ρ) (hB : IsSemidecidableBasis σ B) :
    (kleisliSplitting hD).obj (algebraic hD B hB) ≅ (Admitted.monad ρ σ).free.obj B where
  hom := (fixedSplitting hD (algebraic hD B hB).isEffective).inclusion
  inv := (fixedSplitting hD (algebraic hD B hB).isEffective).project
  hom_inv_id := (fixedSplitting hD (algebraic hD B hB).isEffective).split
  inv_hom_id := ((fixedSplitting hD (algebraic hD B hB).isEffective).idempotent).trans
    (extendJ_algebraic hD B _)

variable {M : ObjectProperty C} {X : (Admitted.submonad ρ σ).Algebra}
  {t : X.A ⟶ (Admitted.submonad ρ σ).obj X.A}

/-- **Corollary 29.2**: the canonical effective basis `(K(A), y)` of an algebraic
computational domain with a semidecidable basis in `M`. -/
abbrev canonical (h : OmegaFunctor.IsAdjoint t X.a) (hX : Admitted.HasSemidecidableBasisIn M X) :
    EffectiveBasis hD :=
  algebraic hD ((Admitted.submonad ρ σ).compacts X t)
    ((Admitted.hasSemidecidableBasis_iff h).mp hX.hasSemidecidableBasis).2

/-- **Corollary 29.2**: the canonical presentation is `JΣ K(A) ≅ A`. Its Kleisli splitting
recovers `A`. -/
def canonicalSplittingIso (h : OmegaFunctor.IsAdjoint t X.a)
    (hX : Admitted.HasSemidecidableBasisIn M X) :
    (kleisliSplitting hD).obj (canonical hD h hX) ≅ X :=
  algebraicSplittingIso hD _ _ ≪≫ Admitted.canonicalPresentation h hX.hasSemidecidableBasis

/-- **Corollary 29.2**: an algebraic computational domain with a semidecidable basis in `M` lies in
`A_Σ,sp` for `M`, through its canonical presentation. -/
theorem mem_splitOf_of_hasSemidecidableBasisIn (hM : ∀ {Y Z : C}, (Y ≅ Z) → M Y → M Z)
    (h : OmegaFunctor.IsAdjoint t X.a) (hX : Admitted.HasSemidecidableBasisIn M X) :
    ∃ P : EffectiveBasis hD, M P.pres.B.carrier ∧
      Nonempty ((kleisliSplitting hD).obj P ≅ X) :=
  ⟨canonical hD h hX, ((Admitted.hasSemidecidableBasisIn_iff hM h).mp hX).2.2,
    ⟨canonicalSplittingIso hD h hX⟩⟩

/-! ## Proposition 29.3 -/

section Change

variable {P Q : EffectiveBasis hD}

/-- **Proposition 29.3**: inverse approximable relations induce inverse semantic maps. -/
def semanticIsoOfIso (e : P ≅ Q) : (toEffective hD).obj P ≅ (toEffective hD).obj Q :=
  (toEffective hD).mapIso e

/-- **Proposition 29.3**: inverse approximable relations induce inverse computational maps. -/
def splittingIsoOfIso (e : P ≅ Q) : (kleisliSplitting hD).obj P ≅ (kleisliSplitting hD).obj Q :=
  (kleisliSplitting hD).mapIso e

/-- **Proposition 29.3**: inverse approximable relations induce inverse semidecidable-observation
maps, by inverse image. -/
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

end EffectiveBasis

end EffectiveDomainTheory
