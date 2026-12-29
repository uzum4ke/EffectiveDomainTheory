import EffectiveDomainTheory.MainTheorems.TheoremA
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# Theorem A in `Eff`

The manuscript, *Synthetic Computability via Effective Domain Theory*, states
Theorem A (admitted completion and execution) in the effective topos. `TheoremA` proves its
clauses for any dominance in a regular cartesian closed category (`theoremA`) and its recursion
clauses in the recursion setting of §34 (`theoremA_recursion`), which every relative realizability
model satisfies (`Relative.theoremA_realizability`). This file states the theorem in `Eff`,
sentence by sentence, and proves it from those bundles. Nothing new is constructed here.

`Eff` is `RT(K₁, K₁)`: upstream's `NativeExactCompletion` is by definition the category of
realizability objects over its machine algebra `K₁` (`RelativeNative`). Its `Σ` is the relative
`Σ` of `RT(K₁, K₁)`, and this is upstream's semidecidable truth
(`NativeComparison.sigmaTruth_native`).
The dominance is `Relative.rosoliniDominance` (Theorem 4.15), and `L` is any classifier of
`Σ`-partial maps of `Eff`, for instance the constructed `PartialSingleton.classifier`.

* `TheoremAEff L` has one field for each sentence of Theorem A, and a field `sigma_eq` naming the
  `Σ` of `Eff`.
* `theoremA_eff`: Theorem A holds in `Eff`.
-/

noncomputable section

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => Relative.sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => Relative.rosoliniDominance.{0, v} (p := K₁)

/-- **Theorem A (admitted completion and execution) in `Eff`**, one field for each sentence of the
manuscript's statement. `L` classifies the `Σ`-partial maps of `Eff`. -/
structure TheoremAEff (L : ∀ Y : RealizabilityObject.{0, v} K₁, PartialMapClassifier ρₑ σₑ Y) :
    Prop where
  /-- The `Σ` of `RT(K₁, K₁)` is the `Σ` of `Eff`, the semidecidable truth values. -/
  sigma_eq : σₑ = semidecidableTruth.{v}
  /-- **Sentence 1.** "The ideals whose pairings with all semidecidable upper predicates are
  semidecidable form a locally monotone KZ monad `J`." An ideal is admitted exactly when its
  pairing with every semidecidable upper predicate lies in `Σ`, in every context. `J` is locally
  monotone and KZ, its values are posets, and the inclusion `j : J ↪ Idl` is monic. -/
  kz_monad :
    (∀ (P : OmegaCat ρₑ) {Γ : RealizabilityObject.{0, v} K₁} (I : Γ ⟶ (Ideal.obj P).carrier),
      (Admitted.locus σₑ P).Factors I ↔
        ∀ ⦃T : RealizabilityObject.{0, v} K₁⦄ (e : T ⟶ Γ) (u : T ⟶ (SemidecidableUpper.obj σₑ P).carrier),
          (σₑ).Factors (lift u (e ≫ I) ≫ SemidecidableUpper.pairing σₑ P)) ∧
    (∀ {P Q : OmegaCat ρₑ} {f g : P ⟶ Q}, f ≤ g →
      (Admitted.monad ρₑ σₑ).map f ≤ (Admitted.monad ρₑ σₑ).map g) ∧
    (∀ P : OmegaCat ρₑ, (Admitted.monad ρₑ σₑ).map ((Admitted.monad ρₑ σₑ).η.app P) ≤
      (Admitted.monad ρₑ σₑ).η.app ((Admitted.monad ρₑ σₑ).obj P)) ∧
    (∀ P : OmegaCat ρₑ, ((Admitted.monad ρₑ σₑ).obj P).IsSeparated) ∧
    (∀ P : OmegaCat ρₑ, Mono ((Admitted.inclusion ρₑ σₑ).app P))
  /-- **Sentence 2.** "It is maximal among internal ideal submonads computing the admitted suprema
  of `Σ` through its inclusion in `Ω`." `J` computes them; an ideal submonad computes them exactly
  when its ideals are admitted; and every such submonad maps uniquely into `J` over `Idl`. -/
  maximal :
    (Admitted.submonad ρₑ σₑ).AdmitsSigmaSups σₑ ∧
    (∀ D : IdealSubmonad ρₑ, D.AdmitsSigmaSups σₑ ↔ ∀ P, D.locus P ≤ Admitted.locus σₑ P) ∧
    (∀ D : IdealSubmonad ρₑ, D.AdmitsSigmaSups σₑ →
      ∃! φ : MonadHom D.monad (Admitted.monad ρₑ σₑ),
        ∀ P, φ.app P ≫ (Admitted.inclusion ρₑ σₑ).app P = D.inclusion.app P)
  /-- **Sentence 3.** "Its algebra category `AΣ` is cartesian closed." -/
  cartesian_closed :
    HasFiniteProducts (Admitted.submonad ρₑ σₑ).Algebra ∧
    Nonempty (@MonoidalClosed (Admitted.submonad ρₑ σₑ).Algebra _
      (Admitted.algebraCartesian ρₑ σₑ).toMonoidalCategory)
  /-- **Sentence 4.** "Free algebras are algebraic, and split algebras are characterized by
  `t_A ⊣ a_A ⊣ η_A`." The adjoint `t_A` satisfies the equations of Proposition 11.2. -/
  algebras :
    (∀ P : OmegaCat ρₑ, P.IsSeparated →
      (Admitted.submonad ρₑ σₑ).IsAlgebraic ((Admitted.monad ρₑ σₑ).free.obj P)) ∧
    (∀ X : (Admitted.submonad ρₑ σₑ).Algebra, (Admitted.submonad ρₑ σₑ).IsSplit X ↔
      ∃ t : X.A ⟶ (Admitted.submonad ρₑ σₑ).obj X.A, OmegaFunctor.IsAdjoint t X.a) ∧
    (∀ X : (Admitted.submonad ρₑ σₑ).Algebra,
      OmegaFunctor.IsAdjoint X.a ((Admitted.submonad ρₑ σₑ).unit X.A)) ∧
    (∀ (X : (Admitted.submonad ρₑ σₑ).Algebra) {t : X.A ⟶ (Admitted.submonad ρₑ σₑ).obj X.A},
      OmegaFunctor.IsAdjoint t X.a →
        t ≫ X.a = 𝟙 X.A ∧ X.a ≫ t ≤ 𝟙 ((Admitted.submonad ρₑ σₑ).obj X.A) ∧
          t ≤ (Admitted.submonad ρₑ σₑ).unit X.A ∧
          (Admitted.submonad ρₑ σₑ).map t ≫ (Admitted.submonad ρₑ σₑ).mult X.A = X.a ≫ t ∧
          t ≫ (Admitted.submonad ρₑ σₑ).map t ≫ (Admitted.submonad ρₑ σₑ).mult X.A = t)
  /-- **Sentence 5.** "The distributive law `JL ⇒ LJ` lifts partiality." The monad it induces on
  `AΣ` lies over `L`, with the same unit and multiplication. -/
  distributive :
    Nonempty (MonadDistributiveLaw (Admitted.monad ρₑ σₑ) (Partial.monad hDₑ L)) ∧
    (Partial.algebraMonad hDₑ L).toFunctor ⋙ Monad.forget (Admitted.monad ρₑ σₑ) =
      Monad.forget (Admitted.monad ρₑ σₑ) ⋙ (Partial.monad hDₑ L).toFunctor ∧
    (∀ X : (Admitted.monad ρₑ σₑ).Algebra,
      ((Partial.algebraMonad hDₑ L).η.app X).f = (Partial.monad hDₑ L).η.app X.A ∧
        ((Partial.algebraMonad hDₑ L).μ.app X).f = (Partial.monad hDₑ L).μ.app X.A)
  /-- **Sentence 6.** "Finite returns give complete Elgot iteration, its coproduct trace and the
  comparison with guarded execution." These are the clauses of `TheoremARecursion` in `Eff`, where
  `⊥ ∈ Σ` and the numerals are overt (Theorem 4.15). -/
  finite_returns :
    haveI := Admitted.algebra_hasFiniteCoproducts (Relative.bot_mem_sigma.{0, v} (p := K₁))
    TheoremARecursion hDₑ (Relative.bot_mem_sigma.{0, v} (p := K₁))
      (Relative.modelNumerals_overt.{0, v} (p := K₁)) L

/-- **Theorem A in `Eff`.** Each sentence is the corresponding clause of `theoremA`, and the
recursion clauses are `theoremA_recursion`, at the Rosolini dominance of `RT(K₁, K₁)`; with the
constructed classifier they are `Relative.theoremA_realizability`. -/
theorem theoremA_eff (L : ∀ Y : RealizabilityObject.{0, v} K₁, PartialMapClassifier ρₑ σₑ Y) :
    TheoremAEff L := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, -, -, h₁₆, h₁₇, h₁₈⟩ :=
    theoremA hDₑ L
  have := Admitted.algebra_hasFiniteCoproducts (Relative.bot_mem_sigma.{0, v} (p := K₁))
  exact ⟨NativeComparison.sigmaTruth_native, ⟨fun P _ I => Admitted.factors_iff σₑ P I, h₁, h₂, h₃,
    h₄⟩, ⟨h₅, h₆, h₇⟩, ⟨h₈, h₉⟩, ⟨h₁₀, h₁₁, h₁₂, h₁₃⟩, ⟨h₁₆, h₁₇, h₁₈⟩,
    theoremA_recursion _ _ _ L⟩

end EffectiveDomainTheory
