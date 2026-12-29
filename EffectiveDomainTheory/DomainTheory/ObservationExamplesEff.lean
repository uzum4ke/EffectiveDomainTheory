import EffectiveDomainTheory.DomainTheory.DiscreteObservations
import EffectiveDomainTheory.DomainTheory.FiniteLimitCriterion
import EffectiveDomainTheory.PartialFunctions.TruthObservations
import EffectiveDomainTheory.DomainTheory.RedundantTwo
import EffectiveDomainTheory.DomainTheory.NablaDcpos
import EffectiveDomainTheory.DomainTheory.LowerRealGlobals
import EffectiveDomainTheory.Programs.NumericalHalting
import EffectiveDomainTheory.Semidecidability.NativeRegisters
import EffectiveDomainTheory.PartialFunctions.RelativeEnumeration
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# The observation examples in `Eff`

The manuscript, *Synthetic Computability via Effective Domain Theory*, states Examples
15.4, 15.6, 19.5 and 31.1, the second sentence of Proposition 19.14, Remark 20.4, Remark 31.4 and
the remark after Proposition 20.2 in the effective topos. Their constructions are carried out for
any dominance with `⊥ ∈ Σ` and a nondegenerate global context (`DiscreteObservations`,
`TruthObservations`, `RedundantTwo`), in every realizability topos over an absolute relative PCA
(`NablaDcpos`), and in every register realization (`LowerRealGlobals`). This file states them in
`Eff = RT(K₁, K₁)` and proves them from those results.

`Σ` is the `Σ` of `RT(K₁, K₁)`, the semidecidable truth values of `Eff`
(`NativeComparison.sigmaTruth_native`), with the dominance `rosoliniDominance`; `⊥ ∈ Σ` is
`bot_mem_sigma`, and the global context of `Eff` is not degenerate (`not_degenerate_unit`).
Diagonal halting `K(e) = H(e, e)` and Corollary 42.2 (its complement is not `Σ`-classified) are
those of the register realization of `Eff` (`NativeComparison.registerRealization`,
`neg_diagonalHalting_not_admissible`).

* `sigma_arrow_not_iso_eff`: `Σ ↪ Ω` is not an isomorphism in `Eff` (Example 31.1(ii)).
* Example 15.4: `two_isAlgebraic_eff`, `two_points_eff`,
  `isIso_pointComparison_twoToConstant_eff`, `oneUpper_not_const_eff`,
  `not_exists_constantToTwo_eff`, `not_reflectsFiniteLimits_toDcpo_eff`.
* Example 15.6: `nabla_side_sup_eff`, `nabla_wayBelow_top_iff_eff`, `nabla_not_isContinuous_eff`,
  `nablaObserved_points_eff`.
* Example 19.5: `nonhalting` is `A = {e : N | ¬K(e)}`; `nonhalting_wayBelow_iff_eff`,
  `nonhalting_isContinuous_eff`, `nonhalting_not_overt_eff`, `nonhalting_isRegularEpi_basic_eff`,
  `nonhalting_not_presented_eff`.
* Proposition 19.14, second sentence: `exists_global_not_ratCE_eff`.
* After Proposition 20.2: `nonhalting_isAlgebraic_eff`, `nonhalting_not_iso_algebraic_eff`.
* Remark 20.4: `two_overt_eff`, `redundant_isEffective_eff`, `redundant_converse_fails_eff`,
  `redundant_not_isExact_eff`.
* §20, after Theorem 20.1: `square_not_rounded_eff`.
* Example 31.1: `truthConstant_points_eff`, `sierpinski_points_eff`,
  `holdsPredicate_not_const_eff`, `truthConstant_obs_ne_eff`, `truthConstant_points_ne_eff`,
  `not_isPullback_sierpinski_eff`.
* Remark 31.4: `not_factors_image_restrictObs_eff`, `not_exists_restrictObs_eq_eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaCat

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)

/-! ## `Σ ↪ Ω` in `Eff` -/

/-- The global context of `Eff` is not degenerate: some global truth value fails. -/
theorem not_degenerate_eff : ¬ Truth.Degenerate ρₑ (𝟙_ Effₑ) :=
  not_degenerate_unit.{0, v} K₁

/-- **Example 31.1(ii), the inclusion `Σ ↪ Ω` is not an isomorphism in `Eff`**: otherwise the
complement of diagonal halting would have a `Σ`-classifier, contrary to Corollary 42.2. -/
theorem sigma_arrow_not_iso_eff : ¬ IsIso (σₑ).arrow := fun _ => by
  let P := Truth.neg ρₑ (diagonalHalting.{v} NativeComparison.registerRealization)
  exact neg_diagonalHalting_not_admissible NativeComparison.registerRealization
    ((admissible_iff_factor ..).mpr
      ⟨(truthRepresentation.{0, v} (p := K₁)).homEquiv.symm P ≫ inv (σₑ).arrow, by simp [P]⟩)

/-! ## Example 15.4 -/

/-- **Example 15.4 in `Eff`**: a directed inhabited ideal of the discrete order on `2` is a
singleton, so the discrete dcpo `2` is algebraic. -/
theorem two_isAlgebraic_eff : Ideal.IsAlgebraic (DiscreteDcpo.dcpo ρₑ (Two.obj ρₑ).carrier) :=
  DiscreteDcpo.isAlgebraic ρₑ _

/-- **Example 15.4 in `Eff`**: every point of `2` is effective both for the `Σ`-constant
observations and for all semidecidable predicates `Σ²`. -/
theorem two_points_eff :
    (ObservedPreorder.underlying (DiscreteDcpo.two σₑ hDₑ)).points = ⊤ ∧
      (ObservedPreorder.underlying (DiscreteDcpo.twoConstant σₑ hDₑ)).points = ⊤ :=
  DiscreteDcpo.two_points hDₑ

/-- **Example 15.4 in `Eff`**: both effective-point algebras are the same discrete algebra `2`;
the comparison of the effective identity from `Σ²` to the `Σ`-constants is an isomorphism. -/
theorem isIso_pointComparison_twoToConstant_eff :
    IsIso ((pointComparison hDₑ).map
      (EffectiveDcpo.ofObservedDcpo.map (DiscreteDcpo.twoToConstant hDₑ))) :=
  DiscreteDcpo.isIso_pointComparison_twoToConstant hDₑ

/-- **Example 15.4 in `Eff`**: the inverse image of `b ↦ [b = 1]` along the identity is not
constant, as evaluation at `0` and `1` shows. -/
theorem oneUpper_not_const_eff :
    ¬ (Upper.constLocus σₑ (OmegaCat.discrete ρₑ (Two.obj ρₑ).carrier)).Factors
      (DiscreteDcpo.oneUpper ρₑ) :=
  DiscreteDcpo.oneUpper_not_const not_degenerate_eff

/-- **Example 15.4 in `Eff`**: the identity from the constant-observation domain to the full
semidecidable-observation domain is not effective. -/
theorem not_exists_constantToTwo_eff :
    ¬ ∃ F : DiscreteDcpo.twoConstant σₑ hDₑ ⟶ DiscreteDcpo.two σₑ hDₑ,
      F.map = 𝟙 (DiscreteDcpo.dcpo ρₑ (Two.obj ρₑ).carrier) :=
  DiscreteDcpo.not_exists_constantToTwo hDₑ bot_mem_sigma not_degenerate_eff

/-- **Example 15.4 in `Eff`**: the identity from `2` with all semidecidable observations to `2` with
the constant ones is a cone over a diagram with one object and only its identity arrow. Its
underlying dcpo cone is limiting, but it is not an isomorphism of effective dcpos, so the forgetful
functor `U` of Proposition 14.5 does not reflect finite limits. -/
theorem not_reflectsFiniteLimits_toDcpo_eff :
    IsIso (EffectiveDcpo.toDcpo.map (DiscreteDcpo.twoIdentity hDₑ)) ∧
      ¬ IsIso (DiscreteDcpo.twoIdentity hDₑ) ∧
      ¬ ReflectsFiniteLimits (EffectiveDcpo.toDcpo : EffectiveDcpo ρₑ σₑ ⥤ Ideal.Algebra ρₑ) :=
  ⟨inferInstanceAs (IsIso (𝟙 (DiscreteDcpo.dcpo ρₑ (Two.obj ρₑ).carrier))),
    DiscreteDcpo.not_isIso_twoIdentity hDₑ bot_mem_sigma not_degenerate_eff,
    DiscreteDcpo.not_reflectsFiniteLimits_toDcpo hDₑ bot_mem_sigma not_degenerate_eff⟩

/-! ## Example 15.6 -/

/-- **Example 15.6 in `Eff`**: in `D = ∇D₀`, the lower ideal generated by either chain has
supremum `1`. -/
theorem nabla_side_sup_eff (b : Bool) :
    Nabla.idealOf (p := K₁) (OrderedSet.TwoChain.side b) (OrderedSet.TwoChain.side_isIdeal b) ≫
      (Nabla.nablaTwoChain.{v} K₁).a.arrow = Nabla.pt K₁ OrderedSet.TwoChain.top :=
  Nabla.side_sup b

/-- **Example 15.6 in `Eff`**: `⇓1 = {0}` in `D = ∇D₀`, in every context. -/
theorem nabla_wayBelow_top_iff_eff {T : Effₑ} (b : T ⟶ Nabla.nabla K₁ OrderedSet.TwoChain.{v}) :
    (Ideal.wayBelow (Nabla.nablaTwoChain K₁)).Holds b (Nabla.cst T OrderedSet.TwoChain.top) ↔
      b = Nabla.cst T OrderedSet.TwoChain.bot :=
  Nabla.wayBelow_top_iff b

/-- **Example 15.6 in `Eff`**: the internal dcpo `D = ∇D₀` is not continuous. -/
theorem nabla_not_isContinuous_eff : ¬ Ideal.IsContinuous (Nabla.nablaTwoChain.{v} K₁) :=
  Nabla.not_isContinuous

/-- **Example 15.6 in `Eff`**: `D = ∇D₀` with the `Σ`-constant observation structure is an
observed dcpo, hence an effective dcpo, whose points are all effective. -/
theorem nablaObserved_points_eff :
    (ObservedPreorder.underlying (Nabla.nablaObserved σₑ hDₑ)).points = ⊤ :=
  Nabla.nablaObserved_points σₑ hDₑ

/-! ## Example 19.5 and the remark after Proposition 20.2 -/

/-- **Example 19.5**: the nonhalting indices `A = {e : N | ¬K(e)}` of `Eff`. -/
abbrev nonhalting : Effₑ :=
  Subobject.underlying.obj
    (Truth.neg ρₑ (diagonalHalting.{v} NativeComparison.registerRealization))

/-- **Example 19.5 in `Eff`**: way-below on the discrete dcpo `A` is equality. -/
theorem nonhalting_wayBelow_iff_eff {Γ : Effₑ} (a x : Γ ⟶ nonhalting.{v}) :
    (Ideal.wayBelow (DiscreteDcpo.dcpo ρₑ nonhalting.{v})).Holds a x ↔ a = x :=
  DiscreteDcpo.wayBelow_iff a x

/-- **Example 19.5 in `Eff`**: the discrete dcpo `A` is continuous. -/
theorem nonhalting_isContinuous_eff :
    Ideal.IsContinuous (DiscreteDcpo.dcpo ρₑ nonhalting.{v}) :=
  DiscreteDcpo.isContinuous ρₑ _

/-- **Example 19.5 in `Eff`**: `A` is not `Σ`-overt. Otherwise the semidecidable predicate
`(a, e) ↦ [a = e]` would give `e ↦ ∃ a : A. [a = e] ∈ Σ^N`, classifying nonhalting, contrary to
Corollary 42.2. -/
theorem nonhalting_not_overt_eff : ¬ Overt ρₑ σₑ nonhalting.{v} := fun h =>
  neg_diagonalHalting_not_admissible NativeComparison.registerRealization
    (Subobject.mk_arrow (Truth.neg ρₑ (diagonalHalting.{v} NativeComparison.registerRealization)) ▸
      DiscreteDcpo.admissible_mk_of_overt _ h
        ((modelNumerals.{0, v} K₁).admissible_eq hDₑ bot_mem_sigma))

/-- **Example 19.5 in `Eff`**: in any rounded presentation of the discrete dcpo `A`, the
basic-family map is regular epic. -/
theorem nonhalting_isRegularEpi_basic_eff (R : AbstractBasis ρₑ)
    (φ : R.completion ≅ DiscreteDcpo.dcpo ρₑ nonhalting.{v}) :
    IsRegularEpi (R.basic.arrow ≫ φ.hom.f.arrow) :=
  DiscreteDcpo.isRegularEpi_basic R φ

/-- **Example 19.5 in `Eff`**: no effective basis of the continuous dcpo
`A` exists. -/
theorem nonhalting_not_presented_eff (R : AbstractBasis ρₑ)
    (hR : R.IsEffective σₑ) : IsEmpty (R.completion ≅ DiscreteDcpo.dcpo ρₑ nonhalting.{v}) :=
  DiscreteDcpo.not_presented nonhalting_not_overt_eff R hR

/-- **After Proposition 20.2, in `Eff`**: the discrete dcpo `A` is algebraic. -/
theorem nonhalting_isAlgebraic_eff : Ideal.IsAlgebraic (DiscreteDcpo.dcpo ρₑ nonhalting.{v}) :=
  DiscreteDcpo.isAlgebraic ρₑ _

/-- **After Proposition 20.2, in `Eff`**: the algebraic effective dcpo `A`, observed by `Σ^A`,
does not come with the presentation `r = y_B` of any effective algebraic basis `B`. -/
theorem nonhalting_not_iso_algebraic_eff (B : OmegaCat ρₑ)
    (hB : (AbstractBasis.algebraic ρₑ B).IsEffective σₑ) :
    IsEmpty (EffectiveDcpo.ofObservedDcpo.obj (DiscreteDcpo.observed σₑ nonhalting.{v} hDₑ) ≅
      (AbstractBasis.algebraic ρₑ B).effective hDₑ) :=
  DiscreteDcpo.not_iso_algebraic hDₑ nonhalting_not_overt_eff B hB

/-! ## Proposition 19.14, second sentence -/

/-- **Proposition 19.14 in `Eff`**: the underlying object of the effective lower reals has
global elements whose rational membership is not c.e.; such a global element does not factor
through the effective points. -/
theorem exists_global_not_ratCE_eff :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ q : ℚ, (ratCuts.{v} K₁).Mem (ratPt K₁ q) (lowerRealPoint K₁ α) ↔ (q : ℝ) < α) ∧
        ¬ RatCE none {q : ℚ | (ratCuts.{v} K₁).Mem (ratPt K₁ q) (lowerRealPoint K₁ α)} ∧
          ¬ (ratPoints.{v} K₁).Factors (lowerRealPoint K₁ α) :=
  exists_global_not_ratCE NativeComparison.registerRealization

/-! ## Remark 20.4 -/

/-- The discrete object `2` is overt in `Eff`. -/
theorem two_overt_eff : Overt ρₑ σₑ (Two.obj ρₑ).carrier := by
  have h := NativeComparison.modelPrinciples.{v}
  rw [← NativeComparison.sigmaTruth_native] at h
  exact h.overt_two

/-- **Remark 20.4 in `Eff`**: the two-element redundant presentation, every row `↓0`, is
effective. -/
theorem redundant_isEffective_eff : (RedundantTwo.presentation ρₑ).IsEffective σₑ :=
  RedundantTwo.isEffective hDₑ bot_mem_sigma two_overt_eff

/-- **Remark 20.4 in `Eff`**: the converse of `I(b) ⇒ r(b) ≪ I` need not hold for a redundant
presentation. -/
theorem redundant_converse_fails_eff :
    ∃ R : AbstractBasis ρₑ, R.IsEffective σₑ ∧
      ∃ (b : 𝟙_ Effₑ ⟶ R.B.carrier) (I : 𝟙_ Effₑ ⟶ R.rounded.carrier),
        (Ideal.wayBelow R.completion).Holds (b ≫ R.basic.arrow) I ∧ ¬ R.Mem b I :=
  RedundantTwo.converse_fails hDₑ bot_mem_sigma two_overt_eff not_degenerate_eff

/-- **Remark 20.4 in `Eff`**: the redundant presentation is not exact. -/
theorem redundant_not_isExact_eff : ¬ (RedundantTwo.presentation ρₑ).IsExact :=
  RedundantTwo.not_isExact not_degenerate_eff

/-- **§20 in `Eff`**: the square of Theorem 20.1 commutes for `m = y` on `{0 < 1}` with every row
`↓0`, and `m` is not rounded. -/
theorem square_not_rounded_eff :
    (RedundantTwo.presentation ρₑ).proj ≫ ((RedundantTwo.presentation ρₑ).incl ≫
        Ideal.extend (Ideal.yoneda (RedundantTwo.presentation ρₑ).B) ≫
          (RedundantTwo.presentation ρₑ).proj) =
      Ideal.extend (Ideal.yoneda (RedundantTwo.presentation ρₑ).B) ≫
        (RedundantTwo.presentation ρₑ).proj ∧
    ¬ (RedundantTwo.presentation ρₑ).IsApproximable (RedundantTwo.presentation ρₑ)
      (Ideal.yoneda (RedundantTwo.presentation ρₑ).B) :=
  have h := RedundantTwo.square_not_rounded not_degenerate_eff
  ⟨h.1, h.2.2.2⟩

/-! ## Example 31.1 -/

/-- **Example 31.1(i) in `Eff`**: the constant `Σ`-structure `D₀` on `Ω` has `Pt D₀ = Ω`. -/
theorem truthConstant_points_eff :
    (ObservedPreorder.underlying (ObservedDcpo.truthConstant σₑ hDₑ)).points = ⊤ :=
  ObservedDcpo.truthConstant_points hDₑ

/-- **Example 31.1(i) in `Eff`**: `Pt Sier = Σ`. -/
theorem sierpinski_points_eff :
    (ObservedPreorder.underlying (ObservedDcpo.sierpinski ρₑ σₑ)).points = σₑ :=
  ObservedDcpo.sierpinski_points hDₑ

/-- **Example 31.1(i) in `Eff`**: the identity predicate of `Ω` is not constant, as evaluation at
bottom and top shows. -/
theorem holdsPredicate_not_const_eff :
    ¬ (Upper.constLocus σₑ (Truth.obj ρₑ)).Factors (Truth.holdsPredicate ρₑ) :=
  Truth.holdsPredicate_not_const not_degenerate_eff

/-- **Example 31.1(i) in `Eff`**: the two selected observation structures on `Ω` are distinct. -/
theorem truthConstant_obs_ne_eff :
    (ObservedDcpo.truthConstant σₑ hDₑ).obs ≠ (ObservedDcpo.sierpinski ρₑ σₑ).obs :=
  ObservedDcpo.truthConstant_obs_ne hDₑ not_degenerate_eff

/-- **Example 31.1 in `Eff`**: the two structures have different effective points, `Ω` against
`Σ`. -/
theorem truthConstant_points_ne_eff :
    (ObservedPreorder.underlying (ObservedDcpo.truthConstant σₑ hDₑ)).points ≠
      (ObservedPreorder.underlying (ObservedDcpo.sierpinski ρₑ σₑ)).points :=
  ObservedDcpo.truthConstant_points_ne hDₑ fun h =>
    sigma_arrow_not_iso_eff ((Subobject.isIso_arrow_iff_eq_top _).mpr h)

/-- **Example 31.1(ii) in `Eff`**: for the terminal map `Sier → 1`, the naturality square of the
points functor is not a pullback. -/
theorem not_isPullback_sierpinski_eff :
    ¬ IsPullback
      (ObservedDcpo.pointsFunctor.map (ObservedDcpo.toTerminal (ObservedDcpo.sierpinski ρₑ σₑ)))
      (ObservedDcpo.pts (ObservedDcpo.sierpinski ρₑ σₑ)).arrow
      (ObservedDcpo.pts (ObservedDcpo.terminal (ρ := ρₑ) (σ := σₑ))).arrow
      (ObservedDcpo.toTerminal (ObservedDcpo.sierpinski ρₑ σₑ)).map.f.arrow :=
  ObservedDcpo.not_isPullback_sierpinski hDₑ sigma_arrow_not_iso_eff

/-! ## Remark 31.4 -/

/-- **Remark 31.4 in `Eff`**: for the discrete `2` with only `Σ`-constant observations,
`R_D : O_D → Σ^{Pt D}` misses the predicate `b ↦ [b = 1]`. -/
theorem not_factors_image_restrictObs_eff :
    ¬ (imageSubobject (ObservedPreorder.restrictObs
        (ObservedPreorder.underlying (DiscreteDcpo.twoConstant σₑ hDₑ)))).Factors
      (MonoidalClosed.curry (fst _ (𝟙_ Effₑ) ≫ DiscreteDcpo.onePredicate hDₑ bot_mem_sigma)) :=
  DiscreteDcpo.not_factors_image_restrictObs hDₑ bot_mem_sigma not_degenerate_eff

/-- **Remark 31.4 in `Eff`**: no global observation restricts to `b ↦ [b = 1]`. -/
theorem not_exists_restrictObs_eq_eff :
    ¬ ∃ u : 𝟙_ Effₑ ⟶ ((ObservedPreorder.underlying (DiscreteDcpo.twoConstant σₑ hDₑ)).obs : _),
      u ≫ ObservedPreorder.restrictObs
          (ObservedPreorder.underlying (DiscreteDcpo.twoConstant σₑ hDₑ)) =
        MonoidalClosed.curry (fst _ _ ≫ DiscreteDcpo.onePredicate hDₑ bot_mem_sigma) :=
  DiscreteDcpo.not_exists_restrictObs_eq hDₑ bot_mem_sigma not_degenerate_eff

end EffectiveDomainTheory.Relative
