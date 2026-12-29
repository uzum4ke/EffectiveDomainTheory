import EffectiveDomainTheory.DomainTheory.InitialObservations
import EffectiveDomainTheory.DomainTheory.GlobalEffectivePoints
import EffectiveDomainTheory.DomainTheory.RationalPoints
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# Part III in `Eff`: initial observations and global lower reals

The manuscript states Proposition 14.4 and Example 19.13 in the effective topos. Their proofs in the
library are generic. This file states them in `Eff = RT(K₁, K₁)`.

`Σ` is the `Σ` of `RT(K₁, K₁)`, the semidecidable truth values of `Eff`
(`NativeComparison.sigmaTruth_native`), with the dominance `rosoliniDominance`. The model principles
of `Eff` are `IsNumerical.modelPrinciples` at `NativeComparison.isNumerical_native`.

* Proposition 14.4: `initial_isPullback_eff`, `initial_homOfComponents_eff`.
* Example 19.13: `lowerRealGlobalPoints_eff`, through `globalSubobjectEquiv`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic Descent

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "𝒩ₑ" => modelNumerals.{0, v} K₁
local notation "R₀" => NativeComparison.registerRealization

/-! ## Proposition 14.4 -/

section Initial

variable {n : ℕ} {D : Ideal.Algebra ρₑ} (E : Fin n → ObservedDcpo ρₑ σₑ)
  (f : ∀ i, D ⟶ (E i).dcpo)

/-- **Proposition 14.4 in `Eff`**: the square `Pt D → ∏ Pt E_i` over `D → ∏ E_i` is cartesian, for
every finite family, including the empty one. -/
theorem initial_isPullback_eff :
    IsPullback (Initial.pointsTop E f) (ObservedDcpo.pts (Initial.observed E f)).arrow
      (Initial.pointsRight E) (Initial.carrierBottom E f) :=
  Initial.isPullback E f hDₑ

/-- **Proposition 14.4 in `Eff`**: `O_D` is the initial structure making the `f_i` effective. -/
def initial_homOfComponents_eff {X : ObservedDcpo ρₑ σₑ} (g : X.dcpo ⟶ D)
    (hg : ∀ i, ∃ k : X ⟶ E i, k.map = g ≫ f i) : X ⟶ Initial.observed E f :=
  Initial.homOfComponents g hg

end Initial

/-! ## Example 19.13 -/

/-- Global elements of a subobject are the global elements of the object that factor through
it, with the global element `1` of the realizability topos for the monoidal unit. -/
def globalSubobjectEquiv {p : RelativePCA ℕ} {X : RealizabilityObject.{0, v} p}
    (P : Subobject X) :
    (𝟙_ (RealizabilityObject.{0, v} p) ⟶ (P : RealizabilityObject.{0, v} p)) ≃
      {I : globalOne.{0, v} p ⟶ X // P.Factors I} where
  toFun x := ⟨(toUnit _ ≫ x) ≫ P.arrow, Subobject.factors_comp_arrow _⟩
  invFun I := globalOneIsTerminal.from _ ≫ P.factorThru I.val I.property
  left_inv x := by
    refine (cancel_mono P.arrow).mp ?_
    simp only [Category.assoc, Subobject.factorThru_arrow]
    rw [← Category.assoc, ← Category.assoc,
      toUnit_unique (globalOneIsTerminal.from _ ≫ toUnit _) (𝟙 _), Category.id_comp]
  right_inv I := Subtype.ext (by
    simp only [Category.assoc, Subobject.factorThru_arrow]
    rw [← Category.assoc, globalOneIsTerminal.hom_ext (toUnit _ ≫ globalOneIsTerminal.from _) (𝟙 _),
      Category.id_comp])

/-- **Example 19.13 in `Eff`**: `ED(Eff)(1, D) ≅ Eff(1, Pt D)` for the rational-cut domain `D`,
and these global effective points are the lower semicomputable extended reals with nonempty
rational lower cut. -/
def lowerRealGlobalPoints_eff :
    (ObservedDcpo.terminal (ρ := truthRepresentation.{0, 0} (p := K₁))
        (σ := sigmaTruth.{0, 0} K₁) ⟶
        (ratOrder.{0, 0} K₁).presentation.observed rosoliniDominance) ≃
      {x : EReal // x ≠ ⊥ ∧ LowerSemicomputable none x} :=
  ((ObservedDcpo.globalPointsEquiv rosoliniDominance _).trans
    (globalSubobjectEquiv (ObservedDcpo.pts
      ((ratOrder.{0, 0} K₁).presentation.observed rosoliniDominance)))).trans effGlobalPoints

end EffectiveDomainTheory.Relative
