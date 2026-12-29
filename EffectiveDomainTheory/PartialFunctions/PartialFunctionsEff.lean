import EffectiveDomainTheory.PartialFunctions.PartialObservations
import EffectiveDomainTheory.Semidecidability.SemidecidabilityEff

/-!
# Part V in `Eff`: observing the output of a partial map

The manuscript states Proposition 33.1 in the effective topos. Its proof in the library is for any
dominance. This file states it in `Eff = RT(K₁, K₁)`.

`Σ` is the `Σ` of `RT(K₁, K₁)`, the semidecidable truth values of `Eff`
(`NativeComparison.sigmaTruth_native`), with the dominance `rosoliniDominance`. The model principles
of `Eff` are `IsNumerical.modelPrinciples` at `NativeComparison.isNumerical_native`.

* Proposition 33.1: `outputTest_eq_eff`, `admissible_outputTest_eff`, `outputTest_comp_eff`,
  `outputTest_comp_top_eff`.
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

/-! ## Proposition 33.1 -/

section Output

variable {T U U' X Y Z : Effₑ}

/-- **Proposition 33.1 in `Eff`**: the output test of `f : X ⇀ Y` at `V` is
`x ↦ ∃a:[p(x)] V(u_x(a))`. -/
theorem outputTest_eq_eff {f : X ⟶ (partialClassifier_eff Y).obj} {p : U ⟶ X} {u : U ⟶ Y}
    (s : IsPullback u p (partialClassifier_eff Y).defined f) (V : Subobject Y) :
    PartialMapClassifier.outputTest partialClassifier_eff f V =
      (Subobject.«exists» p).obj ((Subobject.pullback u).obj V) :=
  PartialMapClassifier.outputTest_eq partialClassifier_eff s V

/-- **Proposition 33.1 in `Eff`**: the output test of a semidecidable `V` is semidecidable. -/
theorem admissible_outputTest_eff (f : X ⟶ (partialClassifier_eff Y).obj) {V : Subobject Y}
    (hV : Admissible ρₑ σₑ V) :
    Admissible ρₑ σₑ (PartialMapClassifier.outputTest partialClassifier_eff f V) :=
  PartialMapClassifier.admissible_outputTest partialClassifier_eff hDₑ f hV

/-- **Proposition 33.1 in `Eff`**: the output test of `gf` is the substitution into `f` of the
output test of `g`. -/
theorem outputTest_comp_eff (f : X ⟶ (partialClassifier_eff Y).obj)
    (g : Y ⟶ (partialClassifier_eff Z).obj) (W : Subobject Z) :
    PartialMapClassifier.outputTest partialClassifier_eff
        (f ≫ PartialMapClassifier.bind hDₑ partialClassifier_eff g) W =
      PartialMapClassifier.outputTest partialClassifier_eff f
        (PartialMapClassifier.outputTest partialClassifier_eff g W) :=
  PartialMapClassifier.outputTest_comp partialClassifier_eff hDₑ f g W

/-- **Proposition 33.1 in `Eff`**: the extent of `gf` is exactly the composite extent (5.2). -/
theorem outputTest_comp_top_eff {f : X ⟶ (partialClassifier_eff Y).obj}
    {g : Y ⟶ (partialClassifier_eff Z).obj} {p : U ⟶ X} {u : U ⟶ Y} {q : U' ⟶ Y} {w : U' ⟶ Z}
    (s : IsPullback u p (partialClassifier_eff Y).defined f)
    (t : IsPullback w q (partialClassifier_eff Z).defined g) :
    PartialMapClassifier.outputTest partialClassifier_eff
        (f ≫ PartialMapClassifier.bind hDₑ partialClassifier_eff g) ⊤ =
      (Subobject.«exists» p).obj ((Subobject.pullback u).obj ((Subobject.«exists» q).obj ⊤)) :=
  PartialMapClassifier.outputTest_comp_top partialClassifier_eff hDₑ s t

end Output

end EffectiveDomainTheory.Relative
