import EffectiveDomainTheory.Programs.PresentationStack
import EffectiveDomainTheory.PartialFunctions.LawvereFixedPoints
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveTopos.ExactCompletion.Universal

/-!
# Descent of names in `Eff` (Proposition 38.9)

`PresentationDescent` and `PresentationStack` prove Proposition 38.9 for a regular epimorphism of
a Barr-exact category. `Eff = RT(K₁, K₁)` is Barr exact (`EffectiveTopos.ExactCategory`) and every
epimorphism of a topos is regular (`isRegularEpi_of_epi`). This file states the proposition in
`Eff` for every epimorphism `e : U ↠ X`.

* `Relative.presentationDescent_eff`: **Proposition 38.9 in `Eff`**, one field for each clause
  (`Indexed.PresStack.PresentationDescent`);
* `Relative.presGroupoids_isStack_eff`: the groupoids of presentations and invertible
  translations of `Eff` form a stack for the epimorphism coverage, whose covering families are the
  single epimorphisms (`Relative.mem_epiCoverage_eff`).
-/

noncomputable section

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Indexed Indexed.PresStack

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- Every epimorphism of `Eff` is regular. -/
theorem isRegularEpi_eff {U X : RealizabilityObject.{0, v} K₁} (e : U ⟶ X) [Epi e] :
    IsRegularEpi e :=
  isRegularEpi_of_epi (truthRepresentation.{0, v} (p := K₁)) e

/-- **Proposition 38.9 in `Eff`**: for every epimorphism `e : U ↠ X` of `Eff`, pullback identifies
`Eff/X` and `Pres(Eff)_X` with the (presentations with) descent data along `e`, finite diagrams,
interpretation maps and partial domain–value spans descend with their equations, and the
presentation groupoids have effective descent along `e`. -/
theorem presentationDescent_eff {U X : RealizabilityObject.{0, v} K₁} (e : U ⟶ X) [Epi e] :
    have := isRegularEpi_eff e
    PresentationDescent e :=
  have := isRegularEpi_eff e
  presentationDescent e

/-- The covering families of the epimorphism coverage of `Eff` are the single epimorphisms. -/
theorem mem_epiCoverage_eff {X : RealizabilityObject.{0, v} K₁} (R : Presieve X) :
    R ∈ (epiCoverage (RealizabilityObject.{0, v} K₁)).coverings X ↔
      ∃ (U : RealizabilityObject.{0, v} K₁) (e : U ⟶ X), Epi e ∧ R = Presieve.singleton e := by
  constructor
  · rintro ⟨U, e, he, rfl⟩
    exact ⟨U, e, inferInstance, rfl⟩
  · rintro ⟨U, e, he, rfl⟩
    exact ⟨U, e, isRegularEpi_eff e, rfl⟩

/-- **Proposition 38.9 in `Eff`, stack clause**: the groupoids of presentations and invertible
translations form a stack for the epimorphism coverage. -/
theorem presGroupoids_isStack_eff :
    IsStackForCoverage (presGroupoids (RealizabilityObject.{0, v} K₁))
      (epiCoverage (RealizabilityObject.{0, v} K₁)) :=
  presGroupoids_isStack

end EffectiveDomainTheory.Relative
