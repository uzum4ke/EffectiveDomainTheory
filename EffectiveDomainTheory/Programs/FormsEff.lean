import EffectiveDomainTheory.Programs.SignatureForms
import EffectiveDomainTheory.Programs.DescentEff

/-!
# Forms of a naming system in `Eff` (Proposition 38.10)

`PresentationForms` and `SignatureForms` prove Proposition 38.10 in a topos: for a presentation
`q : C ↠ X`, the internal group `G = Aut_X(C)` classifies the locally isomorphic forms of `C`, and
for a displayed finite implemented signature the automorphism group of its whole diagram classifies
the forms of the signature. `Eff = RT(K₁, K₁)` is a topos: it is Barr exact, cartesian closed, and
its truth values represent subobjects (`truthRepresentation`). Every epimorphism of `Eff` is
regular (`isRegularEpi_eff`).

* `Relative.formsClassification_eff`: **Proposition 38.10 in `Eff`**, one field for each clause
  (`Forms.FormsClassification`), for every presentation `C ↠ X` of `Eff`.
-/

noncomputable section

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Forms

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **Proposition 38.10 in `Eff`**: for every presentation `q : C ↠ X` of `Eff`, the internal group
`Aut_X(C)` classifies the locally isomorphic forms of `C`. The groupoid of forms is equivalent to
the groupoid of right `Aut_X(C)`-torsors, by `T ↦ C_T = T ×^G C`. For every displayed finite
implemented signature over `X`, the automorphism group of its whole diagram classifies its forms,
with the partial domains and interpretation maps. -/
theorem formsClassification_eff {X : RealizabilityObject.{0, v} K₁} (C : Over X) [Epi C.hom] :
    have := isRegularEpi_eff C.hom
    FormsClassification (truthRepresentation.{0, v} (p := K₁)) C :=
  have := isRegularEpi_eff C.hom
  formsClassification _ C

end EffectiveDomainTheory.Relative
