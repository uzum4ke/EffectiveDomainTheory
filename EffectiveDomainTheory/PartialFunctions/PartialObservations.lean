import EffectiveDomainTheory.PartialFunctions.PredicateTransformers

/-!
# Substitution of partial observations (Proposition 33.1)

*Proposition 33.1.* For a `Σ`-partial map `f : X ⇀ Y`, the predicate that it returns a value in
`V` is semidecidable and has classifier `x ↦ ∃a:[p(x)] V(u_x(a))`. For a composite `gf`, its output
test is the substitution into `f` of the output test of `g`, with exactly the composite extent
(5.2).

A `Σ`-partial map is classified by `f : X → LY` (Proposition 5.1). Its *output test* at
`V ⊆ Y` is the pullback along `f` of the defined elements with value in `V`,
`f*(∃_η V) = {x | f(x)↓ ∧ f(x) ∈ V}` (`PartialMapClassifier.outputTest`).

* `PartialMapClassifier.factors_outputTest`: `f(x) = η(y)` with `y ∈ V`.
* `PartialMapClassifier.outputTest_eq`: **the displayed classifier**: for the classified span
  `X ↩ p — u → Y` of `f`, the output test is `∃a:[p(x)] V(u_x(a))`, the image along `p` of `u*V`.
* `PartialMapClassifier.admissible_outputTest`, `PartialMapClassifier.outputClassifier`: it is
  semidecidable, with a classifier `X → Σ`.
* `PartialMapClassifier.outputTest_comp`: **the substitution law** for the Kleisli composite
  `gf = f ≫ g^♯`.
* `PartialMapClassifier.outputTest_top`, `PartialMapClassifier.outputTest_comp_top`: at `V = ⊤`
  the output test is the extent, and for `gf` it is exactly the composite extent (5.2),
  `∃a:[p(x)] q(u_x(a))`.
* `Partial.mem_diamondUp_iff_outputTest`: on lifted dcpos, the lifted test `f⋄ U` of a Kleisli map
  is the output test of its partial arrow (comparison with `Partial.mem_diamondUp`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace PartialMapClassifier

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {T U U' W X Y Z : C}
variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- **The output test** of `f : X → LY` at `V ⊆ Y`: `f(x)` is defined with value in `V`. -/
def outputTest (f : X ⟶ (L Y).obj) (V : Subobject Y) : Subobject X :=
  (Subobject.pullback f).obj ((Subobject.«exists» (L Y).defined).obj V)

theorem factors_outputTest (f : X ⟶ (L Y).obj) (V : Subobject Y) (x : T ⟶ X) :
    (outputTest L f V).Factors x ↔ ∃ y : T ⟶ Y, x ≫ f = y ≫ (L Y).defined ∧ V.Factors y := by
  rw [outputTest, Limits.pullback_factors_iff, Subobject.exists_eq_mk_of_mono,
    Subobject.mk_factors_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ≫ V.arrow, ?_, Subobject.factors_comp_arrow a⟩
    exact ha.symm.trans (Category.assoc a V.arrow (L Y).defined).symm
  · rintro ⟨y, hy, hV⟩
    refine ⟨V.factorThru y hV, ?_⟩
    change V.factorThru y hV ≫ V.arrow ≫ (L Y).defined = x ≫ f
    rw [← Category.assoc, Subobject.factorThru_arrow, hy]

/-- **Proposition 33.1, the classifier**: for the classified span `X ↩ p — u → Y` of `f`, the
output test is `x ↦ ∃a:[p(x)] V(u_x(a))`. -/
theorem outputTest_eq {f : X ⟶ (L Y).obj} {p : U ⟶ X} {u : U ⟶ Y}
    (s : IsPullback u p (L Y).defined f) (V : Subobject Y) :
    outputTest L f V = (Subobject.«exists» p).obj ((Subobject.pullback u).obj V) :=
  EffectiveTopos.subobject_exists_beckChevalley s V

/-- **Proposition 33.1**: the output test of a `Σ`-valued observation is semidecidable. -/
theorem admissible_outputTest (D : IsDominance ρ σ) (f : X ⟶ (L Y).obj) {V : Subobject Y}
    (hV : Admissible ρ σ V) : Admissible ρ σ (outputTest L f V) := by
  apply admissible_pullback ρ σ f
  rw [Subobject.exists_eq_mk_of_mono]
  exact D.comp V.arrow (L Y).defined (by rwa [Subobject.mk_arrow]) (L Y).admissible

/-- The classifier `X → Σ` of the output test. -/
def outputClassifier (D : IsDominance ρ σ) (f : X ⟶ (L Y).obj) {V : Subobject Y}
    (hV : Admissible ρ σ V) : X ⟶ (σ : C) :=
  ((admissible_iff_factor ρ σ _).mp (admissible_outputTest L D f hV)).choose

theorem outputClassifier_arrow (D : IsDominance ρ σ) (f : X ⟶ (L Y).obj) {V : Subobject Y}
    (hV : Admissible ρ σ V) :
    outputClassifier L D f hV ≫ σ.arrow = ρ.homEquiv.symm (outputTest L f V) :=
  ((admissible_iff_factor ρ σ _).mp (admissible_outputTest L D f hV)).choose_spec

/-- **Proposition 33.1, the substitution law**: the output test of the composite `gf` is the
output test of `f` at the output test of `g`. -/
theorem outputTest_comp (D : IsDominance ρ σ) (f : X ⟶ (L Y).obj) (g : Y ⟶ (L Z).obj)
    (W : Subobject Z) :
    outputTest L (f ≫ bind D L g) W = outputTest L f (outputTest L g W) := by
  refine eq_of_holds fun T x => ?_
  rw [factors_outputTest, factors_outputTest]
  simp only [factors_outputTest]
  constructor
  · rintro ⟨z, hz, hW⟩
    rw [← Category.assoc, bind_value] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨y, hy, z, hyz, hW⟩
  · rintro ⟨y, hy, z, hyz, hW⟩
    refine ⟨z, ?_, hW⟩
    rw [← Category.assoc, bind_value]
    exact ⟨y, hy, hyz⟩

/-- At the top observation the output test is the extent `∃a:[p(x)] ⊤` of `f`. -/
theorem outputTest_top {f : X ⟶ (L Y).obj} {p : U ⟶ X} {u : U ⟶ Y}
    (s : IsPullback u p (L Y).defined f) :
    outputTest L f ⊤ = (Subobject.«exists» p).obj ⊤ := by
  rw [outputTest_eq L s, Subobject.pullback_top]

/-- **Proposition 33.1, the composite extent**: at the top observation the substitution law reads
`∃a:[p(x)] q(u_x(a))`, the composite extent (5.2) of `gf`, where `f` has extent `p` and value
`u`, and `g` has extent `q`. -/
theorem outputTest_comp_top (D : IsDominance ρ σ) {f : X ⟶ (L Y).obj} {g : Y ⟶ (L Z).obj}
    {p : U ⟶ X} {u : U ⟶ Y} {q : U' ⟶ Y} {w : U' ⟶ Z}
    (s : IsPullback u p (L Y).defined f) (t : IsPullback w q (L Z).defined g) :
    outputTest L (f ≫ bind D L g) ⊤ =
      (Subobject.«exists» p).obj ((Subobject.pullback u).obj ((Subobject.«exists» q).obj ⊤)) := by
  rw [outputTest_comp, outputTest_eq L s, outputTest_top L t]

end PartialMapClassifier

/-! ## Comparison with the lifted test on lifted dcpos -/

namespace Partial

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {D E : ObservedDcpo ρ σ}

open PartialMapClassifier

/-- **Proposition 33.1 against §33.2**: for a Kleisli map `f : D → E⊥` and an upper predicate `U`
with extension `V`, the lifted test `f⋄ U` (`Partial.mem_diamondUp`) is the output test of the
partial arrow of `f` at `V`. -/
theorem mem_diamondUp_iff_outputTest (f : D ⟶ observed E)
    (U : Γ ⟶ (Upper.obj E.dcpo.A).carrier) {V : Subobject E.dcpo.A.carrier}
    (hV : ∀ y : Γ ⟶ E.dcpo.A.carrier, Upper.Mem E.dcpo.A y U ↔ V.Factors y)
    (x : Γ ⟶ D.dcpo.A.carrier) :
    Upper.Mem D.dcpo.A x (U ≫ diamondUp f) ↔
      (outputTest (omegaLift ρ) (partialArrow f) V).Factors x := by
  rw [mem_diamondUp, factors_outputTest]
  exact exists_congr fun y => and_congr_right fun _ => hV y

end Partial

end EffectiveDomainTheory
