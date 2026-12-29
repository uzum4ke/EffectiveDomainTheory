import EffectiveTopos.Topos.Partiality.NumericalPartiality
import EffectiveDomainTheory.Programs.RelativeEnhancement

/-!
# Application and represented partial domains (Proposition 40.10)

Proposition 40.10: "Raw application `K₁ × K₁ ⇀ K₁` has a `Σ`-classified domain in `Eff`: bounded
universal simulation gives its finite-hit stream. For a presented semantic operation, its
implemented domain is the pullback of that operation's domain, and its value must satisfy the
target interpretation equation." *Proof.* "(i) For indices `e, n`, let the `s`th bit record whether
universal execution of `e` on `n` halts within `s` steps. Bounded simulation is primitive recursive
and its hit support is exactly defined application. (ii) The second assertion follows by pulling
back the domain mono and lifting the value map on the hit assembly, as in Theorem 38.21. A raw
fixed-point index therefore supplies the displayed application equation, while validity as a name
in a particular presentation is established by its interpretation and domain equations."

## Raw application

`K₁` is presented natively by finite-table machines: application is `e · n ≃ universal e n`
(upstream `nativeAlgebra_app`), and `universalPartial : N × N ⇀ N` is raw application in `Eff`
(upstream `NumericalPartiality`).

* `haltingStreams_bits`: the `s`th bit of the stream of `(e, n)` records whether the bounded
  interpreter `simulate e s n` halts within `s` steps; `primrec_haltingBits`: **bounded simulation
  is primitive recursive**.
* `hit_haltingStreams`: **its hit support is exactly defined application**.
* `rawApplication_domain`: **the domain of raw application is `Σ`-classified, by the finite-hit
  stream of bounded universal simulation**: the extent of `universalPartial` is the composite of
  that stream family with the presentation `presentStream` of `Σ` by streams.

## Represented partial domains

* `Relative.implemented_domain`: **for a presented semantic operation `U : X ⇀ Y`, a partial
  implementation `u : N ⇀ D` exists; its implemented domain is the pullback `q*(dom U)` of the
  operation's domain, and its value satisfies the interpretation equation** (Theorem 39.1 (2) and
  (38.4): `Relative.exists_adequate`, `adequate_iff`).
* `domainOf_eq_of_adequate`, `domainOf_eq_of_adequate₂`: **the specified domain is kept separate
  from raw convergence**: the domain of any implementation is fixed by the operation and the
  presentation of its inputs, and two implementations of one operation have the same domain,
  whatever their trackers do on other names.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Partiality EffectiveTopos.Computability
open EffectiveTopos.Computability.TuringMachine EffectiveTopos.RealizabilityObject

/-! ## Raw application -/

/-- The `s`th bit of the stream of `(e, n)` records whether universal execution of `e` on `n`
halts within `s` steps. -/
theorem haltingStreams_bits (e n s : ℕ) :
    ((haltingStreams.{v} (ULift.up e, ULift.up n)) (ULift.up s)).down = (simulate e s n).isSome :=
  haltingStreams_bit.{v} e n s

/-- **Bounded simulation is primitive recursive.** -/
theorem primrec_haltingBits :
    Primrec fun z : ℕ × ℕ × ℕ => (simulate z.1 z.2.1 z.2.2).isSome :=
  Primrec.option_isSome.comp simulate_primrec

/-- **The hit support of bounded simulation is exactly defined application** `e · n ≃ universal e n`
of `K₁`. -/
theorem hit_haltingStreams (e n : ℕ) :
    (∃ s : ℕ, ((haltingStreams.{v} (ULift.up e, ULift.up n)) (ULift.up s)).down = true) ↔
      (nativeAlgebra.app e n).Dom := by
  rw [nativeAlgebra_app]
  exact haltingStreams_positive.{v} e n

/-- **Proposition 40.10, first sentence**: raw application `K₁ × K₁ ⇀ K₁` has a `Σ`-classified
domain in `Eff`, and bounded universal simulation gives its finite-hit stream. The extent of raw
application is the stream family `haltingStreams` presented in `Σ`. -/
theorem rawApplication_domain :
    universalPartial.{v} ≫ liftExtent rosoliniDominance _ =
      (Assembly.productComparisonIso Assembly.naturalNumbers.{v} Assembly.naturalNumbers).inv ≫
        Assembly.quotientMap haltingStreams.{v} ≫ presentStream :=
  universalPartial_domain

/-- The domain of raw application, classified by the finite-hit stream: on the assembly of pairs,
its classifier is convergence of native application. -/
theorem rawApplication_classifies :
    (Assembly.productComparisonIso Assembly.naturalNumbers.{v} Assembly.naturalNumbers).hom ≫
        universalPartial.{v} ≫ liftExtent rosoliniDominance _ ≫ semidecidableTruth.arrow =
      truthFunction (fun x : Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers =>
        ULift.up {_r | (nativeAlgebra.app x.1.down x.2.down).Dom}) := by
  rw [← Category.assoc universalPartial, universalPartial_domain, nativeAlgebra_app]
  exact halting_classifies

/-! ## Represented partial domains -/

section Generic

variable {C : Type w} [Category.{w'} C] [Regular C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {hD : IsDominance ρ σ}
variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {N A D D' Y : C}

/-- **The implemented domain is the pullback of the operation's domain.** -/
theorem domainOf_eq_of_adequate {q : N ⟶ A} {r : D ⟶ Y} {U : A ⟶ (L Y).obj}
    {f : N ⟶ (L D).obj} (h : Adequate hD L q r U f) :
    domainOf L f = (Subobject.pullback q).obj (domainOf L U) :=
  (adequate_iff.mp h).1

/-- **The specified domain is kept separate from raw convergence**: two implementations of one
operation at one presentation of its inputs have the same domain. -/
theorem domainOf_eq_of_adequate₂ {q : N ⟶ A} {r : D ⟶ Y} {r' : D' ⟶ Y} {U : A ⟶ (L Y).obj}
    {f : N ⟶ (L D).obj} {f' : N ⟶ (L D').obj} (h : Adequate hD L q r U f)
    (h' : Adequate hD L q r' U f') : domainOf L f = domainOf L f' :=
  (domainOf_eq_of_adequate h).trans (domainOf_eq_of_adequate h').symm

end Generic

namespace Relative

variable {A : Type u} {p : RelativePCA A}
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Proposition 40.10, second sentence.** Let `q : N → X` have projective source and `r : D ↠ Y`
be a cover. A presented semantic operation `U : X ⇀ Y` has an implementation `f : N ⇀ D`. Its
implemented domain is the pullback of the operation's domain, and its value satisfies the target
interpretation equation `r(f(n)) = U(q(n))`. -/
theorem implemented_domain {N X D Y : RealizabilityObject.{u, max u v} p}
    (hN : RegularProjective N) (q : N ⟶ X) (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (L Y).obj) :
    ∃ f : N ⟶ (L D).obj, Adequate rosoliniDominance L q r U f ∧
      domainOf L f = (Subobject.pullback q).obj (domainOf L U) ∧
      ∀ ⦃W : RealizabilityObject.{u, max u v} p⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y),
        n ≫ f = d ≫ (L D).defined → (n ≫ q) ≫ U = y ≫ (L Y).defined → d ≫ r = y := by
  obtain ⟨f, hf⟩ := exists_adequate L hN q r U
  exact ⟨f, hf, adequate_iff.mp hf⟩

end Relative

end EffectiveDomainTheory
