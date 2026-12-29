import EffectiveDomainTheory.Semidecidability.ChoiceFreeCovers
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# Choice-free proofs for the numerals, the bits and `Σ` of `Eff` (§2, §4)

Upstream builds the numerals, the bits and `Σ` of `Eff` with its own names, which are raw numbers.
It proves their universal properties and the closure laws of `Σ` by lifting through a partitioned
presentation, which selects a name for each element. This file proves the same propositions without
that selection:

* `ChoiceFree.natural_recursion_exists`: recursion on the numerals of `Eff`. The start and the step
  lift through the clique cover, which is modest, and `Assembly.naturalRec` iterates the lifted
  step.
* `ChoiceFree.native_exists_bitCases`: definition by cases on the bits of `Eff`.
* `ChoiceFree.native_rosoliniDominance`: `Σ` is a dominance in `Eff`. The closure laws are those of
  relative realizability, transported along `NativeComparison.sigmaTruth_native`.

[`scripts/ChoiceWalk.lean`](../../scripts/ChoiceWalk.lean) follows these proofs in place of the
upstream ones.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative.ChoiceFree

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- Recursion on the numerals of `Eff`, without external choice. -/
theorem natural_recursion_exists (X : NativeExactCompletion.{v})
    (z : naturalOne.{v} ⟶ X) (s : X ⟶ X) :
    ∃ f : naturalNumbers.{v} ⟶ X, naturalZero ≫ f = z ∧ naturalSucc ≫ f = f ≫ s := by
  obtain ⟨E⟩ := nonempty_equalityPrograms X
  obtain ⟨a, ha⟩ := exists_cliqueLift E z
  obtain ⟨b, hb⟩ := exists_cliqueLift E (cliqueMap E ≫ s)
  let r := Assembly.naturalRec a b
  refine ⟨Assembly.quotientMap r ≫ cliqueMap E, ?_, ?_⟩
  · rw [← Category.assoc]
    change (Assembly.embedding.map Assembly.naturalZero ≫ Assembly.embedding.map r) ≫ _ = _
    rw [← Assembly.embedding.map_comp, Assembly.naturalRec_zero]
    exact ha
  · change Assembly.embedding.map Assembly.naturalSucc ≫
      Assembly.embedding.map r ≫ cliqueMap E = _
    rw [← Category.assoc, ← Assembly.embedding.map_comp, Assembly.naturalRec_succ,
      Assembly.embedding.map_comp, Category.assoc]
    erw [hb]
    rw [Category.assoc]
    rfl

/-- The map of assemblies with the values `x false` and `x true`. Its tracker uses one name of each
of the two values. -/
def nativeBitCases {X : NativeAssembly.{v}} (x : Bool → X) :
    EffectiveTopos.Partiality.bits.{v} ⟶ X where
  toFun b := x b.down
  tracked := by
    obtain ⟨a₀, h₀⟩ := X.inhabited (x false)
    obtain ⟨a₁, h₁⟩ := X.inhabited (x true)
    let chooseTag (n : ℕ) := cond (n == 0) a₀ a₁
    have hc : Computable chooseTag := Computable.cond
      (Primrec.beq.to_comp.comp Computable.id (Computable.const 0))
      (Computable.const _) (Computable.const _)
    obtain ⟨e, he⟩ := (TotalComputableFunction.computable_iff_native_index _).mp hc
    refine ⟨e, trivial, fun a b ha => ⟨chooseTag a, ?_, ?_⟩⟩
    · exact Part.eq_some_iff.mp ((congrFun₂ TuringMachine.nativeAlgebra_app e a).trans (he a))
    · change a = b.down.toNat at ha
      subst a
      rcases b with ⟨_ | _⟩
      exacts [h₀, h₁]

/-- Definition by cases on the bits of `Eff`, without external choice. -/
theorem native_exists_bitCases {Y : NativeExactCompletion.{v}} (y : Bool → (naturalOne.{v} ⟶ Y)) :
    ∃ k : EffectiveTopos.Partiality.bitObject ⟶ Y,
      ∀ b, EffectiveTopos.Partiality.bitPoint b ≫ k = y b := by
  obtain ⟨E⟩ := nonempty_equalityPrograms Y
  have lifts (b : Bool) : ∃ a : cliqueAssembly E,
      elementPoint (cliqueAssembly E) a ≫ cliqueMap E = y b := by
    obtain ⟨f, hf⟩ := exists_cliqueLift E (y b)
    obtain ⟨a, ha⟩ := elementPoint_surjective _ (Assembly.quotientMap f)
    exact ⟨a, by rw [ha]; exact hf⟩
  obtain ⟨x₀, hx₀⟩ := lifts false
  obtain ⟨x₁, hx₁⟩ := lifts true
  let x : Bool → cliqueAssembly E := fun b => Bool.rec x₀ x₁ b
  have hx (b : Bool) : elementPoint _ (x b) ≫ cliqueMap E = y b := by
    cases b
    exacts [hx₀, hx₁]
  refine ⟨Assembly.quotientMap (nativeBitCases x) ≫ cliqueMap E, fun b => ?_⟩
  rw [EffectiveTopos.Partiality.bitPoint, ← Category.assoc, elementPoint_natural]
  exact hx b

/-- `Σ` is a dominance in `Eff`, without external choice. -/
theorem native_rosoliniDominance :
    EffectiveTopos.Partiality.IsDominance truthRepresentation
      EffectiveTopos.Partiality.semidecidableTruth.{v} :=
  NativeComparison.sigmaTruth_native.{v} ▸ rosoliniDominance.{0, v} (p := K₁)

end EffectiveDomainTheory.Relative.ChoiceFree
