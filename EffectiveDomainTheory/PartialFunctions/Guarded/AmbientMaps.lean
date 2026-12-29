import EffectiveDomainTheory.PartialFunctions.SyntheticContinuity
import EffectiveDomainTheory.PartialFunctions.Guarded.Realization
import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixAlgebras

/-!
# The test calculation for ambient maps (§36, before Proposition 36.9)

Let `Z` be an algebra of `JΣ` and `Y` an algebra whose order is a domain, for instance a finite
product of `P`, `W`, `Σ` and `1`. Let `f : Z → Y` be an ambient map, possibly with a parameter.

* `isOmegaCpo_algebra`: the order of an algebra has the suprema of increasing
  sequences.
* `ModelPrinciples.isMonotoneOver`: **every ambient map `f : Z → Y` is monotone**, by the tests
  `b ≤ -`.
* `ModelPrinciples.historyMap_realizes`: **`f s_Z = s_Y Φ(Hist f)`**, that is, `Hist f` realizes
  every ambient `f`.
* `ModelPrinciples.lastOutput_monotone`, `ModelPrinciples.lastOutput_preserves_sup`: in particular
  **every last output map `C_n X → Y` is monotone and preserves the constructed sequential
  suprema**, internally with `n` as a parameter: the map is defined on the algebra `Σ_n C_n X`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis NumeralObject
open InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

/-- **The order of an algebra of `JΣ` has the suprema of increasing sequences.** -/
theorem isOmegaCpo_algebra (hN : Overt ρ σ 𝒩.N) (K : (Admitted.submonad ρ σ).Algebra) :
    𝒩.IsOmegaCpo K.A where
  separated := (Admitted.submonad ρ σ).algebra_separated K
  exists_sup _ _ ha := ⟨_, algebraSup_isChainSup hN ha⟩

namespace ModelPrinciples

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩)
variable {Z Y : (Admitted.submonad ρ σ).Algebra} (hY : 𝒩.IsDomain Y.A)
include hM hY

/-- **Every ambient map from an algebra to a domain is monotone.** -/
theorem isMonotoneOver (f : Z.A.carrier ⊗ X ⟶ Y.A.carrier) :
    IsMonotoneOver (D := Z.A) (E := Y.A) f := fun _ _ _ x h =>
  hM.monotone (isOmegaCpo_algebra hM.overt Z) hY f h x

/-- **`f s_Z = s_Y Φ(Hist f)`** for every ambient `f : Z → Y`. -/
theorem historyMap_realizes (f : Z.A.carrier ⊗ X ⟶ Y.A.carrier) :
    Realizes (historySup X hM.overt Z) (historySup X hM.overt Y)
      (historyMap f (hM.isMonotoneOver hY f)) f :=
  InverseDiagram.historyMap_realizes (historySup_isSup hM.overt Z) (historySup_isSup hM.overt Y)
    ((Admitted.submonad ρ σ).algebra_separated Y) f _ fun _ _ _ x ha hs =>
      (hM.preserves_sup (isOmegaCpo_algebra hM.overt Z) hY f ha hs x).2

variable (A : Causal X 𝒩 Z.A Y.A)

/-- The last output map is monotone in the prefix. -/
theorem lastOutput_monotone {w w' : T ⟶ 𝒩.Prefix Z.A} (h : (𝒩.prefixOrder Z.A).relates w w')
    (x : T ⟶ X) : Y.A.relates (lastOutput A w x) (lastOutput A w' x) := by
  have h' : (𝒩.prefixAlgebra Z).A.relates w w' := h
  have k := hM.monotone (isOmegaCpo_algebra hM.overt (𝒩.prefixAlgebra Z)) hY
    (lastOutput A (fst (𝒩.Prefix Z.A) X) (snd _ _)) h' x
  have e : ∀ v : T ⟶ 𝒩.Prefix Z.A,
      lift v x ≫ lastOutput A (fst (𝒩.Prefix Z.A) X) (snd _ _) = lastOutput A v x := fun v => by
    rw [comp_lastOutput, lift_fst, lift_snd]
  exact (iff_of_eq (congrArg₂ Y.A.relates (e w) (e w'))).mp k

/-- **Every last output map preserves the constructed sequential suprema** of prefixes, internally
with the length as a parameter. -/
theorem lastOutput_preserves_sup {a : 𝒩.N ⊗ T ⟶ 𝒩.Prefix Z.A}
    (ha : 𝒩.IsIncreasing (𝒩.prefixOrder Z.A) a) {w : T ⟶ 𝒩.Prefix Z.A}
    (hw : 𝒩.IsChainSup (𝒩.prefixOrder Z.A) a w) (x : T ⟶ X) :
    𝒩.IsIncreasing Y.A (lastOutput A a (snd _ _ ≫ x)) ∧
      𝒩.IsChainSup Y.A (lastOutput A a (snd _ _ ≫ x)) (lastOutput A w x) := by
  have k := hM.preserves_sup (isOmegaCpo_algebra hM.overt (𝒩.prefixAlgebra Z)) hY
    (lastOutput A (fst (𝒩.Prefix Z.A) X) (snd _ _)) (a := a) (s := w) ha hw x
  have e : ∀ {S : C} (v : S ⟶ 𝒩.Prefix Z.A) (y : S ⟶ X),
      lift v y ≫ lastOutput A (fst (𝒩.Prefix Z.A) X) (snd _ _) = lastOutput A v y := fun v y => by
    rw [comp_lastOutput, lift_fst, lift_snd]
  have e₁ := e a (snd _ _ ≫ x)
  have e₂ := e w x
  exact ⟨(iff_of_eq (congrArg (𝒩.IsIncreasing Y.A) e₁)).mp k.1,
    (iff_of_eq (congrArg₂ (𝒩.IsChainSup Y.A) e₁ e₂)).mp k.2⟩

end ModelPrinciples

end EffectiveDomainTheory
