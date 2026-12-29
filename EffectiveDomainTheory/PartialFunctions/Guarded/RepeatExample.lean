import EffectiveDomainTheory.PartialFunctions.Guarded.ComputationShapes
import EffectiveDomainTheory.PartialFunctions.Guarded.GreatestRealization
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveDomainTheory.Realizers.RelativeLifting

/-!
# A causal map which realizes nothing (after Proposition 36.9)

* `InverseDiagram.repeatFirst` is the causal map on `Hist D` which repeats the first entry forever.
* On the constant history `ā` its eventual output is `a` (`InverseDiagram.repeatFirst_eventual`),
  and on `d_1(a)` it is bottom (`InverseDiagram.repeatFirst_delayed`).
* **For finite graphs it fails the delay test of Proposition 36.9 on a singleton disclosed at stage
  one** (`ModelPrinciples.repeatFirst_fails_delay_test`): the test at `{(n, m)}` holds only over a
  degenerate context.
* **So it does not realize its eventual output**, nor any other map
  (`ModelPrinciples.not_realizes_repeatFirst`). In `Eff` this holds for `P ≅ JΣ(Γ_fin)`
  (`Relative.repeatFirst_realizes_nothing_eff`).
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
variable {S T X : C} {𝒩 : NumeralObject C} {D : OmegaCat ρ}

namespace InverseDiagram

variable (X 𝒩 D) in
/-- **The causal map on `Hist D` which repeats the first entry forever.** -/
def repeatFirst : Causal X 𝒩 D D :=
  causalOf (entry (fst (𝒩.Prefix D) X) (𝒩.zeroAt _)) fun T w w' m x h => by
    have k := h.entry (𝟙 T) (𝒩.zeroAt T) (𝒩.zero_le _)
    rw [Category.id_comp, Category.id_comp] at k
    rw [comp_entry, comp_entry, lift_fst, lift_fst, comp_zeroAt, comp_zeroAt, k]
    exact D.refl _

theorem lastOutput_repeatFirst (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    lastOutput (repeatFirst X 𝒩 D) w x = entry w (𝒩.zeroAt T) := by
  rw [repeatFirst, lastOutput_causalOf, comp_entry, lift_fst, comp_zeroAt]

/-- Every output is the first input. -/
theorem term_repeatFirst (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (repeatFirst X 𝒩 D)) n = term φ (𝒩.zeroAt T) := by
  rw [term_onComplete, lastOutput_repeatFirst, entry_upTo φ (𝒩.zero_le n)]

variable {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s) (sep : D.IsSeparated)
include hs sep

theorem repeatFirst_sup (φ : T ⟶ Complete X 𝒩 D) :
    φ ≫ onComplete (repeatFirst X 𝒩 D) ≫ s = term φ (𝒩.zeroAt T) := by
  rw [← Category.assoc]
  refine hs.eq_of_term sep _ _ (𝒩.zeroAt T) ?_ fun S e n => ?_
  · rw [term_repeatFirst]
    exact D.refl _
  · have k := term_repeatFirst (e ≫ φ) n
    rw [Category.assoc] at k
    rw [k, comp_term, comp_zeroAt]
    exact D.refl _

/-- `E(A)(a) = a`. -/
theorem repeatFirst_eventual (a : T ⟶ D.carrier) (x : T ⟶ X) :
    lift a x ≫ eventual s (repeatFirst X 𝒩 D) = a := by
  rw [eventual, ← Category.assoc, repeatFirst_sup hs sep, constantHistory_term]

/-- `s(A(d_1(a))) = ⊥`. -/
theorem repeatFirst_delayed {b : 𝟙_ C ⟶ D.carrier}
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a) (a : T ⟶ D.carrier)
    (x : T ⟶ X) : (lift (lift (𝒩.zeroAt T ≫ 𝒩.succ) a) x ≫ delayed hb) ≫
      onComplete (repeatFirst X 𝒩 D) ≫ s = toUnit T ≫ b := by
  rw [repeatFirst_sup hs sep]
  have k := (isDelayed_delayed (X := X) hb (𝒩.zeroAt T ≫ 𝒩.succ) a x).before (𝟙 T) (𝒩.zeroAt T)
    (by rw [Category.id_comp]; exact 𝒩.lt_succ_self _)
  rwa [Category.id_comp] at k

end InverseDiagram

namespace ModelPrinciples

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩)
variable {Z : (Admitted.submonad ρ σ).Algebra}
variable (φ : (Admitted.submonad ρ σ).obj (FiniteGraph.obj ρ 𝒩) ≅ Z.A) {b : 𝟙_ C ⟶ Z.A.carrier}
variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ Z.A.carrier), Z.A.relates (toUnit T ≫ b) a)
include φ

omit [HasFiniteCoproducts C] in
/-- **On histories of graphs the map which repeats the first graph forever fails the delay test on a
singleton disclosed at stage one**: the test at `{q}` holds only over a degenerate context. -/
theorem repeatFirst_fails_delay_test (q : T ⟶ 𝒩.N ⊗ 𝒩.N) (x : T ⟶ X)
    (h : (lift (lift (𝒩.zeroAt T ≫ 𝒩.succ) ((q ≫ FiniteGraph.single 𝒩) ≫
        ((Admitted.submonad ρ σ).unit _ ≫ φ.hom).arrow)) x ≫ delayed hb) ≫
          onComplete (repeatFirst X 𝒩 Z.A) ≫ historySup X hM.overt Z =
      lift ((q ≫ FiniteGraph.single 𝒩) ≫ ((Admitted.submonad ρ σ).unit _ ≫ φ.hom).arrow) x ≫
        eventual (historySup X hM.overt Z) (repeatFirst X 𝒩 Z.A)) : Truth.Degenerate ρ T := by
  have hs := historySup_isSup (X := X) hM.overt Z
  have sep := (Admitted.submonad ρ σ).algebra_separated Z
  rw [repeatFirst_delayed hs sep hb, repeatFirst_eventual hs sep] at h
  let u := ((Admitted.submonad ρ σ).unit (FiniteGraph.obj ρ 𝒩) ≫ φ.hom).arrow
  have h₁ : Z.A.relates ((q ≫ FiniteGraph.single 𝒩) ≫ u)
      ((toUnit T ≫ FiniteGraph.empty ρ 𝒩) ≫ u) := by
    rw [← h]
    exact hb _
  have h₂ := φ.inv.map_rel h₁
  have e : u ≫ φ.inv.arrow = ((Admitted.submonad ρ σ).unit (FiniteGraph.obj ρ 𝒩)).arrow := by
    have k := congrArg OmegaFunctor.arrow
      (show ((Admitted.submonad ρ σ).unit (FiniteGraph.obj ρ 𝒩) ≫ φ.hom) ≫ φ.inv = _ by
        rw [Category.assoc, φ.hom_inv_id, Category.comp_id])
    exact k
  rw [Category.assoc _ u, Category.assoc _ u, e, IdealSubmonad.unit_relates,
    IdealSubmonad.mem_unit] at h₂
  have h₃ := (FiniteGraph.relates_iff 𝒩 _ _).mp h₂ (𝟙 T) q (by
    rw [Category.id_comp, Category.assoc, FiniteGraph.mem_single_iff])
  rw [Category.id_comp, Category.assoc, FiniteGraph.mem_empty_iff] at h₃
  exact h₃

omit [HasFiniteCoproducts C] in
include hb in
/-- **The map which repeats the first graph forever realizes no map** over a nondegenerate
object. -/
theorem not_realizes_repeatFirst (q : T ⟶ 𝒩.N ⊗ 𝒩.N) (x : T ⟶ X)
    (hT : ¬ Truth.Degenerate ρ T) (F : Z.A.carrier ⊗ X ⟶ Z.A.carrier) :
    ¬ Realizes (historySup X hM.overt Z) (historySup X hM.overt Z) (repeatFirst X 𝒩 Z.A) F := by
  intro h
  have hs := historySup_isSup (X := X) hM.overt Z
  have sep := (Admitted.submonad ρ σ).algebra_separated Z
  have hF : F = eventual (historySup X hM.overt Z) (repeatFirst X 𝒩 Z.A) := h.eq hs sep
  refine hT (hM.repeatFirst_fails_delay_test φ hb q x ?_)
  have hd := isDelayed_delayed (X := X) hb (𝒩.zeroAt T ≫ 𝒩.succ)
    ((q ≫ FiniteGraph.single 𝒩) ≫ ((Admitted.submonad ρ σ).unit _ ≫ φ.hom).arrow) x
  rw [realizes_iff_at.mp h, hd.base, hd.sup hs sep hb, ← hF]

omit φ

variable (ρ σ 𝒩) in
/-- The algebra `JΣ(Γ_fin) ≅ P`. -/
abbrev graphAlgebra : (Admitted.submonad ρ σ).Algebra :=
  (Admitted.submonad ρ σ).monad.free.obj (FiniteGraph.obj ρ 𝒩)

omit [HasFiniteCoproducts C] in
/-- `P ≅ JΣ(Γ_fin)` has a least element, the principal ideal of the empty graph. -/
theorem graphAlgebra_bottom (a : T ⟶ (graphAlgebra ρ σ 𝒩).A.carrier) :
    (graphAlgebra ρ σ 𝒩).A.relates (toUnit T ≫ leastGenerator ρ 𝒩 .graphs ≫
      ((Admitted.submonad ρ σ).unit (generators ρ 𝒩 .graphs)).arrow) a :=
  leastGenerator_principal ρ σ 𝒩 .graphs a

omit [HasFiniteCoproducts C] in
include hM in
/-- **The causal map on `Hist P` which repeats the first graph forever realizes no internal map
`P → P`**, in a nondegenerate topos. -/
theorem repeatFirst_realizes_nothing (h₀ : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ ∃ F : (graphAlgebra ρ σ 𝒩).A.carrier ⊗ 𝟙_ C ⟶ (graphAlgebra ρ σ 𝒩).A.carrier,
      Realizes (historySup (𝟙_ C) hM.overt (graphAlgebra ρ σ 𝒩))
        (historySup (𝟙_ C) hM.overt (graphAlgebra ρ σ 𝒩))
        (repeatFirst (𝟙_ C) 𝒩 (graphAlgebra ρ σ 𝒩).A) F := by
  rintro ⟨F, hF⟩
  exact hM.not_realizes_repeatFirst (Z := graphAlgebra ρ σ 𝒩) (Iso.refl _)
    (fun _ a => graphAlgebra_bottom a) (lift 𝒩.zero 𝒩.zero) (𝟙 _) h₀ F hF

end ModelPrinciples

/-! ## The example in `Eff` -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject ModelPrinciples

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **In `Eff` the causal map on `Hist P` which repeats the first graph forever realizes no internal
map `P → P`.** -/
theorem repeatFirst_realizes_nothing_eff :
    ¬ ∃ F, Realizes
      (historySup (𝟙_ (RealizabilityObject.{0, v} K₁)) NativeComparison.modelPrinciples.{v}.overt
        (graphAlgebra _ _ (modelNumerals.{0, v} K₁)))
      (historySup _ NativeComparison.modelPrinciples.{v}.overt
        (graphAlgebra _ _ (modelNumerals.{0, v} K₁)))
      (repeatFirst _ _ _) F :=
  NativeComparison.modelPrinciples.{v}.repeatFirst_realizes_nothing not_degenerate_tensorUnit

end Relative

end EffectiveDomainTheory
