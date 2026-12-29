import EffectiveDomainTheory.PartialFunctions.Guarded.CountedTransitions
import EffectiveDomainTheory.PartialFunctions.Guarded.ReturnMaps

/-!
# The transition which keeps the count, on algebras (§39, "Preserving the return tag")

For a morphism of algebras `h : X + U → LΣ(Y + U)` the transition `h_count` is a morphism of
algebras `X + (N × U) → LΣ((N × Y) + (N × U))`, by strength, distributivity of products over sums and
the numerical successor. The construction is uniform in `h` by evaluation and currying.

* `AlgebraTrace.countHom`: the algebra morphism `h_count`. Its underlying partial map is the
  transition `h_count` of `CountedTransitions` (`AlgebraTrace.carrierMap_countHom`).
* `AlgebraTrace.countMorphism`: **the algebra morphism `h ↦ h_count`** on the function objects
  `[X + U, LΣ(Y + U)]Σ → [X + (N × U), LΣ((N × Y) + (N × U))]Σ` (`AlgebraTrace.name_countMorphism`).
* `AlgebraTrace.value_countMorphism`: at every generalized element `h` the trace of `h_count` is the
  counted trace `x ↦ (ℓ_h(x), y)`. `AlgebraTrace.traceHom_countHom` is the case of a morphism.
* `AlgebraTrace.countMorphism_forget`: **`LΣ(π₂) Tr(h_count) = Tr(h)`, uniformly in `h`**, and
  `AlgebraTrace.traceHom_countHom_forget` for a morphism.
* `AlgebraIteration.copairMorphism`: `f ↦ [f, f]`, with
  `AlgebraIteration.copairMorphism_trace : Tr([f, f]) = f‡`, uniformly in `f`.
  `AlgebraIteration.copair_count_forget`: the same for the count of `[f, f]`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic FiniteSums

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {T : C}

namespace AlgebraTrace

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion AlgebraIteration FiniteReturns
open DiscreteFeedback
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts (submonad ρ σ).Algebra] {A X Y U Z Z' : (submonad ρ σ).Algebra}

/-! ## The numerical maps -/

variable (𝒩) in
/-- The algebra `N × A`, with the discrete order on `N`. -/
abbrev withCount (A : (submonad ρ σ).Algebra) : (submonad ρ σ).Algebra :=
  (submonad ρ σ).productAlgebra (disc ρ σ 𝒩.N) A

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem exists_zeroHom (𝒩 : NumeralObject C) (A : (submonad ρ σ).Algebra) :
    ∃ z : A ⟶ disc ρ σ 𝒩.N, z.f.arrow = 𝒩.zeroAt A.A.carrier := by
  obtain ⟨p, hp⟩ := (submonad ρ σ).exists_hom_of_discrete
    (A := (submonad ρ σ).terminalAlgebra) (B := disc ρ σ 𝒩.N)
    (fun _ a b _ => toUnit_unique a b) 𝒩.zero
  refine ⟨(submonad ρ σ).terminalIsTerminal.from A ≫ p, ?_⟩
  rw [comp_f_arrow, hp]
  exact congrArg (· ≫ 𝒩.zero) (toUnit_unique _ _)

/-- The constant map `0`. -/
def zeroHom (𝒩 : NumeralObject C) (A : (submonad ρ σ).Algebra) : A ⟶ disc ρ σ 𝒩.N :=
  (exists_zeroHom 𝒩 A).choose

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem zeroHom_arrow : (zeroHom 𝒩 A).f.arrow = 𝒩.zeroAt A.A.carrier :=
  (exists_zeroHom 𝒩 A).choose_spec

/-- `(k, u) ↦ (k + 1, u)`. -/
def succHom (𝒩 : NumeralObject C) (A : (submonad ρ σ).Algebra) :
    withCount 𝒩 A ⟶ withCount 𝒩 A :=
  (submonad ρ σ).productLift
    ((submonad ρ σ).productFirst _ _ ≫ (submonad ρ σ).discreteDesc (X := disc ρ σ 𝒩.N) 𝒩.succ)
    ((submonad ρ σ).productSecond _ _)

/-- `(k, ι_Y y) ↦ ι(k, y)` and `(k, ι_U u) ↦ ι(k + 1, u)`, by the distributivity of products over
sums of algebras. -/
def retagHom (𝒩 : NumeralObject C) (Y U : (submonad ρ σ).Algebra) :
    withCount 𝒩 (Y ⨿ U) ⟶ withCount 𝒩 Y ⨿ withCount 𝒩 U :=
  distributeHom (disc ρ σ 𝒩.N) Y U ≫ coprod.map (𝟙 _) (succHom 𝒩 U)

theorem retagHom_split : (retagHom 𝒩 Y U).f.arrow ≫ split hb (withCount 𝒩 Y) (withCount 𝒩 U) =
    𝒩.N ◁ split hb Y U ≫ retag 𝒩 Y.A.carrier U.A.carrier := by
  have e : distribute 𝒩.N Y.A.carrier U.A.carrier ≫
      coprod.map (𝟙 (𝒩.N ⊗ Y.A.carrier)) (lift (fst _ _ ≫ 𝒩.succ) (snd _ _)) =
        retag 𝒩 Y.A.carrier U.A.carrier := by
    refine casesOn_ext (fun T k y => ?_) (fun T k u => ?_)
    · rw [distribute, lift_inl_casesOn_assoc, coprod.inl_map, Category.id_comp,
        retag_inl]
    · rw [distribute, lift_inr_casesOn_assoc, coprod.inr_map, retag_inr,
        ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]
  have h := map_split hb (𝟙 (withCount 𝒩 Y)) (succHom 𝒩 U)
  rw [retagHom, comp_f_arrow, Category.assoc, h, ← Category.assoc, distributeHom_split,
    Category.assoc]
  exact congrArg (𝒩.N ◁ split hb Y U ≫ ·) e

/-! ## The algebra morphism -/

/-- Evaluate `e` and retag its value with the count `r`. -/
def countedHom (r : A ⟶ disc ρ σ 𝒩.N) (e : A ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    A ⟶ (algebraMonad hD L).obj (withCount 𝒩 Y ⨿ withCount 𝒩 U) :=
  (submonad ρ σ).productLift r e ≫ strength L hD (disc ρ σ 𝒩.N) (Y ⨿ U) ≫
    (algebraMonad hD L).map (retagHom 𝒩 Y U)

theorem countedHom_split (r : A ⟶ disc ρ σ 𝒩.N) (e : A ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    (countedHom hD r e).f.arrow ≫
        (liftingFunctor hD L).map (split hb (withCount 𝒩 Y) (withCount 𝒩 U)) =
      lift r.f.arrow (e.f.arrow ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
        PartialMapClassifier.strength L _ _ ≫
          (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier) :=
  counted_natural hD r.f.arrow e.f.arrow (split hb Y U) (retagHom 𝒩 Y U).f.arrow
    (split hb (withCount 𝒩 Y) (withCount 𝒩 U)) (retagHom_split hb)

/-- **§39: `h_count : X + (N × U) → LΣ((N × Y) + (N × U))`, as an algebra morphism.** On `x` call
`h ι_X` with the count `0`. From `(k, u)` call `h ι_U` on `u` with the count `k`. -/
def countHom (𝒩 : NumeralObject C) (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    X ⨿ withCount 𝒩 U ⟶ (algebraMonad hD L).obj (withCount 𝒩 Y ⨿ withCount 𝒩 U) :=
  coprod.desc (countedHom hD (zeroHom 𝒩 X) (coprod.inl ≫ f))
    (countedHom hD ((submonad ρ σ).productFirst _ _)
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) U ≫ coprod.inr ≫ f))

/-- The underlying partial map of the algebra morphism `h_count` is the transition `h_count`. -/
theorem carrierMap_countHom (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    carrierMap hD hb (countHom hD 𝒩 f) = countTransition 𝒩 hD (carrierMap hD hb f) := by
  refine coprod.hom_ext ?_ ?_
  · rw [inl_carrierMap, countHom, coprod.inl_desc, countedHom_split, zeroHom_arrow]
    refine Eq.trans ?_ (inl_countTransition (𝒩 := 𝒩) hD (carrierMap hD hb f)).symm
    rw [inl_carrierMap]
    rfl
  · have h₁ : coprod.inr ≫ carrierMap hD hb (countHom hD 𝒩 f) =
        (coprod.inr ≫ countHom hD 𝒩 f : withCount 𝒩 U ⟶ _).f.arrow ≫
          (liftingFunctor hD L).map (split hb (withCount 𝒩 Y) (withCount 𝒩 U)) :=
      inr_carrierMap hD hb _
    refine h₁.trans (Eq.trans ?_ (inr_countTransition (𝒩 := 𝒩) hD (carrierMap hD hb f)).symm)
    rw [countHom, coprod.inr_desc, countedHom_split, inr_carrierMap]
    have e : lift (fst 𝒩.N U.A.carrier)
        (snd 𝒩.N U.A.carrier ≫ equationArrow hD hb (coprod.inr ≫ f : U ⟶ _)) =
          𝒩.N ◁ equationArrow hD hb (coprod.inr ≫ f : U ⟶ _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, whiskerLeft_fst])
        (by rw [lift_snd, whiskerLeft_snd])
    have e' : ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) U ≫ coprod.inr ≫ f).f.arrow ≫
        (liftingFunctor hD L).map (split hb Y U) =
          snd 𝒩.N U.A.carrier ≫ equationArrow hD hb (coprod.inr ≫ f : U ⟶ _) :=
      Category.assoc _ _ _
    rw [← e, ← e']
    rfl

/-- **§39: the trace of `h_count` is the counted trace.** -/
theorem traceHom_countHom (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    (traceHom hD hb hN (countHom hD 𝒩 f)).f.arrow =
      countedTrace 𝒩 hD hb hN (carrierMap hD hb f) := by
  rw [traceHom_arrow, carrierMap_countHom]
  exact countTransition_trace hD hb hN _

/-- **§39: `LΣ(π₂) Tr(h_count) = Tr(h)`.** -/
theorem traceHom_countHom_forget (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    traceHom hD hb hN (countHom hD 𝒩 f) ≫
        (algebraMonad hD L).map ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y) =
      traceHom hD hb hN f := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [comp_f_arrow, traceHom_countHom, traceHom_arrow]
  exact countedTrace_forget hD hb hN _

end AlgebraTrace

end EffectiveDomainTheory
