import EffectiveDomainTheory.PartialFunctions.Guarded.CountedTransitions
import EffectiveDomainTheory.PartialFunctions.Guarded.ReturnMaps

/-!
# The transition which keeps the count, on algebras (§39, "Preserving the return tag")

For a morphism of algebras `h : X + U → LΣ(Y + U)` the transition `h_count` is a morphism of
algebras `X + (N × U) → LΣ((N × Y) + (N × U))`, by strength, distributivity of products over sums
and the numerical successor. The construction is uniform in `h` by evaluation and currying.

* `AlgebraTrace.countHom`: the algebra morphism `h_count`. Its underlying partial map is the
  transition `h_count` of `CountedTransitions` (`AlgebraTrace.carrierMap_countHom`).
* `AlgebraTrace.countMorphism`: **the algebra morphism `h ↦ h_count`** on the function objects
  `[X + U, LΣ(Y + U)]Σ → [X + (N × U), LΣ((N × Y) + (N × U))]Σ`. It sends every generalized
  element `h` to `h_count` (`AlgebraTrace.countMorphism_entryFamily`).
* `AlgebraTrace.value_countMorphism`: at every generalized element `h` the trace of `h_count` is the
  counted trace `x ↦ (ℓ_h(x), y)`. `AlgebraTrace.traceHom_countHom` is the case of a morphism.
* `AlgebraTrace.countMorphism_forget`: **`LΣ(π₂) Tr(h_count) = Tr(h)`, uniformly in `h`**, and
  `AlgebraTrace.traceHom_countHom_forget` for a morphism.
* `AlgebraIteration.copairMorphism`: `f ↦ [f, f]`, with
  `AlgebraIteration.copairMorphism_trace : Tr([f, f]) = f‡`, uniformly in `f`.
  `AlgebraIteration.copair_count_value` and `AlgebraIteration.copair_count_forget`: the count of
  `[f, f]` is the number of updates of `f`, and forgetting it gives `f‡`.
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

/-! ## Uniformity in the transition -/

variable (L X Y U) in
/-- The universal transition `(h, w) ↦ h(w)`, with values in the sum of the carriers. -/
def entryFamily : (entries L hD (X ⨿ U) Y U).A.carrier ⊗ (X.A.carrier ⨿ U.A.carrier) ⟶
    (L (Y.A.carrier ⨿ U.A.carrier)).obj :=
  _ ◁ (splitIso hb X U).inv ≫
    ((submonad ρ σ).eval (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow ≫
      (liftingFunctor hD L).map (split hb Y U)

theorem lift_entryFamily (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (w : T ⟶ X.A.carrier ⨿ U.A.carrier) : lift f w ≫ entryFamily L hD hb X Y U =
      (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (w ≫ (splitIso hb X U).inv) ≫ (liftingFunctor hD L).map (split hb Y U) := by
  rw [entryFamily, ← Category.assoc, lift_whiskerLeft, ← Category.assoc]
  exact congrArg (· ≫ (liftingFunctor hD L).map (split hb Y U))
    ((submonad ρ σ).lift_eval (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f _)

theorem lift_inl_entryFamily (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (x : T ⟶ X.A.carrier) : lift f (x ≫ coprod.inl) ≫ entryFamily L hD hb X Y U =
      (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U) := by
  have h : coprod.inl ≫ (splitIso hb X U).inv = (coprod.inl : X ⟶ X ⨿ U).f.arrow :=
    coprod.inl_desc _ _
  refine (lift_entryFamily hD hb f _).trans ?_
  exact congrArg (fun z => (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f z ≫
    (liftingFunctor hD L).map (split hb Y U))
    ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) h))

theorem lift_inr_entryFamily (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (u : T ⟶ U.A.carrier) : lift f (u ≫ coprod.inr) ≫ entryFamily L hD hb X Y U =
      (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (u ≫ (coprod.inr : U ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U) := by
  have h : coprod.inr ≫ (splitIso hb X U).inv = (coprod.inr : U ⟶ X ⨿ U).f.arrow :=
    coprod.inr_desc _ _
  refine (lift_entryFamily hD hb f _).trans ?_
  exact congrArg (fun z => (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f z ≫
    (liftingFunctor hD L).map (split hb Y U))
    ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) h))

variable (L X Y U) in
/-- The universal transition on the interface. -/
def loopFamily : (entries L hD (X ⨿ U) Y U).A.carrier ⊗ U.A.carrier ⟶
    (L (Y.A.carrier ⨿ U.A.carrier)).obj :=
  (entries L hD (X ⨿ U) Y U).A.carrier ◁ coprod.inr ≫ entryFamily L hD hb X Y U

theorem lift_loopFamily (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) (u : T ⟶ U.A.carrier) :
    lift f u ≫ loopFamily L hD hb X Y U =
      (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (u ≫ (coprod.inr : U ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U) := by
  refine Eq.trans ?_ (lift_inr_entryFamily hD hb f u)
  rw [loopFamily, ← Category.assoc, lift_whiskerLeft]

variable (L X Y U) in
/-- The restriction of all transitions to the interface, an arrow of carriers. -/
def loopEquation : (entries L hD (X ⨿ U) Y U).A.carrier ⟶ (equations L hD U Y).A.carrier :=
  (restrict (coprod.inr : U ⟶ X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow

omit [HasFiniteCoproducts C] in
theorem value_loopEquation (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (u : T ⟶ U.A.carrier) : eqValue hD (f ≫ loopEquation L hD X Y U) u =
      (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (u ≫ (coprod.inr : U ⟶ X ⨿ U).f.arrow) :=
  value_restrict _ _ _ _

theorem loopEquation_family :
    loopEquation L hD X Y U ▷ U.A.carrier ≫ family L hD U Y hb = loopFamily L hD hb X Y U := by
  refine hom_ext_lift fun S f u => ?_
  rw [lift_loopFamily, ← Category.assoc, lift_whiskerRight, lift_family, value_loopEquation]

variable (L X Y U) in
/-- The solution of the restricted equation, an arrow of carriers. -/
def loopSolution : (entries L hD (X ⨿ U) Y U).A.carrier ⟶ (solutions L hD U Y).A.carrier :=
  loopEquation L hD X Y U ≫ (iterationMap L hD U Y hb hN).f.arrow

/-- The solution of the restricted equation is the iterate of the family of all transitions. -/
theorem value_loopSolution (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) (u : T ⟶ U.A.carrier) :
    solValue hD (f ≫ loopSolution L hD hb hN X Y U) u =
      lift f u ≫ iterateFamily hD hb hN (loopFamily L hD hb X Y U) := by
  rw [loopSolution, ← Category.assoc, value_iterationMap, ← loopEquation_family,
    ← iterateFamily_substitute, ← Category.assoc, lift_whiskerRight]

variable (L X Y U) in
/-- After one step: a value is returned, and a handle goes to the iterate. -/
def resume : (entries L hD (X ⨿ U) Y U).A.carrier ⊗ (Y.A.carrier ⨿ U.A.carrier) ⟶
    (L Y.A.carrier).obj :=
  carry _ _ _ ≫ coprod.desc (L Y.A.carrier).defined
    (iterateFamily hD hb hN (loopFamily L hD hb X Y U))

theorem lift_copair_loopSolution (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (w : T ⟶ (Y ⨿ U).A.carrier) :
    lift (f ≫ loopSolution L hD hb hN X Y U) w ≫ (copair L hD U Y).f.arrow =
      lift f (w ≫ split hb Y U) ≫ resume L hD hb hN X Y U := by
  refine (AlgebraLift.coprod_isDisjointUnion hb Y U).hom_ext_cases w (fun S e y hy => ?_)
    (fun S e u hu => ?_)
  · rw [← Category.assoc, comp_lift, hy, lift_inl_copair, ← Category.assoc, comp_lift,
      ← Category.assoc e, hy, Category.assoc y, inl_split, resume, ← Category.assoc, carry,
      lift_inl_casesOn, lift_snd_assoc, Category.assoc, coprod.inl_desc]
  · have hR : e ≫ lift f (w ≫ split hb Y U) ≫ resume L hD hb hN X Y U =
        lift (e ≫ f) u ≫ iterateFamily hD hb hN (loopFamily L hD hb X Y U) := by
      rw [← Category.assoc, comp_lift, ← Category.assoc e w, hu, Category.assoc u, inr_split,
        resume, ← Category.assoc, carry, lift_inr_casesOn, Category.assoc, coprod.inr_desc]
    refine Eq.trans ?_ hR.symm
    rw [← Category.assoc, comp_lift, hu, lift_inr_copair, ← Category.assoc]
    exact value_loopSolution hD hb hN (e ≫ f) u

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
private theorem comp_bind_value {P Q S T : C} (e : S ⟶ T) (w : T ⟶ (L P).obj)
    (g : P ⟶ (L Q).obj) (y : S ⟶ Q) : e ≫ w ≫ bind hD L g = y ≫ (L Q).defined ↔
      ∃ p : S ⟶ P, e ≫ w = p ≫ (L P).defined ∧ p ≫ g = y ≫ (L Q).defined := by
  rw [← Category.assoc, bind_value]

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
omit [MonoidalClosed C] in
private theorem comp_pairWith {P Q S T : C} (x : S ⟶ T) (a : T ⟶ P) (g : T ⟶ (L Q).obj) :
    x ≫ PartialMapClassifier.pairWith L a g = PartialMapClassifier.pairWith L (x ≫ a) (x ≫ g) := by
  rw [PartialMapClassifier.pairWith, comp_lift_assoc]
  rfl

theorem lift_traceFamily (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) (x : T ⟶ X.A.carrier) :
    lift f x ≫ traceFamily 𝒩 hD hb (entryFamily L hD hb X Y U) hN =
      PartialMapClassifier.pairWith L f
        ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
          (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
        bind hD L (resume L hD hb hN X Y U) := by
  have h₁ : lift f x ≫ (entries L hD (X ⨿ U) Y U).A.carrier ◁ coprod.inl ≫
      entryFamily L hD hb X Y U = (submonad ρ σ).valueAt (X ⨿ U)
        ((algebraMonad hD L).obj (Y ⨿ U)) f (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow) ≫
          (liftingFunctor hD L).map (split hb Y U) := by
    refine Eq.trans ?_ (lift_inl_entryFamily hD hb f x)
    rw [← Category.assoc, lift_whiskerLeft]
  have h₂ : lift f x ≫ traceFamily 𝒩 hD hb (entryFamily L hD hb X Y U) hN =
      (lift f x ≫ remember hD ((entries L hD (X ⨿ U) Y U).A.carrier ◁ coprod.inl ≫
        entryFamily L hD hb X Y U)) ≫ bind hD L (coprod.desc (L Y.A.carrier).defined
          (iterateFamily hD hb hN (loopFamily L hD hb X Y U))) := by
    rw [traceFamily, traceMap, inr_feedbackParametrized, feedbackParametrized,
      coprod.inl_desc, ← Category.assoc]
    rfl
  have h₃ : lift f x ≫ remember hD ((entries L hD (X ⨿ U) Y U).A.carrier ◁ coprod.inl ≫
      entryFamily L hD hb X Y U) = PartialMapClassifier.pairWith L f
        ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
          (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
        (liftingFunctor hD L).map (carry _ _ _) := by
    rw [remember, ← Category.assoc, comp_pairWith, lift_fst, h₁]
  rw [h₂, h₃, Category.assoc, FiniteReturns.map_bind]
  rfl

theorem strength_copair_eq (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (v : T ⟶ (L (Y ⨿ U).A.carrier).obj) :
    lift (f ≫ loopSolution L hD hb hN X Y U) v ≫ PartialMapClassifier.strength L _ _ ≫
        bind hD L (copair L hD U Y).f.arrow =
      PartialMapClassifier.pairWith L f (v ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
        bind hD L (resume L hD hb hN X Y U) := by
  refine PartialMapClassifier.hom_ext _ fun {S} e y => ?_
  rw [← Category.assoc (lift _ _)]
  refine (comp_bind_value hD e _ _ y).trans (Iff.trans ?_ (comp_bind_value hD e _ _ y).symm)
  constructor
  · rintro ⟨p, hp, h⟩
    rw [← Category.assoc, comp_lift, Partial.strength_value, lift_fst, lift_snd] at hp
    obtain ⟨hp₁, hp₂⟩ := hp
    refine ⟨lift (e ≫ f) ((p ≫ snd _ _) ≫ split hb Y U), ?_, ?_⟩
    · rw [PartialMapClassifier.pairWith_value, lift_fst, lift_snd, ← Category.assoc]
      exact ⟨rfl, (Partial.map_value hD _ _ _).mpr ⟨p ≫ snd _ _, hp₂, rfl⟩⟩
    · rw [← lift_copair_loopSolution, Category.assoc e, hp₁, ← comp_lift, lift_fst_snd,
        Category.comp_id, h]
  · rintro ⟨q, hq, h⟩
    rw [PartialMapClassifier.pairWith_value, ← Category.assoc] at hq
    obtain ⟨hq₁, hq₂⟩ := hq
    obtain ⟨w, hw, hw'⟩ := (Partial.map_value hD _ _ _).mp hq₂
    refine ⟨lift ((e ≫ f) ≫ loopSolution L hD hb hN X Y U) w, ?_, ?_⟩
    · rw [← Category.assoc, comp_lift, Partial.strength_value, lift_fst, lift_snd, lift_fst,
        lift_snd, Category.assoc]
      exact ⟨rfl, hw⟩
    · rw [lift_copair_loopSolution, ← hw', hq₁, ← comp_lift, lift_fst_snd, Category.comp_id, h]

/-- **The trace morphism computes the trace of the family of all transitions.** -/
theorem value_traceFamily (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (x : T ⟶ X.A.carrier) : solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      lift f x ≫ traceFamily 𝒩 hD hb (entryFamily L hD hb X Y U) hN := by
  have e₀ : solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      lift (f ≫ loopSolution L hD hb hN X Y U)
        ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
          (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow)) ≫
        PartialMapClassifier.strength L _ _ ≫ bind hD L (copair L hD U Y).f.arrow := by
    refine (value_traceMorphism hD hb hN f x).trans ?_
    rw [loopSolution, ← Category.assoc f]
    rfl
  exact e₀.trans ((strength_copair_eq hD hb hN f _).trans (lift_traceFamily hD hb hN f x).symm)

/-! ### The count as a morphism of function algebras -/

variable (L X Y U) in
/-- `((h, w)) ↦ h_count(w)`. On `x` evaluate `h ι_X` and count `0`. On `(k, u)` evaluate `h ι_U` at
`u` and count `k`. -/
def countValue (𝒩 : NumeralObject C) :
    (submonad ρ σ).productAlgebra (entries L hD (X ⨿ U) Y U) (X ⨿ withCount 𝒩 U) ⟶
      (algebraMonad hD L).obj (withCount 𝒩 Y ⨿ withCount 𝒩 U) :=
  AlgebraLift.cases
    (countedHom hD (zeroHom 𝒩 _) (mapRight (entries L hD (X ⨿ U) Y U) coprod.inl ≫
      (submonad ρ σ).eval (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))))
    (countedHom hD ((submonad ρ σ).productSecond _ _ ≫ (submonad ρ σ).productFirst _ _)
      (mapRight (entries L hD (X ⨿ U) Y U)
        ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) U ≫ coprod.inr) ≫
          (submonad ρ σ).eval (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))))

variable (L X Y U) in
/-- **§39: `h ↦ h_count`, uniformly in `h`**, a morphism
`[X + U, LΣ(Y + U)]Σ → [X + (N × U), LΣ((N × Y) + (N × U))]Σ` of algebras. -/
def countMorphism (𝒩 : NumeralObject C) : entries L hD (X ⨿ U) Y U ⟶
    entries L hD (X ⨿ withCount 𝒩 U) (withCount 𝒩 Y) (withCount 𝒩 U) :=
  curry (hasProducts σ) (countValue L hD X Y U 𝒩)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- Evaluation after a change of the argument. -/
theorem lift_mapRight_eval {V W : (submonad ρ σ).Algebra} (g : V ⟶ W)
    (f : T ⟶ ((submonad ρ σ).functionAlgebra W Z).A.carrier) (x : T ⟶ V.A.carrier) :
    lift f x ≫ (mapRight ((submonad ρ σ).functionAlgebra W Z) g ≫
      (submonad ρ σ).eval W Z).f.arrow = (submonad ρ σ).valueAt W Z f (x ≫ g.f.arrow) := by
  change lift f x ≫ lift (fst _ _) (snd _ _ ≫ g.f.arrow) ≫ ((submonad ρ σ).eval W Z).f.arrow = _
  rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, lift_eval]

theorem comp_countedHom_split (r : A ⟶ disc ρ σ 𝒩.N)
    (e : A ⟶ (algebraMonad hD L).obj (Y ⨿ U)) (t : T ⟶ A.A.carrier) :
    (t ≫ (countedHom hD r e).f.arrow) ≫
        (liftingFunctor hD L).map (split hb (withCount 𝒩 Y) (withCount 𝒩 U)) =
      lift (t ≫ r.f.arrow) ((t ≫ e.f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
        PartialMapClassifier.strength L _ _ ≫
          (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier) := by
  rw [Category.assoc, countedHom_split, comp_lift_assoc, Category.assoc t]

theorem countMorphism_inl (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt (X ⨿ withCount 𝒩 U)
        ((algebraMonad hD L).obj (withCount 𝒩 Y ⨿ withCount 𝒩 U))
        (f ≫ (countMorphism L hD X Y U 𝒩).f.arrow)
        (x ≫ (coprod.inl : X ⟶ X ⨿ withCount 𝒩 U).f.arrow) ≫
          (liftingFunctor hD L).map (split hb (withCount 𝒩 Y) (withCount 𝒩 U)) =
      lift (𝒩.zeroAt T) ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
          PartialMapClassifier.strength L _ _ ≫
            (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier) := by
  have e₁ := (value_curry (hasProducts σ) (countValue L hD X Y U 𝒩) f _).trans
    (lift_inl_cases _ _ f x)
  have e₂ := comp_countedHom_split hD hb (zeroHom 𝒩 _)
    (mapRight (entries L hD (X ⨿ U) Y U) (coprod.inl : X ⟶ X ⨿ U) ≫
      (submonad ρ σ).eval (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))) (lift f x)
  refine (congrArg (· ≫ (liftingFunctor hD L).map
    (split hb (withCount 𝒩 Y) (withCount 𝒩 U))) e₁).trans (e₂.trans ?_)
  rw [lift_mapRight_eval, zeroHom_arrow]
  exact congrArg (fun z => lift z _ ≫ _) (NumeralObject.comp_zeroAt _ _)

theorem countMorphism_inr (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) (k : T ⟶ 𝒩.N)
    (u : T ⟶ U.A.carrier) :
    (submonad ρ σ).valueAt (X ⨿ withCount 𝒩 U)
        ((algebraMonad hD L).obj (withCount 𝒩 Y ⨿ withCount 𝒩 U))
        (f ≫ (countMorphism L hD X Y U 𝒩).f.arrow)
        ((lift k u : T ⟶ (withCount 𝒩 U).A.carrier) ≫
          (coprod.inr : withCount 𝒩 U ⟶ X ⨿ withCount 𝒩 U).f.arrow) ≫
          (liftingFunctor hD L).map (split hb (withCount 𝒩 Y) (withCount 𝒩 U)) =
      lift k ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
        (u ≫ (coprod.inr : U ⟶ X ⨿ U).f.arrow) ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
          PartialMapClassifier.strength L _ _ ≫
            (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier) := by
  have e₁ := (value_curry (hasProducts σ) (countValue L hD X Y U 𝒩) f _).trans
    (lift_inr_cases _ _ f (lift k u : T ⟶ (withCount 𝒩 U).A.carrier))
  have e₂ := comp_countedHom_split hD hb
    ((submonad ρ σ).productSecond (entries L hD (X ⨿ U) Y U) (withCount 𝒩 U) ≫
      (submonad ρ σ).productFirst (disc ρ σ 𝒩.N) U)
    (mapRight (entries L hD (X ⨿ U) Y U)
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) U ≫ (coprod.inr : U ⟶ X ⨿ U)) ≫
        (submonad ρ σ).eval (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)))
    (lift f (lift k u : T ⟶ (withCount 𝒩 U).A.carrier))
  refine (congrArg (· ≫ (liftingFunctor hD L).map
    (split hb (withCount 𝒩 Y) (withCount 𝒩 U))) e₁).trans (e₂.trans ?_)
  have h₁ : lift f (lift k u : T ⟶ (withCount 𝒩 U).A.carrier) ≫
      ((submonad ρ σ).productSecond (entries L hD (X ⨿ U) Y U) (withCount 𝒩 U) ≫
        (submonad ρ σ).productFirst (disc ρ σ 𝒩.N) U).f.arrow = k := by
    change lift f (lift k u) ≫ snd _ _ ≫ fst _ _ = k
    rw [lift_snd_assoc, lift_fst]
  have h₂ : (lift k u : T ⟶ (withCount 𝒩 U).A.carrier) ≫
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) U ≫ (coprod.inr : U ⟶ X ⨿ U)).f.arrow =
        u ≫ (coprod.inr : U ⟶ X ⨿ U).f.arrow := by
    change lift k u ≫ snd _ _ ≫ _ = _
    rw [lift_snd_assoc]
  have h₃ := (lift_mapRight_eval ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) U ≫
    (coprod.inr : U ⟶ X ⨿ U)) f (lift k u : T ⟶ (withCount 𝒩 U).A.carrier)).trans
      (congrArg ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f) h₂)
  exact congrArg₂ (fun a b => lift a (b ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
    PartialMapClassifier.strength L _ _ ≫
      (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier)) h₁ h₃

omit [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem lift_countFamily {P Q V Γ : C} (g : Γ ⊗ (P ⨿ V) ⟶ (L (Q ⨿ V)).obj) (f : T ⟶ Γ)
    (w : T ⟶ P ⨿ (𝒩.N ⊗ V)) : lift f w ≫ countFamily hD 𝒩 g =
      lift (w ≫ countAt 𝒩 P V) (lift f (w ≫ forgetCount 𝒩 P V) ≫ g) ≫
        PartialMapClassifier.strength L _ _ ≫ (liftingFunctor hD L).map (retag 𝒩 Q V) := by
  rw [countFamily, comp_lift_assoc, lift_snd_assoc, ← Category.assoc _ (Γ ◁ _), lift_whiskerLeft]

/-- `h ↦ h_count` at a family of transitions is the family of the transitions `h_count`. -/
theorem countMorphism_entryFamily :
    (countMorphism L hD X Y U 𝒩).f.arrow ▷ (X.A.carrier ⨿ (𝒩.N ⊗ U.A.carrier)) ≫
      entryFamily L hD hb X (withCount 𝒩 Y) (withCount 𝒩 U) =
        countFamily hD 𝒩 (entryFamily L hD hb X Y U) := by
  refine casesOn_ext (fun T f x => ?_) (fun T f p => ?_)
  · have h₁ : lift f (x ≫ coprod.inl) ≫ countFamily hD 𝒩 (entryFamily L hD hb X Y U) =
        lift (𝒩.zeroAt T) (lift f (x ≫ coprod.inl) ≫ entryFamily L hD hb X Y U) ≫
          PartialMapClassifier.strength L _ _ ≫
            (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier) := by
      rw [lift_countFamily, TraceHistory.inl_countAt, TraceHistory.inl_forgetCount]
    rw [h₁, lift_inl_entryFamily, ← Category.assoc, lift_whiskerRight]
    exact (lift_inl_entryFamily hD hb _ x).trans (countMorphism_inl hD hb f x)
  · obtain ⟨k, u, rfl⟩ := exists_eq_lift p
    have h₁ : lift f (lift k u ≫ coprod.inr) ≫ countFamily hD 𝒩 (entryFamily L hD hb X Y U) =
        lift k (lift f (u ≫ coprod.inr) ≫ entryFamily L hD hb X Y U) ≫
          PartialMapClassifier.strength L _ _ ≫
            (liftingFunctor hD L).map (retag 𝒩 Y.A.carrier U.A.carrier) := by
      rw [lift_countFamily, TraceHistory.inr_countAt, TraceHistory.inr_forgetCount]
    rw [h₁, lift_inr_entryFamily, ← Category.assoc, lift_whiskerRight]
    exact (lift_inr_entryFamily (X := X) (Y := withCount 𝒩 Y) (U := withCount 𝒩 U) hD hb
      (f ≫ (countMorphism L hD X Y U 𝒩).f.arrow) (lift k u)).trans (countMorphism_inr hD hb f k u)

/-- **§39, uniformly in `h`**: at every generalized element `h` of the function algebra the trace of
`h_count` is the counted trace `x ↦ (ℓ_h(x), y)`. -/
theorem value_countMorphism (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (x : T ⟶ X.A.carrier) :
    solValue hD (f ≫ (countMorphism L hD X Y U 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)).f.arrow) x =
        lift f x ≫ countedTrace 𝒩 hD hb hN
          (feedbackParametrized hD (entryFamily L hD hb X Y U)) := by
  have e₁ : f ≫ (countMorphism L hD X Y U 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)).f.arrow =
        (f ≫ (countMorphism L hD X Y U 𝒩).f.arrow) ≫
          (traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)).f.arrow :=
    (Category.assoc _ _ _).symm
  refine (congrArg (fun t => solValue hD t x) e₁).trans
    ((value_traceFamily hD hb hN _ x).trans ?_)
  have e₂ := (traceFamily_substitute 𝒩 hD hb (countMorphism L hD X Y U 𝒩).f.arrow
    (entryFamily L hD hb X (withCount 𝒩 Y) (withCount 𝒩 U)) hN).trans
      ((congrArg (fun g => traceFamily 𝒩 hD hb g hN) (countMorphism_entryFamily hD hb)).trans
        (traceFamily_count hD hb hN (entryFamily L hD hb X Y U)))
  rw [← e₂, ← Category.assoc, lift_whiskerRight]

/-! ### Forgetting the count -/

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
variable (X) in
/-- Composition `h ↦ g ∘ h` with a morphism of algebras, a morphism of function algebras. -/
def postcompose (g : Z ⟶ Z') :
    (submonad ρ σ).functionAlgebra X Z ⟶ (submonad ρ σ).functionAlgebra X Z' :=
  curry (hasProducts σ) ((submonad ρ σ).eval X Z ≫ g)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem value_postcompose (g : Z ⟶ Z') (f : T ⟶ ((submonad ρ σ).functionAlgebra X Z).A.carrier)
    (x : T ⟶ X.A.carrier) : (submonad ρ σ).valueAt X Z' (f ≫ (postcompose X g).f.arrow) x =
      (submonad ρ σ).valueAt X Z f x ≫ g.f.arrow := by
  refine (value_curry (hasProducts σ) _ f x).trans ?_
  change lift f x ≫ ((submonad ρ σ).eval X Z).f.arrow ≫ g.f.arrow = _
  rw [← Category.assoc, lift_eval]

/-- **§39: `LΣ(π₂) Tr(h_count) = Tr(h)`, uniformly in `h`.** -/
theorem countMorphism_forget :
    (countMorphism L hD X Y U 𝒩 ≫ traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)) ≫
        postcompose X ((algebraMonad hD L).map ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y)) =
      traceMorphism L hD hb hN X Y U := by
  refine function_hom_ext fun T f x => ?_
  have e₁ := (value_postcompose ((algebraMonad hD L).map
    ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y)) (f ≫ (countMorphism L hD X Y U 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)).f.arrow) x).trans
        (congrArg (· ≫ (liftingFunctor hD L).map (snd 𝒩.N Y.A.carrier))
          (value_countMorphism hD hb hN f x))
  have e₂ := congrArg (fun t => (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Y) t x)
    (Category.assoc f (countMorphism L hD X Y U 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)).f.arrow
        (postcompose X ((algebraMonad hD L).map
          ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y))).f.arrow).symm
  refine e₂.trans (e₁.trans (Eq.trans ?_ (value_traceFamily hD hb hN f x).symm))
  rw [Category.assoc, countedTrace_forget, traceFamily]

end AlgebraTrace

/-! ## Iteration -/

namespace AlgebraIteration

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion FiniteReturns AlgebraTrace
open DiscreteFeedback
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts (submonad ρ σ).Algebra] {X Y : (submonad ρ σ).Algebra}

variable (L X Y) in
/-- `f ↦ [f, f]`, a morphism `[X, LΣ(Y + X)]Σ → [X + X, LΣ(Y + X)]Σ` of algebras. -/
def copairMorphism : equations L hD X Y ⟶ entries L hD (X ⨿ X) Y X :=
  curry (hasProducts σ) (AlgebraLift.cases
    ((submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ X)))
    ((submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ X))))

omit [HasFiniteCoproducts C] in
theorem copairMorphism_inl (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt (X ⨿ X) ((algebraMonad hD L).obj (Y ⨿ X))
      (f ≫ (copairMorphism L hD X Y).f.arrow) (x ≫ (coprod.inl : X ⟶ X ⨿ X).f.arrow) =
        eqValue hD f x :=
  (value_curry (hasProducts σ) _ f _).trans
    ((lift_inl_cases _ _ f x).trans ((submonad ρ σ).lift_eval X _ f x))

omit [HasFiniteCoproducts C] in
theorem copairMorphism_inr (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt (X ⨿ X) ((algebraMonad hD L).obj (Y ⨿ X))
      (f ≫ (copairMorphism L hD X Y).f.arrow) (x ≫ (coprod.inr : X ⟶ X ⨿ X).f.arrow) =
        eqValue hD f x :=
  (value_curry (hasProducts σ) _ f _).trans
    ((lift_inr_cases _ _ f x).trans ((submonad ρ σ).lift_eval X _ f x))

/-- The family of the transitions `[f, f]`, with the parameter carried along. -/
theorem copairMorphism_family : feedbackParametrized hD
    ((copairMorphism L hD X Y).f.arrow ▷ (X.A.carrier ⨿ X.A.carrier) ≫
      entryFamily L hD hb X Y X) =
        coprod.desc (parametrized hD (family L hD X Y hb))
          (parametrized hD (family L hD X Y hb)) := by
  have h₁ : (equations L hD X Y).A.carrier ◁ coprod.inl ≫
      (copairMorphism L hD X Y).f.arrow ▷ (X.A.carrier ⨿ X.A.carrier) ≫ entryFamily L hD hb X Y X =
        family L hD X Y hb := by
    refine hom_ext_lift fun S f x => ?_
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerRight,
      lift_inl_entryFamily, copairMorphism_inl, lift_family]
  have h₂ : (equations L hD X Y).A.carrier ◁ coprod.inr ≫
      (copairMorphism L hD X Y).f.arrow ▷ (X.A.carrier ⨿ X.A.carrier) ≫ entryFamily L hD hb X Y X =
        family L hD X Y hb := by
    refine hom_ext_lift fun S f x => ?_
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerRight,
      lift_inr_entryFamily, copairMorphism_inr, lift_family]
  rw [feedbackParametrized, h₁, h₂]
  rfl

/-- **`Tr([f, f]) = f‡`, uniformly in `f`.** -/
theorem copairMorphism_trace : copairMorphism L hD X Y ≫ traceMorphism L hD hb hN X Y X =
    iterationMap L hD X Y hb hN := by
  refine function_hom_ext fun T f x => ?_
  have e₁ := congrArg (fun t => solValue hD t x) (Category.assoc f
    (copairMorphism L hD X Y).f.arrow (traceMorphism L hD hb hN X Y X).f.arrow).symm
  refine e₁.trans ((value_traceFamily hD hb hN _ x).trans
    (Eq.trans ?_ (value_iterationMap hD hb hN f x).symm))
  rw [← lift_whiskerRight, Category.assoc, traceFamily_substitute, traceFamily,
    copairMorphism_family, traceMap_copair, iterateFamily]

/-- **§39, for iteration, uniformly in `f`**: at every generalized element `f` the trace of
`[f, f]_count` returns `(n, y)` at `x` exactly when `f` returns `y` from `x` after `n` updates. -/
theorem copair_count_value (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier)
    (n : T ⟶ 𝒩.N) (y : T ⟶ Y.A.carrier) :
    solValue hD (f ≫ (copairMorphism L hD X Y ≫ countMorphism L hD X Y X 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 X)).f.arrow) x =
        lift n y ≫ (L (𝒩.N ⊗ Y.A.carrier)).defined ↔
      ReturnsIn L 𝒩 (parametrized hD (family L hD X Y hb)) n (lift f x) y := by
  have e₁ := (congrArg (fun t => solValue hD t x) (Category.assoc f
    (copairMorphism L hD X Y).f.arrow (countMorphism L hD X Y X 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 X)).f.arrow).symm).trans
        (value_countMorphism hD hb hN (f ≫ (copairMorphism L hD X Y).f.arrow) x)
  have e₂ : lift (f ≫ (copairMorphism L hD X Y).f.arrow) x ≫ countedTrace 𝒩 hD hb hN
      (feedbackParametrized hD (entryFamily L hD hb X Y X)) = lift f x ≫ countedTrace 𝒩 hD hb hN
        (coprod.desc (parametrized hD (family L hD X Y hb))
          (parametrized hD (family L hD X Y hb))) := by
    rw [← lift_whiskerRight, Category.assoc, ← traceFamily_count, traceFamily_substitute,
      countFamily_substitute, traceFamily_count, copairMorphism_family]
  rw [TraceHistory.returnsIn_iff_valid, ← TraceHistory.pathMap_value hD hb,
    ← countedTrace_value hD hb hN, ← e₂]
  exact iff_of_eq (congrArg (· = lift n y ≫ (L (𝒩.N ⊗ Y.A.carrier)).defined) e₁)

/-- **§39, for iteration, uniformly in `f`**: forgetting the count of `[f, f]` gives `f‡`. -/
theorem copair_count_forget : copairMorphism L hD X Y ≫
    (countMorphism L hD X Y X 𝒩 ≫
      traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 X)) ≫
        postcompose X ((algebraMonad hD L).map ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y)) =
      iterationMap L hD X Y hb hN :=
  (congrArg (copairMorphism L hD X Y ≫ ·) (countMorphism_forget hD hb hN)).trans
    (copairMorphism_trace hD hb hN)

end AlgebraIteration

end EffectiveDomainTheory
