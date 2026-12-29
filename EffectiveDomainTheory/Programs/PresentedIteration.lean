import EffectiveDomainTheory.Programs.PresentedComputations
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedSubstitution

/-!
# Codes for iteration and feedback (Theorem 39.2)

Let `E = [X, L_Σ(Y + X)]Σ`, `P = [X, L_Σ Y]Σ` and `F = [X + U, L_Σ(Y + U)]Σ`.

* `AlgebraIteration.exists_iterCode`, `exists_feedbackCode`: **the two squares of Theorem 39.2**,
  with total maps of names over `(−)‡ : E → P` and `Tr^U_+ : F → P`.
* `iterCode_evaluation`, `feedbackCode_evaluation`: evaluation of either square is an equality of
  partial maps, with their classified extents. `iterCode_returns`, `value_of_entry`, `value_cases`
  identify the semidecidable witnesses.
* `denotes_iterateWith`, `denotes_traceWith`: parameters and their substitution.
  `code_agree_on_refinement`, `exists_refined_code`: common refinements of the covers.
* `FiniteReturns.iterateFamily_adequate`, `pathMap_adequate`, `traceMap_adequate`: **the finite
  wrappers on names**. Their executions have the exact lengths of the semantic ones.
  `iterCode_wrapper` compares the wrapper with the code of the solution.
* `PresentedComputation.Implemented.eventualResult_iterate`, `eventualResult_trace`: the guarded
  running processes of the codes have the wrappers as eventual results.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Feedback on names -/

namespace FiniteReturns

open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor pairWith)

variable {T X Y U N M D Γ E : C} {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (hN : Overt ρ σ 𝒩.N) [HasFiniteCoproducts C]

omit [HasFiniteCoproducts C] in
/-- The undefined element has no values after any partial map. -/
theorem undefined_bind (g : X ⟶ (L Y).obj) :
    undefined L hD hb X ≫ bind hD L g = undefined L hD hb Y :=
  PartialMapClassifier.hom_ext _ fun e y => by
    rw [← Category.assoc, bind_value, undefined_value]
    refine ⟨fun ⟨x, hx, _⟩ => (undefined_value hD hb e x).mp hx, fun h => ?_⟩
    obtain ⟨x⟩ := FiniteSums.exists_hom_of_degenerate h X
    exact ⟨x, (undefined_value hD hb e x).mpr h, FiniteSums.eq_of_degenerate h _ _⟩

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] in
theorem bind_map (g : X ⟶ (L Y).obj) (r : Y ⟶ U) :
    bind hD L g ≫ (liftingFunctor hD L).map r = bind hD L (g ≫ (liftingFunctor hD L).map r) :=
  PartialMapClassifier.bind_assoc hD L _ _

theorem exitMap_rename (f : X ⟶ (L (D ⨿ U)).obj) (r : D ⟶ Y) :
    exitMap hD hb (f ≫ (liftingFunctor hD L).map (coprod.map r (𝟙 U))) =
      exitMap hD hb f ≫ (liftingFunctor hD L).map r := by
  rw [exitMap, exitMap, Category.assoc, Category.assoc, map_bind, bind_map]
  refine congrArg (f ≫ ·) (congrArg (bind hD L) (coprod.hom_ext ?_ ?_))
  · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, defined_map]
  · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, Category.id_comp,
      Category.assoc]
    exact congrArg (toUnit U ≫ ·) (undefined_bind hD hb _).symm

theorem nextMap_rename (f : X ⟶ (L (D ⨿ U)).obj) (r : D ⟶ Y) :
    nextMap hD hb (f ≫ (liftingFunctor hD L).map (coprod.map r (𝟙 U))) = nextMap hD hb f := by
  rw [nextMap, nextMap, Category.assoc, map_bind]
  refine congrArg (f ≫ ·) (congrArg (bind hD L) (coprod.hom_ext ?_ ?_))
  · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc, ← Category.assoc, comp_toUnit]
  · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc, Category.id_comp]

/-- Renaming the outputs renames the values of the finite paths. -/
theorem pathMap_rename (u : N ⨿ M ⟶ (L (D ⨿ M)).obj) (r : D ⟶ Y) :
    TraceHistory.pathMap 𝒩 hD hb (u ≫ (liftingFunctor hD L).map (coprod.map r (𝟙 M))) =
      TraceHistory.pathMap 𝒩 hD hb u ≫ (liftingFunctor hD L).map r := by
  have e₁ : loopMap 𝒩 hD hb (u ≫ (liftingFunctor hD L).map (coprod.map r (𝟙 M))) =
      loopMap 𝒩 hD hb u ≫ (liftingFunctor hD L).map r := by
    simp only [loopMap, branchA, branchB, branchC, ← Category.assoc]
    rw [nextMap_rename, nextMap_rename, exitMap_rename, ← bind_map]
    simp only [Category.assoc]
  have e₂ : branchD hD hb (u ≫ (liftingFunctor hD L).map (coprod.map r (𝟙 M))) =
      branchD hD hb u ≫ (liftingFunctor hD L).map r := by
    simp only [branchD, ← Category.assoc]
    rw [exitMap_rename]
  rw [TraceHistory.pathMap, TraceHistory.pathMap, e₁, e₂]
  refine 𝒩.natCases_ext (fun T x => ?_) (fun T n x => ?_)
  · rw [𝒩.natCases_zero, ← Category.assoc (lift _ _), 𝒩.natCases_zero, Category.assoc]
  · rw [𝒩.natCases_succ, ← Category.assoc (lift (n ≫ 𝒩.succ) x),
      𝒩.natCases_succ, Category.assoc]

variable {qX : N ⟶ X} {qU : M ⟶ U} {r : D ⟶ Y}
variable {h : X ⨿ U ⟶ (L (Y ⨿ U)).obj} {u : N ⨿ M ⟶ (L (D ⨿ M)).obj}

/-- **The finite paths of a code are names of the semantic finite paths**, uniformly in the
length. -/
theorem pathMap_adequate (a : Adequate hD L (coprod.map qX qU) (coprod.map r qU) h u) :
    Adequate hD L (𝒩.N ◁ qX) r (TraceHistory.pathMap 𝒩 hD hb h)
      (TraceHistory.pathMap 𝒩 hD hb u) := by
  have e : coprod.map qX qU ≫ h = (u ≫ (liftingFunctor hD L).map (coprod.map r (𝟙 M))) ≫
      (liftingFunctor hD L).map (coprod.map (𝟙 Y) qU) := by
    rw [Category.assoc, ← Functor.map_comp, coprod.map_map, Category.comp_id, Category.id_comp]
    exact a.symm
  rw [Adequate, pathMap_uniform 𝒩 hD hb e, pathMap_rename]

include hN in
/-- **The feedback wrapper on names implements the semantic feedback.** -/
theorem traceMap_adequate (a : Adequate hD L (coprod.map qX qU) (coprod.map r qU) h u) :
    Adequate hD L qX r (traceMap hD hb hN h) (traceMap hD hb hN u) :=
  PartialMapClassifier.hom_ext _ fun c y => by
    have k : ∀ n, lift n c ≫ TraceHistory.pathMap 𝒩 hD hb u ≫ (liftingFunctor hD L).map r =
        lift n (c ≫ qX) ≫ TraceHistory.pathMap 𝒩 hD hb h := fun n => by
      rw [pathMap_adequate hD hb a, ← Category.assoc, lift_whiskerLeft]
    rw [← Category.assoc, lifting_map_value, ← Category.assoc,
      TraceHistory.traceMap_iff_pathMap hD hb h hN]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨n, hn⟩ := (TraceHistory.traceMap_iff_pathMap hD hb u hN c d).mp hd
      refine ⟨n, (k n).symm.trans ?_⟩
      rw [← Category.assoc]
      exact (lifting_map_value hD L r _ _).mpr ⟨d, hn, rfl⟩
    · rintro ⟨n, hn⟩
      rw [← k, ← Category.assoc] at hn
      obtain ⟨d, hd, e⟩ := (lifting_map_value hD L r _ y).mp hn
      exact ⟨d, (TraceHistory.traceMap_iff_pathMap hD hb u hN c d).mpr ⟨n, hd⟩, e⟩

/-! ## Families of equations on names -/

variable {qE : E ⟶ Γ} {f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj} {e : E ⊗ N ⟶ (L (D ⨿ N)).obj}

omit [Regular C] in
theorem carry_map (qE : E ⟶ Γ) (qX : N ⟶ X) (r : D ⟶ Y) :
    carry E D N ≫ coprod.map r (qE ⊗ₘ qX) = (qE ⊗ₘ coprod.map r qX) ≫ carry Γ Y X := by
  refine casesOn_ext (fun T γ y => ?_) (fun T γ x => ?_)
  · rw [carry, carry, lift_inl_casesOn_assoc, lift_map_assoc, Category.assoc y, coprod.inl_map,
      ← Category.assoc y, lift_inl_casesOn, lift_snd_assoc, Category.assoc, lift_snd_assoc,
      coprod.inl_map, Category.assoc]
  · rw [carry, carry, lift_inr_casesOn_assoc, lift_map_assoc, Category.assoc x, coprod.inr_map,
      ← Category.assoc x, Category.assoc, coprod.inr_map, lift_map_assoc, ← Category.assoc x,
      lift_inr_casesOn]

/-- A family on names over a semantic family, with the parameter carried in the state. -/
theorem parametrized_adequate (a : Adequate hD L (qE ⊗ₘ qX) (coprod.map r qX) f e) :
    Adequate hD L (qE ⊗ₘ qX) (coprod.map r (qE ⊗ₘ qX)) (parametrized hD f)
      (parametrized hD e) := by
  have k : pairWith L (fst E N ≫ qE) ((qE ⊗ₘ qX) ≫ f) =
      (qE ⊗ₘ qX) ≫ pairWith L (fst Γ X) f := by
    rw [pairWith, pairWith, ← Category.assoc (qE ⊗ₘ qX), comp_lift, tensorHom_fst]
  rw [Adequate, parametrized, Category.assoc, ← Functor.map_comp, carry_map, Functor.map_comp,
    ← Category.assoc, PartialMapClassifier.pairWith_natural, a, k, parametrized, Category.assoc]

/-- **The iteration wrapper on program names.** Given a name for `f` the wrapper maintains a state
`x`, runs `f x`, returns on the first tag and updates the state on the second. It implements the
semantic iteration of the family. -/
theorem iterateFamily_adequate (a : Adequate hD L (qE ⊗ₘ qX) (coprod.map r qX) f e) :
    Adequate hD L (qE ⊗ₘ qX) r (iterateFamily hD hb hN f) (iterateFamily hD hb hN e) :=
  iterate_adequate hD hb hN (parametrized_adequate hD a)

include hb hN in
/-- The finite executions of the wrapper on program names have the exact semantic lengths. -/
theorem returnsIn_family (a : Adequate hD L (qE ⊗ₘ qX) (coprod.map r qX) f e) (n : T ⟶ 𝒩.N)
    (p : T ⟶ E) (c : T ⟶ N) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 (parametrized hD f) n (lift (p ≫ qE) (c ≫ qX)) y ↔
      ∃ d : T ⟶ D, ReturnsIn L 𝒩 (parametrized hD e) n (lift p c) d ∧ d ≫ r = y := by
  rw [← lift_map]
  exact returnsIn_adequate hD hb hN (parametrized_adequate hD a) n (lift p c) y

end FiniteReturns

/-! ## The codes of Theorem 39.2 -/

open Admitted IdealSubmonad
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)
open FiniteReturns AlgebraLift AlgebraRecursion

namespace AlgebraIteration

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable {X Y U P Q : (submonad ρ σ).Algebra} {T N N' D D' CX CY : C}

section Iteration

variable (q : N ⟶ (equations L hD X Y).A.carrier) (r : D ⟶ (solutions L hD X Y).A.carrier)

omit [HasFiniteCoproducts C] in
/-- **Theorem 39.2, the first square.** A projective presentation of the equations has a total map
of names over `(−)‡ : [X, L_Σ(Y + X)]Σ → [X, L_Σ Y]Σ`. -/
theorem exists_iterCode [IsRegularEpi r] (h : RegularProjective N) :
    ∃ iterCode : N ⟶ D, Denotes q r iterCode (iterationMap L hD X Y hb hN).f.arrow :=
  exists_denotes q r h _

variable {q r} {c : N ⟶ D}

/-- **Evaluation of the first square**: the code names the iteration of the named equation. -/
theorem iterCode_value (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow) (n : T ⟶ N)
    (x : T ⟶ X.A.carrier) : solValue hD ((n ≫ c) ≫ r) x =
      lift (n ≫ q) x ≫ iterateFamily hD hb hN (family L hD X Y hb) := by
  rw [← value_iterationMap hD hb hN, Category.assoc, show c ≫ r = q ≫ _ from h, Category.assoc]

/-- The equality includes the classified extents. -/
theorem iterCode_extent (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow) (n : T ⟶ N)
    (x : T ⟶ X.A.carrier) : Partial.extent (solValue hD ((n ≫ c) ≫ r) x) =
      pull (lift (n ≫ q) x) (Partial.extent (iterateFamily hD hb hN (family L hD X Y hb))) := by
  rw [iterCode_value hD hb hN h, Partial.extent_substitute]

/-- **The semidecidable witnesses**: the code returns `y` at `x` exactly when the named equation
returns `y` from `x` after some number of continuing steps. -/
theorem iterCode_returns (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow) (n : T ⟶ N)
    (x : T ⟶ X.A.carrier) (y : T ⟶ Y.A.carrier) :
    solValue hD ((n ≫ c) ≫ r) x = y ≫ (L Y.A.carrier).defined ↔ ∃ k : T ⟶ 𝒩.N,
      ReturnsIn L 𝒩 (parametrized hD (family L hD X Y hb)) k (lift (n ≫ q) x) y := by
  rw [iterCode_value hD hb hN h]
  exact iterate_value hD hb hN _ _ _

/-- The evaluation of a solution at a state, as a partial map. -/
abbrev solutionEval (L : ∀ A : C, PartialMapClassifier ρ σ A) (X Y : (submonad ρ σ).Algebra) :
    (solutions L hD X Y).A.carrier ⊗ X.A.carrier ⟶ (L Y.A.carrier).obj :=
  ((submonad ρ σ).eval X ((algebraMonad hD L).obj Y)).f.arrow

/-- The evaluation of an equation at a state, in the coordinates `|Y| + |X|`. It is the family
`family L hD X Y hb`. -/
theorem iterationMap_eval : (iterationMap L hD X Y hb hN).f.arrow ▷ X.A.carrier ≫
    solutionEval hD L X Y = iterateFamily hD hb hN (family L hD X Y hb) :=
  hom_ext_lift fun T f x => by
    rw [← Category.assoc, lift_whiskerRight]
    exact (lift_eval _ _ _ _ _).trans (value_iterationMap hD hb hN f x)

variable {qX : CX ⟶ X.A.carrier} {qY : CY ⟶ Y.A.carrier} {ev : D ⊗ CX ⟶ (L CY).obj}

/-- **Evaluation of the first square is an equality of partial maps**: an adequate evaluator for
the solutions, run on the code, is adequate for the iteration of the named equation. -/
theorem iterCode_evaluation (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow)
    (hev : Adequate hD L (r ⊗ₘ qX) qY (solutionEval hD L X Y) ev) :
    Adequate hD L (q ⊗ₘ qX) qY (iterateFamily hD hb hN (family L hD X Y hb)) (c ▷ CX ≫ ev) := by
  rw [← iterationMap_eval]
  exact hev.compiler_program c _ h

/-- **The wrapper and the code of the solution have the same evaluation.** The wrapper `e` runs the
equation; the code `c` is constructed without executing it. -/
theorem iterCode_wrapper (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow)
    (hev : Adequate hD L (r ⊗ₘ qX) qY (solutionEval hD L X Y) ev)
    {e : N ⊗ CX ⟶ (L (CY ⨿ CX)).obj}
    (he : Adequate hD L (q ⊗ₘ qX) (coprod.map qY qX) (family L hD X Y hb) e) :
    (c ▷ CX ≫ ev) ≫ (liftingFunctor hD L).map qY =
      iterateFamily hD hb hN e ≫ (liftingFunctor hD L).map qY :=
  (iterCode_evaluation hD hb hN h hev).same_denotation (iterateFamily_adequate hD hb hN he)

omit [HasFiniteCoproducts C] in
/-- **Parameters.** A code for a family of equations, followed by the code of the iteration, is a
code for the iterated family. -/
theorem denotes_iterateWith (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow)
    {p : N' ⟶ P.A.carrier} {e : N' ⟶ N}
    (f : (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj (Y ⨿ X))
    (he : Denotes p q e (curry (hasProducts σ) f).f.arrow) :
    Denotes p r (e ≫ c) (curry (hasProducts σ) (iterateWith hD hb hN f)).f.arrow := by
  rw [iterateWith, curry_uncurry]
  exact he.comp h

omit [HasFiniteCoproducts C] in
/-- The code of the iteration commutes with substitution in the parameter. -/
theorem denotes_iterateWith_substitute
    (h : Denotes q r c (iterationMap L hD X Y hb hN).f.arrow) {p : N' ⟶ P.A.carrier}
    {p' : D' ⟶ Q.A.carrier} {e : N' ⟶ N} {s : D' ⟶ N'} (t : Q ⟶ P)
    (f : (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj (Y ⨿ X))
    (he : Denotes p q e (curry (hasProducts σ) f).f.arrow) (hs : Denotes p' p s t.f.arrow) :
    Denotes p' r ((s ≫ e) ≫ c)
      (curry (hasProducts σ) (iterateWith hD hb hN (mapLeft t X ≫ f))).f.arrow := by
  refine denotes_iterateWith hD hb hN h _ ?_
  rw [AlgebraTrace.curry_mapLeft]
  exact hs.comp he

end Iteration

end AlgebraIteration

namespace AlgebraTrace

open AlgebraIteration

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable {X Y U P Q : (submonad ρ σ).Algebra} {T N N' D D' CX CY : C}

section Values

/-- The loop equation on the interface, `f ι_U`. -/
abbrev interface (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) :
    T ⟶ (equations L hD U Y).A.carrier :=
  f ≫ (restrict (coprod.inr : U ⟶ X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow

/-- The value `f (ι_X x)` of an entering equation at an external input. -/
abbrev entry (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) (x : T ⟶ X.A.carrier) :
    T ⟶ (L (Y ⨿ U).A.carrier).obj :=
  (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
    (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow)

variable (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier) {x : T ⟶ X.A.carrier}

omit [HasFiniteCoproducts C] in
/-- When the entry is defined the feedback continues from its value. -/
theorem value_of_entry {w : T ⟶ (Y ⨿ U).A.carrier}
    (h : entry hD f x = w ≫ (L (Y ⨿ U).A.carrier).defined) :
    solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      lift (interface hD f ≫ (iterationMap L hD U Y hb hN).f.arrow) w ≫
        (copair L hD U Y).f.arrow := by
  have e : ∀ a : T ⟶ (solutions L hD U Y).A.carrier,
      lift a (w ≫ (L (Y ⨿ U).A.carrier).defined) ≫
        PartialMapClassifier.strength L (solutions L hD U Y).A.carrier (Y ⨿ U).A.carrier =
          lift a w ≫ (L _).defined := fun a => by
    rw [Partial.strength_value, lift_fst, lift_snd, lift_fst, lift_snd]
    exact ⟨rfl, rfl⟩
  refine (value_traceMorphism hD hb hN f x).trans ?_
  rw [show (submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
    (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow) = w ≫ (L (Y ⨿ U).A.carrier).defined from h,
    ← Category.assoc, e, Category.assoc, unit_bind]

omit [HasFiniteCoproducts C] in
/-- A direct exit is the value of the feedback. -/
theorem value_of_direct {y : T ⟶ Y.A.carrier} (h : entry hD f x =
      (y ≫ (coprod.inl : Y ⟶ Y ⨿ U).f.arrow) ≫ (L (Y ⨿ U).A.carrier).defined) :
    solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      y ≫ (L Y.A.carrier).defined :=
  (value_of_entry hD hb hN f h).trans (lift_inl_copair hD _ y)

/-- An entry at the interface state `u` continues with the iteration of `f ι_U` from `u`. -/
theorem value_of_enter {u : T ⟶ U.A.carrier} (h : entry hD f x =
      (u ≫ (coprod.inr : U ⟶ Y ⨿ U).f.arrow) ≫ (L (Y ⨿ U).A.carrier).defined) :
    solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      lift (interface hD f) u ≫ iterateFamily hD hb hN (family L hD U Y hb) :=
  (value_of_entry hD hb hN f h).trans ((lift_inr_copair hD _ u).trans
    (value_iterationMap hD hb hN (interface hD f) u))

omit [HasFiniteCoproducts C] in
/-- Where the feedback is defined, so is the entry. -/
theorem exists_entry {y : T ⟶ Y.A.carrier}
    (h : solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      y ≫ (L Y.A.carrier).defined) :
    ∃ w : T ⟶ (Y ⨿ U).A.carrier, entry hD f x = w ≫ (L (Y ⨿ U).A.carrier).defined := by
  rw [show solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x = _ from
    value_traceMorphism hD hb hN f x, ← Category.assoc, bind_value] at h
  obtain ⟨p, hp, -⟩ := h
  rw [Partial.strength_value, lift_snd] at hp
  exact ⟨_, hp.2⟩

/-- **The semidecidable witnesses of feedback**: a value arises by a direct exit, or by an entry
followed by an exact finite return of the loop on the interface. -/
theorem value_cases {y : T ⟶ Y.A.carrier}
    (h : solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      y ≫ (L Y.A.carrier).defined) {Γ : C} {R : Subobject Γ} {t : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), entry hD (e ≫ f) (e ≫ x) =
      ((e ≫ y) ≫ (coprod.inl : Y ⟶ Y ⨿ U).f.arrow) ≫ (L (Y ⨿ U).A.carrier).defined →
        R.Factors (e ≫ t))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ U.A.carrier) (k : S ⟶ 𝒩.N), entry hD (e ≫ f) (e ≫ x) =
      (u ≫ (coprod.inr : U ⟶ Y ⨿ U).f.arrow) ≫ (L (Y ⨿ U).A.carrier).defined →
        ReturnsIn L 𝒩 (parametrized hD (family L hD U Y hb)) k (lift (interface hD (e ≫ f)) u)
          (e ≫ y) → R.Factors (e ≫ t)) : R.Factors t := by
  obtain ⟨w, hw⟩ := exists_entry hD hb hN f h
  have sub : ∀ {S : C} (e : S ⟶ T), entry hD (e ≫ f) (e ≫ x) =
      (e ≫ w) ≫ (L (Y ⨿ U).A.carrier).defined := fun e => by
    rw [entry, Category.assoc, Category.assoc, ← hw]
    exact (comp_valueAt _ _ _ e f _).symm
  have hs : ∀ {S : C} (e : S ⟶ T),
      solValue hD ((e ≫ f) ≫ (traceMorphism L hD hb hN X Y U).f.arrow) (e ≫ x) =
        (e ≫ y) ≫ (L Y.A.carrier).defined := fun e => by
    rw [Category.assoc, Category.assoc, ← h]
    exact (comp_valueAt _ _ _ e _ _).symm
  refine (coprod_isDisjointUnion hb Y U).cases w (fun S e y' hy' => h₁ e ?_)
    (fun S e u hu => ?_)
  · have k := sub e
    rw [hy'] at k
    have k' := (value_of_direct hD hb hN (e ≫ f) k).symm.trans (hs e)
    rwa [(cancel_mono _).mp k'] at k
  · have k := sub e
    rw [hu] at k
    obtain ⟨n, hn⟩ := (iterate_value hD hb hN _ _ _).mp
      ((value_of_enter hD hb hN (e ≫ f) k).symm.trans (hs e))
    exact h₂ e u n k hn

end Values

section Codes

variable (q : N ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
  (r : D ⟶ (solutions L hD X Y).A.carrier)

omit [HasFiniteCoproducts C] in
/-- **Theorem 39.2, the second square.** A projective presentation of the entering equations has a
total map of names over `Tr^U_+ : [X + U, L_Σ(Y + U)]Σ → [X, L_Σ Y]Σ`. -/
theorem exists_feedbackCode [IsRegularEpi r] (h : RegularProjective N) :
    ∃ feedbackCode : N ⟶ D, Denotes q r feedbackCode (traceMorphism L hD hb hN X Y U).f.arrow :=
  exists_denotes q r h _

variable {q r} {c : N ⟶ D}

omit [HasFiniteCoproducts C] in
/-- **Evaluation of the second square**: the code names the feedback of the named equation. -/
theorem feedbackCode_value (h : Denotes q r c (traceMorphism L hD hb hN X Y U).f.arrow)
    (n : T ⟶ N) (x : T ⟶ X.A.carrier) : solValue hD ((n ≫ c) ≫ r) x =
      solValue hD ((n ≫ q) ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x := by
  rw [Category.assoc, show c ≫ r = q ≫ _ from h, Category.assoc]

omit [HasFiniteCoproducts C] in
/-- The equality includes the classified extents. -/
theorem feedbackCode_extent (h : Denotes q r c (traceMorphism L hD hb hN X Y U).f.arrow)
    (n : T ⟶ N) (x : T ⟶ X.A.carrier) : Partial.extent (solValue hD ((n ≫ c) ≫ r) x) =
      pull (lift (n ≫ q) x) (Partial.extent ((traceMorphism L hD hb hN X Y U).f.arrow ▷ _ ≫
        solutionEval hD L X Y)) := by
  rw [feedbackCode_value hD hb hN h, ← Partial.extent_substitute, ← Category.assoc,
    lift_whiskerRight]
  exact congrArg Partial.extent (lift_eval _ _ _ _ _).symm

variable {qX : CX ⟶ X.A.carrier} {qY : CY ⟶ Y.A.carrier} {ev : D ⊗ CX ⟶ (L CY).obj}

omit [HasFiniteCoproducts C] in
/-- **Evaluation of the second square is an equality of partial maps.** -/
theorem feedbackCode_evaluation (h : Denotes q r c (traceMorphism L hD hb hN X Y U).f.arrow)
    (hev : Adequate hD L (r ⊗ₘ qX) qY (solutionEval hD L X Y) ev) :
    Adequate hD L (q ⊗ₘ qX) qY
      ((traceMorphism L hD hb hN X Y U).f.arrow ▷ _ ≫ solutionEval hD L X Y) (c ▷ CX ≫ ev) :=
  hev.compiler_program c _ h

omit [HasFiniteCoproducts C] in
/-- **Parameters.** A code for a family of entering equations, followed by the code of the
feedback, is a code for the feedback of the family. -/
theorem denotes_traceWith (h : Denotes q r c (traceMorphism L hD hb hN X Y U).f.arrow)
    {p : N' ⟶ P.A.carrier} {e : N' ⟶ N}
    (f : (submonad ρ σ).productAlgebra P (X ⨿ U) ⟶ (algebraMonad hD L).obj (Y ⨿ U))
    (he : Denotes p q e (curry (hasProducts σ) f).f.arrow) :
    Denotes p r (e ≫ c) (curry (hasProducts σ) (traceWith hD hb hN f)).f.arrow := by
  rw [traceWith, curry_uncurry]
  exact he.comp h

omit [HasFiniteCoproducts C] in
/-- The code of the feedback commutes with substitution in the parameter. -/
theorem denotes_traceWith_substitute
    (h : Denotes q r c (traceMorphism L hD hb hN X Y U).f.arrow) {p : N' ⟶ P.A.carrier}
    {p' : D' ⟶ Q.A.carrier} {e : N' ⟶ N} {s : D' ⟶ N'} (t : Q ⟶ P)
    (f : (submonad ρ σ).productAlgebra P (X ⨿ U) ⟶ (algebraMonad hD L).obj (Y ⨿ U))
    (he : Denotes p q e (curry (hasProducts σ) f).f.arrow) (hs : Denotes p' p s t.f.arrow) :
    Denotes p' r ((s ≫ e) ≫ c)
      (curry (hasProducts σ) (traceWith hD hb hN (mapLeft t (X ⨿ U) ≫ f))).f.arrow := by
  refine denotes_traceWith hD hb hN h _ ?_
  rw [curry_mapLeft]
  exact hs.comp he

end Codes

end AlgebraTrace

/-! ### The running processes of the codes -/

namespace PresentedComputation.Implemented

open AlgebraIteration AlgebraTrace

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {hD : IsDominance ρ σ}
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable (hb : σ.Factors (Truth.bot ρ)) {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)
variable {X Y U : PresentedSort ρ σ}

/-- **The guarded finite-completion equation on names**, for iteration. -/
theorem eventualResult_iterate (φ : Implemented L hD X (Y.sum hb X)) :
    (runFamily 𝒩 hD hb φ.code).eventualResult L hN = (φ.iterate hb hN).code := rfl

/-- **The guarded finite-completion equation on names**, for feedback. -/
theorem eventualResult_trace (φ : Implemented L hD (X.sum hb U) (Y.sum hb U)) :
    (execFamily 𝒩 hD hb φ.code).eventualResult L hN = (φ.trace hb hN).code :=
  eventualResult_exec 𝒩 hD hb hN φ.code

/-- **The finite paths of the feedback wrapper** are names of the semantic finite paths `c bⁿ a`,
uniformly in the length. -/
theorem path_trace (φ : Implemented L hD (X.sum hb U) (Y.sum hb U)) :
    Adequate hD L (𝒩.N ◁ X.cover) Y.cover
      (TraceHistory.pathMap 𝒩 hD hb (carrierMap hD hb φ.den))
      (TraceHistory.pathMap 𝒩 hD hb φ.code) := by
  refine pathMap_adequate (qU := U.cover) hD hb ?_
  have k := code_equation hb φ
  have e : coprod.map X.cover U.cover ≫ (splitIso hb X.sort U.sort).inv =
      (X.sum hb U).cover := by
    rw [← PresentedSort.sumCover_split hb, ← splitIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  rw [carrierMap, Adequate, reassoc_of% e]
  exact k

end PresentedComputation.Implemented

/-! ### Common refinements -/

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- **Common refinement.** Codes over two pairs of covers agree on every common refinement of the
source covers. -/
theorem code_agree_on_refinement {N N' D D' W A B : C} {q : N ⟶ A} {q' : N' ⟶ A} {r : D ⟶ B}
    {r' : D' ⟶ B} {c : N ⟶ D} {c' : N' ⟶ D'} {f : A ⟶ B} (h : Denotes q r c f)
    (h' : Denotes q' r' c' f) (a : W ⟶ N) (b : W ⟶ N') (e : a ≫ q = b ≫ q') :
    (a ≫ c) ≫ r = (b ≫ c') ≫ r' := by
  rw [Category.assoc, show c ≫ r = q ≫ f from h, Category.assoc,
    show c' ≫ r' = q' ≫ f from h', reassoc_of% e]

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- A code lifts along refinements of both covers, and the lift is a code of the same map. -/
theorem exists_refined_code {N D W V A B : C} {q : N ⟶ A} {r : D ⟶ B} {c : N ⟶ D} {f : A ⟶ B}
    (h : Denotes q r c f) (hW : RegularProjective W) (a : W ⟶ N) (b : V ⟶ D) [IsRegularEpi b] :
    ∃ c' : W ⟶ V, c' ≫ b = a ≫ c ∧ Denotes (a ≫ q) (b ≫ r) c' f := by
  obtain ⟨c', hc'⟩ := hW b (a ≫ c)
  refine ⟨c', hc', ?_⟩
  rw [Denotes, reassoc_of% hc', show c ≫ r = q ≫ f from h, Category.assoc]

end EffectiveDomainTheory
