import EffectiveDomainTheory.PartialFunctions.Recursion.TraceHistories

/-!
# Total continuations and iteration as feedback (Remark 34.12, Lemma 34.15)

* **Remark 34.12.** "For a total continuation `ν : X → X`, the equation `a = aν` admits every
  constant partial value." The step `continuing ν = η ι_X ν` only continues, and `b` solves its
  equation exactly when `b = b ν` (`FiniteReturns.continuing_solution_iff`). So every constant
  partial value is a solution (`FiniteReturns.const_solution`), and the iteration is everywhere
  undefined (`FiniteReturns.iterate_continuing`). For `X = Y = 1` and `f = η ι_X`, "both immediate
  return and the undefined map solve it, and the latter is least"
  (`FiniteReturns.immediate_return_solution`, `FiniteReturns.undefined_solution`,
  `FiniteReturns.iterate_unit`), and the two solutions differ unless the topos is degenerate
  (`FiniteReturns.degenerate_of_immediate_eq_undefined`). The same statements hold for morphisms
  of algebras (`AlgebraIteration.continuing_solution`, `AlgebraIteration.const_solution`).
* **Lemma 34.15.** `Tr^X([f, f]) = [η_Y, f‡]⋆ f = f‡` (`FiniteReturns.traceMap_copair`, and
  `AlgebraIteration.traceHom_copair` for algebras). "The domain `R_n(f)` corresponds to the
  histories with exactly `n` passages through the feedback interface": the object of exact returns
  of `f` is isomorphic to the object of complete histories of `[f, f]`, over the source and the
  output, and the length of a return is the number of the visited interface states
  (`TraceHistory.returnIso` and its three equations; `TraceHistory.returnsIn_iff_valid` for a
  given `n`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace FiniteReturns

open PartialMapClassifier (bind bind_value unit_bind bind_unit)

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {S T X Y : C} {𝒩 : NumeralObject C}

/-! ## Total continuations -/

variable (L Y) in
/-- The step `η ι_X ν : X → L_Σ(Y + X)`, which always continues, with the next state `ν x`. -/
def continuing (ν : X ⟶ X) : X ⟶ (L (Y ⨿ X)).obj := ν ≫ coprod.inr ≫ (L (Y ⨿ X)).defined

section Solutions

variable (hD : IsDominance ρ σ) (ν : X ⟶ X)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `[η_Y, b]⋆ (η ι_X ν) = b ν`. -/
theorem continuing_bind (b : X ⟶ (L Y).obj) :
    continuing L Y ν ≫ bind hD L (coprod.desc (L Y).defined b) = ν ≫ b := by
  rw [continuing, Category.assoc, Category.assoc, unit_bind, coprod.inr_desc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- The solutions for a total continuation `ν` are the partial maps with `a = a ν`. -/
theorem continuing_solution_iff (b : X ⟶ (L Y).obj) :
    continuing L Y ν ≫ bind hD L (coprod.desc (L Y).defined b) = b ↔ b = ν ≫ b := by
  rw [continuing_bind]
  exact eq_comm

omit [MonoidalClosed C] in
/-- **Remark 34.12.** Every constant partial value solves the equation of a total
continuation. -/
theorem const_solution (c : 𝟙_ C ⟶ (L Y).obj) :
    continuing L Y ν ≫ bind hD L (coprod.desc (L Y).defined (toUnit X ≫ c)) = toUnit X ≫ c := by
  rw [continuing_bind, ← Category.assoc, comp_toUnit]

/-- The iteration of a total continuation is everywhere undefined. -/
theorem iterate_continuing (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    iterate hD hb hN (continuing L Y ν) = toUnit X ≫ undefined L hD hb Y :=
  (iterate_least hD hb hN _ (ExtLE.of_eq (const_solution hD ν (undefined L hD hb Y)))).antisymm
    (undefined_extLE hD hb _)

end Solutions

section Unit

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

omit [MonoidalClosed C] in
/-- For `X = Y = 1` and `f = η ι_X`, immediate return is a solution. -/
theorem immediate_return_solution :
    continuing L (𝟙_ C) (𝟙 (𝟙_ C)) ≫ bind hD L (coprod.desc (L (𝟙_ C)).defined
      (L (𝟙_ C)).defined) = (L (𝟙_ C)).defined := by
  rw [continuing_bind, Category.id_comp]

/-- For `X = Y = 1` and `f = η ι_X`, the undefined map is a solution. -/
theorem undefined_solution :
    continuing L (𝟙_ C) (𝟙 (𝟙_ C)) ≫ bind hD L (coprod.desc (L (𝟙_ C)).defined
      (undefined L hD hb (𝟙_ C))) = undefined L hD hb (𝟙_ C) := by
  rw [continuing_bind, Category.id_comp]

/-- For `X = Y = 1` and `f = η ι_X`, the least solution is the undefined map. -/
theorem iterate_unit (hN : Overt ρ σ 𝒩.N) :
    iterate hD hb hN (continuing L (𝟙_ C) (𝟙 (𝟙_ C))) = undefined L hD hb (𝟙_ C) := by
  rw [iterate_continuing, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp]

omit [HasFiniteCoproducts C] in
/-- The two solutions differ, unless the topos is degenerate. -/
theorem degenerate_of_immediate_eq_undefined
    (h : (L (𝟙_ C)).defined = undefined L hD hb (𝟙_ C)) : Truth.Degenerate ρ (𝟙_ C) :=
  (undefined_value hD hb (𝟙 _) (𝟙 _)).mp (by rw [← h])

end Unit

/-! ## Iteration as feedback -/

section Copair

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- The first equality of Lemma 34.15, `Tr^X([f, f]) = [η_Y, f‡]⋆ f`. -/
theorem traceMap_copair_eq_bind : traceMap hD hb hN (coprod.desc f f) =
    f ≫ bind hD L (coprod.desc (L Y).defined (iterate hD hb hN f)) := by
  rw [traceMap, coprod.inl_desc, coprod.inr_desc]

/-- **Lemma 34.15**: `Tr^X([f, f]) = f‡`. -/
theorem traceMap_copair : traceMap hD hb hN (coprod.desc f f) = iterate hD hb hN f := by
  rw [traceMap_copair_eq_bind, iterate_fixed]

end Copair

end FiniteReturns

/-! ## Exact returns as histories -/

namespace TraceHistory

open FiniteReturns

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {S T X Y : C} {𝒩 : NumeralObject C} {f : X ⟶ (L (Y ⨿ X)).obj}

/-- The two copies of `f` have the same histories: the first call uses the external copy of `X`,
and every continuation the other one. -/
theorem valid_copair_iff {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 X} {y : T ⟶ Y} :
    Valid (coprod.desc f f) (x ≫ coprod.inl) l y ↔
      Valid (coprod.desc f f) (x ≫ coprod.inr) l y := by
  have key : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y) (i j : X ⟶ X ⨿ X),
      i ≫ coprod.desc f f = f → j ≫ coprod.desc f f = f →
      ∀ l : T ⟶ ListObject.obj ρ 𝒩 X, Valid (coprod.desc f f) (x ≫ i) l y →
        Valid (coprod.desc f f) (x ≫ j) l y := by
    intro T x y i j hi hj l h
    refine ListObject.cases_on (R := valid 𝒩 (coprod.desc f f)) (w := lift l (lift (x ≫ j) y)) l
      (fun S e he => ?_) (fun S e u l' he => ?_)
    · have k := h.comp e
      rw [he, valid_nil, Exits, ← Category.assoc, Category.assoc, hi] at k
      rw [comp_lift, comp_lift, he]
      refine (valid_nil _ _ _).mpr ?_
      rw [Exits, ← Category.assoc, Category.assoc, hj, k]
    · have k := h.comp e
      rw [he, valid_cons, Enters, ← Category.assoc, Category.assoc, hi] at k
      rw [comp_lift, comp_lift, he]
      refine (valid_cons _ _ _ _ _).mpr ⟨?_, k.2⟩
      rw [Enters, ← Category.assoc, Category.assoc, hj, k.1]
  exact ⟨key x y _ _ (coprod.inl_desc ..) (coprod.inr_desc ..) l,
    key x y _ _ (coprod.inr_desc ..) (coprod.inl_desc ..) l⟩

/-- The number of passages of a history of `[f, f]` through the feedback interface is the number of
the steps of the return of `f`. -/
theorem returnsIn_of_valid {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 X} {y : T ⟶ Y}
    (h : Valid (coprod.desc f f) (x ≫ coprod.inl) l y) :
    ReturnsIn L 𝒩 f (l ≫ ListObject.length) x y := by
  have k := valid_returnsIn (valid_copair_iff.mp h)
  rwa [coprod.inr_desc] at k

/-- **`R_n(f)` consists of the histories with exactly `n` passages through the feedback
interface.** -/
theorem returnsIn_iff_valid {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} :
    ReturnsIn L 𝒩 f n x y ↔ ∃ l : T ⟶ ListObject.obj ρ 𝒩 X,
      Valid (coprod.desc f f) (x ≫ coprod.inl) l y ∧ l ≫ ListObject.length = n := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := exists_valid_of_returnsIn (f := coprod.desc f f) (𝒩 := 𝒩) (n := n) (u := x)
      (y := y) (by rwa [coprod.inr_desc])
    have hl' := valid_copair_iff.mpr hl
    exact ⟨l, hl', returnsIn_length_unique (returnsIn_of_valid hl') h⟩
  · rintro ⟨l, hl, rfl⟩
    exact returnsIn_of_valid hl

variable (𝒩 f) in
/-- The list of the interface states of an exact return. -/
theorem exists_returnStates : ∃ l : returnObject L 𝒩 f ⟶ ListObject.obj ρ 𝒩 X,
    Valid (coprod.desc f f) (source L 𝒩 f ≫ coprod.inl) l (output L 𝒩 f) ∧
      l ≫ ListObject.length = length L 𝒩 f :=
  returnsIn_iff_valid.mp (returnsIn_self L 𝒩 f)

variable (𝒩 f) in
/-- The return with the length, source and output of a history. -/
theorem returnsIn_history : ReturnsIn L 𝒩 f (states (𝒩 := 𝒩) (coprod.desc f f) ≫ ListObject.length)
    (initialState (coprod.desc f f)) (finalOutput (coprod.desc f f)) :=
  returnsIn_of_valid (valid_states _)

variable (𝒩 f) in
/-- **The exact returns of `f` are the complete histories of `[f, f]`.** -/
def returnIso : returnObject L 𝒩 f ≅ historyObject 𝒩 (coprod.desc f f) where
  hom := mkHistory (exists_returnStates 𝒩 f).choose_spec.1
  inv := mkReturn (returnsIn_history 𝒩 f)
  hom_inv_id := by
    refine returnObject_ext ?_ ?_ ?_
    · rw [Category.assoc, mkReturn_length, ← Category.assoc, mkHistory_states, Category.id_comp,
        (exists_returnStates 𝒩 f).choose_spec.2]
    · rw [Category.assoc, mkReturn_source, mkHistory_initial, Category.id_comp]
    · rw [Category.assoc, mkReturn_output, mkHistory_final, Category.id_comp]
  inv_hom_id := by
    have := mono_initial 𝒩 (coprod.desc f f)
    rw [← cancel_mono (initialState (𝒩 := 𝒩) (coprod.desc f f)), Category.assoc,
      mkHistory_initial, mkReturn_source, Category.id_comp]

/-- The isomorphism preserves the source. -/
theorem returnIso_initial : (returnIso 𝒩 f).hom ≫ initialState (coprod.desc f f) = source L 𝒩 f :=
  mkHistory_initial (exists_returnStates 𝒩 f).choose_spec.1

/-- The isomorphism preserves the output. -/
theorem returnIso_final : (returnIso 𝒩 f).hom ≫ finalOutput (coprod.desc f f) = output L 𝒩 f :=
  mkHistory_final (exists_returnStates 𝒩 f).choose_spec.1

/-- **The length of a return is the number of passages through the feedback interface.** -/
theorem returnIso_length :
    (returnIso 𝒩 f).hom ≫ states (coprod.desc f f) ≫ ListObject.length = length L 𝒩 f := by
  rw [← Category.assoc, returnIso, mkHistory_states, (exists_returnStates 𝒩 f).choose_spec.2]

end TraceHistory

/-! ## Algebras -/

namespace AlgebraIteration

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion FiniteReturns
open Partial (algebraMonad)

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable [HasFiniteCoproducts (submonad ρ σ).Algebra] {X Y : (submonad ρ σ).Algebra}
variable (hD : IsDominance ρ σ)

omit [HasFiniteCoproducts C] in
/-- **Remark 34.12** for algebras: the solutions for a total continuation `ν` are the maps with
`a = a ν`. -/
theorem continuing_solution (ν : X ⟶ X) (b : X ⟶ (algebraMonad hD L).obj Y) :
    ((ν ≫ (coprod.inr : X ⟶ Y ⨿ X)) ≫ (algebraMonad hD L).η.app (Y ⨿ X)) ≫
      kleisliExt (algebraMonad hD L) (coprod.desc ((algebraMonad hD L).η.app Y) b) = ν ≫ b := by
  rw [Category.assoc, Category.assoc, unit_kleisliExt, coprod.inr_desc]

omit [HasFiniteCoproducts C] in
/-- **Remark 34.12** for algebras: every constant partial value is a solution. -/
theorem const_solution (ν : X ⟶ X)
    (c : (submonad ρ σ).terminalAlgebra ⟶ (algebraMonad hD L).obj Y) :
    ((ν ≫ (coprod.inr : X ⟶ Y ⨿ X)) ≫ (algebraMonad hD L).η.app (Y ⨿ X)) ≫
      kleisliExt (algebraMonad hD L) (coprod.desc ((algebraMonad hD L).η.app Y)
        ((submonad ρ σ).terminalIsTerminal.from X ≫ c)) =
      (submonad ρ σ).terminalIsTerminal.from X ≫ c := by
  rw [continuing_solution, ← Category.assoc,
    (submonad ρ σ).terminalIsTerminal.hom_ext (ν ≫ _) ((submonad ρ σ).terminalIsTerminal.from X)]

variable {𝒩 : NumeralObject C} (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **Lemma 34.15** for algebras: `Tr^X([f, f]) = f‡`. -/
theorem traceHom_copair (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    AlgebraTrace.traceHom hD hb hN (coprod.desc f f) = iterateHom hD hb hN f := by
  rw [AlgebraTrace.traceHom, coprod.inr_desc, ← Category.assoc, coprod.inl_desc, iterateHom_fixed]

end AlgebraIteration

end EffectiveDomainTheory
