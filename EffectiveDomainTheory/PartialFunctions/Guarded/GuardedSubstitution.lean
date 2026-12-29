import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedExecution

/-!
# Parameter substitution in guarded execution (Theorem 34.24)

The equalities of Theorem 34.24 include parameter substitution, because every construction of
Definition 34.23 is stable under pullback.

Let `h : X + U → L_Σ(Y + U)` and `h' : X' + U' → L_Σ(Y + U')` satisfy
`h ∘ (r + s) = L_Σ(Y + s) ∘ h'`. Then, along `r : X' → X`:

* the branches of `h'` are those of `h` (`branchD_uniform`, `branchA_uniform`), and so are its
  finite paths, with their returned values (`pathMap_uniform`);
* the guarded entering process of `h'` is the pullback of that of `h` (`guardedBaseChange`), and so
  are its completed strata (`execFamily_uniform`) and its unfinished part
  (`execUnfinished_uniform`);
* the eventual result of `GExec_{U'}(h')` is the pullback of that of `GExec_U(h)`
  (`eventualResult_exec_uniform`), and `Tr^{U'}(h') = Tr^U(h) ∘ r` (`traceMap_uniform`).

A family `g : Γ × (X + U) → L_Σ(Y + U)` of feedback arrows is one feedback arrow whose states carry
the parameter (`feedbackParametrized`). Substitution along `u : Δ → Γ` is the case `r = u × X`,
`s = u × U`: it commutes with the guarded entering process (`guardedParameter`), its completion
(`eventualResult_exec_parameter`) and the trace (`traceFamily_substitute`). A constant family is
executed pointwise (`traceFamily_const`). For `Run(f)` the corresponding statements are
`runParameter` and `eventualResult_run_uniform`, `eventualResult_run_parameter`.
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
variable {S T U V W X Y Z X' U' Γ Δ : C}

namespace FiniteReturns

open InverseDiagram FiniteSums
open PartialMapClassifier (liftingFunctor)

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-! ## Iteration -/

section Iteration

variable (hN : Overt ρ σ 𝒩.N) {f : X ⟶ (L (Y ⨿ X)).obj} {k : Z ⟶ (L (Y ⨿ Z)).obj} {r : Z ⟶ X}

/-- **Substitution in `Res(Run(f))`**: the completion of `Run(k) ≅ r* Run(f)` is the pullback of
the completion of `Run(f)`. -/
theorem eventualResult_run_uniform
    (h : r ≫ f = k ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    r ≫ (runFamily 𝒩 hD hb f).eventualResult L hN = (runFamily 𝒩 hD hb k).eventualResult L hN :=
  iterate_uniform hD hb hN h

/-- **Parameter substitution in `Res(Run(f))`**, for a family `g : Γ × X → L_Σ(Y + X)`. -/
theorem eventualResult_run_parameter (u : Δ ⟶ Γ) (g : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) :
    u ▷ X ≫ (runFamily 𝒩 hD hb (parametrized hD g)).eventualResult L hN =
      (runFamily 𝒩 hD hb (parametrized hD (u ▷ X ≫ g))).eventualResult L hN :=
  eventualResult_run_uniform 𝒩 hD hb hN (parametrized_substitute hD u g)

end Iteration

/-! ## Values in a sum -/

section Values

/-- `L_Σ(Y + s)` has a value in `Y` exactly when its argument does. -/
theorem map_inl_value (s : U' ⟶ U) (w : T ⟶ (L (Y ⨿ U')).obj) (y : T ⟶ Y) :
    w ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s) =
        (y ≫ coprod.inl) ≫ (L (Y ⨿ U)).defined ↔
      w = (y ≫ coprod.inl) ≫ (L (Y ⨿ U')).defined := by
  have hu := coprod_isDisjointUnion ρ Y U'
  have hv := coprod_isDisjointUnion ρ Y U
  have := hu.mono_left
  have := hv.mono_left
  rw [Partial.map_value hD]
  constructor
  · rintro ⟨v, hw, hy⟩
    have hf : (Subobject.mk (coprod.inl : Y ⟶ Y ⨿ U')).Factors v := hu.cases v
      (fun S e y' hy' => by
        rw [hy']; exact (Subobject.mk_factors_iff _ _).mpr ⟨y', rfl⟩)
      (fun S e z' hz' => by
        refine (hv.disjoint (e ≫ y) (z' ≫ s) ?_).factors _ _
        rw [Category.assoc, hy, ← Category.assoc, hz', Category.assoc, coprod.inr_map,
          Category.assoc])
    obtain ⟨y', hy'⟩ : ∃ y' : T ⟶ Y, y' ≫ coprod.inl = v :=
      (Subobject.mk_factors_iff (coprod.inl : Y ⟶ Y ⨿ U') v).mp hf
    have e : y' = y := by
      rw [← cancel_mono (coprod.inl : Y ⟶ Y ⨿ U), hy, ← hy', Category.assoc, coprod.inl_map,
        Category.id_comp]
    rw [hw, ← hy', e]
  · intro hy
    exact ⟨y ≫ coprod.inl, hy, by rw [Category.assoc, coprod.inl_map, Category.id_comp]⟩

/-- The values of `L_Σ(Y + s)` in `U` are the images of those of its argument in `U'`. -/
theorem map_inr_value (s : U' ⟶ U) (w : T ⟶ (L (Y ⨿ U')).obj) (z : T ⟶ U) :
    w ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s) =
        (z ≫ coprod.inr) ≫ (L (Y ⨿ U)).defined ↔
      ∃ z' : T ⟶ U', w = (z' ≫ coprod.inr) ≫ (L (Y ⨿ U')).defined ∧ z' ≫ s = z := by
  have hu := coprod_isDisjointUnion ρ Y U'
  have hv := coprod_isDisjointUnion ρ Y U
  have := hu.mono_right
  have := hv.mono_right
  rw [Partial.map_value hD]
  constructor
  · rintro ⟨v, hw, hy⟩
    have hf : (Subobject.mk (coprod.inr : U' ⟶ Y ⨿ U')).Factors v := hu.cases v
      (fun S e y' hy' => by
        refine (hv.disjoint y' (e ≫ z) ?_).factors _ _
        rw [Category.assoc, hy, ← Category.assoc, hy', Category.assoc, coprod.inl_map,
          Category.id_comp])
      (fun S e z' hz' => by
        rw [hz']; exact (Subobject.mk_factors_iff _ _).mpr ⟨z', rfl⟩)
    obtain ⟨z', hz'⟩ : ∃ z' : T ⟶ U', z' ≫ coprod.inr = v :=
      (Subobject.mk_factors_iff (coprod.inr : U' ⟶ Y ⨿ U') v).mp hf
    refine ⟨z', by rw [hw, hz'], ?_⟩
    rw [← cancel_mono (coprod.inr : U ⟶ Y ⨿ U), hy, ← hz', Category.assoc, Category.assoc,
      coprod.inr_map]
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z' ≫ coprod.inr, hz', by rw [Category.assoc, Category.assoc, coprod.inr_map]⟩

end Values

/-! ## Feedback -/

section Feedback

variable {h : X ⨿ U ⟶ (L (Y ⨿ U)).obj} {h' : X' ⨿ U' ⟶ (L (Y ⨿ U')).obj}
variable {r : X' ⟶ X} {s : U' ⟶ U}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inl_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    r ≫ coprod.inl ≫ h =
      (coprod.inl ≫ h') ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s) := by
  rw [Category.assoc, ← e, coprod.inl_map_assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inr_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    s ≫ coprod.inr ≫ h =
      (coprod.inr ≫ h') ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s) := by
  rw [Category.assoc, ← e, coprod.inr_map_assoc]

/-- `d' = d ∘ r`. -/
theorem branchD_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    r ≫ branchD hD hb h = branchD hD hb h' :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [← Category.assoc, exitMap_value, exitMap_value, Category.assoc, inl_uniform hD e,
      ← Category.assoc, map_inl_value]

/-- `a ∘ r = L_Σ(s) ∘ a'`, on values. -/
theorem branchA_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) (x : T ⟶ X') (z : T ⟶ U) :
    (x ≫ r) ≫ branchA hD hb h = z ≫ (L U).defined ↔
      ∃ z' : T ⟶ U', x ≫ branchA hD hb h' = z' ≫ (L U').defined ∧ z' ≫ s = z := by
  rw [nextMap_value, Category.assoc, inl_uniform hD e, ← Category.assoc, map_inr_value]
  exact exists_congr fun z' => and_congr_left fun _ => (nextMap_value hD hb _ _ _).symm

/-- `c bⁿ a ∘ r = c' b'ⁿ a'`, uniformly in `n`. -/
theorem loopMap_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    (𝒩.N ◁ r) ≫ loopMap 𝒩 hD hb h = loopMap 𝒩 hD hb h' :=
  PartialMapClassifier.hom_ext _ fun p y => by
    obtain ⟨n, x, rfl⟩ := exists_eq_lift p
    rw [← Category.assoc, lift_whiskerLeft, loopMap_value, loopMap_value]
    constructor
    · rintro ⟨z, hz, hr⟩
      obtain ⟨z', hz', rfl⟩ := (branchA_uniform hD hb e x z).mp hz
      exact ⟨z', hz', (returnsIn_uniform hD (inr_uniform hD e) n z' y).mp hr⟩
    · rintro ⟨z', hz', hr⟩
      exact ⟨z' ≫ s, (branchA_uniform hD hb e x _).mpr ⟨z', hz', rfl⟩,
        (returnsIn_uniform hD (inr_uniform hD e) n z' y).mpr hr⟩

/-- **The finite paths of `h'` are the pullbacks of those of `h`**, with the same returned
values. -/
theorem pathMap_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    (𝒩.N ◁ r) ≫ TraceHistory.pathMap 𝒩 hD hb h = TraceHistory.pathMap 𝒩 hD hb h' := by
  rw [TraceHistory.pathMap, NumeralObject.whiskerLeft_natCases, branchD_uniform hD hb e,
    loopMap_uniform 𝒩 hD hb e, TraceHistory.pathMap]

/-- **The completed strata of `GExec_{U'}(h')` are the pullbacks of those of `GExec_U(h)`.** -/
theorem execFamily_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    pull (𝒩.N ◁ r) (execFamily 𝒩 hD hb h).strata = (execFamily 𝒩 hD hb h').strata := by
  rw [execFamily_strata, execFamily_strata, ← pathMap_uniform 𝒩 hD hb e]
  refine subobject_ext fun T n x => ?_
  rw [holds_pull, Partial.factors_extent, Partial.factors_extent]
  simp only [Category.assoc]

theorem enterExtent_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) (R : Subobject (𝒩.N ⊗ U)) :
    pull (𝒩.N ◁ r) (enterExtent (enteringValue hD hb h) R) =
      enterExtent (enteringValue hD hb h') (pull (𝒩.N ◁ s) R) := by
  refine subobject_ext fun T n x => ?_
  rw [holds_pull, lift_whiskerLeft, factors_entered, factors_entered]
  constructor
  · rintro ⟨z, hz, hr⟩
    obtain ⟨z', hz', rfl⟩ := (branchA_uniform hD hb e x z).mp hz
    exact ⟨z', hz', by rwa [holds_pull, lift_whiskerLeft]⟩
  · rintro ⟨z', hz', hr⟩
    rw [holds_pull, lift_whiskerLeft] at hr
    exact ⟨z' ≫ s, (branchA_uniform hD hb e x _).mpr ⟨z', hz', rfl⟩, hr⟩

/-- **The unfinished part of `GExec_{U'}(h')` is the pullback of that of `GExec_U(h)`.** -/
theorem execUnfinished_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    pull (𝒩.N ◁ r) (execUnfinished 𝒩 hD hb h) = execUnfinished 𝒩 hD hb h' := by
  rw [execUnfinished, pull_shift, enterExtent_uniform 𝒩 hD hb e,
    survive_uniform 𝒩 hD hb (inr_uniform hD e), execUnfinished]

theorem guardedExtent_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    pull (𝒩.N ◁ r) (guardedExtent 𝒩 hD hb h) = guardedExtent 𝒩 hD hb h' := by
  have hd : ∀ ⦃T : C⦄ (x : T ⟶ X') (y : T ⟶ Y), (x ≫ r) ≫ branchD hD hb h =
      y ≫ (L Y).defined ↔ x ≫ branchD hD hb h' = y ≫ (L Y).defined := fun T x y => by
    rw [Category.assoc, branchD_uniform hD hb e]
  have hrun := running_uniform (𝒩 := 𝒩) hD (inr_uniform hD e)
  refine subobject_ext fun T n x => ?_
  rw [holds_pull, lift_whiskerLeft]
  constructor
  · intro hp
    refine 𝒩.cases_on ρ n (fun S d hd' => ?_) (fun S d m hm => ?_)
    · rw [comp_lift, hd']
      exact guardedExtent_zero 𝒩 hD hb h' _
    · have hp' := holds_precomp hp d
      rw [comp_lift, hm, ← Category.assoc d x] at hp'
      rw [comp_lift, hm]
      refine guardedExtent_succ_cases 𝒩 hD hb h hp' (fun S' c y hy => ?_)
        (fun S' c z hz hr => ?_)
      · rw [← Category.assoc c, hd] at hy
        rw [comp_lift, ← Category.assoc c m]
        exact guardedExtent_direct 𝒩 hD hb h' _ hy
      · rw [← Category.assoc c, branchA_uniform hD hb e] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        rw [comp_lift, ← Category.assoc c m]
        refine guardedExtent_enter 𝒩 hD hb h' hz' ?_
        rwa [← hrun, holds_pull, lift_whiskerLeft]
  · intro hp
    refine 𝒩.cases_on ρ n (fun S d hd' => ?_) (fun S d m hm => ?_)
    · rw [comp_lift, hd']
      exact guardedExtent_zero 𝒩 hD hb h _
    · have hp' := holds_precomp hp d
      rw [comp_lift, hm] at hp'
      rw [comp_lift, hm]
      refine guardedExtent_succ_cases 𝒩 hD hb h' hp' (fun S' c y hy => ?_)
        (fun S' c z hz hr => ?_)
      · have hy' : (c ≫ d ≫ x ≫ r) ≫ branchD hD hb h = y ≫ (L Y).defined := by
          have k := (hd _ _).mpr hy
          simpa only [Category.assoc] using k
        rw [comp_lift, ← Category.assoc c m]
        exact guardedExtent_direct 𝒩 hD hb h _ hy'
      · have hz' : (c ≫ d ≫ x ≫ r) ≫ branchA hD hb h = (z ≫ s) ≫ (L U).defined := by
          have k := (branchA_uniform hD hb e (c ≫ d ≫ x) _).mpr ⟨z, hz, rfl⟩
          simpa only [Category.assoc] using k
        rw [comp_lift, ← Category.assoc c m]
        refine guardedExtent_enter 𝒩 hD hb h hz' ?_
        rwa [← hrun, holds_pull, lift_whiskerLeft] at hr

/-- **Substitution in the guarded entering process**: `r* GExec_U(h) ≅ GExec_{U'}(h')`, over `X'`
and over the stages. -/
def guardedBaseChange (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    baseChange r (guardedExec 𝒩 hD hb h) ≅ guardedExec 𝒩 hD hb h' :=
  HasExtent.iso (P := guardedExtent 𝒩 hD hb h')
    (by
      rw [← guardedExtent_uniform 𝒩 hD hb e]
      exact (guardedExec_hasExtent 𝒩 hD hb h).baseChange r)
    (guardedExec_hasExtent 𝒩 hD hb h')

variable (hN : Overt ρ σ 𝒩.N)

/-- **Substitution in the trace**: `Tr^{U'}(h') = Tr^U(h) ∘ r`. -/
theorem traceMap_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    r ≫ traceMap hD hb hN h = traceMap hD hb hN h' :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [← Category.assoc, TraceHistory.traceMap_iff_pathMap, TraceHistory.traceMap_iff_pathMap,
      ← pathMap_uniform 𝒩 hD hb e]
    refine exists_congr fun n => ?_
    rw [← Category.assoc, lift_whiskerLeft]

/-- **Substitution in `Res(GExec_U(h))`.** -/
theorem eventualResult_exec_uniform (e : coprod.map r s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s)) :
    r ≫ (execFamily 𝒩 hD hb h).eventualResult L hN =
      (execFamily 𝒩 hD hb h').eventualResult L hN := by
  rw [eventualResult_exec, eventualResult_exec, traceMap_uniform 𝒩 hD hb hN e]

end Feedback

/-! ## Families of feedback arrows -/

section Parameter

/-- A family `Γ × Z → L_Σ(Y + U)`, with the parameter carried along the interface states. -/
def remember (k : Γ ⊗ Z ⟶ (L (Y ⨿ U)).obj) : Γ ⊗ Z ⟶ (L (Y ⨿ (Γ ⊗ U))).obj :=
  PartialMapClassifier.pairWith L (fst Γ Z) k ≫ (liftingFunctor hD L).map (carry Γ Y U)

theorem remember_substitute (u : Δ ⟶ Γ) (k : Γ ⊗ Z ⟶ (L (Y ⨿ U)).obj) :
    u ▷ Z ≫ remember hD k =
      remember hD (u ▷ Z ≫ k) ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) (u ▷ U)) := by
  have e₁ : u ▷ Z ≫ PartialMapClassifier.pairWith L (fst Γ Z) k =
      PartialMapClassifier.pairWith L (fst Δ Z) (u ▷ Z ≫ k) ≫
        (liftingFunctor hD L).map (u ▷ (Y ⨿ U)) := by
    rw [← tensorHom_id, ← tensorHom_id, PartialMapClassifier.pairWith_natural,
      (liftingFunctor hD L).map_id, Category.comp_id]
    refine PartialMapClassifier.hom_ext _ fun x y => ?_
    rw [← Category.assoc, PartialMapClassifier.pairWith_value,
      PartialMapClassifier.pairWith_value, Category.assoc, tensorHom_fst, Category.assoc]
  rw [remember, ← Category.assoc, e₁, Category.assoc, ← Functor.map_comp, carry_natural,
    Functor.map_comp, remember, Category.assoc]

/-- Forgetting the parameter of a constant family. -/
theorem remember_const (k : Z ⟶ (L (Y ⨿ U)).obj) :
    remember hD (snd Γ Z ≫ k) ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) (snd Γ U)) =
      snd Γ Z ≫ k := by
  have e₁ : carry Γ Y U ≫ coprod.map (𝟙 Y) (snd Γ U) = snd Γ (Y ⨿ U) := casesOn_ext
    (fun T γ y => by
      rw [carry, lift_inl_casesOn_assoc, Category.assoc, coprod.inl_map, Category.id_comp,
        lift_snd_assoc, lift_snd])
    (fun T γ x => by
      rw [carry, lift_inr_casesOn_assoc, coprod.inr_map, lift_snd_assoc, lift_snd])
  rw [remember, Category.assoc, ← Functor.map_comp, e₁]
  refine PartialMapClassifier.hom_ext _ fun p y => ?_
  rw [← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ((PartialMapClassifier.pairWith_value L _ _ _ _).mp hw).2
  · intro hy
    exact ⟨lift (p ≫ fst _ _) y, (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_fst], by rw [lift_snd, hy]⟩, by rw [lift_snd]⟩

/-- **A family `g : Γ × (X + U) → L_Σ(Y + U)` of feedback arrows**, as one feedback arrow whose
states carry the parameter. -/
def feedbackParametrized (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    (Γ ⊗ X) ⨿ (Γ ⊗ U) ⟶ (L (Y ⨿ (Γ ⊗ U))).obj :=
  coprod.desc (remember hD (Γ ◁ coprod.inl ≫ g)) (remember hD (Γ ◁ coprod.inr ≫ g))

/-- The interface branch of the family is the family of interface branches. -/
theorem inr_feedbackParametrized (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    coprod.inr ≫ feedbackParametrized hD g = parametrized hD (Γ ◁ coprod.inr ≫ g) :=
  coprod.inr_desc _ _

theorem feedbackParametrized_substitute (u : Δ ⟶ Γ) (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    coprod.map (u ▷ X) (u ▷ U) ≫ feedbackParametrized hD g =
      feedbackParametrized hD (u ▷ (X ⨿ U) ≫ g) ≫
        (liftingFunctor hD L).map (coprod.map (𝟙 Y) (u ▷ U)) := by
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_map_assoc, feedbackParametrized, coprod.inl_desc, remember_substitute,
      feedbackParametrized, coprod.inl_desc_assoc, whisker_exchange_assoc]
  · rw [coprod.inr_map_assoc, feedbackParametrized, coprod.inr_desc, remember_substitute,
      feedbackParametrized, coprod.inr_desc_assoc, whisker_exchange_assoc]

theorem feedbackParametrized_const (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    coprod.map (snd Γ X) (snd Γ U) ≫ h = feedbackParametrized hD (snd Γ (X ⨿ U) ≫ h) ≫
      (liftingFunctor hD L).map (coprod.map (𝟙 Y) (snd Γ U)) := by
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_map_assoc, feedbackParametrized, coprod.inl_desc_assoc, whiskerLeft_snd_assoc,
      remember_const]
  · rw [coprod.inr_map_assoc, feedbackParametrized, coprod.inr_desc_assoc, whiskerLeft_snd_assoc,
      remember_const]

variable (u : Δ ⟶ Γ) (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj)

/-- **Parameter substitution in the guarded entering process** of a family. -/
def guardedParameter : baseChange (u ▷ X) (guardedExec 𝒩 hD hb (feedbackParametrized hD g)) ≅
    guardedExec 𝒩 hD hb (feedbackParametrized hD (u ▷ (X ⨿ U) ≫ g)) :=
  guardedBaseChange 𝒩 hD hb (feedbackParametrized_substitute hD u g)

variable (hN : Overt ρ σ 𝒩.N)

/-- **Parameter substitution in the eventual result** of a family. -/
theorem eventualResult_exec_parameter :
    u ▷ X ≫ (execFamily 𝒩 hD hb (feedbackParametrized hD g)).eventualResult L hN =
      (execFamily 𝒩 hD hb (feedbackParametrized hD (u ▷ (X ⨿ U) ≫ g))).eventualResult L hN :=
  eventualResult_exec_uniform 𝒩 hD hb hN (feedbackParametrized_substitute hD u g)

/-- The trace of a family of feedback arrows. -/
def traceFamily : Γ ⊗ X ⟶ (L Y).obj := traceMap hD hb hN (feedbackParametrized hD g)

/-- (34.12) for families. -/
theorem eventualResult_traceFamily :
    (execFamily 𝒩 hD hb (feedbackParametrized hD g)).eventualResult L hN =
    traceFamily 𝒩 hD hb g hN := eventualResult_exec 𝒩 hD hb hN _

/-- **Feedback commutes with parameter substitution.** -/
theorem traceFamily_substitute : u ▷ X ≫ traceFamily 𝒩 hD hb g hN =
    traceFamily 𝒩 hD hb (u ▷ (X ⨿ U) ≫ g) hN :=
  traceMap_uniform 𝒩 hD hb hN (feedbackParametrized_substitute hD u g)

/-- A constant family is executed pointwise. -/
theorem traceFamily_const (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    traceFamily 𝒩 hD hb (snd Γ (X ⨿ U) ≫ h) hN = snd Γ X ≫ traceMap hD hb hN h :=
  (traceMap_uniform 𝒩 hD hb hN (feedbackParametrized_const hD h)).symm

end Parameter

end FiniteReturns

end EffectiveDomainTheory
