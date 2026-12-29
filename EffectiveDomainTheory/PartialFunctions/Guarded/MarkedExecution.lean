import EffectiveDomainTheory.PartialFunctions.Guarded.MarkedRuns
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedSubstitution

/-!
# Marked runs and their eventual results (Definition 34.23, Theorem 34.24)

A diagram `G` over `X` is marked by an observation `o : G → Q(Y)`. Its return data are the
pullbacks `C_k = o_{k+1}⁻¹(j_k)` with the outputs which `o` records.

* `RunningFamily.Marks F G o`: the running family `F` consists of these pullbacks. Two families
  marked by the same `o` have the same eventual result (`RunningFamily.Marks.eventualResult_eq`).
* **`InverseDiagram.res`**: `Res(G)` for a marked diagram (Definition 34.23). The marking is an
  argument: it is essential, by Example 34.25.
* **`FiniteReturns.res_run`**: `Res(Run(f)) = f‡`, for the marking `o_f`.
* `FiniteReturns.enterStep`: `k_h = L_Σ(id_Y + ι_U) h : X + U → L_Σ(Y + (X + U))`. Restricting
  `Run(k_h)` to initial states in `U` gives `Run(h ι_U)` (`FiniteReturns.enterStep_restrict`);
  restricting to initial states in `X` gives `GExec_U(h)` (`FiniteReturns.execRunIso`).
* `FiniteReturns.execObservation`: the induced observation on `GExec_U(h)`. The direct exit first
  appears with tag `0` at the stage one (`FiniteReturns.execObservation_direct`), and the path
  `c bⁿ a` with tag `n + 1` at the stage `n + 2` (`FiniteReturns.execObservation_path`).
* **`FiniteReturns.res_exec`**: `Res(GExec_U(h)) = Tr_U(h)`, for this marking.
* `FiniteReturns.returnObservation_baseChange`, `FiniteReturns.execObservation_baseChange`: the
  observations commute with parameter substitution.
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
variable [HasFiniteCoproducts C] {S T U X Y Z X' U' Γ : C}

open InverseDiagram

/-! ## Marked diagrams -/

/-- A commutative square is a pullback when it has the universal property for elements. -/
theorem isPullback_of_elements {D : Type*} [Category D] {P A B E : D} {p : P ⟶ A} {q : P ⟶ B}
    {a : A ⟶ E} {b : B ⟶ E} (w : p ≫ a = q ≫ b)
    (h : ∀ (T : D) (x : T ⟶ A) (y : T ⟶ B), x ≫ a = y ≫ b →
      ∃ t : T ⟶ P, t ≫ p = x ∧ t ≫ q = y ∧ ∀ t' : T ⟶ P, t' ≫ p = x → t' ≫ q = y → t' = t) :
    IsPullback p q a b :=
  ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (h _ s.fst s.snd s.condition).choose)
    (fun s => (h _ s.fst s.snd s.condition).choose_spec.1)
    (fun s => (h _ s.fst s.snd s.condition).choose_spec.2.1)
    fun s m h₁ h₂ => (h _ s.fst s.snd s.condition).choose_spec.2.2 m h₁ h₂⟩⟩

namespace RunningFamily

variable {𝒩 : NumeralObject C}

/-- **The running family `F` is read off the observation `o`**: `C_k` is the pullback of `j_k`
along `o_{k+1}`, uniformly in `k`, over `X`. -/
def Marks (F : RunningFamily ρ σ 𝒩 X Y) (G : InverseDiagram 𝒩 X)
    (o : forgetBase G ⟶ returnTags ρ (𝟙_ C) 𝒩 Y) : Prop :=
  ∃ i : F.total ⟶ G.total, i ≫ G.base = F.domain ∧
    IsPullback i (lift F.index F.value) o.arrow (tagPoint ρ 𝒩 Y)

variable {F F' : RunningFamily ρ σ 𝒩 X Y} {G : InverseDiagram 𝒩 X}
  {o : forgetBase G ⟶ returnTags ρ (𝟙_ C) 𝒩 Y}

/-- The elements of a family read off `o`: over `x`, with the index `k` and the output `y`, they are
the elements of `G` at the stage `k + 1` over `x` with the tag `(k, y)`. -/
theorem Marks.exists_iff (h : F.Marks G o) (k : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    (∃ w : T ⟶ F.total, w ≫ F.index = k ∧ w ≫ F.domain = x ∧ w ≫ F.value = y) ↔
      ∃ g : T ⟶ G.total, g ≫ G.stage = k ≫ 𝒩.succ ∧ g ≫ G.base = x ∧
        HasTag (g ≫ o.arrow) k y := by
  obtain ⟨i, hi, hp⟩ := h
  constructor
  · rintro ⟨w, rfl, rfl, rfl⟩
    have e : (w ≫ i) ≫ o.arrow = lift (w ≫ F.index) (w ≫ F.value) ≫ tagPoint ρ 𝒩 Y := by
      rw [Category.assoc, hp.w, ← Category.assoc, comp_lift]
    obtain ⟨h₁, h₂⟩ := (eq_tagPoint_iff _ _ _).mp e
    refine ⟨w ≫ i, ?_, by rw [Category.assoc, hi], h₁⟩
    rw [Category.assoc, Hom.stage] at h₂
    exact h₂
  · rintro ⟨g, hs, rfl, ht⟩
    have e : g ≫ o.arrow = lift k y ≫ tagPoint ρ 𝒩 Y := (eq_tagPoint_iff _ _ _).mpr ⟨ht, by
      rw [Category.assoc, Hom.stage]
      exact hs⟩
    have h₂ := hp.lift_snd g (lift k y) e
    refine ⟨hp.lift g (lift k y) e, ?_, ?_, ?_⟩
    · simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h₂
    · rw [← hi, ← Category.assoc, hp.lift_fst]
    · simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h₂

/-- **The observation determines the eventual result.** -/
theorem Marks.eventualResult_eq (h : F.Marks G o) (h' : F'.Marks G o)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) (hN : Overt ρ σ 𝒩.N) :
    F.eventualResult L hN = F'.eventualResult L hN :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [eventualResult_value, eventualResult_value]
    constructor
    · rintro ⟨w, hx, hy⟩
      obtain ⟨w', -, h₁, h₂⟩ := (h'.exists_iff _ x y).mpr ((h.exists_iff _ x y).mp ⟨w, rfl, hx, hy⟩)
      exact ⟨w', h₁, h₂⟩
    · rintro ⟨w, hx, hy⟩
      obtain ⟨w', -, h₁, h₂⟩ := (h.exists_iff _ x y).mpr ((h'.exists_iff _ x y).mp ⟨w, rfl, hx, hy⟩)
      exact ⟨w', h₁, h₂⟩

end RunningFamily

namespace InverseDiagram

variable {𝒩 : NumeralObject C}

variable (σ) in
/-- The observation `o` marks a running family: its return strata are pairwise disjoint
Σ-classified monomorphisms into `X`. -/
def IsMarked (G : InverseDiagram 𝒩 X) (o : forgetBase G ⟶ returnTags ρ (𝟙_ C) 𝒩 Y) : Prop :=
  ∃ F : RunningFamily ρ σ 𝒩 X Y, F.Marks G o

variable {G : InverseDiagram 𝒩 X} {o : forgetBase G ⟶ returnTags ρ (𝟙_ C) 𝒩 Y}
variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hN : Overt ρ σ 𝒩.N)

/-- **The eventual result `Res(G)` of a marked diagram** (Definition 34.23). -/
def res (h : IsMarked σ G o) : X ⟶ (L Y).obj := h.choose.eventualResult L hN

theorem res_eq {F : RunningFamily ρ σ 𝒩 X Y} (h : F.Marks G o) :
    res L hN ⟨F, h⟩ = F.eventualResult L hN :=
  (⟨F, h⟩ : IsMarked σ G o).choose_spec.eventualResult_eq h L hN

/-- `Res(G)` has the value `y` at `x` exactly when `o` records `y` over `x` at some stage. -/
theorem res_value (h : IsMarked σ G o) (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ res L hN h = y ≫ (L Y).defined ↔ ∃ (k : T ⟶ 𝒩.N) (g : T ⟶ G.total),
      g ≫ G.stage = k ≫ 𝒩.succ ∧ g ≫ G.base = x ∧ HasTag (g ≫ o.arrow) k y := by
  obtain ⟨F, hF⟩ := h
  rw [res_eq L hN hF, RunningFamily.eventualResult_value]
  constructor
  · rintro ⟨w, hx, hy⟩
    exact ⟨_, (hF.exists_iff _ x y).mp ⟨w, rfl, hx, hy⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨w, -, h₁, h₂⟩ := (hF.exists_iff k x y).mpr hk
    exact ⟨w, h₁, h₂⟩

end InverseDiagram

namespace FiniteReturns

open PartialMapClassifier (liftingFunctor)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-! ## The marked run -/

section Run

variable (𝒩) (f : X ⟶ (L (Y ⨿ X)).obj)

/-- **For `Run(f)` the pullbacks of `o_f` are `C_k = R_k(f)` with `w_k = v_k`.** -/
theorem runFamily_marks : (runFamily 𝒩 hD hb f).Marks (Run L 𝒩 f) (returnObservation L 𝒩 f) :=
  ⟨strataInclusion 𝒩 f hD hb, strataInclusion_base hD hb, returnStrata_isPullback hD hb⟩

include hD hb in
theorem run_isMarked : IsMarked σ (Run L 𝒩 f) (returnObservation L 𝒩 f) :=
  ⟨_, runFamily_marks 𝒩 hD hb f⟩

/-- **`Res(Run(f)) = f‡`** (Theorem 34.24). -/
theorem res_run : res L hN (run_isMarked 𝒩 hD hb f) = iterate hD hb hN f :=
  (res_eq L hN (runFamily_marks 𝒩 hD hb f)).trans (eventualResult_run 𝒩 hD hb hN f)

end Run

/-! ## The step `k_h` -/

section Enter

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- **`k_h = L_Σ(id_Y + ι_U) h : X + U → L_Σ(Y + (X + U))`.** -/
def enterStep : X ⨿ U ⟶ (L (Y ⨿ (X ⨿ U))).obj :=
  h ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) coprod.inr)

/-- On initial states in `U` the step `k_h` is `h ι_U`. -/
theorem inr_enterStep : (coprod.inr : U ⟶ X ⨿ U) ≫ enterStep hD h =
    (coprod.inr ≫ h) ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) coprod.inr) :=
  (Category.assoc _ _ _).symm

variable (𝒩) in
/-- **Restricting `Run(k_h)` to initial states in `U` gives `Run(h ι_U)`**, since every
continuation enters `U`. -/
def enterStep_restrict : baseChange (coprod.inr : U ⟶ X ⨿ U) (Run L 𝒩 (enterStep hD h)) ≅
    Run L 𝒩 (coprod.inr ≫ h) := runBaseChange hD (inr_enterStep hD h)

include hb in
theorem enterStep_returns (x : T ⟶ X) (y : T ⟶ Y) :
    Returns L (enterStep hD h) (x ≫ coprod.inl) y ↔
      x ≫ branchD hD hb h = y ≫ (L Y).defined := by
  refine Iff.trans ?_ (exitMap_value hD hb (coprod.inl ≫ h) x y).symm
  change (x ≫ coprod.inl) ≫ h ≫ _ = _ ↔ _
  rw [← Category.assoc, map_inl_value hD, Category.assoc]

include hb in
theorem enterStep_continues (x : T ⟶ X) (z : T ⟶ X ⨿ U) :
    Continues L (enterStep hD h) (x ≫ coprod.inl) z ↔
      ∃ u : T ⟶ U, x ≫ branchA hD hb h = u ≫ (L U).defined ∧ u ≫ coprod.inr = z := by
  have e : ∀ u : T ⟶ U, x ≫ branchA hD hb h = u ≫ (L U).defined ↔
      (x ≫ coprod.inl) ≫ h = (u ≫ coprod.inr) ≫ (L (Y ⨿ U)).defined := fun u => by
    refine (nextMap_value hD hb (coprod.inl ≫ h) x u).trans ?_
    simp only [Category.assoc]
  change (x ≫ coprod.inl) ≫ h ≫ _ = _ ↔ _
  rw [← Category.assoc, map_inr_value hD]
  simp only [e]

/-- **The strata of `k_h` over `X`**: `ι_X* R_0(k_h) = D_d`, and `ι_X* R_{n+1}(k_h)` is the entering
branch followed by `R_n(h ι_U)`. Together they are the paths `d, c a, c b a, …`. -/
theorem enterStep_returnsIn (k : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 (enterStep hD h) k (x ≫ coprod.inl) y ↔
      lift k x ≫ TraceHistory.pathMap 𝒩 hD hb h = y ≫ (L Y).defined := by
  have key : ∀ {S : C} (e : S ⟶ T), (e ≫ k = 𝒩.zeroAt S ∨ ∃ n, e ≫ k = n ≫ 𝒩.succ) →
      (ReturnsIn L 𝒩 (enterStep hD h) (e ≫ k) ((e ≫ x) ≫ coprod.inl) (e ≫ y) ↔
        lift (e ≫ k) (e ≫ x) ≫ TraceHistory.pathMap 𝒩 hD hb h =
          (e ≫ y) ≫ (L Y).defined) := by
    rintro S e (he | ⟨n, he⟩)
    · rw [he, returnsIn_zero, enterStep_returns hD hb, path_zero]
    · rw [he, returnsIn_succ, path_succ, loopMap_value]
      constructor
      · rintro ⟨z, hz, hr⟩
        obtain ⟨u, hu, rfl⟩ := (enterStep_continues hD hb h _ _).mp hz
        exact ⟨u, hu, (returnsIn_uniform hD (inr_enterStep hD h) _ _ _).mp hr⟩
      · rintro ⟨u, hu, hr⟩
        exact ⟨u ≫ coprod.inr, (enterStep_continues hD hb h _ _).mpr ⟨u, hu, rfl⟩,
          (returnsIn_uniform hD (inr_enterStep hD h) _ _ _).mpr hr⟩
  constructor
  · intro hr
    refine 𝒩.hom_ext_on ρ k (fun S e he => ?_) fun S e n he => ?_
    · have k' := (key e (.inl he)).mp (by simpa only [Category.assoc] using hr.comp e)
      rwa [← comp_lift, Category.assoc, Category.assoc] at k'
    · have k' := (key e (.inr ⟨n, he⟩)).mp (by simpa only [Category.assoc] using hr.comp e)
      rwa [← comp_lift, Category.assoc, Category.assoc] at k'
  · intro hr
    have hr' : ∀ {S : C} (e : S ⟶ T), lift (e ≫ k) (e ≫ x) ≫ TraceHistory.pathMap 𝒩 hD hb h =
        (e ≫ y) ≫ (L Y).defined := fun e => by
      rw [← comp_lift, Category.assoc, hr, Category.assoc]
    refine 𝒩.cases_on ρ k (fun S e he => ?_) fun S e n he => ?_
    · have k' := (key e (.inl he)).mpr (hr' e)
      rw [comp_lift, comp_lift, ← Category.assoc e x]
      exact k'
    · have k' := (key e (.inr ⟨n, he⟩)).mpr (hr' e)
      rw [comp_lift, comp_lift, ← Category.assoc e x]
      exact k'

/-- The states of `X` running under `k_h` form the extent of `GExec_U(h)`. -/
theorem guardedExtent_enterStep : guardedExtent 𝒩 hD hb h =
    pull (𝒩.N ◁ (coprod.inl : X ⟶ X ⨿ U)) (running L 𝒩 (enterStep hD h)) := by
  have hU : ∀ {S : C} (n : S ⟶ 𝒩.N) (u : S ⟶ U),
      (running L 𝒩 (enterStep hD h)).Factors (lift n (u ≫ coprod.inr)) ↔
        (running L 𝒩 (coprod.inr ≫ h)).Factors (lift n u) := fun n u => by
    rw [← running_uniform (𝒩 := 𝒩) hD (inr_enterStep hD h), holds_pull, lift_whiskerLeft]
  refine eq_of_holds fun T w => ?_
  obtain ⟨n, x, rfl⟩ : ∃ n x, w = lift n x := ⟨w ≫ fst _ _, w ≫ snd _ _, by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  rw [holds_pull, lift_whiskerLeft]
  constructor
  · intro hw
    refine 𝒩.cases_on ρ n (fun S e he => ?_) fun S e m he => ?_
    · rw [comp_lift, he]
      exact running_zero _
    · have hw' := holds_precomp hw e
      rw [comp_lift, he] at hw'
      rw [comp_lift, he, running_succ, ← Category.assoc]
      refine guardedExtent_succ_cases 𝒩 hD hb h hw' (fun V d y hy => ?_) fun V d u hu hr => ?_
      · rw [comp_lift, ← Category.assoc]
        exact runStep_return _ _ ((enterStep_returns hD hb h _ _).mpr hy)
      · rw [comp_lift, ← Category.assoc]
        exact runStep_continue ((enterStep_continues hD hb h _ _).mpr ⟨u, hu, rfl⟩)
          ((hU _ _).mpr hr)
  · intro hw
    refine 𝒩.cases_on ρ n (fun S e he => ?_) fun S e m he => ?_
    · rw [comp_lift, he]
      exact guardedExtent_zero 𝒩 hD hb h _
    · have hw' := holds_precomp hw e
      rw [comp_lift, he, running_succ, ← Category.assoc] at hw'
      rw [comp_lift, he]
      refine runStep_cases hw' (fun V d y hy => ?_) fun V d z hz hr => ?_
      · rw [← Category.assoc, enterStep_returns hD hb] at hy
        rw [comp_lift, ← Category.assoc]
        exact guardedExtent_direct 𝒩 hD hb h _ hy
      · rw [← Category.assoc] at hz
        obtain ⟨u, hu, rfl⟩ := (enterStep_continues hD hb h _ _).mp hz
        rw [comp_lift, ← Category.assoc]
        exact guardedExtent_enter 𝒩 hD hb h hu ((hU _ _).mp hr)

variable (𝒩) in
/-- **`(Δι_X)* Run(k_h) ≅ GExec_U(h)`**, by unfolding once on initial states in `X`. -/
def execRunIso : guardedExec 𝒩 hD hb h ≅
    baseChange (coprod.inl : X ⟶ X ⨿ U) (Run L 𝒩 (enterStep hD h)) :=
  (guardedExec_hasExtent 𝒩 hD hb h).iso (by
    rw [guardedExtent_enterStep hD hb h]
    exact (run_hasExtent L 𝒩 (enterStep hD h)).baseChange coprod.inl)

variable (𝒩) in
/-- `GExec_U(h)` as a part of `Run(k_h)`. -/
def execToRun : forgetBase (guardedExec 𝒩 hD hb h) ⟶ runBase L 𝒩 (enterStep hD h) :=
  forgetMap (execRunIso 𝒩 hD hb h).hom ≫
    { arrow := baseProj coprod.inl (Run L 𝒩 (enterStep hD h))
      stage := baseProj_stage coprod.inl
      base := toUnit_unique _ _
      natural := fun _ _ _ _ hr => baseProj_res _ hr }

theorem execToRun_base : (execToRun 𝒩 hD hb h).arrow ≫ (Run L 𝒩 (enterStep hD h)).base =
    (guardedExec 𝒩 hD hb h).base ≫ coprod.inl := by
  change ((execRunIso 𝒩 hD hb h).hom.arrow ≫ baseProj _ _) ≫ _ = _
  rw [Category.assoc, baseProj_base, ← Category.assoc, Hom.base]

variable (𝒩) in
/-- **The induced observation on `GExec_U(h)`.** -/
def execObservation : forgetBase (guardedExec 𝒩 hD hb h) ⟶ returnTags ρ (𝟙_ C) 𝒩 Y :=
  execToRun 𝒩 hD hb h ≫ returnObservation L 𝒩 (enterStep hD h)

/-- **The value of the observation**: at the stage `m` over `x` it is `(k, y)` exactly when `k < m`
and the `k`-th of the paths `d, c a, c b a, …` leads from `x` to `y`. -/
theorem execObservation_hasTag (w : T ⟶ (guardedExec 𝒩 hD hb h).total) (k : T ⟶ 𝒩.N)
    (y : T ⟶ Y) : HasTag (w ≫ (execObservation 𝒩 hD hb h).arrow) k y ↔
      lift k (w ≫ (guardedExec 𝒩 hD hb h).base) ≫ TraceHistory.pathMap 𝒩 hD hb h =
          y ≫ (L Y).defined ∧
        𝒩.lt.Factors (lift k (w ≫ (guardedExec 𝒩 hD hb h).stage)) := by
  have hs : (w ≫ (execToRun 𝒩 hD hb h).arrow) ≫ (Run L 𝒩 (enterStep hD h)).stage =
      w ≫ (guardedExec 𝒩 hD hb h).stage := by
    rw [Category.assoc]
    exact congrArg (w ≫ ·) (execToRun 𝒩 hD hb h).stage
  have e : w ≫ (execObservation 𝒩 hD hb h).arrow =
      (w ≫ (execToRun 𝒩 hD hb h).arrow) ≫ (returnObservation L 𝒩 (enterStep hD h)).arrow :=
    (Category.assoc _ _ _).symm
  rw [e, returnObservation_hasTag, hs, Category.assoc w, execToRun_base, ← Category.assoc,
    enterStep_returnsIn hD hb]

/-- **The direct exit** has the tag `0`, at every stage from one on. -/
theorem execObservation_direct (w : T ⟶ (guardedExec 𝒩 hD hb h).total) (y : T ⟶ Y) :
    HasTag (w ≫ (execObservation 𝒩 hD hb h).arrow) (𝒩.zeroAt T) y ↔
      (w ≫ (guardedExec 𝒩 hD hb h).base) ≫ branchD hD hb h = y ≫ (L Y).defined ∧
        𝒩.le.Factors (lift (𝒩.zeroAt T ≫ 𝒩.succ) (w ≫ (guardedExec 𝒩 hD hb h).stage)) := by
  rw [execObservation_hasTag, path_zero, 𝒩.lt_iff_succ_le]

/-- **The path `c bⁿ a`** has the tag `n + 1`, at every stage from `n + 2` on. -/
theorem execObservation_path (w : T ⟶ (guardedExec 𝒩 hD hb h).total) (n : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    HasTag (w ≫ (execObservation 𝒩 hD hb h).arrow) (n ≫ 𝒩.succ) y ↔
      lift n (w ≫ (guardedExec 𝒩 hD hb h).base) ≫ loopMap 𝒩 hD hb h = y ≫ (L Y).defined ∧
        𝒩.le.Factors (lift ((n ≫ 𝒩.succ) ≫ 𝒩.succ) (w ≫ (guardedExec 𝒩 hD hb h).stage)) := by
  rw [execObservation_hasTag, path_succ, 𝒩.lt_iff_succ_le]

variable (𝒩) in
/-- **The strata of `GExec_U(h)` are the pullbacks of its observation.** -/
theorem execFamily_marks :
    (execFamily 𝒩 hD hb h).Marks (guardedExec 𝒩 hD hb h) (execObservation 𝒩 hD hb h) := by
  have hn := guardedExec_isNormalForm 𝒩 hD hb h
  refine ⟨hn.completedPoint, hn.completedPoint_base, ?_⟩
  have hv : ∀ {T : C} (w : T ⟶ (execFamily 𝒩 hD hb h).total),
      lift (w ≫ (execFamily 𝒩 hD hb h).index) (w ≫ (execFamily 𝒩 hD hb h).domain) ≫
        TraceHistory.pathMap 𝒩 hD hb h = (w ≫ (execFamily 𝒩 hD hb h).value) ≫ (L Y).defined :=
    fun w => (execFamily_iff 𝒩 hD hb h _ _ _).mp ⟨w, rfl, rfl, rfl⟩
  have hs : ∀ {T : C} (w : T ⟶ (guardedExec 𝒩 hD hb h).total),
      (w ≫ (execObservation 𝒩 hD hb h).arrow) ≫ (returnTags ρ (𝟙_ C) 𝒩 Y).stage =
        w ≫ (guardedExec 𝒩 hD hb h).stage := fun w => by
    rw [Category.assoc]
    exact congrArg (w ≫ ·) (execObservation 𝒩 hD hb h).stage
  have hc : hn.completedPoint ≫ (execObservation 𝒩 hD hb h).arrow =
      lift (execFamily 𝒩 hD hb h).index (execFamily 𝒩 hD hb h).value ≫ tagPoint ρ 𝒩 Y := by
    rw [eq_tagPoint_iff, execObservation_hasTag, hs, hn.completedPoint_base,
      hn.completedPoint_stage]
    refine ⟨⟨?_, 𝒩.lt_succ_self _⟩, rfl⟩
    simpa only [Category.id_comp] using hv (𝟙 _)
  -- an element of the family is determined by its index and its domain
  have hext : ∀ {T : C} {a b : T ⟶ (execFamily 𝒩 hD hb h).total},
      a ≫ (execFamily 𝒩 hD hb h).index = b ≫ (execFamily 𝒩 hD hb h).index →
        a ≫ (execFamily 𝒩 hD hb h).domain = b ≫ (execFamily 𝒩 hD hb h).domain → a = b :=
    fun {T a b} h₁ h₂ => by
      have := (execFamily 𝒩 hD hb h).mono
      refine (cancel_mono (lift (execFamily 𝒩 hD hb h).index
        (execFamily 𝒩 hD hb h).domain)).mp ?_
      rw [comp_lift, comp_lift, h₁, h₂]
  refine isPullback_of_elements hc fun T g q e => ?_
  have e' : g ≫ (execObservation 𝒩 hD hb h).arrow =
      lift (q ≫ fst _ _) (q ≫ snd _ _) ≫ tagPoint ρ 𝒩 Y := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
    exact e
  obtain ⟨h₁, h₂⟩ := (eq_tagPoint_iff _ _ _).mp e'
  rw [hs] at h₂
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := (execFamily_iff 𝒩 hD hb h _ _ _).mpr
    ((execObservation_hasTag hD hb h _ _ _).mp h₁).1
  refine ⟨w, (guardedExec_hasExtent 𝒩 hD hb h).ext ?_ ?_, ?_, fun w' h₁' h₂' => hext ?_ ?_⟩
  · rw [Category.assoc, hn.completedPoint_stage, ← Category.assoc, hw₁, h₂]
  · rw [Category.assoc, hn.completedPoint_base, hw₂]
  · rw [comp_lift, hw₁, hw₃, ← comp_lift, lift_fst_snd, Category.comp_id]
  · rw [hw₁, ← h₂', Category.assoc, lift_fst]
  · rw [hw₂, ← h₁', Category.assoc, hn.completedPoint_base]

theorem exec_isMarked : IsMarked σ (guardedExec 𝒩 hD hb h) (execObservation 𝒩 hD hb h) :=
  ⟨_, execFamily_marks 𝒩 hD hb h⟩

/-- **`Res(GExec_U(h)) = Tr_U(h)`** (Theorem 34.24). -/
theorem res_exec : res L hN (exec_isMarked (𝒩 := 𝒩) hD hb h) = traceMap hD hb hN h :=
  (res_eq L hN (execFamily_marks 𝒩 hD hb h)).trans (eventualResult_exec 𝒩 hD hb hN h)

end Enter

/-! ## Parameter substitution -/

section Substitution

variable {f : X ⟶ (L (Y ⨿ X)).obj} {k : Z ⟶ (L (Y ⨿ Z)).obj} {r : Z ⟶ X}

/-- **The observation of a run commutes with substitution**: along `r* Run(f) ≅ Run(k)` the
observation of `Run(k)` is the restriction of that of `Run(f)`. -/
theorem returnObservation_baseChange (e : r ≫ f =
      k ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) r))
    (w : T ⟶ (baseChange r (Run L 𝒩 f)).total) :
    (w ≫ (runBaseChange (𝒩 := 𝒩) hD e).hom.arrow) ≫ (returnObservation L 𝒩 k).arrow =
      (w ≫ baseProj r (Run L 𝒩 f)) ≫ (returnObservation L 𝒩 f).arrow := by
  have hs : (w ≫ (runBaseChange (𝒩 := 𝒩) hD e).hom.arrow) ≫ (Run L 𝒩 k).stage =
      (w ≫ baseProj r (Run L 𝒩 f)) ≫ (Run L 𝒩 f).stage := by
    rw [Category.assoc, Hom.stage, Category.assoc, baseProj_stage]
  have hx : ((w ≫ (runBaseChange (𝒩 := 𝒩) hD e).hom.arrow) ≫ (Run L 𝒩 k).base) ≫ r =
      (w ≫ baseProj r (Run L 𝒩 f)) ≫ (Run L 𝒩 f).base := by
    rw [Category.assoc w, Hom.base, Category.assoc, Category.assoc, baseProj_base]
  refine tags_ext ?_ (toUnit_unique _ _) fun S d j y => ?_
  · rw [Category.assoc _ _ (returnTags ρ _ 𝒩 Y).stage, Hom.stage,
      Category.assoc _ _ (returnTags ρ _ 𝒩 Y).stage, Hom.stage]
    exact hs
  · refine (iff_of_eq (congrArg (fun t => HasTag t j y) (Category.assoc d _ _).symm)).trans
      ((returnObservation_hasTag _ _ _).trans (Iff.trans ?_
        ((returnObservation_hasTag _ _ _).symm.trans
          (iff_of_eq (congrArg (fun t => HasTag t j y) (Category.assoc d _ _))))))
    rw [Category.assoc d _ (Run L 𝒩 k).stage, hs,
      Category.assoc d _ (Run L 𝒩 f).stage, Category.assoc d _ (Run L 𝒩 f).base, ← hx,
      Category.assoc d _ (Run L 𝒩 k).base, ← Category.assoc d _ r, returnsIn_uniform hD e]

variable {h : X ⨿ U ⟶ (L (Y ⨿ U)).obj} {h' : X' ⨿ U' ⟶ (L (Y ⨿ U')).obj} {q : X' ⟶ X} {s : U' ⟶ U}

/-- **The observation of the entering process commutes with substitution.** -/
theorem execObservation_baseChange (e : coprod.map q s ≫ h =
      h' ≫ (liftingFunctor hD L).map (coprod.map (𝟙 Y) s))
    (w : T ⟶ (baseChange q (guardedExec 𝒩 hD hb h)).total) :
    (w ≫ (guardedBaseChange 𝒩 hD hb e).hom.arrow) ≫ (execObservation 𝒩 hD hb h').arrow =
      (w ≫ baseProj q (guardedExec 𝒩 hD hb h)) ≫ (execObservation 𝒩 hD hb h).arrow := by
  have hs : (w ≫ (guardedBaseChange 𝒩 hD hb e).hom.arrow) ≫ (guardedExec 𝒩 hD hb h').stage =
      (w ≫ baseProj q (guardedExec 𝒩 hD hb h)) ≫ (guardedExec 𝒩 hD hb h).stage := by
    rw [Category.assoc, Hom.stage, Category.assoc, baseProj_stage]
  have hx : ((w ≫ (guardedBaseChange 𝒩 hD hb e).hom.arrow) ≫ (guardedExec 𝒩 hD hb h').base) ≫ q =
      (w ≫ baseProj q (guardedExec 𝒩 hD hb h)) ≫ (guardedExec 𝒩 hD hb h).base := by
    rw [Category.assoc w, Hom.base, Category.assoc, Category.assoc, baseProj_base]
  refine tags_ext ?_ (toUnit_unique _ _) fun S d j y => ?_
  · rw [Category.assoc _ _ (returnTags ρ _ 𝒩 Y).stage, Hom.stage,
      Category.assoc _ _ (returnTags ρ _ 𝒩 Y).stage, Hom.stage]
    exact hs
  · have hp : ∀ x : S ⟶ X', lift j (x ≫ q) ≫ TraceHistory.pathMap 𝒩 hD hb h =
        lift j x ≫ TraceHistory.pathMap 𝒩 hD hb h' := fun x => by
      rw [← pathMap_uniform 𝒩 hD hb e, ← Category.assoc, lift_whiskerLeft]
    refine (iff_of_eq (congrArg (fun t => HasTag t j y) (Category.assoc d _ _).symm)).trans
      ((execObservation_hasTag hD hb _ _ _ _).trans (Iff.trans ?_
        ((execObservation_hasTag hD hb _ _ _ _).symm.trans
          (iff_of_eq (congrArg (fun t => HasTag t j y) (Category.assoc d _ _))))))
    rw [Category.assoc d _ (guardedExec 𝒩 hD hb h').stage, hs,
      Category.assoc d _ (guardedExec 𝒩 hD hb h).stage,
      Category.assoc d _ (guardedExec 𝒩 hD hb h).base, ← hx,
      Category.assoc d _ (guardedExec 𝒩 hD hb h').base, ← Category.assoc d _ q, hp]

end Substitution

end FiniteReturns

end EffectiveDomainTheory
