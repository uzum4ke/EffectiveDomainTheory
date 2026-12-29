import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedExecution

/-!
# A loop and its temporal information (Example 34.25)

* **The loop which always continues**, `f = η ι_X : X → L_Σ(Y + X)` (`FiniteReturns.loop`). Every
  `H_n` is `X` (`loop_survive`) and every `R_n` is `0` (`loop_returns_isInitial`,
  `loop_stratum_isInitial`). The running process is the constant diagram `ΔX` (`loopRun`), so for
  `X = 1` every stage of `Run(f)` is `1` (`loop_stage_isIso`). Its eventual result is the
  undefined partial result (`loop_eventualResult`).
* **The countdown** on `N`, which returns `0` at the state `0` and continues from `n + 1` to `n`
  (`FiniteReturns.countdown`). The object `R_k` consists of the initial state `k`
  (`countdown_returnsIn_iff`, `countdown_source`, `countdown_length_isIso`), and the iteration
  returns `0` on all inputs (`countdown_iterate`, `countdown_eventualResult`). The domain `H_n` of
  `n` continuations consists of the states `x ≥ n` (`countdown_survive`).
* **The guarded diagram retains the number of transitions**: the initial state `x` is completed at
  stage `x + 1` (`countdown_completedPoint_stage`), and the states completed at stage `n` are the
  `x < n` (`countdown_completedBy`). Finite completion retains only the common returned value.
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
variable {S T X Y : C}

namespace InverseDiagram

variable {𝒩 : NumeralObject C}

/-- The terminal diagram `ΔX` has one element at every stage over every point. -/
theorem top_hasExtent : HasExtent (top X 𝒩) ⊤ where
  ext T a b h₁ h₂ := by
    have h₁ : (a : T ⟶ 𝒩.N ⊗ X) ≫ fst _ _ = (b : T ⟶ 𝒩.N ⊗ X) ≫ fst _ _ := h₁
    have h₂ : (a : T ⟶ 𝒩.N ⊗ X) ≫ snd _ _ ≫ 𝟙 X = (b : T ⟶ 𝒩.N ⊗ X) ≫ snd _ _ ≫ 𝟙 X := h₂
    rw [Category.comp_id] at h₂
    exact CartesianMonoidalCategory.hom_ext _ _ h₁ h₂
  factors_iff T n x := ⟨fun _ => ⟨(lift n x : T ⟶ 𝒩.N ⊗ X), lift_fst _ _, by
    change lift n x ≫ snd _ _ ≫ 𝟙 X = x
    rw [Category.comp_id, lift_snd]⟩, fun _ => holds_top _⟩

end InverseDiagram

namespace FiniteReturns

open InverseDiagram FiniteSums

variable [HasFiniteCoproducts C] (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-! ## The loop which always continues -/

section Loop

variable (X Y) in
/-- `f = η ι_X : X → L_Σ(Y + X)`. -/
def loop : X ⟶ (L (Y ⨿ X)).obj := coprod.inr ≫ (L (Y ⨿ X)).defined

variable {L}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem loop_continues (x : T ⟶ X) : Continues L (loop X Y L) x x := (Category.assoc _ _ _).symm

variable {𝒩 : NumeralObject C}

/-- The loop never returns. -/
theorem loop_returnsIn {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y}
    (h : ReturnsIn L 𝒩 (loop X Y L) n x y) : Truth.Degenerate ρ T :=
  (Truth.holds_falsum ρ _).mp (returnsIn_induction (Truth.falsum ρ (𝟙_ C ⊗ (X ⊗ Y)))
    (fun _ _ x _ hr => (Truth.holds_falsum ρ _).mpr (hr.disjoint (loop_continues x)))
    (fun _ _ _ _ _ _ hq => (Truth.holds_falsum ρ _).mpr ((Truth.holds_falsum ρ _).mp hq))
    (toUnit T) h)

variable (X Y L 𝒩)

/-- **The sum of all `R_n` is `0`.** -/
def loop_returns_isInitial : IsInitial (returnObject L 𝒩 (loop X Y L)) :=
  isInitialOfDegenerate (loop_returnsIn (returnsIn_self L 𝒩 _))

/-- **Every `R_n` is `0`.** -/
def loop_stratum_isInitial (n : T ⟶ 𝒩.N) :
    IsInitial (pullback (length L 𝒩 (loop X Y L)) n) :=
  isInitialOfDegenerate ((loop_returnsIn (returnsIn_self L 𝒩 _)).comp (pullback.fst _ _))

/-- Every point of `X` is running at every stage. -/
theorem loop_running : running L 𝒩 (loop X Y L) = ⊤ :=
  (running_unique L 𝒩 _ ⊤ (fun _ _ => holds_top _) (fun _ _ x =>
    ⟨fun _ => runStep_continue (loop_continues x) (holds_top _), fun _ => holds_top _⟩)).symm

/-- **The running process is the constant diagram `ΔX`.** -/
def loopRun : Run L 𝒩 (loop X Y L) ≅ top X 𝒩 :=
  (run_hasExtent L 𝒩 (loop X Y L)).iso (by
    rw [loop_running]
    exact top_hasExtent)

/-- **For `X = 1` every stage of `Run(f)` is `1`**: the running process is `N` over `N`. -/
theorem loop_stage_isIso : IsIso (Run L 𝒩 (loop (𝟙_ C) Y L)).stage := by
  have hr := run_hasExtent L 𝒩 (loop (𝟙_ C) Y L)
  obtain ⟨i, hi, -⟩ := (hr.factors_iff (𝟙 𝒩.N) (toUnit 𝒩.N)).mp (by
    rw [loop_running]
    exact holds_top _)
  exact ⟨i, hr.ext (by rw [Category.assoc, hi, Category.comp_id, Category.id_comp])
    (toUnit_unique _ _), hi⟩

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-- **Every `H_n` is `X`.** -/
theorem loop_survive : survive 𝒩 hD hb (loop X Y L) = ⊤ :=
  (survive_unique 𝒩 hD hb _ ⊤ (fun _ _ => holds_top _) (fun _ _ x =>
    ⟨fun _ => ⟨x, loop_continues x, holds_top _⟩, fun _ => holds_top _⟩)).symm

/-- **The eventual result is the undefined partial result.** -/
theorem loop_eventualResult (hN : Overt ρ σ 𝒩.N) :
    (runFamily 𝒩 hD hb (loop X Y L)).eventualResult L hN = toUnit X ≫ undefined L hD hb Y :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [eventualResult_run, iterate_value, ← Category.assoc, undefined_value]
    exact ⟨fun ⟨_, hn⟩ => loop_returnsIn hn, fun hd => ⟨𝒩.zeroAt _, hd.factors _ _⟩⟩

end Loop

/-! ## The countdown -/

section Countdown

variable (𝒩 : NumeralObject C)

/-- `0 ↦ ι_Y 0` and `n + 1 ↦ ι_X n`. -/
def countdownStep : 𝒩.N ⟶ 𝒩.N ⨿ 𝒩.N :=
  lift (𝟙 𝒩.N) (toUnit 𝒩.N) ≫
    𝒩.natCases (𝒩.zero ≫ coprod.inl : 𝟙_ C ⟶ 𝒩.N ⨿ 𝒩.N) (fst _ _ ≫ coprod.inr)

omit [Regular C] in
theorem zero_countdownStep : 𝒩.zeroAt T ≫ countdownStep 𝒩 = 𝒩.zeroAt T ≫ coprod.inl := by
  rw [countdownStep, ← Category.assoc, comp_lift, Category.comp_id, 𝒩.natCases_zero,
    toUnit_unique (𝒩.zeroAt T ≫ toUnit 𝒩.N) (toUnit T), ← Category.assoc]

theorem succ_countdownStep (n : T ⟶ 𝒩.N) :
    (n ≫ 𝒩.succ) ≫ countdownStep 𝒩 = n ≫ coprod.inr := by
  rw [countdownStep, ← Category.assoc, comp_lift, Category.comp_id, 𝒩.natCases_succ,
    lift_fst_assoc]

/-- **The countdown** `N → L_Σ(N + N)`: it returns `0` at the state `0` and continues from `n + 1`
to `n`. -/
def countdown : 𝒩.N ⟶ (L (𝒩.N ⨿ 𝒩.N)).obj := countdownStep 𝒩 ≫ (L (𝒩.N ⨿ 𝒩.N)).defined

variable {L 𝒩}

theorem countdown_zero : Returns L (countdown L 𝒩) (𝒩.zeroAt T) (𝒩.zeroAt T) :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ _) (zero_countdownStep 𝒩))

theorem countdown_succ (n : T ⟶ 𝒩.N) : Continues L (countdown L 𝒩) (n ≫ 𝒩.succ) n :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ _) (succ_countdownStep 𝒩 n))

theorem countdown_returns_iff (x y : T ⟶ 𝒩.N) :
    Returns L (countdown L 𝒩) x y ↔ x = 𝒩.zeroAt T ∧ y = 𝒩.zeroAt T := by
  constructor
  · intro h
    obtain rfl : x = 𝒩.zeroAt T := 𝒩.hom_ext_on ρ x
      (fun S e he => by rw [he, NumeralObject.comp_zeroAt])
      (fun S e k hk => by
        have h' := h.comp e
        rw [hk] at h'
        exact eq_of_degenerate (h'.disjoint (countdown_succ k)) _ _)
    exact ⟨rfl, h.unique countdown_zero⟩
  · rintro ⟨rfl, rfl⟩
    exact countdown_zero

theorem countdown_continues_iff (x x' : T ⟶ 𝒩.N) :
    Continues L (countdown L 𝒩) x x' ↔ x = x' ≫ 𝒩.succ := by
  constructor
  · intro h
    refine 𝒩.hom_ext_on ρ x (fun S e he => ?_) (fun S e k hk => ?_)
    · have h' := h.comp e
      rw [he] at h'
      exact eq_of_degenerate (countdown_zero.disjoint h') _ _
    · have h' := h.comp e
      rw [hk] at h'
      rw [hk, (countdown_succ k).unique h', Category.assoc]
  · rintro rfl
    exact countdown_succ x'

/-- **`R_k` consists of the initial state `k`**, with the returned value `0`. -/
theorem countdown_returnsIn_iff (n x y : T ⟶ 𝒩.N) :
    ReturnsIn L 𝒩 (countdown L 𝒩) n x y ↔ x = n ∧ y = 𝒩.zeroAt T := by
  let R : Subobject (𝒩.N ⊗ (𝒩.N ⊗ 𝒩.N)) :=
    equalizerSubobject (snd _ _ ≫ fst _ _) (fst _ _) ⊓
      equalizerSubobject (snd _ _ ≫ snd _ _) (𝒩.zeroAt _)
  have hR : ∀ {S : C} (n x y : S ⟶ 𝒩.N),
      R.Factors (lift n (lift x y)) ↔ x = n ∧ y = 𝒩.zeroAt S := fun n x y => by
    refine (holds_inf ..).trans (and_congr ?_ ?_)
    · rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst, lift_fst]
    · rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_snd, NumeralObject.comp_zeroAt]
  have key := returns_unique L 𝒩 (countdown L 𝒩) R
    (fun S x y => (hR _ x y).trans (countdown_returns_iff x y).symm)
    (fun S n x y => (hR _ x y).trans ⟨fun ⟨hx, hy⟩ =>
      ⟨n, (countdown_continues_iff x n).mpr hx, (hR _ _ _).mpr ⟨rfl, hy⟩⟩, fun ⟨x', hc, hr⟩ => by
        obtain ⟨rfl, hy⟩ := (hR _ _ _).mp hr
        exact ⟨(countdown_continues_iff x _).mp hc, hy⟩⟩)
  change (returns L 𝒩 (countdown L 𝒩)).Factors _ ↔ _
  rw [← key, hR]

variable (L 𝒩)

/-- The source of an element of `R_k` is `k`. -/
theorem countdown_source : source L 𝒩 (countdown L 𝒩) = length L 𝒩 (countdown L 𝒩) :=
  ((countdown_returnsIn_iff _ _ _).mp (returnsIn_self L 𝒩 (countdown L 𝒩))).1

/-- The output of every element of `R_k` is `0`. -/
theorem countdown_output : output L 𝒩 (countdown L 𝒩) = 𝒩.zeroAt _ :=
  ((countdown_returnsIn_iff _ _ _).mp (returnsIn_self L 𝒩 (countdown L 𝒩))).2

/-- **Every `R_k` is a singleton**: the finite returns are in bijection with their lengths. -/
theorem countdown_length_isIso : IsIso (length L 𝒩 (countdown L 𝒩)) := by
  have hr : ReturnsIn L 𝒩 (countdown L 𝒩) (𝟙 𝒩.N) (𝟙 𝒩.N) (𝒩.zeroAt 𝒩.N) :=
    (countdown_returnsIn_iff _ _ _).mpr ⟨rfl, rfl⟩
  refine ⟨mkReturn hr, returnObject_ext ?_ ?_ ?_, mkReturn_length hr⟩
  · rw [Category.assoc, mkReturn_length, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, mkReturn_source, Category.comp_id, Category.id_comp, countdown_source]
  · rw [Category.assoc, mkReturn_output, Category.id_comp, countdown_output,
      NumeralObject.comp_zeroAt]

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-- **`H_n` consists of the states `x ≥ n`.** -/
theorem countdown_survive : survive 𝒩 hD hb (countdown L 𝒩) = 𝒩.le :=
  (survive_unique 𝒩 hD hb _ 𝒩.le (fun _ x => 𝒩.zero_le x) (fun _ n x =>
    ⟨fun h => by
      obtain ⟨k, rfl, hk⟩ := 𝒩.exists_pred_of_succ_le h
      exact ⟨k, countdown_succ k, hk⟩, fun ⟨x', hc, hx'⟩ => by
      rw [(countdown_continues_iff x x').mp hc]
      exact (𝒩.succ_le_succ_iff n x').mpr hx'⟩)).symm

/-- Every state is running at every stage, since each trajectory either returns or continues. -/
theorem countdown_running : running L 𝒩 (countdown L 𝒩) = ⊤ :=
  (running_unique L 𝒩 _ ⊤ (fun _ _ => holds_top _) (fun _ n x =>
    ⟨fun _ => 𝒩.cases_on ρ x
      (fun S e he => by
        rw [comp_lift, he]
        exact runStep_return _ _ countdown_zero)
      (fun S e k hk => by
        rw [comp_lift, hk]
        exact runStep_continue (countdown_succ k) (holds_top _)), fun _ => holds_top _⟩)).symm

/-- **The states completed at stage `n`** are the `x < n`. -/
theorem countdown_completedBy (n x : T ⟶ 𝒩.N) :
    (runFamily 𝒩 hD hb (countdown L 𝒩)).completedBy.Factors (lift n x) ↔
      𝒩.lt.Factors (lift x n) := by
  rw [completedBy_runFamily, factors_finishedBy]
  constructor
  · rintro ⟨k, y, hk, hr⟩
    rwa [((countdown_returnsIn_iff k x y).mp hr).1]
  · intro h
    exact ⟨x, 𝒩.zeroAt T, h, (countdown_returnsIn_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- **The guarded diagram retains the number of transitions**: the initial state `x` is completed at
stage `x + 1`. -/
theorem countdown_completedPoint_stage :
    (run_isNormalForm 𝒩 hD hb (countdown L 𝒩)).completedPoint ≫ (Run L 𝒩 (countdown L 𝒩)).stage =
      source L 𝒩 (countdown L 𝒩) ≫ 𝒩.succ := by
  rw [RunningFamily.IsNormalForm.completedPoint_stage, countdown_source]
  rfl

variable (hN : Overt ρ σ 𝒩.N)

/-- **The iteration returns `0` on all inputs.** -/
theorem countdown_iterate : iterate hD hb hN (countdown L 𝒩) = 𝒩.zeroAt 𝒩.N ≫ (L 𝒩.N).defined :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [iterate_value, ← Category.assoc, NumeralObject.comp_zeroAt, cancel_mono]
    constructor
    · rintro ⟨n, hn⟩
      exact ((countdown_returnsIn_iff n x y).mp hn).2.symm
    · rintro rfl
      exact ⟨x, (countdown_returnsIn_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- **The eventual result retains the common returned value.** -/
theorem countdown_eventualResult : (runFamily 𝒩 hD hb (countdown L 𝒩)).eventualResult L hN =
    𝒩.zeroAt 𝒩.N ≫ (L 𝒩.N).defined := countdown_iterate L 𝒩 hD hb hN

end Countdown

end FiniteReturns

end EffectiveDomainTheory
