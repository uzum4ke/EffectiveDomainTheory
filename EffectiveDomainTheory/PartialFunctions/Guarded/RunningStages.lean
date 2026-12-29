import EffectiveDomainTheory.PartialFunctions.Guarded.RunningProcesses

/-!
# The stages of a running process (Proposition 34.22)

* **The stages.** `G₀ = X` (`FiniteReturns.runZero_isPullback`) and, uniformly in `n`,
  `G_{n+1} = P_Y +_X (P_X ×_{ν,X} G_n)` (`FiniteReturns.runSucc_isDisjointUnion`,
  `FiniteReturns.runSuccIso`).
* **The restrictions.** The first restriction is `[c_Y, c_X] : G₁ → X` (`run_res_zero_return`,
  `run_res_zero_continue`). Each succeeding restriction is the identity on the return summand
  (`run_res_return`) and the preceding restriction on the continuation summand
  (`run_res_continue`). The isomorphism `Run(f) ≅ ▷_X Ψ_f(Run(f))` is the stage recurrence
  (`runZero_fixed`, `runReturn_fixed`, `runContinue_fixed`).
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
variable {S T U V W X Y Z Γ Δ : C}

namespace FiniteReturns

open InverseDiagram

variable [HasFiniteCoproducts C] (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable (𝒩 : NumeralObject C) (f : X ⟶ (L (Y ⨿ X)).obj)

/-! ## The stages -/

section Presentation

theorem exists_runZero : ∃ i : X ⟶ (Run L 𝒩 f).total,
    i ≫ (Run L 𝒩 f).stage = 𝒩.zeroAt X ∧ i ≫ (Run L 𝒩 f).base = 𝟙 X :=
  ((run_hasExtent L 𝒩 f).factors_iff _ _).mp (running_zero _)

/-- `X → G₀`. -/
def runZero : X ⟶ (Run L 𝒩 f).total := (exists_runZero L 𝒩 f).choose

@[reassoc] theorem runZero_stage : runZero L 𝒩 f ≫ (Run L 𝒩 f).stage = 𝒩.zeroAt X :=
  (exists_runZero L 𝒩 f).choose_spec.1

@[reassoc] theorem runZero_base : runZero L 𝒩 f ≫ (Run L 𝒩 f).base = 𝟙 X :=
  (exists_runZero L 𝒩 f).choose_spec.2

/-- **`G₀ = X`.** -/
theorem runZero_isPullback :
    IsPullback (runZero L 𝒩 f) (toUnit X) (Run L 𝒩 f).stage 𝒩.zero := by
  refine IsPullback.mk' (runZero_stage L 𝒩 f) (fun T a b h _ => ?_) (fun T w t h => ?_)
  · have k := congrArg (· ≫ (Run L 𝒩 f).base) h
    simpa only [Category.assoc, runZero_base, Category.comp_id] using k
  · refine ⟨w ≫ (Run L 𝒩 f).base, (run_hasExtent L 𝒩 f).ext ?_ ?_, Subsingleton.elim _ _⟩
    · rw [Category.assoc, runZero_stage, NumeralObject.comp_zeroAt, h,
        Subsingleton.elim t (toUnit T)]
    · rw [Category.assoc, runZero_base, Category.comp_id]

theorem exists_runReturn : ∃ i : 𝒩.N ⊗ (exitDomain L f : C) ⟶ (Run L 𝒩 f).total,
    i ≫ (Run L 𝒩 f).stage = fst _ _ ≫ 𝒩.succ ∧
      i ≫ (Run L 𝒩 f).base = snd _ _ ≫ (exitDomain L f).arrow :=
  ((run_hasExtent L 𝒩 f).factors_iff _ _).mp
    (running_return _ ((exitValue_returns L f).comp (snd _ _)))

/-- The return summand `P_Y → G_{n+1}`, uniformly in `n`. -/
def runReturn : 𝒩.N ⊗ (exitDomain L f : C) ⟶ (Run L 𝒩 f).total :=
  (exists_runReturn L 𝒩 f).choose

@[reassoc] theorem runReturn_stage :
    runReturn L 𝒩 f ≫ (Run L 𝒩 f).stage = fst _ _ ≫ 𝒩.succ :=
  (exists_runReturn L 𝒩 f).choose_spec.1

@[reassoc] theorem runReturn_base :
    runReturn L 𝒩 f ≫ (Run L 𝒩 f).base = snd _ _ ≫ (exitDomain L f).arrow :=
  (exists_runReturn L 𝒩 f).choose_spec.2

theorem exists_runContinue :
    ∃ i : pullback (Run L 𝒩 f).base (nextState L f) ⟶ (Run L 𝒩 f).total,
      i ≫ (Run L 𝒩 f).stage = (pullback.fst _ _ ≫ (Run L 𝒩 f).stage) ≫ 𝒩.succ ∧
        i ≫ (Run L 𝒩 f).base = pullback.snd _ _ ≫ (stepDomain L f).arrow :=
  ((run_hasExtent L 𝒩 f).factors_iff _ _).mp
    (running_continue ((nextState_continues L f).comp (pullback.snd _ _)) (by
      rw [← pullback.condition]
      exact (run_hasExtent L 𝒩 f).factors _))

/-- The continuation summand `P_X ×_{ν,X} G_n → G_{n+1}`, uniformly in `n`. -/
def runContinue : pullback (Run L 𝒩 f).base (nextState L f) ⟶ (Run L 𝒩 f).total :=
  (exists_runContinue L 𝒩 f).choose

@[reassoc] theorem runContinue_stage : runContinue L 𝒩 f ≫ (Run L 𝒩 f).stage =
    (pullback.fst _ _ ≫ (Run L 𝒩 f).stage) ≫ 𝒩.succ :=
  (exists_runContinue L 𝒩 f).choose_spec.1

@[reassoc] theorem runContinue_base : runContinue L 𝒩 f ≫ (Run L 𝒩 f).base =
    pullback.snd _ _ ≫ (stepDomain L f).arrow :=
  (exists_runContinue L 𝒩 f).choose_spec.2

/-- The family `n ↦ G_{n+1}`. -/
abbrev runSucc : C := pullback (Run L 𝒩 f).stage 𝒩.succ

/-- `P_Y → G_{n+1}` over `N`. -/
def returnSummand : 𝒩.N ⊗ (exitDomain L f : C) ⟶ runSucc L 𝒩 f :=
  pullback.lift (runReturn L 𝒩 f) (fst _ _) (runReturn_stage L 𝒩 f)

/-- `P_X ×_{ν,X} G_n → G_{n+1}` over `N`. -/
def continueSummand : pullback (Run L 𝒩 f).base (nextState L f) ⟶ runSucc L 𝒩 f :=
  pullback.lift (runContinue L 𝒩 f) (pullback.fst _ _ ≫ (Run L 𝒩 f).stage)
    (runContinue_stage L 𝒩 f)

theorem returnSummand_base : returnSummand L 𝒩 f ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base =
    snd _ _ ≫ (exitDomain L f).arrow := by
  rw [returnSummand, pullback.lift_fst_assoc, runReturn_base]

theorem continueSummand_base : continueSummand L 𝒩 f ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base =
    pullback.snd _ _ ≫ (stepDomain L f).arrow := by
  rw [continueSummand, pullback.lift_fst_assoc, runContinue_base]

/-- **`G_{n+1} = P_Y +_X (P_X ×_{ν,X} G_n)`**, uniformly in `n`. -/
theorem runSucc_isDisjointUnion : FiniteSums.IsDisjointUnion ρ (returnSummand L 𝒩 f)
    (continueSummand L 𝒩 f) where
  mono_left := ⟨fun {T} a b h => by
    have h₁ := congrArg (· ≫ pullback.snd _ _) h
    have h₂ := congrArg (· ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base) h
    simp only [Category.assoc, returnSummand_base] at h₂
    simp only [Category.assoc, returnSummand, pullback.lift_snd] at h₁
    refine CartesianMonoidalCategory.hom_ext _ _ h₁ ((cancel_mono (exitDomain L f).arrow).mp ?_)
    rw [Category.assoc, Category.assoc, h₂]⟩
  mono_right := ⟨fun {T} a b h => by
    have h₁ := congrArg (· ≫ pullback.snd _ _) h
    have h₂ := congrArg (· ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base) h
    simp only [Category.assoc, continueSummand_base] at h₂
    simp only [Category.assoc, continueSummand, pullback.lift_snd] at h₁
    have h₃ : a ≫ pullback.snd (Run L 𝒩 f).base (nextState L f) = b ≫ pullback.snd _ _ := by
      rw [← cancel_mono (stepDomain L f).arrow, Category.assoc, Category.assoc, h₂]
    refine pullback.hom_ext ((run_hasExtent L 𝒩 f).ext ?_ ?_) h₃
    · rw [Category.assoc, Category.assoc, h₁]
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₃]⟩
  disjoint T a b h := by
    have h₂ := congrArg (· ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base) h
    simp only [Category.assoc, returnSummand_base, continueSummand_base] at h₂
    refine step_degenerate (L := L) (f := f) (p := a ≫ snd _ _) (q := b ≫ pullback.snd _ _) ?_
    rw [Category.assoc, Category.assoc, h₂]
  cover R h₁ h₂ := by
    refine le_antisymm le_top (le_iff_holds.mpr fun T z _ => ?_)
    have hz := (run_hasExtent L 𝒩 f).factors (z ≫ pullback.fst _ _)
    rw [Category.assoc z, pullback.condition, ← Category.assoc z, running_succ] at hz
    have hext : ∀ {S : C} (a b : S ⟶ runSucc L 𝒩 f), a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ →
        a ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base = b ≫ pullback.fst _ _ ≫ (Run L 𝒩 f).base →
          a = b := fun a b l₁ l₂ => by
      refine pullback.hom_ext ((run_hasExtent L 𝒩 f).ext ?_ ?_) l₁
      · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% l₁]
      · rw [Category.assoc, Category.assoc, l₂]
    refine runStep_cases hz (fun S e y hy => ?_) (fun S e x' hc hg => ?_)
    · have hd := (factors_exitDomain L f _).mpr ⟨y, hy⟩
      have hw : e ≫ z = lift (e ≫ z ≫ pullback.snd _ _) ((exitDomain L f).factorThru _ hd) ≫
          returnSummand L 𝒩 f := by
        refine hext _ _ ?_ ?_
        · rw [Category.assoc, Category.assoc, returnSummand, pullback.lift_snd, lift_fst]
        · rw [Category.assoc, Category.assoc, returnSummand_base, lift_snd_assoc,
            Subobject.factorThru_arrow, Category.assoc]
      rw [hw]
      exact holds_precomp h₁ _
    · have hd := (factors_stepDomain L f _).mpr ⟨x', hc⟩
      obtain ⟨g, hg₁, hg₂⟩ := ((run_hasExtent L 𝒩 f).factors_iff _ _).mp hg
      have hn : (stepDomain L f).factorThru _ hd ≫ nextState L f = x' := by
        rw [comp_nextState, Subobject.factorThru_arrow]
        exact hc
      have hw : e ≫ z = pullback.lift g ((stepDomain L f).factorThru _ hd) (hg₂.trans hn.symm) ≫
          continueSummand L 𝒩 f := by
        refine hext _ _ ?_ ?_
        · rw [Category.assoc, Category.assoc, continueSummand, pullback.lift_snd,
            pullback.lift_fst_assoc, hg₁]
        · rw [Category.assoc, Category.assoc, continueSummand_base, pullback.lift_snd_assoc,
            Subobject.factorThru_arrow, Category.assoc]
      rw [hw]
      exact holds_precomp h₂ _

/-- The stage recurrence as an isomorphism over `N`. -/
def runSuccIso : (𝒩.N ⊗ (exitDomain L f : C)) ⨿ pullback (Run L 𝒩 f).base (nextState L f) ≅
    runSucc L 𝒩 f :=
  (coprodIsCoprod _ _).coconePointUniqueUpToIso (runSucc_isDisjointUnion L 𝒩 f).isColimit

@[reassoc] theorem inl_runSuccIso :
    coprod.inl ≫ (runSuccIso L 𝒩 f).hom = returnSummand L 𝒩 f :=
  (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.left⟩

@[reassoc] theorem inr_runSuccIso :
    coprod.inr ≫ (runSuccIso L 𝒩 f).hom = continueSummand L 𝒩 f :=
  (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.right⟩

end Presentation

/-! ## The restriction maps -/

section Restrictions

variable {L 𝒩 f}

/-- The restriction to stage zero is the base point. -/
theorem run_res_zero (a : T ⟶ (Run L 𝒩 f).total) :
    (Run L 𝒩 f).Res a (𝒩.zeroAt T) ((a ≫ (Run L 𝒩 f).base) ≫ runZero L 𝒩 f) := by
  refine (run_hasExtent L 𝒩 f).res_iff.mpr ⟨𝒩.zero_le _, ?_, ?_⟩
  · rw [Category.assoc, runZero_stage, NumeralObject.comp_zeroAt]
  · rw [Category.assoc, runZero_base, Category.comp_id]

/-- The restriction `G_{n+1} → G₀ = X` is `c_Y` on the return summand. -/
theorem run_res_zero_return (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) :
    (Run L 𝒩 f).Res (lift n p ≫ runReturn L 𝒩 f) (𝒩.zeroAt T)
      ((p ≫ (exitDomain L f).arrow) ≫ runZero L 𝒩 f) := by
  have h := run_res_zero (lift n p ≫ runReturn L 𝒩 f)
  rwa [Category.assoc (lift n p), runReturn_base, lift_snd_assoc] at h

/-- The restriction `G_{n+1} → G₀ = X` is `c_X` on the continuation summand. -/
theorem run_res_zero_continue (w : T ⟶ pullback (Run L 𝒩 f).base (nextState L f)) :
    (Run L 𝒩 f).Res (w ≫ runContinue L 𝒩 f) (𝒩.zeroAt T)
      ((w ≫ pullback.snd _ _ ≫ (stepDomain L f).arrow) ≫ runZero L 𝒩 f) := by
  have h := run_res_zero (w ≫ runContinue L 𝒩 f)
  rwa [Category.assoc w, runContinue_base] at h

/-- The restriction `G_{n+1} → G_{m+1}` is the identity on the return summand. -/
theorem run_res_return {n m : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n))
    (p : T ⟶ (exitDomain L f : C)) : (Run L 𝒩 f).Res (lift n p ≫ runReturn L 𝒩 f) (m ≫ 𝒩.succ)
      (lift m p ≫ runReturn L 𝒩 f) := by
  refine (run_hasExtent L 𝒩 f).res_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, runReturn_stage, lift_fst_assoc, 𝒩.succ_le_succ_iff]
    exact h
  · rw [Category.assoc, runReturn_stage, lift_fst_assoc]
  · rw [Category.assoc, Category.assoc, runReturn_base, lift_snd_assoc, lift_snd_assoc]

/-- The restriction `G_{n+1} → G_{m+1}` is the restriction `G_n → G_m` on the continuation
summand. -/
theorem run_res_continue {w w' : T ⟶ pullback (Run L 𝒩 f).base (nextState L f)} {m : T ⟶ 𝒩.N}
    (h : (Run L 𝒩 f).Res (w ≫ pullback.fst _ _) m (w' ≫ pullback.fst _ _))
    (hp : w' ≫ pullback.snd _ _ = w ≫ pullback.snd _ _) :
    (Run L 𝒩 f).Res (w ≫ runContinue L 𝒩 f) (m ≫ 𝒩.succ) (w' ≫ runContinue L 𝒩 f) := by
  refine (run_hasExtent L 𝒩 f).res_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, runContinue_stage, ← Category.assoc, 𝒩.succ_le_succ_iff, ← Category.assoc]
    exact h.le
  · rw [Category.assoc, runContinue_stage, ← Category.assoc, ← Category.assoc, h.stage]
  · rw [Category.assoc, Category.assoc, runContinue_base, reassoc_of% hp]

/-- The fixed-object isomorphism at stage zero is the identity of `X`. -/
theorem runZero_fixed (x : T ⟶ X) : (x ≫ runZero L 𝒩 f) ≫ Hom.arrow (runFixed L 𝒩 f).hom =
    x ≫ laterZero ρ (stepDiagram L 𝒩 f (Run L 𝒩 f)) := by
  refine (later_run_hasExtent L 𝒩 f).ext ?_ ?_
  · rw [stage_comp, laterZero_stage, Category.assoc, runZero_stage, NumeralObject.comp_zeroAt]
  · rw [base_comp, laterZero_base, Category.assoc, runZero_base, Category.comp_id]

/-- The fixed-object isomorphism at stage `n + 1` is the identity on the return summand. -/
theorem runReturn_fixed (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) :
    (lift n p ≫ runReturn L 𝒩 f) ≫ Hom.arrow (runFixed L 𝒩 f).hom =
      stepReturn (Run L 𝒩 f) n p ≫ laterSucc ρ _ := by
  refine (later_run_hasExtent L 𝒩 f).ext ?_ ?_
  · rw [stage_comp, laterSucc_stage, Category.assoc, runReturn_stage, lift_fst_assoc,
      stepReturn_stage]
  · rw [base_comp, laterSucc_base, Category.assoc, runReturn_base, lift_snd_assoc,
      stepReturn_base]

/-- The fixed-object isomorphism at stage `n + 1` is the identity on the continuation summand. -/
theorem runContinue_fixed (p : T ⟶ (stepDomain L f : C)) (v : T ⟶ (Run L 𝒩 f).total)
    (h : v ≫ (Run L 𝒩 f).base = p ≫ nextState L f) :
    (pullback.lift v p h ≫ runContinue L 𝒩 f) ≫ Hom.arrow (runFixed L 𝒩 f).hom =
      stepContinue p v h ≫ laterSucc ρ _ := by
  refine (later_run_hasExtent L 𝒩 f).ext ?_ ?_
  · rw [stage_comp, laterSucc_stage, Category.assoc, runContinue_stage, ← Category.assoc,
      pullback.lift_fst_assoc, stepContinue_stage]
  · rw [base_comp, laterSucc_base, Category.assoc, runContinue_base, pullback.lift_snd_assoc,
      stepContinue_base]

end Restrictions

end FiniteReturns

end EffectiveDomainTheory
