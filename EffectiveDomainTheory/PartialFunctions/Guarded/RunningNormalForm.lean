import EffectiveDomainTheory.PartialFunctions.Guarded.RunningSubstitution

/-!
# The normal form of a running process (Proposition 34.22, equation (34.11))

Let `H_n ⊆ X` be the domain of `n` successive continuations of `f : X → L_Σ(Y + X)`
(`FiniteReturns.survive`), so that `H₀ = X` and `P_X ×_X H_n = H_{n+1}` (`survive_zero`,
`survive_succ`, `surviveStep_isPullback`). Then

`G_n ≅ (∑_{k < n} R_k(f)) +_X H_n`.

* The sum `∑_{k < n} R_k(f)` is the object `{(n, r) | length r < n}` of finite returns
  (`FiniteReturns.finished`).
* Uniformly in `n`, the running process is the disjoint union of the two summands over `N × X`
  (`FiniteReturns.normalForm_isDisjointUnion`, `FiniteReturns.normalForm`), and so is each stage
  `G_n` (`FiniteReturns.normalForm_stage`). The identifications preserve the source maps
  (`finishedMap_base`, `surviveMap_base`), and the outputs are those of the finite returns.
* The normal form is natural in substitution: for `f ∘ r = L_Σ(Y + r) ∘ k` the objects `R_n(k)` and
  `H_n(k)` are the pullbacks of `R_n(f)` and `H_n(f)` along `r` (`returnObjectLift_isPullback`,
  `survive_uniform`), compatibly with the inclusions into the running processes
  (`finishedMap_natural`, `surviveMap_natural`).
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

namespace NumeralObject

variable {𝒩 : NumeralObject C}

/-- `i + 1 < k + 1` implies `i < k`. -/
theorem lt_of_succ_lt_succ {i k : T ⟶ 𝒩.N}
    (h : 𝒩.lt.Factors (lift (i ≫ 𝒩.succ) (k ≫ 𝒩.succ))) : 𝒩.lt.Factors (lift i k) := by
  obtain ⟨j, rfl, hj⟩ := 𝒩.exists_pred_of_succ_le ((𝒩.factors_le_iff_lt _ _).mpr h)
  exact (𝒩.factors_le_iff_lt _ _).mp hj

end NumeralObject

namespace FiniteReturns

open InverseDiagram

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-! ## The domain of `n` successive continuations -/

section Survive

/-- **`H ⊆ N × X`**: `H_n` is the domain of `n` successive continuations. -/
def survive : Subobject (𝒩.N ⊗ X) := Partial.extent (power 𝒩 hD (nextMap hD hb f))

theorem factors_survive (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (survive 𝒩 hD hb f).Factors (lift n x) ↔
      ∃ v : T ⟶ X, lift n x ≫ power 𝒩 hD (nextMap hD hb f) = v ≫ (L X).defined :=
  Partial.factors_extent _ _

/-- `H₀ = X`. -/
theorem survive_zero (x : T ⟶ X) : (survive 𝒩 hD hb f).Factors (lift (𝒩.zeroAt T) x) :=
  (factors_survive 𝒩 hD hb f _ _).mpr ⟨x, power_zero hD _ x⟩

/-- `H_{n+1}(x) ⇔ ∃x'. f x = η(inr x') ∧ H_n(x')`. -/
theorem survive_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (survive 𝒩 hD hb f).Factors (lift (n ≫ 𝒩.succ) x) ↔
      ∃ x' : T ⟶ X, Continues L f x x' ∧ (survive 𝒩 hD hb f).Factors (lift n x') := by
  rw [factors_survive]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x', hx, hx'⟩ := (power_succ_value' hD _ n x v).mp hv
    exact ⟨x', (continues_iff_nextMap hD hb f x x').mpr hx,
      (factors_survive 𝒩 hD hb f _ _).mpr ⟨v, hx'⟩⟩
  · rintro ⟨x', hx, hx'⟩
    obtain ⟨v, hv⟩ := (factors_survive 𝒩 hD hb f _ _).mp hx'
    exact ⟨v, (power_succ_value' hD _ n x v).mpr
      ⟨x', (continues_iff_nextMap hD hb f x x').mp hx, hv⟩⟩

/-- The recursion clauses determine `H`. -/
theorem survive_unique (R : Subobject (𝒩.N ⊗ X))
    (h0 : ∀ ⦃T : C⦄ (x : T ⟶ X), R.Factors (lift (𝒩.zeroAt T) x))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X), R.Factors (lift (n ≫ 𝒩.succ) x) ↔
      ∃ x' : T ⟶ X, Continues L f x x' ∧ R.Factors (lift n x')) :
    R = survive 𝒩 hD hb f := by
  refine subobject_ext fun T n x => ⟨fun h => ?_, fun h => ?_⟩
  · refine 𝒩.induction_forall ρ R _ (fun _ x _ => survive_zero 𝒩 hD hb f x)
      (fun S n ih x hx => ?_) n x h
    obtain ⟨x', hc, hr⟩ := (hs n x).mp hx
    have i := ih (𝟙 S) x' (by rwa [Category.id_comp])
    rw [Category.id_comp] at i
    exact (survive_succ 𝒩 hD hb f n x).mpr ⟨x', hc, i⟩
  · refine 𝒩.induction_forall ρ _ R (fun _ x _ => h0 x) (fun S n ih x hx => ?_) n x h
    obtain ⟨x', hc, hr⟩ := (survive_succ 𝒩 hD hb f n x).mp hx
    have i := ih (𝟙 S) x' (by rwa [Category.id_comp])
    rw [Category.id_comp] at i
    exact (hs n x).mpr ⟨x', hc, i⟩

/-- The index and the state of an element of `H`. -/
theorem survive_self : (survive 𝒩 hD hb f).Factors
    (lift ((survive 𝒩 hD hb f).arrow ≫ fst _ _) ((survive 𝒩 hD hb f).arrow ≫ snd _ _)) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_self _

theorem exists_surviveStep :
    ∃ i : pullback ((survive 𝒩 hD hb f).arrow ≫ snd _ _) (nextState L f) ⟶
        (survive 𝒩 hD hb f : C),
      i ≫ (survive 𝒩 hD hb f).arrow ≫ fst _ _ =
        (pullback.fst _ _ ≫ (survive 𝒩 hD hb f).arrow ≫ fst _ _) ≫ 𝒩.succ ∧
      i ≫ (survive 𝒩 hD hb f).arrow ≫ snd _ _ = pullback.snd _ _ ≫ (stepDomain L f).arrow := by
  refine exists_extent_lift ((survive_succ 𝒩 hD hb f _ _).mpr
    ⟨_, (nextState_continues L f).comp (pullback.snd _ _), ?_⟩)
  rw [← pullback.condition, ← comp_lift]
  exact holds_precomp (survive_self 𝒩 hD hb f) _

/-- `P_X ×_X H_n → H_{n+1}`, uniformly in `n`. -/
def surviveStep : pullback ((survive 𝒩 hD hb f).arrow ≫ snd _ _) (nextState L f) ⟶
    (survive 𝒩 hD hb f : C) := (exists_surviveStep 𝒩 hD hb f).choose

theorem surviveStep_index : surviveStep 𝒩 hD hb f ≫ (survive 𝒩 hD hb f).arrow ≫ fst _ _ =
    (pullback.fst _ _ ≫ (survive 𝒩 hD hb f).arrow ≫ fst _ _) ≫ 𝒩.succ :=
  (exists_surviveStep 𝒩 hD hb f).choose_spec.1

theorem surviveStep_source : surviveStep 𝒩 hD hb f ≫ (survive 𝒩 hD hb f).arrow ≫ snd _ _ =
    pullback.snd _ _ ≫ (stepDomain L f).arrow :=
  (exists_surviveStep 𝒩 hD hb f).choose_spec.2

/-- **`P_X ×_X H_n = H_{n+1}`**, uniformly in `n`: the pullback uses the continuation map. -/
theorem surviveStep_isPullback : IsPullback (surviveStep 𝒩 hD hb f)
    (pullback.fst _ _ ≫ (survive 𝒩 hD hb f).arrow ≫ fst _ _)
    ((survive 𝒩 hD hb f).arrow ≫ fst _ _) 𝒩.succ := by
  refine IsPullback.mk' (surviveStep_index 𝒩 hD hb f) (fun T a b h₁ h₂ => ?_) (fun T w n h => ?_)
  · have k := congrArg (· ≫ (survive 𝒩 hD hb f).arrow ≫ snd _ _) h₁
    simp only [Category.assoc, surviveStep_source] at k
    have k₁ : a ≫ pullback.snd ((survive 𝒩 hD hb f).arrow ≫ snd _ _) (nextState L f) =
        b ≫ pullback.snd _ _ := by
      rw [← cancel_mono (stepDomain L f).arrow, Category.assoc, Category.assoc, k]
    refine pullback.hom_ext (extent_hom_ext ?_ ?_) k₁
    · rw [Category.assoc, Category.assoc, h₂]
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% k₁]
  · have hw := factors_extent_arrow w
    rw [h] at hw
    obtain ⟨x', hc, hx'⟩ := (survive_succ 𝒩 hD hb f _ _).mp hw
    have hd := (factors_stepDomain L f _).mpr ⟨x', hc⟩
    have hn : (stepDomain L f).factorThru _ hd ≫ nextState L f = x' := by
      rw [comp_nextState, Subobject.factorThru_arrow]
      exact hc
    obtain ⟨v, hv₁, hv₂⟩ := exists_extent_lift hx'
    refine ⟨pullback.lift v ((stepDomain L f).factorThru _ hd) (hv₂.trans hn.symm),
      extent_hom_ext ?_ ?_, ?_⟩
    · rw [Category.assoc, surviveStep_index, ← Category.assoc, pullback.lift_fst_assoc, hv₁, h]
    · rw [Category.assoc, surviveStep_source, pullback.lift_snd_assoc, Subobject.factorThru_arrow]
    · rw [pullback.lift_fst_assoc, hv₁]

end Survive

/-! ## Returns in fewer than `n` steps -/

section Finished

/-- `{(n, x) | ∃k < n. ∃y. R_k(x, y)}`, the extent of the `n`-th approximant. -/
def finishedBy : Subobject (𝒩.N ⊗ X) := Partial.extent (approx 𝒩 hD hb f)

theorem factors_finishedBy (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (finishedBy 𝒩 hD hb f).Factors (lift n x) ↔
      ∃ (k : T ⟶ 𝒩.N) (y : T ⟶ Y), 𝒩.lt.Factors (lift k n) ∧ ReturnsIn L 𝒩 f k x y := by
  refine (Partial.factors_extent _ _).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨k, y, hk, hr⟩ => ⟨y, ?_⟩⟩
  · obtain ⟨k, hk, hr⟩ := (approx_value 𝒩 hD hb f n x y).mp hy
    exact ⟨k, y, hk, hr⟩
  · exact (approx_value 𝒩 hD hb f n x y).mpr ⟨k, hk, hr⟩

variable {f}

theorem finishedBy_zero {x : T ⟶ X} (h : (finishedBy 𝒩 hD hb f).Factors (lift (𝒩.zeroAt T) x)) :
    Truth.Degenerate ρ T := by
  obtain ⟨k, _, hk, _⟩ := (factors_finishedBy 𝒩 hD hb f _ _).mp h
  exact 𝒩.degenerate_of_lt_zero ρ hk

theorem finishedBy_return (n : T ⟶ 𝒩.N) {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) :
    (finishedBy 𝒩 hD hb f).Factors (lift (n ≫ 𝒩.succ) x) :=
  (factors_finishedBy 𝒩 hD hb f _ _).mpr
    ⟨𝒩.zeroAt T, y, 𝒩.zero_lt_succ n, (returnsIn_zero x y).mpr h⟩

theorem finishedBy_continue {n : T ⟶ 𝒩.N} {x x' : T ⟶ X} (h : Continues L f x x')
    (hx : (finishedBy 𝒩 hD hb f).Factors (lift n x')) :
    (finishedBy 𝒩 hD hb f).Factors (lift (n ≫ 𝒩.succ) x) := by
  obtain ⟨k, y, hk, hr⟩ := (factors_finishedBy 𝒩 hD hb f _ _).mp hx
  exact (factors_finishedBy 𝒩 hD hb f _ _).mpr
    ⟨k ≫ 𝒩.succ, y, 𝒩.succ_lt_succ hk, (returnsIn_succ k x y).mpr ⟨x', h, hr⟩⟩

theorem finishedBy_succ_cases {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (h : (finishedBy 𝒩 hD hb f).Factors (lift (n ≫ 𝒩.succ) x)) {R : Subobject Δ} {q : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), Returns L f (e ≫ x) y → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X), Continues L f (e ≫ x) x' →
      (finishedBy 𝒩 hD hb f).Factors (lift (e ≫ n) x') → R.Factors (e ≫ q)) : R.Factors q := by
  obtain ⟨k, y, hk, hr⟩ := (factors_finishedBy 𝒩 hD hb f _ _).mp h
  refine 𝒩.cases_on ρ k (fun S e he => ?_) (fun S e j hj => ?_)
  · have hr' := hr.comp e
    rw [he, returnsIn_zero] at hr'
    exact h₁ e _ hr'
  · have hr' := hr.comp e
    rw [hj] at hr'
    obtain ⟨x', hc, hr'⟩ := (returnsIn_succ _ _ _).mp hr'
    have hk' := holds_precomp hk e
    rw [comp_lift, hj, ← Category.assoc] at hk'
    exact h₂ e x' hc ((factors_finishedBy 𝒩 hD hb f _ _).mpr
      ⟨j, _, NumeralObject.lt_of_succ_lt_succ hk', hr'⟩)

variable (f)

/-- A finite return in fewer than `n` steps is a trajectory of length `n`. -/
theorem finishedBy_running {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (h : (finishedBy 𝒩 hD hb f).Factors (lift n x)) : (running L 𝒩 f).Factors (lift n x) :=
  le_of_run_clauses (fun _ x => running_zero x)
    (fun T n x hx => finishedBy_succ_cases 𝒩 hD hb hx
      (fun S e y hy => by
        rw [comp_lift]
        exact runStep_return _ _ hy)
      (fun S e x' hc hq => by
        rw [comp_lift]
        exact runStep_continue hc hq))
    (fun _ n x => (running_succ n x).mpr) n x h

/-- `n` successive continuations are a trajectory of length `n`. -/
theorem survive_running {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (h : (survive 𝒩 hD hb f).Factors (lift n x)) : (running L 𝒩 f).Factors (lift n x) :=
  le_of_run_clauses (fun _ x => running_zero x)
    (fun T n x hx => by
      obtain ⟨x', hc, hq⟩ := (survive_succ 𝒩 hD hb f n x).mp hx
      exact runStep_continue hc hq)
    (fun _ n x => (running_succ n x).mpr) n x h

/-- **A trajectory of length `n` has returned in fewer than `n` steps, or it has continued `n`
times.** The successor pullback is distributed over the coproduct. -/
theorem running_cases {n : T ⟶ 𝒩.N} {x : T ⟶ X} (h : (running L 𝒩 f).Factors (lift n x)) :
    (Truth.disj ρ (finishedBy 𝒩 hD hb f) (survive 𝒩 hD hb f)).Factors (lift n x) :=
  le_of_run_clauses (fun _ x => Truth.disj_inr _ (survive_zero 𝒩 hD hb f x))
    (fun _ n x => (running_succ n x).mp)
    (fun T n x hx => runStep_cases hx
      (fun S e y hy => by
        rw [comp_lift, ← Category.assoc]
        exact Truth.disj_inl _ (finishedBy_return 𝒩 hD hb _ hy))
      (fun S e x' hc hq => by
        rw [comp_lift, ← Category.assoc]
        refine FiniteSums.disj_cases hq (fun S' d hd => ?_) (fun S' d hd => ?_)
        · rw [comp_lift] at hd ⊢
          rw [← Category.assoc]
          exact Truth.disj_inl _ (finishedBy_continue 𝒩 hD hb (hc.comp d) hd)
        · rw [comp_lift] at hd ⊢
          rw [← Category.assoc]
          exact Truth.disj_inr _ ((survive_succ 𝒩 hD hb f _ _).mpr ⟨_, hc.comp d, hd⟩))) n x h

/-- A trajectory does not both return in fewer than `n` steps and continue `n` times. -/
theorem finished_survive_disjoint {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (h : (finishedBy 𝒩 hD hb f).Factors (lift n x))
    (h' : (survive 𝒩 hD hb f).Factors (lift n x)) : Truth.Degenerate ρ T := by
  refine (Truth.holds_falsum ρ _).mp (𝒩.induction_forall ρ
    (finishedBy 𝒩 hD hb f ⊓ survive 𝒩 hD hb f) (Truth.falsum ρ _) (fun S x hx => ?_)
    (fun S n ih x hx => ?_) n x ((holds_inf _ _ _).mpr ⟨h, h'⟩))
  · exact (Truth.holds_falsum ρ _).mpr
      (finishedBy_zero 𝒩 hD hb ((holds_inf _ _ _).mp hx).1)
  · obtain ⟨h₁, h₂⟩ := (holds_inf _ _ _).mp hx
    obtain ⟨x', hc, hx'⟩ := (survive_succ 𝒩 hD hb f n x).mp h₂
    refine finishedBy_succ_cases 𝒩 hD hb h₁ (fun S e y hy => ?_) (fun S e x'' hc' hq => ?_)
    · exact (hy.disjoint (hc.comp e)).factors _ _
    · have e₁ : x'' = e ≫ x' := hc'.unique (hc.comp e)
      have k₂ := holds_precomp hx' e
      rw [comp_lift] at k₂
      rw [e₁] at hq
      have i := ih e (e ≫ x') ((holds_inf _ _ _).mpr ⟨hq, k₂⟩)
      exact ((Truth.holds_falsum ρ _).mp i).factors _ _

end Finished

/-! ## The normal form -/

section NormalForm

variable (L) in
/-- **`∑_{k < n} R_k(f)`**, uniformly in `n`: the finite returns of length less than `n`. -/
def finished : Subobject (𝒩.N ⊗ returnObject L 𝒩 f) :=
  pull (lift (snd _ _ ≫ length L 𝒩 f) (fst _ _)) 𝒩.lt

theorem factors_finished (n : T ⟶ 𝒩.N) (w : T ⟶ returnObject L 𝒩 f) :
    (finished L 𝒩 f).Factors (lift n w) ↔ 𝒩.lt.Factors (lift (w ≫ length L 𝒩 f) n) := by
  rw [finished, holds_pull, comp_lift, lift_fst, lift_snd_assoc]

theorem finished_self : 𝒩.lt.Factors
    (lift (((finished L 𝒩 f).arrow ≫ snd _ _) ≫ length L 𝒩 f)
      ((finished L 𝒩 f).arrow ≫ fst _ _)) := by
  rw [← factors_finished, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_self _

include hD hb in
theorem exists_finishedMap : ∃ i : (finished L 𝒩 f : C) ⟶ (Run L 𝒩 f).total,
    i ≫ (Run L 𝒩 f).stage = (finished L 𝒩 f).arrow ≫ fst _ _ ∧
      i ≫ (Run L 𝒩 f).base = ((finished L 𝒩 f).arrow ≫ snd _ _) ≫ source L 𝒩 f :=
  ((run_hasExtent L 𝒩 f).factors_iff _ _).mp (finishedBy_running 𝒩 hD hb f
    ((factors_finishedBy 𝒩 hD hb f _ _).mpr ⟨_, _, finished_self 𝒩 f,
      (returnsIn_self L 𝒩 f).comp _⟩))

/-- The summand `∑_{k < n} R_k(f) → G_n`. -/
def finishedMap : (finished L 𝒩 f : C) ⟶ (Run L 𝒩 f).total :=
  (exists_finishedMap 𝒩 hD hb f).choose

theorem finishedMap_stage : finishedMap 𝒩 hD hb f ≫ (Run L 𝒩 f).stage =
    (finished L 𝒩 f).arrow ≫ fst _ _ := (exists_finishedMap 𝒩 hD hb f).choose_spec.1

/-- The inclusion of the finite returns preserves the source. -/
theorem finishedMap_base : finishedMap 𝒩 hD hb f ≫ (Run L 𝒩 f).base =
    ((finished L 𝒩 f).arrow ≫ snd _ _) ≫ source L 𝒩 f :=
  (exists_finishedMap 𝒩 hD hb f).choose_spec.2

theorem exists_surviveMap : ∃ i : (survive 𝒩 hD hb f : C) ⟶ (Run L 𝒩 f).total,
    i ≫ (Run L 𝒩 f).stage = (survive 𝒩 hD hb f).arrow ≫ fst _ _ ∧
      i ≫ (Run L 𝒩 f).base = (survive 𝒩 hD hb f).arrow ≫ snd _ _ :=
  ((run_hasExtent L 𝒩 f).factors_iff _ _).mp
    (survive_running 𝒩 hD hb f (survive_self 𝒩 hD hb f))

/-- The summand `H_n → G_n`. -/
def surviveMap : (survive 𝒩 hD hb f : C) ⟶ (Run L 𝒩 f).total :=
  (exists_surviveMap 𝒩 hD hb f).choose

theorem surviveMap_stage : surviveMap 𝒩 hD hb f ≫ (Run L 𝒩 f).stage =
    (survive 𝒩 hD hb f).arrow ≫ fst _ _ := (exists_surviveMap 𝒩 hD hb f).choose_spec.1

/-- The inclusion of the unfinished trajectories preserves the source. -/
theorem surviveMap_base : surviveMap 𝒩 hD hb f ≫ (Run L 𝒩 f).base =
    (survive 𝒩 hD hb f).arrow ≫ snd _ _ := (exists_surviveMap 𝒩 hD hb f).choose_spec.2

/-- **The normal form (34.11)**, uniformly in `n`: `G_n` is the disjoint union of
`∑_{k < n} R_k(f)` and `H_n` over `X`. -/
theorem normalForm_isDisjointUnion : FiniteSums.IsDisjointUnion ρ (finishedMap 𝒩 hD hb f)
    (surviveMap 𝒩 hD hb f) where
  mono_left := ⟨fun {T} a b h => by
    have := mono_source L 𝒩 f
    have h₁ := congrArg (· ≫ (Run L 𝒩 f).stage) h
    have h₂ := congrArg (· ≫ (Run L 𝒩 f).base) h
    simp only [Category.assoc, finishedMap_stage] at h₁
    simp only [Category.assoc, finishedMap_base] at h₂
    refine extent_hom_ext h₁ ((cancel_mono (source L 𝒩 f)).mp ?_)
    simpa only [Category.assoc] using h₂⟩
  mono_right := ⟨fun {T} a b h => by
    have h₁ := congrArg (· ≫ (Run L 𝒩 f).stage) h
    have h₂ := congrArg (· ≫ (Run L 𝒩 f).base) h
    simp only [Category.assoc, surviveMap_stage] at h₁
    simp only [Category.assoc, surviveMap_base] at h₂
    exact extent_hom_ext h₁ h₂⟩
  disjoint T a b h := by
    have h₁ := congrArg (· ≫ (Run L 𝒩 f).stage) h
    have h₂ := congrArg (· ≫ (Run L 𝒩 f).base) h
    simp only [Category.assoc, finishedMap_stage, surviveMap_stage] at h₁
    simp only [Category.assoc, finishedMap_base, surviveMap_base] at h₂
    have k₁ : (finishedBy 𝒩 hD hb f).Factors (lift (a ≫ (finished L 𝒩 f).arrow ≫ fst _ _)
        (a ≫ ((finished L 𝒩 f).arrow ≫ snd _ _) ≫ source L 𝒩 f)) := by
      rw [← comp_lift]
      exact holds_precomp ((factors_finishedBy 𝒩 hD hb f _ _).mpr ⟨_, _, finished_self 𝒩 f,
        (returnsIn_self L 𝒩 f).comp _⟩) a
    have k₂ := factors_extent_arrow b
    rw [← h₁, ← h₂] at k₂
    rw [Category.assoc] at k₁
    exact finished_survive_disjoint 𝒩 hD hb f k₁ k₂
  cover R h₁ h₂ := by
    refine le_antisymm le_top (le_iff_holds.mpr fun T z _ => ?_)
    refine FiniteSums.disj_cases (running_cases 𝒩 hD hb f ((run_hasExtent L 𝒩 f).factors z))
      (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_lift] at he
      obtain ⟨k, y, hk, hr⟩ := (factors_finishedBy 𝒩 hD hb f _ _).mp he
      have hw : (finished L 𝒩 f).Factors (lift (e ≫ z ≫ (Run L 𝒩 f).stage) (mkReturn hr)) := by
        rw [factors_finished, mkReturn_length]
        exact hk
      obtain ⟨w, hw₁, hw₂⟩ := exists_extent_lift hw
      have e₁ : e ≫ z = w ≫ finishedMap 𝒩 hD hb f := by
        refine (run_hasExtent L 𝒩 f).ext ?_ ?_
        · rw [Category.assoc, Category.assoc, finishedMap_stage, hw₁]
        · rw [Category.assoc, Category.assoc, finishedMap_base, ← Category.assoc w, hw₂,
            mkReturn_source]
      rw [e₁]
      exact holds_precomp h₁ w
    · rw [comp_lift] at he
      obtain ⟨w, hw₁, hw₂⟩ := exists_extent_lift he
      have e₁ : e ≫ z = w ≫ surviveMap 𝒩 hD hb f := by
        refine (run_hasExtent L 𝒩 f).ext ?_ ?_
        · rw [Category.assoc, Category.assoc, surviveMap_stage, hw₁]
        · rw [Category.assoc, Category.assoc, surviveMap_base, hw₂]
      rw [e₁]
      exact holds_precomp h₂ w

/-- **Proposition 34.22, (34.11)**: `G_n ≅ (∑_{k < n} R_k(f)) +_X H_n`, as an isomorphism of
families over `N × X`. -/
def normalForm : Over.mk (coprod.desc
      (lift ((finished L 𝒩 f).arrow ≫ fst _ _)
        (((finished L 𝒩 f).arrow ≫ snd _ _) ≫ source L 𝒩 f))
      (survive 𝒩 hD hb f).arrow) ≅
    Over.mk (lift (Run L 𝒩 f).stage (Run L 𝒩 f).base) :=
  Over.isoMk ((coprodIsCoprod _ _).coconePointUniqueUpToIso
    (normalForm_isDisjointUnion 𝒩 hD hb f).isColimit) (by
      refine coprod.hom_ext ?_ ?_
      · have h := (coprodIsCoprod (finished L 𝒩 f : C)
          (survive 𝒩 hD hb f : C)).comp_coconePointUniqueUpToIso_hom
            (normalForm_isDisjointUnion 𝒩 hD hb f).isColimit ⟨WalkingPair.left⟩
        have h' : coprod.inl ≫ ((coprodIsCoprod _ _).coconePointUniqueUpToIso
            (normalForm_isDisjointUnion 𝒩 hD hb f).isColimit).hom = finishedMap 𝒩 hD hb f := h
        refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h').trans ?_)
        refine Eq.trans ?_ (coprod.inl_desc _ _).symm
        change finishedMap 𝒩 hD hb f ≫ lift (Run L 𝒩 f).stage (Run L 𝒩 f).base = _
        rw [comp_lift, finishedMap_stage, finishedMap_base]
      · have h := (coprodIsCoprod (finished L 𝒩 f : C)
          (survive 𝒩 hD hb f : C)).comp_coconePointUniqueUpToIso_hom
            (normalForm_isDisjointUnion 𝒩 hD hb f).isColimit ⟨WalkingPair.right⟩
        have h' : coprod.inr ≫ ((coprodIsCoprod _ _).coconePointUniqueUpToIso
            (normalForm_isDisjointUnion 𝒩 hD hb f).isColimit).hom = surviveMap 𝒩 hD hb f := h
        refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h').trans ?_)
        refine Eq.trans ?_ (coprod.inr_desc _ _).symm
        change surviveMap 𝒩 hD hb f ≫ lift (Run L 𝒩 f).stage (Run L 𝒩 f).base = _
        rw [comp_lift, surviveMap_stage, surviveMap_base, ← comp_lift, lift_fst_snd,
          Category.comp_id])

omit [MonoidalClosed C] [HasFiniteCoproducts C] in
/-- A summand of a family over `N` at one stage is the pullback of the summand. -/
theorem stage_isPullback {A B : C} (i : A ⟶ B) (s : B ⟶ 𝒩.N) (n : T ⟶ 𝒩.N) :
    IsPullback (pullback.lift (pullback.fst (i ≫ s) n ≫ i) (pullback.snd (i ≫ s) n)
        (by rw [Category.assoc, pullback.condition])) (pullback.fst (i ≫ s) n)
      (pullback.fst s n) i := by
  refine IsPullback.mk' (pullback.lift_fst _ _ _) (fun S a b h₁ h₂ => ?_) (fun S w a h => ?_)
  · refine pullback.hom_ext h₂ ?_
    have k := congrArg (· ≫ pullback.snd _ _) h₁
    simpa only [Category.assoc, pullback.lift_snd] using k
  · refine ⟨pullback.lift a (w ≫ pullback.snd _ _) ?_, pullback.hom_ext ?_ ?_,
      pullback.lift_fst _ _ _⟩
    · rw [← Category.assoc, ← h, Category.assoc, pullback.condition, Category.assoc]
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, h]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

/-- **The normal form at one stage** `n`: the stage `G_n` is the disjoint union of
`∑_{k < n} R_k(f)` and `H_n`. -/
theorem normalForm_stage (n : T ⟶ 𝒩.N) : FiniteSums.IsDisjointUnion ρ
    (pullback.lift (pullback.fst (finishedMap 𝒩 hD hb f ≫ (Run L 𝒩 f).stage) n ≫
      finishedMap 𝒩 hD hb f) (pullback.snd _ n) (by rw [Category.assoc, pullback.condition]) :
        _ ⟶ pullback (Run L 𝒩 f).stage n)
    (pullback.lift (pullback.fst (surviveMap 𝒩 hD hb f ≫ (Run L 𝒩 f).stage) n ≫
      surviveMap 𝒩 hD hb f) (pullback.snd _ n) (by rw [Category.assoc, pullback.condition]) :
        _ ⟶ pullback (Run L 𝒩 f).stage n) :=
  (normalForm_isDisjointUnion 𝒩 hD hb f).of_isPullback (stage_isPullback 𝒩 _ _ n)
    (stage_isPullback 𝒩 _ _ n)

end NormalForm

/-! ## Substitution in the normal form -/

section Substitution

variable {f} {k : Z ⟶ (L (Y ⨿ Z)).obj} {r : Z ⟶ X}

/-- `H_n(k) = r*(H_n(f))`. -/
theorem survive_uniform (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    pull (𝒩.N ◁ r) (survive 𝒩 hD hb f) = survive 𝒩 hD hb k := by
  refine survive_unique 𝒩 hD hb k _ (fun T z => ?_) (fun T n z => ?_)
  · rw [holds_pull, lift_whiskerLeft]
    exact survive_zero 𝒩 hD hb f _
  · rw [holds_pull, lift_whiskerLeft, survive_succ]
    constructor
    · rintro ⟨x', hc, hx'⟩
      obtain ⟨z', hz', rfl⟩ := (continues_uniform hD h _ _).mp hc
      exact ⟨z', hz', by rwa [holds_pull, lift_whiskerLeft]⟩
    · rintro ⟨z', hz', hq⟩
      rw [holds_pull, lift_whiskerLeft] at hq
      exact ⟨z' ≫ r, (continues_uniform hD h _ _).mpr ⟨z', hz', rfl⟩, hq⟩

/-- The finite returns of `k` as finite returns of `f`. -/
def returnObjectLift (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    returnObject L 𝒩 k ⟶ returnObject L 𝒩 f :=
  mkReturn ((returnsIn_uniform hD h _ _ _).mpr (returnsIn_self L 𝒩 k))

theorem returnObjectLift_length (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    returnObjectLift 𝒩 hD h ≫ length L 𝒩 f = length L 𝒩 k := mkReturn_length _

theorem returnObjectLift_source (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    returnObjectLift 𝒩 hD h ≫ source L 𝒩 f = source L 𝒩 k ≫ r := mkReturn_source _

theorem returnObjectLift_output (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    returnObjectLift 𝒩 hD h ≫ output L 𝒩 f = output L 𝒩 k := mkReturn_output _

/-- `R_n(k)` is the pullback of `R_n(f)` along `r`, with the same lengths and outputs. -/
theorem returnObjectLift_isPullback (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    IsPullback (returnObjectLift 𝒩 hD h) (source L 𝒩 k) (source L 𝒩 f) r := by
  have := mono_source L 𝒩 f
  have := mono_source L 𝒩 k
  refine IsPullback.mk' (returnObjectLift_source 𝒩 hD h)
    (fun T a b _ h₂ => (cancel_mono (source L 𝒩 k)).mp h₂) (fun T w z hz => ?_)
  have hr := (returnsIn_self L 𝒩 f).comp w
  rw [hz] at hr
  refine ⟨mkReturn ((returnsIn_uniform hD h _ _ _).mp hr), (cancel_mono (source L 𝒩 f)).mp ?_,
    mkReturn_source _⟩
  rw [Category.assoc, returnObjectLift_source, ← Category.assoc, mkReturn_source, hz]

theorem exists_finishedLift (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    ∃ i : (finished L 𝒩 k : C) ⟶ (finished L 𝒩 f : C),
      i ≫ (finished L 𝒩 f).arrow ≫ fst _ _ = (finished L 𝒩 k).arrow ≫ fst _ _ ∧
        i ≫ (finished L 𝒩 f).arrow ≫ snd _ _ =
          ((finished L 𝒩 k).arrow ≫ snd _ _) ≫ returnObjectLift 𝒩 hD h := by
  refine exists_extent_lift ?_
  rw [factors_finished, Category.assoc, returnObjectLift_length]
  exact finished_self 𝒩 k

/-- **The normal form is natural: the finite returns.** The inclusion of `∑_{k < n} R_k` into the
running process of `k`, followed by the projection to the running process of `f`, is the inclusion
for `f`. -/
theorem finishedMap_natural (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    (finishedMap 𝒩 hD hb k ≫ Hom.arrow (runBaseChange (𝒩 := 𝒩) hD h).inv) ≫
        baseProj r (Run L 𝒩 f) =
      (exists_finishedLift 𝒩 hD h).choose ≫ finishedMap 𝒩 hD hb f := by
  obtain ⟨h₁, h₂⟩ := (exists_finishedLift 𝒩 hD h).choose_spec
  refine (run_hasExtent L 𝒩 f).ext ?_ ?_
  · rw [Category.assoc, baseProj_stage, stage_comp, finishedMap_stage, Category.assoc,
      finishedMap_stage, h₁]
  · rw [Category.assoc, baseProj_base, ← Category.assoc, base_comp, finishedMap_base,
      Category.assoc _ _ (Run L 𝒩 f).base, finishedMap_base, ← Category.assoc _ _ (source L 𝒩 f),
      h₂]
    simp only [Category.assoc, returnObjectLift_source]

theorem exists_surviveLift (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    ∃ i : (survive 𝒩 hD hb k : C) ⟶ (survive 𝒩 hD hb f : C),
      i ≫ (survive 𝒩 hD hb f).arrow ≫ fst _ _ = (survive 𝒩 hD hb k).arrow ≫ fst _ _ ∧
        i ≫ (survive 𝒩 hD hb f).arrow ≫ snd _ _ =
          ((survive 𝒩 hD hb k).arrow ≫ snd _ _) ≫ r := by
  refine exists_extent_lift ?_
  have hs := survive_self 𝒩 hD hb k
  rw [← survive_uniform 𝒩 hD hb h, holds_pull, lift_whiskerLeft] at hs
  rw [← survive_uniform 𝒩 hD hb h]
  exact hs

/-- **The normal form is natural: the unfinished trajectories.** -/
theorem surviveMap_natural (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    (surviveMap 𝒩 hD hb k ≫ Hom.arrow (runBaseChange (𝒩 := 𝒩) hD h).inv) ≫
        baseProj r (Run L 𝒩 f) =
      (exists_surviveLift 𝒩 hD hb h).choose ≫ surviveMap 𝒩 hD hb f := by
  obtain ⟨h₁, h₂⟩ := (exists_surviveLift 𝒩 hD hb h).choose_spec
  refine (run_hasExtent L 𝒩 f).ext ?_ ?_
  · rw [Category.assoc, baseProj_stage, stage_comp, surviveMap_stage, Category.assoc,
      surviveMap_stage, h₁]
  · rw [Category.assoc, baseProj_base, ← Category.assoc, base_comp, surviveMap_base,
      Category.assoc _ _ (Run L 𝒩 f).base, surviveMap_base, h₂]

end Substitution

end FiniteReturns

end EffectiveDomainTheory
