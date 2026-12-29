import EffectiveDomainTheory.PartialFunctions.Guarded.CompletedStrata

/-!
# Guarded execution, iteration and feedback agree (Theorem 34.24)

For `h : X + U → L_Σ(Y + U)` let `D_d ↪ X` and `m_a : D_a ↪ X` be the domains of the direct-exit
branch `d` and the entering branch `a` (`FiniteReturns.directDomain`, `FiniteReturns.enterDomain`),
with the entering value `v_a : D_a → U` (`FiniteReturns.enteringValue`). The **guarded entering
process** is

`GExec_U(h) = ▷_X(ΔD_d +_{ΔX} Σ_{Δm_a} (Δv_a)* Run(h ι_U))`   (`FiniteReturns.guardedExec`).

* Its completed strata are the finite paths: **the first completed stratum is the direct exit `d`,
  and the `(n + 2)`-nd is the path `c bⁿ a`** (`FiniteReturns.execFamily`, `execFamily_first`,
  `execFamily_later`). Its unfinished part consists of the runs of `h ι_U` which have not returned
  (`FiniteReturns.execUnfinished`), and the normal form of `GExec_U(h)` is the disjoint union of the
  two (`FiniteReturns.guardedExec_isNormalForm`).
* **Theorem 34.24, the first equality**: `Res(Run(f)) = f‡` (`FiniteReturns.eventualResult_run`). It
  holds by definition: both are represented by the span `X ↩ ∑_k R_k(f) → Y`.
* **Theorem 34.24, (34.12)**: `Res(GExec_U(h)) = Tr^U_+(h)` (`FiniteReturns.eventualResult_exec`).
* The equalities include the classified termination domains (`extent_iterate_eq`,
  `extent_traceMap_eq`), the returned values (`source_iterate`, `exec_traceMap`) and the
  semidecidable observations (`observes_eventualResult_run`, `transformer_eventualResult_exec`,
  `observes_eventualResult_exec`).
* For algebra morphisms the completed operations belong to `AΣ`
  (`AlgebraTrace.eventualResult_iterateHom`, `AlgebraTrace.eventualResult_traceHom`).

Parameter substitution is in `GuardedSubstitution`.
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

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-! ## The branches from `X` -/

section Branches

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- `D_d ↪ X`, the domain of the direct exit. -/
def directDomain : Subobject X := Partial.extent (branchD hD hb h)

/-- `m_a : D_a ↪ X`, the domain of the entering branch. -/
def enterDomain : Subobject X := Partial.extent (branchA hD hb h)

theorem factors_directDomain (x : T ⟶ X) : (directDomain hD hb h).Factors x ↔
    ∃ y : T ⟶ Y, x ≫ branchD hD hb h = y ≫ (L Y).defined := Partial.factors_extent _ _

theorem factors_enterDomain (x : T ⟶ X) : (enterDomain hD hb h).Factors x ↔
    ∃ u : T ⟶ U, x ≫ branchA hD hb h = u ≫ (L U).defined := Partial.factors_extent _ _

theorem exists_enteringValue : ∃ v : (enterDomain hD hb h : C) ⟶ U,
    (enterDomain hD hb h).arrow ≫ branchA hD hb h = v ≫ (L U).defined :=
  (factors_enterDomain hD hb h _).mp (Subobject.factors_self _)

/-- **The entering value** `v_a : D_a → U`. -/
def enteringValue : (enterDomain hD hb h : C) ⟶ U := (exists_enteringValue hD hb h).choose

theorem enteringValue_spec : (enterDomain hD hb h).arrow ≫ branchA hD hb h =
    enteringValue hD hb h ≫ (L U).defined := (exists_enteringValue hD hb h).choose_spec

theorem comp_enteringValue (q : T ⟶ (enterDomain hD hb h : C)) :
    (q ≫ (enterDomain hD hb h).arrow) ≫ branchA hD hb h =
      (q ≫ enteringValue hD hb h) ≫ (L U).defined := by
  rw [Category.assoc, enteringValue_spec, Category.assoc]

theorem exists_enter {x : T ⟶ X} {u : T ⟶ U} (ha : x ≫ branchA hD hb h = u ≫ (L U).defined) :
    ∃ q : T ⟶ (enterDomain hD hb h : C), q ≫ (enterDomain hD hb h).arrow = x ∧
      q ≫ enteringValue hD hb h = u := by
  have hq := (factors_enterDomain hD hb h x).mpr ⟨u, ha⟩
  refine ⟨(enterDomain hD hb h).factorThru x hq, Subobject.factorThru_arrow _ _ _,
    (cancel_mono (L U).defined).mp ?_⟩
  rw [← comp_enteringValue, Subobject.factorThru_arrow, ha]

/-- A direct exit excludes an entry. -/
theorem direct_enter_disjoint (p : T ⟶ (directDomain hD hb h : C))
    (q : T ⟶ (enterDomain hD hb h : C))
    (e : p ≫ (directDomain hD hb h).arrow = q ≫ (enterDomain hD hb h).arrow) :
    Truth.Degenerate ρ T := by
  obtain ⟨y, hy⟩ := (factors_directDomain hD hb h _).mp (Subobject.factors_comp_arrow p)
  have hq := comp_enteringValue hD hb h q
  rw [← e] at hq
  exact exit_next_disjoint hD hb _ hy hq

/-- `{(n, x) | ∃u. a(x) = η(u) ∧ R(n, u)}`. -/
theorem factors_entered {𝒩 : NumeralObject C} (R : Subobject (𝒩.N ⊗ U)) (n : T ⟶ 𝒩.N)
    (x : T ⟶ X) : (enterExtent (enteringValue hD hb h) R).Factors (lift n x) ↔
      ∃ u : T ⟶ U, x ≫ branchA hD hb h = u ≫ (L U).defined ∧ R.Factors (lift n u) := by
  rw [factors_enterExtent]
  constructor
  · rintro ⟨q, rfl, hr⟩
    exact ⟨_, comp_enteringValue hD hb h q, hr⟩
  · rintro ⟨u, ha, hr⟩
    obtain ⟨q, hq, rfl⟩ := exists_enter hD hb h ha
    exact ⟨q, hq, hr⟩

end Branches

/-! ## The guarded entering process -/

section Process

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- **The guarded entering process** `GExec_U(h) = ▷_X(ΔD_d +_{ΔX} Σ_{Δm_a} (Δv_a)* Run(h ι_U))`. -/
def guardedExec : InverseDiagram 𝒩 X :=
  later ρ (branchSum ρ (directDomain hD hb h) (enterDomain hD hb h) (enteringValue hD hb h)
    (Run L 𝒩 (coprod.inr ≫ h)))

/-- The extent of the guarded entering process. -/
def guardedExtent : Subobject (𝒩.N ⊗ X) :=
  shift ρ (branchExtent ρ (directDomain hD hb h) (enteringValue hD hb h)
    (running L 𝒩 (coprod.inr ≫ h)))

theorem guardedExec_hasExtent :
    HasExtent (guardedExec 𝒩 hD hb h) (guardedExtent 𝒩 hD hb h) :=
  HasExtent.later_shift (HasExtent.branchSum ρ (fun _ p q => direct_enter_disjoint hD hb h p q)
    (run_hasExtent L 𝒩 (coprod.inr ≫ h)))

theorem guardedExtent_zero (x : T ⟶ X) :
    (guardedExtent 𝒩 hD hb h).Factors (lift (𝒩.zeroAt T) x) := shift_zero _ x

/-- The direct exit belongs to every successor stage. -/
theorem guardedExtent_direct (n : T ⟶ 𝒩.N) {x : T ⟶ X} {y : T ⟶ Y}
    (hd : x ≫ branchD hD hb h = y ≫ (L Y).defined) :
    (guardedExtent 𝒩 hD hb h).Factors (lift (n ≫ 𝒩.succ) x) := by
  have hp := (factors_directDomain hD hb h x).mpr ⟨y, hd⟩
  refine (shift_succ _ n x).mpr ?_
  rw [← Subobject.factorThru_arrow _ _ hp]
  exact branchExtent_left ρ n _

/-- After an entry the process continues with `Run(h ι_U)`. -/
theorem guardedExtent_enter {n : T ⟶ 𝒩.N} {x : T ⟶ X} {u : T ⟶ U}
    (ha : x ≫ branchA hD hb h = u ≫ (L U).defined)
    (hr : (running L 𝒩 (coprod.inr ≫ h)).Factors (lift n u)) :
    (guardedExtent 𝒩 hD hb h).Factors (lift (n ≫ 𝒩.succ) x) :=
  (shift_succ _ n x).mpr (Truth.disj_inr _ ((factors_entered hD hb h _ n x).mpr ⟨u, ha, hr⟩))

/-- **The branches of the guarded entering process** at a successor stage: the direct exit, and the
entering branch followed by `Run(h ι_U)`. -/
theorem guardedExtent_succ_cases {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (hp : (guardedExtent 𝒩 hD hb h).Factors (lift (n ≫ 𝒩.succ) x)) {R : Subobject Δ}
    {q : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y),
      (e ≫ x) ≫ branchD hD hb h = y ≫ (L Y).defined → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ U),
      (e ≫ x) ≫ branchA hD hb h = u ≫ (L U).defined →
        (running L 𝒩 (coprod.inr ≫ h)).Factors (lift (e ≫ n) u) → R.Factors (e ≫ q)) :
    R.Factors q := by
  refine branchExtent_cases ρ ((shift_succ _ n x).mp hp) (fun S e p hp => ?_)
    (fun S e p hp hr => ?_)
  · obtain ⟨y, hy⟩ := (factors_directDomain hD hb h _).mp (Subobject.factors_comp_arrow p)
    rw [hp] at hy
    exact h₁ e y hy
  · have ha := comp_enteringValue hD hb h p
    rw [hp] at ha
    exact h₂ e _ ha hr

end Process

/-! ## The finite paths -/

section Paths

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

variable {𝒩} in
/-- The finite paths `d`, `c a`, `c b a`, … have pairwise disjoint domains. -/
theorem path_index_unique {n m : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y}
    (hn : lift n x ≫ TraceHistory.pathMap 𝒩 hD hb h = y ≫ (L Y).defined)
    (hm : lift m x ≫ TraceHistory.pathMap 𝒩 hD hb h = y' ≫ (L Y).defined) : n = m := by
  obtain ⟨l, hl, rfl⟩ := (TraceHistory.pathMap_value hD hb h n x y).mp hn
  obtain ⟨l', hl', rfl⟩ := (TraceHistory.pathMap_value hD hb h m x y').mp hm
  rw [(TraceHistory.valid_unique hl hl').1]

/-- **The completed strata of the guarded entering process**: the paths `d`, `c a`, `c b a`, …, with
their returned values. -/
def execFamily : RunningFamily ρ σ 𝒩 X Y :=
  RunningFamily.ofPartial (TraceHistory.pathMap 𝒩 hD hb h)
    (fun _ _ _ _ _ _ hn hm => path_index_unique hD hb h hn hm)

/-- An element of the `n`-th stratum over `x` with value `y` is a path from `x` to `y` with `n`
interface states. -/
theorem execFamily_iff (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    (∃ w : T ⟶ (execFamily 𝒩 hD hb h).total, w ≫ (execFamily 𝒩 hD hb h).index = n ∧
      w ≫ (execFamily 𝒩 hD hb h).domain = x ∧ w ≫ (execFamily 𝒩 hD hb h).value = y) ↔
      lift n x ≫ TraceHistory.pathMap 𝒩 hD hb h = y ≫ (L Y).defined :=
  RunningFamily.ofPartial_iff _ _ n x y

theorem path_zero (x : T ⟶ X) : lift (𝒩.zeroAt T) x ≫ TraceHistory.pathMap 𝒩 hD hb h =
    x ≫ branchD hD hb h := 𝒩.natCases_zero _ _ x

theorem path_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    lift (n ≫ 𝒩.succ) x ≫ TraceHistory.pathMap 𝒩 hD hb h = lift n x ≫ loopMap 𝒩 hD hb h :=
  𝒩.natCases_succ _ _ n x

/-- **The first completed stratum is the direct exit** `d`. -/
theorem execFamily_first (x : T ⟶ X) (y : T ⟶ Y) :
    (∃ w : T ⟶ (execFamily 𝒩 hD hb h).total,
      w ≫ (execFamily 𝒩 hD hb h).index = 𝒩.zeroAt T ∧
      w ≫ (execFamily 𝒩 hD hb h).domain = x ∧ w ≫ (execFamily 𝒩 hD hb h).value = y) ↔
      x ≫ branchD hD hb h = y ≫ (L Y).defined := by
  rw [execFamily_iff, path_zero]

/-- **The `(n + 2)`-nd completed stratum is the path `c bⁿ a`.** -/
theorem execFamily_later (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    (∃ w : T ⟶ (execFamily 𝒩 hD hb h).total,
      w ≫ (execFamily 𝒩 hD hb h).index = n ≫ 𝒩.succ ∧
      w ≫ (execFamily 𝒩 hD hb h).domain = x ∧ w ≫ (execFamily 𝒩 hD hb h).value = y) ↔
      lift n x ≫ loopMap 𝒩 hD hb h = y ≫ (L Y).defined := by
  rw [execFamily_iff, path_succ]

/-- The domains of the strata, in one family over `N`. -/
theorem execFamily_strata : (execFamily 𝒩 hD hb h).strata =
    Partial.extent (TraceHistory.pathMap 𝒩 hD hb h) := RunningFamily.ofPartial_strata _ _

/-! ### Completion before stage `n` -/

theorem execCompleted_iff (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (execFamily 𝒩 hD hb h).completedBy.Factors (lift n x) ↔ ∃ (k : T ⟶ 𝒩.N) (y : T ⟶ Y),
      𝒩.lt.Factors (lift k n) ∧
        lift k x ≫ TraceHistory.pathMap 𝒩 hD hb h = y ≫ (L Y).defined :=
  RunningFamily.completedBy_ofPartial _ _ n x

theorem execCompleted_direct (n : T ⟶ 𝒩.N) {x : T ⟶ X} {y : T ⟶ Y}
    (hd : x ≫ branchD hD hb h = y ≫ (L Y).defined) :
    (execFamily 𝒩 hD hb h).completedBy.Factors (lift (n ≫ 𝒩.succ) x) :=
  (execCompleted_iff 𝒩 hD hb h _ _).mpr
    ⟨𝒩.zeroAt T, y, 𝒩.zero_lt_succ n, (path_zero 𝒩 hD hb h x).trans hd⟩

theorem execCompleted_enter {n : T ⟶ 𝒩.N} {x : T ⟶ X} {u : T ⟶ U}
    (ha : x ≫ branchA hD hb h = u ≫ (L U).defined)
    (hf : (finishedBy 𝒩 hD hb (coprod.inr ≫ h)).Factors (lift n u)) :
    (execFamily 𝒩 hD hb h).completedBy.Factors (lift (n ≫ 𝒩.succ) x) := by
  obtain ⟨k, y, hk, hr⟩ := (factors_finishedBy 𝒩 hD hb _ _ _).mp hf
  exact (execCompleted_iff 𝒩 hD hb h _ _).mpr ⟨k ≫ 𝒩.succ, y, 𝒩.succ_lt_succ hk,
    (path_succ 𝒩 hD hb h k x).trans ((loopMap_value hD hb h k x y).mpr ⟨u, ha, hr⟩)⟩

theorem execCompleted_succ_cases {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (hc : (execFamily 𝒩 hD hb h).completedBy.Factors (lift (n ≫ 𝒩.succ) x))
    {R : Subobject Δ} {q : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y),
      (e ≫ x) ≫ branchD hD hb h = y ≫ (L Y).defined → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ U),
      (e ≫ x) ≫ branchA hD hb h = u ≫ (L U).defined →
        (finishedBy 𝒩 hD hb (coprod.inr ≫ h)).Factors (lift (e ≫ n) u) → R.Factors (e ≫ q)) :
    R.Factors q := by
  obtain ⟨k, y, hk, hy⟩ := (execCompleted_iff 𝒩 hD hb h _ _).mp hc
  have hy' : ∀ ⦃S : C⦄ (e : S ⟶ T), lift (e ≫ k) (e ≫ x) ≫ TraceHistory.pathMap 𝒩 hD hb h =
      (e ≫ y) ≫ (L Y).defined := fun S e => by
    rw [← comp_lift, Category.assoc, hy, Category.assoc]
  refine 𝒩.cases_on ρ k (fun S e he => ?_) (fun S e j hj => ?_)
  · have k₁ := hy' e
    rw [he, path_zero] at k₁
    exact h₁ e _ k₁
  · have k₁ := hy' e
    rw [hj, path_succ] at k₁
    obtain ⟨u, hu, hr⟩ := (loopMap_value hD hb h _ _ _).mp k₁
    have hk' := holds_precomp hk e
    rw [comp_lift, hj, ← Category.assoc] at hk'
    exact h₂ e u hu ((factors_finishedBy 𝒩 hD hb _ _ _).mpr
      ⟨j, _, NumeralObject.lt_of_succ_lt_succ hk', hr⟩)

/-! ### The normal form -/

/-- **The unfinished part of the guarded entering process**: everything at stage zero, and at stage
`n + 1` the points with `a(x) = η(u)` from which `h ι_U` has continued `n` times. -/
def execUnfinished : Subobject (𝒩.N ⊗ X) :=
  shift ρ (enterExtent (enteringValue hD hb h) (survive 𝒩 hD hb (coprod.inr ≫ h)))

theorem execUnfinished_zero (x : T ⟶ X) :
    (execUnfinished 𝒩 hD hb h).Factors (lift (𝒩.zeroAt T) x) := shift_zero _ x

theorem execUnfinished_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (execUnfinished 𝒩 hD hb h).Factors (lift (n ≫ 𝒩.succ) x) ↔
      ∃ u : T ⟶ U, x ≫ branchA hD hb h = u ≫ (L U).defined ∧
        (survive 𝒩 hD hb (coprod.inr ≫ h)).Factors (lift n u) :=
  (shift_succ _ n x).trans (factors_entered hD hb h _ n x)

theorem guardedExtent_eq : guardedExtent 𝒩 hD hb h =
    Truth.disj ρ (execFamily 𝒩 hD hb h).completedBy (execUnfinished 𝒩 hD hb h) := by
  refine subobject_ext fun T n x => ⟨fun hp => ?_, fun hp => ?_⟩
  · refine 𝒩.cases_on ρ n (fun S e he => ?_) (fun S e m hm => ?_)
    · rw [comp_lift, he]
      exact Truth.disj_inr _ (execUnfinished_zero 𝒩 hD hb h _)
    · have hp' := holds_precomp hp e
      rw [comp_lift, hm] at hp' ⊢
      refine guardedExtent_succ_cases 𝒩 hD hb h hp' (fun S' d y hd => ?_) (fun S' d u ha hr => ?_)
      · rw [comp_lift, ← Category.assoc d m]
        exact Truth.disj_inl _ (execCompleted_direct 𝒩 hD hb h _ hd)
      · rw [comp_lift, ← Category.assoc d m]
        refine FiniteSums.disj_cases (running_cases 𝒩 hD hb _ hr) (fun V c hc => ?_)
          (fun V c hc => ?_)
        all_goals
          have ha' : (c ≫ d ≫ e ≫ x) ≫ branchA hD hb h = (c ≫ u) ≫ (L U).defined := by
            rw [Category.assoc, ha, Category.assoc]
          rw [comp_lift] at hc ⊢
          rw [← Category.assoc c (d ≫ m)]
        · exact Truth.disj_inl _ (execCompleted_enter 𝒩 hD hb h ha' hc)
        · exact Truth.disj_inr _ ((execUnfinished_succ 𝒩 hD hb h _ _).mpr ⟨_, ha', hc⟩)
  · refine 𝒩.cases_on ρ n (fun S e he => ?_) (fun S e m hm => ?_)
    · rw [comp_lift, he]
      exact guardedExtent_zero 𝒩 hD hb h _
    · have hp' := holds_precomp hp e
      rw [comp_lift, hm] at hp' ⊢
      refine FiniteSums.disj_cases hp' (fun S' d hc => ?_) (fun S' d hc => ?_)
      · rw [comp_lift, ← Category.assoc d m] at hc ⊢
        refine execCompleted_succ_cases 𝒩 hD hb h hc (fun V c y hd => ?_) (fun V c u ha hf => ?_)
        · rw [comp_lift, ← Category.assoc c (d ≫ m)]
          exact guardedExtent_direct 𝒩 hD hb h _ hd
        · rw [comp_lift, ← Category.assoc c (d ≫ m)]
          exact guardedExtent_enter 𝒩 hD hb h ha (finishedBy_running 𝒩 hD hb _ hf)
      · rw [comp_lift, ← Category.assoc d m] at hc ⊢
        obtain ⟨u, ha, hs⟩ := (execUnfinished_succ 𝒩 hD hb h _ _).mp hc
        exact guardedExtent_enter 𝒩 hD hb h ha (survive_running 𝒩 hD hb _ hs)

/-- **The normal form of the guarded entering process.** At stage `n` it is the disjoint union of
its first `n` completed strata, the paths `d`, `c a`, …, and of its unfinished part. -/
theorem guardedExec_isNormalForm : (execFamily 𝒩 hD hb h).IsNormalForm (guardedExec 𝒩 hD hb h)
    (execUnfinished 𝒩 hD hb h) where
  extent := by
    rw [← guardedExtent_eq]
    exact guardedExec_hasExtent 𝒩 hD hb h
  disjoint T n x hc hu := by
    refine (Truth.holds_falsum ρ (𝟙 T)).mp (𝒩.cases_on ρ n (fun S e he => ?_)
      (fun S e m hm => ?_))
    · have hc' := holds_precomp hc e
      rw [comp_lift, he] at hc'
      exact ((execFamily 𝒩 hD hb h).completedBy_zero hc').factors _ _
    · have hc' := holds_precomp hc e
      have hu' := holds_precomp hu e
      rw [comp_lift, hm] at hc' hu'
      obtain ⟨u, ha, hs⟩ := (execUnfinished_succ 𝒩 hD hb h _ _).mp hu'
      have ha' : ∀ ⦃V : C⦄ (c : V ⟶ S), (c ≫ e ≫ x) ≫ branchA hD hb h =
          (c ≫ u) ≫ (L U).defined := fun V c => by rw [Category.assoc, ha, Category.assoc]
      refine execCompleted_succ_cases 𝒩 hD hb h hc' (fun V c y hd => ?_) (fun V c u' hu' hf => ?_)
      · exact (exit_next_disjoint hD hb _ hd (ha' c)).factors _ _
      · obtain rfl : u' = c ≫ u := (cancel_mono (L U).defined).mp (hu'.symm.trans (ha' c))
        have hs' := holds_precomp hs c
        rw [comp_lift] at hs'
        exact (finished_survive_disjoint 𝒩 hD hb _ hf hs').factors _ _

end Paths

/-! ## Finite completion -/

section Completion

variable (hN : Overt ρ σ 𝒩.N)

section Iteration

variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- **Theorem 34.24, the first equality**: `Res(Run(f)) = f‡`. The two partial maps are
represented by the same span `X ↩ ∑_k R_k(f) → Y`. -/
theorem eventualResult_run : (runFamily 𝒩 hD hb f).eventualResult L hN = iterate hD hb hN f := rfl

/-- The equality includes the classified termination domain `∃n. x ∈ R_n(f)`. -/
theorem extent_iterate_eq : Partial.extent (iterate hD hb hN f) =
    existsOn 𝒩.N (runFamily 𝒩 hD hb f).strata := (runFamily 𝒩 hD hb f).extent_eventualResult L hN

/-- The equality includes the returned values: `f‡` is `v_n` on `R_n(f)`. -/
theorem source_iterate : source L 𝒩 f ≫ iterate hD hb hN f = output L 𝒩 f ≫ (L Y).defined :=
  ((runFamily 𝒩 hD hb f).eventualResult_isPullback L hN).w.symm

/-- The equality includes the semidecidable observations: they are witnessed by a finite return. -/
theorem observes_eventualResult_run (x : T ⟶ X) (u : T ⟶ Transformer.Obs σ Y) :
    Transformer.Observes ρ x
      (u ≫ Transformer.transformer hD ((runFamily 𝒩 hD hb f).eventualResult L hN)) ↔
      ∃ (n : T ⟶ 𝒩.N) (y : T ⟶ Y), ReturnsIn L 𝒩 f n x y ∧ Transformer.Observes ρ y u := by
  rw [Transformer.observes_transformer, eventualResult_run]
  constructor
  · rintro ⟨y, hy, hu⟩
    obtain ⟨n, hn⟩ := (iterate_value hD hb hN f x y).mp hy
    exact ⟨n, y, hn, hu⟩
  · rintro ⟨n, y, hn, hu⟩
    exact ⟨y, (iterate_value hD hb hN f x y).mpr ⟨n, hn⟩, hu⟩

end Iteration

section Feedback

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- **Theorem 34.24, (34.12)**: `Res(GExec_U(h)) = Tr^U_+(h)`. The completion is
`d ∨ ⋁_n c ∘ bⁿ ∘ a`. -/
theorem eventualResult_exec : (execFamily 𝒩 hD hb h).eventualResult L hN = traceMap hD hb hN h :=
  PartialMapClassifier.hom_ext _ fun x y => (RunningFamily.ofPartial_value hN _ _ x y).trans
    (TraceHistory.traceMap_iff_pathMap hD hb h hN x y).symm

/-- The equality includes the classified termination domain, the union of the domains of `d` and of
the paths `c bⁿ a`. -/
theorem extent_traceMap_eq : Partial.extent (traceMap hD hb hN h) =
    existsOn 𝒩.N (execFamily 𝒩 hD hb h).strata := by
  rw [← eventualResult_exec]
  exact (execFamily 𝒩 hD hb h).extent_eventualResult L hN

/-- The equality includes the returned values: the trace is the value of the path on each
stratum. -/
theorem exec_traceMap : (execFamily 𝒩 hD hb h).domain ≫ traceMap hD hb hN h =
    (execFamily 𝒩 hD hb h).value ≫ (L Y).defined := by
  rw [← eventualResult_exec]
  exact ((execFamily 𝒩 hD hb h).eventualResult_isPullback L hN).w.symm

/-- The equality includes the semidecidable inverse-image transformer `d* ∨ ⋁_n a* (b*)ⁿ c*` of
Corollary 34.16. -/
theorem transformer_eventualResult_exec :
    Transformer.transformer hD ((execFamily 𝒩 hD hb h).eventualResult L hN) =
      Transformer.overtJoin hN (Transformer.terms 𝒩 hD hb h) := by
  rw [eventualResult_exec, Transformer.transformer_traceMap]

/-- The equality includes the semidecidable observations: they are witnessed by a finite path and an
observation of its returned value. -/
theorem observes_eventualResult_exec (x : T ⟶ X) (u : T ⟶ Transformer.Obs σ Y) :
    Transformer.Observes ρ x
      (u ≫ Transformer.transformer hD ((execFamily 𝒩 hD hb h).eventualResult L hN)) ↔
      ∃ (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y),
        TraceHistory.Valid h (x ≫ coprod.inl) l y ∧ Transformer.Observes ρ y u := by
  rw [eventualResult_exec]
  exact Transformer.observes_traceMap_iff hD hb hN h x u

end Feedback

end Completion

end FiniteReturns

/-! ## Algebra morphisms -/

namespace AlgebraTrace

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion AlgebraIteration FiniteReturns
open Partial (algebraMonad)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} (𝒩 : NumeralObject C)
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable {X Y U : (submonad ρ σ).Algebra}

/-- **For an algebra morphism `f : X → L_Σ(Y + X)` the eventual result of `Run(f)` belongs to
`AΣ`**: it is the underlying arrow of `f‡`. -/
theorem eventualResult_iterateHom (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    (runFamily 𝒩 hD hb (equationArrow hD hb f)).eventualResult L hN =
      (iterateHom hD hb hN f).f.arrow :=
  (eventualResult_run 𝒩 hD hb hN _).trans (iterateHom_arrow hD hb hN f).symm

/-- **For an algebra morphism `h : X + U → L_Σ(Y + U)` the eventual result of `GExec_U(h)` belongs
to `AΣ`**: it is the underlying arrow of the trace of `KΣ`. -/
theorem eventualResult_traceHom (h : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    (execFamily 𝒩 hD hb (carrierMap hD hb h)).eventualResult L hN = (traceHom hD hb hN h).f.arrow :=
  (eventualResult_exec 𝒩 hD hb hN _).trans (traceHom_arrow hD hb hN h).symm

end AlgebraTrace

end EffectiveDomainTheory
