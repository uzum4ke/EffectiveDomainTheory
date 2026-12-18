import EffectiveDomainTheory.InverseExtents
import EffectiveDomainTheory.FinitePaths

/-!
# Guarded running processes (Proposition 6.26)

Let `f : X → L_Σ(Y + X)`, with returning branch `c_Y : P_Y ↪ X` and continuing branch
`c_X : P_X ↪ X`, `ν : P_X → X`.

* **The step functor** `Ψ_f(E) = ΔP_Y +_{ΔX} Σ_{Δc_X} (Δν)* E` on inverse diagrams over `X`
  (`FiniteReturns.stepDiagram`, `FiniteReturns.stepFunctor`). Its elements at stage `n` are the
  pairs `(n, p)` with `p ∈ P_Y`, and the pairs of some `p ∈ P_X` with an element of `E` at stage
  `n` over `ν(p)` (`FiniteReturns.stepDiagram_cases`).
* **The running process.** The stages `G₀ = X`, `G_{n+1} = P_Y +_X (P_X ×_{ν,X} G_n)` are
  subobjects of `X`, because `c_Y` and `c_X` are disjoint monomorphisms. They are defined by
  internal recursion in the power object of `X` (`FiniteReturns.running`), with the recursion
  clauses `running_zero` and `running_succ`, which determine them (`running_unique`).
  `FiniteReturns.Run f` is the resulting inverse diagram over `X`. The module `RunningStages`
  identifies its stages and restrictions with the displayed pullbacks and coproducts.
* **The fixed point.** `Run(f) ≅ ▷_X Ψ_f(Run(f))` (`FiniteReturns.runFixed`). For every `E` with an
  isomorphism `E ≅ ▷_X Ψ_f(E)` there is a unique isomorphism `Run(f) ≅ E`, and it respects the two
  fixed-object structures (`FiniteReturns.run_unique`, `FiniteReturns.existsUnique_fixed_iso`).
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
open FinitePower (Mem mem_classify)

variable [HasFiniteCoproducts C] (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable (𝒩 : NumeralObject C) (f : X ⟶ (L (Y ⨿ X)).obj)

/-! ## One step of a predicate -/

section Step

/-- `{(γ, x) | ∃x'. f x = η(inr x') ∧ Q(γ, x')}`. -/
def continueInto (Q : Subobject (Γ ⊗ X)) : Subobject (Γ ⊗ X) :=
  existsOn X (continuesLocus L f (snd _ _ ≫ snd _ _) (fst _ _) ⊓
    pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) Q)

theorem factors_continueInto (Q : Subobject (Γ ⊗ X)) (γ : T ⟶ Γ) (x : T ⟶ X) :
    (continueInto L f Q).Factors (lift γ x) ↔
      ∃ x' : T ⟶ X, Continues L f x x' ∧ Q.Factors (lift γ x') := by
  have e₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X),
      (continuesLocus L f (snd X (Γ ⊗ X) ≫ snd _ _) (fst _ _) ⊓
        pull (lift (snd X (Γ ⊗ X) ≫ fst _ _) (fst _ _)) Q).Factors
        (lift x' (e ≫ lift γ x)) ↔
      Continues L f (e ≫ x) x' ∧ Q.Factors (lift (e ≫ γ) x') := by
    intro S e x'
    rw [holds_inf, factors_continuesLocus, holds_pull]
    simp only [comp_lift, lift_fst, lift_snd, lift_snd_assoc]
  refine (holds_existsOn _ _).trans ⟨fun h => ?_, fun ⟨x', hc, hq⟩ => Locally.here ⟨x', ?_⟩⟩
  · obtain ⟨x', hx'⟩ := exists_continues_of_locally
      (h.map fun _ e ⟨x', hx'⟩ => ⟨x', ((e₁ e x').mp hx').1⟩)
    refine ⟨x', hx', (locally_holds_iff _ _).mp (h.map fun S e ⟨x'', h''⟩ => ?_)⟩
    obtain ⟨hc, hq⟩ := (e₁ e x'').mp h''
    rw [comp_lift, ← hc.unique (hx'.comp e)]
    exact hq
  · refine (e₁ (𝟙 T) x').mpr ⟨?_, ?_⟩
    · rwa [Category.id_comp]
    · rwa [Category.id_comp]

/-- **One step**: `f` returns at `x`, or it continues to some `x'` with `Q(γ, x')`. -/
def runStep (Q : Subobject (Γ ⊗ X)) : Subobject (Γ ⊗ X) :=
  Truth.disj ρ (pull (snd Γ X) (exitDomain L f)) (continueInto L f Q)

variable {L f} {Q : Subobject (Γ ⊗ X)} {γ : T ⟶ Γ} {x : T ⟶ X}

theorem runStep_return (Q : Subobject (Γ ⊗ X)) (γ : T ⟶ Γ) {y : T ⟶ Y} (h : Returns L f x y) :
    (runStep L f Q).Factors (lift γ x) := by
  refine Truth.disj_inl _ ?_
  rw [holds_pull, lift_snd]
  exact (factors_exitDomain L f x).mpr ⟨y, h⟩

theorem runStep_continue {x' : T ⟶ X} (h : Continues L f x x') (hq : Q.Factors (lift γ x')) :
    (runStep L f Q).Factors (lift γ x) :=
  Truth.disj_inr _ ((factors_continueInto L f Q γ x).mpr ⟨x', h, hq⟩)

theorem runStep_cases (h : (runStep L f Q).Factors (lift γ x)) {R : Subobject Δ} {q : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), Returns L f (e ≫ x) y → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X), Continues L f (e ≫ x) x' →
      Q.Factors (lift (e ≫ γ) x') → R.Factors (e ≫ q)) : R.Factors q := by
  refine FiniteSums.disj_cases h (fun S e he => ?_) (fun S e he => ?_)
  · rw [holds_pull, Category.assoc, lift_snd] at he
    obtain ⟨y, hy⟩ := (factors_exitDomain L f _).mp he
    exact h₁ e y hy
  · rw [comp_lift] at he
    obtain ⟨x', hc, hq⟩ := (factors_continueInto L f Q _ _).mp he
    exact h₂ e x' hc hq

/-- One step is monotone, and natural in the parameter. -/
theorem runStep_mono {Q' : Subobject (Δ ⊗ X)} {δ : T ⟶ Δ}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X), Q.Factors (lift (e ≫ γ) x') →
      Q'.Factors (lift (e ≫ δ) x')) (hx : (runStep L f Q).Factors (lift γ x)) :
    (runStep L f Q').Factors (lift δ x) := by
  refine runStep_cases hx (fun S e y hy => ?_) (fun S e x' hc hq => ?_)
  · rw [comp_lift]
    exact runStep_return _ _ hy
  · rw [comp_lift]
    exact runStep_continue hc (h e x' hq)

end Step

/-! ## The stages of the running process -/

section Stages

/-- The recursion step `A ↦ P_Y + P_X ×_X A` on subobjects of `X`. -/
def runningStep : Subobject (X ⊗ Power (Ω := Ω) X) :=
  pull (lift (snd _ _) (fst _ _)) (runStep L f
    (pull (lift (snd _ _) (fst _ _)) (Family.universal ρ X)))

/-- The sequence `n ↦ G_n` in `P(X)`, with `G₀ = X`. -/
def runningStages : 𝒩.N ⊗ 𝟙_ C ⟶ Power (Ω := Ω) X :=
  𝒩.iter (classify ρ (⊤ : Subobject (X ⊗ 𝟙_ C))) (classify ρ (runningStep L f))

/-- **The stages** `G ⊆ N × X` of the running process, by recursion on subobjects of `X`. -/
def running : Subobject (𝒩.N ⊗ X) :=
  pull (lift (snd _ _) (lift (fst _ _) (toUnit _) ≫ runningStages L 𝒩 f)) (Family.universal ρ X)

variable {L 𝒩 f}

theorem running_iff_mem (n : T ⟶ 𝒩.N) (x : T ⟶ X) : (running L 𝒩 f).Factors (lift n x) ↔
    Mem ρ x (lift n (toUnit T) ≫ runningStages L 𝒩 f) := by
  refine (holds_pull ..).trans ?_
  rw [comp_lift, lift_snd, ← Category.assoc, comp_lift, lift_fst, comp_toUnit]

/-- `G₀ = X`. -/
theorem running_zero (x : T ⟶ X) : (running L 𝒩 f).Factors (lift (𝒩.zeroAt T) x) := by
  rw [running_iff_mem, runningStages, 𝒩.iter_zero, mem_classify]
  exact Subobject.top_factors _

/-- `G_{n+1}(x)`: either `f` returns at `x`, or it continues to some `x'` with `G_n(x')`. -/
theorem running_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (running L 𝒩 f).Factors (lift (n ≫ 𝒩.succ) x) ↔
      (runStep L f (running L 𝒩 f)).Factors (lift n x) := by
  have key : (running L 𝒩 f).Factors (lift (n ≫ 𝒩.succ) x) ↔
      (runStep L f (pull (lift (snd _ _) (fst _ _)) (Family.universal ρ X))).Factors
        (lift (lift n (toUnit T) ≫ runningStages L 𝒩 f) x) := by
    rw [running_iff_mem, runningStages, 𝒩.iter_succ, ← Category.assoc, mem_classify]
    refine (holds_pull ..).trans ?_
    rw [comp_lift, lift_fst, lift_snd]
  have hA : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X),
      (pull (lift (snd _ _) (fst _ _)) (Family.universal ρ X)).Factors
        (lift (e ≫ lift n (toUnit T) ≫ runningStages L 𝒩 f) x') ↔
      (running L 𝒩 f).Factors (lift (e ≫ n) x') := by
    intro S e x'
    rw [running_iff_mem, holds_pull, comp_lift, lift_fst, lift_snd, ← Category.assoc, comp_lift,
      comp_toUnit]
  exact key.trans ⟨runStep_mono fun S e x' h => (hA e x').mp h,
    runStep_mono fun S e x' h => (hA e x').mpr h⟩

/-- `P_Y ⊆ G_{n+1}`. -/
theorem running_return (n : T ⟶ 𝒩.N) {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) :
    (running L 𝒩 f).Factors (lift (n ≫ 𝒩.succ) x) :=
  (running_succ n x).mpr (runStep_return _ _ h)

/-- `P_X ×_X G_n ⊆ G_{n+1}`. -/
theorem running_continue {n : T ⟶ 𝒩.N} {x x' : T ⟶ X} (h : Continues L f x x')
    (hg : (running L 𝒩 f).Factors (lift n x')) :
    (running L 𝒩 f).Factors (lift (n ≫ 𝒩.succ) x) :=
  (running_succ n x).mpr (runStep_continue h hg)

/-- Two predicates with the recursion clauses of `G` in one direction each are comparable. -/
theorem le_of_run_clauses {P Q : Subobject (𝒩.N ⊗ X)}
    (h0 : ∀ ⦃T : C⦄ (x : T ⟶ X), Q.Factors (lift (𝒩.zeroAt T) x))
    (hP : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X), P.Factors (lift (n ≫ 𝒩.succ) x) →
      (runStep L f P).Factors (lift n x))
    (hQ : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X), (runStep L f Q).Factors (lift n x) →
      Q.Factors (lift (n ≫ 𝒩.succ) x)) (n : T ⟶ 𝒩.N) (x : T ⟶ X)
    (h : P.Factors (lift n x)) : Q.Factors (lift n x) :=
  𝒩.induction_forall ρ P Q (fun _ x _ => h0 x)
    (fun _ n ih x hx => hQ n x (runStep_mono (fun _ e x' hx' => ih e x' hx') (hP n x hx))) n x h

variable (L 𝒩 f) in
/-- **The recursion clauses determine the stages.** -/
theorem running_unique (R : Subobject (𝒩.N ⊗ X))
    (h0 : ∀ ⦃T : C⦄ (x : T ⟶ X), R.Factors (lift (𝒩.zeroAt T) x))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X), R.Factors (lift (n ≫ 𝒩.succ) x) ↔
      (runStep L f R).Factors (lift n x)) : R = running L 𝒩 f :=
  subobject_ext fun _ n x =>
    ⟨le_of_run_clauses (fun _ x => running_zero x) (fun _ n x => (hs n x).mp)
      (fun _ n x => (running_succ n x).mpr) n x,
    le_of_run_clauses h0 (fun _ n x => (running_succ n x).mp) (fun _ n x => (hs n x).mpr) n x⟩

/-- The stages decrease: `G_n ⊆ G_m` for `m ≤ n`. -/
theorem running_closed {n m : T ⟶ 𝒩.N} {x : T ⟶ X} (h : (running L 𝒩 f).Factors (lift n x))
    (hm : 𝒩.le.Factors (lift m n)) : (running L 𝒩 f).Factors (lift m x) := by
  let P : Subobject (𝒩.N ⊗ (𝒩.N ⊗ X)) :=
    pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (running L 𝒩 f) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) 𝒩.le
  have hP : ∀ {S : C} (n m : S ⟶ 𝒩.N) (x : S ⟶ X), P.Factors (lift n (lift m x)) ↔
      (running L 𝒩 f).Factors (lift n x) ∧ 𝒩.le.Factors (lift m n) := by
    intro S n m x
    simp only [P, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  have eta : ∀ {S : C} (γ : S ⟶ 𝒩.N ⊗ X), γ = lift (γ ≫ fst _ _) (γ ≫ snd _ _) :=
    fun γ => by rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have key := 𝒩.induction_forall ρ P (pull (snd _ _) (running L 𝒩 f)) (fun S γ hγ => ?_)
    (fun S n ih γ hγ => ?_) n (lift m x) ((hP _ _ _).mpr ⟨h, hm⟩)
  · rwa [holds_pull, lift_snd] at key
  · rw [holds_pull, lift_snd]
    rw [eta γ] at hγ ⊢
    obtain ⟨-, hle⟩ := (hP _ _ _).mp hγ
    rw [𝒩.eq_zero_of_le_zero ρ hle]
    exact running_zero _
  · rw [holds_pull, lift_snd]
    rw [eta γ] at hγ ⊢
    obtain ⟨hg, hle⟩ := (hP _ _ _).mp hγ
    refine 𝒩.cases_on ρ (γ ≫ fst _ _) (fun S' e he => ?_) (fun S' e k hk => ?_)
    · rw [comp_lift, he]
      exact running_zero _
    · rw [comp_lift, hk]
      have hle' := 𝒩.le_precomp hle e
      rw [hk, ← Category.assoc, 𝒩.succ_le_succ_iff] at hle'
      have hg' := holds_precomp ((running_succ _ _).mp hg) e
      rw [comp_lift] at hg'
      refine (running_succ _ _).mpr (runStep_cases hg' (fun S'' d y hy => ?_)
        (fun S'' d x' hc hq => ?_))
      · rw [comp_lift]
        exact runStep_return _ _ hy
      · rw [comp_lift]
        refine runStep_continue hc ?_
        rw [← Category.assoc] at hq
        have i := ih (d ≫ e) (lift (d ≫ k) x') ((hP _ _ _).mpr ⟨hq, ?_⟩)
        · rwa [holds_pull, lift_snd] at i
        · rw [Category.assoc]
          exact 𝒩.le_precomp hle' d

variable (L 𝒩 f) in
/-- **The running process** `Run(f)`, an inverse diagram over `X`. -/
def Run : InverseDiagram 𝒩 X := ofExtent (running L 𝒩 f) fun _ _ _ _ => running_closed

variable (L 𝒩 f) in
/-- The elements of `Run(f)` at stage `n` over `x` are the proofs of `G_n(x)`. -/
theorem run_hasExtent : HasExtent (Run L 𝒩 f) (running L 𝒩 f) := ofExtent_hasExtent _

end Stages

/-! ## The step functor -/

section StepFunctor

/-- **The step functor** on objects, `Ψ_f(E) = ΔP_Y +_{ΔX} Σ_{Δc_X} (Δν)* E`. -/
def stepDiagram (E : InverseDiagram 𝒩 X) : InverseDiagram 𝒩 X :=
  InverseDiagram.sum ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))

/-- `Ψ_f` on morphisms. -/
def stepDiagramMap {E F : InverseDiagram 𝒩 X} (φ : E ⟶ F) :
    stepDiagram L 𝒩 f E ⟶ stepDiagram L 𝒩 f F :=
  sumMap ρ (𝟙 _) ((baseChangeFunctor 𝒩 (nextState L f) ⋙
    dependentSumFunctor 𝒩 (stepDomain L f).arrow).map φ)

/-- **`Ψ_f` is a functor** on inverse diagrams over `X`. -/
def stepFunctor : InverseDiagram 𝒩 X ⥤ InverseDiagram 𝒩 X where
  obj := stepDiagram L 𝒩 f
  map := stepDiagramMap L 𝒩 f
  map_id E := by
    refine sum_hom_ext ρ ?_ ?_
    · rw [stepDiagramMap, sumMap, sumInl_desc, Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [stepDiagramMap, sumMap, sumInr_desc]
      have h := (baseChangeFunctor 𝒩 (nextState L f) ⋙
        dependentSumFunctor 𝒩 (stepDomain L f).arrow).map_id E
      exact (congrArg (fun t => t ≫ sumInr ρ (constant 𝒩 (exitDomain L f).arrow)
        (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))) h).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp φ ψ := by
    refine sum_hom_ext ρ ?_ ?_
    · rw [stepDiagramMap, stepDiagramMap, stepDiagramMap, sumMap, sumMap, sumMap, sumInl_desc,
        sumInl_desc_assoc, Category.id_comp, Category.id_comp, sumInl_desc]
    · rw [stepDiagramMap, stepDiagramMap, stepDiagramMap, sumMap, sumMap, sumMap, sumInr_desc,
        sumInr_desc_assoc, Category.assoc, sumInr_desc, Functor.map_comp, Category.assoc]

variable {L 𝒩 f} {E : InverseDiagram 𝒩 X}

/-- The element `(n, p)` of the return summand, for `p ∈ P_Y`. -/
def stepReturn (E : InverseDiagram 𝒩 X) (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) :
    T ⟶ (stepDiagram L 𝒩 f E).total :=
  (lift n p : T ⟶ 𝒩.N ⊗ (exitDomain L f : C)) ≫ (sumInl ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))).arrow

/-- The element `(p, v)` of the continuation summand, for `p ∈ P_X` and an element `v` of `E` over
`ν(p)`. -/
def stepContinue (p : T ⟶ (stepDomain L f : C)) (v : T ⟶ E.total)
    (h : v ≫ E.base = p ≫ nextState L f) : T ⟶ (stepDiagram L 𝒩 f E).total :=
  (baseLift (nextState L f) v p h : T ⟶ (baseChange (nextState L f) E).total) ≫
    (sumInr ρ (constant 𝒩 (exitDomain L f).arrow)
      (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))).arrow

theorem stepReturn_stage (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) :
    stepReturn E n p ≫ (stepDiagram L 𝒩 f E).stage = n :=
  (stage_comp (sumInl ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))) _).trans (lift_fst _ _)

theorem stepReturn_base (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) :
    stepReturn E n p ≫ (stepDiagram L 𝒩 f E).base = p ≫ (exitDomain L f).arrow :=
  (base_comp (sumInl ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))) _).trans
      (lift_snd_assoc _ _ _)

theorem stepContinue_stage (p : T ⟶ (stepDomain L f : C)) (v : T ⟶ E.total) (h) :
    stepContinue (𝒩 := 𝒩) p v h ≫ (stepDiagram L 𝒩 f E).stage = v ≫ E.stage :=
  (stage_comp (sumInr ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))) _).trans
      (baseLift_stage _ _ _ h)

theorem stepContinue_base (p : T ⟶ (stepDomain L f : C)) (v : T ⟶ E.total) (h) :
    stepContinue (𝒩 := 𝒩) p v h ≫ (stepDiagram L 𝒩 f E).base = p ≫ (stepDomain L f).arrow :=
  (base_comp (sumInr ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))) _).trans
      (baseLift_base_assoc _ _ _ h _)

/-- **Case analysis on an element of `Ψ_f(E)`**: it returns or it continues. -/
theorem stepDiagram_cases (w : T ⟶ (stepDiagram L 𝒩 f E).total) {R : Subobject Γ} {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N) (p : S ⟶ (exitDomain L f : C)),
      e ≫ w = stepReturn E n p → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ (stepDomain L f : C)) (v : S ⟶ E.total)
      (h : v ≫ E.base = p ≫ nextState L f), e ≫ w = stepContinue p v h → R.Factors (e ≫ q)) :
    R.Factors q := by
  refine (sum_isDisjointUnion ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))).cases w
      (fun S e a ha => ?_) (fun S e b hb => ?_)
  · obtain ⟨n, p, rfl⟩ : ∃ (n : S ⟶ 𝒩.N) (p : S ⟶ (exitDomain L f : C)), a = lift n p :=
      ⟨(a : S ⟶ 𝒩.N ⊗ _) ≫ fst _ _, (a : S ⟶ 𝒩.N ⊗ _) ≫ snd _ _, by
        rw [← comp_lift, lift_fst_snd]
        exact (Category.comp_id _).symm⟩
    exact h₁ e n p ha
  · obtain ⟨p, v, h, rfl⟩ : ∃ (p : S ⟶ (stepDomain L f : C)) (v : S ⟶ E.total)
        (h : v ≫ E.base = p ≫ nextState L f), b = baseLift (nextState L f) v p h := by
      let b' : S ⟶ (baseChange (nextState L f) E).total := b
      refine ⟨b' ≫ (baseChange (nextState L f) E).base, b' ≫ baseProj (nextState L f) E, ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, baseProj_base]
      · refine baseChange_hom_ext (nextState L f) ?_ ?_
        · rw [baseLift_proj]
        · rw [baseLift_base]
    exact h₂ e p v h hb

/-- The two summands of `Ψ_f(E)` have no common base point. -/
theorem step_degenerate {p : T ⟶ (exitDomain L f : C)} {q : T ⟶ (stepDomain L f : C)}
    (h : p ≫ (exitDomain L f).arrow = q ≫ (stepDomain L f).arrow) : Truth.Degenerate ρ T := by
  have h₁ := (exitValue_returns L f).comp p
  rw [h] at h₁
  exact h₁.disjoint ((nextState_continues L f).comp q)

theorem stepContinue_congr {p p' : T ⟶ (stepDomain L f : C)} {v v' : T ⟶ E.total}
    {h : v ≫ E.base = p ≫ nextState L f} {h' : v' ≫ E.base = p' ≫ nextState L f} (hp : p = p')
    (hv : v = v') : stepContinue (𝒩 := 𝒩) p v h = stepContinue p' v' h' := by
  subst hp hv
  rfl

/-- An element of the continuation summand determines its two components. -/
theorem stepContinue_inj {p p' : T ⟶ (stepDomain L f : C)} {v v' : T ⟶ E.total}
    {h : v ≫ E.base = p ≫ nextState L f} {h' : v' ≫ E.base = p' ≫ nextState L f}
    (e : stepContinue (𝒩 := 𝒩) p v h = stepContinue p' v' h') : p = p' ∧ v = v' := by
  have := (sum_isDisjointUnion ρ (constant 𝒩 (exitDomain L f).arrow)
    (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))).mono_right
  have k : baseLift (nextState L f) v p h = baseLift (nextState L f) v' p' h' :=
    (cancel_mono (sumInr ρ (constant 𝒩 (exitDomain L f).arrow)
      (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))).arrow).mp e
  constructor
  · rw [← baseLift_base (nextState L f) v p h, k, baseLift_base]
  · rw [← baseLift_proj (nextState L f) v p h, k, baseLift_proj]

theorem comp_stepReturn (e : S ⟶ T) (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) :
    e ≫ stepReturn E n p = stepReturn E (e ≫ n) (e ≫ p) := by
  rw [stepReturn, stepReturn, ← Category.assoc, comp_lift]

theorem comp_stepContinue (e : S ⟶ T) (p : T ⟶ (stepDomain L f : C)) (v : T ⟶ E.total) (h) :
    e ≫ stepContinue (𝒩 := 𝒩) p v h =
      stepContinue (e ≫ p) (e ≫ v) (by rw [Category.assoc, h, Category.assoc]) := by
  rw [stepContinue, stepContinue, ← Category.assoc]
  refine congrArg (fun t => t ≫ _) (baseChange_hom_ext (nextState L f) ?_ ?_)
  · rw [Category.assoc, baseLift_proj, baseLift_proj]
  · rw [Category.assoc, baseLift_base, baseLift_base]

/-- Two elements of `Ψ_f(E)` at the same stage over the same base point agree, if their values in
`E` agree wherever both continue. -/
theorem stepDiagram_ext_of {w w' : T ⟶ (stepDiagram L 𝒩 f E).total}
    (h₁ : w ≫ (stepDiagram L 𝒩 f E).stage = w' ≫ (stepDiagram L 𝒩 f E).stage)
    (h₂ : w ≫ (stepDiagram L 𝒩 f E).base = w' ≫ (stepDiagram L 𝒩 f E).base)
    (hE : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ (stepDomain L f : C)) (v v' : S ⟶ E.total)
      (hv : v ≫ E.base = p ≫ nextState L f) (hv' : v' ≫ E.base = p ≫ nextState L f),
        e ≫ w = stepContinue p v hv → e ≫ w' = stepContinue p v' hv' → v = v') : w = w' := by
  have key : (equalizerSubobject w w').Factors (𝟙 T) := by
    refine stepDiagram_cases w (fun S e n₁ p hp => ?_) (fun S e p v hv hp => ?_)
    · refine stepDiagram_cases (e ≫ w') (fun S' d n₂ p' hp' => ?_) (fun S' d p' v' hv' hp' => ?_)
      · have hw : d ≫ e ≫ w = stepReturn E (d ≫ n₁) (d ≫ p) := by rw [hp, comp_stepReturn]
        have s₁ : d ≫ n₁ = n₂ := by
          rw [← stepReturn_stage (E := E) (d ≫ n₁) (d ≫ p), ← hw,
            ← stepReturn_stage (E := E) n₂ p', ← hp']
          simp only [Category.assoc, h₁]
        have s₂ : d ≫ p = p' := by
          rw [← cancel_mono (exitDomain L f).arrow, ← stepReturn_base (E := E) (d ≫ n₁) (d ≫ p),
            ← hw, ← stepReturn_base (E := E) n₂ p', ← hp']
          simp only [Category.assoc, h₂]
        rw [equalizerSubobject_factors_iff]
        simp only [Category.assoc, Category.comp_id]
        rw [hw, hp', s₁, s₂]
      · refine (step_degenerate (L := L) (f := f) (p := d ≫ p) (q := p') ?_).factors _ _
        have hw : d ≫ e ≫ w = stepReturn E (d ≫ n₁) (d ≫ p) := by rw [hp, comp_stepReturn]
        rw [← stepReturn_base (E := E) (d ≫ n₁) (d ≫ p), ← hw, ← stepContinue_base p' v' hv', ← hp']
        simp only [Category.assoc, h₂]
    · refine stepDiagram_cases (e ≫ w') (fun S' d n₂ p' hp' => ?_) (fun S' d p' v' hv' hp' => ?_)
      · refine (step_degenerate (L := L) (f := f) (p := p') (q := d ≫ p) ?_).factors _ _
        rw [← stepReturn_base (E := E) n₂ p', ← hp', Category.assoc d p, ← stepContinue_base p v hv,
          ← hp]
        simp only [Category.assoc, h₂]
      · have s₂ : d ≫ p = p' := by
          rw [← cancel_mono (stepDomain L f).arrow, ← stepContinue_base p' v' hv', ← hp',
            Category.assoc d p, ← stepContinue_base p v hv, ← hp]
          simp only [Category.assoc, h₂]
        subst s₂
        have hw : d ≫ e ≫ w = stepContinue (d ≫ p) (d ≫ v)
            (by rw [Category.assoc, hv, Category.assoc]) := by rw [hp, comp_stepContinue]
        have s₁ : d ≫ v = v' := hE (d ≫ e) (d ≫ p) _ _ _ hv' (by rw [Category.assoc, hw])
          (by rw [Category.assoc, hp'])
        rw [equalizerSubobject_factors_iff]
        simp only [Category.assoc, Category.comp_id]
        rw [hw, hp']
        exact stepContinue_congr rfl s₁
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

/-- Elements of `Ψ_f(E)` at stage `n` over the same base point agree when those of `E` do. -/
theorem stepDiagram_ext {n : T ⟶ 𝒩.N}
    (hE : ∀ ⦃S : C⦄ (e : S ⟶ T) (a b : S ⟶ E.total), a ≫ E.stage = e ≫ n → b ≫ E.stage = e ≫ n →
      a ≫ E.base = b ≫ E.base → a = b) {w w' : T ⟶ (stepDiagram L 𝒩 f E).total}
    (h₁ : w ≫ (stepDiagram L 𝒩 f E).stage = n) (h₂ : w' ≫ (stepDiagram L 𝒩 f E).stage = n)
    (h₃ : w ≫ (stepDiagram L 𝒩 f E).base = w' ≫ (stepDiagram L 𝒩 f E).base) : w = w' :=
  stepDiagram_ext_of (h₁.trans h₂.symm) h₃ fun S e p v v' hv hv' hw hw' => by
    refine hE e v v' ?_ ?_ (hv.trans hv'.symm)
    · rw [← stepContinue_stage p v hv, ← hw, Category.assoc, h₁]
    · rw [← stepContinue_stage p v' hv', ← hw', Category.assoc, h₂]

/-- **The extent of `Ψ_f(E)`** is one step of the extent of `E`. -/
theorem stepDiagram_hasExtent {P : Subobject (𝒩.N ⊗ X)} (hE : HasExtent E P) :
    HasExtent (stepDiagram L 𝒩 f E) (runStep L f P) := by
  have hext : ∀ ⦃T : C⦄ {a b : T ⟶ (stepDiagram L 𝒩 f E).total},
      a ≫ (stepDiagram L 𝒩 f E).stage = b ≫ (stepDiagram L 𝒩 f E).stage →
        a ≫ (stepDiagram L 𝒩 f E).base = b ≫ (stepDiagram L 𝒩 f E).base → a = b :=
    fun T a b h₁ h₂ => stepDiagram_ext
      (fun S e a b l₁ l₂ => hE.ext (l₁.trans l₂.symm)) h₁ rfl h₂
  obtain ⟨R, hR⟩ := exists_extent hext
  have e : runStep L f P = R := subobject_ext fun T n x => by
    constructor
    · intro h
      refine runStep_cases h (fun S e y hy => ?_) (fun S e x' hc hq => ?_)
      · have hd := (factors_exitDomain L f _).mpr ⟨y, hy⟩
        rw [comp_lift]
        refine (hR.factors_iff _ _).mpr ⟨stepReturn E (e ≫ n) ((exitDomain L f).factorThru _ hd),
          stepReturn_stage _ _, ?_⟩
        rw [stepReturn_base, Subobject.factorThru_arrow]
      · have hd := (factors_stepDomain L f _).mpr ⟨x', hc⟩
        obtain ⟨v, hv₁, hv₂⟩ := (hE.factors_iff _ _).mp hq
        have hn : (stepDomain L f).factorThru _ hd ≫ nextState L f = x' := by
          rw [comp_nextState, Subobject.factorThru_arrow]
          exact hc
        rw [comp_lift]
        refine (hR.factors_iff _ _).mpr
          ⟨stepContinue ((stepDomain L f).factorThru _ hd) v (hv₂.trans hn.symm), ?_, ?_⟩
        · rw [stepContinue_stage, hv₁]
        · rw [stepContinue_base, Subobject.factorThru_arrow]
    · intro h
      obtain ⟨w, hw₁, hw₂⟩ := (hR.factors_iff _ _).mp h
      refine stepDiagram_cases w (fun S e n₁ p hp => ?_) (fun S e p v hv hp => ?_)
      · have hx : e ≫ x = p ≫ (exitDomain L f).arrow := by
          rw [← stepReturn_base (E := E) n₁ p, ← hp, Category.assoc, hw₂]
        rw [comp_lift, hx]
        exact runStep_return _ _ ((exitValue_returns L f).comp p)
      · have hx : e ≫ x = p ≫ (stepDomain L f).arrow := by
          rw [← stepContinue_base p v hv, ← hp, Category.assoc, hw₂]
        have hn : e ≫ n = v ≫ E.stage := by
          rw [← stepContinue_stage p v hv, ← hp, Category.assoc, hw₁]
        rw [comp_lift, hx, hn]
        refine runStep_continue ((nextState_continues L f).comp p) ?_
        rw [← hv]
        exact hE.factors v
  rw [e]
  exact hR

end StepFunctor

/-! ## Proposition 6.26: the fixed point -/

section Fixed

/-- `▷_X Ψ_f(Run f)` has the same extent as `Run f`. -/
theorem later_run_hasExtent : HasExtent (later ρ (stepDiagram L 𝒩 f (Run L 𝒩 f)))
    (running L 𝒩 f) :=
  HasExtent.later ρ (stepDiagram_hasExtent (run_hasExtent L 𝒩 f)) (fun _ x => running_zero x)
    fun _ n x => running_succ n x

/-- **Proposition 6.26: `Run(f) ≅ ▷_X Ψ_f(Run(f))`.** -/
def runFixed : Run L 𝒩 f ≅ later ρ (stepDiagram L 𝒩 f (Run L 𝒩 f)) :=
  (run_hasExtent L 𝒩 f).iso (later_run_hasExtent L 𝒩 f)

variable {L 𝒩 f} {E : InverseDiagram 𝒩 X}

/-- In a fixed object the elements are determined by their stage and base point, by induction on the
stage. -/
theorem fixed_ext (e : E ≅ later ρ (stepDiagram L 𝒩 f E)) ⦃T : C⦄ {a b : T ⟶ E.total}
    (h₁ : a ≫ E.stage = b ≫ E.stage) (h₂ : a ≫ E.base = b ≫ E.base) : a = b := by
  have hinj : ∀ ⦃T : C⦄ (a b : T ⟶ E.total),
      a ≫ Hom.arrow e.hom = b ≫ Hom.arrow e.hom → a = b := fun T a b h => by
    rw [← hom_inv_apply e a, h, hom_inv_apply]
  refine ext_of_induction ρ E (fun T a b k₁ k₂ k₃ => hinj a b ?_)
    (fun T n ih a b k₁ k₂ k₃ => hinj a b ?_) h₁ h₂
  · refine later_ext_zero ρ ?_ ?_ ?_
    · rw [stage_comp, k₁]
    · rw [stage_comp, k₂]
    · rw [base_comp, base_comp, k₃]
  · refine later_ext_succ ρ (n := n) (fun a b l₁ l₂ l₃ => stepDiagram_ext ih l₁ l₂ l₃) ?_ ?_ ?_
    · rw [stage_comp, k₁]
    · rw [stage_comp, k₂]
    · rw [base_comp, base_comp, k₃]

/-- **Every fixed object of `▷_X Ψ_f` has the stages `G_n`.** -/
theorem fixed_hasExtent (e : E ≅ later ρ (stepDiagram L 𝒩 f E)) :
    HasExtent E (running L 𝒩 f) := by
  obtain ⟨P, hP⟩ := exists_extent (fixed_ext e)
  have hl := hP.of_iso e
  have hs := stepDiagram_hasExtent (L := L) (f := f) hP
  have k : P = running L 𝒩 f := running_unique L 𝒩 f P
    (fun T x => (hl.factors_iff _ _).mpr
      ⟨x ≫ laterZero ρ _, laterZero_stage ρ _, laterZero_base ρ _⟩)
    fun T n x => (hl.factors_iff _ _).trans
      ((exists_later_succ_iff ρ n x).trans (hs.factors_iff n x).symm)
  rwa [← k]

/-- **Proposition 6.26: uniqueness.** For every `E` with `E ≅ ▷_X Ψ_f(E)` there is exactly one
isomorphism `Run(f) ≅ E`, and it respects the fixed-object structures. -/
theorem run_unique (e : E ≅ later ρ (stepDiagram L 𝒩 f E)) : ∃ φ : Run L 𝒩 f ≅ E,
    φ.hom ≫ e.hom = (runFixed L 𝒩 f).hom ≫ laterMap ρ (stepDiagramMap L 𝒩 f φ.hom) ∧
      ∀ ψ : Run L 𝒩 f ≅ E, ψ = φ :=
  ⟨(run_hasExtent L 𝒩 f).iso (fixed_hasExtent e),
    ((fixed_hasExtent e).of_iso e).hom_unique _ _,
    fun _ => Iso.ext ((fixed_hasExtent e).hom_unique _ _)⟩

/-- Uniqueness among the isomorphisms which respect the fixed-object structure. -/
theorem existsUnique_fixed_iso (e : E ≅ later ρ (stepDiagram L 𝒩 f E)) :
    ∃! φ : Run L 𝒩 f ≅ E,
      φ.hom ≫ e.hom = (runFixed L 𝒩 f).hom ≫ laterMap ρ (stepDiagramMap L 𝒩 f φ.hom) := by
  obtain ⟨φ, hφ, hu⟩ := run_unique e
  exact ⟨φ, hφ, fun ψ _ => hu ψ⟩

end Fixed

end FiniteReturns

end EffectiveDomainTheory
