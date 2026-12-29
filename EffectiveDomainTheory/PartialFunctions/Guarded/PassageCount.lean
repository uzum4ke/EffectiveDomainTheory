import EffectiveDomainTheory.PartialFunctions.Guarded.MarkedExecution
import EffectiveDomainTheory.PartialFunctions.Guarded.RunningExamples
import EffectiveDomainTheory.PartialFunctions.Recursion.HistoryEquations

/-!
# Counting passages, and the marked loop and countdown (§34.7, Example 34.25)

* **`FiniteReturns.passages`**: the map `ℓ_h : dom Tr_U(h) → N`. It is `0` on the direct exit and
  `n + 1` on the path `c bⁿ a` (`FiniteReturns.passages_direct`, `FiniteReturns.passages_path`),
  the number of continuations of the trace history (`FiniteReturns.passages_history`).
* **`FiniteReturns.countedTrace`** keeps the count. Tracing the symmetry of `U + U` returns the
  input after one crossing (`FiniteReturns.countedTrace_swap`), and the identity returns it directly
  (`FiniteReturns.countedTrace_direct`). So yanking fails for the counted trace, unless `U` is
  degenerate (`FiniteReturns.countedTrace_yanking`), while forgetting the count gives equal partial
  maps (`FiniteReturns.countedTrace_forget`, `TraceHistory.traceMap_swap`).

**Example 34.25.**

* `FiniteReturns.running_total`: for a total step `G_n = X` for every `n`.
* `FiniteReturns.immediate`: the step `η ι_Y` returns immediately, so `R_0` is everything
  (`FiniteReturns.immediate_returnsIn_iff`) and the eventual result is total
  (`FiniteReturns.immediate_eventualResult`).
* `FiniteReturns.loop_observation`, `FiniteReturns.immediate_observation`: from the stage one on the
  observations are `*` for the loop and `(0, *)` for the immediate return, although both underlying
  diagrams are `ΔX` (`FiniteReturns.loopRun`, `FiniteReturns.immediateRun`).
* `FiniteReturns.countdown_observation`: the observation of the countdown at the state `k` is
  pending through the stage `k` and `(k, 0)` thereafter.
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
variable [HasFiniteCoproducts C] {S T U X Y Z : C}

namespace FiniteReturns

open InverseDiagram

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-! ## Counting passages -/

section Passages

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

variable (𝒩) in
/-- The trace with its count: `x ↦ (ℓ_h(x), Tr_U(h)(x))`, read off the strata of `GExec_U(h)`. -/
def countedTrace : X ⟶ (L (𝒩.N ⊗ Y)).obj :=
  haveI := (execFamily 𝒩 hD hb h).mono_domain
  (L (𝒩.N ⊗ Y)).name (execFamily 𝒩 hD hb h).domain
    (lift (execFamily 𝒩 hD hb h).index (execFamily 𝒩 hD hb h).value)
      ((execFamily 𝒩 hD hb h).domain_admissible hN)

/-- `x` returns `y` with the count `n` exactly when the `n`-th of the paths `d, c a, c b a, …` leads
from `x` to `y`. -/
theorem countedTrace_value (x : T ⟶ X) (n : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    x ≫ countedTrace 𝒩 hD hb hN h = lift n y ≫ (L (𝒩.N ⊗ Y)).defined ↔
      lift n x ≫ TraceHistory.pathMap 𝒩 hD hb h = y ≫ (L Y).defined := by
  have := (execFamily 𝒩 hD hb h).mono_domain
  rw [← execFamily_iff]
  refine ((L (𝒩.N ⊗ Y)).value_iff ((L (𝒩.N ⊗ Y)).name_pullback _ _
    ((execFamily 𝒩 hD hb h).domain_admissible hN)) x (lift n y)).trans ?_
  constructor
  · rintro ⟨w, hx, hw⟩
    rw [comp_lift] at hw
    refine ⟨w, ?_, hx, ?_⟩
    · simpa only [lift_fst] using congrArg (· ≫ fst _ _) hw
    · simpa only [lift_snd] using congrArg (· ≫ snd _ _) hw
  · rintro ⟨w, rfl, hx, rfl⟩
    exact ⟨w, hx, comp_lift _ _ _⟩

/-- **Forgetting the count gives the trace.** -/
theorem countedTrace_forget :
    countedTrace 𝒩 hD hb hN h ≫ (PartialMapClassifier.liftingFunctor hD L).map (snd _ _) =
      traceMap hD hb hN h :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [← Category.assoc, Partial.map_value hD, TraceHistory.traceMap_iff_pathMap hD hb h hN]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have e : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      rw [e] at hw
      exact ⟨_, (countedTrace_value hD hb hN h x _ _).mp hw⟩
    · rintro ⟨n, hn⟩
      exact ⟨lift n y, (countedTrace_value hD hb hN h x n y).mpr hn, (lift_snd _ _).symm⟩

/-- A point of the domain of the trace has a path, whose index is its count. -/
theorem exists_passages : ∃ l : (Partial.extent (traceMap hD hb hN h) : C) ⟶ 𝒩.N,
    ∃ y : (Partial.extent (traceMap hD hb hN h) : C) ⟶ Y,
      lift l (Partial.extent (traceMap hD hb hN h)).arrow ≫ TraceHistory.pathMap 𝒩 hD hb h =
        y ≫ (L Y).defined := by
  obtain ⟨y, hy⟩ := (Partial.factors_extent (traceMap hD hb hN h) _).mp
    (Subobject.factors_self (Partial.extent (traceMap hD hb hN h)))
  obtain ⟨n, hn⟩ := (TraceHistory.traceMap_iff_pathMap hD hb h hN _ y).mp hy
  exact ⟨n, y, hn⟩

/-- **The number of passages** `ℓ_h : dom Tr_U(h) → N`. -/
def passages : (Partial.extent (traceMap hD hb hN h) : C) ⟶ 𝒩.N :=
  (exists_passages hD hb hN h).choose

/-- **The disjoint summands of (34.9) determine `ℓ_h`**: `ℓ_h(x) = n` exactly when the `n`-th of the
paths `d, c a, c b a, …` is defined at `x`. -/
theorem passages_iff (x : T ⟶ (Partial.extent (traceMap hD hb hN h) : C)) (n : T ⟶ 𝒩.N) :
    x ≫ passages hD hb hN h = n ↔ ∃ y : T ⟶ Y,
      lift n (x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫
        TraceHistory.pathMap 𝒩 hD hb h = y ≫ (L Y).defined := by
  obtain ⟨y, hy⟩ := (exists_passages hD hb hN h).choose_spec
  have hy' : lift (x ≫ passages hD hb hN h)
      (x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫ TraceHistory.pathMap 𝒩 hD hb h =
        (x ≫ y) ≫ (L Y).defined := by
    rw [← comp_lift, Category.assoc, Category.assoc]
    exact congrArg (x ≫ ·) hy
  constructor
  · rintro rfl
    exact ⟨_, hy'⟩
  · rintro ⟨y', hn⟩
    exact path_index_unique hD hb h hy' hn

/-- **`ℓ_h = 0` on the direct exit.** -/
theorem passages_direct (x : T ⟶ (Partial.extent (traceMap hD hb hN h) : C)) :
    x ≫ passages hD hb hN h = 𝒩.zeroAt T ↔ ∃ y : T ⟶ Y,
      (x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫ branchD hD hb h =
        y ≫ (L Y).defined := by
  rw [passages_iff]
  simp only [path_zero]

/-- **`ℓ_h = n + 1` on `c bⁿ a`.** -/
theorem passages_path (x : T ⟶ (Partial.extent (traceMap hD hb hN h) : C)) (n : T ⟶ 𝒩.N) :
    x ≫ passages hD hb hN h = n ≫ 𝒩.succ ↔ ∃ y : T ⟶ Y,
      lift n (x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫ loopMap 𝒩 hD hb h =
        y ≫ (L Y).defined := by
  rw [passages_iff]
  simp only [path_succ]

/-- **`ℓ_h` is the number of continuations** of the trace history from `x`. -/
theorem passages_history (x : T ⟶ (Partial.extent (traceMap hD hb hN h) : C))
    {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (hl : TraceHistory.Valid h
      ((x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫ coprod.inl) l y) :
    x ≫ passages hD hb hN h = l ≫ ListObject.length :=
  (passages_iff hD hb hN h x _).mpr ⟨y, (TraceHistory.pathMap_value hD hb h _ _ _).mpr
    ⟨l, hl, rfl⟩⟩

end Passages

/-! ## Yanking fails when the count is kept -/

section Yanking

/-- **Tracing the symmetry of `U + U` returns the input after one crossing.** -/
theorem countedTrace_swap : countedTrace 𝒩 hD hb hN (TraceHistory.swap L U) =
    lift (𝒩.zeroAt U ≫ 𝒩.succ) (𝟙 U) ≫ (L (𝒩.N ⊗ U)).defined := by
  have key : 𝟙 U ≫ countedTrace 𝒩 hD hb hN (TraceHistory.swap L U) =
      lift (𝒩.zeroAt U ≫ 𝒩.succ) (𝟙 U) ≫ (L (𝒩.N ⊗ U)).defined := by
    rw [countedTrace_value, TraceHistory.pathMap_value]
    refine ⟨_, TraceHistory.valid_swap.mpr ⟨rfl, rfl⟩, ?_⟩
    rw [ListObject.cons_length, Category.assoc, ← Category.assoc _ ListObject.length,
      ListObject.nil_length]
  rwa [Category.id_comp] at key

/-- **A step which exits at once returns its input directly**, with the count `0`. For `Y = X` and
`k = ι_X` this is the identity. -/
theorem countedTrace_direct (g : U ⟶ (L (X ⨿ U)).obj) :
    countedTrace 𝒩 hD hb hN (coprod.desc (coprod.inl ≫ (L (X ⨿ U)).defined) g) =
      lift (𝒩.zeroAt X) (𝟙 X) ≫ (L (𝒩.N ⊗ X)).defined := by
  have key : 𝟙 X ≫ countedTrace 𝒩 hD hb hN (coprod.desc (coprod.inl ≫ (L (X ⨿ U)).defined) g) =
      lift (𝒩.zeroAt X) (𝟙 X) ≫ (L (𝒩.N ⊗ X)).defined := by
    rw [countedTrace_value, path_zero]
    refine (exitMap_value hD hb _ _ _).mpr ?_
    rw [coprod.inl_desc, Category.id_comp, Category.id_comp]
  rwa [Category.id_comp] at key

/-- **Yanking fails for the counted trace**: the traced symmetry and the identity have the same
count only when `U` is degenerate. -/
theorem countedTrace_yanking (e : countedTrace 𝒩 hD hb hN (TraceHistory.swap L U) =
    countedTrace 𝒩 hD hb hN (coprod.desc (coprod.inl ≫ (L (U ⨿ U)).defined)
      (coprod.inr ≫ (L (U ⨿ U)).defined))) : Truth.Degenerate ρ U := by
  rw [countedTrace_swap, countedTrace_direct, cancel_mono] at e
  have k := congrArg (· ≫ fst _ _) e
  rw [lift_fst, lift_fst] at k
  exact 𝒩.degenerate_of_zero_eq_succ ρ k.symm

end Yanking

/-! ## Total steps -/

section Total

/-- **For a total deterministic step `G_n = X` for all `n`.** -/
theorem running_total (g : X ⟶ Y ⨿ X) :
    running L 𝒩 (g ≫ (L (Y ⨿ X)).defined) = ⊤ :=
  (running_unique L 𝒩 _ ⊤ (fun _ _ => holds_top _) (fun T n x =>
    ⟨fun _ => (coprod_isDisjointUnion ρ Y X).cases (x ≫ g)
      (fun S e y hy => by
        rw [comp_lift]
        refine runStep_return (y := y) _ _ ?_
        change (e ≫ x) ≫ g ≫ _ = _
        rw [← hy]
        simp only [Category.assoc])
      (fun S e x' hx' => by
        rw [comp_lift]
        refine runStep_continue (x' := x') ?_ (holds_top _)
        change (e ≫ x) ≫ g ≫ _ = _
        rw [← hx']
        simp only [Category.assoc]), fun _ => holds_top _⟩)).symm

/-- The running process of a total step is `ΔX`. -/
def totalRun (g : X ⟶ Y ⨿ X) : Run L 𝒩 (g ≫ (L (Y ⨿ X)).defined) ≅ top X 𝒩 :=
  (run_hasExtent L 𝒩 _).iso (by
    rw [running_total]
    exact top_hasExtent)

end Total

/-! ## The loop and the immediate return -/

section Loop

/-- **The loop is pending at every stage.** -/
theorem loop_observation (w : T ⟶ (Run L 𝒩 (loop X Y L)).total) :
    IsPending (w ≫ (returnObservation L 𝒩 (loop X Y L)).arrow) := fun S e k y h => by
  rw [← Category.assoc, returnObservation_hasTag] at h
  exact loop_returnsIn h.1

variable (X L) in
/-- `f = η ι_Y : X → L_Σ(X + X)`, which returns its input immediately. -/
def immediate : X ⟶ (L (X ⨿ X)).obj := coprod.inl ≫ (L (X ⨿ X)).defined

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem immediate_returns (x : T ⟶ X) : Returns L (immediate X L) x x :=
  (Category.assoc _ _ _).symm

/-- **`R_0` is everything**, and the other strata are empty. -/
theorem immediate_returnsIn_iff (n : T ⟶ 𝒩.N) (x y : T ⟶ X) :
    ReturnsIn L 𝒩 (immediate X L) n x y ↔ n = 𝒩.zeroAt T ∧ y = x := by
  have h₀ : ReturnsIn L 𝒩 (immediate X L) (𝒩.zeroAt T) x x :=
    (returnsIn_zero _ _).mpr (immediate_returns x)
  constructor
  · intro h
    obtain rfl := returnsIn_length_unique h h₀
    exact ⟨rfl, returnsIn_output_unique h h₀⟩
  · rintro ⟨rfl, rfl⟩
    exact h₀

variable (X L 𝒩) in
/-- **The underlying diagram of the immediate return is `ΔX`**, as for the loop. -/
def immediateRun : Run L 𝒩 (immediate X L) ≅ top X 𝒩 := totalRun coprod.inl

/-- **The eventual result of the immediate return is total.** -/
theorem immediate_eventualResult :
    (runFamily 𝒩 hD hb (immediate X L)).eventualResult L hN = (L X).defined :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [eventualResult_run, iterate_value, cancel_mono]
    constructor
    · rintro ⟨n, hn⟩
      exact ((immediate_returnsIn_iff n x y).mp hn).2.symm
    · rintro rfl
      exact ⟨_, (immediate_returnsIn_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- **The immediate return is `(0, x)` from the stage one on.** -/
theorem immediate_observation (w : T ⟶ (Run L 𝒩 (immediate X L)).total) (k : T ⟶ 𝒩.N)
    (y : T ⟶ X) : HasTag (w ≫ (returnObservation L 𝒩 (immediate X L)).arrow) k y ↔
      (k = 𝒩.zeroAt T ∧ y = w ≫ (Run L 𝒩 (immediate X L)).base) ∧
        𝒩.lt.Factors (lift k (w ≫ (Run L 𝒩 (immediate X L)).stage)) := by
  rw [returnObservation_hasTag, immediate_returnsIn_iff]

/-- **The observations distinguish the loop and the immediate return at the stage one**: over the
same point of `X` one gives `*` and the other `(0, x)`, and these differ in every nondegenerate
context. -/
theorem loop_immediate_distinguished {w : T ⟶ (Run L 𝒩 (loop X X L)).total}
    {w' : T ⟶ (Run L 𝒩 (immediate X L)).total}
    (hs : w' ≫ (Run L 𝒩 (immediate X L)).stage = 𝒩.zeroAt T ≫ 𝒩.succ)
    (e : w ≫ (returnObservation L 𝒩 (loop X X L)).arrow =
      w' ≫ (returnObservation L 𝒩 (immediate X L)).arrow) : Truth.Degenerate ρ T := by
  have h := (immediate_observation w' (𝒩.zeroAt T) _).mpr ⟨⟨rfl, rfl⟩, by
    rw [hs]
    exact 𝒩.zero_lt_succ _⟩
  rw [← e] at h
  exact loop_observation w (𝟙 T) _ _ (by rwa [Category.id_comp])

end Loop

/-! ## The countdown -/

/-- **The observation of the countdown**: over the state `k` it is `(k, 0)` at the stages above
`k`. -/
theorem countdown_observation (w : T ⟶ (Run L 𝒩 (countdown L 𝒩)).total) (k y : T ⟶ 𝒩.N) :
    HasTag (w ≫ (returnObservation L 𝒩 (countdown L 𝒩)).arrow) k y ↔
      (w ≫ (Run L 𝒩 (countdown L 𝒩)).base = k ∧ y = 𝒩.zeroAt T) ∧
        𝒩.lt.Factors (lift k (w ≫ (Run L 𝒩 (countdown L 𝒩)).stage)) := by
  rw [returnObservation_hasTag, countdown_returnsIn_iff]

/-- **It is pending through the stage `k`.** -/
theorem countdown_pending {w : T ⟶ (Run L 𝒩 (countdown L 𝒩)).total}
    (h : 𝒩.le.Factors (lift (w ≫ (Run L 𝒩 (countdown L 𝒩)).stage)
      (w ≫ (Run L 𝒩 (countdown L 𝒩)).base))) :
    IsPending (w ≫ (returnObservation L 𝒩 (countdown L 𝒩)).arrow) := fun S e k y ht => by
  rw [← Category.assoc, countdown_observation] at ht
  obtain ⟨⟨rfl, -⟩, hl⟩ := ht
  have h' := 𝒩.le_precomp h e
  rw [← Category.assoc, ← Category.assoc] at h'
  exact 𝒩.degenerate_of_lt_self ρ (𝒩.lt_of_lt_of_le hl h')

end FiniteReturns

end EffectiveDomainTheory
