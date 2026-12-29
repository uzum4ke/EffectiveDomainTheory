import EffectiveDomainTheory.PartialFunctions.Guarded.ReturnObservation
import EffectiveDomainTheory.PartialFunctions.Guarded.CompletedStrata

/-!
# Return tags recover the return span (§34.7, Definition 34.23)

* **`FiniteReturns.returnObservation_hasTag`**: at the stage `n` over `x` the observation `o_f` is
  `(k, y)` exactly when `k < n` and `x` returns `y` after `k` continuations. Hence
  `o_{f,n}|_{H_n} = *` (`FiniteReturns.returnObservation_survive`) and `o_{f,n}|_{R_k} = (k, v_k)`
  for `k < n` (`FiniteReturns.returnObservation_stratum`).
* `InverseDiagram.tagPoint`: the maps `j_k(y) = (k, y) : Y → Q_{k+1}(Y)`, in one family over `N`.
* **`FiniteReturns.returnStrata_isPullback`**: the square with sides `R_k(f) → G_{k+1}`, `v_k`,
  `o_{f,k+1}` and `j_k` is a pullback, uniformly in `k`; `FiniteReturns.returnStratum_isPullback`
  is the square at one `k`.

So the observation recovers the entire return span. `MarkedExecution` reads the eventual result from
an observation.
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
variable [HasFiniteCoproducts C]

/-! ## The tagged points -/

namespace InverseDiagram

variable {S T : C} {𝒩 : NumeralObject C} {Y : C}

variable (ρ 𝒩 Y) in
theorem exists_tagPoint : ∃ w : 𝒩.N ⊗ Y ⟶ (returnTags ρ (𝟙_ C) 𝒩 Y).total,
    HasTag w (fst _ _) (snd _ _) ∧ w ≫ (returnTags ρ (𝟙_ C) 𝒩 Y).stage = fst _ _ ≫ 𝒩.succ := by
  obtain ⟨w, h₁, h₂, -⟩ := exists_hasTag ρ (Y := Y) (fst 𝒩.N Y ≫ 𝒩.succ) (toUnit _)
    (𝒩.lt_succ_self _) (snd _ _)
  exact ⟨w, h₁, h₂⟩

variable (ρ 𝒩 Y) in
/-- **`j_k(y) = (k, y)`** at the stage `k + 1`, uniformly in `k`. -/
def tagPoint : 𝒩.N ⊗ Y ⟶ (returnTags ρ (𝟙_ C) 𝒩 Y).total := (exists_tagPoint ρ 𝒩 Y).choose

theorem tagPoint_hasTag (k : T ⟶ 𝒩.N) (y : T ⟶ Y) : HasTag (lift k y ≫ tagPoint ρ 𝒩 Y) k y := by
  have h := (exists_tagPoint ρ 𝒩 Y).choose_spec.1.comp (lift k y)
  rwa [lift_fst, lift_snd] at h

theorem tagPoint_stage (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    (lift k y ≫ tagPoint ρ 𝒩 Y) ≫ (returnTags ρ (𝟙_ C) 𝒩 Y).stage = k ≫ 𝒩.succ := by
  rw [Category.assoc]
  refine (congrArg (lift k y ≫ ·) (exists_tagPoint ρ 𝒩 Y).choose_spec.2).trans ?_
  rw [lift_fst_assoc]

theorem eq_tagPoint_iff (w : T ⟶ (returnTags ρ (𝟙_ C) 𝒩 Y).total) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    w = lift k y ≫ tagPoint ρ 𝒩 Y ↔
      HasTag w k y ∧ w ≫ (returnTags ρ (𝟙_ C) 𝒩 Y).stage = k ≫ 𝒩.succ := by
  constructor
  · rintro rfl
    exact ⟨tagPoint_hasTag k y, tagPoint_stage k y⟩
  · rintro ⟨h, hs⟩
    exact h.ext (tagPoint_hasTag k y) (hs.trans (tagPoint_stage k y).symm) (toUnit_unique _ _)

variable (ρ 𝒩 Y) in
instance mono_tagPoint : Mono (tagPoint ρ 𝒩 Y) where
  right_cancellation {T} a b h := by
    have e : ∀ c : T ⟶ 𝒩.N ⊗ Y, c = lift (c ≫ fst _ _) (c ≫ snd _ _) := fun c => by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have h₁ := tagPoint_hasTag (ρ := ρ) (a ≫ fst _ _) (a ≫ snd _ _)
    have h₂ := tagPoint_hasTag (ρ := ρ) (b ≫ fst _ _) (b ≫ snd _ _)
    rw [← e] at h₁ h₂
    rw [h] at h₁
    obtain ⟨k₁, k₂⟩ := h₁.unique h₂
    exact CartesianMonoidalCategory.hom_ext _ _ k₁ k₂

end InverseDiagram

namespace FiniteReturns

open InverseDiagram

variable {S T X Y Γ : C} {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable {f : X ⟶ (L (Y ⨿ X)).obj}

/-! ## The values of the observation -/

/-- **Case analysis** on an element of `Run(f)` at a successor stage. -/
theorem run_step_cases {w : T ⟶ (Run L 𝒩 f).total} {n : T ⟶ 𝒩.N}
    (hw : w ≫ (Run L 𝒩 f).stage = n ≫ 𝒩.succ) {R : Subobject Γ} {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (m : S ⟶ 𝒩.N) (p : S ⟶ (exitDomain L f : C)),
      (e ≫ w) ≫ (runFixed L 𝒩 f).hom.arrow = stepReturn (Run L 𝒩 f) m p ≫ laterSucc ρ _ →
        (e ≫ w) ≫ (Run L 𝒩 f).base = p ≫ (exitDomain L f).arrow → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ (stepDomain L f : C)) (v : S ⟶ (Run L 𝒩 f).total)
      (hv : v ≫ (Run L 𝒩 f).base = p ≫ nextState L f),
      (e ≫ w) ≫ (runFixed L 𝒩 f).hom.arrow = stepContinue p v hv ≫ laterSucc ρ _ →
        (e ≫ w) ≫ (Run L 𝒩 f).base = p ≫ (stepDomain L f).arrow →
          v ≫ (Run L 𝒩 f).stage = e ≫ n → R.Factors (e ≫ q)) : R.Factors q := by
  obtain ⟨a, ha, has⟩ := later_succ ρ (w := w ≫ (runFixed L 𝒩 f).hom.arrow) (n := n)
    (by rw [Category.assoc, Hom.stage, hw])
  have hb : ∀ {S : C} (e : S ⟶ T), (e ≫ w) ≫ (Run L 𝒩 f).base =
      (e ≫ a) ≫ (stepDiagram L 𝒩 f (Run L 𝒩 f)).base := fun e => by
    rw [← (runFixed L 𝒩 f).hom.base, Category.assoc, ← Category.assoc w, ha, laterSucc_base,
      Category.assoc]
  refine stepDiagram_cases a (fun S e m p hp => h₁ e m p ?_ ?_) fun S e p v hv hp =>
    h₂ e p v hv ?_ ?_ ?_
  · rw [Category.assoc, ha, ← Category.assoc, hp]
  · rw [hb, hp, stepReturn_base]
  · rw [Category.assoc, ha, ← Category.assoc, hp]
  · rw [hb, hp, stepContinue_base]
  · rw [← stepContinue_stage p v hv, ← hp, Category.assoc, has]

variable (L 𝒩 f) in
/-- The context `(n, (w, (k, y)))` of the two inductions. -/
abbrev TagContext : C := (Run L 𝒩 f).total ⊗ (𝒩.N ⊗ Y)

variable (L 𝒩 f) in
/-- `w` lies at the stage `n`. -/
def atStage : Subobject (𝒩.N ⊗ TagContext L 𝒩 f) :=
  equalizerSubobject (snd _ _ ≫ fst _ _ ≫ (Run L 𝒩 f).stage) (fst _ _)

variable (L 𝒩 f) in
/-- `o_f(w) = (k, y)`. -/
def hasTagLocus : Subobject (𝒩.N ⊗ TagContext L 𝒩 f) :=
  pull (snd _ _ ≫ ((returnObservation L 𝒩 f).arrow ▷ (𝒩.N ⊗ Y))) (tagLocus ρ (𝟙_ C) 𝒩 Y)

variable (L 𝒩 f) in
/-- The base point of `w` returns `y` after `k` continuations, and `k < n`. -/
def returnedLocus : Subobject (𝒩.N ⊗ TagContext L 𝒩 f) :=
  pull (snd _ _ ≫ lift (snd _ _ ≫ fst _ _) (lift (fst _ _ ≫ (Run L 𝒩 f).base) (snd _ _ ≫ snd _ _)))
      (returns L 𝒩 f) ⊓
    pull (lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _)) 𝒩.lt

variable (n : T ⟶ 𝒩.N) (w : T ⟶ (Run L 𝒩 f).total) (k : T ⟶ 𝒩.N) (y : T ⟶ Y)

theorem factors_atStage : (atStage L 𝒩 f).Factors (lift n (lift w (lift k y))) ↔
    w ≫ (Run L 𝒩 f).stage = n := by
  rw [atStage, equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst_assoc, lift_fst]

theorem factors_hasTagLocus : (hasTagLocus L 𝒩 f).Factors (lift n (lift w (lift k y))) ↔
    HasTag (w ≫ (returnObservation L 𝒩 f).arrow) k y := by
  rw [hasTagLocus, holds_pull, lift_snd_assoc, lift_whiskerRight]
  exact factors_tagLocus _ _ _

theorem factors_returnedLocus : (returnedLocus L 𝒩 f).Factors (lift n (lift w (lift k y))) ↔
    ReturnsIn L 𝒩 f k (w ≫ (Run L 𝒩 f).base) y ∧ 𝒩.lt.Factors (lift k n) := by
  rw [returnedLocus, holds_inf, holds_pull, holds_pull]
  simp only [comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd]

variable {n w k y}

theorem exists_eq_lift₂ (γ : T ⟶ TagContext L 𝒩 f) :
    ∃ w k y, γ = lift w (lift k y) :=
  ⟨γ ≫ fst _ _, γ ≫ snd _ _ ≫ fst _ _, γ ≫ snd _ _ ≫ snd _ _, by
    rw [← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd,
      Category.comp_id]⟩

theorem returned_of_hasTag (h : HasTag (w ≫ (returnObservation L 𝒩 f).arrow) k y) :
    ReturnsIn L 𝒩 f k (w ≫ (Run L 𝒩 f).base) y ∧
      𝒩.lt.Factors (lift k (w ≫ (Run L 𝒩 f).stage)) := by
  refine (factors_returnedLocus _ _ _ _).mp (𝒩.induction_forall ρ
    (atStage L 𝒩 f ⊓ hasTagLocus L 𝒩 f) (returnedLocus L 𝒩 f) (fun T γ hγ => ?_)
      (fun T n ih γ hγ => ?_) (w ≫ (Run L 𝒩 f).stage) (lift w (lift k y))
        ((holds_inf _ _ _).mpr ⟨(factors_atStage _ _ _ _).mpr rfl,
          (factors_hasTagLocus _ _ _ _).mpr h⟩))
  · obtain ⟨w, k, y, rfl⟩ := exists_eq_lift₂ γ
    obtain ⟨hs, ht⟩ := (holds_inf _ _ _).mp hγ
    exact (returnObservation_zero ((factors_atStage _ _ _ _).mp hs) (𝟙 T) k y (by
      rw [Category.id_comp]
      exact (factors_hasTagLocus _ _ _ _).mp ht)).factors _ _
  · obtain ⟨w, k, y, rfl⟩ := exists_eq_lift₂ γ
    obtain ⟨hs, ht⟩ := (holds_inf _ _ _).mp hγ
    have hs := (factors_atStage _ _ _ _).mp hs
    have ht := (factors_hasTagLocus _ _ _ _).mp ht
    refine run_step_cases hs (fun S e m p hp hx => ?_) fun S e p v hv hp hx hvs => ?_
    · have t := ht.comp e
      rw [← Category.assoc] at t
      obtain ⟨e₁, e₂⟩ := t.unique (returnObservation_return hp)
      rw [comp_lift, comp_lift, comp_lift, factors_returnedLocus, e₁, e₂, hx]
      refine ⟨(returnsIn_zero _ _).mpr ((exitValue_returns L f).comp p), ?_⟩
      rw [← Category.assoc]
      exact 𝒩.zero_lt_succ _
    · have t := ht.comp e
      rw [← Category.assoc, returnObservation_continue hp] at t
      obtain ⟨j, hj, t⟩ := t
      have i := ih e (lift v (lift j (e ≫ y))) ((holds_inf _ _ _).mpr
        ⟨(factors_atStage _ _ _ _).mpr hvs, (factors_hasTagLocus _ _ _ _).mpr t⟩)
      obtain ⟨i₁, i₂⟩ := (factors_returnedLocus _ _ _ _).mp i
      rw [comp_lift, comp_lift, comp_lift, factors_returnedLocus, hj, hx]
      refine ⟨(returnsIn_succ _ _ _).mpr ⟨_, (nextState_continues L f).comp p, hv ▸ i₁⟩, ?_⟩
      rw [← Category.assoc]
      exact 𝒩.succ_lt_succ i₂

theorem hasTag_of_returned (h : ReturnsIn L 𝒩 f k (w ≫ (Run L 𝒩 f).base) y)
    (hk : 𝒩.lt.Factors (lift k (w ≫ (Run L 𝒩 f).stage))) :
    HasTag (w ≫ (returnObservation L 𝒩 f).arrow) k y := by
  refine (factors_hasTagLocus _ _ _ _).mp (𝒩.induction_forall ρ
    (atStage L 𝒩 f ⊓ returnedLocus L 𝒩 f) (hasTagLocus L 𝒩 f) (fun T γ hγ => ?_)
      (fun T n ih γ hγ => ?_) (w ≫ (Run L 𝒩 f).stage) (lift w (lift k y))
        ((holds_inf _ _ _).mpr ⟨(factors_atStage _ _ _ _).mpr rfl,
          (factors_returnedLocus _ _ _ _).mpr ⟨h, hk⟩⟩))
  · obtain ⟨w, k, y, rfl⟩ := exists_eq_lift₂ γ
    obtain ⟨hs, ht⟩ := (holds_inf _ _ _).mp hγ
    exact (𝒩.degenerate_of_lt_zero ρ ((factors_returnedLocus _ _ _ _).mp ht).2).factors _ _
  · obtain ⟨w, k, y, rfl⟩ := exists_eq_lift₂ γ
    obtain ⟨hs, ht⟩ := (holds_inf _ _ _).mp hγ
    have hs := (factors_atStage _ _ _ _).mp hs
    obtain ⟨hr, hl⟩ := (factors_returnedLocus _ _ _ _).mp ht
    refine run_step_cases hs (fun S e m p hp hx => ?_) fun S e p v hv hp hx hvs => ?_
    · have r := hr.comp e
      rw [← Category.assoc, hx] at r
      have r₀ : ReturnsIn L 𝒩 f (𝒩.zeroAt S) (p ≫ (exitDomain L f).arrow) (p ≫ exitValue L f) :=
        (returnsIn_zero _ _).mpr ((exitValue_returns L f).comp p)
      have e₁ := returnsIn_length_unique r r₀
      rw [e₁] at r
      have e₂ := returnsIn_output_unique r r₀
      rw [comp_lift, comp_lift, comp_lift, factors_hasTagLocus, e₁, e₂]
      exact returnObservation_return hp
    · have r := hr.comp e
      rw [← Category.assoc, hx] at r
      have c : Continues L f (p ≫ (stepDomain L f).arrow) (p ≫ nextState L f) :=
        (nextState_continues L f).comp p
      refine 𝒩.cases_on ρ (e ≫ k) (fun U d hd => ?_) fun U d j hj => ?_
      · have r' := r.comp d
        rw [hd] at r'
        exact (((returnsIn_zero _ _).mp r').disjoint (c.comp d)).factors _ _
      · have r' := r.comp d
        rw [hj, returnsIn_succ] at r'
        obtain ⟨x', hx', r'⟩ := r'
        obtain rfl := hx'.unique (c.comp d)
        have l := holds_precomp hl (d ≫ e)
        rw [comp_lift, Category.assoc, hj, ← Category.assoc _ n] at l
        have t := ih (d ≫ e) (lift (d ≫ v) (lift j (d ≫ e ≫ y))) ((holds_inf _ _ _).mpr
          ⟨(factors_atStage _ _ _ _).mpr (by rw [Category.assoc, hvs, Category.assoc]),
            (factors_returnedLocus _ _ _ _).mpr ⟨by
              rw [Category.assoc, hv]
              exact r', 𝒩.lt_of_succ_lt_succ l⟩⟩)
        have t := (factors_hasTagLocus _ _ _ _).mp t
        rw [← Category.assoc, comp_lift, comp_lift, comp_lift, factors_hasTagLocus]
        have hp' : ((d ≫ e) ≫ w) ≫ (runFixed L 𝒩 f).hom.arrow =
            stepContinue (d ≫ p) (d ≫ v) (by rw [Category.assoc, hv, Category.assoc]) ≫
              laterSucc ρ _ := by
          rw [Category.assoc d e, Category.assoc d, hp, ← Category.assoc]
          exact congrArg (· ≫ _) (comp_branchRight ρ d p v hv)
        rw [returnObservation_continue hp']
        refine ⟨j, by rw [Category.assoc, hj], ?_⟩
        rw [Category.assoc d e y]
        exact t

/-- **The value of `o_f`** at the stage `n` over `x`: it is `(k, y)` exactly when `k < n` and `x`
returns `y` after `k` continuations. -/
theorem returnObservation_hasTag (w : T ⟶ (Run L 𝒩 f).total) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    HasTag (w ≫ (returnObservation L 𝒩 f).arrow) k y ↔
      ReturnsIn L 𝒩 f k (w ≫ (Run L 𝒩 f).base) y ∧
        𝒩.lt.Factors (lift k (w ≫ (Run L 𝒩 f).stage)) :=
  ⟨returned_of_hasTag, fun h => hasTag_of_returned h.1 h.2⟩

section Strata

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-- **`o_{f,n}|_{H_n} = *`.** -/
theorem returnObservation_survive (w : T ⟶ (Run L 𝒩 f).total)
    (h : (survive 𝒩 hD hb f).Factors (lift (w ≫ (Run L 𝒩 f).stage) (w ≫ (Run L 𝒩 f).base))) :
    IsPending (w ≫ (returnObservation L 𝒩 f).arrow) := fun S e k y ht => by
  rw [← Category.assoc, returnObservation_hasTag] at ht
  refine finished_survive_disjoint 𝒩 hD hb f (n := e ≫ w ≫ (Run L 𝒩 f).stage)
    (x := e ≫ w ≫ (Run L 𝒩 f).base) ?_ ?_
  · refine (factors_finishedBy 𝒩 hD hb f _ _).mpr ⟨k, y, ?_, ?_⟩
    · simpa only [Category.assoc] using ht.2
    · simpa only [Category.assoc] using ht.1
  · rw [← comp_lift]
    exact holds_precomp h e

/-- **`o_{f,n}|_{R_k} = (k, v_k)` for `k < n`.** -/
theorem returnObservation_stratum (w : T ⟶ (Run L 𝒩 f).total) (r : T ⟶ returnObject L 𝒩 f)
    (hr : r ≫ source L 𝒩 f = w ≫ (Run L 𝒩 f).base)
    (hk : 𝒩.lt.Factors (lift (r ≫ length L 𝒩 f) (w ≫ (Run L 𝒩 f).stage))) :
    HasTag (w ≫ (returnObservation L 𝒩 f).arrow) (r ≫ length L 𝒩 f) (r ≫ output L 𝒩 f) :=
  (returnObservation_hasTag _ _ _).mpr ⟨hr ▸ (returnsIn_self L 𝒩 f).comp r, hk⟩

/-! ## The pullback square -/

variable (𝒩 f) in
/-- The inclusions `R_k(f) ↪ G_{k+1}`, in one family over `N`. -/
def strataInclusion : returnObject L 𝒩 f ⟶ (Run L 𝒩 f).total :=
  (run_isNormalForm 𝒩 hD hb f).completedPoint

theorem strataInclusion_stage : strataInclusion 𝒩 f hD hb ≫ (Run L 𝒩 f).stage =
    length L 𝒩 f ≫ 𝒩.succ := (run_isNormalForm 𝒩 hD hb f).completedPoint_stage

/-- Composing `R_k(f) ↪ G_{k+1}` with `G_{k+1} ↪ X` recovers `ρ_k`. -/
theorem strataInclusion_base : strataInclusion 𝒩 f hD hb ≫ (Run L 𝒩 f).base = source L 𝒩 f :=
  (run_isNormalForm 𝒩 hD hb f).completedPoint_base

/-- **The square `R_k(f) → G_{k+1}`, `v_k`, `o_{f,k+1}`, `j_k` is a pullback**, uniformly in `k`:
the tags recover the entire return span. -/
theorem returnStrata_isPullback : IsPullback (strataInclusion 𝒩 f hD hb)
    (lift (length L 𝒩 f) (output L 𝒩 f)) (returnObservation L 𝒩 f).arrow (tagPoint ρ 𝒩 Y) := by
  have hc : strataInclusion 𝒩 f hD hb ≫ (returnObservation L 𝒩 f).arrow =
      lift (length L 𝒩 f) (output L 𝒩 f) ≫ tagPoint ρ 𝒩 Y := by
    rw [eq_tagPoint_iff, returnObservation_hasTag, strataInclusion_base, strataInclusion_stage]
    refine ⟨⟨returnsIn_self L 𝒩 f, 𝒩.lt_succ_self _⟩, ?_⟩
    rw [Category.assoc, Hom.stage]
    exact strataInclusion_stage hD hb
  refine ⟨⟨hc⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => mkReturn (n := s.snd ≫ fst _ _)
    (x := s.fst ≫ (Run L 𝒩 f).base) (y := s.snd ≫ snd _ _) ?_) (fun s => ?_) (fun s => ?_)
      fun s m h₁ h₂ => ?_⟩⟩
  · have e : s.fst ≫ (returnObservation L 𝒩 f).arrow =
        lift (s.snd ≫ fst _ _) (s.snd ≫ snd _ _) ≫ tagPoint ρ 𝒩 Y := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
      exact s.condition
    exact ((returnObservation_hasTag _ _ _).mp ((eq_tagPoint_iff _ _ _).mp e).1).1
  · have e : s.fst ≫ (returnObservation L 𝒩 f).arrow =
        lift (s.snd ≫ fst _ _) (s.snd ≫ snd _ _) ≫ tagPoint ρ 𝒩 Y := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
      exact s.condition
    have hs := ((eq_tagPoint_iff _ _ _).mp e).2
    rw [Category.assoc, Hom.stage] at hs
    refine (run_hasExtent L 𝒩 f).ext ?_ ?_
    · rw [Category.assoc, strataInclusion_stage, ← Category.assoc, mkReturn_length]
      exact hs.symm
    · rw [Category.assoc, strataInclusion_base, mkReturn_source]
  · rw [comp_lift, mkReturn_length, mkReturn_output, ← comp_lift, lift_fst_snd, Category.comp_id]
  · refine returnObject_ext ?_ ?_ ?_
    · rw [mkReturn_length, ← h₂, Category.assoc, lift_fst]
    · rw [mkReturn_source, ← h₁, Category.assoc, strataInclusion_base]
    · rw [mkReturn_output, ← h₂, Category.assoc, lift_snd]

/-- **The square at one `k`**, in any context: `R_k(f)` is the pullback of `j_k` along
`o_{f,k+1}`. -/
theorem returnStratum_isPullback (k : T ⟶ 𝒩.N) :
    IsPullback (pullback.fst (length L 𝒩 f) k ≫ strataInclusion 𝒩 f hD hb)
      (lift (pullback.snd (length L 𝒩 f) k) (pullback.fst _ _ ≫ output L 𝒩 f))
      (returnObservation L 𝒩 f).arrow ((k ▷ Y) ≫ tagPoint ρ 𝒩 Y) := by
  have h : IsPullback (pullback.fst (length L 𝒩 f) k)
      (lift (pullback.snd (length L 𝒩 f) k) (pullback.fst _ _ ≫ output L 𝒩 f))
      (lift (length L 𝒩 f) (output L 𝒩 f)) (k ▷ Y) := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift s.fst (s.snd ≫ fst _ _) ?_)
      (fun s => pullback.lift_fst _ _ _) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
    · rw [comp_lift, lift_whiskerRight, pullback.condition]
    · have e := congrArg (· ≫ fst _ _) s.condition
      simpa only [Category.assoc, lift_fst, whiskerRight_fst] using e
    · have e := congrArg (· ≫ snd _ _) s.condition
      simp only [Category.assoc, lift_snd, whiskerRight_snd] at e
      rw [comp_lift, pullback.lift_snd, pullback.lift_fst_assoc, e, ← comp_lift, lift_fst_snd,
        Category.comp_id]
    · refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, h₁]
      · rw [pullback.lift_snd, ← h₂, Category.assoc, lift_fst]
  exact h.paste_horiz (returnStrata_isPullback hD hb)

end Strata

end FiniteReturns

end EffectiveDomainTheory
