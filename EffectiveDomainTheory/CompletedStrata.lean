import EffectiveDomainTheory.FiniteCompletion

/-!
# Completed strata of an inverse diagram (§6.5.7)

Let `(C_n → X, w_n : C_n → Y)` be a running family and `A` an inverse diagram over `X`. The `C_n`
are the **completed strata** of `A`, with unfinished part `H ⊆ N × X`, when

`A_n ≅ (∑_{k < n} C_k) +_X H_n`   (`RunningFamily.IsNormalForm`).

This is the form of (6.19).

* The isomorphism is over `N × X` (`IsNormalForm.isDisjointUnion`, `IsNormalForm.iso`), and it holds
  at each stage (`IsNormalForm.stage`).
* An element of `C_n` is unfinished at stage `n` and completed at stage `n + 1`, and the splitting
  determines the strata: `C_n` consists of what is completed at stage `n + 1` and unfinished at
  stage `n` (`IsNormalForm.strata_iff`). So `C_0` is the first completed stratum of `A`, and `C_n`
  is the `(n + 1)`-st. The stratum `C_n` enters the diagram at stage `n + 1`
  (`IsNormalForm.completedPoint`).
* Proposition 6.26 says that the finite returns `R_n(f)` are the completed strata of `Run(f)`, with
  the unfinished part `H_n(f)` (`FiniteReturns.run_isNormalForm`).

The extent of `▷_X B` is the shift of the extent of `B` (`InverseDiagram.shift`,
`InverseDiagram.HasExtent.later_shift`).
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

/-! ## Numerals -/

namespace NumeralObject

variable {𝒩 : NumeralObject C}

/-- `i < k + 1` implies `i < k` or `i = k`, as a case principle. -/
theorem lt_succ_cases (ρ : SubobjectRepresentableBy Ω) {n m : T ⟶ 𝒩.N}
    (h : 𝒩.lt.Factors (lift n (m ≫ 𝒩.succ))) {R : Subobject Γ} {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ n) (e ≫ m)) → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ n = e ≫ m → R.Factors (e ≫ q)) : R.Factors q := by
  refine trichotomy ρ n m h₁ h₂ (fun S e he => ?_)
  have k := holds_precomp h e
  rw [comp_lift, ← Category.assoc, ← 𝒩.factors_le_iff_lt] at k
  have k' := (𝒩.factors_le_iff_lt _ _).mpr (𝒩.succ_lt_succ he)
  exact (𝒩.degenerate_of_lt_self ρ ((𝒩.factors_le_iff_lt _ _).mp (𝒩.le_trans k' k))
    ).factors _ _

/-- Substitution in a definition by cases. -/
theorem whiskerLeft_natCases (r : Z ⟶ Γ) (z : Γ ⟶ X) (g : 𝒩.N ⊗ Γ ⟶ X) :
    (𝒩.N ◁ r) ≫ 𝒩.natCases z g = 𝒩.natCases (r ≫ z) ((𝒩.N ◁ r) ≫ g) := by
  refine 𝒩.natCases_ext (fun T x => ?_) (fun T n x => ?_)
  · rw [← Category.assoc, lift_whiskerLeft, natCases_zero, natCases_zero, Category.assoc]
  · rw [← Category.assoc, lift_whiskerLeft, natCases_succ, natCases_succ, ← Category.assoc,
      lift_whiskerLeft]

end NumeralObject

/-! ## The extent of the later functor -/

namespace InverseDiagram

variable {𝒩 : NumeralObject C}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- A predicate with the truth value of `P(y)` at `x` holds at `x` exactly when `P(y)` does. -/
theorem factors_of_name {c : Γ ⟶ Ω} {P : Subobject Δ} {x : T ⟶ Γ} {y : T ⟶ Δ}
    (h : x ≫ c = y ≫ Truth.name ρ P) : (ρ.homEquiv c).Factors x ↔ P.Factors y := by
  have e : pull x (ρ.homEquiv c) = pull y P := by
    have e₁ := classified_comp ρ x c
    have e₂ := classified_comp ρ y (Truth.name ρ P)
    rw [Truth.homEquiv_name] at e₂
    exact e₁.symm.trans ((congrArg ρ.homEquiv h).trans e₂)
  have h₁ : (pull x (ρ.homEquiv c)).Factors (𝟙 T) ↔ (ρ.homEquiv c).Factors x := by
    rw [holds_pull, Category.id_comp]
  have h₂ : (pull y P).Factors (𝟙 T) ↔ P.Factors y := by rw [holds_pull, Category.id_comp]
  rw [← h₁, e, h₂]

variable (ρ) in
/-- **The shift** `{(0, x)} ∪ {(n + 1, x) | Q(n, x)}`. -/
def shift (Q : Subobject (𝒩.N ⊗ X)) : Subobject (𝒩.N ⊗ X) :=
  ρ.homEquiv (𝒩.natCases (Truth.name ρ ⊤) (Truth.name ρ Q))

theorem shift_zero (Q : Subobject (𝒩.N ⊗ X)) (x : T ⟶ X) :
    (shift ρ Q).Factors (lift (𝒩.zeroAt T) x) :=
  (factors_of_name (𝒩.natCases_zero _ _ x)).mpr (holds_top x)

theorem shift_succ (Q : Subobject (𝒩.N ⊗ X)) (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (shift ρ Q).Factors (lift (n ≫ 𝒩.succ) x) ↔ Q.Factors (lift n x) :=
  factors_of_name (𝒩.natCases_succ _ _ n x)

/-- The shift commutes with substitution. -/
theorem pull_shift (r : Z ⟶ X) (Q : Subobject (𝒩.N ⊗ X)) :
    pull (𝒩.N ◁ r) (shift ρ Q) = shift ρ (pull (𝒩.N ◁ r) Q) := by
  have e := classified_comp ρ (𝒩.N ◁ r) (𝒩.natCases (Truth.name ρ ⊤) (Truth.name ρ Q))
  refine e.symm.trans (congrArg ρ.homEquiv ?_)
  rw [NumeralObject.whiskerLeft_natCases, ← Truth.name_pull, ← Truth.name_pull]
  have t : pull r (⊤ : Subobject X) = ⊤ := Subobject.pullback_top r
  rw [t]

variable {B : InverseDiagram 𝒩 X} {Q : Subobject (𝒩.N ⊗ X)}

/-- **The extent of `▷_X B`** is the shift of the extent of `B`. -/
theorem HasExtent.later_shift [HasFiniteCoproducts C] (hB : HasExtent B Q) :
    HasExtent (InverseDiagram.later ρ B) (shift ρ Q) :=
  hB.later ρ (fun _ x => shift_zero Q x) (fun _ n x => shift_succ Q n x)

end InverseDiagram

/-! ## Completed strata -/

namespace RunningFamily

open InverseDiagram

variable {𝒩 : NumeralObject C} (F : RunningFamily ρ σ 𝒩 X Y)

/-- **`∑_{k < n} C_k`**, uniformly in `n`. -/
def before : Subobject (𝒩.N ⊗ F.total) := pull (lift (snd _ _ ≫ F.index) (fst _ _)) 𝒩.lt

theorem factors_before (n : T ⟶ 𝒩.N) (w : T ⟶ F.total) :
    F.before.Factors (lift n w) ↔ 𝒩.lt.Factors (lift (w ≫ F.index) n) := by
  rw [before, holds_pull, comp_lift, lift_fst, lift_snd_assoc]

theorem before_self : 𝒩.lt.Factors
    (lift ((F.before.arrow ≫ snd _ _) ≫ F.index) (F.before.arrow ≫ fst _ _)) := by
  rw [← factors_before, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_self _

theorem mono_beforeArrow : Mono (F.before.arrow ≫ (𝒩.N ◁ F.domain)) := ⟨fun {T} a b h => by
  have := F.mono_domain
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _) h
  simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd] at h₁ h₂
  refine extent_hom_ext h₁ ((cancel_mono F.domain).mp ?_)
  simpa only [Category.assoc] using h₂⟩

/-- `{(n, x) | ∃k < n. x ∈ C_k}`: the points which are completed at stage `n`. -/
def completedBy : Subobject (𝒩.N ⊗ X) :=
  haveI := F.mono_beforeArrow
  Subobject.mk (F.before.arrow ≫ (𝒩.N ◁ F.domain))

theorem factors_completedBy (n : T ⟶ 𝒩.N) (x : T ⟶ X) : F.completedBy.Factors (lift n x) ↔
    ∃ w : T ⟶ F.total, 𝒩.lt.Factors (lift (w ≫ F.index) n) ∧ w ≫ F.domain = x := by
  have := F.mono_beforeArrow
  refine (Subobject.mk_factors_iff _ _).trans ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hn, hx⟩ => ?_⟩
  · have hw : w ≫ F.before.arrow ≫ (𝒩.N ◁ F.domain) = lift n x := hw
    have h₁ := congrArg (· ≫ fst _ _) hw
    have h₂ := congrArg (· ≫ snd _ _) hw
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, lift_fst, lift_snd] at h₁ h₂
    refine ⟨w ≫ F.before.arrow ≫ snd _ _, ?_, by simpa only [Category.assoc] using h₂⟩
    rw [← h₁, ← factors_before]
    exact factors_extent_arrow w
  · have hp := (F.factors_before n w).mpr hn
    refine ⟨F.before.factorThru _ hp, ?_⟩
    change F.before.factorThru _ hp ≫ F.before.arrow ≫ (𝒩.N ◁ F.domain) = _
    rw [Subobject.factorThru_arrow_assoc, lift_whiskerLeft, hx]

/-- Nothing is completed at stage zero. -/
theorem completedBy_zero {x : T ⟶ X} (h : F.completedBy.Factors (lift (𝒩.zeroAt T) x)) :
    Truth.Degenerate ρ T := by
  obtain ⟨w, hw, -⟩ := (F.factors_completedBy _ _).mp h
  exact 𝒩.degenerate_of_lt_zero ρ hw

/-- The points of `C_n` are completed at stage `n + 1`. -/
theorem completedBy_succ_index (w : T ⟶ F.total) :
    F.completedBy.Factors (lift ((w ≫ F.index) ≫ 𝒩.succ) (w ≫ F.domain)) :=
  (F.factors_completedBy _ _).mpr
    ⟨w, 𝒩.lt_succ_self _, rfl⟩

/-- **A normal form** `A_n ≅ (∑_{k < n} C_k) +_X H_n` of an inverse diagram: the running family `F`
is the family of completed strata of `A`, and `H` is the unfinished part. -/
structure IsNormalForm (A : InverseDiagram 𝒩 X) (H : Subobject (𝒩.N ⊗ X)) : Prop where
  /-- There is one element at stage `n` over `x` when `x` is completed at `n` or unfinished at `n`,
  and there is no other. -/
  extent : HasExtent A (Truth.disj ρ F.completedBy H)
  /-- No point is both completed and unfinished. -/
  disjoint : ∀ ⦃T : C⦄ {n : T ⟶ 𝒩.N} {x : T ⟶ X}, F.completedBy.Factors (lift n x) →
    H.Factors (lift n x) → Truth.Degenerate ρ T

namespace IsNormalForm

variable {F} {A : InverseDiagram 𝒩 X} {H : Subobject (𝒩.N ⊗ X)} (h : F.IsNormalForm A H)

include h

theorem exists_completed : ∃ i : (F.before : C) ⟶ A.total,
    i ≫ A.stage = F.before.arrow ≫ fst _ _ ∧
      i ≫ A.base = (F.before.arrow ≫ snd _ _) ≫ F.domain :=
  (h.extent.factors_iff _ _).mp (Truth.disj_inl _
    ((F.factors_completedBy _ _).mpr ⟨_, F.before_self, rfl⟩))

/-- The summand `∑_{k < n} C_k → A_n`. -/
def completed : (F.before : C) ⟶ A.total := h.exists_completed.choose

theorem completed_stage : h.completed ≫ A.stage = F.before.arrow ≫ fst _ _ :=
  h.exists_completed.choose_spec.1

theorem completed_base : h.completed ≫ A.base = (F.before.arrow ≫ snd _ _) ≫ F.domain :=
  h.exists_completed.choose_spec.2

theorem exists_unfinished : ∃ i : (H : C) ⟶ A.total,
    i ≫ A.stage = H.arrow ≫ fst _ _ ∧ i ≫ A.base = H.arrow ≫ snd _ _ :=
  (h.extent.factors_iff _ _).mp (Truth.disj_inr _ (by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
    exact Subobject.factors_self _))

/-- The summand `H_n → A_n`. -/
def unfinished : (H : C) ⟶ A.total := h.exists_unfinished.choose

theorem unfinished_stage : h.unfinished ≫ A.stage = H.arrow ≫ fst _ _ :=
  h.exists_unfinished.choose_spec.1

theorem unfinished_base : h.unfinished ≫ A.base = H.arrow ≫ snd _ _ :=
  h.exists_unfinished.choose_spec.2

/-- **`A_n` is the disjoint union of `∑_{k < n} C_k` and `H_n`**, uniformly in `n`. -/
theorem isDisjointUnion : FiniteSums.IsDisjointUnion ρ h.completed h.unfinished where
  mono_left := ⟨fun {T} a b k => by
    have := F.mono_domain
    have h₁ := congrArg (· ≫ A.stage) k
    have h₂ := congrArg (· ≫ A.base) k
    simp only [Category.assoc, completed_stage] at h₁
    simp only [Category.assoc, completed_base] at h₂
    refine extent_hom_ext h₁ ((cancel_mono F.domain).mp ?_)
    simpa only [Category.assoc] using h₂⟩
  mono_right := ⟨fun {T} a b k => by
    have h₁ := congrArg (· ≫ A.stage) k
    have h₂ := congrArg (· ≫ A.base) k
    simp only [Category.assoc, unfinished_stage] at h₁
    simp only [Category.assoc, unfinished_base] at h₂
    exact extent_hom_ext h₁ h₂⟩
  disjoint T a b k := by
    have h₁ := congrArg (· ≫ A.stage) k
    have h₂ := congrArg (· ≫ A.base) k
    simp only [Category.assoc, completed_stage, unfinished_stage] at h₁
    simp only [Category.assoc, completed_base, unfinished_base] at h₂
    have k₁ := holds_precomp ((F.factors_completedBy _ _).mpr ⟨_, F.before_self, rfl⟩) a
    rw [comp_lift, h₁, Category.assoc (F.before.arrow), h₂] at k₁
    exact h.disjoint k₁ (factors_extent_arrow b)
  cover R h₁ h₂ := by
    refine le_antisymm le_top (le_iff_holds.mpr fun T z _ => ?_)
    refine FiniteSums.disj_cases (h.extent.factors z) (fun S e he => ?_) (fun S e he => ?_)
    · rw [comp_lift] at he
      obtain ⟨w, hw, hx⟩ := (F.factors_completedBy _ _).mp he
      obtain ⟨v, hv₁, hv₂⟩ := exists_extent_lift ((F.factors_before _ w).mpr hw)
      have e₁ : e ≫ z = v ≫ h.completed := by
        refine h.extent.ext ?_ ?_
        · rw [Category.assoc, Category.assoc, completed_stage, hv₁]
        · rw [Category.assoc, Category.assoc, completed_base, ← Category.assoc v, hv₂, hx]
      rw [e₁]
      exact holds_precomp h₁ v
    · rw [comp_lift] at he
      obtain ⟨v, hv₁, hv₂⟩ := exists_extent_lift he
      have e₁ : e ≫ z = v ≫ h.unfinished := by
        refine h.extent.ext ?_ ?_
        · rw [Category.assoc, Category.assoc, unfinished_stage, hv₁]
        · rw [Category.assoc, Category.assoc, unfinished_base, hv₂]
      rw [e₁]
      exact holds_precomp h₂ v

/-- The isomorphism `A_n ≅ (∑_{k < n} C_k) +_X H_n` of families over `N × X`. -/
def iso [HasFiniteCoproducts C] : Over.mk (coprod.desc
      (lift (F.before.arrow ≫ fst _ _) ((F.before.arrow ≫ snd _ _) ≫ F.domain)) H.arrow) ≅
    Over.mk (lift A.stage A.base) :=
  Over.isoMk ((coprodIsCoprod _ _).coconePointUniqueUpToIso h.isDisjointUnion.isColimit) (by
    refine coprod.hom_ext ?_ ?_
    · have k := (coprodIsCoprod (F.before : C) (H : C)).comp_coconePointUniqueUpToIso_hom
        h.isDisjointUnion.isColimit ⟨WalkingPair.left⟩
      have k' : coprod.inl ≫ ((coprodIsCoprod _ _).coconePointUniqueUpToIso
          h.isDisjointUnion.isColimit).hom = h.completed := k
      refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) k').trans ?_)
      refine Eq.trans ?_ (coprod.inl_desc _ _).symm
      change h.completed ≫ lift A.stage A.base = _
      rw [comp_lift, completed_stage, completed_base]
    · have k := (coprodIsCoprod (F.before : C) (H : C)).comp_coconePointUniqueUpToIso_hom
        h.isDisjointUnion.isColimit ⟨WalkingPair.right⟩
      have k' : coprod.inr ≫ ((coprodIsCoprod _ _).coconePointUniqueUpToIso
          h.isDisjointUnion.isColimit).hom = h.unfinished := k
      refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) k').trans ?_)
      refine Eq.trans ?_ (coprod.inr_desc _ _).symm
      change h.unfinished ≫ lift A.stage A.base = _
      rw [comp_lift, unfinished_stage, unfinished_base, ← comp_lift, lift_fst_snd,
        Category.comp_id])

/-- **The normal form at one stage** `n`. -/
theorem stage (n : T ⟶ 𝒩.N) : FiniteSums.IsDisjointUnion ρ
    (pullback.lift (pullback.fst (h.completed ≫ A.stage) n ≫ h.completed) (pullback.snd _ n)
      (by rw [Category.assoc, pullback.condition]) : _ ⟶ pullback A.stage n)
    (pullback.lift (pullback.fst (h.unfinished ≫ A.stage) n ≫ h.unfinished) (pullback.snd _ n)
      (by rw [Category.assoc, pullback.condition]) : _ ⟶ pullback A.stage n) :=
  h.isDisjointUnion.of_isPullback (FiniteReturns.stage_isPullback 𝒩 _ _ n)
    (FiniteReturns.stage_isPullback 𝒩 _ _ n)

/-- **A point of `C_n` is unfinished at stage `n`.** -/
theorem unfinished_index (w : T ⟶ F.total) :
    H.Factors (lift (w ≫ F.index) (w ≫ F.domain)) := by
  have hp := h.extent.closed (Truth.disj_inl _ (F.completedBy_succ_index w)) (m := w ≫ F.index)
    (𝒩.le_succ (𝒩.le_refl _))
  refine FiniteSums.disj_cases hp (fun S e he => ?_) (fun S e he => he)
  rw [comp_lift] at he
  obtain ⟨w', hw, hx⟩ := (F.factors_completedBy _ _).mp he
  rw [F.disjoint w' (e ≫ w) (by rw [hx, Category.assoc]), Category.assoc] at hw
  exact (𝒩.degenerate_of_lt_self ρ hw).factors _ _

/-- **The splitting determines the strata**: `C_n` consists of the points which are completed at
stage `n + 1` and unfinished at stage `n`. -/
theorem strata_iff (n : T ⟶ 𝒩.N) (x : T ⟶ X) : F.strata.Factors (lift n x) ↔
    F.completedBy.Factors (lift (n ≫ 𝒩.succ) x) ∧ H.Factors (lift n x) := by
  constructor
  · intro hs
    obtain ⟨w, rfl, rfl⟩ := (F.factors_strata _ _).mp hs
    exact ⟨F.completedBy_succ_index w, h.unfinished_index w⟩
  · rintro ⟨hc, hu⟩
    obtain ⟨w, hw, rfl⟩ := (F.factors_completedBy _ _).mp hc
    refine NumeralObject.lt_succ_cases ρ hw (fun S e he => ?_) (fun S e he => ?_)
    · have hu' := holds_precomp hu e
      rw [comp_lift] at hu'
      refine (h.disjoint ((F.factors_completedBy _ _).mpr ⟨e ≫ w, ?_, ?_⟩) hu').factors _ _
      · rwa [Category.assoc]
      · rw [Category.assoc]
    · rw [comp_lift, ← he]
      exact (F.factors_strata _ _).mpr ⟨e ≫ w, Category.assoc _ _ _, Category.assoc _ _ _⟩

theorem exists_completedPoint : ∃ i : F.total ⟶ A.total,
    i ≫ A.stage = F.index ≫ 𝒩.succ ∧ i ≫ A.base = F.domain := by
  have k := F.completedBy_succ_index (𝟙 F.total)
  rw [Category.id_comp, Category.id_comp] at k
  exact (h.extent.factors_iff _ _).mp (Truth.disj_inl _ k)

/-- **The completed strata in the diagram**: `C_n` enters `A` at stage `n + 1`, over the same point
of `X`. -/
def completedPoint : F.total ⟶ A.total := h.exists_completedPoint.choose

theorem completedPoint_stage : h.completedPoint ≫ A.stage = F.index ≫ 𝒩.succ :=
  h.exists_completedPoint.choose_spec.1

theorem completedPoint_base : h.completedPoint ≫ A.base = F.domain :=
  h.exists_completedPoint.choose_spec.2

end IsNormalForm

/-! ### Families of partial maps -/

section OfPartial

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} (g : 𝒩.N ⊗ X ⟶ (L Y).obj)
  (hg : ∀ ⦃T : C⦄ {n m : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y},
    lift n x ≫ g = y ≫ (L Y).defined → lift m x ≫ g = y' ≫ (L Y).defined → n = m)

theorem completedBy_ofPartial (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (ofPartial g hg).completedBy.Factors (lift n x) ↔ ∃ (k : T ⟶ 𝒩.N) (y : T ⟶ Y),
      𝒩.lt.Factors (lift k n) ∧ lift k x ≫ g = y ≫ (L Y).defined := by
  rw [factors_completedBy]
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨_, _, hw, (ofPartial_iff g hg _ x _).mp ⟨w, rfl, hx, rfl⟩⟩
  · rintro ⟨k, y, hk, hy⟩
    obtain ⟨w, rfl, hx, -⟩ := (ofPartial_iff g hg k x y).mpr hy
    exact ⟨w, hk, hx⟩

end OfPartial

end RunningFamily

/-! ## The completed strata of `Run(f)` -/

namespace FiniteReturns

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (f : X ⟶ (L (Y ⨿ X)).obj)

theorem completedBy_runFamily : (runFamily 𝒩 hD hb f).completedBy = finishedBy 𝒩 hD hb f :=
  InverseDiagram.subobject_ext fun T n x => by
    rw [RunningFamily.factors_completedBy, factors_finishedBy]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, _, hw, (returnsIn_self L 𝒩 f).comp w⟩
    · rintro ⟨k, y, hk, hr⟩
      refine ⟨mkReturn hr, ?_, mkReturn_source hr⟩
      change 𝒩.lt.Factors (lift (mkReturn hr ≫ length L 𝒩 f) n)
      rwa [mkReturn_length]

/-- **The completed strata of `Run(f)` are exactly the `R_k(f)`**, by (6.19). -/
theorem run_isNormalForm :
    (runFamily 𝒩 hD hb f).IsNormalForm (Run L 𝒩 f) (survive 𝒩 hD hb f) where
  extent := by
    have e : Truth.disj ρ (runFamily 𝒩 hD hb f).completedBy (survive 𝒩 hD hb f) =
        running L 𝒩 f := InverseDiagram.subobject_ext fun T n x => by
      rw [completedBy_runFamily]
      constructor
      · intro h
        refine FiniteSums.disj_cases h (fun S e he => ?_) (fun S e he => ?_)
        · rw [comp_lift] at he ⊢
          exact finishedBy_running 𝒩 hD hb f he
        · rw [comp_lift] at he ⊢
          exact survive_running 𝒩 hD hb f he
      · exact running_cases 𝒩 hD hb f
    rw [e]
    exact run_hasExtent L 𝒩 f
  disjoint T n x h h' := by
    rw [completedBy_runFamily] at h
    exact finished_survive_disjoint 𝒩 hD hb f h h'

end FiniteReturns

end EffectiveDomainTheory
