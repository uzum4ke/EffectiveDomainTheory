import EffectiveDomainTheory.Foundations.ListOperations
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedSubstitution
import EffectiveDomainTheory.PartialFunctions.Guarded.PassageCount
import EffectiveDomainTheory.PartialFunctions.Recursion.IterationFeedback
import EffectiveDomainTheory.PartialFunctions.TotalityExample

/-!
# The transition which keeps the count (§39, "Preserving the return tag")

For a transition `h : X + U → LΣ(Y + U)` retain a count, with the interface `N × U` and the output
`N × Y`. On `x` call `h ι_X` with the count `0`. From `(k, u)` call `h ι_U` on `u` with the count
`k`. In either case send a return `y` to `(k, y)` and a continuation `u'` to `(k + 1, u')`.

* `FiniteReturns.countTransition`: `h_count : X + (N × U) → LΣ((N × Y) + (N × U))`. Its clauses are
  `FiniteReturns.countTransition_value`, `TraceHistory.exits_count_iff` and
  `TraceHistory.enters_count_iff`.
* `ListObject.tagFrom`: `(k, [u₁, …, u_n]) ↦ [(k + 1, u₁), …, (k + n, u_n)]`, which attaches the
  position to each continuation.
* `TraceHistory.valid_count_iff`: **the histories of `h_count` are the histories of `h`, with the
  count at each interface input equal to the number of continuations so far.** Forgetting the counts
  gives the original history (`TraceHistory.valid_forget`, `ListObject.tagFrom_forget`), and its
  positions reconstruct the counts uniquely.
* `FiniteReturns.countTransition_trace`: **`Tr(h_count)` is the counted trace** `x ↦ (ℓ_h(x), y)`,
  on exactly the domain of `Tr(h)` (`FiniteReturns.countTransition_trace_value`,
  `FiniteReturns.countTransition_extent`).
* `FiniteReturns.countTransition_forget`: `LΣ(π₂) Tr(h_count) = Tr(h)`.
* `FiniteReturns.countTransition_copair`, `FiniteReturns.countTransition_copair_forget`: for
  `h = [f, f]` the count is the number of updates of the iteration `f‡`.
* `FiniteReturns.countFamily`, `FiniteReturns.traceFamily_count`,
  `FiniteReturns.traceFamily_count_forget`: the same for a family of transitions, with the parameter
  carried along. `FiniteReturns.countFamily_substitute`: the construction commutes with substitution
  in the parameter.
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
variable [HasFiniteCoproducts C] {S T U X Y Z Γ Δ : C}

/-! ## Attaching the positions -/

namespace ListObject

open FunctionValue

variable {𝒩 : NumeralObject C}

/-- `u :: φ ↦ (k ↦ (k + 1, u) :: φ(k + 1))`. -/
def tagStep : U ⊗ (ihom 𝒩.N).obj (obj ρ 𝒩 (𝒩.N ⊗ U)) ⟶ (ihom 𝒩.N).obj (obj ρ 𝒩 (𝒩.N ⊗ U)) :=
  lam (lift (lift (fst _ _ ≫ 𝒩.succ) (snd _ _ ≫ fst _ _))
    (app (snd _ _ ≫ snd _ _) (fst _ _ ≫ 𝒩.succ)) ≫ cons)

variable (ρ) in
/-- `(k, [u₁, …, u_n]) ↦ [(k + 1, u₁), …, (k + n, u_n)]`. -/
def tagFrom (𝒩 : NumeralObject C) (U : C) : 𝒩.N ⊗ obj ρ 𝒩 U ⟶ obj ρ 𝒩 (𝒩.N ⊗ U) :=
  app (snd _ _ ≫ rec (lam (toUnit _ ≫ nil ρ 𝒩 _)) tagStep) (fst _ _)

theorem tagFrom_nil (k : T ⟶ 𝒩.N) :
    lift k (toUnit T ≫ nil ρ 𝒩 U) ≫ tagFrom ρ 𝒩 U = toUnit T ≫ nil ρ 𝒩 (𝒩.N ⊗ U) := by
  rw [tagFrom, comp_app, lift_fst, lift_snd_assoc, Category.assoc, rec_nil, app_lam,
    ← Category.assoc, comp_toUnit]

theorem tagFrom_cons (k : T ⟶ 𝒩.N) (u : T ⟶ U) (l : T ⟶ obj ρ 𝒩 U) :
    lift k (lift u l ≫ cons) ≫ tagFrom ρ 𝒩 U =
      lift (lift (k ≫ 𝒩.succ) u) (lift (k ≫ 𝒩.succ) l ≫ tagFrom ρ 𝒩 U) ≫ cons := by
  rw [tagFrom, comp_app, lift_fst, lift_snd_assoc, rec_cons, tagStep, app_lam, ← Category.assoc,
    comp_lift, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, comp_app, lift_fst_assoc,
    lift_snd_assoc, lift_snd, comp_app, lift_fst, lift_snd_assoc]

attribute [irreducible] tagFrom

/-- Forgetting the positions gives the original list. -/
theorem tagFrom_forget (k : T ⟶ 𝒩.N) (l : T ⟶ obj ρ 𝒩 U) :
    (lift k l ≫ tagFrom ρ 𝒩 U) ≫ map (snd _ _) = l := by
  have key := induction_eq (ρ := ρ) (𝒩 := 𝒩) (A := U) (Γ := 𝒩.N)
    (f := (lift (snd _ _) (fst _ _) ≫ tagFrom ρ 𝒩 U) ≫ map (snd _ _)) (g := fst _ _)
    (fun T k => by
      rw [← Category.assoc, ← Category.assoc, comp_lift, lift_fst, lift_snd, tagFrom_nil, nil_map])
    (fun T u l ih k => by
      have ih' := ih (𝟙 T) (k ≫ 𝒩.succ)
      simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, Category.id_comp] at ih' ⊢
      rw [tagFrom_cons, cons_map, ih', lift_snd])
  simpa only [← Category.assoc, comp_lift, lift_fst, lift_snd] using congrArg (lift l k ≫ ·) key

end ListObject

/-! ## The transition -/

namespace FiniteReturns

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}

/-- The count of a state: `0` at an external input, and `k` at `(k, u)`. -/
def countAt (𝒩 : NumeralObject C) (X U : C) : X ⨿ (𝒩.N ⊗ U) ⟶ 𝒩.N :=
  coprod.desc (𝒩.zeroAt X) (fst _ _)

/-- The state without its count. -/
def forgetCount (𝒩 : NumeralObject C) (X U : C) : X ⨿ (𝒩.N ⊗ U) ⟶ X ⨿ U :=
  coprod.map (𝟙 X) (snd _ _)

/-- `(k, ι_Y y) ↦ ι(k, y)` and `(k, ι_U u) ↦ ι(k + 1, u)`. -/
def retag (𝒩 : NumeralObject C) (Y U : C) : 𝒩.N ⊗ (Y ⨿ U) ⟶ (𝒩.N ⊗ Y) ⨿ (𝒩.N ⊗ U) :=
  casesOn coprod.inl (lift (fst _ _ ≫ 𝒩.succ) (snd _ _) ≫ coprod.inr)

omit [Regular C] in
theorem retag_inl (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    lift k (y ≫ coprod.inl) ≫ retag 𝒩 Y U = lift k y ≫ coprod.inl := by
  rw [retag, lift_inl_casesOn]

omit [Regular C] in
theorem retag_inr (k : T ⟶ 𝒩.N) (u : T ⟶ U) :
    lift k (u ≫ coprod.inr) ≫ retag 𝒩 Y U = lift (k ≫ 𝒩.succ) u ≫ coprod.inr := by
  rw [retag, lift_inr_casesOn, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

omit [Regular C] in
/-- The count is only retained. -/
theorem retag_forget : retag 𝒩 Y U ≫ coprod.map (snd _ _) (snd _ _) = snd _ _ :=
  casesOn_ext (fun T k y => by
      rw [← Category.assoc, retag_inl, Category.assoc, coprod.inl_map, lift_snd, lift_snd_assoc])
    (fun T k u => by
      rw [← Category.assoc, retag_inr, Category.assoc, coprod.inr_map, lift_snd, lift_snd_assoc])

variable (ρ) in
include ρ in
theorem retag_inl_iff (k m : T ⟶ 𝒩.N) (v : T ⟶ Y ⨿ U) (y : T ⟶ Y) :
    lift k v ≫ retag 𝒩 Y U = lift m y ≫ coprod.inl ↔ v = y ≫ coprod.inl ∧ m = k := by
  constructor
  · intro h
    have hv := congrArg (· ≫ coprod.map (snd _ _) (snd _ _)) h
    simp only [Category.assoc, retag_forget, coprod.inl_map] at hv
    rw [lift_snd, lift_snd_assoc] at hv
    subst hv
    have := (coprod_isDisjointUnion ρ (𝒩.N ⊗ Y) (𝒩.N ⊗ U)).mono_left
    rw [retag_inl] at h
    have h' := congrArg (· ≫ fst _ _) ((cancel_mono _).mp h)
    simp only [lift_fst] at h'
    exact ⟨rfl, h'.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact retag_inl _ _

variable (ρ) in
include ρ in
theorem retag_inr_iff (k m : T ⟶ 𝒩.N) (v : T ⟶ Y ⨿ U) (u : T ⟶ U) :
    lift k v ≫ retag 𝒩 Y U = lift m u ≫ coprod.inr ↔ v = u ≫ coprod.inr ∧ m = k ≫ 𝒩.succ := by
  constructor
  · intro h
    have hv := congrArg (· ≫ coprod.map (snd _ _) (snd _ _)) h
    simp only [Category.assoc, retag_forget, coprod.inr_map] at hv
    rw [lift_snd, lift_snd_assoc] at hv
    subst hv
    have := (coprod_isDisjointUnion ρ (𝒩.N ⊗ Y) (𝒩.N ⊗ U)).mono_right
    rw [retag_inr] at h
    have h' := congrArg (· ≫ fst _ _) ((cancel_mono _).mp h)
    simp only [lift_fst] at h'
    exact ⟨rfl, h'.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact retag_inr _ _

variable (hD : IsDominance ρ σ)

variable (𝒩) in
/-- **§39.** The transition `h_count : X + (N × U) → LΣ((N × Y) + (N × U))`. -/
def countTransition (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    X ⨿ (𝒩.N ⊗ U) ⟶ (L ((𝒩.N ⊗ Y) ⨿ (𝒩.N ⊗ U))).obj :=
  lift (countAt 𝒩 X U) (forgetCount 𝒩 X U ≫ h) ≫ PartialMapClassifier.strength L _ _ ≫
    (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U)

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- On `x`, call `h ι_X` with the count `0`. -/
theorem inl_countTransition : coprod.inl ≫ countTransition 𝒩 hD h =
    lift (𝒩.zeroAt X) (coprod.inl ≫ h) ≫ PartialMapClassifier.strength L _ _ ≫
      (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) := by
  rw [countTransition, comp_lift_assoc, countAt, coprod.inl_desc, forgetCount, coprod.inl_map_assoc,
    Category.id_comp]

/-- From `(k, u)`, call `h ι_U` on `u` with the count `k`. -/
theorem inr_countTransition : coprod.inr ≫ countTransition 𝒩 hD h =
    (𝒩.N ◁ (coprod.inr ≫ h)) ≫ PartialMapClassifier.strength L _ _ ≫
      (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) := by
  rw [countTransition, comp_lift_assoc, countAt, coprod.inr_desc, forgetCount,
    coprod.inr_map_assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, whiskerLeft_fst]
  · rw [lift_snd, whiskerLeft_snd]

/-- A value of `h_count` at a state is the retagged value of `h`. -/
theorem countTransition_value (w : T ⟶ X ⨿ (𝒩.N ⊗ U)) (z : T ⟶ (𝒩.N ⊗ Y) ⨿ (𝒩.N ⊗ U)) :
    w ≫ countTransition 𝒩 hD h = z ≫ (L _).defined ↔ ∃ v : T ⟶ Y ⨿ U,
      (w ≫ forgetCount 𝒩 X U) ≫ h = v ≫ (L (Y ⨿ U)).defined ∧
        lift (w ≫ countAt 𝒩 X U) v ≫ retag 𝒩 Y U = z := by
  have e : w ≫ countTransition 𝒩 hD h =
      (lift (w ≫ countAt 𝒩 X U) ((w ≫ forgetCount 𝒩 X U) ≫ h) ≫
        PartialMapClassifier.strength L _ _) ≫
          (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) := by
    rw [countTransition, comp_lift_assoc, Category.assoc, Category.assoc]
  rw [e, Partial.map_value hD]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value L _ _).mp hp
    rw [lift_fst] at h₁
    rw [lift_snd] at h₂
    refine ⟨p ≫ snd _ _, h₂, ?_⟩
    rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨lift (w ≫ countAt 𝒩 X U) v, (Partial.strength_value L _ _).mpr
      ⟨by rw [lift_fst, lift_fst], by rw [lift_snd, lift_snd, hv]⟩, rfl⟩

end FiniteReturns

/-! ## The histories -/

namespace TraceHistory

open FiniteReturns ListObject

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable {hD : IsDominance ρ σ} {h : X ⨿ U ⟶ (L (Y ⨿ U)).obj}

/-- A return `y` is sent to `(k, y)`. -/
theorem exits_count_iff (w : T ⟶ X ⨿ (𝒩.N ⊗ U)) (m : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    Exits (countTransition 𝒩 hD h) w (lift m y) ↔
      Exits h (w ≫ forgetCount 𝒩 X U) y ∧ m = w ≫ countAt 𝒩 X U := by
  rw [Exits, countTransition_value]
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨rfl, hm⟩ := (retag_inl_iff ρ _ _ _ _).mp hz
    exact ⟨hv, hm⟩
  · rintro ⟨hy, hm⟩
    exact ⟨_, hy, (retag_inl_iff ρ _ _ _ _).mpr ⟨rfl, hm⟩⟩

/-- A continuation `u'` is sent to `(k + 1, u')`. -/
theorem enters_count_iff (w : T ⟶ X ⨿ (𝒩.N ⊗ U)) (m : T ⟶ 𝒩.N) (u : T ⟶ U) :
    Enters (countTransition 𝒩 hD h) w (lift m u) ↔
      Enters h (w ≫ forgetCount 𝒩 X U) u ∧ m = (w ≫ countAt 𝒩 X U) ≫ 𝒩.succ := by
  rw [Enters, countTransition_value]
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨rfl, hm⟩ := (retag_inr_iff ρ _ _ _ _).mp hz
    exact ⟨hv, hm⟩
  · rintro ⟨hy, hm⟩
    exact ⟨_, hy, (retag_inr_iff ρ _ _ _ _).mpr ⟨rfl, hm⟩⟩

omit [Regular C] [MonoidalClosed C] in
theorem inr_countAt (k : T ⟶ 𝒩.N) (u : T ⟶ U) :
    (lift k u ≫ coprod.inr) ≫ countAt 𝒩 X U = k := by
  rw [Category.assoc, countAt, coprod.inr_desc, lift_fst]

omit [Regular C] [MonoidalClosed C] in
theorem inr_forgetCount (k : T ⟶ 𝒩.N) (u : T ⟶ U) :
    (lift k u ≫ coprod.inr) ≫ forgetCount 𝒩 X U = u ≫ coprod.inr := by
  rw [Category.assoc, forgetCount, coprod.inr_map, lift_snd_assoc]

omit [Regular C] [MonoidalClosed C] in
theorem inl_countAt (x : T ⟶ X) : (x ≫ coprod.inl) ≫ countAt 𝒩 X U = 𝒩.zeroAt T := by
  rw [Category.assoc, countAt, coprod.inl_desc, NumeralObject.comp_zeroAt]

omit [Regular C] [MonoidalClosed C] in
theorem inl_forgetCount (x : T ⟶ X) :
    (x ≫ coprod.inl) ≫ forgetCount 𝒩 X U = x ≫ coprod.inl := by
  rw [Category.assoc, forgetCount, coprod.inl_map, Category.id_comp]

/-- **Induction on a path**: a history of `h` from `w` is a history of `h_count`, with the count at
each interface input equal to the initial count plus the number of continuations so far. -/
theorem valid_tag {w : T ⟶ X ⨿ (𝒩.N ⊗ U)} {l : T ⟶ obj ρ 𝒩 U} {y : T ⟶ Y}
    (hl : Valid h (w ≫ forgetCount 𝒩 X U) l y) :
    Valid (countTransition 𝒩 hD h) w (lift (w ≫ countAt 𝒩 X U) l ≫ tagFrom ρ 𝒩 U)
      (lift (lift (w ≫ countAt 𝒩 X U) (l ≫ ListObject.length) ≫ 𝒩.add) y) := by
  let Γ := (X ⨿ (𝒩.N ⊗ U)) ⊗ Y
  let P : Subobject (obj ρ 𝒩 U ⊗ Γ) :=
    validLocus h ((snd _ _ ≫ fst _ _) ≫ forgetCount 𝒩 X U) (fst _ _) (snd _ _ ≫ snd _ _)
  let Q : Subobject (obj ρ 𝒩 U ⊗ Γ) :=
    validLocus (countTransition 𝒩 hD h) (snd _ _ ≫ fst _ _)
      (lift ((snd _ _ ≫ fst _ _) ≫ countAt 𝒩 X U) (fst _ _) ≫ tagFrom ρ 𝒩 U)
      (lift (lift ((snd _ _ ≫ fst _ _) ≫ countAt 𝒩 X U) (fst _ _ ≫ ListObject.length) ≫ 𝒩.add)
        (snd _ _ ≫ snd _ _))
  have hP : ∀ {S : C} (l : S ⟶ obj ρ 𝒩 U) (w : S ⟶ X ⨿ (𝒩.N ⊗ U)) (y : S ⟶ Y),
      P.Factors (lift l (lift w y)) ↔ Valid h (w ≫ forgetCount 𝒩 X U) l y := by
    intro S l w y
    rw [factors_validLocus]
    simp only [← Category.assoc, lift_fst, lift_snd]
  have hQ : ∀ {S : C} (l : S ⟶ obj ρ 𝒩 U) (w : S ⟶ X ⨿ (𝒩.N ⊗ U)) (y : S ⟶ Y),
      Q.Factors (lift l (lift w y)) ↔ Valid (countTransition 𝒩 hD h) w
        (lift (w ≫ countAt 𝒩 X U) l ≫ tagFrom ρ 𝒩 U)
        (lift (lift (w ≫ countAt 𝒩 X U) (l ≫ ListObject.length) ≫ 𝒩.add) y) := by
    intro S l w y
    rw [factors_validLocus]
    simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
  refine (hQ l w y).mp (induction_imp P Q (fun S γ hγ => ?_) (fun S u l ih γ hγ => ?_) l _
    ((hP l w y).mpr hl))
  · obtain ⟨w, y, rfl⟩ := exists_eq_lift γ
    rw [hP, valid_nil] at hγ
    rw [hQ, tagFrom_nil, valid_nil, nil_length, 𝒩.add_zero]
    exact (exits_count_iff _ _ _).mpr ⟨hγ, rfl⟩
  · obtain ⟨w, y, rfl⟩ := exists_eq_lift γ
    rw [hP, valid_cons] at hγ
    rw [hQ, tagFrom_cons, valid_cons]
    refine ⟨(enters_count_iff _ _ _).mpr ⟨hγ.1, rfl⟩, ?_⟩
    have k := (hQ _ _ _).mp (ih (𝟙 S) (lift (lift ((w ≫ countAt 𝒩 X U) ≫ 𝒩.succ) u ≫ coprod.inr) y)
      ((hP _ _ _).mpr (by rw [inr_forgetCount, Category.id_comp]; exact hγ.2)))
    rw [Category.id_comp, inr_countAt] at k
    rwa [cons_length, 𝒩.add_succ, ← 𝒩.succ_add]

/-- **Forgetting the counts gives the original path.** -/
theorem valid_forget {w : T ⟶ X ⨿ (𝒩.N ⊗ U)} {l : T ⟶ obj ρ 𝒩 (𝒩.N ⊗ U)} {z : T ⟶ 𝒩.N ⊗ Y}
    (hl : Valid (countTransition 𝒩 hD h) w l z) :
    Valid h (w ≫ forgetCount 𝒩 X U) (l ≫ map (snd _ _)) (z ≫ snd _ _) := by
  let Γ := (X ⨿ (𝒩.N ⊗ U)) ⊗ (𝒩.N ⊗ Y)
  let P : Subobject (obj ρ 𝒩 (𝒩.N ⊗ U) ⊗ Γ) :=
    validLocus (countTransition 𝒩 hD h) (snd _ _ ≫ fst _ _) (fst _ _) (snd _ _ ≫ snd _ _)
  let Q : Subobject (obj ρ 𝒩 (𝒩.N ⊗ U) ⊗ Γ) :=
    validLocus h ((snd _ _ ≫ fst _ _) ≫ forgetCount 𝒩 X U) (fst _ _ ≫ map (snd _ _))
      ((snd _ _ ≫ snd _ _) ≫ snd _ _)
  have hP : ∀ {S : C} (l : S ⟶ obj ρ 𝒩 (𝒩.N ⊗ U)) (w : S ⟶ X ⨿ (𝒩.N ⊗ U)) (z : S ⟶ 𝒩.N ⊗ Y),
      P.Factors (lift l (lift w z)) ↔ Valid (countTransition 𝒩 hD h) w l z := by
    intro S l w z
    rw [factors_validLocus]
    simp only [← Category.assoc, lift_fst, lift_snd]
  have hQ : ∀ {S : C} (l : S ⟶ obj ρ 𝒩 (𝒩.N ⊗ U)) (w : S ⟶ X ⨿ (𝒩.N ⊗ U)) (z : S ⟶ 𝒩.N ⊗ Y),
      Q.Factors (lift l (lift w z)) ↔
        Valid h (w ≫ forgetCount 𝒩 X U) (l ≫ map (snd _ _)) (z ≫ snd _ _) := by
    intro S l w z
    rw [factors_validLocus]
    simp only [← Category.assoc, lift_fst, lift_snd]
  refine (hQ l w z).mp (induction_imp P Q (fun S γ hγ => ?_) (fun S a l ih γ hγ => ?_) l _
    ((hP l w z).mpr hl))
  · obtain ⟨w, z, rfl⟩ := exists_eq_lift γ
    obtain ⟨m, y, rfl⟩ := exists_eq_lift z
    rw [hP, valid_nil] at hγ
    rw [hQ, nil_map, valid_nil, lift_snd]
    exact ((exits_count_iff _ _ _).mp hγ).1
  · obtain ⟨w, z, rfl⟩ := exists_eq_lift γ
    obtain ⟨m, u, rfl⟩ := exists_eq_lift a
    rw [hP, valid_cons] at hγ
    rw [hQ, cons_map, lift_snd, valid_cons]
    refine ⟨((enters_count_iff _ _ _).mp hγ.1).1, ?_⟩
    have k := (hQ _ _ _).mp (ih (𝟙 S) (lift (lift m u ≫ coprod.inr) z)
      ((hP _ _ _).mpr (by rw [Category.id_comp]; exact hγ.2)))
    rwa [Category.id_comp, inr_forgetCount] at k

/-- **§39: the histories of `h_count`.** They are the histories of `h`. The counts at the interface
inputs are the positions of the continuations, and the returned count is their number. -/
theorem valid_count_iff (w : T ⟶ X ⨿ (𝒩.N ⊗ U)) (l' : T ⟶ obj ρ 𝒩 (𝒩.N ⊗ U)) (m : T ⟶ 𝒩.N)
    (y : T ⟶ Y) : Valid (countTransition 𝒩 hD h) w l' (lift m y) ↔ ∃ l : T ⟶ obj ρ 𝒩 U,
      Valid h (w ≫ forgetCount 𝒩 X U) l y ∧ l' = lift (w ≫ countAt 𝒩 X U) l ≫ tagFrom ρ 𝒩 U ∧
        m = lift (w ≫ countAt 𝒩 X U) (l ≫ ListObject.length) ≫ 𝒩.add := by
  constructor
  · intro hl
    have hl' := valid_forget hl
    rw [lift_snd] at hl'
    obtain ⟨e₁, e₂⟩ := valid_unique hl (valid_tag (hD := hD) hl')
    have e₃ := congrArg (· ≫ fst _ _) e₂
    simp only [lift_fst] at e₃
    exact ⟨_, hl', e₁, e₃⟩
  · rintro ⟨l, hl, rfl, rfl⟩
    exact valid_tag hl

/-- At an external input the counts are `1, …, n`, and the returned count is the number `n` of
continuations. -/
theorem valid_count_inl_iff (x : T ⟶ X) (l' : T ⟶ obj ρ 𝒩 (𝒩.N ⊗ U)) (m : T ⟶ 𝒩.N)
    (y : T ⟶ Y) : Valid (countTransition 𝒩 hD h) (x ≫ coprod.inl) l' (lift m y) ↔
      ∃ l : T ⟶ obj ρ 𝒩 U, Valid h (x ≫ coprod.inl) l y ∧
        l' = lift (𝒩.zeroAt T) l ≫ tagFrom ρ 𝒩 U ∧ m = l ≫ ListObject.length := by
  rw [valid_count_iff, inl_countAt, inl_forgetCount]
  simp only [𝒩.zero_add]

end TraceHistory

/-! ## The trace -/

namespace FiniteReturns

open TraceHistory

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- **§39: `Tr(h_count)` is the counted trace `x ↦ (ℓ_h(x), y)`.** -/
theorem countTransition_trace :
    traceMap hD hb hN (countTransition 𝒩 hD h) = countedTrace 𝒩 hD hb hN h :=
  PartialMapClassifier.hom_ext _ fun x z => by
    obtain ⟨m, y, rfl⟩ := exists_eq_lift z
    rw [traceMap_iff, countedTrace_value, pathMap_value]
    simp only [valid_count_inl_iff]
    constructor
    · rintro ⟨_, l, hl, -, hm⟩
      exact ⟨l, hl, hm.symm⟩
    · rintro ⟨l, hl, hm⟩
      exact ⟨_, l, hl, rfl, hm.symm⟩

/-- The trace of `h_count` has the value `(ℓ_h(x), y)` when the trace of `h` has the value `y`. -/
theorem countTransition_trace_value (x : T ⟶ (Partial.extent (traceMap hD hb hN h) : C))
    (y : T ⟶ Y) (hy : (x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫ traceMap hD hb hN h =
      y ≫ (L Y).defined) :
    (x ≫ (Partial.extent (traceMap hD hb hN h)).arrow) ≫
        traceMap hD hb hN (countTransition 𝒩 hD h) =
      lift (x ≫ passages hD hb hN h) y ≫ (L (𝒩.N ⊗ Y)).defined := by
  rw [countTransition_trace, countedTrace_value]
  obtain ⟨y', hy'⟩ := (passages_iff hD hb hN h x _).mp rfl
  have k := (traceMap_iff_pathMap hD hb h hN _ y').mpr ⟨_, hy'⟩
  rwa [(cancel_mono _).mp (hy.symm.trans k)]

/-- **`LΣ(π₂) Tr(h_count) = Tr(h)`.** -/
theorem countTransition_forget : traceMap hD hb hN (countTransition 𝒩 hD h) ≫
    (PartialMapClassifier.liftingFunctor hD L).map (snd _ _) = traceMap hD hb hN h := by
  rw [countTransition_trace, countedTrace_forget]

/-- The trace of `h_count` has exactly the domain of the trace of `h`. -/
theorem countTransition_extent : Partial.extent (traceMap hD hb hN (countTransition 𝒩 hD h)) =
    Partial.extent (traceMap hD hb hN h) := by
  refine eq_of_holds fun T x => ?_
  rw [← countTransition_forget hD hb hN h, Partial.factors_extent, Partial.factors_extent]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z ≫ snd _ _, by rw [← Category.assoc, Partial.map_value hD]; exact ⟨z, hz, rfl⟩⟩
  · rintro ⟨y, hy⟩
    rw [← Category.assoc, Partial.map_value hD] at hy
    obtain ⟨z, hz, -⟩ := hy
    exact ⟨z, hz⟩

/-! ### Iteration -/

variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- **§39, for `h = [f, f]`**: the trace returns `(n, y)` at `x` exactly when `f` returns `y` from
`x` after `n` updates. -/
theorem countTransition_copair (x : T ⟶ X) (n : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    x ≫ traceMap hD hb hN (countTransition 𝒩 hD (coprod.desc f f)) =
        lift n y ≫ (L (𝒩.N ⊗ Y)).defined ↔ ReturnsIn L 𝒩 f n x y := by
  rw [countTransition_trace, countedTrace_value, pathMap_value, returnsIn_iff_valid]

/-- **§39, for `h = [f, f]`**: forgetting the count gives the iteration `f‡`. -/
theorem countTransition_copair_forget :
    traceMap hD hb hN (countTransition 𝒩 hD (coprod.desc f f)) ≫
      (PartialMapClassifier.liftingFunctor hD L).map (snd _ _) = iterate hD hb hN f := by
  rw [countTransition_forget, traceMap_copair]

/-! ### Families of transitions -/

section Families

/-- The transition `h_count` for a family `g : Γ × (X + U) → LΣ(Y + U)`. -/
def countFamily (𝒩 : NumeralObject C) (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    Γ ⊗ (X ⨿ (𝒩.N ⊗ U)) ⟶ (L ((𝒩.N ⊗ Y) ⨿ (𝒩.N ⊗ U))).obj :=
  lift (snd _ _ ≫ countAt 𝒩 X U) (Γ ◁ forgetCount 𝒩 X U ≫ g) ≫
    PartialMapClassifier.strength L _ _ ≫ (PartialMapClassifier.liftingFunctor hD L).map
      (retag 𝒩 Y U)

/-- The construction commutes with substitution in the parameter. -/
theorem countFamily_substitute (u : Δ ⟶ Γ) (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    u ▷ _ ≫ countFamily hD 𝒩 g = countFamily hD 𝒩 (u ▷ _ ≫ g) := by
  rw [countFamily, comp_lift_assoc, whiskerRight_snd_assoc, ← whisker_exchange_assoc, countFamily]

/-- For a constant family this is `h_count`. -/
theorem countFamily_const : countFamily hD 𝒩 (snd Γ (X ⨿ U) ≫ h) =
    snd _ _ ≫ countTransition 𝒩 hD h := by
  rw [countFamily, countTransition, comp_lift_assoc, whiskerLeft_snd_assoc]

theorem remember_value (k : Γ ⊗ Z ⟶ (L (Y ⨿ U)).obj) (p : T ⟶ Γ ⊗ Z)
    (v : T ⟶ Y ⨿ (Γ ⊗ U)) : p ≫ remember hD k = v ≫ (L _).defined ↔ ∃ w : T ⟶ Y ⨿ U,
      p ≫ k = w ≫ (L (Y ⨿ U)).defined ∧ lift (p ≫ fst _ _) w ≫ carry Γ Y U = v := by
  rw [remember, ← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h₁, h₂⟩ := (PartialMapClassifier.pairWith_value L _ _ _ _).mp hw
    exact ⟨w ≫ snd _ _, h₂, by rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨lift (p ≫ fst _ _) w, (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_fst], by rw [lift_snd, hw]⟩, rfl⟩

omit h in
theorem counted_value (c : Z ⟶ 𝒩.N) (k : Z ⟶ (L (Y ⨿ U)).obj) (p : T ⟶ Z)
    (z : T ⟶ (𝒩.N ⊗ Y) ⨿ (𝒩.N ⊗ U)) :
    p ≫ lift c k ≫ PartialMapClassifier.strength L _ _ ≫
        (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) = z ≫ (L _).defined ↔
      ∃ w : T ⟶ Y ⨿ U, p ≫ k = w ≫ (L (Y ⨿ U)).defined ∧
        lift (p ≫ c) w ≫ retag 𝒩 Y U = z := by
  rw [comp_lift_assoc, ← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value L _ _).mp hq
    rw [lift_fst] at h₁
    rw [lift_snd] at h₂
    exact ⟨q ≫ snd _ _, h₂, by rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨lift (p ≫ c) w, (Partial.strength_value L _ _).mpr
      ⟨by rw [lift_fst, lift_fst], by rw [lift_snd, lift_snd, hw]⟩, rfl⟩

omit h in
/-- Counting commutes with a change of the presentation of the values. -/
theorem counted_natural {W V : C} (c : Z ⟶ 𝒩.N) (k : Z ⟶ (L W).obj) (s : W ⟶ Y ⨿ U)
    (t : 𝒩.N ⊗ W ⟶ V) (s' : V ⟶ (𝒩.N ⊗ Y) ⨿ (𝒩.N ⊗ U)) (e : t ≫ s' = 𝒩.N ◁ s ≫ retag 𝒩 Y U) :
    (lift c k ≫ PartialMapClassifier.strength L 𝒩.N W ≫
      (PartialMapClassifier.liftingFunctor hD L).map t) ≫
        (PartialMapClassifier.liftingFunctor hD L).map s' =
      lift c (k ≫ (PartialMapClassifier.liftingFunctor hD L).map s) ≫
        PartialMapClassifier.strength L 𝒩.N (Y ⨿ U) ≫
          (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) := by
  have e₂ := PartialMapClassifier.pairWith_natural hD L c k (𝟙 𝒩.N) s
  rw [PartialMapClassifier.pairWith, PartialMapClassifier.pairWith, id_tensorHom,
    Category.assoc, Category.comp_id] at e₂
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, e, Functor.map_comp, reassoc_of% e₂]

/-- `(k, (γ, u)) ↦ (γ, (k, u))`. -/
abbrev exchange (𝒩 : NumeralObject C) (Γ U : C) : 𝒩.N ⊗ (Γ ⊗ U) ⟶ Γ ⊗ (𝒩.N ⊗ U) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

variable (ρ) in
include ρ in
theorem carry_retag (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) (w : T ⟶ Y ⨿ U) :
    lift γ (lift n w ≫ retag 𝒩 Y U) ≫ carry Γ (𝒩.N ⊗ Y) (𝒩.N ⊗ U) =
      (lift n (lift γ w ≫ carry Γ Y U) ≫ retag 𝒩 Y (Γ ⊗ U)) ≫
        coprod.map (𝟙 _) (exchange 𝒩 Γ U) := by
  refine (coprod_isDisjointUnion ρ Y U).hom_ext_cases w (fun S e y hy => ?_)
    (fun S e u hu => ?_)
  · simp only [← Category.assoc, comp_lift, hy]
    rw [retag_inl, carry, lift_inl_casesOn, lift_snd_assoc, carry, lift_inl_casesOn,
      lift_snd_assoc, retag_inl, Category.assoc, coprod.inl_map, Category.id_comp]
  · simp only [← Category.assoc, comp_lift, hu]
    rw [retag_inr, carry, lift_inr_casesOn, carry, lift_inr_casesOn, retag_inr,
      Category.assoc _ coprod.inr (coprod.map _ _), coprod.inr_map, ← Category.assoc,
      comp_lift, comp_lift, lift_snd_assoc, lift_fst, lift_fst, lift_snd_assoc, lift_snd]

/-- Counting commutes with carrying a parameter. -/
theorem remember_counted (c : Γ ⊗ Z ⟶ 𝒩.N) (k : Γ ⊗ Z ⟶ (L (Y ⨿ U)).obj) :
    remember hD (lift c k ≫ PartialMapClassifier.strength L _ _ ≫
      (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U)) =
    (lift c (remember hD k) ≫ PartialMapClassifier.strength L _ _ ≫
      (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y (Γ ⊗ U))) ≫
        (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 _) (exchange 𝒩 Γ U)) := by
  refine PartialMapClassifier.hom_ext _ fun p v => ?_
  rw [remember_value, ← Category.assoc p _ ((PartialMapClassifier.liftingFunctor hD L).map
    (coprod.map _ _)), Partial.map_value hD]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (counted_value hD c k p z).mp hz
    exact ⟨_, (counted_value hD c (remember hD k) p _).mpr
      ⟨_, (remember_value hD k p _).mpr ⟨w, hw, rfl⟩, rfl⟩, carry_retag ρ _ _ _⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (counted_value hD c (remember hD k) p z).mp hz
    obtain ⟨w, hw, rfl⟩ := (remember_value hD k p v).mp hv
    exact ⟨_, (counted_value hD c k p _).mpr ⟨w, hw, rfl⟩, carry_retag ρ _ _ _⟩

/-- The family of the transitions `h_count`, with the parameter carried along, is `h_count` of the
carried family. -/
theorem feedbackParametrized_count (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    coprod.map (𝟙 _) (exchange 𝒩 Γ U) ≫ feedbackParametrized hD (countFamily hD 𝒩 g) =
      countTransition 𝒩 hD (feedbackParametrized hD g) ≫
        (PartialMapClassifier.liftingFunctor hD L).map
          (coprod.map (𝟙 _) (exchange 𝒩 Γ U)) := by
  refine coprod.hom_ext ?_ ?_
  · have e : Γ ◁ coprod.inl ≫ countFamily hD 𝒩 g =
        lift (𝒩.zeroAt _) (Γ ◁ coprod.inl ≫ g) ≫ PartialMapClassifier.strength L _ _ ≫
          (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) := by
      rw [countFamily, comp_lift_assoc, whiskerLeft_snd_assoc, countAt, coprod.inl_desc,
        NumeralObject.comp_zeroAt, ← Category.assoc (Γ ◁ coprod.inl), ← whiskerLeft_comp,
        forgetCount, coprod.inl_map, Category.id_comp]
    rw [coprod.inl_map_assoc, Category.id_comp, feedbackParametrized, coprod.inl_desc, e,
      remember_counted, ← Category.assoc coprod.inl, inl_countTransition,
      feedbackParametrized, coprod.inl_desc]
  · have e : exchange 𝒩 Γ U ≫ remember hD (Γ ◁ coprod.inr ≫ countFamily hD 𝒩 g) =
        (lift (fst _ _) (snd _ _ ≫ remember hD (Γ ◁ coprod.inr ≫ g)) ≫
          PartialMapClassifier.strength L _ _ ≫ (PartialMapClassifier.liftingFunctor hD L).map
            (retag 𝒩 Y (Γ ⊗ U))) ≫ (PartialMapClassifier.liftingFunctor hD L).map
              (coprod.map (𝟙 _) (exchange 𝒩 Γ U)) := by
      have hr : exchange 𝒩 Γ U ≫ remember hD (Γ ◁ snd _ _ ≫ Γ ◁ coprod.inr ≫ g) =
          snd _ _ ≫ remember hD (Γ ◁ coprod.inr ≫ g) := by
        refine PartialMapClassifier.hom_ext _ fun p v => ?_
        rw [← Category.assoc p, ← Category.assoc p, remember_value, remember_value]
        have e₂ : (p ≫ exchange 𝒩 Γ U) ≫ Γ ◁ snd 𝒩.N U = p ≫ snd _ _ := by
          rw [Category.assoc]
          congr 1
          exact CartesianMonoidalCategory.hom_ext _ _
            (by rw [Category.assoc, whiskerLeft_fst, lift_fst])
            (by rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd])
        have e₃ : (p ≫ exchange 𝒩 Γ U) ≫ fst _ _ = (p ≫ snd _ _) ≫ fst _ _ := by
          rw [Category.assoc, lift_fst, Category.assoc]
        rw [e₃, ← Category.assoc _ (Γ ◁ snd _ _), e₂]
      have e₁ : Γ ◁ coprod.inr ≫ countFamily hD 𝒩 g =
          lift (snd _ _ ≫ fst _ _) (Γ ◁ snd _ _ ≫ Γ ◁ coprod.inr ≫ g) ≫
            PartialMapClassifier.strength L _ _ ≫
              (PartialMapClassifier.liftingFunctor hD L).map (retag 𝒩 Y U) := by
        rw [countFamily, comp_lift_assoc, whiskerLeft_snd_assoc, countAt, coprod.inr_desc,
          ← Category.assoc (Γ ◁ coprod.inr), ← whiskerLeft_comp, forgetCount, coprod.inr_map,
          whiskerLeft_comp, Category.assoc]
      rw [e₁, remember_counted, ← Category.assoc, comp_lift_assoc, lift_snd_assoc, lift_fst]
      rw [← hr]
    rw [coprod.inr_map_assoc, feedbackParametrized, coprod.inr_desc, e, ← Category.assoc coprod.inr,
      inr_countTransition, feedbackParametrized, coprod.inr_desc]
    congr 2
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, whiskerLeft_fst])
      (by rw [lift_snd, whiskerLeft_snd])

/-- **§39, with a parameter.** The trace of the family `h_count` is the counted trace of the
family. -/
theorem traceFamily_count (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    traceFamily 𝒩 hD hb (countFamily hD 𝒩 g) hN =
      countedTrace 𝒩 hD hb hN (feedbackParametrized hD g) := by
  rw [← countTransition_trace, ← traceMap_uniform 𝒩 hD hb hN (feedbackParametrized_count hD g),
    Category.id_comp, traceFamily]

/-- **§39, with a parameter.** Forgetting the count gives the trace of the family. -/
theorem traceFamily_count_forget (g : Γ ⊗ (X ⨿ U) ⟶ (L (Y ⨿ U)).obj) :
    traceFamily 𝒩 hD hb (countFamily hD 𝒩 g) hN ≫
      (PartialMapClassifier.liftingFunctor hD L).map (snd _ _) = traceFamily 𝒩 hD hb g hN := by
  rw [traceFamily_count, countedTrace_forget, traceFamily]

end Families

end FiniteReturns

end EffectiveDomainTheory
