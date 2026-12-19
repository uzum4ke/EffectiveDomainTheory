import EffectiveDomainTheory.ListObjects

/-!
# Case distinction, recursion and search on the numerals

The constructions of §6.6 use a few elementary operations of intuitionistic arithmetic. They are
internal: each is stated at every generalized element, and stable under substitution.

* **Negation and cases.** `Truth.neg ρ P` is `¬P`. For a decidable `P` there is the arrow
  `if P then f else g` (`Truth.cond`), determined by its two equations and stable under
  substitution (`Truth.comp_cond`).
* **Primitive recursion with parameters** (`NumeralObject.recP`).
* **The order of the numerals is total** (`NumeralObject.total_cases`), in the form
  `m = d + n` or `n = d + m`, and trichotomous (`NumeralObject.trichotomy`).
* **Least-index search** (`NumeralObject.least`). If `P ⊆ N × Γ` is decidable and
  `∃n. P(n, γ)` for every `γ`, there is an arrow `Γ → N` with the least such `n`. The relation
  "`n` is the least index" is total and functional, so the arrow exists by unique choice; no
  choice principle is used (Lemma 6.34).
* **Pairs are enumerated by numerals** (`NumeralObject.walk`, `NumeralObject.walk_surjective`):
  the walk along the diagonals is a regular epimorphism `N ↠ N × N`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X Y Z Γ Δ : C}

/-! ## Negation and definition by cases -/

namespace Truth

variable (ρ) in
/-- `¬P`. -/
def neg (P : Subobject Γ) : Subobject Γ := implies ρ P (falsum ρ Γ)

theorem holds_neg (P : Subobject Γ) (x : T ⟶ Γ) :
    (neg ρ P).Factors x ↔ ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → Degenerate ρ S := by
  rw [neg, holds_implies]
  simp only [holds_falsum]

theorem pull_neg (f : Δ ⟶ Γ) (P : Subobject Γ) : pull f (neg ρ P) = neg ρ (pull f P) :=
  eq_of_holds fun T x => by simp only [holds_pull, holds_neg, Category.assoc]

theorem IsDecidable.neg {P : Subobject Γ} (h : IsDecidable ρ P) : IsDecidable ρ (neg ρ P) :=
  h.implies isDecidable_falsum

/-- Degeneracy is local. -/
theorem Degenerate.of_locally (h : Locally T (fun S _ => Degenerate ρ S)) : Degenerate ρ T := by
  obtain ⟨S, q, hq, h⟩ := h
  exact Degenerate.of_cover q h

/-- A contradiction. -/
theorem degenerate_of_neg {P : Subobject Γ} {x : T ⟶ Γ} (h : (Truth.neg ρ P).Factors x)
    (hP : P.Factors x) : Degenerate ρ T :=
  (holds_neg ..).mp h (𝟙 T) (by rwa [Category.id_comp])

/-- Case distinction on a decidable predicate, for a predicate of another context. -/
theorem IsDecidable.by_cases {P : Subobject Γ} (h : IsDecidable ρ P) (x : T ⟶ Γ)
    {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → R.Factors (e ≫ w))
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T), (Truth.neg ρ P).Factors (e ≫ x) → R.Factors (e ≫ w)) :
    R.Factors w := by
  have k := h.cases x (IndexedLogic.pull w R) (fun S e he => (holds_pull ..).mpr (h₁ e he))
    (fun S e he => (holds_pull ..).mpr (h₀ e ((holds_neg ..).mpr he)))
  rwa [holds_pull, Category.id_comp] at k

/-- Case distinction in the proof of an equation. -/
theorem IsDecidable.hom_ext {P : Subobject Γ} (h : IsDecidable ρ P) (x : T ⟶ Γ) {f g : T ⟶ X}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → e ≫ f = e ≫ g)
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T), (Truth.neg ρ P).Factors (e ≫ x) → e ≫ f = e ≫ g) : f = g :=
  (factors_graph_id f g).mp (h.by_cases x
    (fun S e he => by rw [comp_lift]; exact (factors_graph_id _ _).mpr (h₁ e he))
    (fun S e he => by rw [comp_lift]; exact (factors_graph_id _ _).mpr (h₀ e he)))

/-- Case distinction in the proof of a local existence statement. -/
theorem IsDecidable.locally_cases {P : Subobject Γ} (h : IsDecidable ρ P) (x : T ⟶ Γ)
    (F : Subobject (X ⊗ Δ)) (w : T ⟶ Δ)
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) →
      Locally S (fun V d => ∃ a : V ⟶ X, F.Factors (lift a (d ≫ e ≫ w))))
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T), (Truth.neg ρ P).Factors (e ≫ x) →
      Locally S (fun V d => ∃ a : V ⟶ X, F.Factors (lift a (d ≫ e ≫ w)))) :
    Locally T (fun S e => ∃ a : S ⟶ X, F.Factors (lift a (e ≫ w))) :=
  (holds_existsOn F w).mp (h.by_cases x
    (fun _ e he => (holds_existsOn F _).mpr (h₁ e he))
    (fun _ e he => (holds_existsOn F _).mpr (h₀ e he)))

section Cond

variable {P : Subobject Γ}

private def condRel (ρ : SubobjectRepresentableBy Ω) (P : Subobject Γ) (f g : Γ ⟶ X) :
    Subobject (X ⊗ Γ) :=
  implies ρ (pull (snd _ _) P) (pull (lift (fst _ _) (snd _ _ ≫ f)) (graph (𝟙 X))) ⊓
    implies ρ (pull (snd _ _) (neg ρ P)) (pull (lift (fst _ _) (snd _ _ ≫ g)) (graph (𝟙 X)))

private theorem holds_condRel (f g : Γ ⟶ X) (a : T ⟶ X) (x : T ⟶ Γ) :
    (condRel ρ P f g).Factors (lift a x) ↔
      (∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → e ≫ a = e ≫ x ≫ f) ∧
      (∀ ⦃S : C⦄ (e : S ⟶ T), (neg ρ P).Factors (e ≫ x) → e ≫ a = e ≫ x ≫ g) := by
  simp only [condRel, holds_inf, holds_implies, holds_pull, comp_lift, lift_fst, lift_snd,
    lift_snd_assoc, factors_graph_id, Category.assoc]

private theorem exists_cond (hP : IsDecidable ρ P) (f g : Γ ⟶ X) :
    ∃ h : Γ ⟶ X, (condRel ρ P f g).Factors (lift h (𝟙 Γ)) := by
  refine exists_of_locally_unique _ (𝟙 Γ) (fun _ e z z' h h' => ?_) ?_
  · rw [holds_condRel] at h h'
    exact hP.hom_ext (e ≫ 𝟙 Γ) (fun V d hd => (h.1 d hd).trans (h'.1 d hd).symm)
      (fun V d hd => (h.2 d hd).trans (h'.2 d hd).symm)
  · refine hP.locally_cases (𝟙 Γ) _ _ (fun S e he => Locally.here ⟨e ≫ f, ?_⟩)
      (fun S e he => Locally.here ⟨e ≫ g, ?_⟩)
    · rw [holds_condRel]
      refine ⟨fun V d _ => by simp only [Category.id_comp, Category.assoc], fun V d hd => ?_⟩
      rw [Category.id_comp] at hd
      have hdeg := degenerate_of_neg hd (holds_precomp he d)
      exact FiniteSums.eq_of_degenerate hdeg _ _
    · rw [holds_condRel]
      refine ⟨fun V d hd => ?_, fun V d _ => by simp only [Category.id_comp, Category.assoc]⟩
      rw [Category.id_comp] at hd
      have hdeg := degenerate_of_neg (holds_precomp he d) hd
      exact FiniteSums.eq_of_degenerate hdeg _ _

/-- `if P then f else g`, for a decidable predicate `P` of the context. -/
def cond (hP : IsDecidable ρ P) (f g : Γ ⟶ X) : Γ ⟶ X := (exists_cond hP f g).choose

theorem cond_pos (hP : IsDecidable ρ P) (f g : Γ ⟶ X) {x : T ⟶ Γ} (h : P.Factors x) :
    x ≫ cond hP f g = x ≫ f := by
  have k := ((holds_condRel f g _ _).mp (exists_cond hP f g).choose_spec).1 x
    (by rwa [Category.comp_id])
  rwa [Category.id_comp] at k

theorem cond_neg (hP : IsDecidable ρ P) (f g : Γ ⟶ X) {x : T ⟶ Γ}
    (h : (neg ρ P).Factors x) : x ≫ cond hP f g = x ≫ g := by
  have k := ((holds_condRel f g _ _).mp (exists_cond hP f g).choose_spec).2 x
    (by rwa [Category.comp_id])
  rwa [Category.id_comp] at k

/-- Definition by cases is stable under substitution. -/
theorem comp_cond (hP : IsDecidable ρ P) (f g : Γ ⟶ X) (e : Δ ⟶ Γ) :
    e ≫ cond hP f g = cond (hP.pull e) (e ≫ f) (e ≫ g) :=
  hP.hom_ext e
    (fun S d hd => by
      rw [cond_pos (hP.pull e) _ _ ((holds_pull ..).mpr hd), ← Category.assoc, ← Category.assoc,
        cond_pos hP _ _ hd])
    (fun S d hd => by
      rw [cond_neg (hP.pull e) _ _ (by rw [← pull_neg]; exact (holds_pull ..).mpr hd),
        ← Category.assoc, ← Category.assoc, cond_neg hP _ _ hd])

end Cond

end Truth

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## Recursion with parameters -/

private def recState (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) : 𝒩.N ⊗ Γ ⟶ (𝒩.N ⊗ Γ) ⊗ X :=
  𝒩.iter (lift (lift (𝒩.zeroAt Γ) (𝟙 Γ)) z)
    (lift (lift (fst _ _ ≫ fst _ _ ≫ 𝒩.succ) (fst _ _ ≫ snd _ _)) s)

omit [Regular C] in
private theorem recState_fst (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    lift n γ ≫ 𝒩.recState z s ≫ fst _ _ = lift n γ := by
  have h : 𝒩.recState z s ≫ fst _ _ = 𝟙 (𝒩.N ⊗ Γ) := by
    have e₁ := 𝒩.iter_unique (lift (𝒩.zeroAt Γ) (𝟙 Γ))
      (lift (fst 𝒩.N Γ ≫ 𝒩.succ) (snd 𝒩.N Γ)) (𝒩.recState z s ≫ fst _ _)
      (fun T γ => by rw [recState, ← Category.assoc, iter_zero, Category.assoc, lift_fst])
      (fun T n γ => by
        rw [recState, ← Category.assoc, iter_succ]
        simp only [Category.assoc, lift_fst, comp_lift])
    have e₂ := 𝒩.iter_unique (lift (𝒩.zeroAt Γ) (𝟙 Γ))
      (lift (fst 𝒩.N Γ ≫ 𝒩.succ) (snd 𝒩.N Γ)) (𝟙 _)
      (fun T γ => by rw [Category.comp_id, comp_lift, comp_zeroAt, Category.comp_id])
      (fun T n γ => by
        rw [Category.comp_id, Category.id_comp, comp_lift, lift_fst_assoc, lift_snd])
    exact e₁.trans e₂.symm
  rw [h, Category.comp_id]

/-- **Primitive recursion with parameters**: `0 ↦ z(γ)`, `n + 1 ↦ s(n, γ, f(n, γ))`. -/
def recP (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) : 𝒩.N ⊗ Γ ⟶ X := 𝒩.recState z s ≫ snd _ _

omit [Regular C] in
theorem recP_zero (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) (γ : T ⟶ Γ) :
    lift (𝒩.zeroAt T) γ ≫ 𝒩.recP z s = γ ≫ z := by
  rw [recP, recState, ← Category.assoc, iter_zero, Category.assoc, lift_snd]

omit [Regular C] in
theorem recP_succ (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    lift (n ≫ 𝒩.succ) γ ≫ 𝒩.recP z s = lift (lift n γ) (lift n γ ≫ 𝒩.recP z s) ≫ s := by
  have h : lift n γ ≫ 𝒩.recState z s = lift (lift n γ) (lift n γ ≫ 𝒩.recP z s) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, recState_fst, lift_fst]
    · rw [Category.assoc, lift_snd, recP]
  rw [← h, recP, recState, ← Category.assoc, iter_succ]
  simp only [Category.assoc, lift_snd]

theorem recP_unique (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) (h : 𝒩.N ⊗ Γ ⟶ X)
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift (𝒩.zeroAt T) γ ≫ h = γ ≫ z)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      lift (n ≫ 𝒩.succ) γ ≫ h = lift (lift n γ) (lift n γ ≫ h) ≫ s) : h = 𝒩.recP z s :=
  hom_ext_lift fun _ n γ => 𝒩.induction_eq
    (fun _ γ => (h0 γ).trans (𝒩.recP_zero z s γ).symm)
    (fun _ n γ ih => by rw [hs, recP_succ, ih]) n γ

/-- Recursion is stable under substitution of the parameter. -/
theorem whiskerLeft_recP (z : Γ ⟶ X) (s : (𝒩.N ⊗ Γ) ⊗ X ⟶ X) (e : Δ ⟶ Γ) :
    𝒩.N ◁ e ≫ 𝒩.recP z s = 𝒩.recP (e ≫ z) ((𝒩.N ◁ e) ▷ X ≫ s) :=
  𝒩.recP_unique _ _ _
    (fun T γ => by rw [← Category.assoc, lift_whiskerLeft, recP_zero, Category.assoc])
    (fun T n γ => by
      simp only [← Category.assoc, lift_whiskerLeft, lift_whiskerRight]
      rw [recP_succ])

/-! ## The order of the numerals -/

section Order

variable {𝒩}

variable (ρ) in
include ρ in
/-- Every numeral is `0` or a successor, as an elimination into a predicate. -/
theorem zero_or_succ (n : T ⟶ 𝒩.N) {R : Subobject Δ} {w : T ⟶ Δ}
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ n = 𝒩.zeroAt S → R.Factors (e ≫ w))
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N), e ≫ n = k ≫ 𝒩.succ → R.Factors (e ≫ w)) :
    R.Factors w := by
  let A : Subobject (𝒩.N ⊗ T) :=
    implies ρ (pull (lift (fst _ _) (snd _ _ ≫ n)) (graph (𝟙 𝒩.N))) (pull (snd _ _ ≫ w) R)
  have hA : ∀ {S : C} (m : S ⟶ 𝒩.N) (t : S ⟶ T), A.Factors (lift m t) ↔
      ∀ ⦃V : C⦄ (e : V ⟶ S), e ≫ m = e ≫ t ≫ n → R.Factors (e ≫ t ≫ w) := by
    intro S m t
    simp only [A, holds_implies, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
      factors_graph_id, Category.assoc]
  have k := (hA n (𝟙 T)).mp (𝒩.induction A
    (fun S t => (hA _ t).mpr fun V e he => by
      rw [comp_zeroAt, ← Category.assoc] at he
      rw [← Category.assoc]
      exact h0 (e ≫ t) he.symm)
    (fun S m t _ => (hA _ t).mpr fun V e he => by
      rw [← Category.assoc, ← Category.assoc] at he
      rw [← Category.assoc]
      exact hs (e ≫ t) (e ≫ m) he.symm) n (𝟙 T)) (𝟙 T) (by simp only [Category.id_comp])
  simpa only [Category.id_comp] using k

variable (ρ 𝒩) in
private def comparable : Subobject (𝒩.N ⊗ 𝒩.N) :=
  Truth.disj ρ (existsOn 𝒩.N (pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add)
      (snd _ _ ≫ snd _ _)) (graph (𝟙 𝒩.N))))
    (existsOn 𝒩.N (pull (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ 𝒩.add)
      (snd _ _ ≫ fst _ _)) (graph (𝟙 𝒩.N))))

private theorem comparable_left {m n d : T ⟶ 𝒩.N} (h : lift d m ≫ 𝒩.add = n) :
    (comparable ρ 𝒩).Factors (lift m n) := by
  refine Truth.disj_inl _ ((holds_existsOn ..).mpr (Locally.here ⟨d, ?_⟩))
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc,
    lift_snd, factors_graph_id, Category.id_comp, h]

private theorem comparable_right {m n d : T ⟶ 𝒩.N} (h : lift d n ≫ 𝒩.add = m) :
    (comparable ρ 𝒩).Factors (lift m n) := by
  refine Truth.disj_inr _ ((holds_existsOn ..).mpr (Locally.here ⟨d, ?_⟩))
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc,
    lift_snd, factors_graph_id, Category.id_comp, h]

private theorem comparable_cases {m n : T ⟶ 𝒩.N} (h : (comparable ρ 𝒩).Factors (lift m n))
    {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (d : S ⟶ 𝒩.N), lift d (e ≫ m) ≫ 𝒩.add = e ≫ n →
      R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (d : S ⟶ 𝒩.N), lift d (e ≫ n) ≫ 𝒩.add = e ≫ m →
      R.Factors (e ≫ w)) : R.Factors w := by
  refine FiniteSums.disj_cases h (fun S e he => ?_) (fun S e he => ?_)
  · obtain ⟨V, q, hq, d, hd⟩ := (holds_existsOn ..).mp he
    simp only [holds_pull, comp_lift, lift_fst, lift_snd, factors_graph_id,
      ← Category.assoc] at hd
    refine holds_of_cover q ?_
    rw [← Category.assoc]
    exact h₁ (q ≫ e) d hd
  · obtain ⟨V, q, hq, d, hd⟩ := (holds_existsOn ..).mp he
    simp only [holds_pull, comp_lift, lift_fst, lift_snd, factors_graph_id,
      ← Category.assoc] at hd
    refine holds_of_cover q ?_
    rw [← Category.assoc]
    exact h₂ (q ≫ e) d hd

variable (ρ) in
include ρ in
/-- **The order of the numerals is total**: `n = d + m` or `m = d + n`. -/
theorem total_cases (m n : T ⟶ 𝒩.N) {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (d : S ⟶ 𝒩.N), lift d (e ≫ m) ≫ 𝒩.add = e ≫ n →
      R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (d : S ⟶ 𝒩.N), lift d (e ≫ n) ≫ 𝒩.add = e ≫ m →
      R.Factors (e ≫ w)) : R.Factors w := by
  refine comparable_cases (ρ := ρ) (𝒩.induction (comparable ρ 𝒩)
    (fun S n => comparable_left (𝒩.add_zero n)) (fun S m n ih => ?_) m n) h₁ h₂
  refine comparable_cases ih (fun V e d hd => ?_) (fun V e d hd => ?_)
  · refine zero_or_succ ρ d (fun W c hc => ?_) (fun W c k hk => ?_)
    · have h := congrArg (c ≫ ·) hd
      simp only [comp_lift_assoc, hc, zero_add] at h
      simp only [comp_lift]
      refine comparable_right (d := 𝒩.zeroAt W ≫ 𝒩.succ) ?_
      rw [succ_add, zero_add, ← h]
      simp only [Category.assoc]
    · have h := congrArg (c ≫ ·) hd
      simp only [comp_lift_assoc, hk, succ_add] at h
      simp only [comp_lift]
      refine comparable_left (d := k) ?_
      rw [← h, ← Category.assoc, ← Category.assoc, add_succ]
      simp only [Category.assoc]
  · rw [comp_lift]
    refine comparable_right (d := d ≫ 𝒩.succ) ?_
    rw [succ_add, hd, Category.assoc]

variable (ρ) in
include ρ in
/-- Trichotomy. -/
theorem trichotomy (m n : T ⟶ 𝒩.N) {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ m) (e ≫ n)) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ m = e ≫ n → R.Factors (e ≫ w))
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ n) (e ≫ m)) → R.Factors (e ≫ w)) :
    R.Factors w := by
  have key : ∀ {a b : T ⟶ 𝒩.N} ⦃S : C⦄ (e : S ⟶ T) (d : S ⟶ 𝒩.N),
      lift d (e ≫ a) ≫ 𝒩.add = e ≫ b →
      (∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ a) (e ≫ b)) → R.Factors (e ≫ w)) →
      (∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ a = e ≫ b → R.Factors (e ≫ w)) → R.Factors (e ≫ w) := by
    intro a b S e d hd k₁ k₂
    refine zero_or_succ ρ d (fun W c hc => ?_) (fun W c k hk => ?_)
    · rw [← Category.assoc]
      refine k₂ (c ≫ e) ?_
      have h := congrArg (c ≫ ·) hd
      simpa only [comp_lift_assoc, hc, zero_add, Category.assoc] using h
    · rw [← Category.assoc]
      refine k₁ (c ≫ e) ((factors_lt ..).mpr (Locally.here ⟨k, ?_⟩))
      have h := congrArg (c ≫ ·) hd
      simp only [comp_lift_assoc, hk, succ_add] at h
      rw [Category.id_comp, Category.id_comp, add_succ, Category.assoc c e a, h,
        Category.assoc]
  exact total_cases ρ m n (fun S e d hd => key e d hd h₁ h₂)
    (fun S e d hd => key e d hd h₃ fun S e he => h₂ e he.symm)

variable (ρ) in
include ρ in
/-- `i < k + 1` gives `i < k` or `i = k`. -/
theorem lt_succ_cases {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i (k ≫ 𝒩.succ)))
    {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ i) (e ≫ k)) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ i = e ≫ k → R.Factors (e ≫ w)) : R.Factors w := by
  obtain ⟨S, q, hq, d, hd⟩ := (factors_lt ..).mp h
  rw [← Category.assoc, ← Category.assoc, add_succ] at hd
  have hd := (cancel_mono 𝒩.succ).mp hd
  refine holds_of_cover q (zero_or_succ ρ d (fun W c hc => ?_) (fun W c a ha => ?_))
  · rw [← Category.assoc]
    refine h₂ (c ≫ q) ?_
    have h := congrArg (c ≫ ·) hd
    simpa only [comp_lift_assoc, hc, zero_add, Category.assoc] using h
  · rw [← Category.assoc]
    refine h₁ (c ≫ q) ((factors_lt ..).mpr (Locally.here ⟨a, ?_⟩))
    have h := congrArg (c ≫ ·) hd
    simp only [comp_lift_assoc, ha, succ_add] at h
    rw [Category.id_comp, Category.id_comp, add_succ, Category.assoc c q i, h, Category.assoc]

variable (ρ) in
include ρ in
/-- No numeral is below `0`. -/
theorem degenerate_of_lt_zero {i : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i (𝒩.zeroAt T))) :
    Truth.Degenerate ρ T := by
  obtain ⟨S, q, hq, d, hd⟩ := (factors_lt ..).mp h
  rw [comp_zeroAt, ← Category.assoc, add_succ] at hd
  have k := 𝒩.degenerate_of_zero_eq_succ ρ hd.symm
  exact Truth.Degenerate.of_cover q k

end Order

/-! ## Least-index search -/

section Least

variable {𝒩} {P : Subobject (𝒩.N ⊗ Γ)}

variable (ρ P) in
/-- `∀i < n. ¬P(i, γ)`. -/
def noneBelow : Subobject (𝒩.N ⊗ Γ) :=
  forallOn ρ 𝒩.N (implies ρ (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) 𝒩.lt)
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Truth.neg ρ P)))

theorem factors_noneBelow (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    (noneBelow ρ P).Factors (lift n γ) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      𝒩.lt.Factors (lift i (e ≫ n)) → (Truth.neg ρ P).Factors (lift i (e ≫ γ)) := by
  rw [noneBelow, holds_forallOn]
  simp only [holds_implies, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  refine ⟨fun h S e i hi => ?_, fun h S e i V d hi => ?_⟩
  · have k := h e i (𝟙 S) (by simpa only [Category.id_comp] using hi)
    simpa only [Category.id_comp] using k
  · rw [← Category.assoc] at hi ⊢
    exact h (d ≫ e) _ hi

variable (ρ P) in
/-- `n` is the least index with `P(n, γ)`. -/
def isLeast : Subobject (𝒩.N ⊗ Γ) := P ⊓ noneBelow ρ P

theorem isLeast_unique {n n' : T ⟶ 𝒩.N} {γ : T ⟶ Γ} (h : (isLeast ρ P).Factors (lift n γ))
    (h' : (isLeast ρ P).Factors (lift n' γ)) : n = n' := by
  rw [isLeast, holds_inf, factors_noneBelow] at h h'
  refine (factors_graph_id n n').mp (trichotomy ρ n n' (fun S e he => ?_) (fun S e he => ?_)
    (fun S e he => ?_))
  · refine Truth.Degenerate.factors (Truth.degenerate_of_neg (h'.2 e _ he) ?_) _ _
    rw [← comp_lift]
    exact holds_precomp h.1 e
  · rw [comp_lift]
    exact (factors_graph_id _ _).mpr he
  · refine Truth.Degenerate.factors (Truth.degenerate_of_neg (h.2 e _ he) ?_) _ _
    rw [← comp_lift]
    exact holds_precomp h'.1 e

variable (hP : Truth.IsDecidable ρ P)
include hP

/-- Bounded search: below `n` there is a least index, or no index. -/
private theorem bounded_search (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    (Truth.disj ρ (pull (snd _ _) (existsOn 𝒩.N (isLeast ρ P))) (noneBelow ρ P)).Factors
      (lift n γ) := by
  refine 𝒩.induction _ (fun S γ => Truth.disj_inr _ ?_) (fun S n γ ih => ?_) n γ
  · rw [factors_noneBelow]
    intro V e i hi
    rw [comp_zeroAt] at hi
    exact Truth.Degenerate.factors (degenerate_of_lt_zero ρ hi) _ _
  · refine FiniteSums.disj_cases ih (fun V e he => Truth.disj_inl _ ?_) (fun V e he => ?_)
    · rw [holds_pull, Category.assoc, lift_snd] at he ⊢
      exact he
    · have he := he
      rw [comp_lift, factors_noneBelow] at he
      rw [comp_lift]
      refine hP.by_cases (lift (e ≫ n) (e ≫ γ)) (fun W d hd => ?_) (fun W d hd => ?_)
      · refine Truth.disj_inl _ ?_
        rw [holds_pull, Category.assoc, lift_snd, holds_existsOn]
        refine Locally.here ⟨d ≫ e ≫ n, ?_⟩
        rw [Category.id_comp, ← comp_lift, isLeast, holds_inf]
        refine ⟨hd, ?_⟩
        rw [comp_lift, factors_noneBelow]
        intro U c i hi
        rw [← Category.assoc] at hi ⊢
        exact he (c ≫ d) i hi
      · refine Truth.disj_inr _ ?_
        rw [comp_lift, factors_noneBelow]
        intro U c i hi
        have hi : 𝒩.lt.Factors (lift i ((c ≫ d ≫ e ≫ n) ≫ 𝒩.succ)) := by
          simpa only [Category.assoc] using hi
        refine lt_succ_cases ρ hi (fun W' b hb => ?_) (fun W' b hb => ?_)
        · have k := he (b ≫ c ≫ d) (b ≫ i) (by simpa only [Category.assoc] using hb)
          simpa only [comp_lift, Category.assoc] using k
        · have k := holds_precomp hd (b ≫ c)
          simp only [comp_lift, Category.assoc] at k hb ⊢
          rw [hb]
          exact k

/-- If some index satisfies a decidable predicate, there is a least one. -/
theorem exists_isLeast {n : T ⟶ 𝒩.N} {γ : T ⟶ Γ} (h : P.Factors (lift n γ)) :
    (existsOn 𝒩.N (isLeast ρ P)).Factors γ := by
  refine FiniteSums.disj_cases (bounded_search hP (n ≫ 𝒩.succ) γ) (fun S e he => ?_)
    (fun S e he => ?_)
  · rwa [holds_pull, Category.assoc, lift_snd] at he
  · rw [comp_lift, factors_noneBelow] at he
    have k := he (𝟙 S) (e ≫ n) (by
      rw [Category.id_comp, ← Category.assoc]
      exact 𝒩.lt_succ_self _)
    rw [Category.id_comp, ← comp_lift] at k
    exact Truth.Degenerate.factors (Truth.degenerate_of_neg k (holds_precomp h e)) _ _

private theorem exists_least (h : existsOn 𝒩.N P = ⊤) :
    ∃ n : Γ ⟶ 𝒩.N, (isLeast ρ P).Factors (lift n (𝟙 Γ)) := by
  refine exists_of_locally_unique _ (𝟙 Γ) (fun _ _ _ _ h₁ h₂ => isLeast_unique h₁ h₂) ?_
  have k : (existsOn 𝒩.N P).Factors (𝟙 Γ) := h ▸ holds_top _
  refine ((holds_existsOn ..).mp k).bind fun S e ⟨n, hn⟩ => ?_
  have k' := (holds_existsOn ..).mp (exists_isLeast hP hn)
  simpa only [Category.assoc] using k'

/-- **Least-index search**: the least `n` with `P(n, γ)`, when `P` is decidable and
`∃n. P(n, γ)` holds. -/
def least (h : existsOn 𝒩.N P = ⊤) : Γ ⟶ 𝒩.N := (exists_least hP h).choose

theorem least_isLeast (h : existsOn 𝒩.N P = ⊤) (γ : T ⟶ Γ) :
    (isLeast ρ P).Factors (lift (γ ≫ least hP h) γ) := by
  have k := holds_precomp (exists_least hP h).choose_spec γ
  rwa [comp_lift, Category.comp_id] at k

/-- The index found satisfies the predicate. -/
theorem least_spec (h : existsOn 𝒩.N P = ⊤) (γ : T ⟶ Γ) :
    P.Factors (lift (γ ≫ least hP h) γ) :=
  ((holds_inf ..).mp (least_isLeast hP h γ)).1

/-- The least index is the only one, hence it is stable under substitution. -/
theorem least_unique (h : existsOn 𝒩.N P = ⊤) {n : T ⟶ 𝒩.N} {γ : T ⟶ Γ}
    (hn : (isLeast ρ P).Factors (lift n γ)) : γ ≫ least hP h = n :=
  isLeast_unique (least_isLeast hP h γ) hn

end Least

/-! ## Enumeration of pairs -/

section Walk

/-- One step along the diagonals: `(0, b) ↦ (b + 1, 0)` and `(a + 1, b) ↦ (a, b + 1)`. -/
def walkStep : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N ⊗ 𝒩.N :=
  𝒩.natCases (lift 𝒩.succ (𝒩.zeroAt 𝒩.N)) (𝒩.N ◁ 𝒩.succ)

/-- The walk along the diagonals, from `(0, 0)`. -/
def walk : 𝒩.N ⟶ 𝒩.N ⊗ 𝒩.N :=
  lift (𝟙 _) (toUnit _) ≫ 𝒩.iter (lift 𝒩.zero 𝒩.zero) 𝒩.walkStep

omit [Regular C] in
theorem walk_zero (T : C) : 𝒩.zeroAt T ≫ 𝒩.walk = lift (𝒩.zeroAt T) (𝒩.zeroAt T) := by
  rw [walk, ← Category.assoc, comp_lift, Category.comp_id, iter_zero, comp_toUnit, comp_lift]

omit [Regular C] in
theorem walk_succ (n : T ⟶ 𝒩.N) : (n ≫ 𝒩.succ) ≫ 𝒩.walk = (n ≫ 𝒩.walk) ≫ 𝒩.walkStep := by
  rw [walk, ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit, iter_succ,
    ← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit]

private def reached : Subobject (𝒩.N ⊗ 𝒩.N) := (Subobject.«exists» 𝒩.walk).obj ⊤

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
private theorem holds_image_top (f : X ⟶ Y) (y : T ⟶ Y) :
    ((Subobject.«exists» f).obj ⊤).Factors y ↔
      Locally T (fun S e => ∃ x : S ⟶ X, x ≫ f = e ≫ y) := by
  rw [holds_exists]
  simp only [holds_top, and_true]

private theorem reached_step {p : T ⟶ 𝒩.N ⊗ 𝒩.N} (h : 𝒩.reached.Factors p) :
    𝒩.reached.Factors (p ≫ 𝒩.walkStep) := by
  rw [reached, holds_image_top] at h ⊢
  refine h.map fun S e ⟨n, hn⟩ => ⟨n ≫ 𝒩.succ, ?_⟩
  rw [walk_succ, hn, Category.assoc]

private theorem reached_zero (T : C) :
    𝒩.reached.Factors (lift (𝒩.zeroAt T) (𝒩.zeroAt T)) := by
  rw [reached, holds_image_top]
  exact Locally.here ⟨𝒩.zeroAt T, by rw [walk_zero, Category.id_comp]⟩

variable (ρ) in
include ρ in
/-- From `(c + a, b)` the walk reaches `(a, c + b)`. -/
private theorem reached_diagonal (c a b : T ⟶ 𝒩.N)
    (h : 𝒩.reached.Factors (lift (lift c a ≫ 𝒩.add) b)) :
    𝒩.reached.Factors (lift a (lift c b ≫ 𝒩.add)) := by
  have key := 𝒩.induction_forall ρ (Γ := 𝒩.N ⊗ 𝒩.N)
    (pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add) (snd _ _ ≫ snd _ _)) 𝒩.reached)
    (pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ 𝒩.add)) 𝒩.reached)
    (fun T γ h => ?_) (fun T n ih γ h => ?_) c (lift a b)
    (by simpa only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd]
      using h)
  · simpa only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd]
      using key
  · simpa only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd,
      zero_add] using h
  · simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc] at h ih ⊢
    have k := ih (𝟙 T) (lift (γ ≫ fst _ _) ((γ ≫ snd _ _) ≫ 𝒩.succ))
      (by
        have h := 𝒩.reached_step h
        rw [succ_add, walkStep, natCases_succ, lift_whiskerLeft] at h
        simpa only [Category.id_comp, lift_fst, lift_snd] using h)
    simp only [Category.id_comp, lift_fst, lift_snd] at k
    rwa [add_succ, ← succ_add] at k

variable (ρ) in
include ρ in
private theorem reached_axis (s : T ⟶ 𝒩.N) : 𝒩.reached.Factors (lift s (𝒩.zeroAt T)) := by
  have key := 𝒩.induction (Γ := 𝟙_ C) (pull (lift (fst _ _) (𝒩.zeroAt _)) 𝒩.reached)
    (fun T γ => by
      rw [holds_pull, comp_lift, lift_fst, comp_zeroAt]
      exact 𝒩.reached_zero T)
    (fun T n γ ih => by
      rw [holds_pull, comp_lift, lift_fst, comp_zeroAt] at ih ⊢
      have h := 𝒩.reached_diagonal ρ n (𝒩.zeroAt T) (𝒩.zeroAt T) (by rwa [add_zero])
      have h := 𝒩.reached_step h
      rwa [add_zero, walkStep, natCases_zero, comp_lift, comp_zeroAt] at h) s (toUnit T)
  rwa [holds_pull, comp_lift, lift_fst, comp_zeroAt] at key

variable (ρ) in
include ρ in
/-- **Every pair of numerals is reached by the walk.** -/
theorem walk_surjective (p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    Locally T (fun S e => ∃ n : S ⟶ 𝒩.N, n ≫ 𝒩.walk = e ≫ p) := by
  have h := 𝒩.reached_diagonal ρ (p ≫ snd _ _) (p ≫ fst _ _) (𝒩.zeroAt T)
    (𝒩.reached_axis ρ _)
  rw [add_zero, ← comp_lift, lift_fst_snd, Category.comp_id] at h
  exact (holds_image_top ..).mp h

end Walk

end NumeralObject

end EffectiveDomainTheory
