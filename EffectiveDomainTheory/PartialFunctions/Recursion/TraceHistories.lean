import EffectiveDomainTheory.PartialFunctions.Recursion.ExecutionTrace
import EffectiveDomainTheory.Foundations.ListObjects

/-!
# Complete returning histories of the trace (§34.5, Lemma 34.15)

Let `f : X + U → L_Σ(Y + U)`. A **complete history** of `f` consists of one entry transition, a
finite list of interface transitions and an exit transition, with the adjoining state equations.
It is represented by the finite list `l : U*` of the visited interface states.

* `TraceHistory.Valid f w l y` says that `l` is the list of the interface states of a history of
  `f` from `w : X + U` to `y : Y`. It is defined by recursion on finite lists, with the clauses
  `f w = η(inl y)` for the empty list and `f w = η(inr u)`, `Valid f (inr u) l y` for `u :: l`
  (`valid_nil`, `valid_cons`).
* **Determinism** (`valid_unique`): the history and its output are determined by the initial
  state. So the object of complete histories (`TraceHistory.historyObject`) has a monomorphism to
  `X` (`mono_initial`).
* Histories of length `n` are the exact returns of Definition 34.9 (`valid_returnsIn`,
  `exists_valid_of_returnsIn`), and **the histories are the classified domain of the trace, with the
  output as its value** (`traceMap_iff`, `historyObject_isPullback`).
* **Finite-history comparison** (`traceMap_eq_of_histories`, `historyIso`): witness maps over the
  initial state, which preserve the final output, in both directions, are inverse isomorphisms of
  the history objects and prove equality of the classified partial maps.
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
variable {S T W X X' Y Y' Z Γ Δ : C}

/-! ## Preliminaries -/

omit [MonoidalClosed C] in
/-- An existential with a unique witness holds exactly when the witness exists. -/
theorem factors_existsOn_of_unique (P : Subobject (Z ⊗ Γ))
    (hu : ∀ ⦃S : C⦄ (x : S ⟶ Γ) (z z' : S ⟶ Z), P.Factors (lift z x) →
      P.Factors (lift z' x) → z = z') (x : T ⟶ Γ) :
    (existsOn Z P).Factors x ↔ ∃ z : T ⟶ Z, P.Factors (lift z x) := by
  rw [holds_existsOn]
  constructor
  · exact exists_of_locally_unique P x fun S e => hu (e ≫ x)
  · rintro ⟨z, hz⟩
    exact Locally.here ⟨z, by rwa [Category.id_comp]⟩

omit [Regular C] [MonoidalClosed C] in
theorem exists_eq_lift (γ : T ⟶ X ⊗ Y) : ∃ (x : T ⟶ X) (y : T ⟶ Y), γ = lift x y :=
  ⟨γ ≫ fst _ _, γ ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩

namespace ListObject

variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C} {A : C}

/-- **Case analysis on a list**, in every later context. -/
theorem cases_on (l : T ⟶ obj ρ 𝒩 A) {R : Subobject Γ} {w : T ⟶ Γ}
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ l = toUnit S ≫ nil ρ 𝒩 A → R.Factors (e ≫ w))
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A) (l' : S ⟶ obj ρ 𝒩 A),
      e ≫ l = lift a l' ≫ cons → R.Factors (e ≫ w)) : R.Factors w := by
  let P : Subobject (obj ρ 𝒩 A ⊗ T) :=
    implies ρ (equalizerSubobject (fst _ _) (snd _ _ ≫ l)) (pull (snd _ _ ≫ w) R)
  have hP : ∀ {S : C} (m : S ⟶ obj ρ 𝒩 A) (e : S ⟶ T), P.Factors (lift m e) ↔
      ∀ ⦃V : C⦄ (d : V ⟶ S), d ≫ m = (d ≫ e) ≫ l → R.Factors ((d ≫ e) ≫ w) := by
    intro S m e
    refine (holds_implies ..).trans (forall₂_congr fun V d => ?_)
    rw [equalizerSubobject_factors_iff, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
      lift_snd_assoc]
  have key := cases P
    (fun S e => (hP _ _).mpr fun V d h => h0 _ (by rw [← h, ← Category.assoc, comp_toUnit]))
    (fun S a l' e => (hP _ _).mpr fun V d h =>
      hs _ (d ≫ a) (d ≫ l') (by rw [← h, ← Category.assoc, comp_lift])) l (𝟙 T)
  have k := (hP _ _).mp key (𝟙 T) (by rw [Category.id_comp, Category.id_comp, Category.id_comp])
  rwa [Category.id_comp, Category.id_comp] at k

/-- **Induction for implications** `P(l, γ) ⇒ Q(l, γ)`. -/
theorem induction_imp (P Q : Subobject (obj ρ 𝒩 A ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), P.Factors (lift (toUnit T ≫ nil ρ 𝒩 A) γ) →
      Q.Factors (lift (toUnit T ≫ nil ρ 𝒩 A) γ))
    (hs : ∀ ⦃T : C⦄ (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), P.Factors (lift (e ≫ l) γ) →
        Q.Factors (lift (e ≫ l) γ)) →
      ∀ γ : T ⟶ Γ, P.Factors (lift (lift a l ≫ cons) γ) → Q.Factors (lift (lift a l ≫ cons) γ))
    (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ) (h : P.Factors (lift l γ)) : Q.Factors (lift l γ) := by
  have key := induction (implies ρ P Q)
    (fun T γ => (holds_implies ..).mpr fun S e h => by
      rw [comp_lift, ← Category.assoc, comp_toUnit] at h ⊢
      exact h0 _ h)
    (fun T a l ih γ => (holds_implies ..).mpr fun S e h => by
      rw [comp_lift, ← Category.assoc, comp_lift] at h ⊢
      refine hs _ _ (fun S' e' γ' h' => ?_) _ h
      rw [← Category.assoc] at h' ⊢
      have k := (holds_implies ..).mp (ih (e' ≫ e) γ') (𝟙 S')
      rw [Category.id_comp] at k
      exact k h') l γ
  have k := (holds_implies ..).mp key (𝟙 T)
  rw [Category.id_comp] at k
  exact k h

end ListObject

/-! ## Complete histories -/

namespace TraceHistory

open FiniteReturns
open FinitePower (Mem mem_classify)
open PartialMapClassifier (bind bind_value unit_bind bind_unit)

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} {U V : C}

section Transitions

variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- `f` exits at `w` with the output `y`. -/
abbrev Exits (w : T ⟶ X ⨿ U) (y : T ⟶ Y) : Prop :=
  w ≫ f = (y ≫ coprod.inl) ≫ (L (Y ⨿ U)).defined

/-- `f` goes from `w` to the interface state `u`. -/
abbrev Enters (w : T ⟶ X ⨿ U) (u : T ⟶ U) : Prop :=
  w ≫ f = (u ≫ coprod.inr) ≫ (L (Y ⨿ U)).defined

variable {f}

omit [MonoidalClosed C] in
omit [CartesianMonoidalCategory C] in
theorem Exits.comp {w : T ⟶ X ⨿ U} {y : T ⟶ Y} (h : Exits f w y) (e : S ⟶ T) :
    Exits f (e ≫ w) (e ≫ y) := by
  rw [Exits, Category.assoc, h]
  simp only [Category.assoc]

omit [MonoidalClosed C] in
omit [CartesianMonoidalCategory C] in
theorem Enters.comp {w : T ⟶ X ⨿ U} {u : T ⟶ U} (h : Enters f w u) (e : S ⟶ T) :
    Enters f (e ≫ w) (e ≫ u) := by
  rw [Enters, Category.assoc, h]
  simp only [Category.assoc]

theorem Exits.unique {w : T ⟶ X ⨿ U} {y y' : T ⟶ Y} (h : Exits f w y) (h' : Exits f w y') :
    y = y' := by
  have := (FiniteSums.coprod_isDisjointUnion ρ Y U).mono_left
  exact (cancel_mono _).mp ((cancel_mono (L (Y ⨿ U)).defined).mp (h.symm.trans h'))

theorem Enters.unique {w : T ⟶ X ⨿ U} {u u' : T ⟶ U} (h : Enters f w u) (h' : Enters f w u') :
    u = u' := by
  have := (FiniteSums.coprod_isDisjointUnion ρ Y U).mono_right
  exact (cancel_mono _).mp ((cancel_mono (L (Y ⨿ U)).defined).mp (h.symm.trans h'))

theorem Exits.disjoint {w : T ⟶ X ⨿ U} {y : T ⟶ Y} {u : T ⟶ U} (h : Exits f w y)
    (h' : Enters f w u) : Truth.Degenerate ρ T :=
  (FiniteSums.coprod_isDisjointUnion ρ Y U).disjoint _ _
    ((cancel_mono (L (Y ⨿ U)).defined).mp (h.symm.trans h'))

end Transitions

section Validity

variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- The histories without interface state: `{(w, y) | f w = η(inl y)}`. -/
def validZero : Subobject (((X ⨿ U) ⊗ Y) ⊗ 𝟙_ C) :=
  equalizerSubobject (fst _ _ ≫ fst _ _ ≫ f)
    ((fst _ _ ≫ snd _ _ ≫ coprod.inl) ≫ (L (Y ⨿ U)).defined)

/-- The recursion step `(u, R) ↦ {(w, y) | f w = η(inr u) ∧ (inr u, y) ∈ R}`. -/
def validStep : Subobject (((X ⨿ U) ⊗ Y) ⊗ (U ⊗ Power (Ω := Ω) ((X ⨿ U) ⊗ Y))) :=
  equalizerSubobject (fst _ _ ≫ fst _ _ ≫ f)
      ((snd _ _ ≫ fst _ _ ≫ coprod.inr) ≫ (L (Y ⨿ U)).defined) ⊓
    pull (lift (lift (snd _ _ ≫ fst _ _ ≫ coprod.inr) (fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
      (Family.universal ρ ((X ⨿ U) ⊗ Y))

variable (𝒩) in
/-- The relation between initial state and output of the histories with a given list. -/
def validity : ListObject.obj ρ 𝒩 U ⟶ Power (Ω := Ω) ((X ⨿ U) ⊗ Y) :=
  ListObject.rec (classify ρ (validZero f)) (classify ρ (validStep f))

variable (𝒩) in
/-- The object of histories `{(l, (w, y))}`. -/
def valid : Subobject (ListObject.obj ρ 𝒩 U ⊗ ((X ⨿ U) ⊗ Y)) :=
  pull (lift (snd _ _) (fst _ _ ≫ validity 𝒩 f)) (Family.universal ρ ((X ⨿ U) ⊗ Y))

/-- **`l` is the list of interface states of a complete history of `f` from `w` to `y`.** -/
abbrev Valid (w : T ⟶ X ⨿ U) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y) : Prop :=
  (valid 𝒩 f).Factors (lift l (lift w y))

theorem valid_iff_mem (w : T ⟶ X ⨿ U) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y) :
    Valid f w l y ↔ Mem ρ (lift w y) (l ≫ validity 𝒩 f) := by
  refine (holds_pull ..).trans ?_
  rw [comp_lift, lift_snd, lift_fst_assoc]

/-- The history without interface states is a direct exit. -/
theorem valid_nil (w : T ⟶ X ⨿ U) (y : T ⟶ Y) :
    Valid f w (toUnit T ≫ ListObject.nil ρ 𝒩 U) y ↔ Exits f w y := by
  rw [valid_iff_mem, validity, Category.assoc, ListObject.rec_nil, mem_classify]
  refine (equalizerSubobject_factors_iff ..).trans ?_
  simp only [Exits, lift_fst_assoc, lift_snd_assoc, Category.assoc]

/-- A history through `u` enters `u` and continues from `u`. -/
theorem valid_cons (w : T ⟶ X ⨿ U) (u : T ⟶ U) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y) :
    Valid f w (lift u l ≫ ListObject.cons) y ↔
      Enters f w u ∧ Valid f (u ≫ coprod.inr) l y := by
  rw [valid_iff_mem, validity, ListObject.rec_cons, mem_classify]
  refine (holds_inf ..).trans (and_congr ((equalizerSubobject_factors_iff ..).trans ?_)
    ((holds_pull ..).trans ?_))
  · simp only [Enters, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  · rw [valid_iff_mem, validity]
    simp only [comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd]

variable {f}

theorem Valid.comp {w : T ⟶ X ⨿ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f w l y) (e : S ⟶ T) : Valid f (e ≫ w) (e ≫ l) (e ≫ y) := by
  have k := holds_precomp h e
  rwa [comp_lift, comp_lift] at k

variable (f) in
/-- The locus of a valid history in a context. -/
def validLocus {Q : C} (w : Q ⟶ X ⨿ U) (l : Q ⟶ ListObject.obj ρ 𝒩 U) (y : Q ⟶ Y) :
    Subobject Q := pull (lift l (lift w y)) (valid 𝒩 f)

theorem factors_validLocus {Q : C} (w : Q ⟶ X ⨿ U) (l : Q ⟶ ListObject.obj ρ 𝒩 U) (y : Q ⟶ Y)
    (q : T ⟶ Q) : (validLocus f w l y).Factors q ↔ Valid f (q ≫ w) (q ≫ l) (q ≫ y) := by
  rw [validLocus, holds_pull, comp_lift, comp_lift]

/-- The initial state of a history is in the domain of `f`. -/
theorem Valid.defined {w : T ⟶ X ⨿ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f w l y) : ∃ z : T ⟶ Y ⨿ U, w ≫ f = z ≫ (L (Y ⨿ U)).defined := by
  refine (Partial.factors_extent f w).mp (ListObject.cases_on l (fun S e he => ?_)
    (fun S e u l' he => ?_))
  · have k := h.comp e
    rw [he, valid_nil] at k
    exact (Partial.factors_extent f _).mpr ⟨_, k⟩
  · have k := h.comp e
    rw [he, valid_cons] at k
    exact (Partial.factors_extent f _).mpr ⟨_, k.1⟩

/-- **Determinism**: the history and its output are determined by the initial state. -/
theorem valid_unique {w : T ⟶ X ⨿ U} {l l' : T ⟶ ListObject.obj ρ 𝒩 U} {y y' : T ⟶ Y}
    (h : Valid f w l y) (h' : Valid f w l' y') : l = l' ∧ y = y' := by
  let Γ := ListObject.obj ρ 𝒩 U ⊗ ((X ⨿ U) ⊗ (Y ⊗ Y))
  let P : Subobject (ListObject.obj ρ 𝒩 U ⊗ Γ) :=
    validLocus f (snd _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ fst _ _) ⊓
      validLocus f (snd _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)
        (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ snd _ _)
  let Q : Subobject (ListObject.obj ρ 𝒩 U ⊗ Γ) :=
    equalizerSubobject (fst _ _) (snd _ _ ≫ fst _ _) ⊓
      equalizerSubobject (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ fst _ _)
        (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ snd _ _)
  have hP : ∀ {T : C} (l l' : T ⟶ ListObject.obj ρ 𝒩 U) (w : T ⟶ X ⨿ U) (y y' : T ⟶ Y),
      P.Factors (lift l (lift l' (lift w (lift y y')))) ↔ Valid f w l y ∧ Valid f w l' y' := by
    intro T l l' w y y'
    refine (holds_inf ..).trans ?_
    rw [factors_validLocus, factors_validLocus]
    simp only [lift_fst, lift_snd, lift_snd_assoc]
  have hQ : ∀ {T : C} (l l' : T ⟶ ListObject.obj ρ 𝒩 U) (w : T ⟶ X ⨿ U) (y y' : T ⟶ Y),
      Q.Factors (lift l (lift l' (lift w (lift y y')))) ↔ l = l' ∧ y = y' := by
    intro T l l' w y y'
    refine (holds_inf ..).trans ?_
    rw [equalizerSubobject_factors_iff, equalizerSubobject_factors_iff]
    simp only [lift_fst, lift_snd, lift_snd_assoc]
  refine (hQ l l' w y y').mp (ListObject.induction_imp P Q ?_ ?_ l _ ((hP l l' w y y').mpr ⟨h, h'⟩))
  · intro T γ h
    obtain ⟨l', γ, rfl⟩ := exists_eq_lift γ
    obtain ⟨w, γ, rfl⟩ := exists_eq_lift γ
    obtain ⟨y, y', rfl⟩ := exists_eq_lift γ
    rw [hP, valid_nil] at h
    obtain ⟨h₁, h₂⟩ := h
    refine ListObject.cases_on l' (fun S e he => ?_) (fun S e u' l'' he => ?_)
    · have k := h₂.comp e
      rw [he, valid_nil] at k
      rw [comp_lift, comp_lift, comp_lift, comp_lift, hQ, he, ← Category.assoc, comp_toUnit]
      exact ⟨rfl, (h₁.comp e).unique k⟩
    · have k := h₂.comp e
      rw [he, valid_cons] at k
      exact ((h₁.comp e).disjoint k.1).factors _ _
  · intro T u l ih γ h
    obtain ⟨l', γ, rfl⟩ := exists_eq_lift γ
    obtain ⟨w, γ, rfl⟩ := exists_eq_lift γ
    obtain ⟨y, y', rfl⟩ := exists_eq_lift γ
    rw [hP, valid_cons] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    refine ListObject.cases_on l' (fun S e he => ?_) (fun S e u' l'' he => ?_)
    · have k := h₃.comp e
      rw [he, valid_nil] at k
      exact (k.disjoint (h₁.comp e)).factors _ _
    · have k := h₃.comp e
      rw [he, valid_cons] at k
      obtain rfl := (h₁.comp e).unique k.1
      have k₂ := h₂.comp e
      rw [← Category.assoc] at k₂
      have i := (hQ _ _ _ _ _).mp (ih e (lift l'' (lift ((e ≫ u) ≫ coprod.inr)
        (lift (e ≫ y) (e ≫ y')))) ((hP _ _ _ _ _).mpr ⟨k₂, k.2⟩))
      rw [comp_lift, comp_lift, comp_lift, comp_lift, hQ, he, ← Category.assoc, comp_lift, i.1]
      exact ⟨rfl, i.2⟩

end Validity

/-! ## Histories and exact returns -/

section Returns

variable {f : X ⨿ U ⟶ (L (Y ⨿ U)).obj}

/-- A history from `inr u` is an exact return after as many steps as the list is long. -/
theorem valid_returnsIn {u : T ⟶ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f (u ≫ coprod.inr) l y) :
    ReturnsIn L 𝒩 (coprod.inr ≫ f) (l ≫ ListObject.length) u y := by
  have hP : ∀ {T : C} (l : T ⟶ ListObject.obj ρ 𝒩 U) (u : T ⟶ U) (y : T ⟶ Y),
      (validLocus f (snd _ _ ≫ fst U Y ≫ coprod.inr) (fst (ListObject.obj ρ 𝒩 U) _)
        (snd _ _ ≫ snd _ _)).Factors (lift l (lift u y)) ↔ Valid f (u ≫ coprod.inr) l y := by
    intro T l u y
    rw [factors_validLocus]
    simp only [lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc]
  have hQ : ∀ {T : C} (l : T ⟶ ListObject.obj ρ 𝒩 U) (u : T ⟶ U) (y : T ⟶ Y),
      (pull (lift (fst (ListObject.obj ρ 𝒩 U) _ ≫ ListObject.length) (snd _ _))
        (returns L 𝒩 (coprod.inr ≫ f))).Factors (lift l (lift u y)) ↔
        ReturnsIn L 𝒩 (coprod.inr ≫ f) (l ≫ ListObject.length) u y := by
    intro T l u y
    rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd]
  refine (hQ l u y).mp (ListObject.induction_imp _ _ ?_ ?_ l _ ((hP l u y).mpr h))
  · intro T γ h
    obtain ⟨u, y, rfl⟩ := exists_eq_lift γ
    rw [hP, valid_nil] at h
    rw [hQ, ListObject.nil_length, returnsIn_zero, Returns, ← Category.assoc]
    exact h
  · intro T u' l ih γ h
    obtain ⟨u, y, rfl⟩ := exists_eq_lift γ
    rw [hP, valid_cons] at h
    rw [hQ, ListObject.cons_length, returnsIn_succ]
    refine ⟨u', ?_, ?_⟩
    · rw [Continues, ← Category.assoc]
      exact h.1
    · have k := (hQ _ _ _).mp (ih (𝟙 T) (lift u' y) ((hP _ _ _).mpr (by
        rw [Category.id_comp]
        exact h.2)))
      rwa [Category.id_comp] at k

/-- The history with a given initial state exists as soon as it exists locally. -/
theorem factors_exists_valid (w : X' ⟶ X ⨿ U) (x : T ⟶ X') (y : T ⟶ Y) :
    (existsOn (ListObject.obj ρ 𝒩 U) (validLocus f (snd _ _ ≫ fst X' Y ≫ w) (fst _ _)
      (snd _ _ ≫ snd _ _))).Factors (lift x y) ↔
      ∃ l : T ⟶ ListObject.obj ρ 𝒩 U, Valid f (x ≫ w) l y := by
  rw [factors_existsOn_of_unique]
  · refine exists_congr fun l => ?_
    rw [factors_validLocus]
    simp only [lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc]
  · intro S x l l' h h'
    rw [factors_validLocus, lift_fst, lift_snd_assoc, lift_snd_assoc] at h h'
    exact (valid_unique h h').1

/-- An exact return is a history. -/
theorem exists_valid_of_returnsIn {n : T ⟶ 𝒩.N} {u : T ⟶ U} {y : T ⟶ Y}
    (h : ReturnsIn L 𝒩 (coprod.inr ≫ f) n u y) :
    ∃ l : T ⟶ ListObject.obj ρ 𝒩 U, Valid f (u ≫ coprod.inr) l y := by
  have key := 𝒩.induction_forall ρ (returns L 𝒩 (coprod.inr ≫ f)) (pull (snd _ _)
      (existsOn (ListObject.obj ρ 𝒩 U) (validLocus f (snd _ _ ≫ fst U Y ≫ coprod.inr) (fst _ _)
        (snd _ _ ≫ snd _ _)))) (fun T γ h => ?_) (fun T n ih γ h => ?_) n (lift u y) h
  · rw [holds_pull, lift_snd, factors_exists_valid] at key
    exact key
  · obtain ⟨u, y, rfl⟩ := exists_eq_lift γ
    rw [holds_pull, lift_snd, factors_exists_valid]
    refine ⟨_, (valid_nil f _ _).mpr ?_⟩
    have k := (returnsIn_zero _ _).mp h
    rw [Returns, ← Category.assoc] at k
    exact k
  · obtain ⟨u, y, rfl⟩ := exists_eq_lift γ
    rw [holds_pull, lift_snd, factors_exists_valid]
    obtain ⟨u', h₁, h₂⟩ := (returnsIn_succ n u y).mp h
    have k := ih (𝟙 T) (lift u' y) (by rwa [Category.id_comp])
    rw [holds_pull, lift_snd, factors_exists_valid] at k
    obtain ⟨l, hl⟩ := k
    refine ⟨_, (valid_cons f _ u' l y).mpr ⟨?_, hl⟩⟩
    rw [Continues, ← Category.assoc] at h₁
    exact h₁

end Returns

/-! ## The histories are the classified domain of the trace -/

section Trace

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- **`Tr^U(f)(x) = y` exactly when there is a complete history from `x` to `y`.** -/
theorem traceMap_iff (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ traceMap hD hb hN f = y ≫ (L Y).defined ↔
      ∃ l : T ⟶ ListObject.obj ρ 𝒩 U, Valid f (x ≫ coprod.inl) l y := by
  constructor
  · intro h
    refine (factors_exists_valid (f := f) coprod.inl x y).mp
      (traceMap_cases hD hb hN f h (fun S e h => ?_) (fun S e n h => ?_))
    · rw [comp_lift, factors_exists_valid]
      refine ⟨_, (valid_nil f _ _).mpr ?_⟩
      rw [exitMap_value, ← Category.assoc] at h
      exact h
    · rw [comp_lift, factors_exists_valid]
      obtain ⟨u, hu, hr⟩ := (loopMap_value hD hb f n (e ≫ x) (e ≫ y)).mp h
      obtain ⟨l, hl⟩ := exists_valid_of_returnsIn hr
      refine ⟨_, (valid_cons f _ u l _).mpr ⟨?_, hl⟩⟩
      rw [nextMap_value, ← Category.assoc] at hu
      exact hu
  · rintro ⟨l, hl⟩
    have key : (equalizerSubobject (x ≫ traceMap hD hb hN f) (y ≫ (L Y).defined)).Factors
        (𝟙 T) := by
      refine ListObject.cases_on l (fun S e he => ?_) (fun S e u l' he => ?_)
      · have k := hl.comp e
        rw [he, valid_nil, Exits, ← Category.assoc, Category.assoc] at k
        rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, ← Category.assoc]
        exact traceMap_of_direct hD hb hN f ((exitMap_value hD hb _ _ _).mpr k)
      · have k := hl.comp e
        rw [he, valid_cons, Enters, ← Category.assoc, Category.assoc] at k
        rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, ← Category.assoc,
          traceMap_of_enter hD hb hN f ((nextMap_value hD hb _ _ _).mpr k.1)]
        exact (iterate_value hD hb hN _ _ _).mpr ⟨_, valid_returnsIn k.2⟩
    rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

variable (𝒩) in
/-- The complete histories `{(l, (x, y)) | l is a history from x to y}`. -/
def historyLocus : Subobject (ListObject.obj ρ 𝒩 U ⊗ (X ⊗ Y)) :=
  validLocus f (snd _ _ ≫ fst _ _ ≫ coprod.inl) (fst _ _) (snd _ _ ≫ snd _ _)

variable (𝒩) in
/-- **The object of complete histories.** -/
def historyObject : C := (historyLocus 𝒩 f : C)

/-- The list of interface states of a history. -/
def states : historyObject 𝒩 f ⟶ ListObject.obj ρ 𝒩 U := (historyLocus 𝒩 f).arrow ≫ fst _ _

/-- The initial state of a history. -/
def initialState : historyObject 𝒩 f ⟶ X := (historyLocus 𝒩 f).arrow ≫ snd _ _ ≫ fst _ _

/-- The output of a history. -/
def finalOutput : historyObject 𝒩 f ⟶ Y := (historyLocus 𝒩 f).arrow ≫ snd _ _ ≫ snd _ _

theorem valid_states : Valid (𝒩 := 𝒩) f (initialState f ≫ coprod.inl) (states f)
    (finalOutput f) := by
  have h : (historyLocus 𝒩 f).Factors (historyLocus 𝒩 f).arrow := Subobject.factors_self _
  rw [historyLocus, factors_validLocus] at h
  simpa only [initialState, states, finalOutput, historyLocus, Category.assoc] using h

variable {f}

/-- The history with given data. -/
def mkHistory {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f (x ≫ coprod.inl) l y) : T ⟶ historyObject 𝒩 f :=
  (historyLocus 𝒩 f).factorThru (lift l (lift x y)) (by
    rw [historyLocus, factors_validLocus]
    simpa only [lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc] using h)

theorem mkHistory_states {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f (x ≫ coprod.inl) l y) : mkHistory h ≫ states f = l := by
  rw [mkHistory, states, ← Category.assoc, Subobject.factorThru_arrow, lift_fst]

theorem mkHistory_initial {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f (x ≫ coprod.inl) l y) : mkHistory h ≫ initialState f = x := by
  rw [mkHistory, initialState, ← Category.assoc, Subobject.factorThru_arrow, lift_snd_assoc,
    lift_fst]

theorem mkHistory_final {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid f (x ≫ coprod.inl) l y) : mkHistory h ≫ finalOutput f = y := by
  rw [mkHistory, finalOutput, ← Category.assoc, Subobject.factorThru_arrow, lift_snd_assoc,
    lift_snd]

variable (f)

variable (𝒩) in
/-- **The initial-state projection is monic**, by determinism. -/
theorem mono_initial : Mono (initialState (𝒩 := 𝒩) f) where
  right_cancellation {T} a b h := by
    have ha := (valid_states (𝒩 := 𝒩) f).comp a
    have hb := (valid_states (𝒩 := 𝒩) f).comp b
    rw [← Category.assoc] at ha hb
    rw [h] at ha
    obtain ⟨h₁, h₂⟩ := valid_unique ha hb
    apply (cancel_mono (historyLocus 𝒩 f).arrow).mp
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simpa only [states, Category.assoc] using h₁
    · simpa only [initialState, Category.assoc] using h
    · simpa only [finalOutput, Category.assoc] using h₂

/-- **The histories are the classified domain of the trace**, and their output is its value. -/
theorem historyObject_isPullback : IsPullback (finalOutput (𝒩 := 𝒩) f) (initialState f)
    (L Y).defined (traceMap hD hb hN f) := by
  have := mono_initial 𝒩 f
  have w : finalOutput (𝒩 := 𝒩) f ≫ (L Y).defined = initialState f ≫ traceMap hD hb hN f :=
    ((traceMap_iff hD hb hN f _ _).mpr ⟨_, valid_states f⟩).symm
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => mkHistory ((traceMap_iff hD hb hN f s.snd s.fst).mp s.condition.symm).choose_spec)
    (fun s => mkHistory_final _) (fun s => mkHistory_initial _) (fun s m h₁ h₂ => ?_)⟩⟩
  rw [← cancel_mono (initialState (𝒩 := 𝒩) f), mkHistory_initial]
  exact h₂

end Trace

/-! ## Comparison of histories -/

section Comparison

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (f' : X ⨿ V ⟶ (L (Y ⨿ V)).obj)

/-- **Witness comparisons in both directions, over the initial state and preserving the final
output, prove equality of the classified partial maps.** -/
theorem traceMap_eq_of_histories
    (h : ∀ ⦃T : C⦄ (x : T ⟶ X) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y),
      Valid f (x ≫ coprod.inl) l y → ∃ l' : T ⟶ ListObject.obj ρ 𝒩 V,
        Valid f' (x ≫ coprod.inl) l' y)
    (h' : ∀ ⦃T : C⦄ (x : T ⟶ X) (l' : T ⟶ ListObject.obj ρ 𝒩 V) (y : T ⟶ Y),
      Valid f' (x ≫ coprod.inl) l' y → ∃ l : T ⟶ ListObject.obj ρ 𝒩 U,
        Valid f (x ≫ coprod.inl) l y) :
    traceMap hD hb hN f = traceMap hD hb hN f' := by
  refine PartialMapClassifier.hom_ext _ fun x y => ?_
  rw [traceMap_iff, traceMap_iff]
  exact ⟨fun ⟨l, hl⟩ => h x l y hl, fun ⟨l', hl'⟩ => h' x l' y hl'⟩

variable {f f'}

/-- **The witness isomorphism.** A list operation in each direction which carries histories to
histories with the same initial state and output gives inverse isomorphisms of the history
objects. -/
def historyIso (φ : historyObject 𝒩 f ⟶ ListObject.obj ρ 𝒩 V)
    (hφ : Valid f' (initialState f ≫ coprod.inl) φ (finalOutput f))
    (ψ : historyObject 𝒩 f' ⟶ ListObject.obj ρ 𝒩 U)
    (hψ : Valid f (initialState f' ≫ coprod.inl) ψ (finalOutput f')) :
    historyObject 𝒩 f ≅ historyObject 𝒩 f' where
  hom := mkHistory hφ
  inv := mkHistory hψ
  hom_inv_id := by
    have := mono_initial 𝒩 f
    rw [← cancel_mono (initialState (𝒩 := 𝒩) f), Category.assoc, mkHistory_initial,
      mkHistory_initial, Category.id_comp]
  inv_hom_id := by
    have := mono_initial 𝒩 f'
    rw [← cancel_mono (initialState (𝒩 := 𝒩) f'), Category.assoc, mkHistory_initial,
      mkHistory_initial, Category.id_comp]

variable (f f') in
/-- Comparisons of histories in both directions give an isomorphism over the initial state which
preserves the final output, and whose action on the lists satisfies the relation `R` of the
comparison. -/
theorem exists_historyIso (R : ∀ ⦃T : C⦄, (T ⟶ ListObject.obj ρ 𝒩 U) →
      (T ⟶ ListObject.obj ρ 𝒩 V) → Prop)
    (h : ∀ ⦃T : C⦄ (x : T ⟶ X) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y),
      Valid f (x ≫ coprod.inl) l y → ∃ l' : T ⟶ ListObject.obj ρ 𝒩 V,
        Valid f' (x ≫ coprod.inl) l' y ∧ R l l')
    (h' : ∀ ⦃T : C⦄ (x : T ⟶ X) (l' : T ⟶ ListObject.obj ρ 𝒩 V) (y : T ⟶ Y),
      Valid f' (x ≫ coprod.inl) l' y → ∃ l : T ⟶ ListObject.obj ρ 𝒩 U,
        Valid f (x ≫ coprod.inl) l y) :
    ∃ i : historyObject 𝒩 f ≅ historyObject 𝒩 f', i.hom ≫ initialState f' = initialState f ∧
      i.hom ≫ finalOutput f' = finalOutput f ∧ R (states f) (i.hom ≫ states f') := by
  obtain ⟨φ, hφ, hR⟩ := h _ _ _ (valid_states (𝒩 := 𝒩) f)
  obtain ⟨ψ, hψ⟩ := h' _ _ _ (valid_states (𝒩 := 𝒩) f')
  refine ⟨historyIso φ hφ ψ hψ, mkHistory_initial hφ, mkHistory_final hφ, ?_⟩
  rw [show (historyIso φ hφ ψ hψ).hom ≫ states f' = φ from mkHistory_states hφ]
  exact hR

end Comparison

end TraceHistory

end EffectiveDomainTheory
