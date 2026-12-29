import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExponentials
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseImages

/-!
# The subobject classifier of the topos of trees (§34.6)

"The classifier at `n` consists of `p₀ ≥ ⋯ ≥ pₙ` in `Ω` ordered by implication, with restriction by
truncation."

* **The truth sequences** (`InverseDiagram.truth`). An element at stage `n` over `x : X` is a
  sequence `p : N → Ω` with `pᵢ ⇒ i ≤ n` and `pᵢ ⇒ pⱼ` for `j ≤ i` (`InverseDiagram.Sequence`), that
  is, a decreasing sequence `p₀ ≥ ⋯ ≥ pₙ`. We write `Entry w i` for `pᵢ`. Restriction to `m`
  forgets the entries above `m` (`InverseDiagram.truth_res`).
* **The characteristic map** (`InverseDiagram.characteristic`). For `S ↪ A` and `a ∈ Aₙ`, `pᵢ` is
  `r_{in} a ∈ Sᵢ` (`InverseDiagram.entry_characteristic`).
* **Pullback of the all-true sequence** tests the last entry (`InverseDiagram.at_classified`) and
  recovers `S`; naturality forces the earlier entries (`InverseDiagram.entry_iff_last`). So `Ω_𝒯`
  classifies subobjects (`InverseDiagram.truthRepresentation`).

With finite limits, regularity and the exponentials this is the elementary topos structure, over
every `X`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {S T X : C} {𝒩 : NumeralObject C}
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω)

namespace InverseDiagram

/-! ## Truth sequences -/

variable (𝒩 Ω) in
/-- Sequences of truth values. -/
abbrev Sequences : C := (ihom 𝒩.N).obj Ω

/-- The entry `pᵢ` holds. -/
abbrev Entry (p : T ⟶ Sequences 𝒩 Ω) (i : T ⟶ 𝒩.N) : Prop :=
  Truth.Holds ρ (FunctionValue.app p i)

variable {ρ} in
theorem Entry.comp {p : T ⟶ Sequences 𝒩 Ω} {i : T ⟶ 𝒩.N} (h : Entry ρ p i) (e : S ⟶ T) :
    Entry ρ (e ≫ p) (e ≫ i) := by
  rw [Entry, ← FunctionValue.comp_app]
  exact holds_precomp h e

theorem sequences_ext {p q : T ⟶ Sequences 𝒩 Ω}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), Entry ρ (e ≫ p) i ↔ Entry ρ (e ≫ q) i) : p = q :=
  FunctionValue.app_ext fun S e i => Truth.ext (ρ := ρ) fun S' d => by
    have k := h (d ≫ e) (d ≫ i)
    rw [Category.assoc, Category.assoc] at k
    rwa [FunctionValue.comp_app, FunctionValue.comp_app]

/-- **The decreasing sequences** `p₀ ≥ ⋯ ≥ pₙ`, at generalized elements. The entries above `n` are
false, so a sequence of length `n + 1` has one such code. -/
structure Sequence (n : T ⟶ 𝒩.N) (p : T ⟶ Sequences 𝒩 Ω) : Prop where
  le : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), Entry ρ (e ≫ p) i →
    𝒩.le.Factors (lift i (e ≫ n))
  decreasing : ∀ ⦃S : C⦄ (e : S ⟶ T) (i j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift j i) →
    Entry ρ (e ≫ p) i → Entry ρ (e ≫ p) j

/-- `{(i, ((n, x), p)) | pᵢ}`. -/
def entryLocus : Subobject (𝒩.N ⊗ ((𝒩.N ⊗ X) ⊗ Sequences 𝒩 Ω)) :=
  pull (FunctionValue.app (snd _ _ ≫ snd _ _) (fst _ _)) (Truth.value ρ)

theorem factors_entryLocus (i : T ⟶ 𝒩.N) (c : T ⟶ 𝒩.N ⊗ X) (p : T ⟶ Sequences 𝒩 Ω) :
    (entryLocus ρ).Factors (lift i (lift c p)) ↔ Entry ρ p i := by
  rw [entryLocus, holds_pull, FunctionValue.comp_app, lift_snd_assoc, lift_snd, lift_fst]

/-- The decreasing sequences, as a predicate on `((n, x), p)`. -/
def sequences : Subobject ((𝒩.N ⊗ X) ⊗ Sequences 𝒩 Ω) :=
  includesOn ρ 𝒩.N (entryLocus ρ)
      (pull (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _)) 𝒩.le) ⊓
    includesOn ρ (𝒩.N ⊗ 𝒩.N)
      (pull (fst _ _ ≫ lift (snd _ _) (fst _ _)) 𝒩.le ⊓
        pull (lift (fst _ _ ≫ fst _ _) (snd _ _)) (entryLocus ρ))
      (pull (lift (fst _ _ ≫ snd _ _) (snd _ _)) (entryLocus ρ))

theorem factors_sequences (n : T ⟶ 𝒩.N) (x : T ⟶ X) (p : T ⟶ Sequences 𝒩 Ω) :
    (sequences ρ).Factors (lift (lift n x) p) ↔ Sequence ρ n p := by
  simp only [sequences, holds_inf, holds_includesOn, comp_lift]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun S e i hi => ?_, fun S e i j hij hi => ?_⟩
    · have k := h₁ e i ((factors_entryLocus ρ i _ _).mpr hi)
      simpa only [holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc] using k
    · have k := h₂ e (lift i j)
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_fst, lift_snd,
        factors_entryLocus] at k
      exact k ⟨hij, hi⟩
  · intro h
    refine ⟨fun S e i hi => ?_, fun S e q hq => ?_⟩
    · simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc]
      exact h.le e i ((factors_entryLocus ρ i _ _).mp hi)
    · obtain ⟨i, j, rfl⟩ := exists_eq_lift q
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_fst, lift_snd,
        factors_entryLocus] at hq ⊢
      exact h.decreasing e i j hq.1 hq.2

variable (X 𝒩) in
/-- The total object of the truth sequences. -/
abbrev truthTotal : C := (sequences (𝒩 := 𝒩) (X := X) ρ : C)

/-- The length `n` of a truth sequence. -/
def truthStage : truthTotal X 𝒩 ρ ⟶ 𝒩.N := (sequences ρ).arrow ≫ fst _ _ ≫ fst _ _

/-- The base point of a truth sequence. -/
def truthBase : truthTotal X 𝒩 ρ ⟶ X := (sequences ρ).arrow ≫ fst _ _ ≫ snd _ _

/-- The entries of a truth sequence. -/
def entries : truthTotal X 𝒩 ρ ⟶ Sequences 𝒩 Ω := (sequences ρ).arrow ≫ snd _ _

theorem truth_sequence (w : T ⟶ truthTotal X 𝒩 ρ) :
    Sequence ρ (w ≫ truthStage ρ) (w ≫ entries ρ) := by
  rw [← factors_sequences ρ _ (w ≫ truthBase ρ)]
  have e : lift (lift (w ≫ truthStage ρ) (w ≫ truthBase ρ)) (w ≫ entries ρ) =
      w ≫ (sequences ρ).arrow := by
    simp only [truthStage, truthBase, entries, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [e]
  exact Subobject.factors_comp_arrow w

/-- A truth sequence is determined by its length, its base point and its entries. -/
theorem truth_ext {w w' : T ⟶ truthTotal X 𝒩 ρ} (h₁ : w ≫ truthStage ρ = w' ≫ truthStage ρ)
    (h₂ : w ≫ truthBase ρ = w' ≫ truthBase ρ)
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      Entry ρ (e ≫ w ≫ entries ρ) i ↔ Entry ρ (e ≫ w' ≫ entries ρ) i) : w = w' := by
  have h₄ := sequences_ext ρ h₃
  apply (cancel_mono (sequences ρ).arrow).mp
  have e : ∀ w : T ⟶ truthTotal X 𝒩 ρ, w ≫ (sequences ρ).arrow =
      lift (lift (w ≫ truthStage ρ) (w ≫ truthBase ρ)) (w ≫ entries ρ) := by
    intro w
    simp only [truthStage, truthBase, entries, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [e, e, h₁, h₂, h₄]

theorem exists_truth {n : T ⟶ 𝒩.N} (x : T ⟶ X) {p : T ⟶ Sequences 𝒩 Ω} (h : Sequence ρ n p) :
    ∃ w : T ⟶ truthTotal X 𝒩 ρ, w ≫ truthStage ρ = n ∧ w ≫ truthBase ρ = x ∧
      w ≫ entries ρ = p := by
  have hw := Subobject.factorThru_arrow (sequences ρ) _ ((factors_sequences ρ n x p).mpr h)
  refine ⟨(sequences ρ).factorThru _ ((factors_sequences ρ n x p).mpr h), ?_, ?_, ?_⟩
  · rw [truthStage, ← Category.assoc, hw, lift_fst_assoc, lift_fst]
  · rw [truthBase, ← Category.assoc, hw, lift_fst_assoc, lift_snd]
  · rw [entries, ← Category.assoc, hw, lift_snd]

/-- **Comprehension for truth sequences.** A predicate `P(i, t)` with `P(i, t) ⇒ i ≤ n(t)`, which is
inherited by smaller `i`, is the sequence of entries of one element. -/
theorem exists_truth_of (n : T ⟶ 𝒩.N) (x : T ⟶ X) (P : Subobject (𝒩.N ⊗ T))
    (hle : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), P.Factors (lift i e) →
      𝒩.le.Factors (lift i (e ≫ n)))
    (hdec : ∀ ⦃S : C⦄ (e : S ⟶ T) (i j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift j i) →
      P.Factors (lift i e) → P.Factors (lift j e)) :
    ∃ w : T ⟶ truthTotal X 𝒩 ρ, w ≫ truthStage ρ = n ∧ w ≫ truthBase ρ = x ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
        Entry ρ (e ≫ w ≫ entries ρ) i ↔ P.Factors (lift i e) := by
  have hp : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      Entry ρ (e ≫ FunctionValue.lam (Truth.name ρ P)) i ↔ P.Factors (lift i e) := by
    intro S e i
    rw [Entry, FunctionValue.app_lam, Truth.holds_name]
  obtain ⟨w, h₁, h₂, h₃⟩ := exists_truth ρ x (n := n) (p := FunctionValue.lam (Truth.name ρ P))
    ⟨fun S e i h => hle e i ((hp e i).mp h),
      fun S e i j hij h => (hp e j).mpr (hdec e i j hij ((hp e i).mp h))⟩
  exact ⟨w, h₁, h₂, fun S e i => by rw [h₃, hp]⟩

variable (X 𝒩) in
/-- Restriction by truncation. -/
def TruthRes ⦃T : C⦄ (w : T ⟶ truthTotal X 𝒩 ρ) (m : T ⟶ 𝒩.N) (w' : T ⟶ truthTotal X 𝒩 ρ) :
    Prop :=
  𝒩.le.Factors (lift m (w ≫ truthStage ρ)) ∧ w' ≫ truthStage ρ = m ∧
    w' ≫ truthBase ρ = w ≫ truthBase ρ ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      Entry ρ (e ≫ w' ≫ entries ρ) i ↔
        𝒩.le.Factors (lift i (e ≫ m)) ∧ Entry ρ (e ≫ w ≫ entries ρ) i

variable (X 𝒩) in
theorem isRestriction_truth :
    IsRestriction (truthTotal X 𝒩 ρ) (truthStage ρ) (truthBase ρ) (TruthRes X 𝒩 ρ) where
  comp S T e a b m h := by
    refine ⟨?_, ?_, ?_, fun S' d i => ?_⟩
    · rw [Category.assoc]
      exact 𝒩.le_precomp h.1 e
    · rw [Category.assoc, h.2.1]
    · rw [Category.assoc, Category.assoc, h.2.2.1]
    · have k := h.2.2.2 (d ≫ e) i
      simpa only [Category.assoc] using k
  ex T w m h := by
    let P : Subobject (𝒩.N ⊗ T) := pull (lift (fst _ _) (snd _ _ ≫ m)) 𝒩.le ⊓
      pull (FunctionValue.app (snd _ _ ≫ w ≫ entries ρ) (fst _ _)) (Truth.value ρ)
    have hP : ∀ {S : C} (i : S ⟶ 𝒩.N) (e : S ⟶ T), P.Factors (lift i e) ↔
        𝒩.le.Factors (lift i (e ≫ m)) ∧ Entry ρ (e ≫ w ≫ entries ρ) i := by
      intro S i e
      simp only [P, holds_inf, holds_pull, comp_lift, FunctionValue.comp_app, lift_fst,
        lift_snd_assoc]
    have hs := truth_sequence ρ w
    obtain ⟨w', h₁, h₂, h₃⟩ := exists_truth_of ρ m (w ≫ truthBase ρ) P
      (fun S e i hi => ((hP i e).mp hi).1) (fun S e i j hij hi => by
        rw [hP] at hi ⊢
        exact ⟨𝒩.le_trans hij hi.1, hs.decreasing e i j hij hi.2⟩)
    exact ⟨w', h, h₁, h₂, fun S e i => (h₃ e i).trans (hP i e)⟩
  unique T a b c m h h' := truth_ext ρ (h.2.1.trans h'.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm)
    fun S e i => (h.2.2.2 e i).trans (h'.2.2.2 e i).symm
  le T a b m h := h.1
  stage T a b m h := h.2.1
  base T a b m h := h.2.2.1
  refl T a := ⟨𝒩.le_refl _, rfl, rfl, fun S e i => by
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    exact (truth_sequence ρ a).le e i h⟩
  trans T a b c m k h h' := by
    have hk := h'.1
    rw [h.2.1] at hk
    refine ⟨𝒩.le_trans hk h.1, h'.2.1, h'.2.2.1.trans h.2.2.1, fun S e i => ?_⟩
    rw [h'.2.2.2 e i, h.2.2.2 e i]
    refine ⟨fun hi => ⟨hi.1, hi.2.2⟩, fun hi => ⟨hi.1, ?_, hi.2⟩⟩
    refine 𝒩.le_trans hi.1 ?_
    exact 𝒩.le_precomp hk e

variable (X 𝒩) in
/-- **The object of truth values of the topos of trees**: at `n` the decreasing sequences
`p₀ ≥ ⋯ ≥ pₙ` in `Ω`, with restriction by truncation. -/
def truth : InverseDiagram 𝒩 X := ofRelation (isRestriction_truth X 𝒩 ρ)

theorem truth_res (w : T ⟶ (truth X 𝒩 ρ).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (truth X 𝒩 ρ).total) :
    (truth X 𝒩 ρ).Res w m w' ↔ TruthRes X 𝒩 ρ w m w' :=
  ofRelation_res (isRestriction_truth X 𝒩 ρ) w m w'

/-- The entry `pᵢ` of an element of `Ω_𝒯`. -/
abbrev EntryAt (w : T ⟶ (truth X 𝒩 ρ).total) (i : T ⟶ 𝒩.N) : Prop :=
  Entry ρ (w ≫ entries (𝒩 := 𝒩) (X := X) ρ) i

variable {ρ}

/-- **Naturality forces the earlier entries**: `pᵢ` is the last entry of the restriction to
`i`. -/
theorem entry_iff_last {w w' : T ⟶ (truth X 𝒩 ρ).total} {i : T ⟶ 𝒩.N}
    (h : (truth X 𝒩 ρ).Res w i w') :
    EntryAt ρ w i ↔ EntryAt ρ w' (w' ≫ (truth X 𝒩 ρ).stage) := by
  have h' := (truth_res ρ w i w').mp h
  have hi : w' ≫ (truth X 𝒩 ρ).stage = i := h.stage
  have k := h'.2.2.2 (𝟙 T) i
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at k
  rw [hi, EntryAt, EntryAt, k]
  exact ⟨fun h => ⟨𝒩.le_refl i, h⟩, fun h => h.2⟩

/-! ## Characteristic maps -/

variable {A B : InverseDiagram 𝒩 X}

variable (ρ) in
/-- The elements of `Ω_𝒯` whose last entry is true. -/
def lastEntry : Subobject (truth X 𝒩 ρ).total :=
  pull (FunctionValue.app (entries (𝒩 := 𝒩) (X := X) ρ) (truthStage ρ)) (Truth.value ρ)

theorem factors_lastEntry (w : T ⟶ (truth X 𝒩 ρ).total) :
    (lastEntry ρ).Factors w ↔ EntryAt ρ w (w ≫ (truth X 𝒩 ρ).stage) := by
  rw [lastEntry, holds_pull, FunctionValue.comp_app]
  rfl

variable (X 𝒩 ρ) in
theorem isClosed_lastEntry : IsClosed (truth X 𝒩 ρ) (lastEntry ρ) := by
  intro T a b m h ha
  rw [factors_lastEntry] at ha ⊢
  have k := (truth_sequence ρ a).decreasing (𝟙 T) (a ≫ truthStage ρ) m h.le (by
    rw [Category.id_comp]
    exact ha)
  rw [Category.id_comp] at k
  exact (entry_iff_last h).mp k

variable (X 𝒩 ρ) in
/-- The subobject `true` of `Ω_𝒯`: the all-true sequences. -/
def trueLocus : Subobject (truth X 𝒩 ρ) := ofStages _ (isClosed_lastEntry X 𝒩 ρ)

theorem at_trueLocus (w : T ⟶ (truth X 𝒩 ρ).total) :
    At (trueLocus X 𝒩 ρ) w ↔ EntryAt ρ w (w ≫ (truth X 𝒩 ρ).stage) := by
  rw [trueLocus, at_ofStages, factors_lastEntry]

/-- The all-true sequences: `true` holds at `w` when every entry up to the stage is true. -/
theorem at_trueLocus_iff_all (w : T ⟶ (truth X 𝒩 ρ).total) :
    At (trueLocus X 𝒩 ρ) w ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      𝒩.le.Factors (lift i (e ≫ w ≫ (truth X 𝒩 ρ).stage)) → EntryAt ρ (e ≫ w) i := by
  rw [at_trueLocus]
  constructor
  · intro h S e i hi
    have k := (truth_sequence ρ w).decreasing e (e ≫ w ≫ (truth X 𝒩 ρ).stage) i hi
      (h.comp e)
    rwa [← Category.assoc] at k
  · intro h
    have k := h (𝟙 T) (w ≫ (truth X 𝒩 ρ).stage) (by
      rw [Category.id_comp]
      exact 𝒩.le_refl _)
    rwa [Category.id_comp] at k

variable (ρ)

/-- `{(i, a) | i ≤ stage a, a|ᵢ ∈ P}`. -/
def restrictionLocus (P : Subobject A) : Subobject (𝒩.N ⊗ A.total) :=
  pull (lift (snd _ _) (fst _ _))
    ((Subobject.«exists» (𝒩.below A.stage).arrow).obj (pull A.restrict (stages P)))

theorem factors_restrictionLocus (P : Subobject A) (i : T ⟶ 𝒩.N) (a : T ⟶ A.total) :
    (restrictionLocus P).Factors (lift i a) ↔ ∃ b, A.Res a i b ∧ At P b := by
  rw [restrictionLocus, holds_pull, comp_lift, lift_snd, lift_fst]
  constructor
  · intro h
    have hle : (𝒩.below A.stage).Factors (lift a i) := by
      obtain ⟨S, e, he, v, hv, -⟩ := (holds_exists _ _ _).mp h
      have := he
      refine holds_of_cover e ?_
      rw [← hv]
      exact Subobject.factors_comp_arrow v
    obtain ⟨b, hb⟩ := exists_res ((𝒩.factors_below _ _ _).mp hle)
    refine ⟨b, hb, ?_⟩
    obtain ⟨S, e, he, v, hv, hP⟩ := (holds_exists _ _ _).mp h
    have := he
    refine holds_of_cover e ?_
    rw [holds_pull] at hP
    rwa [(hb.comp e).unique ⟨v, by rw [hv, comp_lift], rfl⟩]
  · rintro ⟨b, ⟨v, hv, rfl⟩, hP⟩
    exact (holds_exists _ _ _).mpr (Locally.here ⟨v, by rw [hv, Category.id_comp],
      (holds_pull _ _ _).mpr hP⟩)

theorem exists_characteristic (P : Subobject A) :
    ∃ w : A.total ⟶ truthTotal X 𝒩 ρ, w ≫ truthStage ρ = A.stage ∧ w ≫ truthBase ρ = A.base ∧
      ∀ ⦃S : C⦄ (e : S ⟶ A.total) (i : S ⟶ 𝒩.N),
        Entry ρ (e ≫ w ≫ entries ρ) i ↔ (restrictionLocus P).Factors (lift i e) := by
  refine exists_truth_of ρ A.stage A.base (restrictionLocus P) (fun S e i h => ?_)
    (fun S e i j hij h => ?_)
  · obtain ⟨b, hb, -⟩ := (factors_restrictionLocus P i e).mp h
    exact hb.le
  · obtain ⟨b, hb, hP⟩ := (factors_restrictionLocus P i e).mp h
    obtain ⟨c, hc⟩ := exists_res (A := A) (a := e) (m := j) (𝒩.le_trans hij hb.le)
    exact (factors_restrictionLocus P j e).mpr ⟨c, hc, hP.res (hb.through hij hc)⟩

/-- **The characteristic map** of `P ↪ A`: at `a ∈ Aₙ` the entry `pᵢ` is `r_{in} a ∈ Pᵢ`. -/
def characteristic (P : Subobject A) : A ⟶ truth X 𝒩 ρ where
  arrow := (exists_characteristic ρ P).choose
  stage := (exists_characteristic ρ P).choose_spec.1
  base := (exists_characteristic ρ P).choose_spec.2.1
  natural T a b m h := by
    obtain ⟨h₁, h₂, h₃⟩ := (exists_characteristic ρ P).choose_spec
    refine (truth_res ρ _ _ _).mpr ⟨?_, ?_, ?_, fun S e i => ?_⟩
    · rw [Category.assoc, h₁]
      exact h.le
    · rw [Category.assoc, h₁, h.stage]
    · rw [Category.assoc, Category.assoc, h₂, h.base]
    · rw [Category.assoc, Category.assoc, ← Category.assoc e, ← Category.assoc e, h₃, h₃,
        factors_restrictionLocus, factors_restrictionLocus]
      constructor
      · rintro ⟨c, hc, hP⟩
        have hl := hc.le
        rw [Category.assoc, h.stage] at hl
        exact ⟨hl, c, (h.comp e).trans hc, hP⟩
      · rintro ⟨hl, c, hc, hP⟩
        exact ⟨c, (h.comp e).through hl hc, hP⟩

/-- **The entries of the characteristic map**: `pᵢ` is `r_{in} a ∈ Pᵢ`. -/
theorem entry_characteristic (P : Subobject A) (a : T ⟶ A.total) (i : T ⟶ 𝒩.N) :
    EntryAt ρ (a ≫ (characteristic ρ P).arrow) i ↔ ∃ b, A.Res a i b ∧ At P b := by
  rw [EntryAt, Category.assoc, ← factors_restrictionLocus]
  exact (exists_characteristic ρ P).choose_spec.2.2 a i

/-- **Pullback of the all-true sequence** tests the last entry. -/
theorem at_classified (χ : A ⟶ truth X 𝒩 ρ) (a : T ⟶ A.total) :
    At ((Subobject.pullback χ).obj (trueLocus X 𝒩 ρ)) a ↔
      EntryAt ρ (a ≫ χ.arrow) (a ≫ A.stage) := by
  rw [at_pull, at_trueLocus, stage_comp]

/-- Morphisms to `Ω_𝒯` are determined by their last entries. -/
theorem truth_hom_ext {χ χ' : A ⟶ truth X 𝒩 ρ}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ A.total),
      EntryAt ρ (a ≫ χ.arrow) (a ≫ A.stage) ↔ EntryAt ρ (a ≫ χ'.arrow) (a ≫ A.stage)) :
    χ = χ' := by
  have hle : ∀ (χ χ' : A ⟶ truth X 𝒩 ρ), (∀ ⦃T : C⦄ (a : T ⟶ A.total),
      EntryAt ρ (a ≫ χ.arrow) (a ≫ A.stage) → EntryAt ρ (a ≫ χ'.arrow) (a ≫ A.stage)) →
      ∀ ⦃S : C⦄ (a : S ⟶ A.total) (i : S ⟶ 𝒩.N), EntryAt ρ (a ≫ χ.arrow) i →
        EntryAt ρ (a ≫ χ'.arrow) i := by
    intro χ χ' h S a i hi
    have hl := (truth_sequence ρ (a ≫ χ.arrow)).le (𝟙 S) i (by rwa [Category.id_comp])
    rw [Category.id_comp] at hl
    have hs : (a ≫ χ.arrow) ≫ truthStage ρ = a ≫ A.stage := stage_comp χ a
    rw [hs] at hl
    obtain ⟨b, hb⟩ := exists_res hl
    have k := (entry_iff_last (χ.natural hb)).mp hi
    rw [stage_comp] at k
    refine (entry_iff_last (χ'.natural hb)).mpr ?_
    rw [stage_comp]
    exact h b k
  apply hom_ext
  refine truth_ext ρ (χ.stage.trans χ'.stage.symm) (χ.base.trans χ'.base.symm) fun S a i => ?_
  rw [← Category.assoc, ← Category.assoc]
  exact ⟨hle χ χ' (fun T b => (h b).mp) a i, hle χ' χ (fun T b => (h b).mpr) a i⟩

theorem classified_characteristic (P : Subobject A) :
    (Subobject.pullback (characteristic ρ P)).obj (trueLocus X 𝒩 ρ) = P := by
  refine ext_at fun T a => ?_
  rw [at_classified, entry_characteristic]
  exact ⟨fun ⟨b, hb, hP⟩ => by rwa [← hb.unique (Res.refl a)], fun h => ⟨a, Res.refl a, h⟩⟩

variable (X 𝒩) in
/-- **`Ω_𝒯` classifies the subobjects of inverse diagrams over `X`.** -/
def truthRepresentation : SubobjectRepresentableBy (truth X 𝒩 ρ) where
  homEquiv {A} :=
    { toFun := fun χ => (Subobject.pullback χ).obj (trueLocus X 𝒩 ρ)
      invFun := characteristic ρ
      left_inv := fun χ => truth_hom_ext ρ fun T a => by
        rw [← at_classified, ← at_classified, classified_characteristic]
      right_inv := classified_characteristic ρ }
  homEquiv_comp {A B} f χ := by
    have h := Subobject.pullback_comp f χ (trueLocus X 𝒩 ρ)
    exact h

/-- The subobject named by a truth sequence, on elements. -/
theorem at_homEquiv (χ : A ⟶ truth X 𝒩 ρ) (a : T ⟶ A.total) :
    At ((truthRepresentation X 𝒩 ρ).homEquiv χ) a ↔
      EntryAt ρ (a ≫ χ.arrow) (a ≫ A.stage) := by
  exact at_classified ρ χ a

end InverseDiagram

end EffectiveDomainTheory
