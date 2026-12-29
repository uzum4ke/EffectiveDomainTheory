import EffectiveDomainTheory.DomainTheory.ChainSuprema
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseDiagrams
import EffectiveDomainTheory.PartialFunctions.SortedGraphs
import EffectiveDomainTheory.Semidecidability.Compactness

/-!
# Finite increasing prefixes (Definition 36.7)

For an internal poset `D` the object `C_n D = Mon(T_n, D)` consists of the increasing tuples
`x₀ ≤ ⋯ ≤ x_n`. Here `n` is a generic numeral, so the tuples are not external lists.

* **The code** (`NumeralObject.prefixes`). A prefix extends to a sequence by repeating its last
  entry, and is determined by that sequence. So a prefix of length `n` is an increasing sequence
  `x : N → D` with `x_i = x_{min(i, n)}`. The object of prefixes is the subobject of `N × D^N` of
  these pairs `(n, x)`.
* **It is `Mon(T_n, D)`** (`NumeralObject.prefixEquiv`): in every context the prefixes of length `n`
  are the monotone maps from `T_n = {i | i ≤ n}` to `D`.
* **Entries** (`NumeralObject.entry`), the last entry (`NumeralObject.lastOf`), and truncation
  (`NumeralObject.Takes`), which keeps the entries up to `m`.
* **Comprehension** (`NumeralObject.exists_prefix`): a family which increases up to `n` is the
  family of entries of a unique prefix.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X Y Γ : C}

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## The minimum of two numerals -/

theorem le_of_lt {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i k)) : 𝒩.le.Factors (lift i k) :=
  (𝒩.factors_le_iff_lt i k).mpr (𝒩.lt_succ_of_lt h)

variable (ρ) in
theorem isDecidable_le : Truth.IsDecidable ρ 𝒩.le := (𝒩.isDecidable_lt ρ).pull _

variable (ρ) in
include ρ in
/-- `m ≤ n` or `n ≤ m`. -/
theorem le_cases (m n : T ⟶ 𝒩.N) {R : Subobject Γ} {w : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ m) (e ≫ n)) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ n) (e ≫ m)) → R.Factors (e ≫ w)) :
    R.Factors w :=
  trichotomy ρ m n (fun _ e h => h₁ e (𝒩.le_of_lt h))
    (fun _ e h => h₁ e (by rw [h]; exact 𝒩.le_refl _)) (fun _ e h => h₂ e (𝒩.le_of_lt h))

variable (ρ) in
include ρ in
theorem hom_ext_le (m n : T ⟶ 𝒩.N) {f g : T ⟶ X}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ m) (e ≫ n)) → e ≫ f = e ≫ g)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ n) (e ≫ m)) → e ≫ f = e ≫ g) :
    f = g :=
  (factors_graph_id f g).mp (𝒩.le_cases ρ m n
    (fun S e he => by rw [comp_lift]; exact (factors_graph_id _ _).mpr (h₁ e he))
    (fun S e he => by rw [comp_lift]; exact (factors_graph_id _ _).mpr (h₂ e he)))

variable (ρ) in
include ρ in
theorem le_antisymm {m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n))
    (h' : 𝒩.le.Factors (lift n m)) : m = n := by
  have key : ∀ {S : C} (e : S ⟶ T) {a b : T ⟶ 𝒩.N}, 𝒩.lt.Factors (lift (e ≫ a) (e ≫ b)) →
      𝒩.le.Factors (lift b a) → Truth.Degenerate ρ S := by
    intro S e a b hab hba
    have k := (𝒩.factors_le_iff_lt _ _).mp (𝒩.le_precomp hba e)
    refine (Truth.holds_falsum ρ (𝟙 S)).mp ?_
    refine 𝒩.lt_succ_cases ρ k (R := Truth.falsum ρ S) (w := 𝟙 S) (fun V d hd => ?_)
      fun V d hd => ?_
    · have k' := holds_precomp hab d
      rw [comp_lift] at k'
      exact (𝒩.degenerate_of_lt_self ρ (𝒩.lt_trans k' hd)).factors _ _
    · have k' := holds_precomp hab d
      rw [comp_lift, hd] at k'
      exact (𝒩.degenerate_of_lt_self ρ k').factors _ _
  refine (factors_graph_id m n).mp (trichotomy ρ m n (fun S e he => ?_) (fun S e he => ?_)
    fun S e he => ?_)
  · exact (key e he h').factors _ _
  · rw [comp_lift, he]
    exact (factors_graph_id _ _).mpr rfl
  · exact (key e he h).factors _ _

variable (ρ) in
include ρ in
/-- `i < k` and `k ≤ i` make the context degenerate. -/
theorem degenerate_of_lt_le {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i k))
    (h' : 𝒩.le.Factors (lift k i)) : Truth.Degenerate ρ T := by
  have e := 𝒩.le_antisymm ρ (𝒩.le_of_lt h) h'
  rw [e] at h
  exact 𝒩.degenerate_of_lt_self ρ h

/-- The order of `D` may be proved by the cases `i ≤ n` and `n < i`. -/
theorem relates_of_le_cases (D : OmegaCat ρ) (i n : T ⟶ 𝒩.N) {a b : T ⟶ D.carrier}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ i) (e ≫ n)) →
      D.relates (e ≫ a) (e ≫ b))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ n) (e ≫ i)) →
      D.relates (e ≫ a) (e ≫ b)) : D.relates a b :=
  trichotomy ρ i n (R := D.matrix) (w := lift a b)
    (fun S e h => by rw [comp_lift]; exact h₁ e (𝒩.le_of_lt h))
    (fun S e h => by rw [comp_lift]; exact h₁ e (by rw [h]; exact 𝒩.le_refl _))
    (fun S e h => by rw [comp_lift]; exact h₂ e h)

variable (ρ) in
/-- The minimum of two numerals. -/
def min : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N := Truth.cond (𝒩.isDecidable_le ρ) (fst _ _) (snd _ _)

variable (ρ) in
theorem min_of_le {i n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i n)) : lift i n ≫ 𝒩.min ρ = i := by
  rw [min, Truth.cond_pos _ _ _ h, lift_fst]

variable (ρ) in
theorem min_of_ge {i n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift n i)) : lift i n ≫ 𝒩.min ρ = n := by
  refine (𝒩.isDecidable_le ρ).hom_ext (lift i n) (fun S e he => ?_) fun S e he => ?_
  · rw [comp_lift] at he
    rw [← Category.assoc, comp_lift, 𝒩.min_of_le ρ he]
    exact 𝒩.le_antisymm ρ he (𝒩.le_precomp h e)
  · rw [← Category.assoc, min, Truth.cond_neg _ _ _ he, comp_lift, lift_snd]

variable (ρ) in
theorem min_self (n : T ⟶ 𝒩.N) : lift n n ≫ 𝒩.min ρ = n := 𝒩.min_of_le ρ (𝒩.le_refl n)

variable (ρ) in
theorem min_le_right (i n : T ⟶ 𝒩.N) : 𝒩.le.Factors (lift (lift i n ≫ 𝒩.min ρ) n) := by
  refine 𝒩.le_cases ρ i n (fun S e he => ?_) fun S e he => ?_
  · rw [comp_lift, ← Category.assoc, comp_lift, 𝒩.min_of_le ρ he]
    exact he
  · rw [comp_lift, ← Category.assoc, comp_lift, 𝒩.min_of_ge ρ he]
    exact 𝒩.le_refl _

variable (ρ) in
theorem min_le_left (i n : T ⟶ 𝒩.N) : 𝒩.le.Factors (lift (lift i n ≫ 𝒩.min ρ) i) := by
  refine 𝒩.le_cases ρ i n (fun S e he => ?_) fun S e he => ?_
  · rw [comp_lift, ← Category.assoc, comp_lift, 𝒩.min_of_le ρ he]
    exact 𝒩.le_refl _
  · rw [comp_lift, ← Category.assoc, comp_lift, 𝒩.min_of_ge ρ he]
    exact he

variable (ρ) in
theorem le_min {i m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i m)) (h' : 𝒩.le.Factors (lift i n)) :
    𝒩.le.Factors (lift i (lift m n ≫ 𝒩.min ρ)) := by
  refine 𝒩.le_cases ρ m n (fun S e he => ?_) fun S e he => ?_
  · rw [comp_lift, ← Category.assoc, comp_lift, 𝒩.min_of_le ρ he]
    exact 𝒩.le_precomp h e
  · rw [comp_lift, ← Category.assoc, comp_lift, 𝒩.min_of_ge ρ he]
    exact 𝒩.le_precomp h' e

variable (ρ) in
theorem min_mono {i j n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i j)) :
    𝒩.le.Factors (lift (lift i n ≫ 𝒩.min ρ) (lift j n ≫ 𝒩.min ρ)) :=
  𝒩.le_min ρ (𝒩.le_trans (𝒩.min_le_left ρ i n) h) (𝒩.min_le_right ρ i n)

variable (ρ) in
/-- `min(min(i, n), m) = min(i, m)` for `m ≤ n`. -/
theorem min_min {i m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n)) :
    lift (lift i n ≫ 𝒩.min ρ) m ≫ 𝒩.min ρ = lift i m ≫ 𝒩.min ρ := by
  refine 𝒩.le_antisymm ρ (𝒩.min_mono ρ (𝒩.min_le_left ρ i n)) (𝒩.le_min ρ (𝒩.le_min ρ
    (𝒩.min_le_left ρ i m) (𝒩.le_trans (𝒩.min_le_right ρ i m) h)) (𝒩.min_le_right ρ i m))

/-! ## Increasing sequences as elements -/

variable (D : OmegaCat ρ)

/-- Sequences in `D`. -/
abbrev Seqs : C := (ihom 𝒩.N).obj D.carrier

/-- The sequence `x` is increasing, at a generalized element. -/
def Increases (x : T ⟶ 𝒩.Seqs D) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (i j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i j) →
    D.relates (FunctionValue.app (e ≫ x) i) (FunctionValue.app (e ≫ x) j)

/-- The increasing sequences. -/
def increasingSeqs : Subobject (𝒩.Seqs D) :=
  includesOn ρ (𝒩.N ⊗ 𝒩.N) (pull (fst _ _) 𝒩.le)
    (pull (lift (FunctionValue.app (snd _ _) (fst _ _ ≫ fst _ _))
      (FunctionValue.app (snd _ _) (fst _ _ ≫ snd _ _))) D.matrix)

theorem factors_increasingSeqs (x : T ⟶ 𝒩.Seqs D) :
    (𝒩.increasingSeqs D).Factors x ↔ 𝒩.Increases D x := by
  rw [increasingSeqs, holds_includesOn]
  have key : ∀ {S : C} (e : S ⟶ T) (i j : S ⟶ 𝒩.N),
      ((pull (fst _ _) 𝒩.le : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ 𝒩.Seqs D)).Factors
          (lift (lift i j) (e ≫ x)) ↔ 𝒩.le.Factors (lift i j)) ∧
        ((pull (lift (FunctionValue.app (snd _ _) (fst _ _ ≫ fst _ _))
          (FunctionValue.app (snd _ _) (fst _ _ ≫ snd _ _))) D.matrix).Factors
            (lift (lift i j) (e ≫ x)) ↔
          D.relates (FunctionValue.app (e ≫ x) i) (FunctionValue.app (e ≫ x) j)) := by
    intro S e i j
    constructor
    · rw [holds_pull, lift_fst]
    · rw [holds_pull, comp_lift, FunctionValue.comp_app, FunctionValue.comp_app, lift_snd,
        lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd]
  constructor
  · intro h S e i j hij
    exact ((key e i j).2).mp (h e (lift i j) ((key e i j).1.mpr hij))
  · intro h S e p hp
    obtain ⟨i, j, rfl⟩ := exists_eq_lift p
    exact (key e i j).2.mpr (h e i j ((key e i j).1.mp hp))

variable {𝒩 D} in
theorem Increases.comp {x : T ⟶ 𝒩.Seqs D} (h : 𝒩.Increases D x) (e : S ⟶ T) :
    𝒩.Increases D (e ≫ x) := fun V d i j hij => by
  rw [← Category.assoc]
  exact h (d ≫ e) i j hij

/-- `x ↦ (i ↦ x_{min(i, n)})`: truncation at `n`, followed by repetition of the last entry. -/
def cutAt : 𝒩.N ⊗ 𝒩.Seqs D ⟶ 𝒩.Seqs D :=
  FunctionValue.lam (FunctionValue.app (snd _ _ ≫ snd _ _)
    (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.min ρ))

theorem cutAt_app (n : T ⟶ 𝒩.N) (x : T ⟶ 𝒩.Seqs D) (i : T ⟶ 𝒩.N) :
    FunctionValue.app (lift n x ≫ 𝒩.cutAt D) i =
      FunctionValue.app x (lift i n ≫ 𝒩.min ρ) := by
  rw [cutAt, FunctionValue.app_lam, FunctionValue.comp_app, lift_snd_assoc, lift_snd,
    ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, lift_fst]

theorem comp_cutAt_app (e : S ⟶ T) (n : T ⟶ 𝒩.N) (x : T ⟶ 𝒩.Seqs D) (i : S ⟶ 𝒩.N) :
    FunctionValue.app (e ≫ lift n x ≫ 𝒩.cutAt D) i =
      FunctionValue.app (e ≫ x) (lift i (e ≫ n) ≫ 𝒩.min ρ) := by
  rw [← Category.assoc, comp_lift, cutAt_app]

variable {𝒩 D} in
theorem Increases.cut {x : T ⟶ 𝒩.Seqs D} (h : 𝒩.Increases D x) (n : T ⟶ 𝒩.N) :
    𝒩.Increases D (lift n x ≫ 𝒩.cutAt D) := fun S e i j hij => by
  rw [comp_cutAt_app, comp_cutAt_app]
  exact h e _ _ (𝒩.min_mono ρ hij)

/-! ## Prefixes -/

/-- **The increasing prefixes** `(n, x₀ ≤ ⋯ ≤ x_n)`, coded by the sequences which repeat the last
entry. -/
def prefixes : Subobject (𝒩.N ⊗ 𝒩.Seqs D) :=
  pull (snd _ _) (𝒩.increasingSeqs D) ⊓ equalizerSubobject (𝒩.cutAt D) (snd _ _)

theorem factors_prefixes (n : T ⟶ 𝒩.N) (x : T ⟶ 𝒩.Seqs D) :
    (𝒩.prefixes D).Factors (lift n x) ↔ 𝒩.Increases D x ∧ lift n x ≫ 𝒩.cutAt D = x := by
  rw [prefixes, holds_inf, holds_pull, lift_snd, factors_increasingSeqs,
    equalizerSubobject_factors_iff, lift_snd]

/-- The object `Σ_n C_n D` of prefixes. -/
abbrev Prefix : C := (𝒩.prefixes D : C)

/-- The length `n` of a prefix `x₀ ≤ ⋯ ≤ x_n`. -/
def len : 𝒩.Prefix D ⟶ 𝒩.N := (𝒩.prefixes D).arrow ≫ fst _ _

/-- The sequence which repeats the last entry of a prefix. -/
def repeated : 𝒩.Prefix D ⟶ 𝒩.Seqs D := (𝒩.prefixes D).arrow ≫ snd _ _

variable {𝒩 D}

/-- The entry `x_i`. For `i ≥ n` it is the last entry `x_n`. -/
abbrev entry (w : T ⟶ 𝒩.Prefix D) (i : T ⟶ 𝒩.N) : T ⟶ D.carrier :=
  FunctionValue.app (w ≫ 𝒩.repeated D) i

/-- The last entry. -/
abbrev lastOf (w : T ⟶ 𝒩.Prefix D) : T ⟶ D.carrier := entry w (w ≫ 𝒩.len D)

theorem comp_entry (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix D) (i : T ⟶ 𝒩.N) :
    e ≫ entry w i = entry (e ≫ w) (e ≫ i) := by
  rw [entry, FunctionValue.comp_app]
  exact congrArg (fun t => FunctionValue.app t (e ≫ i)) (Category.assoc e w _).symm

theorem comp_lastOf (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix D) : e ≫ lastOf w = lastOf (e ≫ w) := by
  exact (comp_entry e w _).trans
    (congrArg (fun t => entry (e ≫ w) t) (Category.assoc e w _).symm)

theorem prefix_arrow (w : T ⟶ 𝒩.Prefix D) :
    w ≫ (𝒩.prefixes D).arrow = lift (w ≫ 𝒩.len D) (w ≫ 𝒩.repeated D) := by
  rw [len, repeated, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

theorem prefix_spec (w : T ⟶ 𝒩.Prefix D) : 𝒩.Increases D (w ≫ 𝒩.repeated D) ∧
    lift (w ≫ 𝒩.len D) (w ≫ 𝒩.repeated D) ≫ 𝒩.cutAt D = w ≫ 𝒩.repeated D := by
  rw [← factors_prefixes, ← prefix_arrow]
  exact Subobject.factors_comp_arrow w

/-- The entries increase. -/
theorem entry_mono (w : T ⟶ 𝒩.Prefix D) {i j : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i j)) :
    D.relates (entry w i) (entry w j) := by
  have k := (prefix_spec w).1 (𝟙 T) i j h
  rwa [Category.id_comp] at k

/-- After the last entry the code repeats it. -/
theorem entry_min (w : T ⟶ 𝒩.Prefix D) (i : T ⟶ 𝒩.N) :
    entry w (lift i (w ≫ 𝒩.len D) ≫ 𝒩.min ρ) = entry w i := by
  have k := 𝒩.cutAt_app D (w ≫ 𝒩.len D) (w ≫ 𝒩.repeated D) i
  rw [(prefix_spec w).2] at k
  exact k.symm

theorem entry_of_ge (w : T ⟶ 𝒩.Prefix D) {i : T ⟶ 𝒩.N}
    (h : 𝒩.le.Factors (lift (w ≫ 𝒩.len D) i)) : entry w i = lastOf w := by
  rw [← entry_min, 𝒩.min_of_ge ρ h]

/-- Every entry is below the last one. -/
theorem entry_le_last (w : T ⟶ 𝒩.Prefix D) (i : T ⟶ 𝒩.N) : D.relates (entry w i) (lastOf w) := by
  rw [← entry_min]
  exact entry_mono w (𝒩.min_le_right ρ _ _)

/-- A prefix is determined by its length and its entries `x_i`, `i ≤ n`. -/
theorem prefix_ext {w w' : T ⟶ 𝒩.Prefix D} (hl : w ≫ 𝒩.len D = w' ≫ 𝒩.len D)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ w ≫ 𝒩.len D)) →
      entry (e ≫ w) i = entry (e ≫ w') i) : w = w' := by
  apply (cancel_mono (𝒩.prefixes D).arrow).mp
  rw [prefix_arrow, prefix_arrow, hl]
  congr 1
  refine FunctionValue.app_ext fun S e i => ?_
  rw [← Category.assoc, ← Category.assoc]
  change entry (e ≫ w) i = entry (e ≫ w') i
  rw [← entry_min (e ≫ w), ← entry_min (e ≫ w'), Category.assoc, Category.assoc, ← hl]
  exact h e _ (𝒩.min_le_right ρ _ _)

/-- **Comprehension for prefixes.** A family `a(i, t)` which increases for `i ≤ n(t)` is the family
of entries of a prefix of length `n`. -/
theorem exists_prefix (n : T ⟶ 𝒩.N) (a : 𝒩.N ⊗ T ⟶ D.carrier)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i j) →
      𝒩.le.Factors (lift j (e ≫ n)) → D.relates (lift i e ≫ a) (lift j e ≫ a)) :
    ∃ w : T ⟶ 𝒩.Prefix D, w ≫ 𝒩.len D = n ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      𝒩.le.Factors (lift i (e ≫ n)) → entry (e ≫ w) i = lift i e ≫ a := by
  let b : 𝒩.N ⊗ T ⟶ D.carrier := lift (lift (fst _ _) (snd _ _ ≫ n) ≫ 𝒩.min ρ) (snd _ _) ≫ a
  have hb : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      FunctionValue.app (e ≫ FunctionValue.lam b) i =
        lift (lift i (e ≫ n) ≫ 𝒩.min ρ) e ≫ a := by
    intro S e i
    rw [FunctionValue.app_lam, comp_lift_assoc, lift_snd, ← Category.assoc, comp_lift, lift_fst,
      lift_snd_assoc]
  have hx : (𝒩.prefixes D).Factors (lift n (FunctionValue.lam b)) := by
    rw [factors_prefixes]
    refine ⟨fun S e i j hij => ?_, FunctionValue.app_ext fun S e i => ?_⟩
    · rw [hb, hb]
      exact h e _ _ (𝒩.min_mono ρ hij) (𝒩.min_le_right ρ _ _)
    · rw [comp_cutAt_app, hb, hb, 𝒩.min_of_le ρ (𝒩.min_le_right ρ _ _)]
  have hw := Subobject.factorThru_arrow (𝒩.prefixes D) _ hx
  have hr : (𝒩.prefixes D).factorThru _ hx ≫ 𝒩.repeated D = FunctionValue.lam b := by
    rw [repeated, ← Category.assoc, hw, lift_snd]
  refine ⟨(𝒩.prefixes D).factorThru _ hx, ?_, fun S e i hi => ?_⟩
  · rw [len, ← Category.assoc, hw, lift_fst]
  · rw [entry, Category.assoc, hr, hb, 𝒩.min_of_le ρ hi]

/-! ### Truncation -/

/-- `w'` is the truncation of `w` to its entries up to `m`. -/
structure Takes (w : T ⟶ 𝒩.Prefix D) (m : T ⟶ 𝒩.N) (w' : T ⟶ 𝒩.Prefix D) : Prop where
  le : 𝒩.le.Factors (lift m (w ≫ 𝒩.len D))
  len : w' ≫ 𝒩.len D = m
  entry : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ m)) →
    entry (e ≫ w') i = entry (e ≫ w) i

theorem Takes.comp {w w' : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (h : Takes w m w') (e : S ⟶ T) :
    Takes (e ≫ w) (e ≫ m) (e ≫ w') where
  le := by
    rw [Category.assoc]
    exact 𝒩.le_precomp h.le e
  len := by rw [Category.assoc, h.len]
  entry V d i hi := by
    rw [← Category.assoc] at hi ⊢
    rw [← Category.assoc]
    exact h.entry (d ≫ e) i hi

theorem exists_takes (w : T ⟶ 𝒩.Prefix D) (m : T ⟶ 𝒩.N)
    (h : 𝒩.le.Factors (lift m (w ≫ 𝒩.len D))) : ∃ w', Takes w m w' := by
  have ha : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      lift i e ≫ entry (snd 𝒩.N T ≫ w) (fst _ _) = entry (e ≫ w) i := by
    intro S e i
    rw [comp_entry, lift_snd_assoc, lift_fst]
  obtain ⟨w', hl, he⟩ := exists_prefix m (entry (snd 𝒩.N T ≫ w) (fst _ _))
    (fun S e i j hij _ => by
      rw [ha, ha]
      exact entry_mono (e ≫ w) hij)
  exact ⟨w', h, hl, fun S e i hi => (he e i hi).trans (ha e i)⟩

theorem Takes.unique {w w₁ w₂ : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (h₁ : Takes w m w₁)
    (h₂ : Takes w m w₂) : w₁ = w₂ :=
  prefix_ext (h₁.len.trans h₂.len.symm) fun S e i hi => by
    rw [h₁.len] at hi
    rw [h₁.entry e i hi, h₂.entry e i hi]

theorem takes_self (w : T ⟶ 𝒩.Prefix D) : Takes w (w ≫ 𝒩.len D) w :=
  ⟨𝒩.le_refl _, rfl, fun _ _ _ _ => rfl⟩

theorem Takes.trans {w w₁ w₂ : T ⟶ 𝒩.Prefix D} {m k : T ⟶ 𝒩.N} (h₁ : Takes w m w₁)
    (h₂ : Takes w₁ k w₂) : Takes w k w₂ := by
  have hk := h₂.le
  rw [h₁.len] at hk
  refine ⟨𝒩.le_trans hk h₁.le, h₂.len, fun S e i hi => ?_⟩
  rw [h₂.entry e i hi, h₁.entry e i (𝒩.le_trans hi (𝒩.le_precomp hk e))]

/-- The last entry of the truncation to `m` is `x_m`. -/
theorem Takes.last {w w' : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (h : Takes w m w') :
    lastOf w' = NumeralObject.entry w m := by
  have k := h.entry (𝟙 T) m (by rw [Category.id_comp]; exact 𝒩.le_refl m)
  rw [Category.id_comp, Category.id_comp] at k
  rw [lastOf, h.len, k]

/-! ### Prefixes as monotone maps -/

variable (𝒩 D) in
/-- The monotone maps from `T_n = {i | i ≤ n}` to `D`, for `n` in a context `T`. -/
def MonotoneMaps (n : T ⟶ 𝒩.N) : Type v :=
  {f : (𝒩.below n : C) ⟶ D.carrier // ∀ ⦃S : C⦄ (a b : S ⟶ (𝒩.below n : C)),
    a ≫ (𝒩.below n).arrow ≫ fst _ _ = b ≫ (𝒩.below n).arrow ≫ fst _ _ →
      𝒩.le.Factors (lift (a ≫ (𝒩.below n).arrow ≫ snd _ _) (b ≫ (𝒩.below n).arrow ≫ snd _ _)) →
        D.relates (a ≫ f) (b ≫ f)}

/-- The element `i ≤ n(t)` of `T_n`. -/
def belowAt {n : T ⟶ 𝒩.N} (e : S ⟶ T) (i : S ⟶ 𝒩.N) (h : 𝒩.le.Factors (lift i (e ≫ n))) :
    S ⟶ (𝒩.below n : C) := (𝒩.below n).factorThru (lift e i) ((𝒩.factors_below n e i).mpr h)

@[simp] theorem belowAt_arrow {n : T ⟶ 𝒩.N} (e : S ⟶ T) (i : S ⟶ 𝒩.N)
    (h : 𝒩.le.Factors (lift i (e ≫ n))) : belowAt e i h ≫ (𝒩.below n).arrow = lift e i :=
  Subobject.factorThru_arrow _ _ _

theorem below_eq {n : T ⟶ 𝒩.N} (a : S ⟶ (𝒩.below n : C)) :
    ∃ (e : S ⟶ T) (i : S ⟶ 𝒩.N) (h : 𝒩.le.Factors (lift i (e ≫ n))), a = belowAt e i h := by
  have k : lift (a ≫ (𝒩.below n).arrow ≫ fst _ _) (a ≫ (𝒩.below n).arrow ≫ snd _ _) =
      a ≫ (𝒩.below n).arrow := by
    rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  refine ⟨a ≫ (𝒩.below n).arrow ≫ fst _ _, a ≫ (𝒩.below n).arrow ≫ snd _ _,
    (𝒩.factors_below n _ _).mp (by rw [k]; exact Subobject.factors_comp_arrow a),
    (cancel_mono (𝒩.below n).arrow).mp ?_⟩
  rw [belowAt_arrow, k]

/-- A monotone map on `T_n` is the family of entries of a prefix. -/
theorem exists_monotone (n : T ⟶ 𝒩.N) (f : 𝒩.MonotoneMaps D n) :
    ∃ w : T ⟶ 𝒩.Prefix D, w ≫ 𝒩.len D = n ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N)
      (h : 𝒩.le.Factors (lift i (e ≫ n))), entry (e ≫ w) i = belowAt e i h ≫ f.val := by
  let a : 𝒩.N ⊗ T ⟶ D.carrier := belowAt (snd 𝒩.N T) (lift (fst _ _) (snd _ _ ≫ n) ≫ 𝒩.min ρ)
    (𝒩.min_le_right ρ _ _) ≫ f.val
  have ha : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N) (h : 𝒩.le.Factors (lift i (e ≫ n))),
      lift i e ≫ a = belowAt e i h ≫ f.val := by
    intro S e i h
    rw [← Category.assoc]
    congr 1
    apply (cancel_mono (𝒩.below n).arrow).mp
    rw [Category.assoc, belowAt_arrow, belowAt_arrow, comp_lift, lift_snd, ← Category.assoc,
      comp_lift, lift_fst, lift_snd_assoc, 𝒩.min_of_le ρ h]
  obtain ⟨w, hl, he⟩ := exists_prefix n a fun S e i j hij hj => by
    rw [ha e i (𝒩.le_trans hij hj), ha e j hj]
    refine f.property _ _ ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, belowAt_arrow, belowAt_arrow, lift_fst, lift_fst]
    · rw [← Category.assoc, ← Category.assoc, belowAt_arrow, belowAt_arrow, lift_snd, lift_snd]
      exact hij
  exact ⟨w, hl, fun S e i h => (he e i h).trans (ha e i h)⟩

/-- The monotone map of a prefix. -/
def monotoneOf {n : T ⟶ 𝒩.N} (w : T ⟶ 𝒩.Prefix D) : (𝒩.below n : C) ⟶ D.carrier :=
  entry (((𝒩.below n).arrow ≫ fst _ _) ≫ w) ((𝒩.below n).arrow ≫ snd _ _)

theorem belowAt_monotoneOf {n : T ⟶ 𝒩.N} (w : T ⟶ 𝒩.Prefix D) (e : S ⟶ T) (i : S ⟶ 𝒩.N)
    (h : 𝒩.le.Factors (lift i (e ≫ n))) : belowAt e i h ≫ monotoneOf w = entry (e ≫ w) i := by
  rw [monotoneOf, comp_entry, ← Category.assoc, ← Category.assoc, ← Category.assoc, belowAt_arrow,
    lift_fst, lift_snd]

/-- **`C_n D = Mon(T_n, D)`**: in every context, the prefixes of length `n` are the monotone maps
from the initial segment `T_n` to `D`. -/
def prefixEquiv (n : T ⟶ 𝒩.N) :
    {w : T ⟶ 𝒩.Prefix D // w ≫ 𝒩.len D = n} ≃ 𝒩.MonotoneMaps D n where
  toFun w := ⟨monotoneOf w.val, fun S a b h h' => by
    obtain ⟨e, i, hi, rfl⟩ := below_eq a
    obtain ⟨e', j, hj, rfl⟩ := below_eq b
    rw [← Category.assoc, ← Category.assoc, belowAt_arrow, belowAt_arrow] at h h'
    rw [lift_fst, lift_fst] at h
    rw [lift_snd, lift_snd] at h'
    subst h
    rw [belowAt_monotoneOf, belowAt_monotoneOf]
    exact entry_mono _ h'⟩
  invFun f := ⟨(exists_monotone n f).choose, (exists_monotone n f).choose_spec.1⟩
  left_inv w := Subtype.ext (prefix_ext
    ((exists_monotone n _).choose_spec.1.trans w.property.symm) fun S e i hi => by
      rw [(exists_monotone n _).choose_spec.1] at hi
      rw [(exists_monotone n _).choose_spec.2 e i hi, belowAt_monotoneOf])
  right_inv f := Subtype.ext (by
    change monotoneOf (exists_monotone n f).choose = f.val
    obtain ⟨e, i, hi, h⟩ := below_eq (𝟙 (𝒩.below n : C))
    rw [← Category.id_comp (monotoneOf _), h, belowAt_monotoneOf,
      (exists_monotone n f).choose_spec.2 e i hi, ← h, Category.id_comp])

end NumeralObject

end EffectiveDomainTheory
