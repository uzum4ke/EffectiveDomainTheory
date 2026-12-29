import EffectiveDomainTheory.Semidecidability.RegisterRecursion

/-!
# Decided predicates and unbounded search

The programs of Lemmas 43.1 and 43.2 are searches over staged tests. This file records the small
calculus they need:

* a predicate is **decided** in `Z` when a total `Z`-recursive test is `0` exactly where it holds
  (`Oracle.Decided`); decided predicates are closed under conjunction, disjunction, negation,
  substitution of total functions, equations and bounded universal quantification;
* the Kleene predicate `T` of (3.1) is decided (`Registers.decided_T`);
* **search**: the least witness of a decided predicate, and any total function of it, is a partial
  `Z`-recursive function of the input (`Oracle.partrecIn_least`, `Oracle.partrecIn_leastOut`);
* when every witness gives the same output the least witness may be replaced by any witness
  (`Oracle.exists_least_iff`).
-/

namespace EffectiveDomainTheory.Oracle

variable {Z : Set ℕ}

/-- `j` is the least witness of `P`. -/
def Least (P : ℕ → Prop) (j : ℕ) : Prop := P j ∧ ∀ i < j, ¬ P i

theorem least_iff_eq_find {P : ℕ → Prop} [DecidablePred P] (h : ∃ j, P j) (j : ℕ) :
    Least P j ↔ j = Nat.find h := by
  rw [Least, eq_comm, Nat.find_eq_iff]

theorem exists_least {P : ℕ → Prop} (h : ∃ j, P j) : ∃ j, Least P j := by
  classical
  exact ⟨Nat.find h, (least_iff_eq_find h _).mpr rfl⟩

theorem Least.unique {P : ℕ → Prop} {j j' : ℕ} (h : Least P j) (h' : Least P j') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 j hlt)
  · exact heq
  · exact absurd h'.1 (h.2 j' hgt)

/-- **Search with a functional output**: when every witness of `P` gives the same output, the
output of the least witness is the output of any witness. -/
theorem exists_least_iff {P : ℕ → Prop} {u : ℕ → ℕ} {m : ℕ}
    (hu : ∀ j j', P j → P j' → u j = u j') :
    (∃ j, Least P j ∧ m = u j) ↔ ∃ j, P j ∧ m = u j := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj.1, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j₀, hj₀⟩ := exists_least ⟨j, hj⟩
    exact ⟨j₀, hj₀, hu _ _ hj hj₀.1⟩

/-- **A predicate decided by a total `Z`-recursive test**, with `0` for true. -/
def Decided (Z : Set ℕ) (P : ℕ → Prop) : Prop :=
  ∃ t : ℕ → ℕ, TotalIn Z t ∧ ∀ n, t n = 0 ↔ P n

namespace Decided

variable {P Q : ℕ → Prop} {f g : ℕ → ℕ}

theorem of_iff (h : Decided Z P) (e : ∀ n, P n ↔ Q n) : Decided Z Q := by
  obtain ⟨t, ht, k⟩ := h
  exact ⟨t, ht, fun n => (k n).trans (e n)⟩

theorem comp (h : Decided Z P) (hf : TotalIn Z f) : Decided Z fun n => P (f n) := by
  obtain ⟨t, ht, k⟩ := h
  exact ⟨fun n => t (f n), ht.comp hf, fun n => k (f n)⟩

theorem zero (hf : TotalIn Z f) : Decided Z fun n => f n = 0 := ⟨f, hf, fun _ => Iff.rfl⟩

theorem and (hP : Decided Z P) (hQ : Decided Z Q) : Decided Z fun n => P n ∧ Q n := by
  obtain ⟨t, ht, k⟩ := hP
  obtain ⟨t', ht', k'⟩ := hQ
  refine ⟨_, TotalIn.cond ht ht' (TotalIn.const 1), fun n => ?_⟩
  by_cases h : t n = 0
  · simp only [h, ↓reduceIte, (k n).mp h, true_and, k']
  · simp only [h, ↓reduceIte, one_ne_zero, false_iff, not_and]
    exact fun hp => absurd ((k n).mpr hp) h

theorem or (hP : Decided Z P) (hQ : Decided Z Q) : Decided Z fun n => P n ∨ Q n := by
  obtain ⟨t, ht, k⟩ := hP
  obtain ⟨t', ht', k'⟩ := hQ
  refine ⟨_, TotalIn.cond ht (TotalIn.const 0) ht', fun n => ?_⟩
  by_cases h : t n = 0
  · simp only [h, ↓reduceIte, (k n).mp h, true_or]
  · have : ¬ P n := fun hp => h ((k n).mpr hp)
    simp only [h, ↓reduceIte, this, false_or, k']

theorem not (hP : Decided Z P) : Decided Z fun n => ¬ P n := by
  obtain ⟨t, ht, k⟩ := hP
  refine ⟨_, TotalIn.cond ht (TotalIn.const 1) (TotalIn.const 0), fun n => ?_⟩
  by_cases h : t n = 0
  · simp only [h, ↓reduceIte, one_ne_zero, false_iff, not_not, ← k n]
  · simp only [h, ↓reduceIte, true_iff]
    exact fun hp => h ((k n).mpr hp)

theorem eq (hf : TotalIn Z f) (hg : TotalIn Z g) : Decided Z fun n => f n = g n := by
  classical
  refine ⟨_, ((PrimrecIn.eq .left .right).totalIn.comp (TotalIn.mkPair hf hg)), fun n => ?_⟩
  simp only [fstN_pair, sndN_pair]
  split_ifs with h <;> simp [h]

theorem const (P : Prop) : Decided Z fun _ => P := by
  classical
  refine ⟨fun _ => if P then 0 else 1, ?_, fun n => ?_⟩
  · split_ifs
    · exact TotalIn.const 0
    · exact TotalIn.const 1
  · split_ifs with h <;> simp [h]

/-- **Bounded universal quantification**: `∀ i < k, P ⟨a, i⟩` on the input `⟨a, k⟩`. The
accumulator of a primitive recursion is `0` while every tested index passes. -/
theorem ball (hP : Decided Z P) :
    Decided Z fun y => ∀ i < sndN y, P (Nat.pair (fstN y) i) := by
  obtain ⟨t, ht, k⟩ := hP
  have hg : TotalIn Z fun w => if sndN (sndN w) = 0 then t (Nat.pair (fstN w) (fstN (sndN w)))
      else 1 :=
    TotalIn.cond (TotalIn.comp .right .right)
      (ht.comp (TotalIn.mkPair .left (TotalIn.comp .left .right))) (TotalIn.const 1)
  refine ⟨_, TotalIn.prec (TotalIn.const 0) hg, fun y => ?_⟩
  simp only [fstN_pair, sndN_pair]
  generalize sndN y = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only
    split_ifs with h
    · rw [k, Nat.forall_lt_succ_right, ← ih, h]
      simp
    · simp only [false_iff, Nat.forall_lt_succ_right, not_and]
      exact fun h' => absurd (ih.mpr h') h

end Decided

/-- **Unbounded search**: the least witness `j` of `P ⟨y, j⟩` is partial recursive in `y`. -/
theorem partrecIn_least {P : ℕ → Prop} (hP : Decided Z P) :
    PartrecIn Z fun y j => Least (fun j => P (Nat.pair y j)) j := by
  obtain ⟨t, ht, k⟩ := hP
  refine (PartrecIn.rfind ht).congr fun y j => ?_
  refine and_congr (by rw [eq_comm, k]) (forall₂_congr fun i _ => ?_)
  change _ ↔ ¬ P _
  rw [← k]
  constructor
  · rintro ⟨n, hn⟩
    omega
  · intro h
    exact ⟨t (Nat.pair y i) - 1, by omega⟩

/-- **Search with output**: a total function `u ⟨y, j⟩` of the least witness `j` of `P ⟨y, j⟩`. -/
theorem partrecIn_leastOut {P : ℕ → Prop} (hP : Decided Z P) {u : ℕ → ℕ} (hu : TotalIn Z u) :
    PartrecIn Z fun y m => ∃ j, Least (fun j => P (Nat.pair y j)) j ∧ m = u (Nat.pair y j) := by
  refine (PartrecIn.comp hu (PartrecIn.pair TotalIn.id (partrecIn_least hP))).congr
    fun y m => ?_
  constructor
  · rintro ⟨_, ⟨_, j, rfl, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨_, j, rfl, hj, rfl⟩, rfl⟩

end EffectiveDomainTheory.Oracle

namespace EffectiveDomainTheory.Registers

open Oracle

/-- **The Kleene predicate (3.1) is decided** on total recursive arguments. -/
theorem decided_T (o : Syntax) {f g h k : ℕ → ℕ} (hf : TotalIn o.oracle f)
    (hg : TotalIn o.oracle g) (hh : TotalIn o.oracle h) (hk : TotalIn o.oracle k) :
    Decided o.oracle fun y => T o (f y) (g y) (h y) (k y) := by
  classical
  refine ⟨_, (primrec_T o).totalIn.comp (TotalIn.mkPair hf (TotalIn.mkPair hg
    (TotalIn.mkPair hh hk))), fun y => ?_⟩
  simp only [fstN_pair, sndN_pair]
  split_ifs with h <;> simp [h]

end EffectiveDomainTheory.Registers
