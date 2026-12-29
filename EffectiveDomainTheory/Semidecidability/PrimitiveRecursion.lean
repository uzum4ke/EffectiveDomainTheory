import EffectiveDomainTheory.Semidecidability.OracleAlgebra

/-!
# Primitive recursion relative to an oracle (§3.1)

Construction 3.6 asserts that program codes, configurations, one-step execution and bounded
simulation are primitive recursive. The earlier manuscript, *Synthetic Algorithmic Information and
Randomness*, relativizes this to an oracle `Z` in its §7.8; the manuscript has no
counterpart. `PrimrecIn Z` is the least class of total functions `ℕ → ℕ` containing zero, the
successor, the two projections of the pairing `Nat.pair` and the characteristic function of `Z`,
closed under pairing, composition and primitive recursion. It is the class `Oracle.PartrecIn Z` of
the earlier §C.1 without minimization, on total functions.

* `PrimrecIn.totalIn`: a primitive recursive function is total recursive in `Z`.
* The calculus used later: constants, conditionals, iteration with a parameter (`PrimrecIn.iter`),
  predecessor, truncated subtraction, addition, equality and order tests, and bounded universal
  quantification (`PrimrecIn.ball`).

No computability library is used.
-/

namespace EffectiveDomainTheory.Oracle

/-- `h(⟨a, k⟩)`, defined by `h(a, 0) = f(a)` and `h(a, k + 1) = g(⟨a, ⟨k, h(a, k)⟩⟩)`. -/
def precFn (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f (fstN n)) (fun k i => g (Nat.pair (fstN n) (Nat.pair k i)))
    (sndN n)

/-- **The functions primitive recursive in `Z`.** -/
inductive PrimrecIn (Z : Set ℕ) : (ℕ → ℕ) → Prop
  | zero : PrimrecIn Z fun _ => 0
  | succ : PrimrecIn Z fun n => n + 1
  | left : PrimrecIn Z fstN
  | right : PrimrecIn Z sndN
  | oracle : PrimrecIn Z (query Z)
  | pair {f g} : PrimrecIn Z f → PrimrecIn Z g → PrimrecIn Z fun n => Nat.pair (f n) (g n)
  | comp {f g} : PrimrecIn Z f → PrimrecIn Z g → PrimrecIn Z fun n => f (g n)
  | prec {f g} : PrimrecIn Z f → PrimrecIn Z g → PrimrecIn Z (precFn f g)

namespace PrimrecIn

variable {Z : Set ℕ} {f g h k t x : ℕ → ℕ}

theorem of_eq (hf : PrimrecIn Z f) (e : ∀ n, f n = g n) : PrimrecIn Z g :=
  (funext e : f = g) ▸ hf

/-- **Primitive recursive functions are total recursive.** -/
theorem totalIn (hf : PrimrecIn Z f) : TotalIn Z f := by
  induction hf with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle
  | pair _ _ ih₁ ih₂ => exact TotalIn.mkPair ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact TotalIn.comp ih₁ ih₂
  | prec _ _ ih₁ ih₂ => exact TotalIn.prec ih₁ ih₂

theorem const (a : ℕ) : PrimrecIn Z fun _ => a := by
  induction a with
  | zero => exact .zero
  | succ a ih => exact comp (f := fun n => n + 1) .succ ih

theorem id : PrimrecIn Z fun n => n := (pair .left .right).of_eq fun n => by simp

theorem fst (hf : PrimrecIn Z f) : PrimrecIn Z fun n => fstN (f n) := comp .left hf

theorem snd (hf : PrimrecIn Z f) : PrimrecIn Z fun n => sndN (f n) := comp .right hf

theorem succ' (hf : PrimrecIn Z f) : PrimrecIn Z fun n => f n + 1 := comp .succ hf

theorem query' (hf : PrimrecIn Z f) : PrimrecIn Z fun n => query Z (f n) := comp .oracle hf

/-- **Iteration with a parameter**: `n ↦ h_n(k(n))` where `h_n(0) = x(n)` and
`h_n(i + 1) = g(⟨n, ⟨i, h_n(i)⟩⟩)`. -/
theorem iter (hx : PrimrecIn Z x) (hg : PrimrecIn Z g) (hk : PrimrecIn Z k) :
    PrimrecIn Z fun n => Nat.rec (motive := fun _ => ℕ) (x n)
      (fun i y => g (Nat.pair n (Nat.pair i y))) (k n) :=
  ((prec hx hg).comp (pair id hk)).of_eq fun n => by simp [precFn]

/-- Iteration of a function of a parameter and the current value. -/
theorem iterate (hx : PrimrecIn Z x) (hg : PrimrecIn Z g) (hk : PrimrecIn Z k) :
    PrimrecIn Z fun n => (fun y => g (Nat.pair n y))^[k n] (x n) := by
  refine (iter hx (g := fun m => g (Nat.pair (fstN m) (sndN (sndN m))))
    (comp hg (pair .left (snd .right))) hk).of_eq fun n => ?_
  generalize k n = j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ← ih]; simp

/-- Iteration of a fixed function. -/
theorem iterate' (hg : PrimrecIn Z g) (hx : PrimrecIn Z x) (hk : PrimrecIn Z k) :
    PrimrecIn Z fun n => g^[k n] (x n) :=
  (iterate hx (comp hg .right) hk).of_eq fun n => by
    have : (fun y => g (sndN (Nat.pair n y))) = g := funext fun y => by simp
    rw [this]

theorem pred' (hf : PrimrecIn Z f) : PrimrecIn Z fun n => f n - 1 := by
  have h : PrimrecIn Z fun n => n - 1 :=
    ((prec (const 0) (comp .left .right)).comp (pair (const 0) id)).of_eq fun n => by
      cases n <;> simp [precFn]
  exact h.comp hf

/-- **Definition by cases** on whether `t(n)` is zero. -/
theorem cond (ht : PrimrecIn Z t) (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => if t n = 0 then f n else g n :=
  ((prec hf (comp hg .left)).comp (pair id ht)).of_eq fun n => by
    cases h : t n <;> simp [precFn]

theorem sub (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) : PrimrecIn Z fun n => f n - g n := by
  refine (iterate hf (pred' .right) hg).of_eq fun n => ?_
  generalize g n = j
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih]; simp; omega

theorem add (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) : PrimrecIn Z fun n => f n + g n := by
  refine (iterate hf (succ' .right) hg).of_eq fun n => ?_
  generalize g n = j
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih]; simp; omega

/-- The test `f(n) ≤ g(n)`, as `0` for true and `1` for false. -/
theorem le (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => if f n ≤ g n then 0 else 1 :=
  (cond (sub hf hg) (const 0) (const 1)).of_eq fun n => by
    by_cases h : f n ≤ g n <;> simp [h, Nat.sub_eq_zero_iff_le]

/-- The test `f(n) = g(n)`, as `0` for true and `1` for false. -/
theorem eq (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => if f n = g n then 0 else 1 :=
  (cond (add (sub hf hg) (sub hg hf)) (const 0) (const 1)).of_eq fun n => by
    by_cases h : f n = g n
    · simp [h]
    · simp [h]; omega

/-- Conditional on a decidable condition with a primitive recursive test. -/
theorem ite {p : ℕ → Prop} [DecidablePred p] (ht : PrimrecIn Z t) (e : ∀ n, t n = 0 ↔ p n)
    (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) : PrimrecIn Z fun n => if p n then f n else g n :=
  (cond ht hf hg).of_eq fun n => by simp only [e]

/-- Conditional on an equality. -/
theorem ite_eq {a b : ℕ → ℕ} (ha : PrimrecIn Z a) (hb : PrimrecIn Z b) (hf : PrimrecIn Z f)
    (hg : PrimrecIn Z g) : PrimrecIn Z fun n => if a n = b n then f n else g n :=
  ite (eq ha hb) (fun n => by by_cases h : a n = b n <;> simp [h]) hf hg

/-- Conditional on a strict inequality. -/
theorem ite_lt {a b : ℕ → ℕ} (ha : PrimrecIn Z a) (hb : PrimrecIn Z b) (hf : PrimrecIn Z f)
    (hg : PrimrecIn Z g) : PrimrecIn Z fun n => if a n < b n then f n else g n :=
  ite (le (succ' ha) hb) (fun n => by by_cases h : a n + 1 ≤ b n <;> simp [h] <;> omega) hf hg

/-- **Bounded universal quantification**: the test `∀ i < k(n), t(⟨n, i⟩) = 0`, as `0` for true
and `1` for false. -/
theorem ball (ht : PrimrecIn Z t) (hk : PrimrecIn Z k) :
    PrimrecIn Z fun n => if ∀ i < k n, t (Nat.pair n i) = 0 then 0 else 1 := by
  -- The accumulator is `0` while every tested index passes.
  have hb : PrimrecIn Z fun n => Nat.rec (motive := fun _ => ℕ) 0
      (fun i y => if y = 0 then (if t (Nat.pair n i) = 0 then 0 else 1) else 1) (k n) := by
    refine (iter (const 0) (g := fun m => if sndN (sndN m) = 0 then
      (if t (Nat.pair (fstN m) (fstN (sndN m))) = 0 then 0 else 1) else 1)
      (cond (snd (snd id)) (cond (comp ht (pair .left (fst .right))) (const 0) (const 1))
        (const 1)) hk).of_eq fun n => ?_
    simp
  refine hb.of_eq fun n => ?_
  have key : ∀ j, Nat.rec (motive := fun _ => ℕ) 0
      (fun i y => if y = 0 then (if t (Nat.pair n i) = 0 then 0 else 1) else 1) j =
        if ∀ i < j, t (Nat.pair n i) = 0 then 0 else 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [ih]
      have e : (∀ i < j + 1, t (Nat.pair n i) = 0) ↔
          (∀ i < j, t (Nat.pair n i) = 0) ∧ t (Nat.pair n j) = 0 :=
        ⟨fun k => ⟨fun i hi => k i (Nat.lt_succ_of_lt hi), k j (Nat.lt_succ_self j)⟩,
          fun ⟨k, k'⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (k i) (· ▸ k')⟩
      by_cases h : ∀ i < j, t (Nat.pair n i) = 0 <;>
        by_cases h' : t (Nat.pair n j) = 0 <;> simp [e, h, h']
  exact key (k n)

end PrimrecIn

end EffectiveDomainTheory.Oracle
