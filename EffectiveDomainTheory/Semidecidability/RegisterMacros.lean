import EffectiveDomainTheory.Semidecidability.StructuredRegisters

/-!
# Register macros (§3.1)

§3.1: "the register-program constructions of composition, primitive recursion, and minimization are
executable by register programs". This file writes the arithmetic of coded pairs as structured
register programs.

* `Cmd.Uses c r`: the register `r` occurs in `c`. A register which does not occur keeps its value
  and may be changed beforehand (`Cmd.Runs.frame`).
* Moving, adding, copying and truncated subtraction of registers (`Cmd.clear`, `Cmd.addTo`,
  `Cmd.copy`, `Cmd.subFrom`), multiplication (`Cmd.mulAdd`), and a zero test (`Cmd.ifz`).
* **Pairs.** `Cmd.pairWith n` replaces register `0` by `⟨R n, R 0⟩`. The components of a coded
  pair are found by counting through the enumeration of pairs (`Cmd.next`, `pair_nextPair`): `n`
  steps from `(0, 0)` reach `unpair n` (`unpair_eq_iterate`). This gives `Cmd.fst` and `Cmd.snd`.
-/

noncomputable section

namespace EffectiveDomainTheory.Registers

open Function (update)

/-- Close an equation between register files built by updates. -/
macro "regs_eq" : tactic =>
  `(tactic| (funext i; simp only [Function.update_apply]; split_ifs <;>
    first | rfl | contradiction | omega | (subst_vars; omega) | (subst_vars; simp_all) | simp_all))

namespace Cmd

variable {Z : Set ℕ}

/-! ## Registers of a program -/

/-- The register `s` occurs in `c`. -/
def Uses : Cmd → ℕ → Prop
  | skip, _ => False
  | inc r, s => r = s
  | dec r, s => r = s
  | query r, s => r = s
  | seq c d, s => c.Uses s ∨ d.Uses s
  | loop r c, s => r = s ∨ c.Uses s

/-- The registers of `c` are below `B`. -/
def Below (c : Cmd) (B : ℕ) : Prop := ∀ r, c.Uses r → r < B

theorem Below.mono {c : Cmd} {B B' : ℕ} (h : c.Below B) (hB : B ≤ B') : c.Below B' :=
  fun r hr => lt_of_lt_of_le (h r hr) hB

theorem Below.not_uses {c : Cmd} {B r : ℕ} (h : c.Below B) (hr : B ≤ r) : ¬ c.Uses r :=
  fun h' => absurd (h r h') (by omega)

theorem Runs.of_eq {c : Cmd} {R R₁ R₂ : ℕ → ℕ} (h : Runs Z c R R₁) (e : R₁ = R₂) :
    Runs Z c R R₂ := e ▸ h

/-- **Frame.** A register which does not occur in `c` keeps its value, and may be set to any value
beforehand. -/
theorem Runs.frame {c : Cmd} {R R' : ℕ → ℕ} (h : Runs Z c R R') {r : ℕ} (hr : ¬ c.Uses r) :
    R' r = R r ∧ ∀ v, Runs Z c (update R r v) (update R' r v) := by
  induction h with
  | skip R => exact ⟨rfl, fun v => .skip _⟩
  | inc s R =>
    have hs : s ≠ r := hr
    exact ⟨by simp [hs.symm], fun v =>
      (Runs.inc s (update R r v)).of_eq (by regs_eq)⟩
  | dec s R =>
    have hs : s ≠ r := hr
    exact ⟨by simp [hs.symm], fun v =>
      (Runs.dec s (update R r v)).of_eq (by regs_eq)⟩
  | query s R =>
    have hs : s ≠ r := hr
    exact ⟨by simp [hs.symm], fun v =>
      (Runs.query s (update R r v)).of_eq (by regs_eq)⟩
  | seq _ _ ih₁ ih₂ =>
    have hr' : ¬ _ ∧ ¬ _ := not_or.mp hr
    obtain ⟨e₁, k₁⟩ := ih₁ hr'.1
    obtain ⟨e₂, k₂⟩ := ih₂ hr'.2
    exact ⟨e₂.trans e₁, fun v => .seq (k₁ v) (k₂ v)⟩
  | loopZero h0 =>
    rename_i s c R
    have hr' : ¬ s = r ∧ ¬ _ := not_or.mp hr
    exact ⟨rfl, fun v => .loopZero (by rwa [Function.update_of_ne hr'.1])⟩
  | loopStep h0 _ _ ih₁ ih₂ =>
    rename_i s c R R₁ R₂ _ _
    have hr' : ¬ s = r ∧ ¬ c.Uses r := not_or.mp hr
    obtain ⟨e₁, k₁⟩ := ih₁ hr'.2
    obtain ⟨e₂, k₂⟩ := ih₂ hr
    exact ⟨e₂.trans e₁, fun v =>
      .loopStep (by rwa [Function.update_of_ne hr'.1]) (k₁ v) (k₂ v)⟩

theorem Runs.preserves {c : Cmd} {R R' : ℕ → ℕ} (h : Runs Z c R R') {r : ℕ} (hr : ¬ c.Uses r) :
    R' r = R r := (h.frame hr).1

theorem Runs.update {c : Cmd} {R R' : ℕ → ℕ} (h : Runs Z c R R') {r : ℕ} (hr : ¬ c.Uses r)
    (v : ℕ) : Runs Z c (update R r v) (update R' r v) := (h.frame hr).2 v

/-! ## Moving numbers between registers -/

/-- `R r := 0`. -/
def clear (r : ℕ) : Cmd := loop r (dec r)

theorem runs_clear (r : ℕ) (R : ℕ → ℕ) : Runs Z (clear r) R (update R r 0) := by
  induction h : R r generalizing R with
  | zero => exact (Runs.loopZero h).of_eq (by regs_eq)
  | succ k ih =>
    refine .loopStep (by omega) (.dec r R) ((ih _ (by simp [h])).of_eq (by regs_eq))

@[simp] theorem uses_clear (r s : ℕ) : (clear r).Uses s ↔ r = s := by simp [clear, Uses]

/-- `R s := R s + R r`, `R r := 0`. -/
def addTo (r s : ℕ) : Cmd := loop r (seq (dec r) (inc s))

theorem runs_addTo {r s : ℕ} (h : r ≠ s) (R : ℕ → ℕ) :
    Runs Z (addTo r s) R (update (update R s (R s + R r)) r 0) := by
  induction hk : R r generalizing R with
  | zero => exact (Runs.loopZero hk).of_eq (by regs_eq)
  | succ k ih =>
    refine .loopStep (by omega) (.seq (.dec r R) (.inc s _)) ((ih _ ?_).of_eq ?_)
    · simp only [Function.update_apply]; split_ifs <;> omega
    · regs_eq

@[simp] theorem uses_addTo (r s t : ℕ) : (addTo r s).Uses t ↔ r = t ∨ s = t := by
  simp [addTo, Uses]

/-- `R s := R s + R r`, `R t := R t + R r`, `R r := 0`. -/
def addTo2 (r s t : ℕ) : Cmd := loop r (seq (dec r) (seq (inc s) (inc t)))

theorem runs_addTo2 {r s t : ℕ} (h₁ : r ≠ s) (h₂ : r ≠ t) (h₃ : s ≠ t) (R : ℕ → ℕ) :
    Runs Z (addTo2 r s t) R (update (update (update R s (R s + R r)) t (R t + R r)) r 0) := by
  induction hk : R r generalizing R with
  | zero => exact (Runs.loopZero hk).of_eq (by regs_eq)
  | succ k ih =>
    refine .loopStep (by omega) (.seq (.dec r R) (.seq (.inc s _) (.inc t _))) ((ih _ ?_).of_eq ?_)
    · simp only [Function.update_apply]; split_ifs <;> omega
    · regs_eq

@[simp] theorem uses_addTo2 (r s t u : ℕ) : (addTo2 r s t).Uses u ↔ r = u ∨ s = u ∨ t = u := by
  simp [addTo2, Uses]

/-- `R s := R s + R r`, keeping `R r`, through the empty register `t`. -/
def copy (r s t : ℕ) : Cmd := seq (addTo2 r s t) (addTo t r)

theorem runs_copy {r s t : ℕ} (h₁ : r ≠ s) (h₂ : r ≠ t) (h₃ : s ≠ t) {R : ℕ → ℕ}
    (ht : R t = 0) : Runs Z (copy r s t) R (update R s (R s + R r)) :=
  .seq (runs_addTo2 h₁ h₂ h₃ R) ((runs_addTo h₂.symm _).of_eq (by regs_eq))

@[simp] theorem uses_copy (r s t u : ℕ) : (copy r s t).Uses u ↔ r = u ∨ s = u ∨ t = u := by
  simp only [copy, Uses, uses_addTo2, uses_addTo]
  tauto

/-- `R s := R s - R r` (truncated), `R r := 0`. -/
def subFrom (r s : ℕ) : Cmd := loop r (seq (dec r) (dec s))

theorem runs_subFrom {r s : ℕ} (h : r ≠ s) (R : ℕ → ℕ) :
    Runs Z (subFrom r s) R (update (update R s (R s - R r)) r 0) := by
  induction hk : R r generalizing R with
  | zero => exact (Runs.loopZero hk).of_eq (by regs_eq)
  | succ k ih =>
    refine .loopStep (by omega) (.seq (.dec r R) (.dec s _)) ((ih _ ?_).of_eq ?_)
    · simp only [Function.update_apply]; split_ifs <;> omega
    · regs_eq

@[simp] theorem uses_subFrom (r s t : ℕ) : (subFrom r s).Uses t ↔ r = t ∨ s = t := by
  simp [subFrom, Uses]

/-- `R t := R t + R r * R s`, keeping `R s`, `R r := 0`, through the empty register `u`. -/
def mulAdd (r s t u : ℕ) : Cmd := loop r (seq (dec r) (copy s t u))

theorem runs_mulAdd {r s t u : ℕ} (h₁ : r ≠ s) (h₂ : r ≠ t) (h₃ : r ≠ u) (h₄ : s ≠ t)
    (h₅ : s ≠ u) (h₆ : t ≠ u) {R : ℕ → ℕ} (hu : R u = 0) :
    Runs Z (mulAdd r s t u) R (update (update R t (R t + R r * R s)) r 0) := by
  induction hk : R r generalizing R with
  | zero => exact (Runs.loopZero hk).of_eq (by regs_eq)
  | succ k ih =>
    refine .loopStep (by omega) (.seq (.dec r R) (runs_copy h₄ h₅ h₆ ?_)) ((ih ?_ ?_).of_eq ?_)
    · simp only [Function.update_apply]; split_ifs <;> omega
    · simp only [Function.update_apply]; split_ifs <;> omega
    · simp only [Function.update_apply]; split_ifs <;> omega
    · funext i
      simp only [Function.update_apply]
      split_ifs <;> subst_vars <;> first | rfl | omega | (simp only [Nat.succ_mul]; omega)

@[simp] theorem uses_mulAdd (r s t u v : ℕ) :
    (mulAdd r s t u).Uses v ↔ r = v ∨ s = v ∨ t = v ∨ u = v := by
  simp only [mulAdd, Uses, uses_copy]
  tauto

theorem Runs.congr {c : Cmd} {R R' S S' : ℕ → ℕ} (h : Runs Z c R R') (e : R = S) (e' : R' = S') :
    Runs Z c S S' := e ▸ e' ▸ h

/-- `R t := R y - R x` (truncated), through the empty registers `t`, `s`, `u`. -/
def diff (x y t s u : ℕ) : Cmd := seq (copy y t u) (seq (copy x s u) (subFrom s t))

theorem runs_diff {x y t s u : ℕ} (h : [x, y, t, s, u].Nodup) {R : ℕ → ℕ} (ht : R t = 0)
    (hs : R s = 0) (hu : R u = 0) : Runs Z (diff x y t s u) R (update R t (R y - R x)) := by
  simp [List.nodup_cons] at h
  have hyt : y ≠ t := by omega
  have hyu : y ≠ u := by omega
  have htu : t ≠ u := by omega
  have hxs : x ≠ s := by omega
  have hxu : x ≠ u := by omega
  have hsu : s ≠ u := by omega
  have hst : s ≠ t := by omega
  refine .seq (runs_copy hyt hyu htu hu) (.seq (runs_copy hxs hxu hsu ?_) ?_)
  · simp only [Function.update_apply]; split_ifs <;> omega
  · have hxt : x ≠ t := by omega
    exact (runs_subFrom hst _).of_eq (by regs_eq)

@[simp] theorem uses_diff (x y t s u v : ℕ) :
    (diff x y t s u).Uses v ↔ x = v ∨ y = v ∨ t = v ∨ s = v ∨ u = v := by
  simp only [diff, Uses, uses_copy, uses_subFrom]
  tauto

/-- **Zero test**: run `A` if `R T = 0`, and `B` otherwise, with the empty flag `F`. The register
`T` is emptied. -/
def ifz (T F : ℕ) (A B : Cmd) : Cmd :=
  seq (inc F) (seq (loop T (seq (clear T) (seq B (dec F)))) (loop F (seq (dec F) A)))

theorem runs_ifz_zero {T F : ℕ} {A B : Cmd} (hTF : T ≠ F) (hA : ¬ A.Uses F) {R R' : ℕ → ℕ}
    (hT : R T = 0) (hF : R F = 0) (h : Runs Z A R R') : Runs Z (ifz T F A B) R R' := by
  refine .seq (.inc F R) (.seq (.loopZero ?_) (.loopStep ?_ (.seq (.dec F _) (h.congr ?_ rfl))
    (.loopZero ?_)))
  · simp [Function.update_of_ne hTF, hT]
  · simp
  · regs_eq
  · rw [h.preserves hA, hF]

theorem runs_ifz_succ {T F : ℕ} {A B : Cmd} (hTF : T ≠ F) (hBF : ¬ B.Uses F) (hBT : ¬ B.Uses T)
    {R R' : ℕ → ℕ} (hT : R T ≠ 0) (hF : R F = 0) (h : Runs Z B (update R T 0) R') :
    Runs Z (ifz T F A B) R R' := by
  have hF' : R' F = 0 := by rw [h.preserves hBF, Function.update_of_ne (Ne.symm hTF), hF]
  have hT' : R' T = 0 := by rw [h.preserves hBT, Function.update_self]
  have e : update (update R' F 1) F (update R' F 1 F - 1) = R' := by regs_eq
  refine .seq (.inc F R) (.seq (.loopStep ?_ (.seq (runs_clear T _) (.seq
    ((h.update hBF 1).congr ?_ rfl) (.dec F _))) (.loopZero ?_)) ((Runs.loopZero hF').congr
      e.symm rfl))
  · simpa [Function.update_of_ne hTF] using hT
  · regs_eq
  · simp [Function.update_of_ne hTF, hT']

@[simp] theorem uses_ifz (T F : ℕ) (A B : Cmd) (v : ℕ) :
    (ifz T F A B).Uses v ↔ T = v ∨ F = v ∨ A.Uses v ∨ B.Uses v := by
  simp only [ifz, Uses, uses_clear]
  tauto

end Cmd

/-! ## Coded pairs -/

/-- The successor of `(a, b)` in the enumeration of pairs by their codes. -/
def nextPair (a b : ℕ) : ℕ × ℕ :=
  if a < b then (a + 1, if a + 1 < b then b else 0) else (if b < a then a else 0, b + 1)

theorem pair_nextPair (a b : ℕ) :
    Nat.pair (nextPair a b).1 (nextPair a b).2 = Nat.pair a b + 1 := by
  rcases lt_trichotomy a b with h | rfl | h
  · by_cases h' : a + 1 < b
    · have e : nextPair a b = (a + 1, b) := by simp [nextPair, h, h']
      rw [e]; dsimp only; rw [Nat.pair, Nat.pair, ite_eq_left h, ite_eq_left h']
      omega
    · obtain rfl : b = a + 1 := by omega
      have e : nextPair a (a + 1) = (a + 1, 0) := by simp [nextPair]
      rw [e]; dsimp only; rw [Nat.pair, Nat.pair, ite_eq_left h, ite_eq_right (by omega)]
      omega
  · have e : nextPair a a = (0, a + 1) := by simp [nextPair]
    rw [e]; dsimp only
    rw [Nat.pair, Nat.pair, ite_eq_left (by omega), ite_eq_right (by omega), Nat.succ_mul,
      Nat.mul_succ]
    omega
  · have e : nextPair a b = (a, b + 1) := by
      simp [nextPair, h, show ¬ a < b by omega]
    rw [e]; dsimp only; rw [Nat.pair, Nat.pair, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

/-- One step of the enumeration of pairs. -/
abbrev nextP (x : ℕ × ℕ) : ℕ × ℕ := nextPair x.1 x.2

/-- **`n` steps of the enumeration from `(0, 0)` reach the components of `n`.** -/
theorem unpair_eq_iterate (n : ℕ) : Nat.unpair n = nextP^[n] (0, 0) := by
  have k : ∀ n, Nat.pair (nextP^[n] (0, 0)).1 (nextP^[n] (0, 0)).2 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', pair_nextPair, ih]
  conv_lhs => rw [← k n, Nat.unpair_pair]

namespace Cmd

variable {Z : Set ℕ}

/-- `(R 1, R 2) := nextPair (R 1) (R 2)`, with the empty registers `3, …, 8`. -/
def next : Cmd :=
  seq (diff 1 2 3 7 8)
    (ifz 3 4
      (seq (diff 2 1 5 7 8) (seq (inc 2) (ifz 5 6 (clear 1) skip)))
      (seq (inc 1) (seq (diff 1 2 5 7 8) (ifz 5 6 (clear 2) skip))))

theorem runs_next {R : ℕ → ℕ} (h : ∀ i, 3 ≤ i → i < 9 → R i = 0) :
    Runs Z next R (update (update R 1 (nextPair (R 1) (R 2)).1) 2 (nextPair (R 1) (R 2)).2) := by
  have h3 := h 3 (by omega) (by omega)
  have h4 := h 4 (by omega) (by omega)
  have h5 := h 5 (by omega) (by omega)
  have h6 := h 6 (by omega) (by omega)
  have h7 := h 7 (by omega) (by omega)
  have h8 := h 8 (by omega) (by omega)
  refine .seq (runs_diff (by decide) h3 h7 h8) ?_
  by_cases hab : R 1 < R 2
  · refine runs_ifz_succ (by decide) (by simp [Uses]) (by simp [Uses])
      (by simp; omega) (by simp [h4]) ?_
    refine .seq (.inc 1 _) (.seq (runs_diff (by decide) (by simp [h5])
      (by simp [h7]) (by simp [h8])) ?_)
    by_cases h' : R 1 + 1 < R 2
    · have e : nextPair (R 1) (R 2) = (R 1 + 1, R 2) := by simp [nextPair, hab, h']
      rw [e]
      refine runs_ifz_succ (by decide) (by simp [Uses]) (by simp [Uses])
        (by simp; omega) (by simp [h6])
        ((Runs.skip _).of_eq ?_)
      regs_eq
    · have e : nextPair (R 1) (R 2) = (R 1 + 1, 0) := by simp [nextPair, hab, h']
      rw [e]
      refine runs_ifz_zero (by decide) (by simp) (by simp; omega)
        (by simp [h6]) ((runs_clear 2 _).of_eq ?_)
      regs_eq
  · refine runs_ifz_zero (by decide) (by simp [Uses])
      (by simp; omega) (by simp [h4]) ?_
    refine .seq (runs_diff (by decide) (by simp [h5])
      (by simp [h7]) (by simp [h8])) (.seq (.inc 2 _) ?_)
    by_cases h' : R 2 < R 1
    · have e : nextPair (R 1) (R 2) = (R 1, R 2 + 1) := by simp [nextPair, hab, h']
      rw [e]
      refine runs_ifz_succ (by decide) (by simp [Uses]) (by simp [Uses])
        (by simp; omega) (by simp [h6])
        ((Runs.skip _).of_eq ?_)
      regs_eq
    · have e : nextPair (R 1) (R 2) = (0, R 2 + 1) := by simp [nextPair, hab, h']
      rw [e]
      refine runs_ifz_zero (by decide) (by simp) (by simp; omega)
        (by simp [h6]) ((runs_clear 1 _).of_eq ?_)
      regs_eq

theorem uses_next {r : ℕ} (h : next.Uses r) : 0 < r ∧ r < 9 := by
  simp [next, Uses] at h
  omega

/-- `R 0` steps of the enumeration of pairs, from `(R 1, R 2)`. -/
def unpairLoop : Cmd := loop 0 (seq (dec 0) next)

theorem runs_unpairLoop {R : ℕ → ℕ} (h : ∀ i, 3 ≤ i → i < 9 → R i = 0) :
    Runs Z unpairLoop R (update (update (update R 1 (nextP^[R 0] (R 1, R 2)).1) 2
      (nextP^[R 0] (R 1, R 2)).2) 0 0) := by
  induction hk : R 0 generalizing R with
  | zero => exact (Runs.loopZero hk).of_eq (by regs_eq)
  | succ k ih =>
    refine .loopStep (by omega) (.seq (.dec 0 R) (runs_next ?_)) ((ih ?_ ?_).of_eq ?_)
    · intro i hi hi'
      simp only [Function.update_apply]
      split_ifs <;> first | omega | exact h i hi hi'
    · intro i hi hi'
      simp only [Function.update_apply]
      split_ifs <;> first | omega | exact h i hi hi'
    · simp; omega
    · rw [Function.iterate_succ_apply]
      regs_eq

theorem uses_unpairLoop {r : ℕ} (h : unpairLoop.Uses r) : r < 9 := by
  simp only [unpairLoop, Uses] at h
  rcases h with h | h | h
  · omega
  · omega
  · exact (uses_next h).2

/-- `R 0 := fst (R 0)`. -/
def fst : Cmd := seq unpairLoop (seq (clear 2) (addTo 1 0))

/-- `R 0 := snd (R 0)`. -/
def snd : Cmd := seq unpairLoop (seq (clear 1) (addTo 2 0))

theorem runs_fst {R : ℕ → ℕ} (h : ∀ i, 0 < i → i < 9 → R i = 0) :
    Runs Z fst R (update R 0 (Oracle.fstN (R 0))) := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  refine .seq (runs_unpairLoop fun i hi hi' => h i (by omega) hi') (.seq (runs_clear 2 _)
    ((runs_addTo (by decide) _).of_eq ?_))
  rw [Oracle.fstN, unpair_eq_iterate, h1, h2]
  regs_eq

theorem runs_snd {R : ℕ → ℕ} (h : ∀ i, 0 < i → i < 9 → R i = 0) :
    Runs Z snd R (update R 0 (Oracle.sndN (R 0))) := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  refine .seq (runs_unpairLoop fun i hi hi' => h i (by omega) hi') (.seq (runs_clear 1 _)
    ((runs_addTo (by decide) _).of_eq ?_))
  rw [Oracle.sndN, unpair_eq_iterate, h1, h2]
  regs_eq

theorem fst_below : fst.Below 9 := fun r h => by
  simp only [fst, Uses, uses_clear, uses_addTo] at h
  rcases h with h | h
  · exact uses_unpairLoop h
  · omega

theorem snd_below : snd.Below 9 := fun r h => by
  simp only [snd, Uses, uses_clear, uses_addTo] at h
  rcases h with h | h
  · exact uses_unpairLoop h
  · omega

/-- `R 0 := ⟨R 9, R 0⟩`, `R 9 := 0`. -/
def pairNine : Cmd :=
  seq (diff 9 0 3 7 8)
    (ifz 3 4
      (seq (copy 9 1 8) (seq (copy 9 2 8) (seq (mulAdd 1 2 0 8) (seq (clear 2) (addTo 9 0)))))
      (seq (copy 0 1 8) (seq (copy 0 2 8) (seq (clear 0) (seq (mulAdd 1 2 0 8)
        (seq (clear 2) (addTo 9 0)))))))

set_option linter.unusedTactic false in
theorem runs_pairNine {R : ℕ → ℕ} (h : ∀ i, 0 < i → i < 9 → R i = 0) :
    Runs Z pairNine R (update (update R 0 (Nat.pair (R 9) (R 0))) 9 0) := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  have h3 := h 3 (by omega) (by omega)
  have h4 := h 4 (by omega) (by omega)
  have h7 := h 7 (by omega) (by omega)
  have h8 := h 8 (by omega) (by omega)
  refine .seq (runs_diff (by decide) h3 h7 h8) ?_
  by_cases hab : R 9 < R 0
  · rw [Nat.pair, ite_eq_left hab]
    refine runs_ifz_succ (by decide) (by simp [Uses]) (by simp [Uses]) (by simp; omega)
      (by simp [h4]) ?_
    refine .seq (runs_copy (by decide) (by decide) (by decide) (by simp [h8]))
      (.seq (runs_copy (by decide) (by decide) (by decide) (by simp [h8]))
      (.seq (runs_clear 0 _) (.seq (runs_mulAdd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp [h8])) (.seq (runs_clear 2 _)
      ((runs_addTo (by decide) _).of_eq ?_)))))
    funext i
    simp only [Function.update_apply]
    split_ifs <;> subst_vars <;> first | contradiction | simp only [h1, h2, h3, Nat.zero_add]
  · rw [Nat.pair, ite_eq_right hab]
    refine runs_ifz_zero (by decide) (by simp [Uses]) (by simp; omega) (by simp [h4]) ?_
    refine .seq (runs_copy (by decide) (by decide) (by decide) (by simp [h8]))
      (.seq (runs_copy (by decide) (by decide) (by decide) (by simp [h8]))
      (.seq (runs_mulAdd (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp [h8])) (.seq (runs_clear 2 _)
      ((runs_addTo (by decide) _).of_eq ?_))))
    funext i
    simp only [Function.update_apply]
    split_ifs <;> subst_vars <;>
      first | contradiction | (simp only [h1, h2, h3, Nat.zero_add] <;> omega)

theorem pairNine_below : pairNine.Below 10 := fun r h => by
  simp [pairNine, Uses] at h
  omega

/-- `R 0 := ⟨R n, R 0⟩`, `R n := 0`, for a register `n ≥ 10`. -/
def pairWith (n : ℕ) : Cmd := seq (addTo n 9) pairNine

theorem runs_pairWith {n : ℕ} (hn : 10 ≤ n) {R : ℕ → ℕ} (h : ∀ i, 0 < i → i < 10 → R i = 0) :
    Runs Z (pairWith n) R (update (update R 0 (Nat.pair (R n) (R 0))) n 0) := by
  have h9 := h 9 (by omega) (by omega)
  refine .seq (runs_addTo (by omega) R) ((runs_pairNine ?_).of_eq ?_)
  · intro i hi hi'
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact h i hi (by omega)
  · regs_eq

theorem pairWith_below {n r : ℕ} (h : (pairWith n).Uses r) : r < 10 ∨ r = n := by
  simp only [pairWith, Uses, uses_addTo] at h
  rcases h with h | h
  · omega
  · exact Or.inl (pairNine_below r h)

end Cmd

end EffectiveDomainTheory.Registers
