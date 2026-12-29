import EffectiveDomainTheory.Semidecidability.RegisterMacros

/-!
# Register programs compute the partial recursive functions (§3.1)

§3.1: the register-program constructions of composition, primitive recursion, and minimization are
executable by register programs, and a register computation is expressible by primitive recursive
stepping followed by minimization. The second half is `Registers.partrecIn_eval`. This file proves
the first: every partial function recursive in the oracle of a syntax is the partial function of a
register program of that syntax (`Registers.exists_index`).

* `Cmd.Computes Z c B f`: `c` computes the total `f` in register `0`, using only registers below
  `B` and leaving the scratch registers `1, …, B - 1` empty. `Cmd.PComputes Z c B F` is the same
  for a partial function with graph `F`; divergence is part of the statement.
* `Cmd.closed`: the functions computed by programs of a syntax are closed under the operations
  `Oracle.Closed` used to program one step of the oracle machine `K₁^Z`. So one machine step is
  computed by a register program (`Cmd.exists_step`).
* `Cmd.machine`: the register program which iterates the machine step until a halting state
  (`Cmd.runs_machine_iff`).
* `Cmd.exists_pcomputes`, `Registers.exists_index`: **every partial `Z`-recursive function is
  computed by a register program**, through the oracle algebra (`Oracle.partrecIn_iff`).
-/

noncomputable section

namespace EffectiveDomainTheory.Registers

open Function (update)

namespace Cmd

variable {Z : Set ℕ}

/-! ## The syntax of macros -/

theorem allowed_seq {o : Syntax} {c d : Cmd} : (seq c d).Allowed o ↔ c.Allowed o ∧ d.Allowed o := by
  cases o <;> rfl

theorem allowed_loop {o : Syntax} {r : ℕ} {c : Cmd} : (loop r c).Allowed o ↔ c.Allowed o := by
  cases o <;> rfl

@[simp] theorem allowed_skip {o : Syntax} : skip.Allowed o := by cases o <;> trivial

@[simp] theorem allowed_inc {o : Syntax} {r : ℕ} : (inc r).Allowed o := by cases o <;> trivial

@[simp] theorem allowed_dec {o : Syntax} {r : ℕ} : (dec r).Allowed o := by cases o <;> trivial

@[simp] theorem allowed_clear {o : Syntax} {r : ℕ} : (clear r).Allowed o := by
  simp [clear, allowed_loop]

@[simp] theorem allowed_addTo {o : Syntax} {r s : ℕ} : (addTo r s).Allowed o := by
  simp [addTo, allowed_loop, allowed_seq]

@[simp] theorem allowed_addTo2 {o : Syntax} {r s t : ℕ} : (addTo2 r s t).Allowed o := by
  simp [addTo2, allowed_loop, allowed_seq]

@[simp] theorem allowed_copy {o : Syntax} {r s t : ℕ} : (copy r s t).Allowed o := by
  simp [copy, allowed_seq]

@[simp] theorem allowed_subFrom {o : Syntax} {r s : ℕ} : (subFrom r s).Allowed o := by
  simp [subFrom, allowed_loop, allowed_seq]

@[simp] theorem allowed_mulAdd {o : Syntax} {r s t u : ℕ} : (mulAdd r s t u).Allowed o := by
  simp [mulAdd, allowed_loop, allowed_seq]

@[simp] theorem allowed_diff {o : Syntax} {x y t s u : ℕ} : (diff x y t s u).Allowed o := by
  simp [diff, allowed_seq]

@[simp] theorem allowed_ifz {o : Syntax} {T F : ℕ} {A B : Cmd} :
    (ifz T F A B).Allowed o ↔ A.Allowed o ∧ B.Allowed o := by
  simp [ifz, allowed_seq, allowed_loop, and_comm]

@[simp] theorem allowed_fst {o : Syntax} : fst.Allowed o := by
  simp [fst, unpairLoop, next, allowed_seq, allowed_loop]

@[simp] theorem allowed_snd {o : Syntax} : snd.Allowed o := by
  simp [snd, unpairLoop, next, allowed_seq, allowed_loop]

@[simp] theorem allowed_pairWith {o : Syntax} {n : ℕ} : (pairWith n).Allowed o := by
  simp [pairWith, pairNine, allowed_seq]

/-! ## Computations in register `0` -/

/-- The scratch registers `1, …, B - 1` are empty. -/
def Clean (B : ℕ) (R : ℕ → ℕ) : Prop := ∀ i, 0 < i → i < B → R i = 0

theorem Clean.mono {B B' : ℕ} {R : ℕ → ℕ} (h : Clean B' R) (hB : B ≤ B') : Clean B R :=
  fun i hi hi' => h i hi (by omega)

/-- `c` **computes** the total function `f` in register `0`, with scratch registers below `B`. -/
structure Computes (Z : Set ℕ) (c : Cmd) (B : ℕ) (f : ℕ → ℕ) : Prop where
  below : c.Below B
  runs : ∀ R, Clean B R → Runs Z c R (update R 0 (f (R 0)))

theorem Computes.mono {c : Cmd} {B B' : ℕ} {f : ℕ → ℕ} (h : Computes Z c B f) (hB : B ≤ B') :
    Computes Z c B' f :=
  ⟨h.below.mono hB, fun R hR => h.runs R (hR.mono hB)⟩

/-- A clean register file stays clean below `B` when registers at or above `B` change. -/
theorem Clean.update_of_le {B r v : ℕ} {R : ℕ → ℕ} (h : Clean B R) (hr : B ≤ r) :
    Clean B (update R r v) := fun i hi hi' => by
  rw [Function.update_of_ne (by omega)]
  exact h i hi hi'

theorem Clean.update_zero {B v : ℕ} {R : ℕ → ℕ} (h : Clean B R) : Clean B (update R 0 v) :=
  fun i hi hi' => by
  rw [Function.update_of_ne (by omega)]
  exact h i hi hi'

/-- `R r := k`, for an empty register `r`. -/
def incs (r : ℕ) : ℕ → Cmd
  | 0 => skip
  | k + 1 => seq (incs r k) (inc r)

theorem runs_incs (r k : ℕ) (R : ℕ → ℕ) : Runs Z (incs r k) R (update R r (R r + k)) := by
  induction k with
  | zero => exact (Runs.skip R).of_eq (by simp)
  | succ k ih => exact .seq ih ((Runs.inc r _).of_eq (by regs_eq))

@[simp] theorem uses_incs {r k s : ℕ} : (incs r k).Uses s ↔ 0 < k ∧ r = s := by
  induction k with
  | zero => simp [incs, Uses]
  | succ k ih => simp only [incs, Uses, ih]; omega

@[simp] theorem allowed_incs {o : Syntax} {r k : ℕ} : (incs r k).Allowed o := by
  induction k with
  | zero => simp [incs]
  | succ k ih => simp [incs, allowed_seq, ih]

/-! ## Closure under the machine operations -/

variable (o : Syntax)

/-- The total functions computed by register programs of the syntax `o`. -/
def Computed (f : Set ℕ → ℕ → ℕ) : Prop :=
  ∃ c B, c.Allowed o ∧ Computes o.oracle c B (f o.oracle)

theorem computed_const (a : ℕ) : Computed o fun _ _ => a := by
  refine ⟨seq (clear 0) (incs 0 a), 1, by simp [allowed_seq], fun r h => ?_, fun R _ => ?_⟩
  · simp only [Uses, uses_clear, uses_incs] at h
    omega
  · exact .seq (runs_clear 0 R) ((runs_incs 0 a _).of_eq (by regs_eq))

theorem computed_id : Computed o fun _ n => n :=
  ⟨skip, 1, by simp, fun r h => h.elim, fun R _ => (Runs.skip R).of_eq (by simp)⟩

theorem Computed.post {f : Set ℕ → ℕ → ℕ} (hf : Computed o f) {g : Cmd} {k : ℕ → ℕ} {B' : ℕ}
    (hg : g.Allowed o) (hgB : g.Below B')
    (hk : ∀ R, Clean B' R → Runs o.oracle g R (update R 0 (k (R 0)))) :
    Computed o fun Z n => k (f Z n) := by
  obtain ⟨c, B, hc, hcf⟩ := hf
  refine ⟨seq c g, max B B', allowed_seq.mpr ⟨hc, hg⟩, fun r h => ?_, fun R hR => ?_⟩
  · rcases h with h | h
    · exact lt_of_lt_of_le (hcf.below r h) (le_max_left _ _)
    · exact lt_of_lt_of_le (hgB r h) (le_max_right _ _)
  · refine .seq (hcf.runs R (hR.mono (le_max_left _ _)))
      ((hk _ ((hR.mono (le_max_right _ _)).update_zero)).of_eq ?_)
    rw [Function.update_self, Function.update_idem]

theorem computed_pair {f g : Set ℕ → ℕ → ℕ} (hf : Computed o f) (hg : Computed o g) :
    Computed o fun Z n => Nat.pair (f Z n) (g Z n) := by
  obtain ⟨cf, Bf, hcf, hf⟩ := hf
  obtain ⟨cg, Bg, hcg, hg⟩ := hg
  set N := max Bf (max Bg 10)
  have hBf : Bf ≤ N := le_max_left _ _
  have hBg : Bg ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have h10 : 10 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨seq (copy 0 N (N + 1)) (seq cf (seq (addTo 0 (N + 1)) (seq (addTo N 0)
    (seq cg (pairWith (N + 1)))))), N + 2, ?_, fun r h => ?_, fun R hR => ?_⟩
  · simp [allowed_seq, hcf, hcg]
  · simp only [Uses, uses_copy, uses_addTo] at h
    rcases h with h | h | h | h | h | h
    · omega
    · exact lt_of_lt_of_le (hf.below r h) (by omega)
    · omega
    · omega
    · exact lt_of_lt_of_le (hg.below r h) (by omega)
    · rcases pairWith_below h with h | h <;> omega
  · have hN1 : R (N + 1) = 0 := hR (N + 1) (by omega) (by omega)
    have hN : R N = 0 := hR N (by omega) (by omega)
    set x := R 0
    have e₁ : (N = 0) = False := eq_false (by omega)
    have e₂ : (0 = N) = False := eq_false (by omega)
    refine .seq (runs_copy (by omega) (by omega) (by omega) hN1) (.seq (hf.runs _ ?_)
      (.seq (runs_addTo (by omega) _) (.seq (runs_addTo (by omega) _) (.seq (hg.runs _ ?_)
        ((runs_pairWith (by omega) ?_).of_eq ?_)))))
    · exact (hR.mono (by omega : Bf ≤ N + 2)).update_of_le (by omega)
    · intro i hi hi'
      simp only [Function.update_apply]
      split_ifs <;> first | omega | exact hR i hi (by omega)
    · intro i hi hi'
      simp only [Function.update_apply]
      split_ifs <;> first | omega | exact hR i hi (by omega)
    · funext i
      simp only [Function.update_apply, e₁, e₂, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.succ_ne_self, hN, hN1, zero_add]
      split_ifs <;> first | rfl | omega | (subst_vars; simp_all)

theorem Computed.of_eq {f g : Set ℕ → ℕ → ℕ} (hf : Computed o f)
    (e : ∀ n, f o.oracle n = g o.oracle n) :
    Computed o g := by
  obtain ⟨c, B, hc, h⟩ := hf
  exact ⟨c, B, hc, h.below, fun R hR => (h.runs R hR).of_eq (by rw [e])⟩

theorem computed_cond {t f g : Set ℕ → ℕ → ℕ} (ht : Computed o t) (hf : Computed o f)
    (hg : Computed o g) : Computed o fun Z n => if t Z n = 0 then f Z n else g Z n := by
  obtain ⟨ct, Bt, hct, ht⟩ := ht
  obtain ⟨cf, Bf, hcf, hf⟩ := hf
  obtain ⟨cg, Bg, hcg, hg⟩ := hg
  set N := max Bt (max Bf (max Bg 1))
  have hBt : Bt ≤ N := le_max_left _ _
  have hBf : Bf ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBg : Bg ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB1 : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨seq (copy 0 N (N + 1)) (seq ct (seq (addTo 0 (N + 1)) (seq (addTo N 0)
    (ifz (N + 1) (N + 2) cf cg)))), N + 3, ?_, fun r h => ?_, fun R hR => ?_⟩
  · simp [allowed_seq, hct, hcf, hcg]
  · by_contra hr
    have h₁ := ht.below.not_uses (r := r) (by omega)
    have h₂ := hf.below.not_uses (r := r) (by omega)
    have h₃ := hg.below.not_uses (r := r) (by omega)
    simp only [Uses, uses_copy, uses_addTo, uses_ifz, h₁, h₂, h₃, or_false, false_or] at h
    omega
  · have hN1 : R (N + 1) = 0 := hR (N + 1) (by omega) (by omega)
    have hN2 : R (N + 2) = 0 := hR (N + 2) (by omega) (by omega)
    have hN : R N = 0 := hR N (by omega) (by omega)
    have e₁ : (N = 0) = False := eq_false (by omega)
    have e₂ : (0 = N) = False := eq_false (by omega)
    refine .seq (runs_copy (by omega) (by omega) (by omega) hN1) (.seq (ht.runs _ ?_)
      (.seq (runs_addTo (by omega) _) (.seq (runs_addTo (by omega) _) ?_)))
    · exact (hR.mono (by omega : Bt ≤ N + 3)).update_of_le (by omega)
    dsimp only
    by_cases h0 : t o.oracle (R 0) = 0
    · rw [ite_eq_left h0]
      refine runs_ifz_zero (by omega) (hf.below.not_uses (by omega)) ?_ ?_
        ((hf.runs _ ?_).of_eq ?_)
      · simp [e₁, e₂, hN, hN1, h0]
      · simp [e₁, e₂, hN2]
      · intro i hi hi'
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hR i hi (by omega)
      · funext i
        simp only [Function.update_apply, e₁, e₂, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.succ_ne_self, hN, hN1, zero_add, h0]
        split_ifs <;> first | rfl | omega | (subst_vars; simp_all)
    · rw [ite_eq_right h0]
      refine runs_ifz_succ (by omega) (hg.below.not_uses (by omega))
        (hg.below.not_uses (by omega)) ?_ ?_ ((hg.runs _ ?_).of_eq ?_)
      · simp [e₁, e₂, hN, hN1, h0]
      · simp [e₁, e₂, hN2]
      · intro i hi hi'
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hR i hi (by omega)
      · funext i
        simp only [Function.update_apply, e₁, e₂, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.succ_ne_self, hN, hN1, zero_add]
        split_ifs <;> first | rfl | omega | (subst_vars; simp_all)

/-- **The functions computed by register programs are closed under the machine operations.** -/
theorem closed : Oracle.Closed (Computed o) where
  const a := computed_const o a
  id := computed_id o
  succ hf := hf.post o (k := fun n => n + 1) (B' := 1) (by simp)
    (fun r h => by simp only [Uses] at h; omega) (fun R _ => Runs.inc 0 R)
  pred hf := hf.post o (k := fun n => n - 1) (B' := 1) (by simp)
    (fun r h => by simp only [Uses] at h; omega) (fun R _ => Runs.dec 0 R)
  fst hf := hf.post o (k := Oracle.fstN) (B' := 9) allowed_fst fst_below (fun R hR => runs_fst hR)
  snd hf := hf.post o (k := Oracle.sndN) (B' := 9) allowed_snd snd_below (fun R hR => runs_snd hR)
  query {f} hf := by
    cases o with
    | none =>
      exact hf.post _ (k := Oracle.query ∅) (B' := 1) allowed_clear
        (fun r h => by simp only [uses_clear] at h; omega)
        (fun R _ => (runs_clear 0 R).of_eq (by simp [Oracle.query]))
    | some Z =>
      exact hf.post _ (k := Oracle.query Z) (B' := 1) (by simp [Allowed])
        (fun r h => by simp only [Uses] at h; omega) (fun R _ => Runs.query 0 R)
  pair := computed_pair o
  cond := computed_cond o

/-- **One step of the oracle machine is computed by a register program.** -/
theorem exists_step : Computed o Oracle.step := (closed o).step

/-! ## The machine loop -/

/-- One pass of the machine loop: empty the flag `N + 3`, take one step, and split the result
into its tag, put in the flag, and its payload, put in register `0`. -/
def body (cs : Cmd) (N : ℕ) : Cmd :=
  seq (clear (N + 3)) (seq cs (seq (copy 0 N (N + 1)) (seq snd (seq (addTo 0 (N + 2))
    (seq (addTo N 0) (seq fst (seq (addTo 0 (N + 3)) (addTo (N + 2) 0))))))))

theorem runs_body {cs : Cmd} {B N : ℕ} (hs : Computes Z cs B (Oracle.step Z)) (hN : max B 9 ≤ N)
    {R : ℕ → ℕ} (hR : Clean (N + 3) R) :
    Runs Z (body cs N) R (update (update R 0 (Oracle.sndN (Oracle.step Z (R 0)))) (N + 3)
      (Oracle.fstN (Oracle.step Z (R 0)))) := by
  have hB : B ≤ N := le_trans (le_max_left _ _) hN
  have h9 : 9 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : R N = 0 := hR N (by omega) (by omega)
  have hN1 : R (N + 1) = 0 := hR (N + 1) (by omega) (by omega)
  have hN2 : R (N + 2) = 0 := hR (N + 2) (by omega) (by omega)
  have e₁ : (N = 0) = False := eq_false (by omega)
  have e₂ : (0 = N) = False := eq_false (by omega)
  have hc : ∀ (S : ℕ → ℕ), (∀ i, 0 < i → i < N → S i = R i) → Clean 9 S :=
    fun S hS i hi hi' => by rw [hS i hi (by omega)]; exact hR i hi (by omega)
  refine .seq (runs_clear _ R) (.seq (hs.runs _ ?_) (.seq (runs_copy (by omega) (by omega)
    (by omega) ?_) (.seq (runs_snd (hc _ ?_)) (.seq (runs_addTo (by omega) _) (.seq
    (runs_addTo (by omega) _) (.seq (runs_fst (hc _ ?_)) (.seq (runs_addTo (by omega) _)
    ((runs_addTo (by omega) _).of_eq ?_))))))))
  · exact (hR.mono (by omega : B ≤ N + 3)).update_of_le (by omega)
  · simp [e₁, hN1]
  · intro i hi hi'
    simp only [Function.update_apply]
    split_ifs <;> omega
  · intro i hi hi'
    simp only [Function.update_apply]
    split_ifs <;> omega
  · funext i
    simp only [Function.update_apply, e₁, e₂, ↓reduceIte, Nat.add_eq_zero_iff, and_false,
      Nat.succ_ne_self, hN0, hN2, zero_add, Nat.add_left_cancel_iff, OfNat.ofNat_ne_zero,
      Nat.add_eq_left, Nat.left_eq_add]
    split_ifs <;> first | rfl | omega | (subst_vars; simp_all)

theorem runs_loop {cs : Cmd} {B N : ℕ} (hs : Computes Z cs B (Oracle.step Z)) (hN : max B 9 ≤ N) :
    ∀ (j : ℕ) {R : ℕ → ℕ} {v : ℕ}, Clean (N + 3) R → R (N + 3) ≠ 0 →
      Oracle.HaltsIn Z j (R 0) v →
        Runs Z (loop (N + 3) (body cs N)) R (update (update R 0 v) (N + 3) 0) := by
  intro j
  induction j with
  | zero =>
    intro R v hR hF h
    simp only [Oracle.HaltsIn] at h
    obtain ⟨h₁, rfl⟩ := h
    refine .loopStep hF (runs_body hs hN hR) ((Runs.loopZero ?_).of_eq ?_)
    · simp [h₁]
    · regs_eq
  | succ j ih =>
    intro R v hR hF h
    simp only [Oracle.HaltsIn] at h
    obtain ⟨h₁, h₂⟩ := h
    refine .loopStep hF (runs_body hs hN hR) ((ih (v := v) ?_ ?_ ?_).of_eq ?_)
    · exact (hR.update_zero).update_of_le le_rfl
    · simpa using h₁
    · simpa using h₂
    · regs_eq

theorem haltsIn_of_runs_loop {cs : Cmd} {B N : ℕ} (hs : Computes Z cs B (Oracle.step Z))
    (hN : max B 9 ≤ N) {R R' : ℕ → ℕ} (h : Runs Z (loop (N + 3) (body cs N)) R R')
    (hR : Clean (N + 3) R) (hF : R (N + 3) ≠ 0) :
    ∃ j v, Oracle.HaltsIn Z j (R 0) v ∧ R' = update (update R 0 v) (N + 3) 0 := by
  generalize hc : loop (N + 3) (body cs N) = c at h
  revert hR hF
  induction h with
  | loopZero h0 => cases hc; exact fun _ hF => absurd h0 hF
  | @loopStep r c' S S₁ S₂ h0 hb hr ih₁ ih₂ =>
    cases hc
    intro hR hF
    obtain rfl := hb.det (runs_body hs hN hR)
    by_cases h₁ : Oracle.fstN (Oracle.step Z (S 0)) = 0
    · refine ⟨0, _, ⟨h₁, rfl⟩, ?_⟩
      cases hr with
      | loopZero _ => regs_eq
      | loopStep h0' _ _ => exact absurd (by simp [h₁]) h0'
    · obtain ⟨j, v, hj, e⟩ := ih₂ rfl ((hR.update_zero).update_of_le le_rfl) (by simpa using h₁)
      refine ⟨j + 1, v, ⟨h₁, by simpa using hj⟩, ?_⟩
      rw [e]
      regs_eq
  | _ => cases hc

/-- **The machine**: iterate the step of the oracle machine until a halting state. -/
def machine (cs : Cmd) (N : ℕ) : Cmd := seq (inc (N + 3)) (loop (N + 3) (body cs N))

theorem runs_machine_iff {cs : Cmd} {B N : ℕ} (hs : Computes Z cs B (Oracle.step Z))
    (hN : max B 9 ≤ N) {R : ℕ → ℕ} (hR : Clean (N + 4) R) (R' : ℕ → ℕ) :
    Runs Z (machine cs N) R R' ↔ ∃ v, Oracle.Halts Z (R 0) v ∧ R' = update R 0 v := by
  have hF : R (N + 3) = 0 := hR (N + 3) (by omega) (by omega)
  have hR' : Clean (N + 3) (update R (N + 3) (R (N + 3) + 1)) :=
    (hR.mono (by omega)).update_of_le le_rfl
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      obtain ⟨j, v, hj, e⟩ := haltsIn_of_runs_loop hs hN h₂ hR' (by simp)
      refine ⟨v, ⟨j, by simpa using hj⟩, ?_⟩
      rw [e]
      regs_eq
  · rintro ⟨v, ⟨j, hj⟩, rfl⟩
    exact .seq (.inc _ R) ((runs_loop hs hN j hR' (by simp) (by simpa using hj)).of_eq
      (by regs_eq))

theorem machine_below {cs : Cmd} {B N : ℕ} (hs : Computes Z cs B (Oracle.step Z))
    (hN : max B 9 ≤ N) : (machine cs N).Below (N + 4) := by
  have hB : B ≤ N := le_trans (le_max_left _ _) hN
  have h9 : 9 ≤ N := le_trans (le_max_right _ _) hN
  intro r h
  by_contra hr
  have h₁ := hs.below.not_uses (r := r) (by omega)
  have h₂ := fst_below.not_uses (r := r) (by omega)
  have h₃ := snd_below.not_uses (r := r) (by omega)
  simp only [machine, body, Uses, uses_clear, uses_copy, uses_addTo, h₁, h₂, h₃, false_or] at h
  omega

/-! ## Partial functions -/

/-- `c` **computes** the partial function with graph `F` in register `0`, with scratch registers
below `B`: it halts exactly on the domain, with the value. -/
structure PComputes (Z : Set ℕ) (c : Cmd) (B : ℕ) (F : ℕ → ℕ → Prop) : Prop where
  below : c.Below B
  runs : ∀ R, Clean B R → ∀ R', Runs Z c R R' ↔ ∃ m, F (R 0) m ∧ R' = update R 0 m

theorem Computes.seq_pcomputes {c d : Cmd} {B B' : ℕ} {f : ℕ → ℕ} {F : ℕ → ℕ → Prop}
    (hc : Computes Z c B f) (hd : PComputes Z d B' F) :
    PComputes Z (seq c d) (max B B') fun n m => F (f n) m := by
  refine ⟨fun r h => ?_, fun R hR R' => ?_⟩
  · rcases h with h | h
    · exact lt_of_lt_of_le (hc.below r h) (le_max_left _ _)
    · exact lt_of_lt_of_le (hd.below r h) (le_max_right _ _)
  · have h₁ := hc.runs R (hR.mono (le_max_left _ _))
    have h₂ := hd.runs (update R 0 (f (R 0)))
      ((hR.mono (le_max_right _ _)).update_zero (v := f (R 0))) R'
    simp only [Function.update_self, Function.update_idem] at h₂
    constructor
    · intro h
      cases h with
      | seq k₁ k₂ =>
        obtain rfl := k₁.det h₁
        exact h₂.mp k₂
    · intro h
      exact .seq h₁ (h₂.mpr h)

/-- **The machine of `K₁^Z` as a register program**: `⟨e, n⟩ ↦ φ_e^Z(n)`. -/
theorem exists_universal : ∃ c B, c.Allowed o ∧
    PComputes o.oracle c B fun x m => Oracle.Eval o.oracle (Oracle.fstN x) (Oracle.sndN x) m := by
  obtain ⟨cs, Bs, hcs, hs⟩ := exists_step o
  have hN : max Bs 9 ≤ max Bs 9 := le_rfl
  have hinit : Computed o fun _ x => Oracle.evS (Oracle.fstN x) (Oracle.sndN x) 0 :=
    ((closed o).pair ((closed o).const 0) ((closed o).pair ((closed o).fst (closed o).id)
      ((closed o).pair ((closed o).snd (closed o).id) ((closed o).const 0)))).of_eq o
      fun n => rfl
  obtain ⟨ci, Bi, hci, hi⟩ := hinit
  have hm : PComputes o.oracle (machine cs (max Bs 9)) (max Bs 9 + 4) (Oracle.Halts o.oracle) :=
    ⟨machine_below hs hN, fun R hR R' => runs_machine_iff hs hN hR R'⟩
  refine ⟨seq ci (machine cs (max Bs 9)), _, ?_, (hi.seq_pcomputes hm).below, fun R hR R' => ?_⟩
  · simp [allowed_seq, machine, allowed_loop, body, hci, hcs]
  · rw [(hi.seq_pcomputes hm).runs R hR R']
    simp only [Oracle.eval_iff_halts]

/-- **Every partial function recursive in the oracle of a syntax is computed by a register
program of that syntax.** -/
theorem exists_pcomputes {F : ℕ → ℕ → Prop} (hF : Oracle.PartrecIn o.oracle F) :
    ∃ c B, c.Allowed o ∧ PComputes o.oracle c B F := by
  obtain ⟨e, he⟩ := (Oracle.partrecIn_iff F).mp hF
  obtain ⟨cu, Bu, hcu, hu⟩ := exists_universal o
  obtain ⟨cp, Bp, hcp, hp⟩ := ((closed o).pair ((closed o).const e) (closed o).id)
  refine ⟨seq cp cu, _, allowed_seq.mpr ⟨hcp, hcu⟩, (hp.seq_pcomputes hu).below,
    fun R hR R' => ?_⟩
  rw [(hp.seq_pcomputes hu).runs R hR R']
  simp only [Oracle.fstN_pair, Oracle.sndN_pair, he, Oracle.algebra_app, Oracle.mem_app]

end Cmd

/-- **Every partial `Z`-recursive function has a register index** in a syntax with oracle `Z`. -/
theorem exists_index {o : Syntax} {F : ℕ → ℕ → Prop} (hF : Oracle.PartrecIn o.oracle F) :
    ∃ e, ∀ n m, F n m ↔ Eval o e n m := by
  obtain ⟨c, B, hc, h⟩ := Cmd.exists_pcomputes o hF
  refine ⟨Program.code (c.compile 0), fun n m => ?_⟩
  rw [Cmd.eval_compile hc]
  have hR : Cmd.Clean B (init n).regs := fun i hi _ => by
    simp [init, Function.update_of_ne (Nat.pos_iff_ne_zero.mp hi)]
  constructor
  · intro hm
    exact ⟨_, (h.runs _ hR _).mpr ⟨m, by simpa [init] using hm, rfl⟩, by simp⟩
  · rintro ⟨R', hR', rfl⟩
    obtain ⟨m', hm', rfl⟩ := (h.runs _ hR _).mp hR'
    simpa [init] using hm'

end EffectiveDomainTheory.Registers
