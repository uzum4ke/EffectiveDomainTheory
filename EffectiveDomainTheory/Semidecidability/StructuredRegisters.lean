import EffectiveDomainTheory.Semidecidability.RegisterPrograms

/-!
# Structured register programs and their compilation (§3.1)

§3.1: "the register-program constructions of composition, primitive recursion, and minimization are
executable by register programs". Programs with jumps are written here through a small structured
language and compiled.

* `Cmd`: `skip`, `inc r`, `dec r` (truncated), `query r`, sequencing and `loop r c`, which runs
  `c` while register `r` is nonzero. `Cmd.Runs Z c R R'` is its big-step semantics; it is
  deterministic (`Cmd.Runs.det`).
* `Cmd.compile c b`: the register program of `c`, placed at address `b`. A loop tests its register
  with the zero test with decrement and restores it by an increment.
* **Correctness.** If `c` runs from `R` to `R'`, the compiled code started at its first address with
  registers `R` reaches the address after its end with registers `R'` (`Cmd.reaches`). Conversely,
  whenever an execution of the compiled code has left its addresses, it has passed through the
  address after the end, with registers obtained by a run of `c` (`Cmd.exits`). The second
  statement carries divergence.
* `Cmd.eval_compile`: the partial function of the code of `c.compile 0` is the input–output
  relation of `c`, including divergence.
-/

noncomputable section

namespace EffectiveDomainTheory.Registers

/-- **Structured register programs.** -/
inductive Cmd where
  | skip
  | inc (r : ℕ)
  /-- Truncated decrement. -/
  | dec (r : ℕ)
  | query (r : ℕ)
  | seq (c d : Cmd)
  /-- Run the body while register `r` is nonzero. -/
  | loop (r : ℕ) (c : Cmd)

namespace Cmd

/-- **The semantics** of a structured program, with oracle `Z`. -/
inductive Runs (Z : Set ℕ) : Cmd → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | skip (R) : Runs Z skip R R
  | inc (r R) : Runs Z (inc r) R (Function.update R r (R r + 1))
  | dec (r R) : Runs Z (dec r) R (Function.update R r (R r - 1))
  | query (r R) : Runs Z (query r) R (Function.update R r (Oracle.query Z (R r)))
  | seq {c d R R₁ R₂} : Runs Z c R R₁ → Runs Z d R₁ R₂ → Runs Z (seq c d) R R₂
  | loopZero {r c R} : R r = 0 → Runs Z (loop r c) R R
  | loopStep {r c R R₁ R₂} : R r ≠ 0 → Runs Z c R R₁ → Runs Z (loop r c) R₁ R₂ →
      Runs Z (loop r c) R R₂

variable {Z : Set ℕ}

/-- **Runs are deterministic.** -/
theorem Runs.det {c : Cmd} {R R₁ R₂ : ℕ → ℕ} (h₁ : Runs Z c R R₁) (h₂ : Runs Z c R R₂) :
    R₁ = R₂ := by
  induction h₁ generalizing R₂ with
  | skip => cases h₂; rfl
  | inc => cases h₂; rfl
  | dec => cases h₂; rfl
  | query => cases h₂; rfl
  | seq _ _ ih₁ ih₂ => cases h₂ with | seq k₁ k₂ => cases ih₁ k₁; exact ih₂ k₂
  | loopZero h => cases h₂ with
    | loopZero => rfl
    | loopStep h' => exact absurd h h'
  | loopStep h _ _ ih₁ ih₂ => cases h₂ with
    | loopZero h' => exact absurd h' h
    | loopStep _ k₁ k₂ => cases ih₁ k₁; exact ih₂ k₂

/-- The length of the compiled code. -/
def len : Cmd → ℕ
  | skip => 0
  | inc _ => 1
  | dec _ => 1
  | query _ => 1
  | seq c d => c.len + d.len
  | loop _ c => c.len + 3

/-- **The compiled code**, placed at address `b`. -/
def compile : Cmd → ℕ → Program
  | skip, _ => []
  | inc r, _ => [.inc r]
  | dec r, b => [.dec r (b + 1)]
  | query r, _ => [.query r]
  | seq c d, b => c.compile b ++ d.compile (b + c.len)
  | loop r c, b => [.dec r (b + c.len + 3), .inc r] ++ c.compile (b + 2) ++ [.jump b]

@[simp] theorem length_compile (c : Cmd) (b : ℕ) : (c.compile b).length = c.len := by
  induction c generalizing b with
  | seq c d ihc ihd => simp [compile, len, ihc, ihd]
  | loop r c ih => simp [compile, len, ih]
  | _ => rfl

/-- The instructions of a syntax. -/
def Allowed : Syntax → Cmd → Prop
  | none, query _ => False
  | o, seq c d => c.Allowed o ∧ d.Allowed o
  | o, loop _ c => c.Allowed o
  | _, _ => True

theorem allowed_compile {o : Syntax} {c : Cmd} (hc : c.Allowed o) (b : ℕ) :
    Program.Allowed o (c.compile b) := by
  induction c generalizing b with
  | skip => intro i hi; simp [compile] at hi
  | inc r =>
    intro i hi
    simp only [compile, List.mem_singleton] at hi
    subst hi; cases o <;> trivial
  | dec r =>
    intro i hi
    simp only [compile, List.mem_singleton] at hi
    subst hi; cases o <;> trivial
  | query r =>
    intro i hi
    simp only [compile, List.mem_singleton] at hi
    subst hi
    cases o with
    | none => exact hc.elim
    | some Z => trivial
  | seq c d ihc ihd =>
    have hc' : c.Allowed o ∧ d.Allowed o := by cases o <;> exact hc
    intro i hi
    exact (List.mem_append.mp hi).elim (ihc hc'.1 _ i) (ihd hc'.2 _ i)
  | loop r c ih =>
    have hc' : c.Allowed o := by cases o <;> exact hc
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> cases o <;> trivial
      · exact ih hc' _ i hi
    · simp only [List.mem_singleton] at hi
      subst hi; cases o <;> trivial

theorem halt_not_mem_compile (c : Cmd) (b : ℕ) : Instr.halt ∉ c.compile b := by
  induction c generalizing b with
  | seq c d ihc ihd => simp [compile, ihc, ihd]
  | loop r c ih => simp [compile, ih]
  | _ => simp [compile]

/-! ## Placement of code -/

/-- The code `Q` sits at address `b` of `P`. -/
def CodeAt (P : Program) (b : ℕ) (Q : Program) : Prop :=
  ∀ i (h : i < Q.length), P[b + i]? = some Q[i]

theorem CodeAt.left {P Q Q' : Program} {b : ℕ} (h : CodeAt P b (Q ++ Q')) : CodeAt P b Q :=
  fun i hi => by
    rw [h i (by simp; omega), List.getElem_append_left hi]

theorem CodeAt.right {P Q Q' : Program} {b : ℕ} (h : CodeAt P b (Q ++ Q')) :
    CodeAt P (b + Q.length) Q' := fun i hi => by
  rw [add_assoc, h (Q.length + i) (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem CodeAt.at {P Q : Program} {b i : ℕ} (h : CodeAt P b Q) (hi : i < Q.length) :
    P[b + i]? = some Q[i] := h i hi

theorem CodeAt.last {P Q : Program} {b : ℕ} {x : Instr} (h : CodeAt P b (Q ++ [x])) :
    P[b + Q.length]? = some x := by
  simpa using h.right.at (i := 0) (by simp)

theorem codeAt_self (P : Program) : CodeAt P 0 P := fun i hi => by simp [hi]

/-! ## Single steps -/

theorem steps_one (P : Program) (c : Config) : steps Z P 1 c = next Z P c := rfl

@[simp] theorem steps_zero (P : Program) (c : Config) : steps Z P 0 c = c := rfl

theorem steps_two (P : Program) (c : Config) : steps Z P 2 c = next Z P (next Z P c) := rfl

theorem steps_succ' (P : Program) (k : ℕ) (c : Config) :
    steps Z P (k + 1) c = steps Z P k (next Z P c) := by
  rw [steps, Function.iterate_succ_apply]; rfl

theorem next_inc {P : Program} {pc r : ℕ} (h : P[pc]? = some (.inc r)) (R : ℕ → ℕ) :
    next Z P ⟨pc, R⟩ = ⟨pc + 1, Function.update R r (R r + 1)⟩ := by
  simp [next, step, h]

theorem next_dec {P : Program} {pc r l : ℕ} (h : P[pc]? = some (.dec r l)) (R : ℕ → ℕ) :
    next Z P ⟨pc, R⟩ = if R r = 0 then ⟨l, R⟩ else ⟨pc + 1, Function.update R r (R r - 1)⟩ := by
  simp only [next, step, h]
  split <;> rfl

theorem next_jump {P : Program} {pc l : ℕ} (h : P[pc]? = some (.jump l)) (R : ℕ → ℕ) :
    next Z P ⟨pc, R⟩ = ⟨l, R⟩ := by
  simp [next, step, h]

theorem next_query {P : Program} {pc r : ℕ} (h : P[pc]? = some (.query r)) (R : ℕ → ℕ) :
    next Z P ⟨pc, R⟩ = ⟨pc + 1, Function.update R r (Oracle.query Z (R r))⟩ := by
  simp [next, step, h]

/-! ## Correctness -/

/-- **A run of `c` is executed by its compiled code.** -/
theorem reaches {c : Cmd} {R R' : ℕ → ℕ} (h : Runs Z c R R') :
    ∀ {P : Program} {b : ℕ}, CodeAt P b (c.compile b) →
      ∃ k, steps Z P k ⟨b, R⟩ = ⟨b + c.len, R'⟩ := by
  induction h with
  | skip => exact fun _ => ⟨0, rfl⟩
  | inc r R =>
    intro P b hP
    have h := hP.at (i := 0) (by simp [len])
    exact ⟨1, by rw [steps_one, next_inc (by simpa [compile] using h)]; rfl⟩
  | dec r R =>
    intro P b hP
    refine ⟨1, ?_⟩
    rw [steps_one, next_dec (by simpa [compile] using hP.at (i := 0) (by simp [len]))]
    split
    · rename_i h0
      simp only [len, Config.mk.injEq, true_and]
      exact (Function.update_eq_self_iff.mpr (by omega)).symm
    · rfl
  | query r R =>
    intro P b hP
    have h := hP.at (i := 0) (by simp [len])
    exact ⟨1, by rw [steps_one, next_query (by simpa [compile] using h)]; rfl⟩
  | seq _ _ ih₁ ih₂ =>
    rename_i c d R R₁ R₂ _ _
    intro P b hP
    obtain ⟨k₁, hk₁⟩ := ih₁ hP.left
    obtain ⟨k₂, hk₂⟩ := ih₂ (by simpa using hP.right)
    exact ⟨k₁ + k₂, by rw [steps_add, hk₁, hk₂, len, add_assoc]⟩
  | loopZero h0 =>
    rename_i r c R
    intro P b hP
    refine ⟨1, ?_⟩
    have h := hP.at (i := 0) (by simp only [length_compile, len]; omega)
    rw [steps_one, next_dec (by simpa [compile] using h), ite_eq_left h0]
    simp only [len, Config.mk.injEq, and_true]
    omega
  | loopStep h0 _ _ ih₁ ih₂ =>
    rename_i r c R R₁ R₂ _ _
    intro P b hP
    have hdec : P[b]? = some (.dec r (b + c.len + 3)) := by
      simpa [compile] using hP.at (i := 0) (by simp only [length_compile, len]; omega)
    have hinc : P[b + 1]? = some (.inc r) := by
      simpa [compile] using hP.at (i := 1) (by simp only [length_compile, len]; omega)
    have hjump : P[b + 2 + c.len]? = some (.jump b) := by
      have := (hP : CodeAt P b ([Instr.dec r (b + c.len + 3), .inc r] ++ c.compile (b + 2) ++
        [.jump b])).last
      simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at this
      rwa [show b + (0 + 1 + 1 + c.len) = b + 2 + c.len by omega] at this
    have hbody : CodeAt P (b + 2) (c.compile (b + 2)) := by
      have := (hP : CodeAt P b ([Instr.dec r (b + c.len + 3), .inc r] ++ c.compile (b + 2) ++
        [.jump b])).left.right
      simpa using this
    obtain ⟨k₁, hk₁⟩ := ih₁ hbody
    obtain ⟨k₂, hk₂⟩ := ih₂ hP
    have h2 : steps Z P 2 ⟨b, R⟩ = ⟨b + 2, R⟩ := by
      rw [steps_two, next_dec hdec, ite_eq_right h0, next_inc hinc]
      rw [Function.update_idem, Function.update_self,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Function.update_eq_self]
    refine ⟨2 + (k₁ + (1 + k₂)), ?_⟩
    rw [steps_add, h2, steps_add, hk₁, steps_add, steps_one, next_jump hjump, hk₂]

/-- **An execution which has left the code of `c` has passed through its end, after a run
of `c`.** -/
theorem exits (c : Cmd) : ∀ {P : Program} {b : ℕ}, CodeAt P b (c.compile b) →
    ∀ (R : ℕ → ℕ) (k : ℕ), ¬ (b ≤ (steps Z P k ⟨b, R⟩).pc ∧ (steps Z P k ⟨b, R⟩).pc < b + c.len) →
      ∃ j ≤ k, ∃ R', steps Z P j ⟨b, R⟩ = ⟨b + c.len, R'⟩ ∧ Runs Z c R R' := by
  induction c with
  | skip => exact fun _ R _ _ => ⟨0, Nat.zero_le _, R, rfl, .skip R⟩
  | inc r =>
    intro P b hP R k hk
    have h := next_inc (Z := Z) (by simpa [compile] using hP.at (i := 0) (by simp [len])) R
    cases k with
    | zero => exact absurd ⟨le_rfl, by simp [len, steps_zero]⟩ hk
    | succ k => exact ⟨1, by omega, _, by rw [steps_one, h]; rfl, .inc r R⟩
  | dec r =>
    intro P b hP R k hk
    have h := next_dec (Z := Z) (by simpa [compile] using hP.at (i := 0) (by simp [len])) R
    cases k with
    | zero => exact absurd ⟨le_rfl, by simp [len, steps_zero]⟩ hk
    | succ k =>
      refine ⟨1, by omega, _, ?_, .dec r R⟩
      rw [steps_one, h]
      split
      · rename_i h0
        simp only [len, Config.mk.injEq, true_and]
        exact (Function.update_eq_self_iff.mpr (by omega)).symm
      · rfl
  | query r =>
    intro P b hP R k hk
    have h := next_query (Z := Z) (by simpa [compile] using hP.at (i := 0) (by simp [len])) R
    cases k with
    | zero => exact absurd ⟨le_rfl, by simp [len, steps_zero]⟩ hk
    | succ k => exact ⟨1, by omega, _, by rw [steps_one, h]; rfl, .query r R⟩
  | seq c d ihc ihd =>
    intro P b hP R k hk
    obtain ⟨j₁, hj₁, R₁, h₁, r₁⟩ := ihc hP.left R k (fun ⟨a, b'⟩ => hk ⟨a, by simp [len]; omega⟩)
    have hk' : steps Z P k ⟨b, R⟩ = steps Z P (k - j₁) ⟨b + c.len, R₁⟩ := by
      rw [← h₁, ← steps_add, Nat.add_sub_cancel' hj₁]
    have hd : CodeAt P (b + c.len) (d.compile (b + c.len)) := by simpa using hP.right
    obtain ⟨j₂, hj₂, R₂, h₂, r₂⟩ := ihd hd R₁ (k - j₁) (by
      rw [← hk']
      intro ⟨a, b'⟩
      exact hk ⟨by omega, by simp only [len]; omega⟩)
    refine ⟨j₁ + j₂, by omega, R₂, ?_, .seq r₁ r₂⟩
    rw [steps_add, h₁, h₂, len, add_assoc]
  | loop r c ih =>
    intro P b hP R k
    have hdec : P[b]? = some (.dec r (b + c.len + 3)) := by
      simpa [compile] using hP.at (i := 0) (by simp only [length_compile, len]; omega)
    have hinc : P[b + 1]? = some (.inc r) := by
      simpa [compile] using hP.at (i := 1) (by simp only [length_compile, len]; omega)
    have hjump : P[b + 2 + c.len]? = some (.jump b) := by
      have := (hP : CodeAt P b ([Instr.dec r (b + c.len + 3), .inc r] ++ c.compile (b + 2) ++
        [.jump b])).last
      simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at this
      rwa [show b + (0 + 1 + 1 + c.len) = b + 2 + c.len by omega] at this
    have hbody : CodeAt P (b + 2) (c.compile (b + 2)) := by
      have := (hP : CodeAt P b ([Instr.dec r (b + c.len + 3), .inc r] ++ c.compile (b + 2) ++
        [.jump b])).left.right
      simpa using this
    induction k using Nat.strong_induction_on generalizing R with
    | _ k IH =>
      intro hk
      by_cases h0 : R r = 0
      · -- The loop exits at once.
        cases k with
        | zero => exact absurd ⟨le_rfl, by simp [len, steps_zero]⟩ hk
        | succ k =>
          refine ⟨1, by omega, R, ?_, .loopZero h0⟩
          rw [steps_one, next_dec hdec, ite_eq_left h0]
          simp only [len, Config.mk.injEq, and_true]
          omega
      · -- Two steps restore the register and enter the body.
        have h2 : steps Z P 2 ⟨b, R⟩ = ⟨b + 2, R⟩ := by
          rw [steps_two, next_dec hdec, ite_eq_right h0, next_inc hinc]
          rw [Function.update_idem, Function.update_self,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Function.update_eq_self]
        have hk2 : 2 ≤ k := by
          by_contra hlt
          interval_cases k
          · exact hk ⟨le_rfl, by simp [len, steps_zero]⟩
          · rw [steps_one, next_dec hdec, ite_eq_right h0] at hk
            exact hk ⟨by simp, by simp only [len]; omega⟩
        have hk' : steps Z P k ⟨b, R⟩ = steps Z P (k - 2) ⟨b + 2, R⟩ := by
          rw [← h2, ← steps_add, Nat.add_sub_cancel' hk2]
        obtain ⟨j₁, hj₁, R₁, h₁, r₁⟩ := ih hbody R (k - 2) (by
          rw [← hk']
          intro ⟨a, b'⟩
          exact hk ⟨by omega, by simp only [len]; omega⟩)
        have hback : steps Z P (2 + j₁ + 1) ⟨b, R⟩ = ⟨b, R₁⟩ := by
          rw [steps_add, steps_add, h2, h₁, steps_one, next_jump hjump]
        have hk3 : 2 + j₁ + 1 ≤ k := by
          by_contra hlt
          have : k = 2 + j₁ := by
            have : 2 + j₁ ≤ k := by omega
            omega
          rw [this, steps_add, h2, h₁] at hk
          exact hk ⟨by dsimp only; omega, by dsimp only [len]; omega⟩
        have hk'' : steps Z P k ⟨b, R⟩ = steps Z P (k - (2 + j₁ + 1)) ⟨b, R₁⟩ := by
          rw [← hback, ← steps_add, Nat.add_sub_cancel' hk3]
        obtain ⟨j₂, hj₂, R₂, h₂, r₂⟩ := IH (k - (2 + j₁ + 1)) (by omega) R₁ (by rwa [← hk''])
        refine ⟨2 + j₁ + 1 + j₂, by omega, R₂, ?_, .loopStep h0 r₁ r₂⟩
        rw [steps_add, hback, h₂]

/-- **The partial function of a compiled structured program.** -/
theorem eval_compile {o : Syntax} {c : Cmd} (hc : c.Allowed o) (n m : ℕ) :
    Eval o (Program.code (c.compile 0)) n m ↔
      ∃ R', Runs o.oracle c (init n).regs R' ∧ R' 0 = m := by
  rw [eval_iff (ofCode?_code (allowed_compile hc 0))]
  have hP := codeAt_self (c.compile 0)
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hout : ¬ (0 ≤ (steps o.oracle (c.compile 0) s (init n)).pc ∧
        (steps o.oracle (c.compile 0) s (init n)).pc < 0 + c.len) := by
      rintro ⟨-, hlt⟩
      have hlt' : (steps o.oracle (c.compile 0) s (init n)).pc < (c.compile 0).length := by
        simpa using hlt
      unfold Halted step at hs
      rw [List.getElem?_eq_getElem hlt'] at hs
      have hmem := List.getElem_mem hlt'
      revert hs hmem
      cases (c.compile 0)[(steps o.oracle (c.compile 0) s (init n)).pc] <;>
        simp [halt_not_mem_compile]
      split <;> simp
    obtain ⟨j, hj, R', h₁, h₂⟩ := c.exits hP (init n).regs s hout
    refine ⟨R', h₂, ?_⟩
    have hhalt : Halted o.oracle (c.compile 0) (steps o.oracle (c.compile 0) j (init n)) := by
      rw [show init n = ⟨0, (init n).regs⟩ from rfl, h₁]
      simp [Halted, step]
    rw [halted_steps hj hhalt, show init n = ⟨0, (init n).regs⟩ from rfl, h₁]
  · rintro ⟨R', hR, rfl⟩
    obtain ⟨k, hk⟩ := reaches hR hP
    refine ⟨k, ?_, ?_⟩
    · rw [show init n = ⟨0, (init n).regs⟩ from rfl, hk]
      simp [Halted, step]
    · rw [show init n = ⟨0, (init n).regs⟩ from rfl, hk]

end Cmd

end EffectiveDomainTheory.Registers
