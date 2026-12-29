import EffectiveDomainTheory.Semidecidability.RegisterRealization
import EffectiveTopos.Computability.TuringMachine.Compiler.NativeRegister

/-!
# Kleene's first algebra realizes the register syntax (§41)

§41 presents `PC` by the numbering of partial computable functions used to present `K₁`
(§3.1). The native and register presentations are related by translations which preserve
complete partial values, including divergence, and not codes. `RegisterRealization` packages what
such a relation needs of an algebra, and `Oracle.registerRealization` provides it for `K₁^Z`.
This file provides it for Kleene's first algebra `K₁` itself, in its native presentation by
finite-table machines.

* `EffectiveTopos` gives one unlimited-register-machine (URM) program which computes native
  application on `⟨a, b⟩`, with the same domain (`exists_native_register_program`).
* `URM.interp B P` is a structured register program which runs a URM program `P` whose
  registers lie below `B`. Register `B` holds the program counter. One round of its loop either
  fires the instruction at the counter (`URM.runs_round_some`) or, once the counter has left the
  program, clears the running flag (`URM.runs_round_none`). The interpreter halts exactly when
  `P` halts, with the same output (`URM.runs_interp_iff`).
* `URM.exists_index` gives every URM program a register index for the same partial function.
* `NativeComparison.registerRealization`: **`K₁` realizes the plain register syntax.**
-/

noncomputable section

namespace EffectiveDomainTheory

namespace Registers

open Function (update)
open ComputabilityEquivalence

namespace URM

open Cmd

variable {Z : Set ℕ}

/-! ## Registers of URM programs -/

/-- The registers of a URM instruction lie below `B`. -/
def Fits (B : ℕ) : Register.Instr → Prop
  | .zero r => r < B
  | .succ r => r < B
  | .copy s d => s < B ∧ d < B
  | .jumpEq r s _ => r < B ∧ s < B

/-- A strict bound for the registers of a URM instruction. -/
def instrBound : Register.Instr → ℕ
  | .zero r => r + 1
  | .succ r => r + 1
  | .copy s d => max s d + 1
  | .jumpEq r s _ => max r s + 1

theorem fits_of_bound_le {B : ℕ} {i : Register.Instr} (h : instrBound i ≤ B) : Fits B i := by
  cases i <;> simp only [instrBound, Fits, Nat.add_one_le_iff, max_lt_iff] at h ⊢ <;> omega

/-- A strict bound, at least `1`, for the registers of a URM program. -/
def progBound (P : Register.Program) : ℕ := P.foldr (fun i b => max (instrBound i) b) 1

theorem bound_le_progBound {P : Register.Program} {i : Register.Instr} (h : i ∈ P) :
    instrBound i ≤ progBound P := by
  induction P with
  | nil => simp at h
  | cons j P ih =>
    simp only [progBound, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem one_le_progBound (P : Register.Program) : 1 ≤ progBound P := by
  induction P with
  | nil => exact le_rfl
  | cons j P ih =>
    simp only [progBound, List.foldr_cons] at ih ⊢
    exact ih.trans (le_max_right _ _)

/-! ## Register files of URM configurations -/

/-- The register file of a URM configuration `c`: the URM registers below `B`, the program
counter in register `B`, the running flag `f` in register `B + 1`, and empty registers above. -/
def enc (B f : ℕ) (c : Register.Config) : ℕ → ℕ := fun i =>
  if i < B then c.regs i else if i = B then c.pc else if i = B + 1 then f else 0

theorem enc_lt {B f : ℕ} (c : Register.Config) {i : ℕ} (h : i < B) : enc B f c i = c.regs i :=
  ite_eq_left h

theorem enc_scratch {B f : ℕ} (c : Register.Config) {i : ℕ} (h : B + 2 ≤ i) : enc B f c i = 0 := by
  simp only [enc]
  split_ifs <;> omega

/-- Close an equation between register files built from `enc` by updates. -/
macro "enc_eq" : tactic =>
  `(tactic| (funext i; simp only [enc, Function.update_apply, Register.write, List.length_cons] <;>
    split_ifs <;> first | rfl | omega | (subst_vars; omega) | (subst_vars; simp_all) | simp_all))

/-- Evaluate one register of a register file built from `enc` by updates. -/
macro "enc_val" : tactic =>
  `(tactic| (simp only [enc, Function.update_apply]; (try split_ifs) <;> omega))

/-! ## Instructions -/

/-- `R r := R r + k`. -/
def incs (r : ℕ) : ℕ → Cmd
  | 0 => skip
  | k + 1 => seq (inc r) (incs r k)

theorem runs_incs (r : ℕ) : ∀ (k : ℕ) (R : ℕ → ℕ), Runs Z (incs r k) R (update R r (R r + k))
  | 0, R => (Runs.skip R).of_eq (by simp)
  | k + 1, R => .seq (.inc r R) ((runs_incs r k _).of_eq (by regs_eq))

@[simp] theorem uses_incs (r k s : ℕ) : (incs r k).Uses s ↔ 0 < k ∧ r = s := by
  induction k with
  | zero => simp [incs, Uses]
  | succ k ih =>
    simp only [incs, Uses, ih]
    omega

theorem allowed_incs {o : Syntax} (r : ℕ) : ∀ k, (incs r k).Allowed o
  | 0 => allowed_skip
  | k + 1 => allowed_seq.mpr ⟨allowed_inc, allowed_incs r k⟩

/-- `R B := t`: jump to instruction `t`. -/
def setPC (B t : ℕ) : Cmd := seq (clear B) (incs B t)

theorem runs_setPC (B t : ℕ) (R : ℕ → ℕ) : Runs Z (setPC B t) R (update R B t) :=
  .seq (runs_clear B R) ((runs_incs B t _).of_eq (by regs_eq))

@[simp] theorem uses_setPC (B t s : ℕ) : (setPC B t).Uses s ↔ B = s := by
  simp only [setPC, Uses, uses_clear, uses_incs]
  tauto

/-- One URM instruction, with program counter `B`, through the empty scratch registers `B + 4`
and `B + 7`, …, `B + 10`. An equality test computes both truncated differences. -/
def exec (B : ℕ) : Register.Instr → Cmd
  | .zero r => seq (clear r) (inc B)
  | .succ r => seq (inc r) (inc B)
  | .copy s d => if s = d then inc B else seq (clear d) (seq (copy s d (B + 4)) (inc B))
  | .jumpEq r s t => if r = s then setPC B t else
      seq (diff r s (B + 8) (B + 10) (B + 4)) (seq (diff s r (B + 9) (B + 10) (B + 4))
        (seq (addTo (B + 9) (B + 8)) (ifz (B + 8) (B + 7) (setPC B t) (inc B))))

theorem not_uses_exec {B : ℕ} {i : Register.Instr} (hi : Fits B i) : ¬ (exec B i).Uses (B + 5) := by
  cases i <;> simp only [Fits] at hi <;> simp only [exec] <;> (try split_ifs) <;>
    simp [Uses] <;> omega

theorem allowed_exec {o : Syntax} (B : ℕ) (i : Register.Instr) : (exec B i).Allowed o := by
  cases i <;> simp only [exec] <;> (try split_ifs) <;>
    simp [allowed_seq, setPC, allowed_incs]

/-- **One URM instruction runs on register files.** -/
theorem runs_exec {B : ℕ} {i : Register.Instr} (hi : Fits B i) (c : Register.Config) :
    Runs Z (exec B i) (enc B 1 c) (enc B 1 (Register.execInstr i c)) := by
  cases i with
  | zero r =>
    simp only [Fits] at hi
    exact .seq (runs_clear r _) ((Runs.inc B _).of_eq (by simp only [Register.execInstr]; enc_eq))
  | succ r =>
    simp only [Fits] at hi
    exact .seq (.inc r _) ((Runs.inc B _).of_eq (by simp only [Register.execInstr]; enc_eq))
  | copy s d =>
    simp only [Fits] at hi
    simp only [exec]
    split_ifs with h
    · subst h
      exact (Runs.inc B _).of_eq (by simp only [Register.execInstr]; enc_eq)
    · refine .seq (runs_clear d _) (.seq (runs_copy h (by omega) (by omega) (by enc_val))
        ((Runs.inc B _).of_eq ?_))
      simp only [Register.execInstr]
      enc_eq
  | jumpEq r s t =>
    simp only [Fits] at hi
    simp only [exec]
    split_ifs with h
    · subst h
      exact (runs_setPC B t _).of_eq (by simp only [Register.execInstr, ite_true]; enc_eq)
    · have nd₁ : [r, s, B + 8, B + 10, B + 4].Nodup := by simp [List.nodup_cons]; omega
      have nd₂ : [s, r, B + 9, B + 10, B + 4].Nodup := by simp [List.nodup_cons]; omega
      -- The truncated differences, in registers `B + 8` and `B + 9`.
      have r₁ : Runs Z (diff r s (B + 8) (B + 10) (B + 4)) (enc B 1 c)
          (update (enc B 1 c) (B + 8) (c.regs s - c.regs r)) :=
        (runs_diff nd₁ (by enc_val) (by enc_val) (by enc_val)).of_eq
          (by rw [enc_lt c hi.1, enc_lt c hi.2])
      have r₂ : Runs Z (diff s r (B + 9) (B + 10) (B + 4))
          (update (enc B 1 c) (B + 8) (c.regs s - c.regs r))
          (update (update (enc B 1 c) (B + 8) (c.regs s - c.regs r)) (B + 9)
            (c.regs r - c.regs s)) :=
        (runs_diff nd₂ (by enc_val) (by enc_val) (by enc_val)).of_eq
          (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            enc_lt c hi.1, enc_lt c hi.2])
      have r₃ : Runs Z (addTo (B + 9) (B + 8))
          (update (update (enc B 1 c) (B + 8) (c.regs s - c.regs r)) (B + 9)
            (c.regs r - c.regs s))
          (update (enc B 1 c) (B + 8) (c.regs s - c.regs r + (c.regs r - c.regs s))) :=
        (runs_addTo (by omega) _).of_eq (by enc_eq)
      refine .seq r₁ (.seq r₂ (.seq r₃ ?_))
      by_cases e : c.regs r = c.regs s
      · refine (runs_ifz_zero (by omega) (by simp) (by simp only [Function.update_self]; omega)
          (by enc_val) (runs_setPC B t _)).of_eq ?_
        simp only [Register.execInstr, ite_eq_left e]
        enc_eq
      · refine runs_ifz_succ (by omega) (by simp [Uses]) (by simp [Uses])
          (by simp only [Function.update_self]; omega) (by enc_val) ((Runs.inc B _).of_eq ?_)
        simp only [Register.execInstr, ite_eq_right e]
        enc_eq

/-! ## Rounds -/

/-- One step of a round: fire the instruction `i` when the countdown `B + 2` is empty, and count
down otherwise. A fired instruction sets the countdown to `N`, so that the remaining steps of the
round count down without firing, and sets the flag `B + 6`. -/
def stepCmd (B N : ℕ) (i : Register.Instr) : Cmd :=
  seq (copy (B + 2) (B + 3) (B + 4))
    (ifz (B + 3) (B + 5) (seq (exec B i) (seq (incs (B + 2) N) (inc (B + 6)))) (dec (B + 2)))

theorem runs_stepCmd_succ {B N : ℕ} (i : Register.Instr) {R : ℕ → ℕ} {k : ℕ}
    (hC : R (B + 2) = k + 1) (hT : R (B + 3) = 0) (hU : R (B + 4) = 0) (hF : R (B + 5) = 0) :
    Runs Z (stepCmd B N i) R (update R (B + 2) k) := by
  refine .seq (runs_copy (by omega) (by omega) (by omega) hU)
    (runs_ifz_succ (by omega) (by simp [Uses]) (by simp [Uses]) ?_ ?_ ((Runs.dec _ _).of_eq ?_))
  · simp only [Function.update_self]; omega
  · rwa [Function.update_of_ne (by omega)]
  · regs_eq

theorem runs_stepCmd_zero {B N : ℕ} {i : Register.Instr} (hi : Fits B i) (c : Register.Config) :
    Runs Z (stepCmd B N i) (enc B 1 c)
      (update (update (enc B 1 (Register.execInstr i c)) (B + 2) N) (B + 6) 1) := by
  refine .seq ((runs_copy (by omega) (by omega) (by omega) (enc_scratch c (by omega))).of_eq ?_)
    (runs_ifz_zero (by omega) ?_ (enc_scratch c (by omega)) (enc_scratch c (by omega))
      (.seq (runs_exec hi c) (.seq (runs_incs _ _ _) ((Runs.inc _ _).of_eq ?_))))
  · enc_eq
  · simp only [Uses, uses_incs, not_or]
    exact ⟨not_uses_exec hi, by omega, by omega⟩
  · enc_eq

/-- The steps of a round, for the instructions `is`. -/
def scan (B N : ℕ) : List Register.Instr → Cmd
  | [] => skip
  | i :: is => seq (stepCmd B N i) (scan B N is)

theorem allowed_scan {o : Syntax} (B N : ℕ) : ∀ is, (scan B N is).Allowed o
  | [] => allowed_skip
  | i :: is => allowed_seq.mpr ⟨by simp [stepCmd, allowed_seq, allowed_exec, allowed_incs],
      allowed_scan B N is⟩

/-- **Steps with a large countdown count down without firing.** -/
theorem runs_scan_skip {B N : ℕ} : ∀ (is : List Register.Instr) {R : ℕ → ℕ},
    is.length ≤ R (B + 2) → R (B + 3) = 0 → R (B + 4) = 0 → R (B + 5) = 0 →
      Runs Z (scan B N is) R (update R (B + 2) (R (B + 2) - is.length))
  | [], R, _, _, _, _ => (Runs.skip R).of_eq (by simp)
  | i :: is, R, hC, hT, hU, hF => by
    obtain ⟨k, hk⟩ : ∃ k, R (B + 2) = k + 1 :=
      ⟨R (B + 2) - 1, by simp only [List.length_cons] at hC; omega⟩
    refine .seq (runs_stepCmd_succ i hk hT hU hF) ((runs_scan_skip is ?_ ?_ ?_ ?_).of_eq ?_)
    · simp only [Function.update_self, List.length_cons] at hC ⊢; omega
    · rwa [Function.update_of_ne (by omega)]
    · rwa [Function.update_of_ne (by omega)]
    · rwa [Function.update_of_ne (by omega)]
    · simp only [Function.update_idem, Function.update_self, List.length_cons, hk]
      congr 1
      omega

theorem length_le_of_fetch : ∀ {is : List Register.Instr} {x : ℕ},
    Register.fetch is x = none → is.length ≤ x
  | [], _, _ => Nat.zero_le _
  | _ :: _, 0, h => by simp [Register.fetch] at h
  | _ :: _, x + 1, h => by
    simp only [Register.fetch] at h
    simpa using length_le_of_fetch h

/-- **The step of the instruction at the countdown fires, and only it.** -/
theorem runs_scan_some {B N : ℕ} (c : Register.Config) : ∀ (is : List Register.Instr) (x : ℕ)
    {i : Register.Instr}, (∀ j ∈ is, Fits B j) → is.length ≤ N → Register.fetch is x = some i →
      Runs Z (scan B N is) (update (enc B 1 c) (B + 2) x)
        (update (update (enc B 1 (Register.execInstr i c)) (B + 2) (N + x + 1 - is.length))
          (B + 6) 1)
  | [], _, _, _, _, h => by simp [Register.fetch] at h
  | j :: is, 0, i, hfits, hN, h => by
    simp only [Register.fetch, Option.some.injEq] at h
    subst h
    simp only [List.length_cons] at hN
    refine .seq ((runs_stepCmd_zero (hfits _ List.mem_cons_self) c).congr (by enc_eq) rfl)
      ((runs_scan_skip is (by enc_val) (by enc_val) (by enc_val) (by enc_val)).of_eq ?_)
    enc_eq
  | j :: is, x + 1, i, hfits, hN, h => by
    simp only [Register.fetch] at h
    simp only [List.length_cons] at hN
    refine .seq ((runs_stepCmd_succ j (by enc_val) (by enc_val) (by enc_val) (by enc_val)).of_eq
      (Function.update_idem _ _ _))
      ((runs_scan_some c is x (fun j hj => hfits j (List.mem_cons_of_mem _ hj)) (by omega) h).of_eq
        ?_)
    enc_eq

/-- One round of the interpreter of `P`: copy the program counter `B` into the countdown, run
the steps of all instructions, and clear the running flag `B + 1` when none has fired. -/
def round (B : ℕ) (P : Register.Program) : Cmd :=
  seq (copy B (B + 2) (B + 4)) (seq (scan B P.length P) (seq (clear (B + 2))
    (ifz (B + 6) (B + 7) (dec (B + 1)) skip)))

/-- **A round performs one URM transition.** -/
theorem runs_round_some {B : ℕ} {P : Register.Program} (hP : ∀ i ∈ P, Fits B i)
    {c c' : Register.Config} (h : Register.step P c = some c') :
    Runs Z (round B P) (enc B 1 c) (enc B 1 c') := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, Register.fetch P c.pc = some i ∧ Register.execInstr i c = c' := by
    simpa [Register.step] using h
  refine .seq ((runs_copy (by omega) (by omega) (by omega) (enc_scratch c (by omega))).of_eq ?_)
    (.seq (runs_scan_some c P c.pc hP le_rfl hi) (.seq (runs_clear _ _)
      (runs_ifz_succ (by omega) (by simp [Uses]) (by simp [Uses]) (by enc_val) (by enc_val)
        ((Runs.skip _).of_eq ?_))))
  · enc_eq
  · enc_eq

/-- **A round at a halting configuration clears the running flag.** -/
theorem runs_round_none {B : ℕ} {P : Register.Program} {c : Register.Config}
    (h : Register.step P c = none) : Runs Z (round B P) (enc B 1 c) (enc B 0 c) := by
  have hlen : P.length ≤ c.pc := length_le_of_fetch (by simpa [Register.step] using h)
  refine .seq ((runs_copy (by omega) (by omega) (by omega) (enc_scratch c (by omega))).of_eq ?_)
    (.seq (runs_scan_skip P (R := update (enc B 1 c) (B + 2) c.pc) (by enc_val) (by enc_val)
      (by enc_val) (by enc_val))
      (.seq (runs_clear _ _) ((runs_ifz_zero (by omega) (by simp [Uses]) (by enc_val) (by enc_val)
        (.dec _ _)).of_eq ?_)))
  · enc_eq
  · enc_eq

theorem allowed_round {o : Syntax} (B : ℕ) (P : Register.Program) : (round B P).Allowed o := by
  simp [round, allowed_seq, allowed_scan]

/-! ## The interpreter -/

theorem runs_loop_of_run {B : ℕ} {P : Register.Program} (hP : ∀ i ∈ P, Fits B i) :
    ∀ (fuel : ℕ) (c final : Register.Config), Register.run fuel P c = some final →
      Runs Z (loop (B + 1) (round B P)) (enc B 1 c) (enc B 0 final)
  | 0, c, final, h => by simp [Register.run] at h
  | fuel + 1, c, final, h => by
    have h1 : enc B 1 c (B + 1) ≠ 0 := by enc_val
    cases hs : Register.step P c with
    | none =>
      simp only [Register.run, hs, Option.some.injEq] at h
      subst h
      exact .loopStep h1 (runs_round_none hs) (.loopZero (by enc_val))
    | some c' =>
      simp only [Register.run, hs] at h
      exact .loopStep h1 (runs_round_some hP hs) (runs_loop_of_run hP fuel c' final h)

theorem run_of_runs_loop {B : ℕ} {P : Register.Program} (hP : ∀ i ∈ P, Fits B i) {cmd : Cmd}
    {R R' : ℕ → ℕ} (h : Runs Z cmd R R') : cmd = loop (B + 1) (round B P) → ∀ c, R = enc B 1 c →
      ∃ fuel final, Register.run fuel P c = some final ∧ R' = enc B 0 final := by
  induction h with
  | skip => intro he; cases he
  | inc => intro he; cases he
  | dec => intro he; cases he
  | query => intro he; cases he
  | seq => intro he; cases he
  | loopZero h0 =>
    intro he c hR
    cases he
    subst hR
    exact absurd h0 (by simp [enc])
  | loopStep h0 hr hl _ ih₂ =>
    intro he c hR
    cases he
    subst hR
    cases hs : Register.step P c with
    | none =>
      have e₁ := hr.det (runs_round_none hs)
      subst e₁
      exact ⟨1, c, by simp [Register.run, hs], hl.det (.loopZero (by enc_val))⟩
    | some c' =>
      obtain ⟨fuel, final, hf, e⟩ := ih₂ rfl c' (hr.det (runs_round_some hP hs))
      exact ⟨fuel + 1, final, by simp [Register.run, hs, hf], e⟩

/-- The register program which runs the URM program `P`, whose registers lie below `B`. -/
def interp (B : ℕ) (P : Register.Program) : Cmd := seq (inc (B + 1)) (loop (B + 1) (round B P))

theorem allowed_interp {o : Syntax} (B : ℕ) (P : Register.Program) : (interp B P).Allowed o :=
  allowed_seq.mpr ⟨allowed_inc, allowed_loop.mpr (allowed_round B P)⟩

/-- **The interpreter halts exactly when the URM program halts, with the same output.** -/
theorem runs_interp_iff {B : ℕ} {P : Register.Program} (hB : 0 < B) (hP : ∀ i ∈ P, Fits B i)
    (n m : ℕ) :
    (∃ R', Runs Z (interp B P) (init n).regs R' ∧ R' 0 = m) ↔ Register.Outputs P n m := by
  have e : update (init n).regs (B + 1) ((init n).regs (B + 1) + 1) =
      enc B 1 (Register.initial n) := by
    simp only [init, Register.initial]
    enc_eq
  have out (final : Register.Config) : enc B 0 final 0 = final.regs 0 := enc_lt final hB
  constructor
  · rintro ⟨R', h, rfl⟩
    rw [interp] at h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      obtain ⟨fuel, final, hf, rfl⟩ := run_of_runs_loop hP h₂ rfl _ e
      exact ⟨fuel, final, hf, (out final).symm⟩
  · rintro ⟨fuel, final, hf, rfl⟩
    exact ⟨_, .seq (.inc _ _) ((runs_loop_of_run hP fuel _ final hf).congr e.symm rfl), out final⟩

/-- **Every URM program has a register index** of the plain syntax, for the same partial
function, including divergence. -/
theorem exists_index (P : Register.Program) :
    ∃ w, ∀ n m, Eval none w n m ↔ Register.Outputs P n m := by
  refine ⟨Program.code ((interp (progBound P) P).compile 0), fun n m => ?_⟩
  rw [Cmd.eval_compile (allowed_interp _ _)]
  exact runs_interp_iff (one_le_progBound P)
    (fun _ hi => fits_of_bound_le (bound_le_progBound hi)) n m

end URM

end Registers

namespace NativeComparison

open EffectiveTopos.Computability Relative Programs

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **Kleene's first algebra realizes the plain register syntax**: it is numerical, the empty
oracle is tracked, and native application `a · b` is the partial function of one register index
on `⟨a, b⟩`, with the same domain. -/
theorem registerRealization : RegisterRealization K₁ none where
  numerical := isNumerical_native
  query := (Tracked.const (y := 0) trivial).congr fun n => by
    simp [Registers.Syntax.oracle, Oracle.query]
  simulate := by
    obtain ⟨P, hP⟩ := TuringMachine.exists_native_register_program
    obtain ⟨w, hw⟩ := Registers.URM.exists_index P
    exact ⟨w, fun a b c => (hw _ c).trans (hP a b c).symm⟩

end NativeComparison

end EffectiveDomainTheory
