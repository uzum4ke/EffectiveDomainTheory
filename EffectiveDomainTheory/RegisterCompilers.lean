import EffectiveDomainTheory.RegisterCompleteness
import EffectiveDomainTheory.RegisterRecursion

/-!
# The compilers of Proposition 7.18

"For `s(e, a)` output the finite syntax of a wrapper that inserts the literals `e`, `a`, pairs `a`
with the input, and runs the universal interpreter. Coding this finite wrapper is a total
recursive operation on `(e, a)`; it does not run the program `e`. For `c(e, d)` output a wrapper
that first interprets `d` on the input, then interprets `e` on the result."

* `wrap W K a b`: address `0` jumps over the fixed program `W`, placed at address `1` and followed
  by `halt`, to the literals: `a` increments of register `K` and `b` of register `K + 1`. They end
  with a jump to `W`. `eval_wrap`: the partial function of the wrapper is that of `W` started with
  the literals in their registers, including divergence.
* `wrapper U K a b`: the wrapper whose fixed part pairs the literals with the input and runs `U`,
  so that on `x` it runs `U` on `⟨a, ⟨b, x⟩⟩` (`eval_wrapper`). Its code is a primitive recursive
  function of `(a, b)` (`primrec_wrapper`).
* **Proposition 7.18.** `spec o e a` (`s(e, a)`) satisfies (7.7) (`eval_spec`), and `comp o e d`
  (`c(e, d)`) satisfies (7.8) (`eval_comp`), for every syntax `o`. Both are primitive recursive
  in every oracle (`primrec_spec`, `primrec_comp`). `eval_spec_spec`: iterating `s` specializes
  several parameters.
-/

noncomputable section

namespace EffectiveDomainTheory.Registers

open Function (update)
open Oracle (fstN sndN fstN_pair sndN_pair)

variable {Z : Set ℕ}

/-! ## Single steps of non-halting instructions -/

theorem step_ne_none {P : Program} {pc : ℕ} {x : Instr} (h : P[pc]? = some x) (hx : x ≠ .halt)
    (R : ℕ → ℕ) : step Z P ⟨pc, R⟩ ≠ none := by
  cases x with
  | halt => exact absurd rfl hx
  | dec r l =>
    simp only [step, h]
    split <;> simp
  | _ => simp [step, h]

/-! ## Wrappers -/

/-- The literals: `a` increments of register `K`, then `b` increments of register `K + 1`. -/
def literals (K a b : ℕ) : Program := List.replicate a (.inc K) ++ List.replicate b (.inc (K + 1))

/-- The fixed part of a wrapper: a jump to the literals, the program `W` at address `1`, and
`halt`. -/
def prefixOf (W : Cmd) : Program := [.jump (W.len + 2)] ++ W.compile 1 ++ [.halt]

/-- **A wrapper** around the fixed program `W`, with the literals `a` and `b`. -/
def wrap (W : Cmd) (K a b : ℕ) : Program := prefixOf W ++ literals K a b ++ [.jump 1]

theorem getElem?_append_add {α : Type*} (l r : List α) (i : ℕ) :
    (l ++ r)[l.length + i]? = r[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

@[simp] theorem length_prefixOf (W : Cmd) : (prefixOf W).length = W.len + 2 := by
  simp [prefixOf]

@[simp] theorem length_literals (K a b : ℕ) : (literals K a b).length = a + b := by
  simp [literals]

section Wrap

variable {W : Cmd} {K a b : ℕ}

theorem wrap_zero : (wrap W K a b)[0]? = some (.jump (W.len + 2)) := by
  simp [wrap, prefixOf]

theorem codeAt_wrap : Cmd.CodeAt (wrap W K a b) 1 (W.compile 1) := fun i hi => by
  simp only [wrap, prefixOf, List.append_assoc]
  rw [show 1 + i = [Instr.jump (W.len + 2)].length + i by simp, getElem?_append_add,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem wrap_halt : (wrap W K a b)[1 + W.len]? = some .halt := by
  have e := getElem?_append_add ([Instr.jump (W.len + 2)] ++ W.compile 1) [.halt] 0
  simp only [List.length_append, List.length_singleton, Cmd.length_compile, add_zero] at e
  rw [wrap, List.append_assoc, List.getElem?_append_left (by simp; omega), prefixOf, e]
  rfl

theorem wrap_literal {i : ℕ} (hi : i < a + b) :
    (wrap W K a b)[W.len + 2 + i]? = some (.inc (if i < a then K else K + 1)) := by
  have e := getElem?_append_add (prefixOf W) (literals K a b) i
  simp only [length_prefixOf] at e
  rw [wrap, List.getElem?_append_left (by simp; omega), e, literals]
  by_cases h : i < a
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · have e' := getElem?_append_add (List.replicate a (Instr.inc K))
      (List.replicate b (Instr.inc (K + 1))) (i - a)
    simp only [List.length_replicate, Nat.add_sub_cancel' (not_lt.mp h)] at e'
    rw [e']
    simp [h, show i - a < b by omega]

theorem wrap_last : (wrap W K a b)[W.len + 2 + (a + b)]? = some (.jump 1) := by
  have e := getElem?_append_add (prefixOf W ++ literals K a b) [Instr.jump 1] 0
  simp only [List.length_append, length_prefixOf, length_literals, add_zero] at e
  rw [wrap, e]
  rfl

/-- The literals are written one by one. -/
theorem steps_literals (R : ℕ → ℕ) : ∀ i ≤ a + b, steps Z (wrap W K a b) i ⟨W.len + 2, R⟩ =
    ⟨W.len + 2 + i, update (update R K (R K + min i a)) (K + 1)
      (update R K (R K + min i a) (K + 1) + (i - a))⟩ := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [steps, Function.iterate_succ_apply', ← steps, ih (by omega),
      Cmd.next_inc (wrap_literal (by omega))]
    simp only [Config.mk.injEq, show W.len + 2 + i + 1 = W.len + 2 + (i + 1) by omega, true_and]
    by_cases h : i < a
    · rw [ite_eq_left h, min_eq_left (by omega : i ≤ a), min_eq_left (by omega : i + 1 ≤ a),
        show i - a = 0 by omega, show i + 1 - a = 0 by omega]
      regs_eq
    · rw [ite_eq_right h, min_eq_right (by omega : a ≤ i), min_eq_right (by omega : a ≤ i + 1),
        show i + 1 - a = i - a + 1 by omega]
      regs_eq

/-- The configuration of the wrapper after its first `s ≤ a + b + 1` steps. -/
theorem steps_wrap_pc (R : ℕ → ℕ) : ∀ i ≤ a + b,
    (steps Z (wrap W K a b) (i + 1) ⟨0, R⟩).pc = W.len + 2 + i := by
  intro i hi
  rw [show i + 1 = 1 + i by omega, steps_add, Cmd.steps_one, Cmd.next_jump wrap_zero,
    steps_literals R i hi]

theorem steps_wrap (n : ℕ) (hK : 0 < K) :
    steps Z (wrap W K a b) (a + b + 2) (init n) =
      ⟨1, update (update (init n).regs K a) (K + 1) b⟩ := by
  rw [show a + b + 2 = 1 + ((a + b) + 1) by omega, steps_add, Cmd.steps_one,
    show init n = ⟨0, (init n).regs⟩ from rfl, Cmd.next_jump wrap_zero, steps_add,
    steps_literals _ _ le_rfl, Cmd.steps_one, Cmd.next_jump wrap_last]
  have h0 : (init n).regs K = 0 := by simp [init, Function.update_of_ne (Nat.pos_iff_ne_zero.mp hK)]
  have h1 : (init n).regs (K + 1) = 0 := by simp [init]
  simp only [Nat.add_sub_cancel_left, min_eq_right (Nat.le_add_right a b),
    Function.update_of_ne (show K + 1 ≠ K by omega), h0, h1,
    zero_add]

/-- The wrapper does not halt before it reaches `W`. -/
theorem not_halted_wrap (n : ℕ) {s : ℕ} (hs : s < a + b + 2) :
    ¬ Halted Z (wrap W K a b) (steps Z (wrap W K a b) s (init n)) := by
  intro h
  cases s with
  | zero => exact step_ne_none wrap_zero (by simp) _ h
  | succ i =>
    have hpc := steps_wrap_pc (Z := Z) (W := W) (K := K) (a := a) (b := b) (init n).regs i
      (by omega)
    have e : steps Z (wrap W K a b) (i + 1) (init n) =
        ⟨W.len + 2 + i, (steps Z (wrap W K a b) (i + 1) (init n)).regs⟩ := by
      rw [← hpc]; rfl
    rw [e] at h
    by_cases hi : i < a + b
    · exact step_ne_none (wrap_literal hi) (by simp) _ h
    · obtain rfl : i = a + b := by omega
      exact step_ne_none wrap_last (by simp) _ h

/-- **The partial function of a wrapper** is that of its fixed program, started with the
literals in their registers. Divergence is included. -/
theorem eval_wrap {o : Syntax} (hW : W.Allowed o) (hK : 0 < K) (n m : ℕ) :
    Eval o (Program.code (wrap W K a b)) n m ↔
      ∃ R', Cmd.Runs o.oracle W (update (update (init n).regs K a) (K + 1) b) R' ∧ R' 0 = m := by
  have hA : Program.Allowed o (wrap W K a b) := by
    intro i hi
    simp only [wrap, prefixOf, literals, List.mem_append, List.mem_singleton,
      List.mem_replicate] at hi
    rcases hi with (((rfl | hi) | rfl) | (⟨-, rfl⟩ | ⟨-, rfl⟩)) | rfl
    · cases o <;> trivial
    · exact Cmd.allowed_compile hW 1 i hi
    · cases o <;> trivial
    · cases o <;> trivial
    · cases o <;> trivial
    · cases o <;> trivial
  rw [eval_iff (ofCode?_code hA)]
  have hpre := steps_wrap (Z := o.oracle) (W := W) (a := a) (b := b) n hK
  set Rl := update (update (init n).regs K a) (K + 1) b
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs2 : a + b + 2 ≤ s := by
      by_contra hlt
      exact not_halted_wrap n (by omega) hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs2
    rw [steps_add, hpre] at hs ⊢
    have hout : ¬ (1 ≤ (steps o.oracle (wrap W K a b) t ⟨1, Rl⟩).pc ∧
        (steps o.oracle (wrap W K a b) t ⟨1, Rl⟩).pc < 1 + W.len) := by
      rintro ⟨h₁, h₂⟩
      have hi : (steps o.oracle (wrap W K a b) t ⟨1, Rl⟩).pc - 1 < (W.compile 1).length := by
        simp only [Cmd.length_compile]; omega
      have hx := codeAt_wrap (W := W) (K := K) (a := a) (b := b) _ hi
      rw [show 1 + ((steps o.oracle (wrap W K a b) t ⟨1, Rl⟩).pc - 1) =
        (steps o.oracle (wrap W K a b) t ⟨1, Rl⟩).pc by omega] at hx
      refine step_ne_none hx ?_ (steps o.oracle (wrap W K a b) t ⟨1, Rl⟩).regs hs
      intro e
      exact Cmd.halt_not_mem_compile W 1 (e ▸ List.getElem_mem hi)
    obtain ⟨j, hj, R', h₁, h₂⟩ := W.exits codeAt_wrap _ t hout
    refine ⟨R', h₂, ?_⟩
    have hh : Halted o.oracle (wrap W K a b) (steps o.oracle (wrap W K a b) j ⟨1, Rl⟩) := by
      rw [h₁]
      simp [Halted, step, wrap_halt]
    rw [halted_steps hj hh, h₁]
  · rintro ⟨R', hR', rfl⟩
    obtain ⟨k, hk⟩ := Cmd.reaches hR' codeAt_wrap
    refine ⟨a + b + 2 + k, ?_, ?_⟩
    · rw [steps_add, hpre, hk]
      simp [Halted, step, wrap_halt]
    · rw [steps_add, hpre, hk]

end Wrap

/-! ## Codes of wrappers -/

/-- Put the code of a fixed list of instructions in front of a coded program. -/
def prepend (l : List Instr) (c : ℕ) : ℕ := l.foldr (fun x c => cons x.code c) c

theorem code_append (l r : Program) : Program.code (l ++ r) = prepend l (Program.code r) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, Program.code, List.map_cons, listCode] at ih ⊢;
                   rw [ih]; rfl

theorem code_replicate_append (k : ℕ) (x : Instr) (r : Program) :
    Program.code (List.replicate k x ++ r) = (cons x.code)^[k] (Program.code r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply', ← ih]
    rfl

theorem primrec_prepend (l : List Instr) {f : ℕ → ℕ} (hf : Oracle.PrimrecIn Z f) :
    Oracle.PrimrecIn Z fun n => prepend l (f n) := by
  induction l with
  | nil => exact hf
  | cons x l ih => exact primrec_cons (.const _) ih

theorem code_wrap (W : Cmd) (K a b : ℕ) : Program.code (wrap W K a b) =
    prepend (prefixOf W) ((cons (Instr.inc K).code)^[a] ((cons (Instr.inc (K + 1)).code)^[b]
      (Program.code [.jump 1]))) := by
  rw [wrap, literals, List.append_assoc, code_append, List.append_assoc,
    code_replicate_append, code_replicate_append]

/-- **Coding a wrapper is primitive recursive in its literals**, for every oracle. -/
theorem primrec_wrap (W : Cmd) (K : ℕ) :
    Oracle.PrimrecIn Z fun y => Program.code (wrap W K (fstN y) (sndN y)) := by
  refine (primrec_prepend _ (Oracle.PrimrecIn.iterate' (primrec_cons (.const _) .id)
    (Oracle.PrimrecIn.iterate' (primrec_cons (.const _) .id) (.const _) .right) .left)).of_eq
      fun y => (code_wrap W K _ _).symm

/-! ## Wrappers which pair their literals with the input -/

/-- The fixed part: `x ↦ ⟨R K, ⟨R (K + 1), x⟩⟩`, then `U`. -/
def pairing (U : Cmd) (K : ℕ) : Cmd := .seq (Cmd.pairWith (K + 1)) (.seq (Cmd.pairWith K) U)

/-- **The wrapper** which on `x` runs `U` on `⟨a, ⟨b, x⟩⟩`. -/
def wrapper (U : Cmd) (K a b : ℕ) : ℕ := Program.code (wrap (pairing U K) K a b)

theorem primrec_wrapper (U : Cmd) (K : ℕ) :
    Oracle.PrimrecIn Z fun y => wrapper U K (fstN y) (sndN y) := primrec_wrap _ K

theorem eval_wrapper {o : Syntax} {U : Cmd} {B K : ℕ} {F : ℕ → ℕ → Prop} (hUa : U.Allowed o)
    (hU : Cmd.PComputes o.oracle U B F) (hK : max B 10 ≤ K) (a b x m : ℕ) :
    Eval o (wrapper U K a b) x m ↔ F (Nat.pair a (Nat.pair b x)) m := by
  have hB : B ≤ K := le_trans (le_max_left _ _) hK
  have h10 : 10 ≤ K := le_trans (le_max_right _ _) hK
  rw [wrapper, eval_wrap (by simp [pairing, Cmd.allowed_seq, hUa]) (by omega)]
  set R₀ := update (update (init x).regs K a) (K + 1) b
  have e₁ : (K = 0) = False := eq_false (by omega)
  have e₂ : (0 = K) = False := eq_false (by omega)
  have hc₁ : Cmd.Clean 10 R₀ := fun i hi hi' => by
    simp only [R₀, init, Function.update_apply]
    split_ifs <;> omega
  have h₁ := Cmd.runs_pairWith (Z := o.oracle) (by omega : 10 ≤ K + 1) hc₁
  set R₁ := update (update R₀ 0 (Nat.pair (R₀ (K + 1)) (R₀ 0))) (K + 1) 0
  have hc₂ : Cmd.Clean 10 R₁ := fun i hi hi' => by
    simp only [R₁, R₀, init, Function.update_apply]
    split_ifs <;> omega
  have h₂ := Cmd.runs_pairWith (Z := o.oracle) (by omega : 10 ≤ K) hc₂
  set R₂ := update (update R₁ 0 (Nat.pair (R₁ K) (R₁ 0))) K 0
  have hc₃ : Cmd.Clean B R₂ := fun i hi hi' => by
    simp only [R₂, R₁, R₀, init, Function.update_apply]
    split_ifs <;> omega
  have hv : R₂ 0 = Nat.pair a (Nat.pair b x) := by
    simp [R₂, R₁, R₀, init, e₁, e₂]
  have hR₂ : R₂ = update (fun _ => 0) 0 (Nat.pair a (Nat.pair b x)) := by
    funext i
    simp only [R₂, R₁, R₀, init, Function.update_apply, e₁, e₂]
    split_ifs <;> first | rfl | omega | (subst_vars; simp_all)
  constructor
  · rintro ⟨R', hR', rfl⟩
    cases hR' with
    | seq k₁ k₂ =>
      obtain rfl := k₁.det h₁
      cases k₂ with
      | seq k₂ k₃ =>
        obtain rfl := k₂.det h₂
        obtain ⟨m, hm, rfl⟩ := (hU.runs _ hc₃ _).mp k₃
        rw [hv] at hm
        simpa using hm
  · intro hm
    refine ⟨_, .seq h₁ (.seq h₂ ((hU.runs _ hc₃ _).mpr ⟨m, hv ▸ hm, rfl⟩)), by simp⟩

/-! ## Proposition 7.18 -/

variable (o : Syntax)

/-- The universal register program `⟨e, x⟩ ↦ φ_e(x)`. -/
theorem exists_interpreter : ∃ c B, c.Allowed o ∧
    Cmd.PComputes o.oracle c B fun y m => Eval o (fstN y) (sndN y) m :=
  Cmd.exists_pcomputes o (partrecIn_eval o)

/-- The register program `⟨e, ⟨d, x⟩⟩ ↦ φ_e(φ_d(x))`: interpret `d` on the input, then `e` on the
result. -/
theorem exists_composer : ∃ c B, c.Allowed o ∧ Cmd.PComputes o.oracle c B fun y m =>
    ∃ k, Eval o (fstN (sndN y)) (sndN (sndN y)) k ∧ Eval o (fstN y) k m := by
  refine Cmd.exists_pcomputes o ((Oracle.PartrecIn.comp (partrecIn_eval o)
    (Oracle.PartrecIn.pair .left (Oracle.PartrecIn.comp (partrecIn_eval o) .right))).congr
      fun y m => ?_)
  constructor
  · rintro ⟨_, ⟨_, k, rfl, ⟨_, rfl, hk⟩, rfl⟩, hm⟩
    exact ⟨k, hk, by simpa using hm⟩
  · rintro ⟨k, hk, hm⟩
    exact ⟨_, ⟨_, k, rfl, ⟨_, rfl, hk⟩, rfl⟩, by simpa using hm⟩

/-- The interpreter. -/
def interpreter : Cmd := (exists_interpreter o).choose

/-- Its register bound. -/
def interpreterBound : ℕ := (exists_interpreter o).choose_spec.choose

/-- The composer. -/
def composer : Cmd := (exists_composer o).choose

/-- Its register bound. -/
def composerBound : ℕ := (exists_composer o).choose_spec.choose

/-- **The specialization compiler** `s(e, a)`. -/
def spec (e a : ℕ) : ℕ := wrapper (interpreter o) (max (interpreterBound o) 10) e a

/-- **The composition compiler** `c(e, d)`. -/
def comp (e d : ℕ) : ℕ := wrapper (composer o) (max (composerBound o) 10) e d

/-- **Display (7.7)**: `φ_{s(e, a)}(x) ≃ φ_e(⟨a, x⟩)`. -/
theorem eval_spec (e a x m : ℕ) : Eval o (spec o e a) x m ↔ Eval o e (Nat.pair a x) m := by
  have h : (interpreter o).Allowed o ∧ Cmd.PComputes o.oracle (interpreter o) (interpreterBound o)
      fun y m => Eval o (fstN y) (sndN y) m := (exists_interpreter o).choose_spec.choose_spec
  rw [spec, eval_wrapper h.1 h.2 le_rfl]
  simp

/-- **Display (7.8)**: `φ_{c(e, d)}(x) ≃ φ_e(φ_d(x))`. If `φ_d(x)` diverges, so does the
composite. -/
theorem eval_comp (e d x m : ℕ) :
    Eval o (comp o e d) x m ↔ ∃ k, Eval o d x k ∧ Eval o e k m := by
  have h : (composer o).Allowed o ∧ Cmd.PComputes o.oracle (composer o) (composerBound o)
      fun y m => ∃ k, Eval o (fstN (sndN y)) (sndN (sndN y)) k ∧ Eval o (fstN y) k m :=
    (exists_composer o).choose_spec.choose_spec
  rw [comp, eval_wrapper h.1 h.2 le_rfl]
  simp

theorem primrec_spec : Oracle.PrimrecIn Z fun y => spec o (fstN y) (sndN y) :=
  primrec_wrapper _ _

theorem primrec_comp : Oracle.PrimrecIn Z fun y => comp o (fstN y) (sndN y) :=
  primrec_wrapper _ _

/-- **Iterated specialization** fixes several parameters. -/
theorem eval_spec_spec (e a b x m : ℕ) :
    Eval o (spec o (spec o e a) b) x m ↔ Eval o e (Nat.pair a (Nat.pair b x)) m := by
  rw [eval_spec, eval_spec]

end EffectiveDomainTheory.Registers
