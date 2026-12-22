import EffectiveDomainTheory.OracleAlgebra

/-!
# Register programs (§3.1)

§3.1: "We fix a finite register-program syntax with instructions for increment, zero test with
decrement, jumps, and halt. Finite instruction lists have primitive recursive codes. Invalid codes
are interpreted as a permanently looping program." The earlier manuscript, *Synthetic Algorithmic
Information and Randomness*, adds in its §7.8 "register programs with an oracle-query
instruction"; the standalone manuscript has no counterpart. This file fixes both syntaxes and
their semantics.

* `Instr`: `inc r`, `dec r l` (if register `r` is zero jump to `l`, else decrement it), `jump l`,
  `halt`, and the oracle query `query r`, which replaces the contents `x` of register `r` by
  `χ_Z(x)`.
* `Syntax`: `none` is the plain syntax of §3.1, where `query` is not an instruction; `some Z` is the
  syntax with oracle `Z` of the earlier §7.8.
* Codes: an instruction has a code `⟨tag, arguments⟩` (`Instr.code`), and a program is a list of
  instruction codes (`Program.code`). Every number is the code of a list of numbers (`decodeList`,
  a bijection). A number is a valid program code when each entry decodes to an instruction of the
  syntax (`ofCode?`).
* Semantics: a configuration is a program counter and a register file. Registers not mentioned
  contain `0`. The input is placed in register `0` and the output is read from register `0`. A
  configuration has halted when the counter reaches a `halt` instruction or leaves the program.
* `T o e n s m` (display (3.1)): the code `e` is valid and its program, started on `n`, has halted
  after `s` steps with output `m`. `Eval o e n m` is `∃ s, T o e n s m`, the graph of `φ_e`, and it
  is functional (`Eval.det`). `T` is monotone in `s` (`T.mono`).
* `phi o e` is the partial function `φ_e`. An invalid code loops (`phi_invalid`).

The primitive-recursiveness of configurations, one-step execution and bounded simulation is in
`EffectiveDomainTheory.RegisterRecursion`.
-/

noncomputable section

namespace EffectiveDomainTheory.Registers

open Oracle (fstN sndN fstN_pair sndN_pair)

/-! ## Syntax -/

/-- The instructions. -/
inductive Instr where
  /-- Increment register `r`. -/
  | inc (r : ℕ)
  /-- Zero test with decrement: if register `r` is zero jump to `l`, otherwise decrement it. -/
  | dec (r l : ℕ)
  /-- Jump to `l`. -/
  | jump (l : ℕ)
  /-- Halt. -/
  | halt
  /-- The oracle query: register `r` receives `χ_Z` of its contents. -/
  | query (r : ℕ)
  deriving DecidableEq

/-- Programs are finite instruction lists. -/
abbrev Program := List Instr

/-- A syntax: `none` is the plain register syntax of §3.1, `some Z` the syntax with an oracle-query
instruction for `Z` (the earlier §7.8). -/
abbrev Syntax := Option (Set ℕ)

/-- The oracle consulted by a syntax. The plain syntax never consults it. -/
def Syntax.oracle : Syntax → Set ℕ
  | none => ∅
  | some Z => Z

/-- The instructions of a syntax: the query instruction belongs only to an oracle syntax. -/
def Instr.Allowed : Syntax → Instr → Prop
  | none, .query _ => False
  | _, _ => True

instance (o : Syntax) (i : Instr) : Decidable (i.Allowed o) := by
  cases o <;> cases i <;> simp only [Instr.Allowed] <;> infer_instance

/-- A program of the syntax `o`. -/
def Program.Allowed (o : Syntax) (P : Program) : Prop := ∀ i ∈ P, i.Allowed o

instance (o : Syntax) (P : Program) : Decidable (Program.Allowed o P) :=
  inferInstanceAs (Decidable (∀ i ∈ P, i.Allowed o))

/-- A plain program belongs to every syntax. -/
theorem Instr.Allowed.of_none {i : Instr} (h : i.Allowed none) (o : Syntax) : i.Allowed o := by
  cases o <;> cases i <;> simp_all [Instr.Allowed]

theorem Program.Allowed.of_none {P : Program} (h : Program.Allowed none P) (o : Syntax) :
    Program.Allowed o P :=
  fun i hi => (h i hi).of_none o

/-! ## Codes of lists -/

/-- The code of `a :: l`. The empty list has code `0`. -/
def cons (a l : ℕ) : ℕ := Nat.pair a l + 1

/-- The head of a coded list; `0` for the empty list. -/
def head (c : ℕ) : ℕ := fstN (c - 1)

/-- The tail of a coded list; the empty list for the empty list. -/
def tail (c : ℕ) : ℕ := sndN (c - 1)

@[simp] theorem head_cons (a l : ℕ) : head (cons a l) = a := by simp [head, cons]

@[simp] theorem tail_cons (a l : ℕ) : tail (cons a l) = l := by simp [tail, cons]

@[simp] theorem head_zero : head 0 = 0 := by simp [head]

@[simp] theorem tail_zero : tail 0 = 0 := by simp [tail]

theorem cons_ne_zero (a l : ℕ) : cons a l ≠ 0 := Nat.succ_ne_zero _

theorem tail_lt {c : ℕ} (h : c ≠ 0) : tail c < c :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

theorem cons_head_tail {c : ℕ} (h : c ≠ 0) : cons (head c) (tail c) = c := by
  simp only [cons, head, tail, Oracle.pair_fst_snd]
  omega

/-- The code of a list. -/
def listCode : List ℕ → ℕ
  | [] => 0
  | a :: l => cons a (listCode l)

/-- The list coded by a number. -/
def decodeList (c : ℕ) : List ℕ :=
  if _h : c = 0 then [] else head c :: decodeList (tail c)
termination_by c
decreasing_by exact tail_lt _h

@[simp] theorem decodeList_zero : decodeList 0 = [] := by rw [decodeList]; simp

@[simp] theorem decodeList_cons (a l : ℕ) : decodeList (cons a l) = a :: decodeList l := by
  rw [decodeList]; simp [cons_ne_zero]

@[simp] theorem decodeList_listCode (l : List ℕ) : decodeList (listCode l) = l := by
  induction l with
  | nil => simp [listCode]
  | cons a l ih => simp [listCode, ih]

@[simp] theorem listCode_decodeList (c : ℕ) : listCode (decodeList c) = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases h : c = 0
    · subst h; simp [listCode]
    · rw [decodeList]
      simp only [h, ↓reduceDIte]
      rw [listCode, ih _ (tail_lt h), cons_head_tail h]

/-- The `i`-th tail of a coded list. -/
def drop (c : ℕ) : ℕ → ℕ
  | 0 => c
  | i + 1 => tail (drop c i)

/-- The `i`-th entry of a coded list, `0` beyond its end. -/
def get (c i : ℕ) : ℕ := head (drop c i)

theorem drop_succ' (c i : ℕ) : drop c (i + 1) = drop (tail c) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg tail ih

@[simp] theorem drop_zero_left (i : ℕ) : drop 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [drop, ih]

theorem drop_listCode (l : List ℕ) (i : ℕ) : drop (listCode l) i = listCode (l.drop i) := by
  induction l generalizing i with
  | nil => simp [listCode]
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => rw [drop_succ', listCode, tail_cons, ih, List.drop_succ_cons]

theorem get_listCode (l : List ℕ) (i : ℕ) : get (listCode l) i = l.getD i 0 := by
  rw [get, drop_listCode]
  cases h : l.drop i with
  | nil =>
    rw [List.drop_eq_nil_iff] at h
    simp [listCode, List.getElem?_eq_none h]
  | cons a t =>
    have : l[i]? = some a := by
      rw [← List.head?_drop, h]; rfl
    simp [listCode, List.getD, this]

theorem drop_eq_zero_iff (l : List ℕ) (i : ℕ) : drop (listCode l) i = 0 ↔ l.length ≤ i := by
  rw [drop_listCode, ← List.drop_eq_nil_iff]
  cases l.drop i <;> simp [listCode, cons_ne_zero]

/-! ## Codes of instructions and programs -/

/-- The code of an instruction. -/
def Instr.code : Instr → ℕ
  | .inc r => Nat.pair 0 r
  | .dec r l => Nat.pair 1 (Nat.pair r l)
  | .jump l => Nat.pair 2 l
  | .halt => Nat.pair 3 0
  | .query r => Nat.pair 4 r

/-- The instruction with a given code, if any. -/
def Instr.ofCode? (c : ℕ) : Option Instr :=
  match fstN c with
  | 0 => some (.inc (sndN c))
  | 1 => some (.dec (fstN (sndN c)) (sndN (sndN c)))
  | 2 => some (.jump (sndN c))
  | 3 => some .halt
  | 4 => some (.query (sndN c))
  | _ => none

@[simp] theorem Instr.ofCode?_code (i : Instr) : Instr.ofCode? i.code = some i := by
  cases i <;> simp [Instr.code, Instr.ofCode?]

theorem Instr.ofCode?_eq_none_iff (c : ℕ) : Instr.ofCode? c = none ↔ 5 ≤ fstN c := by
  unfold Instr.ofCode?
  split <;> simp_all
  omega

/-- The code of a program. -/
def Program.code (P : Program) : ℕ := listCode (P.map Instr.code)

/-- The program of a syntax with a given code, if the code is valid. -/
def ofCode? (o : Syntax) (e : ℕ) : Option Program :=
  match (decodeList e).mapM Instr.ofCode? with
  | none => none
  | some P => if Program.Allowed o P then some P else none

theorem mapM_ofCode?_map (P : Program) : (P.map Instr.code).mapM Instr.ofCode? = some P := by
  induction P with
  | nil => rfl
  | cons i P ih => simp [List.mapM_cons, ih]

/-- A program of the syntax is recovered from its code. -/
theorem ofCode?_code {o : Syntax} {P : Program} (h : Program.Allowed o P) :
    ofCode? o (Program.code P) = some P := by
  simp only [ofCode?, Program.code, decodeList_listCode, mapM_ofCode?_map]
  simp [h]

theorem ofCode?_allowed {o : Syntax} {e : ℕ} {P : Program} (h : ofCode? o e = some P) :
    Program.Allowed o P := by
  unfold ofCode? at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

/-! ## Semantics -/

/-- A configuration: the program counter and the register file. -/
structure Config where
  pc : ℕ
  regs : ℕ → ℕ

/-- One step of execution: `none` when the configuration has halted. -/
def step (Z : Set ℕ) (P : Program) (c : Config) : Option Config :=
  match P[c.pc]? with
  | none => none
  | some .halt => none
  | some (.inc r) => some ⟨c.pc + 1, Function.update c.regs r (c.regs r + 1)⟩
  | some (.dec r l) =>
    if c.regs r = 0 then some ⟨l, c.regs⟩
    else some ⟨c.pc + 1, Function.update c.regs r (c.regs r - 1)⟩
  | some (.jump l) => some ⟨l, c.regs⟩
  | some (.query r) => some ⟨c.pc + 1, Function.update c.regs r (Oracle.query Z (c.regs r))⟩

/-- A configuration has halted. -/
def Halted (Z : Set ℕ) (P : Program) (c : Config) : Prop := step Z P c = none

/-- The next configuration, or the same one if it has halted. -/
def next (Z : Set ℕ) (P : Program) (c : Config) : Config := (step Z P c).getD c

/-- The configuration after `s` steps. -/
def steps (Z : Set ℕ) (P : Program) (s : ℕ) (c : Config) : Config := (next Z P)^[s] c

/-- The initial configuration on input `n`. -/
def init (n : ℕ) : Config := ⟨0, Function.update (fun _ => 0) 0 n⟩

theorem next_of_halted {Z : Set ℕ} {P : Program} {c : Config} (h : Halted Z P c) :
    next Z P c = c := by
  simp [next, show step Z P c = none from h]

theorem steps_of_halted {Z : Set ℕ} {P : Program} {c : Config} (h : Halted Z P c) (s : ℕ) :
    steps Z P s c = c :=
  Function.iterate_fixed (next_of_halted h) s

theorem steps_add (Z : Set ℕ) (P : Program) (s t : ℕ) (c : Config) :
    steps Z P (s + t) c = steps Z P t (steps Z P s c) := by
  rw [steps, steps, steps, add_comm, Function.iterate_add_apply]

/-- A halted configuration stays halted. -/
theorem halted_steps {Z : Set ℕ} {P : Program} {c : Config} {s t : ℕ} (hst : s ≤ t)
    (h : Halted Z P (steps Z P s c)) : steps Z P t c = steps Z P s c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [steps_add, steps_of_halted h]

/-- **The Kleene predicate (3.1).** The code `e` is valid, and its program, started on `n`, has
halted after `s` steps with output `m`. -/
def T (o : Syntax) (e n s m : ℕ) : Prop :=
  ∃ P, ofCode? o e = some P ∧ Halted o.oracle P (steps o.oracle P s (init n)) ∧
    (steps o.oracle P s (init n)).regs 0 = m

/-- `T` is monotone in the number of steps. -/
theorem T.mono {o : Syntax} {e n s t m : ℕ} (h : T o e n s m) (hst : s ≤ t) : T o e n t m := by
  obtain ⟨P, hP, hh, hm⟩ := h
  exact ⟨P, hP, by rwa [halted_steps hst hh], by rwa [halted_steps hst hh]⟩

/-- `T` is functional in the output, for any two step counts. -/
theorem T.det {o : Syntax} {e n s t m m' : ℕ} (h : T o e n s m) (h' : T o e n t m') : m = m' := by
  obtain ⟨P, hP, hh, rfl⟩ := h
  obtain ⟨P', hP', hh', rfl⟩ := h'
  cases hP.symm.trans hP'
  rcases le_total s t with hst | hst
  · rw [halted_steps hst hh]
  · rw [halted_steps hst hh']

/-- The graph of `φ_e`: `φ_e(n) = m ⇔ ∃ s T(e, n, s, m)`. -/
def Eval (o : Syntax) (e n m : ℕ) : Prop := ∃ s, T o e n s m

/-- **The graph is functional.** -/
theorem Eval.det {o : Syntax} {e n m m' : ℕ} (h : Eval o e n m) (h' : Eval o e n m') : m = m' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact hs.det ht

/-- The partial function `φ_e` of the syntax `o`. -/
def phi (o : Syntax) (e n : ℕ) : Part ℕ := ⟨∃ m, Eval o e n m, fun h => h.choose⟩

theorem mem_phi {o : Syntax} {e n m : ℕ} : m ∈ phi o e n ↔ Eval o e n m :=
  ⟨fun ⟨h, k⟩ => k ▸ h.choose_spec, fun k => ⟨⟨m, k⟩, (Exists.choose_spec ⟨m, k⟩).det k⟩⟩

theorem phi_eq_some {o : Syntax} {e n m : ℕ} : phi o e n = Part.some m ↔ Eval o e n m := by
  rw [Part.eq_some_iff, mem_phi]

/-- **Invalid codes are interpreted as a permanently looping program.** -/
theorem phi_invalid {o : Syntax} {e : ℕ} (h : ofCode? o e = none) (n : ℕ) :
    phi o e n = Part.none := by
  refine Part.eq_none_iff.mpr fun m hm => ?_
  obtain ⟨s, P, hP, -⟩ := mem_phi.mp hm
  rw [h] at hP
  cases hP

/-- The semantics of a program of the syntax, as a partial function. -/
theorem eval_iff {o : Syntax} {e : ℕ} {P : Program} (hP : ofCode? o e = some P) (n m : ℕ) :
    Eval o e n m ↔ ∃ s, Halted o.oracle P (steps o.oracle P s (init n)) ∧
      (steps o.oracle P s (init n)).regs 0 = m := by
  simp only [Eval, T, hP, Option.some.injEq, exists_eq_left']

end EffectiveDomainTheory.Registers
