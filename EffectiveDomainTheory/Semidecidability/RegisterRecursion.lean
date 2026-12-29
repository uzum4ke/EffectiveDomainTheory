import EffectiveDomainTheory.Semidecidability.RegisterPrograms
import EffectiveDomainTheory.Semidecidability.PrimitiveRecursion

/-!
# Bounded simulation of register programs is primitive recursive (§41)

§41: "Configurations, one-step execution, and bounded simulation are primitive recursive. A
universal interpreter runs the coded configuration step by step. Thus there are primitive-recursive
predicates and output functions giving `φ_e(n) = m ⇐⇒ ∃s T(e, n, s, m)`." For a syntax `o`, all of
this is primitive recursive in the oracle of `o` (`Syntax.oracle`), the empty set for the plain
syntax.

* A configuration is coded by `⟨pc, r⟩` where `r` is a coded list of register contents
  (`Codes`). Writing a register (`writeR`) walks down the list and back up
  (`writeR_eq_walk`), so it is primitive recursive (`primrec_writeR`).
* `nextC Z e`, `haltedC e`: one step and the halting test on codes. They agree with the semantics
  for every valid code (`codes_next`, `halted_iff`).
* `validC o e`: validity of a code, a bounded test over the entries (`validC_eq_zero_iff`).
* `haltsC o e n s` and `outC o e n s`: **the primitive-recursive predicate and output function**
  (`primrec_haltsC`, `primrec_outC`), with `T o e n s m ↔ haltsC o e n s = 0 ∧ outC o e n s = m`
  (`T_iff`). The characteristic function of `T` is primitive recursive (`primrec_T`).
* **The universal interpreter**: `(e, n) ↦ φ_e(n)` is partial recursive in the oracle, by
  minimization of the halting test followed by the output function (`partrecIn_eval`).
-/

noncomputable section

namespace EffectiveDomainTheory.Registers

open Oracle

/-! ## Coded lists -/

theorem get_cons_zero (a l : ℕ) : get (cons a l) 0 = a := by simp [get, drop]

theorem get_succ (c i : ℕ) : get c (i + 1) = get (tail c) i := by rw [get, get, drop_succ']

theorem get_cons_succ (a l i : ℕ) : get (cons a l) (i + 1) = get l i := by
  rw [get_succ, tail_cons]

theorem drop_eq_iterate (c i : ℕ) : drop c i = tail^[i] c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [drop, ih, Function.iterate_succ_apply']

theorem le_listCode (l : List ℕ) : l.length ≤ listCode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [listCode, cons, List.length_cons]
    have := Nat.right_le_pair a (listCode l)
    omega

theorem length_decodeList_le (c : ℕ) : (decodeList c).length ≤ c := by
  simpa using le_listCode (decodeList c)

theorem fetch_listCode {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    head (drop (listCode l) j) = l[j] := by
  rw [drop_listCode, List.drop_eq_getElem_cons hj, listCode, head_cons]

/-- Writing a register: the `r`-th entry of a coded list becomes `v`. -/
def writeR : ℕ → ℕ → ℕ → ℕ
  | c, 0, v => cons v (tail c)
  | c, r + 1, v => cons (head c) (writeR (tail c) r v)

theorem get_writeR (c r v i : ℕ) : get (writeR c r v) i = if i = r then v else get c i := by
  induction r generalizing c i with
  | zero =>
    cases i with
    | zero => rw [writeR, get_cons_zero]; simp
    | succ i => rw [writeR, get_cons_succ, get_succ]; simp
  | succ r ih =>
    cases i with
    | zero => rw [writeR, get_cons_zero]; simp [get, drop]
    | succ i => rw [writeR, get_cons_succ, ih, get_succ]; simp

/-- One step down: `⟨p, s⟩ ↦ ⟨head s :: p, tail s⟩`. -/
def walk (x : ℕ) : ℕ := Nat.pair (cons (head (sndN x)) (fstN x)) (tail (sndN x))

/-- One step up: `⟨p, s⟩ ↦ ⟨tail p, head p :: s⟩`. -/
def back (x : ℕ) : ℕ := Nat.pair (tail (fstN x)) (cons (head (fstN x)) (sndN x))

/-- Replace the head of the second list. -/
def put (v x : ℕ) : ℕ := Nat.pair (fstN x) (cons v (tail (sndN x)))

theorem walk_back (v k p s : ℕ) :
    back^[k] (put v (walk^[k] (Nat.pair p s))) = Nat.pair p (writeR s k v) := by
  induction k generalizing p s with
  | zero => simp [put, writeR]
  | succ k ih =>
    have hw : walk (Nat.pair p s) = Nat.pair (cons (head s) p) (tail s) := by simp [walk]
    rw [Function.iterate_succ_apply walk, Function.iterate_succ_apply' back, hw, ih, back]
    simp [writeR]

theorem writeR_eq_walk (c r v : ℕ) :
    writeR c r v = sndN (back^[r] (put v (walk^[r] (Nat.pair 0 c)))) := by
  rw [walk_back, sndN_pair]

section Primrec

variable {Z : Set ℕ} {f g h : ℕ → ℕ}

theorem primrec_cons (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => cons (f n) (g n) := (PrimrecIn.pair hf hg).succ'

theorem primrec_head (hf : PrimrecIn Z f) : PrimrecIn Z fun n => head (f n) := hf.pred'.fst

theorem primrec_tail (hf : PrimrecIn Z f) : PrimrecIn Z fun n => tail (f n) := hf.pred'.snd

theorem primrec_drop (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => drop (f n) (g n) :=
  (PrimrecIn.iterate' (primrec_tail .id) hf hg).of_eq fun _ => (drop_eq_iterate _ _).symm

theorem primrec_get (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => get (f n) (g n) := primrec_head (primrec_drop hf hg)

theorem primrec_writeR (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) (hh : PrimrecIn Z h) :
    PrimrecIn Z fun n => writeR (f n) (g n) (h n) := by
  have hw : PrimrecIn Z walk := PrimrecIn.pair (primrec_cons (primrec_head .right) .left)
    (primrec_tail .right)
  have hb : PrimrecIn Z back := PrimrecIn.pair (primrec_tail .left)
    (primrec_cons (primrec_head .left) .right)
  have hi : PrimrecIn Z fun n => walk^[g n] (Nat.pair 0 (f n)) :=
    PrimrecIn.iterate' hw (PrimrecIn.pair (.const 0) hf) hg
  have hp : PrimrecIn Z fun n => put (h n) (walk^[g n] (Nat.pair 0 (f n))) :=
    PrimrecIn.pair hi.fst (primrec_cons hh (primrec_tail hi.snd))
  exact (PrimrecIn.iterate' hb hp hg).snd.of_eq fun n => (writeR_eq_walk _ _ _).symm

end Primrec

/-! ## Coded configurations and one step -/

/-- `x` codes the configuration `c`. -/
structure Codes (c : Config) (x : ℕ) : Prop where
  pc : fstN x = c.pc
  regs : ∀ i, get (sndN x) i = c.regs i

theorem Codes.mk' {pc r : ℕ} {R : ℕ → ℕ} (h : ∀ i, get r i = R i) :
    Codes ⟨pc, R⟩ (Nat.pair pc r) := ⟨by simp, by simpa using h⟩

theorem Codes.write {r : ℕ} {R : ℕ → ℕ} (h : ∀ i, get r i = R i) (pc' k v : ℕ) :
    Codes ⟨pc', Function.update R k v⟩ (Nat.pair pc' (writeR r k v)) :=
  Codes.mk' fun i => by rw [get_writeR, Function.update_apply, h]

/-- The code of the instruction at `pc`. -/
def fetch (e pc : ℕ) : ℕ := head (drop e pc)

/-! The fields of a coded state `y = ⟨e, x⟩` of the program `e` in configuration `x`. -/

/-- The program counter. -/
def pcOf (y : ℕ) : ℕ := fstN (sndN y)

/-- The registers. -/
def regsOf (y : ℕ) : ℕ := sndN (sndN y)

/-- The code of the current instruction. -/
def insOf (y : ℕ) : ℕ := fetch (fstN y) (pcOf y)

/-- Its tag. -/
def tagOf (y : ℕ) : ℕ := fstN (insOf y)

/-- Its arguments. -/
def argOf (y : ℕ) : ℕ := sndN (insOf y)

/-- Executing an increment. -/
def incS (y : ℕ) : ℕ :=
  Nat.pair (pcOf y + 1) (writeR (regsOf y) (argOf y) (get (regsOf y) (argOf y) + 1))

/-- Executing a zero test with decrement. -/
def decS (y : ℕ) : ℕ :=
  if get (regsOf y) (fstN (argOf y)) = 0 then Nat.pair (sndN (argOf y)) (regsOf y)
  else Nat.pair (pcOf y + 1)
    (writeR (regsOf y) (fstN (argOf y)) (get (regsOf y) (fstN (argOf y)) - 1))

/-- Executing a jump. -/
def jumpS (y : ℕ) : ℕ := Nat.pair (argOf y) (regsOf y)

/-- Executing an oracle query. -/
def queryS (Z : Set ℕ) (y : ℕ) : ℕ :=
  Nat.pair (pcOf y + 1) (writeR (regsOf y) (argOf y) (query Z (get (regsOf y) (argOf y))))

/-- One step on a coded state. A halted configuration is unchanged. -/
def stepY (Z : Set ℕ) (y : ℕ) : ℕ :=
  if drop (fstN y) (pcOf y) = 0 then sndN y
  else if tagOf y = 0 then incS y
  else if tagOf y = 1 then decS y
  else if tagOf y = 2 then jumpS y
  else if tagOf y = 4 then queryS Z y
  else sndN y

/-- One step of the program `e` on codes. -/
def nextC (Z : Set ℕ) (e x : ℕ) : ℕ := stepY Z (Nat.pair e x)

/-- The halting test on a coded state: `0` when halted. -/
def haltedY (y : ℕ) : ℕ :=
  if drop (fstN y) (pcOf y) = 0 then 0 else if tagOf y = 3 then 0 else 1

/-- The halting test of the program `e` on codes. -/
def haltedC (e x : ℕ) : ℕ := haltedY (Nat.pair e x)

/-- The mapping lemma for `mapM` into `Option`. -/
theorem mapM_getElem? {f : ℕ → Option Instr} :
    ∀ {l : List ℕ} {P : Program}, l.mapM f = some P → ∀ j : ℕ, P[j]? = l[j]?.bind f
  | [], P, h, j => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, P, h, j => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_some, Option.some.injEq] at h
        subst h
        cases j with
        | zero => simp [ha]
        | succ j => simp [mapM_getElem? hl j]

theorem mapM_length {f : ℕ → Option Instr} :
    ∀ {l : List ℕ} {P : Program}, l.mapM f = some P → P.length = l.length
  | [], P, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | a :: l, P, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_some, Option.some.injEq] at h
        subst h
        simp [mapM_length hl]

theorem ofCode?_eq_some {o : Syntax} {e : ℕ} {P : Program} :
    ofCode? o e = some P ↔ (decodeList e).mapM Instr.ofCode? = some P ∧ Program.Allowed o P := by
  unfold ofCode?
  cases (decodeList e).mapM Instr.ofCode? with
  | none => simp
  | some Q =>
    simp only [Option.some.injEq]
    by_cases hA : Program.Allowed o Q
    · rw [ite_eq_left hA]
      exact ⟨fun h => (by cases h; exact ⟨rfl, hA⟩), fun ⟨h, _⟩ => (by rw [h])⟩
    · rw [ite_eq_right hA]
      exact ⟨fun h => (by cases h), fun ⟨h, h'⟩ => absurd (h ▸ h') hA⟩

/-- The instruction at `j` of a valid code. -/
theorem fetch_spec {o : Syntax} {e : ℕ} {P : Program} (hP : ofCode? o e = some P) (j : ℕ) :
    (drop e j = 0 ↔ P[j]? = none) ∧
      (drop e j ≠ 0 → ∃ i, Instr.ofCode? (fetch e j) = some i ∧ P[j]? = some i) := by
  have hQ := (ofCode?_eq_some.mp hP).1
  have hj := mapM_getElem? hQ j
  have hlen := mapM_length hQ
  have hd : drop e j = 0 ↔ (decodeList e).length ≤ j := by
    conv_lhs => rw [← listCode_decodeList e]
    exact drop_eq_zero_iff _ _
  refine ⟨hd.trans ?_, fun hne => ?_⟩
  · rw [List.getElem?_eq_none_iff, hlen]
  rw [Ne, hd, not_le] at hne
  have hf : fetch e j = (decodeList e)[j] := by
    rw [fetch, ← fetch_listCode hne, listCode_decodeList]
  rw [List.getElem?_eq_getElem hne, Option.bind_some, ← hf] at hj
  have hjP : j < P.length := by rw [hlen]; exact hne
  refine ⟨P[j], ?_, List.getElem?_eq_getElem hjP⟩
  rw [← hj, List.getElem?_eq_getElem hjP]

/-- The structure of an instruction code. -/
theorem Instr.ofCode?_cases {c : ℕ} {i : Instr} (h : Instr.ofCode? c = some i) :
    (fstN c = 0 ∧ i = .inc (sndN c)) ∨ (fstN c = 1 ∧ i = .dec (fstN (sndN c)) (sndN (sndN c))) ∨
      (fstN c = 2 ∧ i = .jump (sndN c)) ∨ (fstN c = 3 ∧ i = .halt) ∨
        (fstN c = 4 ∧ i = .query (sndN c)) := by
  unfold Instr.ofCode? at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp_all

/-- **One step on codes agrees with the semantics.** -/
theorem codes_next {o : Syntax} {e : ℕ} {P : Program} (hP : ofCode? o e = some P) (Z : Set ℕ)
    {c : Config} {x : ℕ} (hc : Codes c x) : Codes (next Z P c) (nextC Z e x) := by
  obtain ⟨h₀, h₁⟩ := fetch_spec hP c.pc
  have hr := hc.regs
  unfold next step nextC stepY incS decS jumpS queryS tagOf argOf insOf pcOf regsOf
  simp only [fstN_pair, sndN_pair]
  rw [hc.pc]
  by_cases hd : drop e c.pc = 0
  · rw [h₀.mp hd, ite_eq_left hd]
    exact hc
  obtain ⟨i, hi, hPi⟩ := h₁ hd
  rw [hPi, ite_eq_right hd]
  rcases Instr.ofCode?_cases hi with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    simp only [t, hr, Option.getD_some, Option.getD_none, ↓reduceIte, Nat.reduceEqDiff]
  · exact Codes.write hr _ _ _
  · split
    · exact Codes.mk' hr
    · exact Codes.write hr _ _ _
  · exact Codes.mk' hr
  · exact hc
  · exact Codes.write hr _ _ _

/-- **The halting test on codes agrees with the semantics.** -/
theorem halted_iff {o : Syntax} {e : ℕ} {P : Program} (hP : ofCode? o e = some P) (Z : Set ℕ)
    {c : Config} {x : ℕ} (hc : Codes c x) : Halted Z P c ↔ haltedC e x = 0 := by
  obtain ⟨h₀, h₁⟩ := fetch_spec hP c.pc
  unfold Halted step haltedC haltedY tagOf insOf pcOf
  simp only [fstN_pair, sndN_pair]
  rw [hc.pc]
  by_cases hd : drop e c.pc = 0
  · rw [h₀.mp hd, ite_eq_left hd]
    simp
  obtain ⟨i, hi, hPi⟩ := h₁ hd
  rw [hPi, ite_eq_right hd]
  rcases Instr.ofCode?_cases hi with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    simp only [t, ↓reduceIte, Nat.reduceEqDiff] <;> (try split) <;> simp

/-! ## Bounded simulation -/

/-- The coded configuration after `s` steps. -/
def stepsC (Z : Set ℕ) (e s x : ℕ) : ℕ := (nextC Z e)^[s] x

/-- The coded initial configuration. -/
def initC (n : ℕ) : ℕ := Nat.pair 0 (cons n 0)

theorem codes_init (n : ℕ) : Codes (init n) (initC n) :=
  Codes.mk' fun i => by
    cases i with
    | zero => rw [get_cons_zero]; simp
    | succ i => rw [get_cons_succ]; simp [get]

theorem codes_steps {o : Syntax} {e : ℕ} {P : Program} (hP : ofCode? o e = some P) (Z : Set ℕ)
    {c : Config} {x : ℕ} (hc : Codes c x) (s : ℕ) :
    Codes (steps Z P s c) (stepsC Z e s x) := by
  induction s with
  | zero => exact hc
  | succ s ih =>
    rw [steps, stepsC, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact codes_next hP Z ih

/-- The bound on instruction tags of a syntax. -/
def tagBound : Syntax → ℕ
  | none => 4
  | some _ => 5

theorem allowed_iff_tag (o : Syntax) (a : ℕ) :
    (∃ i, Instr.ofCode? a = some i ∧ i.Allowed o) ↔ fstN a < tagBound o := by
  constructor
  · rintro ⟨i, hi, ha⟩
    rcases Instr.ofCode?_cases hi with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      cases o <;> simp_all [tagBound, Instr.Allowed]
  · intro h
    unfold Instr.ofCode?
    split <;> cases o <;> simp_all [tagBound, Instr.Allowed] <;> omega

theorem mapM_some_iff {f : ℕ → Option Instr} {A : Instr → Prop} :
    ∀ l : List ℕ, (∃ P : Program, l.mapM f = some P ∧ ∀ i ∈ P, A i) ↔
      ∀ a ∈ l, ∃ i, f a = some i ∧ A i
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, List.mem_cons,
      forall_eq_or_imp]
    rw [← mapM_some_iff l]
    constructor
    · rintro ⟨P, hP, hA⟩
      cases ha : f a with
      | none => simp [ha] at hP
      | some b =>
        cases hl : l.mapM f with
        | none => simp [ha, hl] at hP
        | some bs =>
          simp only [ha, hl, Option.bind_some, Option.some.injEq] at hP
          subst hP
          exact ⟨⟨b, rfl, hA b (by simp)⟩, bs, rfl, fun i hi => hA i (by simp [hi])⟩
    · rintro ⟨⟨b, hb, hAb⟩, bs, hbs, hA⟩
      refine ⟨b :: bs, by simp [hb, hbs], ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hAb, hA⟩

/-- A code is valid exactly when every entry is the code of an instruction of the syntax. -/
theorem valid_iff (o : Syntax) (e : ℕ) :
    (∃ P, ofCode? o e = some P) ↔ ∀ a ∈ decodeList e, fstN a < tagBound o := by
  simp only [ofCode?_eq_some]
  exact (mapM_some_iff (A := Instr.Allowed o) (decodeList e)).trans
    (forall₂_congr fun a _ => allowed_iff_tag o a)

/-- The validity test on codes: `0` for a valid code. -/
def validC (o : Syntax) (e : ℕ) : ℕ :=
  if ∀ j < e, (if drop e j = 0 then 0 else if fstN (fetch e j) < tagBound o then 0 else 1) = 0
  then 0 else 1

theorem validC_eq_zero_iff (o : Syntax) (e : ℕ) :
    validC o e = 0 ↔ ∃ P, ofCode? o e = some P := by
  rw [valid_iff, validC]
  conv_lhs => rw [← listCode_decodeList e]
  have hlen := length_decodeList_le e
  generalize decodeList e = l at hlen
  have : ∀ j, (if drop (listCode l) j = 0 then 0 else
      if fstN (fetch (listCode l) j) < tagBound o then 0 else 1) = 0 ↔
        ∀ hj : j < l.length, fstN l[j] < tagBound o := fun j => by
    by_cases hj : j < l.length
    · have hne : drop (listCode l) j ≠ 0 := by rw [Ne, drop_eq_zero_iff]; omega
      rw [ite_eq_right hne, fetch, fetch_listCode hj]
      by_cases h : fstN l[j] < tagBound o <;> simp [h, hj]
    · have he : drop (listCode l) j = 0 := (drop_eq_zero_iff l j).mpr (by omega)
      simp [he, hj]
  simp only [this]
  have hl := le_listCode l
  constructor
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    split_ifs at h with h'
    · exact h' j (lt_of_lt_of_le hj hl) hj
  · intro h
    rw [ite_eq_left]
    intro j _ hj
    exact h _ (List.getElem_mem hj)

/-- **The halting predicate**: `0` when the code is valid and its program has halted on `n` after
`s` steps. -/
def haltsC (o : Syntax) (e n s : ℕ) : ℕ :=
  if validC o e = 0 then haltedC e (stepsC o.oracle e s (initC n)) else 1

/-- **The output function**: register `0` after `s` steps. -/
def outC (o : Syntax) (e n s : ℕ) : ℕ := get (sndN (stepsC o.oracle e s (initC n))) 0

/-- **The display (3.1)**, with primitive-recursive halting predicate and output function. -/
theorem T_iff (o : Syntax) (e n s m : ℕ) : T o e n s m ↔ haltsC o e n s = 0 ∧ outC o e n s = m := by
  constructor
  · rintro ⟨P, hP, hh, rfl⟩
    have hc := codes_steps hP o.oracle (codes_init n) s
    rw [haltsC, ite_eq_left ((validC_eq_zero_iff o e).mpr ⟨P, hP⟩), ← halted_iff hP o.oracle hc]
    exact ⟨hh, hc.regs 0⟩
  · intro ⟨h, hm⟩
    rw [haltsC] at h
    split at h
    · rename_i hv
      obtain ⟨P, hP⟩ := (validC_eq_zero_iff o e).mp hv
      have hc := codes_steps hP o.oracle (codes_init n) s
      exact ⟨P, hP, (halted_iff hP o.oracle hc).mpr h, by rw [← hc.regs 0]; exact hm⟩
    · cases h

section Primrec

variable {Z : Set ℕ} {f g h : ℕ → ℕ}

theorem primrec_fetch (hf : PrimrecIn Z f) (hg : PrimrecIn Z g) :
    PrimrecIn Z fun n => fetch (f n) (g n) := primrec_head (primrec_drop hf hg)

section Fields

variable {Z : Set ℕ}

theorem primrec_pcOf : PrimrecIn Z pcOf := PrimrecIn.right.fst

theorem primrec_regsOf : PrimrecIn Z regsOf := PrimrecIn.right.snd

theorem primrec_insOf : PrimrecIn Z insOf := primrec_fetch .left primrec_pcOf

theorem primrec_tagOf : PrimrecIn Z tagOf := primrec_insOf.fst

theorem primrec_argOf : PrimrecIn Z argOf := primrec_insOf.snd

theorem primrec_incS : PrimrecIn Z incS :=
  PrimrecIn.pair primrec_pcOf.succ'
    (primrec_writeR primrec_regsOf primrec_argOf (primrec_get primrec_regsOf primrec_argOf).succ')

theorem primrec_decS : PrimrecIn Z decS :=
  PrimrecIn.ite_eq (primrec_get primrec_regsOf primrec_argOf.fst) (.const 0)
    (PrimrecIn.pair primrec_argOf.snd primrec_regsOf)
    (PrimrecIn.pair primrec_pcOf.succ' (primrec_writeR primrec_regsOf primrec_argOf.fst
      (primrec_get primrec_regsOf primrec_argOf.fst).pred'))

theorem primrec_jumpS : PrimrecIn Z jumpS := PrimrecIn.pair primrec_argOf primrec_regsOf

theorem primrec_queryS : PrimrecIn Z (queryS Z) :=
  PrimrecIn.pair primrec_pcOf.succ'
    (primrec_writeR primrec_regsOf primrec_argOf (primrec_get primrec_regsOf primrec_argOf).query')

theorem primrec_stepY : PrimrecIn Z (stepY Z) :=
  PrimrecIn.ite_eq (primrec_drop .left primrec_pcOf) (.const 0) .right <|
    PrimrecIn.ite_eq primrec_tagOf (.const 0) primrec_incS <|
      PrimrecIn.ite_eq primrec_tagOf (.const 1) primrec_decS <|
        PrimrecIn.ite_eq primrec_tagOf (.const 2) primrec_jumpS <|
          PrimrecIn.ite_eq primrec_tagOf (.const 4) primrec_queryS .right

theorem primrec_haltedY : PrimrecIn Z haltedY :=
  PrimrecIn.ite_eq (primrec_drop .left primrec_pcOf) (.const 0) (.const 0)
    (PrimrecIn.ite_eq primrec_tagOf (.const 3) (.const 0) (.const 1))

end Fields

/-- **One-step execution is primitive recursive.** The argument is `⟨e, x⟩`. -/
theorem primrec_nextC : PrimrecIn Z fun y => nextC Z (fstN y) (sndN y) :=
  primrec_stepY.of_eq fun y => by simp [nextC]

theorem primrec_haltedC : PrimrecIn Z fun y => haltedC (fstN y) (sndN y) :=
  primrec_haltedY.of_eq fun y => by simp [haltedC]

/-- **Bounded simulation is primitive recursive.** The argument is `⟨e, ⟨s, x⟩⟩`. -/
theorem primrec_stepsC :
    PrimrecIn Z fun y => stepsC Z (fstN y) (fstN (sndN y)) (sndN (sndN y)) :=
  (PrimrecIn.iterate (PrimrecIn.right.snd) (primrec_nextC.comp
    (PrimrecIn.pair PrimrecIn.left.fst .right)) PrimrecIn.right.fst).of_eq fun y => by
      simp only [stepsC, fstN_pair, sndN_pair]

theorem primrec_validC (o : Syntax) : PrimrecIn Z (validC o) := by
  unfold validC
  refine PrimrecIn.ball (t := fun m => if drop (fstN m) (sndN m) = 0 then 0 else
    if fstN (fetch (fstN m) (sndN m)) < tagBound o then 0 else 1) ?_ .id |>.of_eq fun n => by simp
  exact PrimrecIn.ite_eq (primrec_drop .left .right) (.const 0) (.const 0)
    (PrimrecIn.ite_lt (primrec_fetch .left .right).fst (.const _) (.const 0) (.const 1))

theorem primrec_initC (hf : PrimrecIn Z f) : PrimrecIn Z fun n => initC (f n) :=
  PrimrecIn.pair (.const 0) (primrec_cons hf (.const 0))

/-- The simulation at `⟨e, ⟨n, s⟩⟩`. -/
theorem primrec_run (o : Syntax) : PrimrecIn o.oracle fun y =>
    stepsC o.oracle (fstN y) (sndN (sndN y)) (initC (fstN (sndN y))) :=
  (primrec_stepsC.comp (PrimrecIn.pair .left (PrimrecIn.pair PrimrecIn.right.snd
    (primrec_initC PrimrecIn.right.fst)))).of_eq fun y => by simp

/-- **The halting predicate is primitive recursive.** The argument is `⟨e, ⟨n, s⟩⟩`. -/
theorem primrec_haltsC (o : Syntax) :
    PrimrecIn o.oracle fun y => haltsC o (fstN y) (fstN (sndN y)) (sndN (sndN y)) :=
  (PrimrecIn.ite_eq ((primrec_validC o).comp .left) (.const 0)
    (primrec_haltedC.comp (PrimrecIn.pair .left (primrec_run o))) (.const 1)).of_eq fun y => by
      simp [haltsC]

/-- **The output function is primitive recursive.** The argument is `⟨e, ⟨n, s⟩⟩`. -/
theorem primrec_outC (o : Syntax) :
    PrimrecIn o.oracle fun y => outC o (fstN y) (fstN (sndN y)) (sndN (sndN y)) :=
  primrec_get (primrec_run o).snd (.const 0)

open Classical in
/-- **The characteristic function of `T` is primitive recursive.** The argument is
`⟨e, ⟨n, ⟨s, m⟩⟩⟩`, and the value is `0` for true. -/
theorem primrec_T (o : Syntax) : PrimrecIn o.oracle fun y =>
    if T o (fstN y) (fstN (sndN y)) (fstN (sndN (sndN y))) (sndN (sndN (sndN y))) then 0
    else 1 := by
  have hy : PrimrecIn o.oracle fun y => Nat.pair (fstN y) (Nat.pair (fstN (sndN y))
      (fstN (sndN (sndN y)))) :=
    PrimrecIn.pair .left (PrimrecIn.pair PrimrecIn.right.fst PrimrecIn.right.snd.fst)
  refine (PrimrecIn.ite_eq (PrimrecIn.add ((primrec_haltsC o).comp hy)
    (PrimrecIn.eq ((primrec_outC o).comp hy) PrimrecIn.right.snd.snd)) (.const 0) (.const 0)
      (.const 1)).of_eq fun y => ?_
  simp only [fstN_pair, sndN_pair, T_iff]
  by_cases h₁ : haltsC o (fstN y) (fstN (sndN y)) (fstN (sndN (sndN y))) = 0 <;>
    by_cases h₂ : outC o (fstN y) (fstN (sndN y)) (fstN (sndN (sndN y))) = sndN (sndN (sndN y)) <;>
      simp [h₁, h₂]

end Primrec

/-! ## The universal interpreter -/

/-- **The universal function is partial recursive in the oracle**: the graph of
`⟨e, n⟩ ↦ φ_e(n)`. It minimizes the halting predicate and applies the output function. -/
theorem partrecIn_eval (o : Syntax) :
    PartrecIn o.oracle fun x m => Eval o (fstN x) (sndN x) m := by
  -- `H(⟨⟨e, n⟩, s⟩)`: the halting test.
  have hH : TotalIn o.oracle fun y => haltsC o (fstN (fstN y)) (sndN (fstN y)) (sndN y) :=
    ((primrec_haltsC o).comp (PrimrecIn.pair PrimrecIn.left.fst
      (PrimrecIn.pair PrimrecIn.left.snd .right))).totalIn.congr fun y m => by simp
  -- `O(⟨⟨e, n⟩, s⟩)`: the output.
  have hO : TotalIn o.oracle fun y => outC o (fstN (fstN y)) (sndN (fstN y)) (sndN y) :=
    ((primrec_outC o).comp (PrimrecIn.pair PrimrecIn.left.fst
      (PrimrecIn.pair PrimrecIn.left.snd .right))).totalIn.congr fun y m => by simp
  have hS := PartrecIn.pair TotalIn.id (PartrecIn.rfind hH)
  refine (PartrecIn.comp hO hS).congr fun x m => ?_
  simp only [fstN_pair, sndN_pair]
  constructor
  · rintro ⟨_, ⟨_, s, rfl, ⟨hs, -⟩, rfl⟩, rfl⟩
    simp only [fstN_pair, sndN_pair] at hs ⊢
    exact ⟨s, (T_iff o _ _ s _).mpr ⟨hs.symm, rfl⟩⟩
  · rintro ⟨s, hs⟩
    classical
    have hex : ∃ s, haltsC o (fstN x) (sndN x) s = 0 := ⟨s, ((T_iff o _ _ _ _).mp hs).1⟩
    let s₀ := Nat.find hex
    have h₀ : haltsC o (fstN x) (sndN x) s₀ = 0 := Nat.find_spec hex
    refine ⟨_, ⟨x, s₀, rfl, ⟨?_, fun j hj => ?_⟩, rfl⟩, ?_⟩
    · exact h₀.symm
    · have := Nat.find_min hex hj
      refine ⟨haltsC o (fstN x) (sndN x) j - 1, ?_⟩
      omega
    · simp only [fstN_pair, sndN_pair]
      exact hs.det ((T_iff o _ _ s₀ _).mpr ⟨h₀, rfl⟩)

end EffectiveDomainTheory.Registers
