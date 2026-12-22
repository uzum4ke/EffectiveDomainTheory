import EffectiveTopos.Computability.Relative
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.IntervalCases

/-!
# The oracle Kleene algebra `K₁^Z` (§C.1)

This file is an extension: the standalone manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

Fix an external oracle `Z ⊆ ℕ`. §C.1 takes "the first Kleene pca with oracle application
`e · n ≃ φ_e^Z(n)`". This file constructs it. A program is a number `e = ⟨t, a⟩`, where the tag
`t` selects an instruction and `a` holds its arguments: constants, the identity, the successor,
the projections, **the oracle query**, pairing, composition, case distinction and iteration until
a return. `Oracle.Eval Z e n m` is its big-step evaluation, `φ_e^Z(n) = m`.

* Evaluation is single valued (`Oracle.Eval.det`).
* **The universal program** (`Oracle.exists_universal`): one program interprets every program. It
  iterates one step (`Oracle.step`) of a stack machine on coded states. One-step simulation is
  computable from the oracle query (`Oracle.Closed.step`), and the machine halts with `m` exactly
  when `φ_e^Z(n) = m` (`Oracle.eval_iff_halts`). The same program works for every oracle.
* **The represented partial functions are exactly the partial `Z`-recursive ones**
  (`Oracle.partrecIn_iff`): the least class containing zero, successor, the projections and the
  characteristic function of `Z`, closed under pairing, composition, primitive recursion and
  minimization (`Oracle.PartrecIn`).
* `Oracle.algebra Z` is the PCA `K₁^Z`; application is `φ^Z` (`Oracle.mem_app`).

No computability library is used: the class, the numbering and the universal machine are defined
here.
-/

noncomputable section

namespace EffectiveDomainTheory.Oracle

open EffectiveTopos.Computability

/-- First component of a coded pair. -/
abbrev fstN (n : ℕ) : ℕ := n.unpair.1

/-- Second component of a coded pair. -/
abbrev sndN (n : ℕ) : ℕ := n.unpair.2

@[simp] theorem fstN_pair (a b : ℕ) : fstN (Nat.pair a b) = a := by simp [fstN]

@[simp] theorem sndN_pair (a b : ℕ) : sndN (Nat.pair a b) = b := by simp [sndN]

@[simp] theorem fstN_zero : fstN 0 = 0 := by simp [fstN]

@[simp] theorem sndN_zero : sndN 0 = 0 := by simp [sndN]

@[simp] theorem pair_fst_snd (n : ℕ) : Nat.pair (fstN n) (sndN n) = n := Nat.pair_unpair n

open Classical in
/-- The characteristic function of the oracle. -/
def query (Z : Set ℕ) (n : ℕ) : ℕ := if n ∈ Z then 1 else 0

/-- **Oracle evaluation** `φ_e^Z(n) = m`. The tag `fstN e` selects the instruction. -/
inductive Eval (Z : Set ℕ) : ℕ → ℕ → ℕ → Prop
  | const {e n} : fstN e = 0 → Eval Z e n (sndN e)
  | id {e n} : fstN e = 1 → Eval Z e n n
  | succ {e n} : fstN e = 2 → Eval Z e n (n + 1)
  | left {e n} : fstN e = 3 → Eval Z e n (fstN n)
  | right {e n} : fstN e = 4 → Eval Z e n (sndN n)
  | oracle {e n} : fstN e = 5 → Eval Z e n (query Z n)
  | pair {e n a b} : fstN e = 6 → Eval Z (fstN (sndN e)) n a → Eval Z (sndN (sndN e)) n b →
      Eval Z e n (Nat.pair a b)
  | comp {e n a b} : fstN e = 7 → Eval Z (sndN (sndN e)) n a → Eval Z (fstN (sndN e)) a b →
      Eval Z e n b
  | caseZero {e n b} : fstN e = 8 → fstN n = 0 → Eval Z (fstN (sndN e)) (sndN n) b → Eval Z e n b
  | caseSucc {e n b} : fstN e = 8 → fstN n ≠ 0 →
      Eval Z (sndN (sndN e)) (Nat.pair (fstN n - 1) (sndN n)) b → Eval Z e n b
  | done {e n v} : 9 ≤ fstN e → Eval Z (sndN e) n v → fstN v = 0 → Eval Z e n (sndN v)
  | again {e n v b} : 9 ≤ fstN e → Eval Z (sndN e) n v → fstN v ≠ 0 → Eval Z e (sndN v) b →
      Eval Z e n b

/-! ### The instructions -/

def cConst (a : ℕ) : ℕ := Nat.pair 0 a
def cId : ℕ := Nat.pair 1 0
def cSucc : ℕ := Nat.pair 2 0
def cLeft : ℕ := Nat.pair 3 0
def cRight : ℕ := Nat.pair 4 0
def cOracle : ℕ := Nat.pair 5 0
def cPair (f g : ℕ) : ℕ := Nat.pair 6 (Nat.pair f g)
def cComp (f g : ℕ) : ℕ := Nat.pair 7 (Nat.pair f g)
def cCase (f g : ℕ) : ℕ := Nat.pair 8 (Nat.pair f g)
def cLoop (f : ℕ) : ℕ := Nat.pair 9 f

variable {Z : Set ℕ}

/-- **Evaluation is single valued.** -/
theorem Eval.det {e n a b : ℕ} (h : Eval Z e n a) (h' : Eval Z e n b) : a = b := by
  induction h generalizing b with
  | const t => cases h' <;> first | rfl | omega
  | id t => cases h' <;> first | rfl | omega
  | succ t => cases h' <;> first | rfl | omega
  | left t => cases h' <;> first | rfl | omega
  | right t => cases h' <;> first | rfl | omega
  | oracle t => cases h' <;> first | rfl | omega
  | pair t _ _ ih₁ ih₂ =>
    cases h' <;> first | omega | (rename_i _ h₁ h₂; rw [ih₁ h₁, ih₂ h₂])
  | comp t _ _ ih₁ ih₂ =>
    cases h' <;> first | omega | (rename_i _ h₁ h₂; cases ih₁ h₁; exact ih₂ h₂)
  | caseZero t z _ ih =>
    cases h' <;> first | omega | (rename_i _ _ h₁; exact ih h₁)
  | caseSucc t z _ ih =>
    cases h' <;> first | omega | (rename_i _ _ h₁; exact ih h₁)
  | done t _ z ih =>
    cases h' with
    | done _ h₁ _ => rw [ih h₁]
    | again _ h₁ z' _ => exact absurd (ih h₁ ▸ z) z'
    | _ => omega
  | again t _ z _ ih₁ ih₂ =>
    cases h' with
    | done _ h₁ z' => exact absurd (ih₁ h₁ ▸ z') z
    | again _ h₁ _ h₂ => cases ih₁ h₁; exact ih₂ h₂
    | _ => omega

theorem eval_const (a n m : ℕ) : Eval Z (cConst a) n m ↔ m = a :=
  have h : Eval Z (cConst a) n a := by
    simpa [cConst] using Eval.const (Z := Z) (e := cConst a) (n := n) (by simp [cConst])
  ⟨fun k => k.det h, fun k => k ▸ h⟩

theorem eval_id (n m : ℕ) : Eval Z cId n m ↔ m = n :=
  have h : Eval Z cId n n := Eval.id (by simp [cId])
  ⟨fun k => k.det h, fun k => k ▸ h⟩

theorem eval_succ (n m : ℕ) : Eval Z cSucc n m ↔ m = n + 1 :=
  have h : Eval Z cSucc n (n + 1) := Eval.succ (by simp [cSucc])
  ⟨fun k => k.det h, fun k => k ▸ h⟩

theorem eval_left (n m : ℕ) : Eval Z cLeft n m ↔ m = fstN n :=
  have h : Eval Z cLeft n (fstN n) := Eval.left (by simp [cLeft])
  ⟨fun k => k.det h, fun k => k ▸ h⟩

theorem eval_right (n m : ℕ) : Eval Z cRight n m ↔ m = sndN n :=
  have h : Eval Z cRight n (sndN n) := Eval.right (by simp [cRight])
  ⟨fun k => k.det h, fun k => k ▸ h⟩

theorem eval_oracle (n m : ℕ) : Eval Z cOracle n m ↔ m = query Z n :=
  have h : Eval Z cOracle n (query Z n) := Eval.oracle (by simp [cOracle])
  ⟨fun k => k.det h, fun k => k ▸ h⟩

theorem eval_pair (f g n m : ℕ) : Eval Z (cPair f g) n m ↔
    ∃ a b, Eval Z f n a ∧ Eval Z g n b ∧ m = Nat.pair a b := by
  have t : fstN (cPair f g) = 6 := by simp [cPair]
  constructor
  · intro h
    cases h with
    | pair _ h₁ h₂ => exact ⟨_, _, by simpa [cPair] using h₁, by simpa [cPair] using h₂, rfl⟩
    | _ => omega
  · rintro ⟨a, b, h₁, h₂, rfl⟩
    exact .pair t (by simpa [cPair] using h₁) (by simpa [cPair] using h₂)

theorem eval_comp (f g n m : ℕ) : Eval Z (cComp f g) n m ↔
    ∃ a, Eval Z g n a ∧ Eval Z f a m := by
  have t : fstN (cComp f g) = 7 := by simp [cComp]
  constructor
  · intro h
    cases h with
    | comp _ h₁ h₂ => exact ⟨_, by simpa [cComp] using h₁, by simpa [cComp] using h₂⟩
    | _ => omega
  · rintro ⟨a, h₁, h₂⟩
    exact .comp t (by simpa [cComp] using h₁) (by simpa [cComp] using h₂)

theorem eval_case (f g n m : ℕ) : Eval Z (cCase f g) n m ↔
    if fstN n = 0 then Eval Z f (sndN n) m else Eval Z g (Nat.pair (fstN n - 1) (sndN n)) m := by
  have t : fstN (cCase f g) = 8 := by simp [cCase]
  constructor
  · intro h
    cases h with
    | caseZero _ z h₁ => rw [ite_eq_left z]; simpa [cCase] using h₁
    | caseSucc _ z h₁ => rw [ite_eq_right z]; simpa [cCase] using h₁
    | _ => omega
  · intro h
    by_cases z : fstN n = 0
    · rw [ite_eq_left z] at h; exact .caseZero t z (by simpa [cCase] using h)
    · rw [ite_eq_right z] at h; exact .caseSucc t z (by simpa [cCase] using h)

theorem eval_loop (f n m : ℕ) : Eval Z (cLoop f) n m ↔
    ∃ v, Eval Z f n v ∧ if fstN v = 0 then m = sndN v else Eval Z (cLoop f) (sndN v) m := by
  have t : 9 ≤ fstN (cLoop f) := by simp [cLoop]
  constructor
  · intro h
    cases h with
    | done _ h₁ z => exact ⟨_, by simpa [cLoop] using h₁, by rw [ite_eq_left z]⟩
    | again _ h₁ z h₂ => exact ⟨_, by simpa [cLoop] using h₁, by rwa [ite_eq_right z]⟩
    | _ => omega
  · rintro ⟨v, h₁, h₂⟩
    have h₁' : Eval Z (sndN (cLoop f)) n v := by simpa [cLoop] using h₁
    by_cases z : fstN v = 0
    · rw [ite_eq_left z] at h₂; exact h₂ ▸ .done t h₁' z
    · rw [ite_eq_right z] at h₂; exact .again t h₁' z h₂

/-- The conditional `if t(n) = 0 then f(n) else g(n)`. -/
def cCond (t f g : ℕ) : ℕ := cComp (cCase f (cComp g cRight)) (cPair t cId)

theorem eval_cond (t f g n m : ℕ) : Eval Z (cCond t f g) n m ↔
    ∃ a, Eval Z t n a ∧ if a = 0 then Eval Z f n m else Eval Z g n m := by
  simp only [cCond, eval_comp, eval_pair, eval_id, eval_case, eval_right]
  constructor
  · rintro ⟨_, ⟨a, b, ha, rfl, rfl⟩, h⟩
    exact ⟨a, ha, by simpa using h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, n, ha, rfl, rfl⟩, by simpa using h⟩

/-! ### Classes of total functions closed under the machine operations -/

/-- The closure properties used to program one step of the interpreter, for functions which may
query the oracle. -/
structure Closed (P : (Set ℕ → ℕ → ℕ) → Prop) : Prop where
  const a : P fun _ _ => a
  id : P fun _ n => n
  succ {f} : P f → P fun Z n => f Z n + 1
  pred {f} : P f → P fun Z n => f Z n - 1
  fst {f} : P f → P fun Z n => fstN (f Z n)
  snd {f} : P f → P fun Z n => sndN (f Z n)
  query {f} : P f → P fun Z n => query Z (f Z n)
  pair {f g} : P f → P g → P fun Z n => Nat.pair (f Z n) (g Z n)
  cond {t f g} : P t → P f → P g → P fun Z n => if t Z n = 0 then f Z n else g Z n

/-- A state evaluating the program `e` at `n` with stack `k`. -/
def evS (e n k : ℕ) : ℕ := Nat.pair 0 (Nat.pair e (Nat.pair n k))

/-- A state returning `v` to the stack `k`. -/
def reS (v k : ℕ) : ℕ := Nat.pair 1 (Nat.pair v k)

/-- A stack frame with tag `t` and contents `x` above `k`. The empty stack is `0`. -/
def frame (t x k : ℕ) : ℕ := Nat.pair t (Nat.pair x k)

/-- The next state, tagged by `1`. A halting state is tagged by `0`. -/
abbrev go (s : ℕ) : ℕ := Nat.pair 1 s

/-- One evaluation step of the program `e` at `n` with stack `k`. -/
def stepEval (Z : Set ℕ) (e n k : ℕ) : ℕ :=
  if fstN e = 0 then go (reS (sndN e) k)
  else if fstN e - 1 = 0 then go (reS n k)
  else if fstN e - 1 - 1 = 0 then go (reS (n + 1) k)
  else if fstN e - 1 - 1 - 1 = 0 then go (reS (fstN n) k)
  else if fstN e - 1 - 1 - 1 - 1 = 0 then go (reS (sndN n) k)
  else if fstN e - 1 - 1 - 1 - 1 - 1 = 0 then go (reS (query Z n) k)
  else if fstN e - 1 - 1 - 1 - 1 - 1 - 1 = 0 then
    go (evS (fstN (sndN e)) n (frame 1 (Nat.pair (sndN (sndN e)) n) k))
  else if fstN e - 1 - 1 - 1 - 1 - 1 - 1 - 1 = 0 then
    go (evS (sndN (sndN e)) n (frame 3 (fstN (sndN e)) k))
  else if fstN e - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 = 0 then
    if fstN n = 0 then go (evS (fstN (sndN e)) (sndN n) k)
    else go (evS (sndN (sndN e)) (Nat.pair (fstN n - 1) (sndN n)) k)
  else go (evS (sndN e) n (frame 4 e k))

/-- One return step of the value `v` to the stack `k`. -/
def stepRet (v k : ℕ) : ℕ :=
  if fstN k = 0 then Nat.pair 0 v
  else if fstN k - 1 = 0 then
    go (evS (fstN (fstN (sndN k))) (sndN (fstN (sndN k))) (frame 2 v (sndN (sndN k))))
  else if fstN k - 1 - 1 = 0 then go (reS (Nat.pair (fstN (sndN k)) v) (sndN (sndN k)))
  else if fstN k - 1 - 1 - 1 = 0 then go (evS (fstN (sndN k)) v (sndN (sndN k)))
  else if fstN v = 0 then go (reS (sndN v) (sndN (sndN k)))
  else go (evS (fstN (sndN k)) (sndN v) (sndN (sndN k)))

/-- **One step of the interpreter** on coded states. -/
def step (Z : Set ℕ) (s : ℕ) : ℕ :=
  if fstN s = 0 then stepEval Z (fstN (sndN s)) (fstN (sndN (sndN s))) (sndN (sndN (sndN s)))
  else stepRet (fstN (sndN s)) (sndN (sndN s))

theorem step_evS (e n k : ℕ) : step Z (evS e n k) = stepEval Z e n k := by
  simp [step, evS]

theorem step_reS (v k : ℕ) : step Z (reS v k) = stepRet v k := by
  simp [step, reS]

/-- **One-step simulation is computable from the oracle query.** -/
theorem Closed.step {P : (Set ℕ → ℕ → ℕ) → Prop} (h : Closed P) : P step := by
  have s := h.id
  have go' : ∀ {f : Set ℕ → ℕ → ℕ}, P f → P fun Z x => go (f Z x) := fun hf => h.pair (h.const 1) hf
  have ev' : ∀ {a b c : Set ℕ → ℕ → ℕ}, P a → P b → P c →
      P fun Z x => go (evS (a Z x) (b Z x) (c Z x)) :=
    fun ha hb hc => go' (h.pair (h.const 0) (h.pair ha (h.pair hb hc)))
  have re' : ∀ {a b : Set ℕ → ℕ → ℕ}, P a → P b → P fun Z x => go (reS (a Z x) (b Z x)) :=
    fun ha hb => go' (h.pair (h.const 1) (h.pair ha hb))
  have fr' : ∀ (t : ℕ) {a b : Set ℕ → ℕ → ℕ}, P a → P b →
      P fun Z x => frame t (a Z x) (b Z x) :=
    fun t _ _ ha hb => h.pair (h.const t) (h.pair ha hb)
  have e := h.fst (h.snd s)
  have n := h.fst (h.snd (h.snd s))
  have k := h.snd (h.snd (h.snd s))
  have k' := h.snd (h.snd s)
  have t := h.fst e
  have a := h.snd e
  have r := h.snd (h.snd k')
  have x := h.fst (h.snd k')
  have u := h.fst k'
  refine h.cond (h.fst s) ?_ ?_
  · exact h.cond t (re' a k) <| h.cond (h.pred t) (re' n k) <|
      h.cond (h.pred (h.pred t)) (re' (h.succ n) k) <|
      h.cond (h.pred (h.pred (h.pred t))) (re' (h.fst n) k) <|
      h.cond (h.pred (h.pred (h.pred (h.pred t)))) (re' (h.snd n) k) <|
      h.cond (h.pred (h.pred (h.pred (h.pred (h.pred t))))) (re' (h.query n) k) <|
      h.cond (h.pred (h.pred (h.pred (h.pred (h.pred (h.pred t))))))
        (ev' (h.fst a) n (fr' 1 (h.pair (h.snd a) n) k)) <|
      h.cond (h.pred (h.pred (h.pred (h.pred (h.pred (h.pred (h.pred t)))))))
        (ev' (h.snd a) n (fr' 3 (h.fst a) k)) <|
      h.cond (h.pred (h.pred (h.pred (h.pred (h.pred (h.pred (h.pred (h.pred t))))))))
        (h.cond (h.fst n) (ev' (h.fst a) (h.snd n) k) 
          (ev' (h.snd a) (h.pair (h.pred (h.fst n)) (h.snd n)) k))
        (ev' a n (fr' 4 e k))
  · exact h.cond u (h.pair (h.const 0) e) <|
      h.cond (h.pred u) (ev' (h.fst x) (h.snd x) (fr' 2 e r)) <|
      h.cond (h.pred (h.pred u)) (re' (h.pair x e) r) <|
      h.cond (h.pred (h.pred (h.pred u))) (ev' x e r) <|
      h.cond (h.fst e) (re' (h.snd e) r) (ev' x (h.snd e) r)

/-! ### Correctness of the machine -/

/-- The machine started at `s` halts with `v` after `j` further steps. A step with tag `0` halts. -/
def HaltsIn (Z : Set ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, s, v => fstN (step Z s) = 0 ∧ v = sndN (step Z s)
  | j + 1, s, v => fstN (step Z s) ≠ 0 ∧ HaltsIn Z j (sndN (step Z s)) v

theorem HaltsIn.next {s s' v j : ℕ} (h : step Z s = go s') (k : HaltsIn Z j s v) :
    ∃ i, j = i + 1 ∧ HaltsIn Z i s' v := by
  cases j with
  | zero =>
    obtain ⟨z, _⟩ := k
    rw [h] at z
    simp at z
  | succ i =>
    obtain ⟨_, hk⟩ := k
    rw [h, sndN_pair] at hk
    exact ⟨i, rfl, hk⟩

/-- The machine started at `s` halts with `v`. -/
def Halts (Z : Set ℕ) (s v : ℕ) : Prop := ∃ j, HaltsIn Z j s v

theorem Halts.back {s s' v : ℕ} (h : step Z s = go s') (k : Halts Z s' v) : Halts Z s v :=
  k.elim fun j hj => ⟨j + 1, by simp [h], by simpa [h] using hj⟩

section Steps

variable {e n k : ℕ}

theorem se0 (t : fstN e = 0) : step Z (evS e n k) = go (reS (sndN e) k) := by
  simp [step_evS, stepEval, t]
theorem se1 (t : fstN e = 1) : step Z (evS e n k) = go (reS n k) := by
  simp [step_evS, stepEval, t]
theorem se2 (t : fstN e = 2) : step Z (evS e n k) = go (reS (n + 1) k) := by
  simp [step_evS, stepEval, t]
theorem se3 (t : fstN e = 3) : step Z (evS e n k) = go (reS (fstN n) k) := by
  simp [step_evS, stepEval, t]
theorem se4 (t : fstN e = 4) : step Z (evS e n k) = go (reS (sndN n) k) := by
  simp [step_evS, stepEval, t]
theorem se5 (t : fstN e = 5) : step Z (evS e n k) = go (reS (query Z n) k) := by
  simp [step_evS, stepEval, t]
theorem se6 (t : fstN e = 6) : step Z (evS e n k) =
    go (evS (fstN (sndN e)) n (frame 1 (Nat.pair (sndN (sndN e)) n) k)) := by
  simp [step_evS, stepEval, t]
theorem se7 (t : fstN e = 7) : step Z (evS e n k) =
    go (evS (sndN (sndN e)) n (frame 3 (fstN (sndN e)) k)) := by
  simp [step_evS, stepEval, t]
theorem se8z (t : fstN e = 8) (z : fstN n = 0) :
    step Z (evS e n k) = go (evS (fstN (sndN e)) (sndN n) k) := by
  simp [step_evS, stepEval, t, z]
theorem se8s (t : fstN e = 8) (z : fstN n ≠ 0) :
    step Z (evS e n k) =
      go (evS (sndN (sndN e)) (Nat.pair (fstN n - 1) (sndN n)) k) := by
  simp [step_evS, stepEval, t, z]
theorem se9 (t : 9 ≤ fstN e) : step Z (evS e n k) = go (evS (sndN e) n (frame 4 e k)) := by
  rw [step_evS, stepEval]
  simp only [Nat.sub_sub]
  repeat rw [ite_eq_right (by omega)]

variable {v x : ℕ}

theorem sr0 : step Z (reS v 0) = Nat.pair 0 v := by simp [step_reS, stepRet]
theorem sr1 : step Z (reS v (frame 1 x k)) = go (evS (fstN x) (sndN x) (frame 2 v k)) := by
  simp [step_reS, stepRet, frame]
theorem sr2 : step Z (reS v (frame 2 x k)) = go (reS (Nat.pair x v) k) := by
  simp [step_reS, stepRet, frame]
theorem sr3 : step Z (reS v (frame 3 x k)) = go (evS x v k) := by
  simp [step_reS, stepRet, frame]
theorem sr4z (z : fstN v = 0) : step Z (reS v (frame 4 x k)) = go (reS (sndN v) k) := by
  simp [step_reS, stepRet, frame, z]
theorem sr4s (z : fstN v ≠ 0) : step Z (reS v (frame 4 x k)) = go (evS x (sndN v) k) := by
  simp [step_reS, stepRet, frame, z]

end Steps

/-- The machine reproduces every evaluation, above any stack. -/
theorem Eval.halts {e n m : ℕ} (h : Eval Z e n m) :
    ∀ {k v : ℕ}, Halts Z (reS m k) v → Halts Z (evS e n k) v := by
  induction h with
  | const t => exact fun r => r.back (se0 t)
  | id t => exact fun r => r.back (se1 t)
  | succ t => exact fun r => r.back (se2 t)
  | left t => exact fun r => r.back (se3 t)
  | right t => exact fun r => r.back (se4 t)
  | oracle t => exact fun r => r.back (se5 t)
  | pair t _ _ ih₁ ih₂ =>
    refine fun r => (ih₁ (Halts.back sr1 ?_)).back (se6 t)
    simpa using ih₂ (r.back sr2)
  | comp t _ _ ih₁ ih₂ => exact fun r => (ih₁ ((ih₂ r).back sr3)).back (se7 t)
  | caseZero t z _ ih => exact fun r => (ih r).back (se8z t z)
  | caseSucc t z _ ih => exact fun r => (ih r).back (se8s t z)
  | done t _ z ih => exact fun r => (ih (r.back (sr4z z))).back (se9 t)
  | again t _ z _ ih₁ ih₂ => exact fun r => (ih₁ ((ih₂ r).back (sr4s z))).back (se9 t)

/-- A halting run from an evaluation state evaluates the program and then returns. -/
theorem HaltsIn.eval : ∀ (j : ℕ) {e n k v : ℕ}, HaltsIn Z j (evS e n k) v →
    ∃ m i, i < j ∧ Eval Z e n m ∧ HaltsIn Z i (reS m k) v := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro e n k v h
    rcases Nat.lt_or_ge (fstN e) 9 with ht | ht
    · interval_cases t : fstN e
      · obtain ⟨i, ei, h⟩ := h.next (se0 t)
        exact ⟨_, i, by omega, .const t, h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se1 t)
        exact ⟨_, i, by omega, .id t, h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se2 t)
        exact ⟨_, i, by omega, .succ t, h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se3 t)
        exact ⟨_, i, by omega, .left t, h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se4 t)
        exact ⟨_, i, by omega, .right t, h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se5 t)
        exact ⟨_, i, by omega, .oracle t, h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se6 t)
        obtain ⟨a, i₁, l₁, ha, h⟩ := ih i (by omega) h
        obtain ⟨i₂, ei₂, h⟩ := h.next sr1
        obtain ⟨b, i₃, l₃, hb, h⟩ := ih i₂ (by omega) h
        obtain ⟨i₄, ei₄, h⟩ := h.next sr2
        exact ⟨_, i₄, by omega, .pair t ha (by simpa using hb), h⟩
      · obtain ⟨i, ei, h⟩ := h.next (se7 t)
        obtain ⟨a, i₁, l₁, ha, h⟩ := ih i (by omega) h
        obtain ⟨i₂, ei₂, h⟩ := h.next sr3
        obtain ⟨b, i₃, l₃, hb, h⟩ := ih i₂ (by omega) h
        exact ⟨_, i₃, by omega, .comp t ha hb, h⟩
      · by_cases z : fstN n = 0
        · obtain ⟨i, ei, h⟩ := h.next (se8z t z)
          obtain ⟨a, i₁, l₁, ha, h⟩ := ih i (by omega) h
          exact ⟨_, i₁, by omega, .caseZero t z ha, h⟩
        · obtain ⟨i, ei, h⟩ := h.next (se8s t z)
          obtain ⟨a, i₁, l₁, ha, h⟩ := ih i (by omega) h
          exact ⟨_, i₁, by omega, .caseSucc t z ha, h⟩
    · obtain ⟨i, ei, h⟩ := h.next (se9 ht)
      obtain ⟨a, i₁, l₁, ha, h⟩ := ih i (by omega) h
      by_cases z : fstN a = 0
      · obtain ⟨i₂, ei₂, h⟩ := h.next (sr4z z)
        exact ⟨_, i₂, by omega, .done ht ha z, h⟩
      · obtain ⟨i₂, ei₂, h⟩ := h.next (sr4s z)
        obtain ⟨b, i₃, l₃, hb, h⟩ := ih i₂ (by omega) h
        exact ⟨_, i₃, by omega, .again ht ha z hb, h⟩

/-- **The machine halts with `m` exactly when `φ_e^Z(n) = m`.** -/
theorem eval_iff_halts (e n m : ℕ) : Eval Z e n m ↔ Halts Z (evS e n 0) m := by
  constructor
  · exact fun h => h.halts ⟨0, by simp [sr0], by simp [sr0]⟩
  · rintro ⟨j, h⟩
    obtain ⟨a, i, _, ha, h⟩ := HaltsIn.eval j h
    cases i with
    | zero =>
      obtain ⟨_, e⟩ := h
      rw [sr0, sndN_pair] at e
      exact e ▸ ha
    | succ i => exact absurd (by simp [sr0]) h.1

/-! ### The universal program -/

/-- The total function `f`, which may query the oracle, is computed by one program for every
oracle. -/
def Computable (f : Set ℕ → ℕ → ℕ) : Prop := ∃ e, ∀ Z n m, Eval Z e n m ↔ m = f Z n

theorem computable_closed : Closed Computable where
  const a := ⟨cConst a, fun _ n m => eval_const a n m⟩
  id := ⟨cId, fun _ n m => eval_id n m⟩
  succ := fun ⟨a, ha⟩ => ⟨cComp cSucc a, fun Z n m => by simp [eval_comp, eval_succ, ha]⟩
  pred := fun {f} ⟨a, ha⟩ => ⟨cComp (cCase (cConst 0) cLeft) (cPair a a), fun Z n m => by
    simp only [eval_comp, eval_pair, eval_case, eval_const, eval_left, ha]
    constructor
    · rintro ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩
      rcases Nat.eq_zero_or_pos (f Z n) with z | z
      · simpa [z] using h
      · simpa [Nat.ne_of_gt z] using h
    · rintro rfl
      refine ⟨_, ⟨_, _, rfl, rfl, rfl⟩, ?_⟩
      rcases Nat.eq_zero_or_pos (f Z n) with z | z
      · simp [z]
      · simp [Nat.ne_of_gt z]⟩
  fst := fun ⟨a, ha⟩ => ⟨cComp cLeft a, fun Z n m => by simp [eval_comp, eval_left, ha]⟩
  snd := fun ⟨a, ha⟩ => ⟨cComp cRight a, fun Z n m => by simp [eval_comp, eval_right, ha]⟩
  query := fun ⟨a, ha⟩ => ⟨cComp cOracle a, fun Z n m => by simp [eval_comp, eval_oracle, ha]⟩
  pair := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨cPair a b, fun Z n m => by simp [eval_pair, ha, hb]⟩
  cond := fun ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨cCond t a b, fun Z n m => by
    simp only [eval_cond, ht, exists_eq_left, ha, hb]
    split <;> rfl⟩

/-- **The universal program.** One program interprets every program, for every oracle. -/
theorem exists_universal :
    ∃ u, ∀ Z e n m, Eval Z u (Nat.pair e n) m ↔ Eval Z e n m := by
  obtain ⟨S, hS⟩ := computable_closed.step
  obtain ⟨I, hI⟩ : Computable fun _ x => evS (fstN x) (sndN x) 0 :=
    computable_closed.pair (computable_closed.const 0) (computable_closed.pair
      (computable_closed.fst computable_closed.id) (computable_closed.pair
        (computable_closed.snd computable_closed.id) (computable_closed.const 0)))
  refine ⟨cComp (cLoop S) I, fun Z e n m => ?_⟩
  have key : ∀ s v, Eval Z (cLoop S) s v ↔ Halts Z s v := by
    intro s v
    constructor
    · intro h
      generalize hc : cLoop S = c at h
      have hS' : sndN c = S := by simp [← hc, cLoop]
      have t9 : fstN c = 9 := by simp [← hc, cLoop]
      induction h with
      | done t h₁ z =>
        rw [hS', hS] at h₁
        subst h₁
        exact ⟨0, z, rfl⟩
      | again t h₁ z h₂ _ ih =>
        rw [hS', hS] at h₁
        subst h₁
        obtain ⟨j, hj⟩ := ih hc hS' t9
        exact ⟨j + 1, z, hj⟩
      | _ => omega
    · rintro ⟨j, hj⟩
      induction j generalizing s with
      | zero => exact (eval_loop ..).mpr ⟨_, (hS ..).mpr rfl, by simpa [hj.1] using hj.2⟩
      | succ j ih => exact (eval_loop ..).mpr ⟨_, (hS ..).mpr rfl, by simpa [hj.1] using ih _ hj.2⟩
  rw [eval_comp, eval_iff_halts e]
  simp only [hI, exists_eq_left, key, fstN_pair, sndN_pair]

/-! ### The partial combinatory algebra -/

/-- **Oracle application** `e · n ≃ φ_e^Z(n)`. -/
def app (Z : Set ℕ) (e n : ℕ) : Part ℕ := ⟨∃ m, Eval Z e n m, fun h => h.choose⟩

theorem mem_app {e n m : ℕ} : m ∈ app Z e n ↔ Eval Z e n m :=
  ⟨by rintro ⟨h, rfl⟩; exact h.choose_spec, fun h =>
    ⟨⟨m, h⟩, Eval.det (Exists.choose_spec (p := fun m => Eval Z e n m) ⟨m, h⟩) h⟩⟩

theorem app_eq_some {e n m : ℕ} : app Z e n = Part.some m ↔ Eval Z e n m := by
  rw [Part.eq_some_iff, mem_app]

/-- The universal index. -/
def universal : ℕ := exists_universal.choose

theorem eval_universal (e n m : ℕ) : Eval Z universal (Nat.pair e n) m ↔ Eval Z e n m :=
  exists_universal.choose_spec Z e n m

/-- The last stage of `S`: `c ↦ (a · c) · (b · c)`. -/
def sTwo (a b : ℕ) : ℕ := cComp universal (cPair a b)

theorem eval_sTwo (a b c m : ℕ) : Eval Z (sTwo a b) c m ↔
    ∃ x, Eval Z a c x ∧ ∃ y, Eval Z b c y ∧ Eval Z x y m := by
  simp only [sTwo, eval_comp, eval_pair]
  constructor
  · rintro ⟨_, ⟨x, y, hx, hy, rfl⟩, h⟩
    exact ⟨x, hx, y, hy, (eval_universal ..).mp h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨_, ⟨x, y, hx, hy, rfl⟩, (eval_universal ..).mpr h⟩

theorem exists_sTwo : Computable fun _ x => sTwo (fstN x) (sndN x) :=
  computable_closed.pair (computable_closed.const 7) (computable_closed.pair
    (computable_closed.const universal) (computable_closed.pair (computable_closed.const 6)
      (computable_closed.pair (computable_closed.fst computable_closed.id)
        (computable_closed.snd computable_closed.id))))

/-- The first stage of `S`. -/
def sOne (a : ℕ) : ℕ := cComp exists_sTwo.choose (cPair (cConst a) cId)

theorem eval_sOne (a b m : ℕ) : Eval Z (sOne a) b m ↔ m = sTwo a b := by
  simp only [sOne, eval_comp, eval_pair, eval_const, eval_id]
  constructor
  · rintro ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩
    simpa using (exists_sTwo.choose_spec ..).mp h
  · rintro rfl
    exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, (exists_sTwo.choose_spec ..).mpr (by simp)⟩

theorem exists_sOne : Computable fun _ a => sOne a :=
  computable_closed.pair (computable_closed.const 7) (computable_closed.pair
    (computable_closed.const _) (computable_closed.pair (computable_closed.const 6)
      (computable_closed.pair (computable_closed.pair (computable_closed.const 0)
        computable_closed.id) (computable_closed.const cId))))

theorem exists_constant : Computable fun _ a => cConst a :=
  computable_closed.pair (computable_closed.const 0) computable_closed.id

/-- **The oracle Kleene algebra `K₁^Z`.** -/
def algebra (Z : Set ℕ) : PartialCombinatoryAlgebra ℕ where
  app := app Z
  k := exists_constant.choose
  s := exists_sOne.choose
  k_total a := ⟨_, (exists_constant.choose_spec Z a _).mpr rfl⟩
  s_total₁ a := ⟨_, (exists_sOne.choose_spec Z a _).mpr rfl⟩
  s_total₂ a b := by
    rw [app_eq_some.mpr ((exists_sOne.choose_spec Z a _).mpr rfl), Part.bind_some]
    exact ⟨_, (eval_sOne a b _).mpr rfl⟩
  k_rule a b := by
    rw [app_eq_some.mpr ((exists_constant.choose_spec Z a _).mpr rfl), Part.bind_some]
    exact app_eq_some.mpr ((eval_const a b a).mpr rfl)
  s_rule a b c := by
    rw [app_eq_some.mpr ((exists_sOne.choose_spec Z a _).mpr rfl), Part.bind_some,
      app_eq_some.mpr ((eval_sOne a b _).mpr rfl), Part.bind_some]
    ext m
    simp only [Part.mem_bind_iff, mem_app, eval_sTwo]

@[simp] theorem algebra_app (Z : Set ℕ) (e n : ℕ) : (algebra Z).app e n = app Z e n := rfl

/-! ### The represented functions are the partial `Z`-recursive functions -/

/-- Primitive recursion on graphs: `h(a, 0) = F(a)`, `h(a, k + 1) = G(a, k, h(a, k))`. -/
inductive PrecRel (F G : ℕ → ℕ → Prop) (a : ℕ) : ℕ → ℕ → Prop
  | zero {m} : F a m → PrecRel F G a 0 m
  | succ {k i m} : PrecRel F G a k i → G (Nat.pair a (Nat.pair k i)) m → PrecRel F G a (k + 1) m

/-- **The partial functions recursive in `Z`**, as graphs: the least class containing zero, the
successor, the projections and the characteristic function of `Z`, closed under pairing,
composition, primitive recursion and minimization. -/
inductive PartrecIn (Z : Set ℕ) : (ℕ → ℕ → Prop) → Prop
  | zero : PartrecIn Z fun _ m => m = 0
  | succ : PartrecIn Z fun n m => m = n + 1
  | left : PartrecIn Z fun n m => m = fstN n
  | right : PartrecIn Z fun n m => m = sndN n
  | oracle : PartrecIn Z fun n m => m = query Z n
  | pair {F G} : PartrecIn Z F → PartrecIn Z G →
      PartrecIn Z fun n m => ∃ a b, F n a ∧ G n b ∧ m = Nat.pair a b
  | comp {F G} : PartrecIn Z F → PartrecIn Z G → PartrecIn Z fun n m => ∃ a, G n a ∧ F a m
  | prec {F G} : PartrecIn Z F → PartrecIn Z G →
      PartrecIn Z fun n m => PrecRel F G (fstN n) (sndN n) m
  | rfind {F} : PartrecIn Z F → PartrecIn Z fun n m =>
      F (Nat.pair n m) 0 ∧ ∀ j < m, ∃ i, F (Nat.pair n j) (i + 1)

theorem PartrecIn.congr {F G : ℕ → ℕ → Prop} (h : PartrecIn Z F) (e : ∀ n m, F n m ↔ G n m) :
    PartrecIn Z G := by
  have : F = G := funext fun n => funext fun m => propext (e n m)
  exact this ▸ h

/-- The total functions recursive in `Z`. -/
abbrev TotalIn (Z : Set ℕ) (f : ℕ → ℕ) : Prop := PartrecIn Z fun n m => m = f n

namespace TotalIn

variable {f g t : ℕ → ℕ}

theorem comp (hf : TotalIn Z f) (hg : TotalIn Z g) : TotalIn Z fun n => f (g n) :=
  (PartrecIn.comp hf hg).congr fun n m => by simp

theorem mkPair (hf : TotalIn Z f) (hg : TotalIn Z g) : TotalIn Z fun n => Nat.pair (f n) (g n) :=
  (PartrecIn.pair hf hg).congr fun _ _ => by simp

theorem id : TotalIn Z fun n => n := (mkPair .left .right).congr fun n m => by simp

theorem const (a : ℕ) : TotalIn Z fun _ => a := by
  induction a with
  | zero => exact .zero
  | succ a ih => exact comp (f := fun n => n + 1) .succ ih

theorem precRel_iff (a k m : ℕ) : PrecRel (fun n m => m = f n) (fun n m => m = g n) a k m ↔
    m = Nat.rec (f a) (fun k i => g (Nat.pair a (Nat.pair k i))) k := by
  induction k generalizing m with
  | zero => exact ⟨by rintro ⟨h⟩; exact h, fun h => .zero h⟩
  | succ k ih =>
    constructor
    · intro h
      cases h with | succ h₁ h₂ => rw [h₂, (ih _).mp h₁]
    · exact fun h => .succ ((ih _).mpr rfl) h

theorem prec (hf : TotalIn Z f) (hg : TotalIn Z g) : TotalIn Z fun n =>
    Nat.rec (f (fstN n)) (fun k i => g (Nat.pair (fstN n) (Nat.pair k i))) (sndN n) :=
  (PartrecIn.prec hf hg).congr fun _ _ => precRel_iff _ _ _

theorem pred (hf : TotalIn Z f) : TotalIn Z fun n => f n - 1 := by
  have h : TotalIn Z fun n => n - 1 :=
    ((prec (const 0) (comp .left .right)).comp (mkPair (const 0) id)).congr fun n m => by
      cases n <;> simp
  exact h.comp hf

theorem cond (ht : TotalIn Z t) (hf : TotalIn Z f) (hg : TotalIn Z g) :
    TotalIn Z fun n => if t n = 0 then f n else g n :=
  ((prec hf (hg.comp .left)).comp (mkPair id ht)).congr fun n m => by
    cases h : t n <;> simp [h]

end TotalIn

theorem totalIn_closed (Z : Set ℕ) : Closed fun f => TotalIn Z (f Z) where
  const := TotalIn.const
  id := TotalIn.id
  succ := TotalIn.comp .succ
  pred := TotalIn.pred
  fst := TotalIn.comp .left
  snd := TotalIn.comp .right
  query := TotalIn.comp .oracle
  pair := TotalIn.mkPair
  cond := TotalIn.cond

/-- The state after `k` steps. -/
def run (Z : Set ℕ) (s : ℕ) : ℕ → ℕ := Nat.rec s fun _ x => sndN (step Z x)

theorem run_succ' (s k : ℕ) : run Z (sndN (step Z s)) k = run Z s (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun x => sndN (step Z x)) ih

theorem haltsIn_iff (j s v : ℕ) : HaltsIn Z j s v ↔ (fstN (step Z (run Z s j)) = 0 ∧
    ∀ i < j, ∃ k, k + 1 = fstN (step Z (run Z s i))) ∧ v = sndN (step Z (run Z s j)) := by
  induction j generalizing s with
  | zero => simp [HaltsIn, run]
  | succ j ih =>
    rw [HaltsIn, ih, run_succ']
    constructor
    · rintro ⟨z, ⟨h₁, h₂⟩, h₃⟩
      refine ⟨⟨h₁, fun i hi => ?_⟩, h₃⟩
      cases i with
      | zero => exact ⟨_, Nat.succ_pred_eq_of_ne_zero z⟩
      | succ i => rw [← run_succ']; exact h₂ i (by omega)
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨?_, ⟨h₁, fun i hi => ?_⟩, h₃⟩
      · obtain ⟨k, hk⟩ := h₂ 0 (by omega)
        change k + 1 = fstN (step Z s) at hk
        omega
      · rw [run_succ']; exact h₂ (i + 1) (by omega)

/-- Every program computes a partial `Z`-recursive function: search for the halting stage of the
machine. -/
theorem partrecIn_eval (e : ℕ) : PartrecIn Z (Eval Z e) := by
  have hs : TotalIn Z (step Z) := (totalIn_closed Z).step
  have h0 : TotalIn Z fun n => evS e n 0 :=
    .mkPair (.const 0) (.mkPair (.const e) (.mkPair .id (.const 0)))
  have hr : TotalIn Z fun x => step Z (run Z (evS e (fstN x) 0) (sndN x)) :=
    hs.comp ((TotalIn.prec h0 ((TotalIn.comp .right hs).comp
      (TotalIn.comp .right .right))).congr fun n m => by simp [run])
  refine (PartrecIn.comp (TotalIn.comp .right hr) (.pair TotalIn.id
    (.rfind (TotalIn.comp .left hr)))).congr fun n m => ?_
  rw [eval_iff_halts]
  simp only [Halts, haltsIn_iff]
  constructor
  · rintro ⟨_, ⟨_, k, rfl, ⟨h₁, h₂⟩, rfl⟩, h₃⟩
    exact ⟨k, ⟨by simpa using h₁.symm, by simpa using h₂⟩, by simpa using h₃⟩
  · rintro ⟨k, ⟨h₁, h₂⟩, h₃⟩
    exact ⟨_, ⟨_, k, rfl, ⟨by simpa using h₁.symm, by simpa using h₂⟩, rfl⟩, by simpa using h₃⟩

theorem PrecRel.prefix {F G : ℕ → ℕ → Prop} {a i : ℕ} : ∀ {r m : ℕ}, PrecRel F G a (i + r) m →
    ∃ v, PrecRel F G a i v
  | 0, m, h => ⟨m, h⟩
  | r + 1, _, h => by
    rw [show i + (r + 1) = i + r + 1 by omega] at h
    cases h with
    | succ h₁ _ => exact h₁.prefix

theorem PrecRel.det {f g a : ℕ} {k m m' : ℕ} (h : PrecRel (Eval Z f) (Eval Z g) a k m)
    (h' : PrecRel (Eval Z f) (Eval Z g) a k m') : m = m' := by
  induction h generalizing m' with
  | zero h => cases h' with | zero h' => exact h.det h'
  | succ _ h ih => cases h' with | succ h₁ h₂ => cases ih h₁; exact h.det h₂

/-- **The partial functions represented in `K₁^Z` are exactly the partial `Z`-recursive ones.** -/
theorem partrecIn_iff (R : ℕ → ℕ → Prop) :
    PartrecIn Z R ↔ ∃ e, ∀ n m, R n m ↔ m ∈ (algebra Z).app e n := by
  simp only [algebra_app, mem_app]
  constructor
  swap
  · rintro ⟨e, he⟩
    exact (partrecIn_eval e).congr fun n m => (he n m).symm
  intro h
  induction h with
  | zero => exact ⟨cConst 0, fun n m => (eval_const 0 n m).symm⟩
  | succ => exact ⟨cSucc, fun n m => (eval_succ n m).symm⟩
  | left => exact ⟨cLeft, fun n m => (eval_left n m).symm⟩
  | right => exact ⟨cRight, fun n m => (eval_right n m).symm⟩
  | oracle => exact ⟨cOracle, fun n m => (eval_oracle n m).symm⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := And.intro ih₁ ih₂
    exact ⟨cPair f g, fun n m => by simp only [eval_pair, hf, hg]⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := And.intro ih₁ ih₂
    exact ⟨cComp f g, fun n m => by simp only [eval_comp, hf, hg]⟩
  | @prec F G _ _ ih₁ ih₂ =>
    obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := And.intro ih₁ ih₂
    obtain rfl : F = Eval Z f := funext fun n => funext fun m => propext (hf n m)
    obtain rfl : G = Eval Z g := funext fun n => funext fun m => propext (hg n m)
    -- The state is `⟨a, ⟨i, ⟨r, v⟩⟩⟩`: `v` is the value at `i`, and `r` steps remain.
    let r : ℕ := cComp cLeft (cComp cRight cRight)
    let i : ℕ := cComp cLeft cRight
    let v : ℕ := cComp cRight (cComp cRight cRight)
    obtain ⟨P, hP⟩ := computable_closed.pred computable_closed.id
    let next : ℕ := cPair (cConst 1) (cPair cLeft (cPair (cComp cSucc i) (cPair (cComp P r)
      (cComp g (cPair cLeft (cPair i v))))))
    let body : ℕ := cCond r (cPair (cConst 0) v) next
    have hbody (a j q w x : ℕ) : Eval Z body (Nat.pair a (Nat.pair j (Nat.pair q w))) x ↔
        if q = 0 then x = Nat.pair 0 w else ∃ w', Eval Z g (Nat.pair a (Nat.pair j w)) w' ∧
          x = Nat.pair 1 (Nat.pair a (Nat.pair (j + 1) (Nat.pair (q - 1) w'))) := by
      simp only [body, next, r, i, v, eval_cond, eval_pair, eval_comp, eval_const, eval_left,
        eval_right, eval_succ, hP, exists_eq_left, sndN_pair, fstN_pair]
      split <;> simp
    have hloop (a : ℕ) : ∀ (q j w m : ℕ), PrecRel (Eval Z f) (Eval Z g) a j w →
        (Eval Z (cLoop body) (Nat.pair a (Nat.pair j (Nat.pair q w))) m ↔
          PrecRel (Eval Z f) (Eval Z g) a (j + q) m) := by
      intro q
      induction q with
      | zero =>
        intro j w m hw
        rw [eval_loop]
        simp only [hbody, ite_true, exists_eq_left, fstN_pair, sndN_pair]
        exact ⟨fun h => h ▸ hw, fun h => h.det hw⟩
      | succ q ih =>
        intro j w m hw
        rw [eval_loop]
        simp only [hbody]
        constructor
        · rintro ⟨_, h₁, h₂⟩
          rw [ite_eq_right (by omega)] at h₁
          obtain ⟨w', hw', rfl⟩ := h₁
          rw [ite_eq_right (by simp)] at h₂
          have := (ih (j + 1) w' m (.succ hw hw')).mp (by simpa using h₂)
          rwa [show j + (q + 1) = j + 1 + q by omega]
        · intro h
          rw [show j + (q + 1) = j + 1 + q by omega] at h
          obtain ⟨w', hw'⟩ := h.prefix
          have hw'' := hw'
          cases hw' with
          | succ h₁ h₂ =>
            cases h₁.det hw
            exact ⟨_, by rw [ite_eq_right (by omega)]; exact ⟨w', h₂, rfl⟩, by
              rw [ite_eq_right (by simp)]; simpa using (ih (j + 1) w' m hw'').mpr h⟩
    refine ⟨cComp (cLoop body) (cPair cLeft (cPair (cConst 0) (cPair cRight (cComp f cLeft)))),
      fun n m => ?_⟩
    simp only [eval_comp, eval_pair, eval_const, eval_left, eval_right]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := PrecRel.prefix (i := 0) (by simpa using h)
      have hw' := hw
      cases hw with
      | zero hw => exact ⟨_, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, rfl, hw⟩, rfl⟩, rfl⟩, rfl⟩,
          (hloop _ _ _ _ _ hw').mpr (by simpa using h)⟩
    · rintro ⟨_, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, w, rfl, ⟨_, rfl, hw⟩, rfl⟩, rfl⟩, rfl⟩, h⟩
      simpa using (hloop _ _ _ _ _ (.zero hw)).mp h
  | @rfind F _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain rfl : F = Eval Z f := funext fun n => funext fun m => propext (hf n m)
    let body : ℕ := cCond f (cPair (cConst 0) cRight) (cPair (cConst 1) (cPair cLeft
      (cComp cSucc cRight)))
    have hbody (n j x : ℕ) : Eval Z body (Nat.pair n j) x ↔ ∃ a, Eval Z f (Nat.pair n j) a ∧
        if a = 0 then x = Nat.pair 0 j else x = Nat.pair 1 (Nat.pair n (j + 1)) := by
      simp only [body, eval_cond, eval_pair, eval_comp, eval_const, eval_left, eval_right,
        eval_succ, exists_eq_left, sndN_pair, fstN_pair, exists_and_left]
    have hloop (n m : ℕ) : ∀ q j, j + q = m →
        (Eval Z f (Nat.pair n m) 0 ∧ ∀ i, j ≤ i → i < m → ∃ k, Eval Z f (Nat.pair n i) (k + 1)) →
          Eval Z (cLoop body) (Nat.pair n j) m := by
      intro q
      induction q with
      | zero =>
        rintro j rfl ⟨h, _⟩
        exact (eval_loop ..).mpr ⟨_, (hbody ..).mpr ⟨0, h, by rw [ite_eq_left rfl]⟩, by simp⟩
      | succ q ih =>
        rintro j hj ⟨h₁, h₂⟩
        obtain ⟨k, hk⟩ := h₂ j le_rfl (by omega)
        exact (eval_loop ..).mpr ⟨_, (hbody ..).mpr ⟨_, hk, by rw [ite_eq_right (by omega)]⟩, by
          simpa using ih (j + 1) (by omega) ⟨h₁, fun i hi => h₂ i (by omega)⟩⟩
    have hback (c x m : ℕ) (h : Eval Z c x m) : c = cLoop body → ∀ n j, x = Nat.pair n j →
        j ≤ m ∧ Eval Z f (Nat.pair n m) 0 ∧
          ∀ i, j ≤ i → i < m → ∃ k, Eval Z f (Nat.pair n i) (k + 1) := by
      induction h with
      | done t h₁ z =>
        rintro rfl n j rfl
        rw [show sndN (cLoop body) = body by simp [cLoop], hbody] at h₁
        obtain ⟨a, ha, h₁⟩ := h₁
        split at h₁
        · subst_vars
          simp only [sndN_pair]
          exact ⟨le_rfl, ha, fun i h h' => by omega⟩
        · subst h₁; simp at z
      | again t h₁ z h₂ _ ih =>
        rintro rfl n j rfl
        rw [show sndN (cLoop body) = body by simp [cLoop], hbody] at h₁
        obtain ⟨a, ha, h₁⟩ := h₁
        split at h₁
        · subst h₁; simp at z
        · rename_i ha0
          obtain ⟨l, h₃, h₄⟩ := ih rfl n (j + 1) (by rw [h₁, sndN_pair])
          refine ⟨by omega, h₃, fun i hi hi' => ?_⟩
          rcases Nat.eq_or_lt_of_le hi with rfl | hi
          · exact ⟨a - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
          · exact h₄ i hi hi'
      | _ => rintro rfl; simp [cLoop] at *
    refine ⟨cComp (cLoop body) (cPair cId (cConst 0)), fun n m => ?_⟩
    simp only [eval_comp, eval_pair, eval_const, eval_id]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, hloop n m m 0 (by omega) ⟨h₁, fun i _ => h₂ i⟩⟩
    · rintro ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩
      obtain ⟨_, h₁, h₂⟩ := hback _ _ _ h rfl _ _ rfl
      exact ⟨h₁, fun i hi => h₂ i (Nat.zero_le _) hi⟩

end EffectiveDomainTheory.Oracle
