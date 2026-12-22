import EffectiveDomainTheory.OracleAlgebra
import EffectiveDomainTheory.RelativeEnumeration

/-!
# The model principles in the oracle realizability toposes (§6.6.2)

This file is an extension: the standalone manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

"They are validated in the effective topos and its oracle versions": this file proves that the
oracle algebra `K₁^Z` is numerical (`Oracle.isNumerical`), for every oracle `Z ⊆ ℕ`, so that the
model principles hold in `RT(K₁^Z, K₁^Z)` (`Oracle.modelPrinciples`).

* `Oracle.watch Z s j` runs the machine from `s` for `j` steps and stops at a halting state. Its
  tag is `0` at some stage exactly when the machine halts (`Oracle.exists_watch_iff`). This gives
  the stream that accepts halting.
* `numeral` is primitive recursive, and a numeral is read by iterating the successor.
* A stream is searched by minimization, which diverges when there is no hit.
-/

noncomputable section

universe v

namespace EffectiveDomainTheory.Oracle

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject
open Programs
open PartialCombinatoryAlgebra (Term)

variable {Z : Set ℕ}

/-! ## Programs for total functions -/

/-- A total function recursive in `Z` has a program. -/
theorem exists_code {f : ℕ → ℕ} (hf : TotalIn Z f) :
    ∃ e, ∀ n, app Z e n = Part.some (f n) := by
  obtain ⟨e, he⟩ := (partrecIn_iff _).mp hf
  exact ⟨e, fun n => Part.eq_some_iff.mpr ((he n _).mp rfl)⟩

/-- A program which is total computes a total function recursive in `Z`. -/
theorem totalIn_of_code {f : ℕ → ℕ} {e : ℕ} (h : ∀ n, app Z e n = Part.some (f n)) :
    TotalIn Z f :=
  (partrecIn_iff _).mpr ⟨e, fun n m => by
    change _ ↔ m ∈ app Z e n
    rw [h, Part.mem_some_iff]⟩

/-- Coded pairing, as a curried program. -/
theorem exists_pairing (Z : Set ℕ) : ∃ e, ∀ a b,
    app₂ (algebra Z).absolute e a b = Part.some (Nat.pair a b) := by
  have h : TotalIn Z fun a => cPair (cConst a) cId :=
    .mkPair (.const 6) (.mkPair (.mkPair (.const 0) .id) (.const _))
  obtain ⟨e, he⟩ := exists_code h
  refine ⟨e, fun a b => ?_⟩
  change (app Z e a).bind (fun g => app Z g b) = _
  rw [he, Part.bind_some, app_eq_some, eval_pair]
  exact ⟨a, b, (eval_const ..).mpr rfl, (eval_id ..).mpr rfl, rfl⟩

/-! ## The stopped machine -/

/-- One step of the stopped machine: a halting state, with tag `0`, is kept. -/
def latch (Z : Set ℕ) (y : ℕ) : ℕ := if fstN y = 0 then y else step Z (sndN y)

/-- The stopped machine after `j` steps from the tagged state `y`. -/
def watch (Z : Set ℕ) (y : ℕ) : ℕ → ℕ := Nat.rec y fun _ x => latch Z x

theorem watch_latch (y j : ℕ) : watch Z (latch Z y) j = watch Z y (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (latch Z) ih

theorem latch_go (s : ℕ) : latch Z (go s) = step Z s := by simp [latch]

theorem watch_go_succ (s j : ℕ) : watch Z (go s) (j + 1) = watch Z (step Z s) j := by
  rw [← watch_latch, latch_go]

/-- After a step which does not halt, the machine continues from the new state. -/
theorem watch_step_succ {s : ℕ} (h : fstN (step Z s) ≠ 0) (j : ℕ) :
    watch Z (step Z s) (j + 1) = watch Z (go (sndN (step Z s))) (j + 1) := by
  rw [← watch_latch, latch, ite_eq_right h, watch_go_succ]

/-- **The stopped machine shows a halting state exactly when the machine halts.** -/
theorem exists_watch_iff (s : ℕ) :
    (∃ j, fstN (watch Z (go s) j) = 0) ↔ ∃ v, Halts Z s v := by
  constructor
  · rintro ⟨j, hj⟩
    induction j generalizing s with
    | zero => simp [watch] at hj
    | succ j ih =>
      by_cases h : fstN (step Z s) = 0
      · exact ⟨_, 0, h, rfl⟩
      · rw [watch_go_succ] at hj
        cases j with
        | zero => exact absurd hj h
        | succ j =>
          rw [watch_step_succ h] at hj
          obtain ⟨v, i, hi⟩ := ih _ hj
          exact ⟨v, i + 1, h, hi⟩
  · rintro ⟨v, j, hj⟩
    induction j generalizing s with
    | zero => exact ⟨1, by rw [watch_go_succ]; exact hj.1⟩
    | succ j ih =>
      obtain ⟨h, hj⟩ := hj
      obtain ⟨i, hi⟩ := ih _ hj
      cases i with
      | zero => simp [watch] at hi
      | succ i => exact ⟨i + 2, by rw [watch_go_succ, watch_step_succ h]; exact hi⟩

/-- The stopped machine is recursive in `Z`. -/
theorem totalIn_watch {f g : ℕ → ℕ} (hf : TotalIn Z f) (hg : TotalIn Z g) :
    TotalIn Z fun n => watch Z (f n) (g n) := by
  have hs : TotalIn Z (step Z) := (totalIn_closed Z).step
  have hl : TotalIn Z (latch Z) := .cond .left .id (hs.comp .right)
  have h := TotalIn.prec (Z := Z) TotalIn.id (hl.comp (TotalIn.comp .right .right))
  refine (h.comp (.mkPair hf hg)).congr fun n m => ?_
  simp [watch]

theorem app_dom_iff (e x : ℕ) : (app Z e x).Dom ↔ ∃ j, fstN (watch Z (go (evS e x 0)) j) = 0 := by
  rw [exists_watch_iff]
  exact exists_congr fun m => eval_iff_halts e x m

/-! ## `K₁^Z` is numerical -/

section Numerical

private theorem totalIn_numeral : TotalIn Z fun n => numeral (algebra Z).absolute n := by
  have hs : TotalIn Z fun x => (algebra Z).pair (algebra Z).falsehood x :=
    totalIn_of_code (e := succCode (algebra Z).absolute) fun x =>
      app_succCode (algebra Z).absolute x
  have h := (TotalIn.prec (.const (algebra Z).identity)
    (hs.comp (TotalIn.comp .right .right))).comp (.mkPair (.const 0) .id)
  refine h.congr fun n m => ?_
  have e : ∀ n : ℕ, (Nat.rec (algebra Z).identity
      (fun _ i => (algebra Z).pair (algebra Z).falsehood i) n : ℕ) =
        numeral (algebra Z).absolute n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg ((algebra Z).pair (algebra Z).falsehood) ih
  simp only [sndN_pair]
  rw [e]

/-- The bit at stage `j` of the stopped machine on `e · x`, for `n = ⟨⟨e, x⟩, j⟩`. -/
private def haltBit (Z : Set ℕ) (n : ℕ) : ℕ :=
  if fstN (watch Z (go (evS (fstN (fstN n)) (sndN (fstN n)) 0)) (sndN n)) = 0
    then (algebra Z).k else (algebra Z).falsehood

private theorem totalIn_haltBit : TotalIn Z (haltBit Z) := by
  have h₁ : TotalIn Z fun n => fstN (fstN n) := TotalIn.comp .left .left
  have h₂ : TotalIn Z fun n => sndN (fstN n) := TotalIn.comp .right .left
  have h₃ : TotalIn Z fun n => go (evS (fstN (fstN n)) (sndN (fstN n)) 0) :=
    .mkPair (.const 1) (.mkPair (.const 0) (.mkPair h₁ (.mkPair h₂ (.const 0))))
  exact .cond (TotalIn.comp .left (totalIn_watch h₃ .right)) (.const _) (.const _)

/-- `t · ⟨⟨e, x⟩, u · y⟩`, with `e`, `x`, `y` the variables `0`, `1`, `2`. -/
private def acceptTerm (t q u : ℕ) : Term ℕ (Fin 3) :=
  .app (.atom t) (.app (.app (.atom q) (.app (.app (.atom q) (.var 0)) (.var 1)))
    (.app (.atom u) (.var 2)))

private theorem exists_accept {u : ℕ}
    (hu : ∀ n, (algebra Z).app u (numeral (algebra Z).absolute n) = Part.some n) :
    ∃ c, ∀ e x, ∃ (d : ℕ) (s : ℕ → Bool), d ∈ app₂ (algebra Z).absolute c e x ∧
      StreamName (algebra Z).absolute d s ∧ ((∃ j, s j = true) ↔ ((algebra Z).app e x).Dom) := by
  obtain ⟨t, ht⟩ := exists_code (totalIn_haltBit (Z := Z))
  obtain ⟨q, hq⟩ := exists_pairing Z
  have hq' : ∀ a b, ((algebra Z).app q a).bind (fun g => (algebra Z).app g b) =
      Part.some (Nat.pair a b) := hq
  have ht' : ∀ n, (algebra Z).app t n = Part.some (haltBit Z n) := ht
  refine ⟨(algebra Z).abstract 0 (fun _ => (algebra Z).k)
      ((algebra Z).abstractTerm 1 ((algebra Z).abstractTerm 2 (acceptTerm t q u))),
    fun e x => ⟨(algebra Z).abstract 2
        (Function.update (Function.update (fun _ => (algebra Z).k) 0 e) 1 x)
      (acceptTerm t q u), fun j => decide (fstN (watch Z (go (evS e x 0)) j) = 0), ?_, ?_, ?_⟩⟩
  · simp [-algebra_app, app₂, (algebra Z).app_abstract]
  · intro j
    have h : (algebra Z).app ((algebra Z).abstract 2
        (Function.update (Function.update (fun _ => (algebra Z).k) 0 e) 1 x)
        (acceptTerm t q u)) (numeral (algebra Z).absolute j) =
          Part.some (haltBit Z (Nat.pair (Nat.pair e x) j)) := by
      simp [-algebra_app, acceptTerm, (algebra Z).app_abstract,
        PartialCombinatoryAlgebra.evaluate, hu, hq', ht']
    rw [h]
    congr 1
    simp only [haltBit, fstN_pair, sndN_pair]
    split <;> rename_i hj <;> simp [hj]
  · simp only [decide_eq_true_eq]
    exact (app_dom_iff e x).symm

/-- `z ↦ b · 0 · 1`, where `b` is the bit at the numeral `z₂` of the stream named `z₁`: it is `0`
for a hit and `1` otherwise. -/
private theorem partrecIn_miss : PartrecIn Z fun z m => m ∈
    ((algebra Z).app (fstN z) (numeral (algebra Z).absolute (sndN z))).bind
      fun b => app₂ (algebra Z).absolute b 0 1 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ b, (algebra Z).app c b = app₂ (algebra Z).absolute b 0 1 :=
    ⟨(algebra Z).abstract (0 : Fin 1) (fun _ => (algebra Z).k)
      (.app (.app (.var 0) (.atom 0)) (.atom 1)), fun b => by
      simp [-algebra_app, (algebra Z).app_abstract, PartialCombinatoryAlgebra.evaluate, app₂]⟩
  have h₁ : PartrecIn Z fun w m => m ∈ (algebra Z).app (fstN w) (sndN w) :=
    (partrecIn_eval universal).congr fun w m => by
      conv_lhs => rw [← pair_fst_snd w]
      exact (eval_universal _ _ _).trans mem_app.symm
  have h₂ : PartrecIn Z fun z m =>
      m ∈ (algebra Z).app (fstN z) (numeral (algebra Z).absolute (sndN z)) :=
    (PartrecIn.comp h₁ (TotalIn.mkPair .left ((totalIn_numeral (Z := Z)).comp .right))).congr
      fun z m => by simp
  have h₃ : PartrecIn Z fun b m => m ∈ (algebra Z).app c b :=
    (partrecIn_iff _).mpr ⟨c, fun _ _ => Iff.rfl⟩
  refine (PartrecIn.comp h₃ h₂).congr fun z m => ?_
  simp only [Part.mem_bind_iff, hc]

private theorem exists_halt : ∃ h, ∀ (a : ℕ) (s : ℕ → Bool), StreamName (algebra Z).absolute a s →
    (((algebra Z).app h a).Dom ↔ ∃ j, s j = true) := by
  obtain ⟨h, hh⟩ := (partrecIn_iff _).mp (PartrecIn.rfind (partrecIn_miss (Z := Z)))
  refine ⟨h, fun a s ha => ?_⟩
  have key : ∀ n m, (m ∈ ((algebra Z).app (fstN (Nat.pair a n))
      (numeral (algebra Z).absolute (sndN (Nat.pair a n)))).bind
      fun b => app₂ (algebra Z).absolute b 0 1) ↔ m = if s n then 0 else 1 := fun n m => by
    rw [fstN_pair, sndN_pair, ha n, Part.bind_some, app₂_bit, Part.mem_some_iff]
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h₀ := (key m 0).mp ((hh a m).mpr hm).1
    by_contra hs
    simp [hs] at h₀
  · intro hs
    classical
    refine ⟨Nat.find hs, (hh a _).mp ⟨(key _ _).mpr ?_, fun j hj => ⟨0, (key _ _).mpr ?_⟩⟩⟩
    · simp [Nat.find_spec hs]
    · simp [Nat.find_min hs hj]

/-- **The oracle algebra `K₁^Z` is numerical.** -/
theorem isNumerical (Z : Set ℕ) : Relative.IsNumerical (algebra Z).absolute := by
  have hu : ∀ n, (algebra Z).app (iterAt (algebra Z).absolute 0 cSucc)
      (numeral (algebra Z).absolute n) = Part.some n := fun n => by
    refine (app_iterAt (algebra Z).absolute 0 cSucc n).trans ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterPart, ih, Part.bind_some]
      exact app_eq_some.mpr ((eval_succ ..).mpr rfl)
  obtain ⟨q, hq⟩ := exists_code (totalIn_numeral (Z := Z))
  obtain ⟨c, hc⟩ := exists_accept hu
  obtain ⟨h, hh⟩ := exists_halt (Z := Z)
  exact ⟨⟨q, trivial, hq⟩, ⟨_, trivial, hu⟩, ⟨c, trivial, hc⟩, ⟨h, trivial, hh⟩⟩

end Numerical

/-- **The model principles hold in the oracle realizability topos `RT(K₁^Z, K₁^Z)`.** -/
theorem modelPrinciples (Z : Set ℕ) :
    ModelPrinciples truthRepresentation (Relative.sigmaTruth.{0, v} (algebra Z).absolute)
      (Relative.modelNumerals.{0, v} (algebra Z).absolute) :=
  (isNumerical Z).modelPrinciples

end EffectiveDomainTheory.Oracle
