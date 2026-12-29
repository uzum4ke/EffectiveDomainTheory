import EffectiveDomainTheory.Semidecidability.OracleAlgebra
import EffectiveDomainTheory.PartialFunctions.RelativeEnumeration

/-!
# Algebras presenting the recursive functions are numerical (§3.1 and §35)

`Oracle.Presents a Z` says that the algebra `a` on `ℕ` presents the partial functions recursive in
`Z`: each of them has an index, and application is one of them. Nothing is said about the numbering.
Such an algebra is numerical (`Oracle.Presents.isNumerical`): a numeral can be computed from a number
and read back, and a stream of bits can be searched. The cases are `Oracle.algebra Z`
(`Oracle.isNumerical`) and `K₁` with the numbering `φ_e` of the universal register interpreter
(Construction 3.6, `Registers.isNumerical` in `RegisterAlgebra`).

* `Oracle.watch Z s j` runs the machine from `s` for `j` steps and stops at a halting state. Its
  tag is `0` at some stage exactly when the machine halts (`Oracle.exists_watch_iff`). This gives
  the stream that accepts halting.
* `numeral` is primitive recursive, and a numeral is read by iterating the successor.
* A stream is searched by minimization, which diverges when there is no hit.

The model principles in `RT(K₁^Z, K₁^Z)`, which follow, are an extension (`OracleModels`).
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

/-! ## Algebras which present the functions recursive in `Z` -/

/-- An algebra on `ℕ` **presents the partial functions recursive in `Z`**: each of them has an index,
and application is one of them. The numbering is left open. -/
structure Presents (a : PartialCombinatoryAlgebra ℕ) (Z : Set ℕ) : Prop where
  /-- Every partial function recursive in `Z` has an index. -/
  index : ∀ {F : ℕ → ℕ → Prop}, PartrecIn Z F → ∃ e, ∀ n m, F n m ↔ m ∈ a.app e n
  /-- Application is recursive in `Z`. -/
  universal : PartrecIn Z fun x m => m ∈ a.app (fstN x) (sndN x)

namespace Presents

variable {a : PartialCombinatoryAlgebra ℕ} (h : Presents a Z)
include h

theorem exists_code {f : ℕ → ℕ} (hf : TotalIn Z f) : ∃ e, ∀ n, a.app e n = Part.some (f n) := by
  obtain ⟨e, he⟩ := h.index hf
  exact ⟨e, fun n => Part.eq_some_iff.mpr ((he n _).mp rfl)⟩

theorem partrecIn_app (e : ℕ) : PartrecIn Z fun n m => m ∈ a.app e n :=
  (PartrecIn.comp h.universal (TotalIn.mkPair (.const e) .id)).congr fun n m => by simp

theorem totalIn_of_code {f : ℕ → ℕ} {e : ℕ} (he : ∀ n, a.app e n = Part.some (f n)) :
    TotalIn Z f :=
  (h.partrecIn_app e).congr fun n m => by rw [he, Part.mem_some_iff]

/-- Coded pairing, as a curried program. -/
theorem exists_pairing : ∃ q, ∀ x y,
    (a.app q x).bind (fun g => a.app g y) = Part.some (Nat.pair x y) := by
  obtain ⟨t, ht⟩ := h.index (.pair (h.partrecIn_app a.first) (h.partrecIn_app a.second))
  refine ⟨a.curryPair t, fun x y => ?_⟩
  rw [a.app_curryPair, Part.bind_some, a.app_curryPairAt]
  exact Part.eq_some_iff.mpr ((ht _ _).mp ⟨x, y, by simp, by simp, rfl⟩)

theorem totalIn_numeral : TotalIn Z fun n => numeral a.absolute n := by
  have hs : TotalIn Z fun x => a.pair a.falsehood x :=
    h.totalIn_of_code (e := succCode a.absolute) fun x => app_succCode a.absolute x
  have k := (TotalIn.prec (.const a.identity)
    (hs.comp (TotalIn.comp .right .right))).comp (.mkPair (.const 0) .id)
  refine k.congr fun n m => ?_
  have e : ∀ n : ℕ, (Nat.rec a.identity (fun _ i => a.pair a.falsehood i) n : ℕ) =
      numeral a.absolute n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (a.pair a.falsehood) ih
  simp only [sndN_pair]
  rw [e]

omit h in
variable (a) in
/-- The bit at stage `j` of the stopped machine for the code `U` on `x`, for `n = ⟨x, j⟩`. -/
private def haltBit (Z : Set ℕ) (U n : ℕ) : ℕ :=
  if fstN (watch Z (go (evS U (fstN n) 0)) (sndN n)) = 0 then a.k else a.falsehood

omit h in
private theorem totalIn_haltBit (U : ℕ) : TotalIn Z (haltBit a Z U) := by
  have h₃ : TotalIn Z fun n => go (evS U (fstN n) 0) :=
    .mkPair (.const 1) (.mkPair (.const 0) (.mkPair (.const U) (.mkPair .left (.const 0))))
  exact .cond (TotalIn.comp .left (totalIn_watch h₃ .right)) (.const _) (.const _)

omit h in
/-- `t · ⟨⟨e, x⟩, u · y⟩`, with `e`, `x`, `y` the variables `0`, `1`, `2`. -/
private def acceptTerm (t q u : ℕ) : Term ℕ (Fin 3) :=
  .app (.atom t) (.app (.app (.atom q) (.app (.app (.atom q) (.var 0)) (.var 1)))
    (.app (.atom u) (.var 2)))

private theorem exists_accept {u : ℕ} (hu : ∀ n, a.app u (numeral a.absolute n) = Part.some n) :
    ∃ c, ∀ e x, ∃ (d : ℕ) (s : ℕ → Bool), d ∈ app₂ a.absolute c e x ∧
      StreamName a.absolute d s ∧ ((∃ j, s j = true) ↔ (a.app e x).Dom) := by
  obtain ⟨U, hU⟩ := (partrecIn_iff _).mp h.universal
  obtain ⟨t, ht⟩ := h.exists_code (totalIn_haltBit (a := a) (Z := Z) U)
  obtain ⟨q, hq⟩ := h.exists_pairing
  refine ⟨a.abstract 0 (fun _ => a.k) (a.abstractTerm 1 (a.abstractTerm 2 (acceptTerm t q u))),
    fun e x => ⟨a.abstract 2 (Function.update (Function.update (fun _ => a.k) 0 e) 1 x)
      (acceptTerm t q u),
      fun j => decide (fstN (watch Z (go (evS U (Nat.pair e x) 0)) j) = 0), ?_, ?_, ?_⟩⟩
  · simp [app₂, a.app_abstract]
  · intro j
    have k : a.app (a.abstract 2 (Function.update (Function.update (fun _ => a.k) 0 e) 1 x)
        (acceptTerm t q u)) (numeral a.absolute j) =
          Part.some (haltBit a Z U (Nat.pair (Nat.pair e x) j)) := by
      simp [acceptTerm, a.app_abstract, PartialCombinatoryAlgebra.evaluate, hu, hq, ht]
    rw [k]
    congr 1
    simp only [haltBit, fstN_pair, sndN_pair]
    split <;> rename_i hj <;> simp [hj]
  · simp only [decide_eq_true_eq]
    rw [← app_dom_iff, Part.dom_iff_mem, Part.dom_iff_mem]
    exact exists_congr fun m => (hU (Nat.pair e x) m).symm.trans (by simp)

/-- `z ↦ b · 0 · 1`, where `b` is the bit at the numeral `z₂` of the stream named `z₁`: it is `0`
for a hit and `1` otherwise. -/
private theorem partrecIn_miss : PartrecIn Z fun z m => m ∈
    (a.app (fstN z) (numeral a.absolute (sndN z))).bind fun b => app₂ a.absolute b 0 1 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ b, a.app c b = app₂ a.absolute b 0 1 :=
    ⟨a.abstract (0 : Fin 1) (fun _ => a.k) (.app (.app (.var 0) (.atom 0)) (.atom 1)), fun b => by
      simp [a.app_abstract, PartialCombinatoryAlgebra.evaluate, app₂]⟩
  have h₂ : PartrecIn Z fun z m => m ∈ a.app (fstN z) (numeral a.absolute (sndN z)) :=
    (PartrecIn.comp h.universal (TotalIn.mkPair .left (h.totalIn_numeral.comp .right))).congr
      fun z m => by simp
  refine (PartrecIn.comp (h.partrecIn_app c) h₂).congr fun z m => ?_
  simp only [Part.mem_bind_iff, hc]

private theorem exists_halt : ∃ r, ∀ (n : ℕ) (s : ℕ → Bool), StreamName a.absolute n s →
    ((a.app r n).Dom ↔ ∃ j, s j = true) := by
  obtain ⟨r, hr⟩ := h.index (PartrecIn.rfind h.partrecIn_miss)
  refine ⟨r, fun d s hd => ?_⟩
  have key : ∀ n m, (m ∈ (a.app (fstN (Nat.pair d n))
      (numeral a.absolute (sndN (Nat.pair d n)))).bind fun b => app₂ a.absolute b 0 1) ↔
        m = if s n then 0 else 1 := fun n m => by
    rw [fstN_pair, sndN_pair, hd n, Part.bind_some, app₂_bit, Part.mem_some_iff]
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h₀ := (key m 0).mp ((hr d m).mpr hm).1
    by_contra hs
    simp [hs] at h₀
  · intro hs
    classical
    refine ⟨Nat.find hs, (hr d _).mp ⟨(key _ _).mpr ?_, fun j hj => ⟨0, (key _ _).mpr ?_⟩⟩⟩
    · simp [Nat.find_spec hs]
    · simp [Nat.find_min hs hj]

/-- **An algebra presenting the partial functions recursive in `Z` is numerical.** -/
theorem isNumerical : Relative.IsNumerical a.absolute := by
  obtain ⟨t, ht⟩ := h.exists_code .succ
  have hu : ∀ n, a.app (iterAt a.absolute 0 t) (numeral a.absolute n) = Part.some n := fun n => by
    refine (app_iterAt a.absolute 0 t n).trans ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterPart, ih, Part.bind_some]
      exact ht n
  obtain ⟨q, hq⟩ := h.exists_code h.totalIn_numeral
  obtain ⟨c, hc⟩ := h.exists_accept hu
  obtain ⟨r, hr⟩ := h.exists_halt
  exact ⟨⟨q, trivial, hq⟩, ⟨_, trivial, hu⟩, ⟨c, trivial, hc⟩, ⟨r, trivial, hr⟩⟩

end Presents

/-! ## `K₁^Z` is numerical -/

/-- The oracle algebra presents the partial functions recursive in `Z`. -/
theorem presents_algebra (Z : Set ℕ) : Presents (algebra Z) Z where
  index hF := (partrecIn_iff _).mp hF
  universal := (partrecIn_eval universal).congr fun w m => by
    conv_lhs => rw [← pair_fst_snd w]
    exact (eval_universal _ _ _).trans mem_app.symm

/-- **The oracle algebra `K₁^Z` is numerical.** -/
theorem isNumerical (Z : Set ℕ) : Relative.IsNumerical (algebra Z).absolute :=
  (presents_algebra Z).isNumerical

end EffectiveDomainTheory.Oracle
