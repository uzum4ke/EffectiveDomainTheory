import EffectiveDomainTheory.Semidecidability.OracleAlgebra

/-!
# Kleene's second algebra `K₂` and its recursive sub-algebra (Part I, §C.2.1)

This file is an extension: the manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

Elements are total functions `ℕ → ℕ`. The `n`th output of `α · β` is found by searching the finite
prefixes of `β` for the first positive value of `α(⟨n, β ↾ k⟩)` and subtracting one. Application is
defined as an element of `ℕ^ℕ` when this search succeeds for every `n`.

* `restrict β k`: the code of the prefix `β ↾ k`, with `restrict_eq_iff`: the coding of finite
  sequences is injective.
* `Out`, `app`, `mem_app`, `app_dom_iff`: application.
* `Closure`: the closure properties used to program total functionals. `Approx P`: functionals with
  one more argument in `ℕ^ℕ`, computed from its finite prefixes by a functional in `P`.
  `Closure.approx`: **the closure properties are inherited**, and the new argument may be queried.
  Hence composites, pairs and primitive recursions of functionals have codes.
* `Closure.sValue`: the functional `S(a, b)`, with `app_sValue : S(a, b) · c ≃ (a · c) · (b · c)`,
  **with equal domains**: coordinate `n` is returned only after the first `n + 1` coordinates of
  `a · c` and of `b · c`.
* `algebra`: the PCA `K₂`. `Rec.app`: the total recursive functions are closed under defined
  application. `kleeneVesley`: **the relative pair `(K₂rec, K₂)`**, whose combinators are recursive
  and act on all of `K₂`. `kleeneVesley_proper`: some ambient name is not recursive.

Recursive functions are those of `Oracle.PartrecIn`, without oracle. No computability library is
used.
-/

noncomputable section

namespace EffectiveDomainTheory.FunctionAlgebra

open EffectiveTopos.Computability
open Oracle

/-! ## Recursive functions -/

/-- The total recursive functions. -/
abbrev Rec (f : ℕ → ℕ) : Prop := TotalIn ∅ f

namespace Rec

variable {f g : ℕ → ℕ}

theorem fst : Rec fstN := .left

theorem snd : Rec sndN := .right

theorem succ (hf : Rec f) : Rec fun n => f n + 1 := TotalIn.comp .succ hf

theorem sub (hf : Rec f) (hg : Rec g) : Rec fun n => f n - g n := by
  have h : Rec fun x => fstN x - sndN x :=
    (TotalIn.prec TotalIn.id (TotalIn.pred (snd.comp snd))).congr fun n m => by
      have e : ∀ a k : ℕ, (Nat.rec a (fun k i => sndN (sndN (Nat.pair a (Nat.pair k i))) - 1) k :
          ℕ) = a - k := fun a k => by
        induction k with
        | zero => rfl
        | succ k ih => simp only [sndN_pair] at ih ⊢; omega
      beta_reduce
      rw [e]
  exact (h.comp (TotalIn.mkPair hf hg)).congr fun n m => by simp

end Rec

/-! ## Finite prefixes -/

/-- The entries of a prefix. -/
def entries (β : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.pair (entries β k) (β k)

/-- The code of the prefix `β ↾ k`: its length and its entries. -/
def restrict (β : ℕ → ℕ) (k : ℕ) : ℕ := Nat.pair k (entries β k)

theorem entries_eq_iff {β β' : ℕ → ℕ} {k : ℕ} :
    entries β k = entries β' k ↔ ∀ i < k, β i = β' i := by
  induction k with
  | zero => exact ⟨fun _ i hi => absurd hi (by omega), fun _ => rfl⟩
  | succ k ih =>
    rw [entries, entries, Nat.pair_eq_pair, ih]
    exact ⟨fun h i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h.1 i) fun e => e ▸ h.2,
      fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩⟩

/-- **The coding of finite sequences is injective.** -/
theorem restrict_eq_iff {β β' : ℕ → ℕ} {k k' : ℕ} :
    restrict β k = restrict β' k' ↔ k = k' ∧ ∀ i < k, β i = β' i := by
  rw [restrict, restrict, Nat.pair_eq_pair]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, entries_eq_iff.mp h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, entries_eq_iff.mpr h⟩

theorem restrict_mono {β β' : ℕ → ℕ} {k j : ℕ} (h : restrict β k = restrict β' k) (hj : j ≤ k) :
    restrict β j = restrict β' j :=
  restrict_eq_iff.mpr ⟨rfl, fun i hi => (restrict_eq_iff.mp h).2 i (by omega)⟩

/-- Remove the last `m` entries. -/
def drop (d m : ℕ) : ℕ := Nat.rec d (fun _ i => fstN i) m

theorem drop_entries (β : ℕ → ℕ) (m k : ℕ) : drop (entries β (k + m)) m = entries β k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    change fstN (drop (entries β (k + (m + 1))) m) = _
    rw [show k + (m + 1) = k + 1 + m by omega, ih, entries, fstN_pair]

/-- The prefix of length `j` of a coded sequence. -/
def cut (u j : ℕ) : ℕ := Nat.pair j (drop (sndN u) (fstN u - j))

theorem cut_restrict (β : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    cut (restrict β k) j = restrict β j := by
  rw [cut, restrict, sndN_pair, fstN_pair, restrict]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, drop_entries]

/-- The entry at position `x` of a coded sequence, plus one, and zero beyond its length. -/
def look (x u : ℕ) : ℕ := if x + 1 - fstN u = 0 then sndN (sndN (cut u (x + 1))) + 1 else 0

theorem look_restrict (β : ℕ → ℕ) (x k : ℕ) :
    look x (restrict β k) = if x < k then β x + 1 else 0 := by
  have hk : fstN (restrict β k) = k := by rw [restrict, fstN_pair]
  by_cases h : x < k
  · rw [look, hk, ite_eq_left (by omega), ite_eq_left h, cut_restrict β h, restrict, sndN_pair,
      entries, sndN_pair]
  · rw [look, hk, ite_eq_right (by omega), ite_eq_right h]

/-! ## Application -/

/-- The `n`th output of `α · β` is `y`: the first positive value on the prefixes of `β` is
`y + 1`. -/
def Out (α β : ℕ → ℕ) (n y : ℕ) : Prop :=
  ∃ k, α (Nat.pair n (restrict β k)) = y + 1 ∧ ∀ j < k, α (Nat.pair n (restrict β j)) = 0

theorem Out.unique {α β : ℕ → ℕ} {n y y' : ℕ} (h : Out α β n y) (h' : Out α β n y') : y = y' := by
  obtain ⟨k, e, m⟩ := h
  obtain ⟨k', e', m'⟩ := h'
  rcases Nat.lt_trichotomy k k' with l | rfl | l
  · rw [m' k l] at e; omega
  · omega
  · rw [m k' l] at e'; omega

/-- **Application of `K₂`**, defined when every output coordinate is. -/
def app (α β : ℕ → ℕ) : Part (ℕ → ℕ) := ⟨∀ n, ∃ y, Out α β n y, fun h n => (h n).choose⟩

theorem mem_app {α β γ : ℕ → ℕ} : γ ∈ app α β ↔ ∀ n, Out α β n (γ n) := by
  constructor
  · rintro ⟨h, rfl⟩ n
    exact (h n).choose_spec
  · exact fun h => ⟨fun n => ⟨_, h n⟩,
      funext fun n => (Exists.choose_spec _ : Out α β n _).unique (h n)⟩

theorem app_eq_some {α β γ : ℕ → ℕ} : app α β = Part.some γ ↔ ∀ n, Out α β n (γ n) := by
  rw [Part.eq_some_iff, mem_app]

theorem exists_out_iff {α β : ℕ → ℕ} {n : ℕ} :
    (∃ y, Out α β n y) ↔ ∃ k, 0 < α (Nat.pair n (restrict β k)) := by
  constructor
  · rintro ⟨y, k, e, -⟩
    exact ⟨k, by omega⟩
  · intro h
    classical
    refine ⟨α (Nat.pair n (restrict β (Nat.find h))) - 1, Nat.find h, ?_, fun j hj => ?_⟩
    · have := Nat.find_spec h; omega
    · have := Nat.find_min h hj; omega

/-- **Definedness of application**: the search succeeds at every output coordinate. -/
theorem app_dom_iff {α β : ℕ → ℕ} :
    (app α β).Dom ↔ ∀ n, ∃ k, 0 < α (Nat.pair n (restrict β k)) :=
  forall_congr' fun _ => exists_out_iff

/-- When all positive values agree, any of them is the output. -/
theorem out_of_sound {α β : ℕ → ℕ} {n y : ℕ}
    (hs : ∀ k z, α (Nat.pair n (restrict β k)) = z + 1 → z = y)
    (he : ∃ k, 0 < α (Nat.pair n (restrict β k))) : Out α β n y := by
  obtain ⟨z, h⟩ := exists_out_iff.mpr he
  obtain ⟨k, e, _⟩ := id h
  exact hs k z e ▸ h

/-! ## First positive values -/

/-- The first positive value among `q 0, …, q (m - 1)`, and zero when there is none. -/
def first (q : ℕ → ℕ) (m : ℕ) : ℕ := Nat.rec 0 (fun j r => if r = 0 then q j else r) m

theorem first_succ (q : ℕ → ℕ) (m : ℕ) :
    first q (m + 1) = if first q m = 0 then q m else first q m := rfl

theorem first_eq_zero {q : ℕ → ℕ} {m : ℕ} : first q m = 0 ↔ ∀ j < m, q j = 0 := by
  induction m with
  | zero => exact ⟨fun _ j hj => absurd hj (by omega), fun _ => rfl⟩
  | succ m ih =>
    rw [first_succ]
    by_cases h : first q m = 0
    · rw [ite_eq_left h]
      exact ⟨fun e j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ih.mp h j) fun k => k ▸ e,
        fun e => e m (by omega)⟩
    · rw [ite_eq_right h]
      exact ⟨fun e => absurd e h, fun e => ih.mpr fun j hj => e j (by omega)⟩

theorem first_eq_succ {q : ℕ → ℕ} {m y : ℕ} :
    first q m = y + 1 ↔ ∃ j < m, q j = y + 1 ∧ ∀ i < j, q i = 0 := by
  induction m with
  | zero => exact ⟨fun h => absurd h (by simp [first]), fun ⟨j, hj, _⟩ => absurd hj (by omega)⟩
  | succ m ih =>
    rw [first_succ]
    by_cases h : first q m = 0
    · rw [ite_eq_left h]
      constructor
      · exact fun e => ⟨m, by omega, e, first_eq_zero.mp h⟩
      · rintro ⟨j, hj, e, _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l | rfl
        · rw [first_eq_zero.mp h j l] at e; omega
        · exact e
    · rw [ite_eq_right h, ih]
      constructor
      · rintro ⟨j, hj, e⟩
        exact ⟨j, by omega, e⟩
      · rintro ⟨j, hj, e, l⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with k | rfl
        · exact ⟨j, k, e, l⟩
        · exact absurd (first_eq_zero.mpr l) h

theorem first_congr {q q' : ℕ → ℕ} {m : ℕ} (h : ∀ j < m, q j = q' j) : first q m = first q' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [first_succ, first_succ, ih fun j hj => h j (by omega), h m (by omega)]

/-- The output of `a` at coordinate `i` on a coded prefix, plus one, and zero when the prefix does
not determine it. -/
def val (a : ℕ → ℕ) (u i : ℕ) : ℕ := first (fun j => a (Nat.pair i (cut u j))) (fstN u + 1)

variable {a b c β : ℕ → ℕ}

theorem val_restrict (a β : ℕ → ℕ) (k i : ℕ) : val a (restrict β k) i =
    first (fun j => a (Nat.pair i (restrict β j))) (k + 1) := by
  rw [val, show fstN (restrict β k) = k by rw [restrict, fstN_pair]]
  exact first_congr fun j hj => by rw [cut_restrict β (by omega)]

theorem out_of_val {k i y : ℕ} (h : val a (restrict β k) i = y + 1) : Out a β i y := by
  rw [val_restrict, first_eq_succ] at h
  obtain ⟨j, _, h⟩ := h
  exact ⟨j, h⟩

theorem Out.val {i y : ℕ} (h : Out a β i y) :
    ∃ K, ∀ k ≥ K, val a (restrict β k) i = y + 1 := by
  obtain ⟨j, h⟩ := h
  exact ⟨j, fun k hk => by rw [val_restrict, first_eq_succ]; exact ⟨j, by omega, h⟩⟩

theorem Out.eq_of_val {i y : ℕ} (h : Out a β i y) {k : ℕ}
    (hk : FunctionAlgebra.val a (restrict β k) i ≠ 0) :
    FunctionAlgebra.val a (restrict β k) i = y + 1 := by
  obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hz, (out_of_val hz).unique h]

/-! ## Total functionals -/

/-- Closure properties for programming total functionals with arguments in `X`. -/
structure Closure {X : Type} (P : (X → ℕ → ℕ) → Prop) : Prop where
  total {f : ℕ → ℕ} : Rec f → P fun _ => f
  comp {Φ Ψ} : P Φ → P Ψ → P fun a x => Φ a (Ψ a x)
  pair {Φ Ψ} : P Φ → P Ψ → P fun a x => Nat.pair (Φ a x) (Ψ a x)
  prec {Φ Ψ} : P Φ → P Ψ → P fun a x => Nat.rec (Φ a (fstN x))
    (fun k i => Ψ a (Nat.pair (fstN x) (Nat.pair k i))) (sndN x)

/-- The functionals without arguments: the recursive functions. -/
def Plain (Φ : Unit → ℕ → ℕ) : Prop := Rec (Φ ())

theorem plain_closure : Closure Plain where
  total h := h
  comp := TotalIn.comp
  pair := TotalIn.mkPair
  prec := TotalIn.prec

namespace Closure

variable {X : Type} {P : (X → ℕ → ℕ) → Prop} (hP : Closure P) {Φ Ψ Θ : X → ℕ → ℕ}

omit hP in
theorem congr' (_ : Closure P) (h : P Φ) (e : ∀ a x, Φ a x = Ψ a x) : P Ψ := by
  obtain rfl : Φ = Ψ := funext fun a => funext (e a)
  exact h

include hP

theorem const (m : ℕ) : P fun _ _ => m := hP.total (TotalIn.const m)

theorem id : P fun _ x => x := hP.total TotalIn.id

theorem apply {f : ℕ → ℕ} (hf : Rec f) (h : P Φ) : P fun a x => f (Φ a x) := hP.comp (hP.total hf) h

theorem fst (h : P Φ) : P fun a x => fstN (Φ a x) := hP.apply .fst h

theorem snd (h : P Φ) : P fun a x => sndN (Φ a x) := hP.apply .snd h

theorem succ (h : P Φ) : P fun a x => Φ a x + 1 := hP.apply (.succ TotalIn.id) h

theorem pred (h : P Φ) : P fun a x => Φ a x - 1 := hP.apply (TotalIn.pred TotalIn.id) h

theorem sub (h : P Φ) (k : P Ψ) : P fun a x => Φ a x - Ψ a x :=
  hP.congr' (hP.apply (Rec.fst.sub Rec.snd) (hP.pair h k)) fun a x => by simp

theorem cond (t : P Θ) (h : P Φ) (k : P Ψ) :
    P fun a x => if Θ a x = 0 then Φ a x else Ψ a x :=
  hP.congr' (hP.apply (TotalIn.cond Rec.fst (Rec.fst.comp Rec.snd) (Rec.snd.comp Rec.snd))
    (hP.pair t (hP.pair h k))) fun a x => by simp

/-- Recursion with a parameter. -/
theorem recursion {N : X → ℕ → ℕ} {z : X → ℕ → ℕ} {s : X → ℕ → ℕ → ℕ → ℕ} (hz : P z)
    (hs : P fun a y => s a (fstN y) (fstN (sndN y)) (sndN (sndN y))) (hN : P N) :
    P fun a x => Nat.rec (z a x) (fun k i => s a x k i) (N a x) :=
  hP.congr' (hP.comp (hP.prec hz hs) (hP.pair hP.id hN)) fun a x => by simp

theorem first {q : X → ℕ → ℕ → ℕ} {N : X → ℕ → ℕ} (hq : P fun a y => q a (fstN y) (sndN y))
    (hN : P N) : P fun a x => first (q a x) (N a x) :=
  hP.recursion (s := fun a x j r => if r = 0 then q a x j else r) (hP.const 0)
    (hP.cond (hP.snd (hP.snd hP.id))
      (hP.congr' (hP.comp hq (hP.pair (hP.fst hP.id) (hP.fst (hP.snd hP.id)))) fun a y => by simp)
      (hP.snd (hP.snd hP.id))) hN

theorem cut (h : P Φ) (k : P Ψ) : P fun a x => cut (Φ a x) (Ψ a x) := by
  refine hP.pair k ?_
  exact hP.recursion (s := fun _ _ _ i => fstN i) (hP.snd h) (hP.fst (hP.snd (hP.snd hP.id)))
    (hP.sub (hP.fst h) k)

theorem look (h : P Φ) (k : P Ψ) : P fun a x => look (Φ a x) (Ψ a x) :=
  hP.cond (hP.sub (hP.succ h) (hP.fst k)) (hP.succ (hP.snd (hP.snd (hP.cut k (hP.succ h)))))
    (hP.const 0)

theorem val {A : X → ℕ → ℕ} (hA : P A) (h : P Φ) (k : P Ψ) :
    P fun a x => val (A a) (Φ a x) (Ψ a x) := by
  refine hP.first (q := fun a x j => A a (Nat.pair (Ψ a x) (FunctionAlgebra.cut (Φ a x) j)))
    (hP.comp hA (hP.pair (hP.comp k (hP.fst hP.id))
      (hP.cut (hP.comp h (hP.fst hP.id)) (hP.snd hP.id)))) (hP.succ (hP.fst h))

end Closure

/-! ## Functionals computed from finite prefixes -/

/-- `A` computes the function `f` from the prefixes of `β`: every positive value at `⟨x, β ↾ k⟩` is
`f x + 1`, and the values at long prefixes are semidecidable. -/
structure Computes (A β f : ℕ → ℕ) : Prop where
  sound : ∀ x k, A (Nat.pair x (restrict β k)) ≠ 0 → A (Nat.pair x (restrict β k)) = f x + 1
  complete : ∀ x, ∃ K, ∀ k ≥ K, A (Nat.pair x (restrict β k)) ≠ 0

/-- A code that computes `f` from the prefixes of `β` gives `f` on `β`. -/
theorem Computes.app {A f : ℕ → ℕ} (h : Computes A β f) : app A β = Part.some f :=
  app_eq_some.mpr fun x => out_of_sound
    (fun k z e => by have := h.sound x k (by omega); omega) <| by
      obtain ⟨K, hK⟩ := h.complete x
      exact ⟨K, Nat.pos_of_ne_zero (hK K le_rfl)⟩

/-- Primitive recursion on values known from a prefix `u`. -/
def partialRec (A B : ℕ → ℕ) (x u m : ℕ) : ℕ := Nat.rec (A (Nat.pair x u))
  (fun k i => if i = 0 then 0 else B (Nat.pair (Nat.pair x (Nat.pair k (i - 1))) u)) m

theorem partialRec_succ (A B : ℕ → ℕ) (x u m : ℕ) : partialRec A B x u (m + 1) =
    if partialRec A B x u m = 0 then 0 else
      B (Nat.pair (Nat.pair x (Nat.pair m (partialRec A B x u m - 1))) u) := rfl

theorem partialRec_sound {A B f g : ℕ → ℕ} (hA : Computes A β f) (hB : Computes B β g)
    (x k m : ℕ) : partialRec A B x (restrict β k) m ≠ 0 → partialRec A B x (restrict β k) m =
      Nat.rec (f x) (fun k i => g (Nat.pair x (Nat.pair k i))) m + 1 := by
  induction m with
  | zero => exact hA.sound x k
  | succ m ih =>
    intro h
    rw [partialRec_succ] at h ⊢
    by_cases e : partialRec A B x (restrict β k) m = 0
    · exact absurd (ite_eq_left e) h
    · rw [ite_eq_right e, ih e, Nat.add_sub_cancel] at h ⊢
      exact hB.sound _ k h

theorem partialRec_complete {A B f g : ℕ → ℕ} (hA : Computes A β f) (hB : Computes B β g)
    (x m : ℕ) : ∃ K, ∀ k ≥ K, partialRec A B x (restrict β k) m ≠ 0 := by
  induction m with
  | zero => exact hA.complete x
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := hB.complete (Nat.pair x (Nat.pair m
      (Nat.rec (f x) (fun k i => g (Nat.pair x (Nat.pair k i))) m)))
    refine ⟨max K K', fun k hk => ?_⟩
    have e := hK k (by omega)
    rw [partialRec_succ, ite_eq_right e, partialRec_sound hA hB x k m e, Nat.add_sub_cancel]
    exact hK' k (by omega)

/-- The functionals with one more argument, computed from its finite prefixes by `P`. -/
def Approx {X : Type} (P : (X → ℕ → ℕ) → Prop) (Φ : X × (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∃ A, P A ∧ ∀ a β, Computes (A a) β (Φ (a, β))

namespace Closure

variable {X : Type} {P : (X → ℕ → ℕ) → Prop} (hP : Closure P)

include hP

/-- Functionals that ignore the new argument. -/
theorem lift {Φ : X → ℕ → ℕ} (h : P Φ) : Approx P fun z x => Φ z.1 x :=
  ⟨fun a y => Φ a (fstN y) + 1, hP.succ (hP.comp h (hP.fst hP.id)), fun a β =>
    ⟨fun x k _ => by simp, fun x => ⟨0, fun k _ => by simp⟩⟩⟩

/-- The new argument may be queried. -/
theorem query : Approx P fun z x => z.2 x :=
  ⟨fun _ y => FunctionAlgebra.look (fstN y) (sndN y), hP.look (hP.fst hP.id) (hP.snd hP.id),
    fun a β => ⟨fun x k h => by
      simp only [fstN_pair, sndN_pair, look_restrict] at h ⊢
      by_cases l : x < k
      · rw [ite_eq_left l]
      · exact absurd (ite_eq_right l) h, fun x => ⟨x + 1, fun k hk => by
      simp only [fstN_pair, sndN_pair, look_restrict]
      rw [ite_eq_left (by omega)]
      omega⟩⟩⟩

/-- **Functionals computed from finite prefixes are closed under composition, pairing and primitive
recursion.** -/
theorem approx : Closure (Approx P) where
  total h := hP.lift (hP.total h)
  comp := by
    rintro Φ Ψ ⟨A, hA, cA⟩ ⟨B, hB, cB⟩
    refine ⟨fun a y => if B a y = 0 then 0 else A a (Nat.pair (B a y - 1) (sndN y)),
      hP.cond hB (hP.const 0) (hP.comp hA (hP.pair (hP.pred hB) (hP.snd hP.id))), fun a β =>
        ⟨fun x k h => ?_, fun x => ?_⟩⟩
    · beta_reduce at h ⊢
      by_cases e : B a (Nat.pair x (restrict β k)) = 0
      · exact absurd (ite_eq_left e) h
      · rw [ite_eq_right e] at h ⊢
        rw [(cB a β).sound x k e, Nat.add_sub_cancel, sndN_pair] at h ⊢
        exact (cA a β).sound _ k h
    · obtain ⟨K, hK⟩ := (cB a β).complete x
      obtain ⟨K', hK'⟩ := (cA a β).complete (Ψ (a, β) x)
      refine ⟨max K K', fun k hk => ?_⟩
      have e := hK k (by omega)
      beta_reduce
      rw [ite_eq_right e, (cB a β).sound x k e, Nat.add_sub_cancel, sndN_pair]
      exact hK' k (by omega)
  pair := by
    rintro Φ Ψ ⟨A, hA, cA⟩ ⟨B, hB, cB⟩
    refine ⟨fun a y => if A a y = 0 then 0 else if B a y = 0 then 0 else
      Nat.pair (A a y - 1) (B a y - 1) + 1, hP.cond hA (hP.const 0) (hP.cond hB (hP.const 0)
        (hP.succ (hP.pair (hP.pred hA) (hP.pred hB)))), fun a β => ⟨fun x k h => ?_, fun x => ?_⟩⟩
    · beta_reduce at h ⊢
      by_cases e : A a (Nat.pair x (restrict β k)) = 0
      · exact absurd (ite_eq_left e) h
      · rw [ite_eq_right e] at h ⊢
        by_cases e' : B a (Nat.pair x (restrict β k)) = 0
        · exact absurd (ite_eq_left e') h
        · rw [ite_eq_right e', (cA a β).sound x k e, (cB a β).sound x k e', Nat.add_sub_cancel,
            Nat.add_sub_cancel]
    · obtain ⟨K, hK⟩ := (cA a β).complete x
      obtain ⟨K', hK'⟩ := (cB a β).complete x
      refine ⟨max K K', fun k hk => ?_⟩
      beta_reduce
      rw [ite_eq_right (hK k (by omega)), ite_eq_right (hK' k (by omega))]
      omega
  prec := by
    rintro Φ Ψ ⟨A, hA, cA⟩ ⟨B, hB, cB⟩
    have hR : P fun a y => partialRec (A a) (B a) (fstN (fstN y)) (sndN y) (sndN (fstN y)) := by
      refine hP.recursion (s := fun a y k i => if i = 0 then 0 else
        B a (Nat.pair (Nat.pair (fstN (fstN y)) (Nat.pair k (i - 1))) (sndN y)))
          (hP.comp hA (hP.pair (hP.fst (hP.fst hP.id)) (hP.snd hP.id))) ?_
            (hP.snd (hP.fst hP.id))
      exact hP.cond (hP.snd (hP.snd hP.id)) (hP.const 0) (hP.comp hB (hP.pair
        (hP.pair (hP.fst (hP.fst (hP.fst hP.id))) (hP.pair (hP.fst (hP.snd hP.id))
          (hP.pred (hP.snd (hP.snd hP.id))))) (hP.snd (hP.fst hP.id))))
    refine ⟨_, hR, fun a β => ⟨fun x k h => ?_, fun x => ?_⟩⟩
    · simp only [fstN_pair, sndN_pair] at h ⊢
      exact partialRec_sound (cA a β) (cB a β) _ k _ h
    · obtain ⟨K, hK⟩ := partialRec_complete (cA a β) (cB a β) (fstN x) (sndN x)
      exact ⟨K, fun k hk => by simpa only [fstN_pair, sndN_pair] using hK k hk⟩

end Closure

/-! ## The combinators -/

/-- The entries of `b · c` known from the prefix `w` of `c`. -/
def outputs (b : ℕ → ℕ) (w J : ℕ) : ℕ := Nat.rec 0 (fun j d => Nat.pair d (val b w j - 1)) J

/-- The computation of `(a · c) · (b · c)` at `n` on the prefix of length `J` of `b · c`: one when
more of `c` is needed, zero when the search continues. -/
def stage (a b : ℕ → ℕ) (n w J : ℕ) : ℕ :=
  if val a w (Nat.pair n (Nat.pair J (outputs b w J))) = 0 then 1
  else if val a w (Nat.pair n (Nat.pair J (outputs b w J))) - 1 = 0 then
    (if val b w J = 0 then 1 else 0)
  else val a w (Nat.pair n (Nat.pair J (outputs b w J)))

/-- One when the prefix `w` of `c` does not determine `a · c` or `b · c` at `i`. -/
def missing (a b : ℕ → ℕ) (w i : ℕ) : ℕ :=
  if val a w i = 0 then 1 else if val b w i = 0 then 1 else 0

/-- **The functional `S(a, b)`.** Coordinate `n` waits for the first `n + 1` coordinates of `a · c`
and of `b · c`. -/
def sValue (a b : ℕ → ℕ) (x : ℕ) : ℕ :=
  if first (missing a b (sndN x)) (fstN x + 1) = 0 then
    first (stage a b (fstN x) (sndN x)) (fstN (sndN x) + 1) - 1 else 0

theorem missing_eq_zero {w i : ℕ} : missing a b w i = 0 ↔ val a w i ≠ 0 ∧ val b w i ≠ 0 := by
  unfold missing
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h' <;> simp [h, h']

theorem outputs_eq {bc : ℕ → ℕ} (hb : ∀ i, Out b c i (bc i)) {k J : ℕ}
    (h : ∀ i < J, val b (restrict c k) i ≠ 0) :
    Nat.pair J (outputs b (restrict c k) J) = restrict bc J := by
  rw [show restrict bc J = Nat.pair J (entries bc J) from rfl]
  congr 1
  induction J with
  | zero => rfl
  | succ J ih =>
    change Nat.pair (outputs b (restrict c k) J) (val b (restrict c k) J - 1) = _
    rw [ih fun i hi => h i (by omega), (hb J).eq_of_val (h J (by omega)), Nat.add_sub_cancel,
      entries]

/-- While the search continues, the searched prefixes give the value zero. -/
theorem stage_eq_zero {ac bc : ℕ → ℕ} (ha : ∀ i, Out a c i (ac i)) (hb : ∀ i, Out b c i (bc i))
    {n k J : ℕ} (h : ∀ i < J, val b (restrict c k) i ≠ 0) :
    stage a b n (restrict c k) J = 0 ↔ val a (restrict c k) (Nat.pair n (restrict bc J)) ≠ 0 ∧
      ac (Nat.pair n (restrict bc J)) = 0 ∧ val b (restrict c k) J ≠ 0 := by
  unfold stage
  rw [outputs_eq hb h]
  by_cases e : val a (restrict c k) (Nat.pair n (restrict bc J)) = 0
  · rw [ite_eq_left e]
    simp [e]
  · rw [ite_eq_right e, (ha _).eq_of_val e, Nat.add_sub_cancel]
    by_cases e' : ac (Nat.pair n (restrict bc J)) = 0
    · rw [ite_eq_left e']
      by_cases e'' : val b (restrict c k) J = 0 <;> simp [e', e'']
    · rw [ite_eq_right e']
      simp [e']

theorem stage_eq_succ {ac bc : ℕ → ℕ} (ha : ∀ i, Out a c i (ac i)) (hb : ∀ i, Out b c i (bc i))
    {n k J y : ℕ} (h : ∀ i < J, val b (restrict c k) i ≠ 0) :
    stage a b n (restrict c k) J = y + 2 ↔
      val a (restrict c k) (Nat.pair n (restrict bc J)) ≠ 0 ∧
        ac (Nat.pair n (restrict bc J)) = y + 1 := by
  unfold stage
  rw [outputs_eq hb h]
  by_cases e : val a (restrict c k) (Nat.pair n (restrict bc J)) = 0
  · rw [ite_eq_left e]
    simp [e]
  · rw [ite_eq_right e, (ha _).eq_of_val e, Nat.add_sub_cancel]
    by_cases e' : ac (Nat.pair n (restrict bc J)) = 0
    · rw [ite_eq_left e', e']
      split <;> simp
    · rw [ite_eq_right e']
      simp

theorem sValue_pair (a b : ℕ → ℕ) (n k : ℕ) : sValue a b (Nat.pair n (restrict c k)) =
    if first (missing a b (restrict c k)) (n + 1) = 0 then
      first (stage a b n (restrict c k)) (k + 1) - 1 else 0 := by
  rw [sValue, fstN_pair, sndN_pair, show fstN (restrict c k) = k by rw [restrict, fstN_pair]]

/-- Soundness of `S`: a returned value needs the first outputs of `a · c` and `b · c`, and is the
output of their application. -/
theorem sValue_sound {n k y : ℕ} (h : sValue a b (Nat.pair n (restrict c k)) = y + 1) :
    (∃ z, Out a c n z) ∧ (∃ z, Out b c n z) ∧ ∀ ac bc : ℕ → ℕ, (∀ i, Out a c i (ac i)) →
      (∀ i, Out b c i (bc i)) → Out ac bc n y := by
  rw [sValue_pair] at h
  by_cases g : first (missing a b (restrict c k)) (n + 1) = 0
  · rw [ite_eq_left g] at h
    obtain ⟨g₁, g₂⟩ := missing_eq_zero.mp (first_eq_zero.mp g n (by omega))
    obtain ⟨z₁, e₁⟩ := Nat.exists_eq_succ_of_ne_zero g₁
    obtain ⟨z₂, e₂⟩ := Nat.exists_eq_succ_of_ne_zero g₂
    refine ⟨⟨z₁, out_of_val e₁⟩, ⟨z₂, out_of_val e₂⟩, fun ac bc ha hb => ?_⟩
    obtain ⟨J, _, e, l⟩ := first_eq_succ.mp (show first (stage a b n (restrict c k)) (k + 1) =
      (y + 1) + 1 by omega)
    have known : ∀ J' ≤ J, ∀ i < J', val b (restrict c k) i ≠ 0 := by
      intro J' hJ
      induction J' with
      | zero => exact fun i hi => absurd hi (by omega)
      | succ J' ih =>
        intro i hi
        have q := ih (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l' | rfl
        · exact q i l'
        · exact ((stage_eq_zero ha hb q).mp (l i (by omega))).2.2
    exact ⟨J, ((stage_eq_succ ha hb (known J le_rfl)).mp e).2, fun j hj =>
      ((stage_eq_zero ha hb (known j (by omega))).mp (l j hj)).2.1⟩
  · rw [ite_eq_right g] at h
    omega

theorem eventually_all {R : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ i < n, ∃ K, ∀ k ≥ K, R i k) :
    ∃ K, ∀ k ≥ K, ∀ i < n, R i k := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => absurd hi (by omega)⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih fun i hi => h i (by omega)
    obtain ⟨K', hK'⟩ := h n (by omega)
    exact ⟨max K K', fun k hk i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
      (hK k (by omega) i) fun e => e ▸ hK' k (by omega)⟩

/-- Completeness of `S`: an output of the composite application is returned. -/
theorem sValue_complete {ac bc : ℕ → ℕ} (ha : ∀ i, Out a c i (ac i)) (hb : ∀ i, Out b c i (bc i))
    {n y : ℕ} (h : Out ac bc n y) : ∃ k, sValue a b (Nat.pair n (restrict c k)) = y + 1 := by
  obtain ⟨J, e, l⟩ := h
  have pos {d : ℕ → ℕ} {i z : ℕ} (o : Out d c i z) : ∃ K, ∀ k ≥ K, val d (restrict c k) i ≠ 0 := by
    obtain ⟨K, hK⟩ := o.val
    exact ⟨K, fun k hk => by rw [hK k hk]; omega⟩
  obtain ⟨K₁, h₁⟩ := eventually_all (n + 1) fun i _ => pos (ha i)
  obtain ⟨K₂, h₂⟩ := eventually_all (max (n + 1) J) fun i _ => pos (hb i)
  obtain ⟨K₃, h₃⟩ := eventually_all (J + 1) fun j _ => pos (ha (Nat.pair n (restrict bc j)))
  let k := max (max K₁ K₂) (max K₃ J)
  have known : ∀ i < J, val b (restrict c k) i ≠ 0 := fun i hi => h₂ k (by omega) i (by omega)
  refine ⟨k, ?_⟩
  have s : first (stage a b n (restrict c k)) (k + 1) = (y + 1) + 1 :=
    first_eq_succ.mpr ⟨J, by omega,
      (stage_eq_succ ha hb known).mpr ⟨h₃ k (by omega) J (by omega), e⟩, fun j hj =>
        (stage_eq_zero ha hb fun i hi => known i (by omega)).mpr
          ⟨h₃ k (by omega) j (by omega), l j hj, known j hj⟩⟩
  rw [sValue_pair, ite_eq_left (first_eq_zero.mpr fun i hi => missing_eq_zero.mpr
    ⟨h₁ k (by omega) i hi, h₂ k (by omega) i (by omega)⟩), s]
  omega

/-- **The equation of `S` on partial values**, `S(a, b) · c ≃ (a · c) · (b · c)`: the two sides have
the same domain and the same value. -/
theorem app_sValue (a b c : ℕ → ℕ) : app (sValue a b) c =
    (app a c).bind fun ac => (app b c).bind fun bc => app ac bc := by
  refine Part.ext fun γ => ?_
  simp only [Part.mem_bind_iff, mem_app]
  constructor
  · intro h
    have k : ∀ n, _ := fun n => sValue_sound (h n).choose_spec.1
    choose ac ha using fun n => (k n).1
    choose bc hb using fun n => (k n).2.1
    exact ⟨ac, ha, bc, hb, fun n => (k n).2.2 ac bc ha hb⟩
  · rintro ⟨ac, ha, bc, hb, h⟩ n
    refine out_of_sound (fun k z e => ((sValue_sound e).2.2 ac bc ha hb).unique (h n)) ?_
    obtain ⟨k, hk⟩ := sValue_complete ha hb (h n)
    exact ⟨k, by omega⟩

namespace Closure

variable {X : Type} {P : (X → ℕ → ℕ) → Prop} (hP : Closure P)

include hP

theorem outputs {B Φ Ψ : X → ℕ → ℕ} (hB : P B) (h : P Φ) (k : P Ψ) :
    P fun z x => outputs (B z) (Φ z x) (Ψ z x) :=
  hP.recursion (s := fun z x j d => Nat.pair d (FunctionAlgebra.val (B z) (Φ z x) j - 1))
    (hP.const 0) (hP.pair (hP.snd (hP.snd hP.id)) (hP.pred (hP.val hB (hP.comp h (hP.fst hP.id))
      (hP.fst (hP.snd hP.id))))) k

/-- `S` is a functional of the class. -/
theorem sValue {A B : X → ℕ → ℕ} (hA : P A) (hB : P B) : P fun z x => sValue (A z) (B z) x := by
  have hn : P fun _ y => fstN (fstN y) := hP.fst (hP.fst hP.id)
  have hw : P fun _ y => sndN (fstN y) := hP.snd (hP.fst hP.id)
  have hj : P fun _ y => sndN y := hP.snd hP.id
  have hv := hP.val hA hw (hP.pair hn (hP.pair hj (hP.outputs hB hw hj)))
  have hb := hP.val hB hw hj
  refine hP.cond (hP.first (q := fun z x => missing (A z) (B z) (sndN x)) ?_
    (hP.succ (hP.fst hP.id))) (hP.pred (hP.first (q := fun z x => stage (A z) (B z) (fstN x)
      (sndN x)) ?_ (hP.succ (hP.fst (hP.snd hP.id))))) (hP.const 0)
  · exact hP.cond (hP.val hA hw hj) (hP.const 1) (hP.cond hb (hP.const 1) (hP.const 0))
  · exact hP.cond hv (hP.const 1) (hP.cond (hP.pred hv) (hP.cond hb (hP.const 1) (hP.const 0)) hv)

end Closure

theorem exists_kCode : ∃ k, Rec k ∧ ∀ a, app k a = Part.some fun x => a (fstN x) + 1 := by
  have h₁ := plain_closure.approx
  obtain ⟨A, hA, h⟩ := h₁.succ (h₁.comp plain_closure.query (h₁.fst h₁.id))
  exact ⟨A (), hA, fun a => (h () a).app⟩

theorem exists_sCode : ∃ s, Rec s ∧ ∀ a, ∃ sa, app s a = Part.some sa ∧
    ∀ b, app sa b = Part.some (sValue a b) := by
  have h₁ := plain_closure.approx
  have h₂ := h₁.approx
  obtain ⟨A, ⟨B, hB, hBA⟩, h⟩ := h₂.sValue (h₁.lift plain_closure.query) h₁.query
  exact ⟨B (), hB, fun a => ⟨A ((), a), (hBA () a).app, fun b => (h ((), a) b).app⟩⟩

/-- The combinator `k`. -/
def kCode : ℕ → ℕ := exists_kCode.choose

/-- The combinator `s`. -/
def sCode : ℕ → ℕ := exists_sCode.choose

/-- **Kleene's second partial combinatory algebra `K₂`.** -/
def algebra : PartialCombinatoryAlgebra (ℕ → ℕ) where
  app := app
  k := kCode
  s := sCode
  k_total a := by rw [kCode, exists_kCode.choose_spec.2 a]; trivial
  s_total₁ a := by
    obtain ⟨sa, h, -⟩ := exists_sCode.choose_spec.2 a
    rw [sCode, h]; trivial
  s_total₂ a b := by
    obtain ⟨sa, h, k⟩ := exists_sCode.choose_spec.2 a
    rw [sCode, h, Part.bind_some, k]; trivial
  k_rule a b := by
    rw [kCode, exists_kCode.choose_spec.2 a, Part.bind_some, app_eq_some]
    exact fun n => ⟨0, by simp, fun j hj => absurd hj (by omega)⟩
  s_rule a b c := by
    obtain ⟨sa, h, k⟩ := exists_sCode.choose_spec.2 a
    rw [sCode, h, Part.bind_some, k, Part.bind_some, app_sValue]

@[simp] theorem algebra_app (α β : ℕ → ℕ) : algebra.app α β = app α β := rfl

/-! ## The recursive sub-algebra -/

namespace Rec

variable {α β γ : ℕ → ℕ}

theorem restrict (h : Rec β) : Rec (restrict β) := by
  refine (TotalIn.mkPair TotalIn.id ((TotalIn.prec (TotalIn.const 0) (TotalIn.mkPair
    (snd.comp snd) (h.comp (fst.comp snd)))).comp (TotalIn.mkPair (TotalIn.const 0)
      TotalIn.id))).congr fun n m => ?_
  have e : ∀ k : ℕ, (Nat.rec 0 (fun k i => Nat.pair (sndN (sndN (Nat.pair 0 (Nat.pair k i))))
      (β (fstN (sndN (Nat.pair 0 (Nat.pair k i)))))) k : ℕ) = entries β k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [entries, ← ih]; simp only [sndN_pair, fstN_pair]
  rw [FunctionAlgebra.restrict, ← e]
  simp

/-- **The recursive functions are closed under defined application.** -/
theorem app (hα : Rec α) (hβ : Rec β) (h : γ ∈ app α β) : Rec γ := by
  rw [mem_app] at h
  have hv : Rec fun x => α (Nat.pair (fstN x) (FunctionAlgebra.restrict β (sndN x))) :=
    hα.comp (TotalIn.mkPair fst (hβ.restrict.comp snd))
  have hs := PartrecIn.rfind (TotalIn.cond hv (TotalIn.const 1) (TotalIn.const 0))
  refine (PartrecIn.comp (TotalIn.pred hv) (.pair TotalIn.id hs)).congr fun n m => ?_
  have hp : ∀ k, (if α (Nat.pair n (FunctionAlgebra.restrict β k)) = 0 then 1 else 0) = 0 ↔
      α (Nat.pair n (FunctionAlgebra.restrict β k)) ≠ 0 := fun k => by split <;> simp_all
  simp only [fstN_pair, sndN_pair]
  constructor
  · rintro ⟨_, ⟨n', k, e, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
    obtain rfl : n' = n := e
    have l : ∀ j < k, α (Nat.pair n' (FunctionAlgebra.restrict β j)) = 0 := fun j hj => by
      obtain ⟨i, hi⟩ := h₂ j hj
      by_contra e
      rw [ite_eq_right e] at hi
      omega
    have o : Out α β n' (α (Nat.pair n' (FunctionAlgebra.restrict β k)) - 1) :=
      ⟨k, by have := (hp k).mp h₁.symm; omega, l⟩
    simpa using o.unique (h n')
  · rintro rfl
    obtain ⟨k, e, l⟩ := h n
    refine ⟨_, ⟨n, k, rfl, ⟨((hp k).mpr (by omega)).symm, fun j hj => ⟨0, ?_⟩⟩, rfl⟩, ?_⟩
    · rw [ite_eq_left (l j hj)]
    · simp [e]

end Rec

/-- **The function-realizability pair `(K₂rec, K₂)`** of Kleene and Vesley: trackers are total
recursive functions and names are arbitrary. -/
def kleeneVesley : RelativePCA (ℕ → ℕ) where
  toPartialCombinatoryAlgebra := algebra
  permitted := {f | Rec f}
  k_mem := exists_kCode.choose_spec.1
  s_mem := exists_sCode.choose_spec.1
  app_mem ha hb h := Rec.app ha hb h

/-- The relative model is proper: some ambient name is not recursive. -/
theorem kleeneVesley_proper : ∃ f : ℕ → ℕ, f ∉ kleeneVesley.permitted := by
  classical
  refine ⟨fun n => if Eval ∅ n n 0 then 1 else 0, fun h => ?_⟩
  obtain ⟨e, he⟩ := (partrecIn_iff _).mp h
  have k : 0 = (if Eval ∅ e e 0 then 1 else 0) ↔ Eval ∅ e e 0 := (he e 0).trans Oracle.mem_app
  by_cases l : Eval ∅ e e 0
  · have := k.mpr l
    rw [ite_eq_left l] at this
    omega
  · exact l (k.mp (ite_eq_right l).symm)

end EffectiveDomainTheory.FunctionAlgebra
