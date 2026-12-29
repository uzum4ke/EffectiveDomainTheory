import EffectiveTopos.Computability.Relative
import Mathlib.Data.Nat.Find

/-!
# Programs with permitted trackers (§4, Lemma 4.11)

Over a relative PCA `B ↪ A`, names lie in `A` and uniform trackers in the elementary sub-PCA
`B = p.permitted`. The constructions need pairing, Boolean case distinction, numerals, primitive
recursion, and combinatory abstraction represented in `B`. This file builds them from `K` and
`S`. Every program below is a permitted element of `B`, and it is applied to ambient inputs in
`A`.

* `Programs.bit`: the Booleans `K` (true) and `K I` (false). `app₂_bit` is case distinction.
* `Programs.numeral`: the numerals `0 = I` and `n + 1 = ⟨K I, n⟩`, with the zero test `first`,
  predecessor `second` and successor `succCode`.
* `Programs.fixCode`: a fixed-point combinator. `fixCode · g = fixAt g` and
  `fixAt g · a ≃ g · (fixAt g) · a`.
* `Programs.iterAt`: iteration, `iterAt z s · n ≃ sⁿ(z)`. This is primitive recursion.
* `Programs.diag`, `Programs.diagCode`: an enumeration of numeral pairs, used for dovetailing.
* `Programs.searchCode`, `Programs.search_spec`: Lemma 4.11. On a total binary stream with a hit
  it returns the first hit. No definedness is asserted on inputs with no hit.
-/

noncomputable section

universe u

namespace EffectiveDomainTheory.Programs

open EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} (p : RelativePCA A)

/-- Application to two arguments. -/
def app₂ (f a b : A) : Part A := (p.app f a).bind fun g => p.app g b

theorem RelativePCA_abstractTerm_atoms {V : Type*} [DecidableEq V] (x : V)
    {t : Term A V} (ht : RelativePCA.AtomsIn p.permitted t) :
    RelativePCA.AtomsIn p.permitted (p.abstractTerm x t) := by
  induction t with
  | atom a => exact ⟨p.k_mem, ht⟩
  | var y =>
    by_cases h : y = x
    · simp only [PartialCombinatoryAlgebra.abstractTerm, h, ite_true]
      exact RelativePCA.identity_mem
    · simp only [PartialCombinatoryAlgebra.abstractTerm, h, ite_false]
      exact ⟨p.k_mem, trivial⟩
  | app f a ihf iha => exact ⟨⟨p.s_mem, ihf ht.1⟩, iha ht.2⟩

/-- An environment of permitted elements updated by a permitted element. -/
theorem update_mem {V : Type*} [DecidableEq V] {env : V → A}
    (henv : ∀ y, env y ∈ p.permitted) (x : V) {a : A} (ha : a ∈ p.permitted) :
    ∀ y, Function.update env x a y ∈ p.permitted := by
  intro y
  by_cases h : y = x
  · subst h; simpa using ha
  · simpa [Function.update_of_ne h] using henv y

/-! ### Booleans -/

/-- The Booleans: `K` is true and `K I` is false. -/
def bit (b : Bool) : A := if b then p.k else p.falsehood

@[simp] theorem bit_true : bit p true = p.k := rfl

@[simp] theorem bit_false : bit p false = p.falsehood := rfl

/-- Boolean case distinction: `b x y` is `x` or `y`. -/
theorem app₂_bit (b : Bool) (x y : A) :
    app₂ p (bit p b) x y = Part.some (if b then x else y) := by
  cases b
  · simp [app₂, bit]
  · simpa [app₂, bit] using p.k_rule x y

@[permitted_rule] theorem bit_mem (b : Bool) : bit p b ∈ p.permitted := by
  cases b
  · exact RelativePCA.falsehood_mem
  · exact p.k_mem

/-! ### Numerals -/

/-- Barendregt numerals: `0 = I` and `n + 1 = ⟨K I, n⟩`. -/
def numeral : ℕ → A
  | 0 => p.identity
  | n + 1 => p.pair p.falsehood (numeral n)

@[permitted_rule] theorem numeral_mem (n : ℕ) : numeral p n ∈ p.permitted := by
  induction n with
  | zero => exact RelativePCA.identity_mem
  | succ n ih => exact RelativePCA.pair_mem RelativePCA.falsehood_mem ih

theorem app_first (x : A) : p.app p.first x = p.app x p.k := by
  simp [PartialCombinatoryAlgebra.first, p.app_sApply, p.app_kApply]

theorem app_second (x : A) : p.app p.second x = p.app x p.falsehood := by
  simp [PartialCombinatoryAlgebra.second, p.app_sApply, p.app_kApply]

/-- `first` is the zero test on numerals. -/
theorem app_first_numeral (n : ℕ) :
    p.app p.first (numeral p n) = Part.some (bit p (n == 0)) := by
  cases n with
  | zero => simp [numeral, app_first, bit]
  | succ n => simp [numeral, bit]

/-- `second` is the predecessor on positive numerals. -/
theorem app_second_numeral_succ (n : ℕ) :
    p.app p.second (numeral p (n + 1)) = Part.some (numeral p n) := by
  simp [numeral]

/-- The successor program `λx. ⟨K I, x⟩`. -/
def succCode : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (Term.pair p.toPartialCombinatoryAlgebra (.atom p.falsehood) (.var 0))

theorem app_succCode (x : A) : p.app (succCode p) x = Part.some (p.pair p.falsehood x) := by
  simp [succCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate]

theorem app_succCode_numeral (n : ℕ) :
    p.app (succCode p) (numeral p n) = Part.some (numeral p (n + 1)) := by
  simp [app_succCode, numeral]

@[permitted_rule] theorem succCode_mem : succCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA.AtomsIn.pair (RelativePCA.AtomsIn.atom RelativePCA.falsehood_mem)
      RelativePCA.AtomsIn.var)

/-! ### A fixed-point combinator -/

/-- The body `g (x x g) a` of Turing's combinator `λ x g a. g (x x g) a`. -/
def turingTerm : Term A (Fin 3) :=
  .app (.app (.var 1) (.app (.app (.var 0) (.var 0)) (.var 1))) (.var 2)

/-- Turing's combinator `λ x g a. g (x x g) a`. -/
def turing : A :=
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (p.abstractTerm 2 turingTerm))

/-- The fixed-point program `turing turing`. -/
def fixCode : A :=
  p.abstract 1 (Function.update (fun _ => p.k) 0 (turing p)) (p.abstractTerm 2 turingTerm)

/-- The fixed point of `g`, the value of `fixCode · g`. -/
def fixAt (g : A) : A :=
  p.abstract 2 (Function.update (Function.update (fun _ => p.k) 0 (turing p)) 1 g) turingTerm

theorem app_turing_turing : p.app (turing p) (turing p) = Part.some (fixCode p) := by
  simp [turing, fixCode, p.app_abstract]

theorem app_fixCode (g : A) : p.app (fixCode p) g = Part.some (fixAt p g) := by
  simp [fixCode, fixAt, p.app_abstract]

/-- The fixed-point equation `fixAt g · a ≃ g · (fixAt g) · a`. -/
theorem app_fixAt (g a : A) :
    p.app (fixAt p g) a = app₂ p g (fixAt p g) a := by
  conv_lhs => rw [fixAt, p.app_abstract]
  simp [turingTerm, PartialCombinatoryAlgebra.evaluate, app_turing_turing, app_fixCode, app₂]

theorem atoms_turingTerm : RelativePCA.AtomsIn p.permitted (turingTerm (A := A)) := by
  simp [turingTerm, RelativePCA.AtomsIn]

@[permitted_rule] theorem turing_mem : turing p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA_abstractTerm_atoms p _
      (RelativePCA_abstractTerm_atoms p _ (atoms_turingTerm p)))

@[permitted_rule] theorem fixCode_mem : fixCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (update_mem p (fun _ => p.k_mem) 0 (turing_mem p))
    (RelativePCA_abstractTerm_atoms p _ (atoms_turingTerm p))

@[permitted_rule] theorem fixAt_mem {g : A} (hg : g ∈ p.permitted) : fixAt p g ∈ p.permitted :=
  RelativePCA.abstract_mem _
    (update_mem p (update_mem p (fun _ => p.k_mem) 0 (turing_mem p)) 1 hg) (atoms_turingTerm p)

/-! ### Iteration -/

/-- The iteration step `λ f n. (zero? n) (λd. z) (λd. s (f (pred n))) K`. -/
def iterTerm (z s : A) : Term A (Fin 3) :=
  .app (.app (.app (.app (.atom p.first) (.var 1)) (p.abstractTerm 2 (.atom z)))
    (p.abstractTerm 2 (.app (.atom s) (.app (.var 0) (.app (.atom p.second) (.var 1))))))
    (.atom p.k)

/-- The step functional `λ f n. …` of iteration. -/
def iterStep (z s : A) : A := p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (iterTerm p z s))

/-- `iterAt z s · n ≃ sⁿ(z)`. -/
def iterAt (z s : A) : A := fixAt p (iterStep p z s)

/-- The `n`th iterate of application of `s`, starting at `z`. -/
def iterPart (z s : A) : ℕ → Part A
  | 0 => Part.some z
  | n + 1 => (iterPart z s n).bind (p.app s)

/-- `iterStep z s · f = iterStepAt z s f`, a total first stage. -/
def iterStepAt (z s f : A) : A :=
  p.abstract 1 (Function.update (fun _ => p.k) 0 f) (iterTerm p z s)

theorem app₂_iterStep (z s f n : A) :
    app₂ p (iterStep p z s) f n = p.app (iterStepAt p z s f) n := by
  simp [app₂, iterStep, iterStepAt, p.app_abstract]

theorem app_iterAt (z s : A) (n : ℕ) :
    p.app (iterAt p z s) (numeral p n) = iterPart p z s n := by
  induction n with
  | zero =>
    rw [iterAt, app_fixAt, app₂_iterStep, iterStepAt, p.app_abstract]
    simp [iterTerm, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract,
      app_first_numeral, iterPart, p.app_kApply, p.kApply_spec]
  | succ n ih =>
    rw [iterAt, app_fixAt, app₂_iterStep, iterStepAt, p.app_abstract]
    simp [iterTerm, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract,
      app_first_numeral, iterPart, p.app_kApply, p.app_sApply, app_second_numeral_succ,
      p.falsehood_rule, show fixAt p (iterStep p z s) = iterAt p z s from rfl, ih]

theorem atoms_iterTerm {z s : A} (hz : z ∈ p.permitted) (hs : s ∈ p.permitted) :
    RelativePCA.AtomsIn p.permitted (iterTerm p z s) := by
  refine ⟨⟨⟨⟨RelativePCA.first_mem, trivial⟩, RelativePCA_abstractTerm_atoms p _ hz⟩,
    RelativePCA_abstractTerm_atoms p _ ⟨hs, trivial, RelativePCA.second_mem, trivial⟩⟩,
    p.k_mem⟩

@[permitted_rule] theorem iterAt_mem {z s : A} (hz : z ∈ p.permitted) (hs : s ∈ p.permitted) :
    iterAt p z s ∈ p.permitted :=
  fixAt_mem p (RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA_abstractTerm_atoms p _ (atoms_iterTerm p hz hs)))

/-! ### An enumeration of pairs -/

/-- Diagonal enumeration of pairs: `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), …`. -/
def diag : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    match diag m with
    | (a, 0) => (0, a + 1)
    | (a, b + 1) => (a + 1, b)

theorem diag_succ_of_zero {m a : ℕ} (h : diag m = (a, 0)) : diag (m + 1) = (0, a + 1) := by
  simp [diag, h]

theorem diag_succ_of_succ {m a b : ℕ} (h : diag m = (a, b + 1)) :
    diag (m + 1) = (a + 1, b) := by
  simp [diag, h]

/-- Along an antidiagonal, the first coordinate rises and the second falls. -/
theorem diag_walk (j : ℕ) : ∀ {m a b : ℕ}, diag m = (a, b + j) → diag (m + j) = (a + j, b) := by
  induction j with
  | zero => intro m a b h; simpa using h
  | succ j ih =>
    intro m a b h
    have h1 := ih (diag_succ_of_succ (m := m) (a := a) (b := b + j) h)
    rw [show m + (j + 1) = m + 1 + j by omega, h1]
    exact Prod.ext (by simp; omega) rfl

theorem diag_start (d : ℕ) : ∃ m, diag m = (0, d) := by
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    obtain ⟨m, hm⟩ := ih
    have h := diag_walk d (m := m) (a := 0) (b := 0) (by simpa using hm)
    exact ⟨m + d + 1, by simpa using diag_succ_of_zero h⟩

theorem diag_surjective : Function.Surjective diag := by
  rintro ⟨a, b⟩
  obtain ⟨m, hm⟩ := diag_start (b + a)
  exact ⟨m + a, by simpa using diag_walk a hm⟩

/-- One step of the diagonal enumeration on numeral pairs:
`⟨a, 0⟩ ↦ ⟨0, a + 1⟩` and `⟨a, b + 1⟩ ↦ ⟨a + 1, b⟩`. -/
def diagStepTerm : Term A (Fin 2) :=
  let x : Term A (Fin 2) := .var 0
  let fst : Term A (Fin 2) → Term A (Fin 2) := fun t => .app (.atom p.first) t
  let snd : Term A (Fin 2) → Term A (Fin 2) := fun t => .app (.atom p.second) t
  let succ : Term A (Fin 2) → Term A (Fin 2) := fun t => .app (.atom (succCode p)) t
  .app (.app (.app (fst (snd x))
    (p.abstractTerm 1 (Term.pair p.toPartialCombinatoryAlgebra (.atom (numeral p 0))
      (succ (fst x)))))
    (p.abstractTerm 1 (Term.pair p.toPartialCombinatoryAlgebra (succ (fst x)) (snd (snd x)))))
    (.atom p.k)

/-- The step program of the diagonal enumeration. -/
def diagStep : A := p.abstract 0 (fun _ => p.k) (diagStepTerm p)

/-- A pair of numerals. -/
def numeralPair (x : ℕ × ℕ) : A := p.pair (numeral p x.1) (numeral p x.2)

theorem app_diagStep (a b : ℕ) :
    p.app (diagStep p) (numeralPair p (a, b)) =
      Part.some (numeralPair p (match (a, b) with
        | (a, 0) => (0, a + 1)
        | (a, b + 1) => (a + 1, b))) := by
  rw [diagStep, p.app_abstract]
  cases b with
  | zero =>
    simp [diagStepTerm, numeralPair, PartialCombinatoryAlgebra.evaluate, app_first_numeral,
      p.app_abstract, app_succCode_numeral, p.kApply_spec, p.app_kApply]
  | succ b =>
    simp [diagStepTerm, numeralPair, PartialCombinatoryAlgebra.evaluate, app_first_numeral,
      p.app_abstract, app_succCode_numeral, app_second_numeral_succ,
      PartialCombinatoryAlgebra.falsehood, p.app_kApply]

/-- The diagonal enumeration of numeral pairs, `diagCode · m = ⟨(diag m).1, (diag m).2⟩`. -/
def diagCode : A := iterAt p (numeralPair p (0, 0)) (diagStep p)

theorem app_diagCode (m : ℕ) :
    p.app (diagCode p) (numeral p m) = Part.some (numeralPair p (diag m)) := by
  rw [diagCode, app_iterAt]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterPart, ih, Part.bind_some]
    rcases hd : diag m with ⟨a, b⟩
    rw [app_diagStep]
    cases b <;> simp [diag, hd]

@[permitted_rule] theorem numeralPair_mem (x : ℕ × ℕ) : numeralPair p x ∈ p.permitted := by
  unfold numeralPair; permitted

@[permitted_rule] theorem diagStep_mem : diagStep p ∈ p.permitted := by
  refine RelativePCA.abstract_mem _ (fun _ => p.k_mem) ?_
  refine ⟨⟨⟨⟨RelativePCA.first_mem, RelativePCA.second_mem, trivial⟩, ?_⟩, ?_⟩, p.k_mem⟩
  · exact RelativePCA_abstractTerm_atoms p _
      (RelativePCA.AtomsIn.pair (RelativePCA.AtomsIn.atom (numeral_mem p 0))
        ⟨succCode_mem p, RelativePCA.first_mem, trivial⟩)
  · exact RelativePCA_abstractTerm_atoms p _
      (RelativePCA.AtomsIn.pair ⟨succCode_mem p, RelativePCA.first_mem, trivial⟩
        ⟨RelativePCA.second_mem, RelativePCA.second_mem, trivial⟩)

@[permitted_rule] theorem diagCode_mem : diagCode p ∈ p.permitted := by
  unfold diagCode; permitted

/-! ### First-hit search (Lemma 4.11) -/

/-- A name `a ∈ A` of a total binary stream `s`: `a · n = s(n)` on every numeral. -/
def StreamName (a : A) (s : ℕ → Bool) : Prop :=
  ∀ n, p.app a (numeral p n) = Part.some (bit p (s n))

/-- The search step `λ f a n. (a n) (λd. n) (λd. f a (n + 1)) K`. -/
def searchTerm : Term A (Fin 4) :=
  .app (.app (.app (.app (.var 1) (.var 2)) (p.abstractTerm 3 (.var 2)))
    (p.abstractTerm 3 (.app (.app (.var 0) (.var 1)) (.app (.atom (succCode p)) (.var 2)))))
    (.atom p.k)

/-- The step functional of search. -/
def searchStep : A :=
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (p.abstractTerm 2 (searchTerm p)))

/-- Search from a given stage. -/
def searchFrom : A := fixAt p (searchStep p)

/-- Search in the stream named `a`, from the stage given as argument. -/
def searchAt (a : A) : A :=
  p.abstract 2 (Function.update (Function.update (fun _ => p.k) 0 (searchFrom p)) 1 a)
    (searchTerm p)

theorem app_searchFrom (a : A) : p.app (searchFrom p) a = Part.some (searchAt p a) := by
  rw [searchFrom, app_fixAt]
  simp [app₂, searchStep, searchAt, p.app_abstract]
  rfl

theorem app_searchAt (a : A) (n : ℕ) (b : Bool) (hb : p.app a (numeral p n) = Part.some (bit p b)) :
    p.app (searchAt p a) (numeral p n) =
      if b then Part.some (numeral p n) else p.app (searchAt p a) (numeral p (n + 1)) := by
  conv_lhs => rw [searchAt, p.app_abstract]
  cases b
  · simp [searchTerm, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract, hb,
      p.app_kApply, p.app_sApply, p.falsehood_rule, app_succCode_numeral, app_searchFrom]
  · simp [searchTerm, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract, hb,
      p.app_kApply, p.kApply_spec]

/-- Lemma 4.11: the first-hit tracker. -/
def searchCode : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.app (.atom (searchFrom p)) (.var 0)) (.atom (numeral p 0)))

theorem app_searchCode (a : A) :
    p.app (searchCode p) a = p.app (searchAt p a) (numeral p 0) := by
  simp [searchCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app_searchFrom]

/-- **Lemma 4.11.** On a total binary stream with a hit, the search tracker returns its first
hit. Nothing is asserted on a stream with no hit. -/
theorem search_spec {a : A} {s : ℕ → Bool} (ha : StreamName p a s) (h : ∃ n, s n = true) :
    p.app (searchCode p) a = Part.some (numeral p (Nat.find h)) := by
  rw [app_searchCode]
  have key : ∀ j, j ≤ Nat.find h →
      p.app (searchAt p a) (numeral p (Nat.find h - j)) = Part.some (numeral p (Nat.find h)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, app_searchAt p a _ _ (ha _)]
      simp [Nat.find_spec h]
    | succ j ih =>
      intro hj
      have hlt : Nat.find h - (j + 1) < Nat.find h := by omega
      have hfalse : s (Nat.find h - (j + 1)) = false := by
        simpa using Nat.find_min h hlt
      rw [app_searchAt p a _ _ (ha _)]
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [show Nat.find h - (j + 1) + 1 = Nat.find h - j by omega]
      exact ih (by omega)
  simpa using key (Nat.find h) le_rfl

theorem atoms_searchTerm : RelativePCA.AtomsIn p.permitted (searchTerm p) :=
  ⟨⟨⟨⟨trivial, trivial⟩, RelativePCA_abstractTerm_atoms p _ trivial⟩,
    RelativePCA_abstractTerm_atoms p _ ⟨⟨trivial, trivial⟩, succCode_mem p, trivial⟩⟩, p.k_mem⟩

@[permitted_rule] theorem searchFrom_mem : searchFrom p ∈ p.permitted :=
  fixAt_mem p (RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA_abstractTerm_atoms p _
      (RelativePCA_abstractTerm_atoms p _ (atoms_searchTerm p))))

@[permitted_rule] theorem searchCode_mem : searchCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨⟨searchFrom_mem p, trivial⟩, numeral_mem p 0⟩

end EffectiveDomainTheory.Programs
