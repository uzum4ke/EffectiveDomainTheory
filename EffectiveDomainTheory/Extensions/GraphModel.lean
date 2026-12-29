import EffectiveDomainTheory.Extensions.FunctionRealizability
import EffectiveDomainTheory.PartialFunctions.Recursion.ElgotIteration
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels

/-!
# Scott's graph model (Part I, Proposition C.3.2)

This file is an extension: the manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

Elements are the subsets of `ℕ`. Application is `U · V = {n | ∃ m, e_m ⊆ V ∧ ⟨m, n⟩ ∈ U}`, where
`e_m` enumerates the finite subsets of `ℕ`.

* `fin m`: the finite set `e_m` of the binary digits of `m`. `exists_fin`: every finite subset is
  enumerated.
* `Open R`: predicates of a set that are secured by a finite subset, with their closure properties.
  `graph F`, `app_graph`: the graph of a continuous function represents it.
* `algebra`: the graph model as a partial combinatory algebra. `algebra_app`, `algebra_total`: **its
  raw application is the displayed total operation**. `app_empty`: absence of output information is
  the element `∅`.
* `no_divergence`: **Proposition C.3.2**. In a relative algebra with total application, no element
  `α` has `α · a ↓ ↔ x ∈ support S`, for a `Σ`-classified `S` with an element `x` outside its
  support. `exists_partial`: there are such `S`, on the numerals, with nonempty support.
* `defined_ne_undefined`: the Rosolini lifting still distinguishes a return from its absence.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

namespace GraphModel

/-! ## The enumeration of finite subsets -/

/-- The finite set `e_m`: the positions of the digit one in the binary expansion of `m`. -/
def fin (m : ℕ) : Set ℕ := {i | m.testBit i = true}

theorem mem_fin {m i : ℕ} : i ∈ fin m ↔ m.testBit i = true := Iff.rfl

theorem fin_lt {m i : ℕ} (h : i ∈ fin m) : i < m :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

theorem fin_zero : fin 0 = ∅ := Set.ext fun i => by simp [fin]

theorem fin_union (m m' : ℕ) : fin (m ||| m') = fin m ∪ fin m' :=
  Set.ext fun i => by simp [fin]

theorem fin_singleton (i : ℕ) : fin (2 ^ i) = {i} :=
  Set.ext fun j => by simp [fin, Nat.testBit_two_pow, eq_comm]

/-- **Every finite subset is enumerated.** -/
theorem exists_fin (l : List ℕ) : ∃ m, fin m = {i | i ∈ l} := by
  induction l with
  | nil => exact ⟨0, fin_zero.trans (Set.ext fun i => by simp)⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨2 ^ a ||| m, by rw [fin_union, fin_singleton, hm]; exact Set.ext fun i => by simp⟩

/-! ## Finitely secured predicates -/

/-- A predicate of a set that holds exactly when it holds at some finite subset. -/
def Open (R : Set ℕ → Prop) : Prop := ∀ V, R V ↔ ∃ m, fin m ⊆ V ∧ R (fin m)

namespace Open

variable {R R' : Set ℕ → Prop}

theorem mono (h : Open R) {V W : Set ℕ} (hV : V ⊆ W) (r : R V) : R W := by
  obtain ⟨m, hm, k⟩ := (h V).mp r
  exact (h W).mpr ⟨m, hm.trans hV, k⟩

theorem const (q : Prop) : Open fun _ => q :=
  fun V => ⟨fun h => ⟨0, by rw [fin_zero]; exact Set.empty_subset V, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem mem (i : ℕ) : Open fun V => i ∈ V := fun V =>
  ⟨fun h => ⟨2 ^ i, by rw [fin_singleton]; exact Set.singleton_subset_iff.mpr h,
    by rw [fin_singleton]; rfl⟩, fun ⟨_, hm, h⟩ => hm h⟩

theorem and (h : Open R) (h' : Open R') : Open fun V => R V ∧ R' V := fun V => by
  constructor
  · rintro ⟨r, r'⟩
    obtain ⟨m, hm, k⟩ := (h V).mp r
    obtain ⟨m', hm', k'⟩ := (h' V).mp r'
    refine ⟨m ||| m', by rw [fin_union]; exact Set.union_subset hm hm', ?_, ?_⟩
    · exact h.mono (by rw [fin_union]; exact Set.subset_union_left) k
    · exact h'.mono (by rw [fin_union]; exact Set.subset_union_right) k'
  · rintro ⟨m, hm, k, k'⟩
    exact ⟨h.mono hm k, h'.mono hm k'⟩

theorem «exists» {I : Type*} {Q : I → Set ℕ → Prop} (h : ∀ i, Open (Q i)) :
    Open fun V => ∃ i, Q i V := fun V =>
  ⟨fun ⟨i, q⟩ => by
    obtain ⟨m, hm, k⟩ := (h i V).mp q
    exact ⟨m, hm, i, k⟩, fun ⟨_, hm, i, k⟩ => ⟨i, (h i).mono hm k⟩⟩

/-- Finite conjunctions. -/
theorem forall_fin {Q : ℕ → Set ℕ → Prop} (h : ∀ i, Open (Q i)) (m : ℕ) :
    Open fun V => ∀ i ∈ fin m, Q i V := by
  have k : ∀ n, Open fun V => ∀ i < n, i ∈ fin m → Q i V := fun n => by
    induction n with
    | zero =>
      have e : (fun V => ∀ i < 0, i ∈ fin m → Q i V) = fun _ => True :=
        funext fun V => propext ⟨fun _ => trivial, fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩
      rw [e]
      exact const True
    | succ n ih =>
      have e : (fun V => ∀ i < n + 1, i ∈ fin m → Q i V) =
          fun V => (∀ i < n, i ∈ fin m → Q i V) ∧ (n ∈ fin m → Q n V) :=
        funext fun V => propext ⟨fun q => ⟨fun i hi => q i (by omega), q n (by omega)⟩,
          fun q i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (q.1 i) fun e => e ▸ q.2⟩
      rw [e]
      refine ih.and ?_
      by_cases hn : n ∈ fin m
      · rw [show (fun V => n ∈ fin m → Q n V) = Q n from funext fun V =>
          propext ⟨fun q => q hn, fun q _ => q⟩]
        exact h n
      · rw [show (fun V => n ∈ fin m → Q n V) = fun _ => True from funext fun V =>
          propext ⟨fun _ => trivial, fun _ q => absurd q hn⟩]
        exact const True
  have e : (fun V => ∀ i ∈ fin m, Q i V) = fun V => ∀ i < m, i ∈ fin m → Q i V :=
    funext fun V => propext ⟨fun q i _ hi => q i hi, fun q i hi => q i (fin_lt hi) hi⟩
  rw [e]
  exact k m

end Open

/-! ## Application -/

/-- **Application of the graph model**, `U · V = {n | ∃ m, e_m ⊆ V ∧ ⟨m, n⟩ ∈ U}`. -/
def app (U V : Set ℕ) : Set ℕ := {n | ∃ m, fin m ⊆ V ∧ Nat.pair m n ∈ U}

/-- The graph of a function on sets. -/
def graph (F : Set ℕ → Set ℕ) : Set ℕ := {x | x.unpair.2 ∈ F (fin x.unpair.1)}

theorem pair_mem_graph {F : Set ℕ → Set ℕ} {m n : ℕ} :
    Nat.pair m n ∈ graph F ↔ n ∈ F (fin m) := by simp [graph]

/-- **A continuous function is represented by its graph.** -/
theorem app_graph {F : Set ℕ → Set ℕ} (hF : ∀ n, Open fun V => n ∈ F V) (V : Set ℕ) :
    app (graph F) V = F V :=
  Set.ext fun n => ((exists_congr fun _ => and_congr_right fun _ => pair_mem_graph).trans
    (hF n V).symm)

/-- Application is continuous in both arguments. -/
theorem open_app {F G : Set ℕ → Set ℕ} (hF : ∀ n, Open fun V => n ∈ F V)
    (hG : ∀ n, Open fun V => n ∈ G V) (n : ℕ) : Open fun V => n ∈ app (F V) (G V) :=
  Open.exists fun m => (Open.forall_fin hG m).and (hF _)

theorem open_graph {F : Set ℕ → Set ℕ → Set ℕ} (hF : ∀ W n, Open fun V => n ∈ F V W) (x : ℕ) :
    Open fun V => x ∈ graph (F V) := hF _ _

/-- The combinator `k`. -/
def kCode : Set ℕ := graph fun U => graph fun _ => U

/-- The combinator `s`. -/
def sCode : Set ℕ := graph fun U => graph fun V => graph fun W => app (app U W) (app V W)

theorem app_kCode (U : Set ℕ) : app kCode U = graph fun _ => U :=
  app_graph (open_graph fun _ n => .mem n) U

theorem app_app_kCode (U V : Set ℕ) : app (app kCode U) V = U := by
  rw [app_kCode]
  exact app_graph (fun n => .const (n ∈ U)) V

theorem app_sCode (U : Set ℕ) :
    app sCode U = graph fun V => graph fun W => app (app U W) (app V W) :=
  app_graph (open_graph fun V => open_graph fun W => open_app
    (open_app (fun n => .mem n) fun n => .const (n ∈ W)) fun n => .const (n ∈ app V W)) U

theorem app_app_sCode (U V : Set ℕ) :
    app (app sCode U) V = graph fun W => app (app U W) (app V W) := by
  rw [app_sCode]
  exact app_graph (open_graph fun W => open_app (fun n => .const (n ∈ app U W))
    (open_app (fun n => .mem n) fun n => .const (n ∈ W))) V

theorem app_app_app_sCode (U V W : Set ℕ) :
    app (app (app sCode U) V) W = app (app U W) (app V W) := by
  rw [app_app_sCode]
  exact app_graph (open_app (open_app (fun n => .const (n ∈ U)) fun n => .mem n)
    (open_app (fun n => .const (n ∈ V)) fun n => .mem n)) W

/-- **Scott's graph model** as a partial combinatory algebra. -/
def algebra : PartialCombinatoryAlgebra (Set ℕ) where
  app U V := Part.some (app U V)
  k := kCode
  s := sCode
  k_total _ := trivial
  s_total₁ _ := trivial
  s_total₂ _ _ := by rw [Part.bind_some]; trivial
  k_rule U V := by rw [Part.bind_some, app_app_kCode]
  s_rule U V W := by
    rw [Part.bind_some, Part.bind_some, Part.bind_some, Part.bind_some, app_app_app_sCode]

/-- **Raw application of the graph model is the displayed total operation.** -/
theorem algebra_app (U V : Set ℕ) :
    algebra.app U V = Part.some {n | ∃ m, fin m ⊆ V ∧ Nat.pair m n ∈ U} := rfl

theorem algebra_total (U V : Set ℕ) : (algebra.app U V).Dom := trivial

/-- Absence of output information is the element `∅`, and not an undefined application. -/
theorem app_empty (V : Set ℕ) : algebra.app ∅ V = Part.some ∅ :=
  congrArg Part.some (Set.ext fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => absurd h id⟩)

/-! ## Raw application does not encode divergence -/

open Relative Programs

variable {A : Type u} {p : RelativePCA A}

/-- **Total raw application cannot represent nontermination.** Let `S` be any subobject of an
assembly, for example the domain of a `Σ`-partial computation, and let `x` be outside its support.
No element `α` is defined exactly at the names of the elements of the support of `S`. -/
theorem no_divergence (ht : ∀ a b, (p.app a b).Dom) {X : Assembly.{u, max u v} p}
    (S : Subobject (Assembly.quotientObject X)) {x : X} (hx : x ∉ support S) :
    ¬ ∃ α, ∀ a y, X.realizes a y → ((p.app α a).Dom ↔ y ∈ support S) := fun ⟨α, h⟩ => by
  obtain ⟨a, ha⟩ := X.inhabited x
  exact hx ((h a x ha).mp (ht α a))

variable (p) in
/-- The stream that hits exactly at the numeral zero. -/
def zeroStream : numerals.{u, v} p ⟶ streams.{u, v} p where
  toFun n := mkStream (fun _ => n.down == 0)
    ⟨p.kApply (bit p (n.down == 0)), fun _ => p.app_kApply _ _⟩
  tracked := ⟨p.compose p.k p.first, by permitted, fun a n h => by
    refine ⟨p.kApply (bit p (n.down == 0)), ?_, (streams_realizes_iff _ _).mpr fun _ =>
      p.app_kApply _ _⟩
    rw [show a = numeral p n.down from h, p.app_compose, app_first_numeral, Part.bind_some,
      p.kApply_spec]
    exact Part.mem_some _⟩

variable (p) in
/-- A `Σ`-classified domain on the numerals that is inhabited and not total: the computation that
returns at zero and diverges elsewhere. -/
theorem exists_partial : ∃ S : Subobject (Assembly.quotientObject (numerals.{u, v} p)),
    Semidecidable p S ∧ ULift.up 0 ∈ support S ∧ ULift.up 1 ∉ support S := by
  refine ⟨_, streamClassifier_semidecidable (zeroStream.{u, v} p), ?_, ?_⟩ <;>
    rw [support_streamClassifier]
  · exact ⟨0, rfl⟩
  · rintro ⟨n, hn⟩
    exact Bool.noConfusion (show false = true from hn)

/-- **Proposition C.3.2.** Raw application of the graph model is total. So there is a `Σ`-partial
computation on the numerals whose domain is not the domain of `n ↦ α · n` for any `α`. -/
theorem raw_application_total :
    (∀ U V : Set ℕ, (algebra.app U V).Dom) ∧
      ∃ S : Subobject (Assembly.quotientObject (numerals.{0, v} algebra.absolute)),
        Semidecidable algebra.absolute S ∧ ¬ ∃ α : Set ℕ, ∀ n : ℕ,
          (algebra.app α (numeral algebra.absolute n)).Dom ↔ ULift.up n ∈ support S := by
  obtain ⟨S, hS, -, h⟩ := exists_partial.{0, v} algebra.absolute
  refine ⟨algebra_total, S, hS, fun ⟨α, k⟩ => h ((k 1).mp trivial)⟩

/-- **The Rosolini lifting distinguishes a return from its absence**, in every `RT(B, A)`: no point
of `Y` returned by a computation is the undefined element of `L_Σ Y`. -/
theorem defined_ne_undefined (L : ∀ Y : RealizabilityObject.{u, max u v} p,
      PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
    {Y : RealizabilityObject.{u, max u v} p} (y : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ Y) :
    y ≫ (L Y).defined ≠ FiniteReturns.undefined L rosoliniDominance.{u, v} bot_mem_sigma.{u, v} Y :=
  fun h => not_degenerate_unit p ((FiniteReturns.undefined_value _ _ (𝟙 _) y).mp
    ((Category.id_comp _).trans h.symm))

end GraphModel

end EffectiveDomainTheory
