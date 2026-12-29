import Mathlib.Order.Bounds.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Directed
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Lattice

/-!
# The ordered set `D₀` of Example 15.6

Example 15.6 applies the inclusion `∇ : Set → Eff` to an ordered set `D₀` and reflects ideals of
`∇D₀` back to `D₀`. This file has the ordered sets that `∇` is applied to. It contains no topos.

* `OrderedSet.DirectedSup`: a partial order with a supremum for every inhabited directed subset.
  `OrderedSet.IsIdeal` and `OrderedSet.WayBelow` are its ideals and its way-below relation.
* `OrderedSet.TwoChain` is `D₀`: "the ordered set with bottom `0`, top `1`, and two increasing
  chains `c_i(n)`, `i ∈ 2`, `n ∈ ℕ`, with supremum `1`". Each chain together with `0` is an ideal
  with supremum `1` (`TwoChain.side_isIdeal`, `TwoChain.sup_side`), and only `0` is way below `1`
  (`TwoChain.wayBelow_top`).
-/

noncomputable section

universe u

namespace EffectiveDomainTheory.OrderedSet

variable {X : Type u} [PartialOrder X]

/-- A nonempty directed lower set. -/
structure IsIdeal (L : Set X) : Prop where
  lower : IsLowerSet L
  nonempty : L.Nonempty
  directed : DirectedOn (· ≤ ·) L

variable (X) in
/-- A partial order with a supremum for every nonempty directed subset. -/
structure DirectedSup where
  sup : Set X → X
  isLUB : ∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S (sup S)

/-- `q` is way below `x`: every ideal with supremum above `x` contains `q`. -/
def WayBelow (d : DirectedSup X) (q x : X) : Prop :=
  ∀ L : Set X, IsIdeal L → x ≤ d.sup L → q ∈ L

/-- Two disjoint increasing ω-chains, indexed by `Bool`, with a common least element `bot`
and a common greatest element `top`. -/
inductive TwoChain : Type u
  | bot
  | chain (b : Bool) (n : ℕ)
  | top

namespace TwoChain

/-- `bot` is below everything, everything is below `top`, and each chain is ordered as `ℕ`. -/
def le : TwoChain.{u} → TwoChain.{u} → Prop
  | bot, _ => True
  | _, top => True
  | chain b m, chain c n => b = c ∧ m ≤ n
  | _, _ => False

instance : PartialOrder TwoChain.{u} where
  le := le
  le_refl := by
    rintro (_ | ⟨b, n⟩ | _)
    all_goals first
      | exact trivial
      | exact ⟨rfl, le_refl n⟩
  le_trans := by
    rintro (_ | ⟨b₁, m⟩ | _) (_ | ⟨b₂, n⟩ | _) (_ | ⟨b₃, k⟩ | _) hab hbc
    all_goals first
      | exact trivial
      | exact (hab : False).elim
      | exact (hbc : False).elim
      | exact ⟨(hab : _ ∧ _).1.trans (hbc : _ ∧ _).1, (hab : _ ∧ _).2.trans (hbc : _ ∧ _).2⟩
  le_antisymm := by
    rintro (_ | ⟨b₁, m⟩ | _) (_ | ⟨b₂, n⟩ | _) hab hba
    all_goals first
      | rfl
      | exact (hab : False).elim
      | exact (hba : False).elim
      | (obtain ⟨rfl, h₁⟩ := (hab : _ ∧ _)
         exact congrArg (chain b₁) (Nat.le_antisymm h₁ (hba : _ ∧ _).2))

theorem bot_le (a : TwoChain.{u}) : bot ≤ a := by
  cases a <;> trivial

theorem le_top (a : TwoChain.{u}) : a ≤ top := by
  cases a <;> trivial

theorem chain_le_chain {b c : Bool} {m n : ℕ} : chain.{u} b m ≤ chain c n ↔ b = c ∧ m ≤ n :=
  Iff.rfl

theorem not_top_le_bot : ¬ (top.{u} ≤ bot) := id

/-- The supremum: the greatest element if there is one, otherwise `top`. -/
def sup (S : Set TwoChain.{u}) : TwoChain.{u} :=
  open Classical in if h : ∃ x ∈ S, ∀ y ∈ S, y ≤ x then h.choose else top

/-- A nonempty set with an upper bound other than `top` has a greatest element. -/
theorem exists_greatest {S : Set TwoChain.{u}} (hS : S.Nonempty) {u : TwoChain.{u}}
    (hu : u ∈ upperBounds S) (htop : u ≠ top) : ∃ x ∈ S, ∀ y ∈ S, y ≤ x := by
  classical
  obtain ⟨y₀, hy₀⟩ := hS
  cases u with
  | top => exact absurd rfl htop
  | bot =>
    refine ⟨y₀, hy₀, fun y hy => ?_⟩
    have h0 : y₀ = bot := le_antisymm (hu hy₀) (bot_le _)
    have h1 : y = bot := le_antisymm (hu hy) (bot_le _)
    rw [h0, h1]
  | chain b n =>
    by_cases hc : ∃ k, chain b k ∈ S
    · obtain ⟨k₀, hk₀⟩ := hc
      have hk₀n : k₀ ≤ n := (chain_le_chain.mp (hu hk₀)).2
      refine ⟨chain b (Nat.findGreatest (fun k => chain b k ∈ S) n),
        Nat.findGreatest_spec (P := fun k => chain b k ∈ S) hk₀n hk₀, fun y hy => ?_⟩
      cases y with
      | bot => exact bot_le _
      | top => exact (hu hy : False).elim
      | chain c k =>
        obtain ⟨rfl, hkn⟩ := chain_le_chain.mp (hu hy)
        exact chain_le_chain.mpr ⟨rfl, Nat.le_findGreatest hkn hy⟩
    · refine ⟨bot, ?_, fun y hy => ?_⟩
      · cases y₀ with
        | bot => exact hy₀
        | top => exact (hu hy₀ : False).elim
        | chain c k =>
          obtain ⟨rfl, -⟩ := chain_le_chain.mp (hu hy₀)
          exact (hc ⟨k, hy₀⟩).elim
      · cases y with
        | bot => exact bot_le _
        | top => exact (hu hy : False).elim
        | chain c k =>
          obtain ⟨rfl, -⟩ := chain_le_chain.mp (hu hy)
          exact (hc ⟨k, hy⟩).elim

theorem isLUB_sup {S : Set TwoChain.{u}} (hS : S.Nonempty) : IsLUB S (sup S) := by
  classical
  unfold sup
  split_ifs with h
  · exact ⟨h.choose_spec.2, fun _ hu => hu h.choose_spec.1⟩
  · refine ⟨fun y _ => le_top y, fun u hu => ?_⟩
    by_cases htop : u = top
    · rw [htop]
    · exact (h (exists_greatest hS hu htop)).elim

/-- The two chains form a dcpo; in fact every nonempty subset has a supremum. -/
def directedSup : DirectedSup TwoChain.{u} where
  sup := sup
  isLUB _ hS _ := isLUB_sup hS

/-- One chain together with `bot`. -/
def side (b : Bool) : Set TwoChain.{u} := {y | y = bot ∨ ∃ n, y = chain b n}

theorem side_isIdeal (b : Bool) : IsIdeal (side.{u} b) where
  lower := by
    rintro y z hzy (rfl | ⟨n, rfl⟩)
    · exact Or.inl (le_antisymm hzy (bot_le _))
    · cases z with
      | bot => exact Or.inl rfl
      | top => exact (hzy : False).elim
      | chain c k =>
        obtain ⟨rfl, -⟩ := chain_le_chain.mp hzy
        exact Or.inr ⟨k, rfl⟩
  nonempty := ⟨bot, Or.inl rfl⟩
  directed := by
    rintro y (rfl | ⟨m, rfl⟩) z (rfl | ⟨n, rfl⟩)
    · exact ⟨bot, Or.inl rfl, bot_le _, bot_le _⟩
    · exact ⟨chain b n, Or.inr ⟨n, rfl⟩, bot_le _, le_refl _⟩
    · exact ⟨chain b m, Or.inr ⟨m, rfl⟩, le_refl _, bot_le _⟩
    · exact ⟨chain b (max m n), Or.inr ⟨_, rfl⟩, chain_le_chain.mpr ⟨rfl, le_max_left _ _⟩,
        chain_le_chain.mpr ⟨rfl, le_max_right _ _⟩⟩

/-- Each chain has supremum `top`. -/
theorem sup_side (b : Bool) : sup (side.{u} b) = top := by
  classical
  unfold sup
  split_ifs with h
  · exfalso
    obtain ⟨x, hx, hmax⟩ := h
    rcases hx with rfl | ⟨n, rfl⟩
    · exact hmax (chain b 0) (Or.inr ⟨0, rfl⟩)
    · have h := chain_le_chain.mp (hmax (chain b (n + 1)) (Or.inr ⟨n + 1, rfl⟩))
      omega
  · rfl

/-- No nonzero element is way below `top`: each chain witnesses failure for the other. -/
theorem wayBelow_top {q : TwoChain.{u}} (h : WayBelow directedSup q top) : q = bot := by
  have hf := h (side false) (side_isIdeal false) (by rw [show directedSup.sup = sup from rfl,
    sup_side])
  have ht := h (side true) (side_isIdeal true) (by rw [show directedSup.sup = sup from rfl,
    sup_side])
  rcases hf with hf | ⟨m, rfl⟩
  · exact hf
  · rcases ht with ht | ⟨n, hn⟩
    · exact ht
    · cases hn

end TwoChain

end EffectiveDomainTheory.OrderedSet
