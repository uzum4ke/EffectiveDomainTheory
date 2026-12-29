import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedHistories
import EffectiveDomainTheory.PartialFunctions.Guarded.HistoryProducts
import EffectiveDomainTheory.PartialFunctions.OmegaCpos

/-!
# Delays which preserve suprema (§36.5)

Let `λ : ▷Hist D → Hist D` be such that `L = λ next` realizes the identity of `D`.

* `InverseDiagram.IsValueDelay λ`: this condition, for a supremum map of histories.
* `InverseDiagram.delayPoint λ = λ₀(*)`; **it is the least element of `D`**
  (`InverseDiagram.IsValueDelay.delayPoint_le`), since `λ₀(*) = L(d̄)₀ ≤ s_D(L(d̄)) = d`.
* `InverseDiagram.isValueDelay_prepend`: conversely, **prepending a least element is such a
  delay**, since the tail of `(⊥, x₀, x₁, …)` is the original history.
* `InverseDiagram.exists_valueDelay_iff`: **such a delay exists exactly when `D` has a least
  element**.
* `InverseDiagram.IsValueDelay.output_succ_le`: `L(v)₀ = ⊥` (`InverseDiagram.term_delay_zero`) and
  `L(v)_{n+1} ≤ v_n`, because `L(v)_{n+1}` depends only on `v_{≤ n}`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z : C} {𝒩 : NumeralObject C} {D : OmegaCat ρ}
variable [HasFiniteCoproducts C]

omit [HasFiniteCoproducts C] in
/-- An inequality may be checked where a numeral is zero and where it is a successor. -/
theorem NumeralObject.relates_of_cases (D : OmegaCat ρ) (n : T ⟶ 𝒩.N) {a b : T ⟶ D.carrier}
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ n = 𝒩.zeroAt S → D.relates (e ≫ a) (e ≫ b))
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N), e ≫ n = k ≫ 𝒩.succ →
      D.relates (e ≫ a) (e ≫ b)) : D.relates a b := by
  refine 𝒩.cases_on ρ n (fun S e he => ?_) fun S e k hk => ?_
  · rw [comp_lift]
    exact h₀ e he
  · rw [comp_lift]
    exact h₁ e k hk

namespace InverseDiagram

section Delays

variable (l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D)

/-- `L = λ next`. -/
def delayOf : Causal Z 𝒩 D D := next ρ (historyDiagram Z 𝒩 D) ≫ l

/-- **`L = λ next` realizes `id_D`.** -/
def IsValueDelay (s : Complete Z 𝒩 D ⟶ D.carrier) : Prop :=
  Realizes s s (delayOf l) (fst D.carrier Z)

/-- **`d₀ = λ₀(*)`**, at a parameter. -/
def delayPoint : Z ⟶ D.carrier := lastOf (prefixOf (laterZero ρ (historyDiagram Z 𝒩 D) ≫ l.arrow))

/-- At stage zero `L` has the value `λ₀(*)`. -/
theorem lastOutput_delay_zero (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z) (hw : w ≫ 𝒩.len D = 𝒩.zeroAt T) :
    lastOutput (delayOf l) w z = z ≫ delayPoint l := by
  rw [lastOutput, outputs, delayOf, comp_arrow, ← Category.assoc,
    next_zero ρ (by rw [atPrefix_stage, hw]), atPrefix_base, delayPoint, comp_lastOf,
    comp_prefixOf, ← Category.assoc]

/-- At stage `n + 1` the value of `L` depends only on the prefix of length `n`. -/
theorem lastOutput_delay_succ {w w' : T ⟶ 𝒩.Prefix D} (z : T ⟶ Z) {n : T ⟶ 𝒩.N}
    (hw : w ≫ 𝒩.len D = n ≫ 𝒩.succ) (h : Takes w n w') :
    lastOutput (delayOf l) w z =
      lastValue l (atPrefix w' z ≫ laterSucc ρ (historyDiagram Z 𝒩 D)) := by
  rw [lastOutput, outputs, delayOf, comp_arrow, ← Category.assoc,
    next_succ ρ (by rw [atPrefix_stage, hw]) (res_atPrefix h z)]

theorem term_delay_zero (φ : T ⟶ Complete Z 𝒩 D) :
    term (φ ≫ onComplete (delayOf l)) (𝒩.zeroAt T) = (φ ≫ familiesBase ρ _) ≫ delayPoint l := by
  rw [term_onComplete, lastOutput_delay_zero l _ _ (upTo_len _ _)]

theorem term_delay_succ (φ : T ⟶ Complete Z 𝒩 D) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (delayOf l)) (n ≫ 𝒩.succ) = lastValue l
      (atPrefix (upTo φ n) (φ ≫ familiesBase ρ _) ≫ laterSucc ρ (historyDiagram Z 𝒩 D)) := by
  rw [term_onComplete, lastOutput_delay_succ l _ (upTo_len _ _)
    (takes_upTo φ (𝒩.le_succ (𝒩.le_refl n)))]

variable {l} {s : Complete Z 𝒩 D ⟶ D.carrier}

/-- **`λ₀(*)` is least**: `λ₀(*) = L(d̄)₀ ≤ s_D(L(d̄)) = d`. -/
theorem IsValueDelay.delayPoint_le (h : IsValueDelay l s) (hs : IsHistorySup s)
    (sep : D.IsSeparated) (z : T ⟶ Z) (d : T ⟶ D.carrier) :
    D.relates (z ≫ delayPoint l) d := by
  have h₁ := term_delay_zero l (lift d z ≫ constantHistory Z 𝒩 D)
  rw [constantHistory_base] at h₁
  have h₂ := hs.term_le ((lift d z ≫ constantHistory Z 𝒩 D) ≫ onComplete (delayOf l))
    (𝒩.zeroAt T)
  rw [h₁, Category.assoc, realizes_iff_at.mp h, constantHistory_base, lift_fst, Category.assoc,
    constantHistory_sup hs sep] at h₂
  exact h₂

/-- **`L(v)_{n+1} ≤ v_n`**: replace `v` by the history `v^{[n]}` which stops at `v_n`; both have the
same value of `L` at `n + 1`, and `L(v^{[n]})_{n+1} ≤ v^{[n]}_{n+1} = v_n`. -/
theorem IsValueDelay.output_succ_le (h : IsValueDelay l s) (hs : IsHistorySup s)
    (sep : D.IsSeparated) (φ : T ⟶ Complete Z 𝒩 D) (n : T ⟶ 𝒩.N) :
    D.relates (term (φ ≫ onComplete (delayOf l)) (n ≫ 𝒩.succ)) (term φ n) := by
  obtain ⟨ψ, hb, hu, he⟩ := exists_repeat (upTo φ n) (φ ≫ familiesBase ρ _)
  rw [upTo_len] at hu
  have k₁ : term (φ ≫ onComplete (delayOf l)) (n ≫ 𝒩.succ) =
      term (ψ ≫ onComplete (delayOf l)) (n ≫ 𝒩.succ) := by
    rw [term_delay_succ, term_delay_succ, hu, hb]
  have k₂ := Realizes.term_le hs hs sep h ψ (n ≫ 𝒩.succ)
  have k₃ : term ψ (n ≫ 𝒩.succ) = term φ n := by
    have k := he (𝟙 T) (n ≫ 𝒩.succ)
    rw [Category.id_comp, Category.id_comp, entry_of_ge _ (by
      rw [upTo_len]; exact 𝒩.le_succ (𝒩.le_refl n))] at k
    exact k
  rw [k₁, ← k₃]
  rwa [lift_fst] at k₂

/-- `L(v)₀ ≤ v₀`, with equality to the least element. -/
theorem IsValueDelay.output_zero_le (h : IsValueDelay l s) (hs : IsHistorySup s)
    (sep : D.IsSeparated) (φ : T ⟶ Complete Z 𝒩 D) (d : T ⟶ D.carrier) :
    D.relates (term (φ ≫ onComplete (delayOf l)) (𝒩.zeroAt T)) d := by
  rw [term_delay_zero]
  exact h.delayPoint_le hs sep _ d

end Delays

/-! ## Prepending the least element -/

section Prepend

variable {b : 𝟙_ C ⟶ D.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)

theorem delayPoint_prepend : delayPoint (prepend Z 𝒩 hb) = toUnit Z ≫ b := by
  have k := prepend_zero (𝒩 := 𝒩) hb (𝟙 Z)
  rw [Category.id_comp] at k
  rw [delayPoint, k, prefixOf_atPrefix, lastOf, single_len]
  exact single_head _

/-- `(σ_D next)(x)₀ = ⊥`. -/
theorem term_prepend_zero (φ : T ⟶ Complete Z 𝒩 D) :
    term (φ ≫ onComplete (delayOf (prepend Z 𝒩 hb))) (𝒩.zeroAt T) = toUnit T ≫ b := by
  rw [term_delay_zero, delayPoint_prepend, ← Category.assoc, toUnit_unique (_ ≫ toUnit Z)]

/-- `(σ_D next)(x)_{n+1} = x_n`: the tail is the original history. -/
theorem term_prepend_succ (φ : T ⟶ Complete Z 𝒩 D) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (delayOf (prepend Z 𝒩 hb))) (n ≫ 𝒩.succ) = term φ n := by
  rw [term_delay_succ, lastValue, prepend_succ, prefixOf_atPrefix, consLeast_last,
    prefixOf_atPrefix, term]

/-- **Prepending the least element realizes the identity.** -/
theorem isValueDelay_prepend {s : Complete Z 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (sep : D.IsSeparated) : IsValueDelay (prepend Z 𝒩 hb) s :=
  realizes_iff_at.mpr fun T φ => by
    rw [lift_fst, ← Category.assoc]
    refine sep (hs.sup_le _ _ fun S e n => ?_) (hs.sup_le _ _ fun S e n => ?_)
    · rw [← Category.assoc e]
      refine relates_of_cases D n (fun V d hd => ?_) fun V d k hk => ?_
      · rw [comp_term, hd, ← Category.assoc, term_prepend_zero]
        exact hb _
      · rw [comp_term, hk, ← Category.assoc, term_prepend_succ, ← Category.assoc e φ,
          ← Category.assoc d (e ≫ φ)]
        exact hs.term_le _ _
    · have k := hs.term_le ((e ≫ φ) ≫ onComplete (delayOf (prepend Z 𝒩 hb))) (n ≫ 𝒩.succ)
      rwa [term_prepend_succ, Category.assoc, Category.assoc, ← Category.assoc φ] at k

/-- **A delay `λ` for which `λ next` realizes `id_D` exists exactly when `D` has a least
element.** -/
theorem exists_valueDelay_iff {s : Complete (𝟙_ C) 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (sep : D.IsSeparated) :
    (∃ l : later ρ (historyDiagram (𝟙_ C) 𝒩 D) ⟶ historyDiagram (𝟙_ C) 𝒩 D, IsValueDelay l s) ↔
      IsPointed D :=
  ⟨fun ⟨l, h⟩ => ⟨delayPoint l, fun T a => h.delayPoint_le hs sep (toUnit T) a⟩,
    fun ⟨_, hb⟩ => ⟨prepend (𝟙_ C) 𝒩 hb, isValueDelay_prepend hb hs sep⟩⟩

end Prepend

end InverseDiagram

end EffectiveDomainTheory
