import EffectiveDomainTheory.TotalityExample

/-!
# Finite partial graphs are bounded (§7.7.1)

§7.7.1: "If it were, Lemma 7.23 applied to any total recursive function would produce a finite
partial function that was total, which is impossible on `N`." Internally, every Kuratowski-finite
subset `A ⊆ N × N` has a bound on its first coordinates, `∃k ∀p ∈ A. fst p < k`
(`FinitePower.exists_firstBound`), by induction on finite subsets (`FinitePower.induction`): the empty
set is bounded by `0`, and `A ∪ {x}` by `(fst x + 1) + k` when `A` is bounded by `k`. By
irreflexivity of `<`, a finite subset is undefined at its bound (`FinitePower.degenerate_of_mem`).

* `NumeralObject.add_assoc`: `(a + d) + y = a + (d + y)`, by induction on `a`.
* `NumeralObject.lt_add_left`: `i < k ⇒ i < a + k`, and `NumeralObject.lt_succ_add`:
  `x < (x + 1) + k`; `k + j < k` is impossible (`NumeralObject.degenerate_of_add_lt`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T : C}

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-- **Associativity of addition**, `(a + d) + y = a + (d + y)`. -/
theorem add_assoc (a d y : T ⟶ 𝒩.N) :
    lift (lift a d ≫ 𝒩.add) y ≫ 𝒩.add = lift a (lift d y ≫ 𝒩.add) ≫ 𝒩.add := by
  have hf : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ 𝒩.N ⊗ 𝒩.N),
      lift n γ ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add) (snd _ _ ≫ snd _ _) ≫
        𝒩.add = lift (lift n (γ ≫ fst _ _) ≫ 𝒩.add) (γ ≫ snd _ _) ≫ 𝒩.add := by
    intro T n γ
    simp only [comp_lift_assoc, lift_fst, lift_snd_assoc]
  have hg : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ 𝒩.N ⊗ 𝒩.N),
      lift n γ ≫ lift (fst _ _) (snd _ _ ≫ 𝒩.add) ≫ 𝒩.add = lift n (γ ≫ 𝒩.add) ≫ 𝒩.add := by
    intro T n γ
    simp only [comp_lift_assoc, lift_fst, lift_snd_assoc]
  have k := 𝒩.induction_eq (Γ := 𝒩.N ⊗ 𝒩.N)
    (f := lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add) (snd _ _ ≫ snd _ _) ≫ 𝒩.add)
    (g := lift (fst _ _) (snd _ _ ≫ 𝒩.add) ≫ 𝒩.add)
    (fun T γ => by
      rw [hf, hg, zero_add, zero_add, ← comp_lift, lift_fst_snd, Category.comp_id])
    (fun T n γ h => by
      rw [hf, hg, succ_add, succ_add, succ_add, ← hf, ← hg, h])
    a (lift d y)
  rwa [hf, hg, lift_fst, lift_snd] at k

/-- `i < k ⇒ i < a + k`. -/
theorem lt_add_left {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i k)) (a : T ⟶ 𝒩.N) :
    𝒩.lt.Factors (lift i (lift a k ≫ 𝒩.add)) :=
  (𝒩.factors_lt _ _).mpr (((𝒩.factors_lt i k).mp h).map fun S e ⟨d, hd⟩ =>
    ⟨lift (e ≫ a) d ≫ 𝒩.add, by rw [𝒩.add_assoc, hd, comp_lift_assoc]⟩)

/-- `x < (x + 1) + k`. -/
theorem lt_succ_add (x k : T ⟶ 𝒩.N) :
    𝒩.lt.Factors (lift x (lift (x ≫ 𝒩.succ) k ≫ 𝒩.add)) :=
  (𝒩.factors_lt _ _).mpr (Locally.here ⟨k, by
    simp only [Category.id_comp]
    exact 𝒩.add_comm _ _⟩)

variable (ρ) in
/-- `k + j < k` makes the context degenerate: `d + ((k + j) + 1) = (d + j) + (k + 1)`. -/
theorem degenerate_of_add_lt {k j : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift (lift k j ≫ 𝒩.add) k)) :
    Truth.Degenerate ρ T :=
  ApproximationPresentation.degenerate_of_locally (((𝒩.factors_lt _ k).mp h).map
    fun S e ⟨d, hd⟩ => 𝒩.degenerate_of_add_succ_eq ρ (lift d (e ≫ j) ≫ 𝒩.add) (e ≫ k) (by
      rw [𝒩.add_assoc, 𝒩.add_succ, 𝒩.add_comm (e ≫ j) (e ≫ k)]
      simpa only [Category.assoc, comp_lift_assoc] using hd))

end NumeralObject

namespace FinitePower

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- `∃k ∀p [p ∈ A ⇒ fst p < k]`, in the context `(A, γ)`. -/
def boundedLocus : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ 𝟙_ C) :=
  existsOn 𝒩.N (forallOn ρ (𝒩.N ⊗ 𝒩.N) (implies ρ
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N)))
    (pull (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) 𝒩.lt)))

theorem factors_boundedLocus (A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) (γ : T ⟶ 𝟙_ C) :
    (boundedLocus ρ 𝒩).Factors (lift A γ) ↔ Locally T (fun S e => ∃ k : S ⟶ 𝒩.N,
      ∀ ⦃S' : C⦄ (e' : S' ⟶ S) (q : S' ⟶ 𝒩.N ⊗ 𝒩.N), Mem ρ q (e' ≫ e ≫ A) →
        𝒩.lt.Factors (lift (q ≫ fst _ _) (e' ≫ k))) := by
  simp only [boundedLocus, holds_existsOn, holds_forallOn, holds_implies, holds_pull, comp_lift,
    lift_fst, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  constructor
  · exact fun h => h.map fun S e ⟨k, hk⟩ => ⟨k, fun S' e' q hq => by
      simpa only [Category.id_comp] using
        hk e' q (𝟙 _) (by simpa only [Category.id_comp] using hq)⟩
  · exact fun h => h.map fun S e ⟨k, hk⟩ => ⟨k, fun S' e' q S'' d hd => by
      simpa only [Category.assoc] using
        hk (d ≫ e') (d ≫ q) (by simpa only [Category.assoc] using hd)⟩

/-- **Finite subsets of `N × N` are bounded** in their first coordinates: `∃k ∀p ∈ A. fst p < k`.
The empty set is bounded by `0`, and `A ∪ {x}` by `(fst x + 1) + k`. -/
theorem exists_firstBound {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors A) :
    Locally T (fun S e => ∃ k : S ⟶ 𝒩.N, ∀ ⦃S' : C⦄ (e' : S' ⟶ S) (q : S' ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ q (e' ≫ e ≫ A) → 𝒩.lt.Factors (lift (q ≫ fst _ _) (e' ≫ k))) := by
  refine (factors_boundedLocus 𝒩 A (toUnit T)).mp (induction 𝒩 (boundedLocus ρ 𝒩)
    (fun T γ => ?_) (fun T A x γ _ ih => ?_) hA (toUnit T))
  · rw [factors_boundedLocus]
    refine Locally.here ⟨𝒩.zeroAt T, fun S' e' q hq => ?_⟩
    rw [Category.id_comp, ← Category.assoc, mem_empty] at hq
    exact hq.factors _ _
  · rw [factors_boundedLocus] at ih ⊢
    refine ih.map fun S e ⟨k, hk⟩ =>
      ⟨lift (e ≫ x ≫ fst _ _ ≫ 𝒩.succ) k ≫ 𝒩.add, fun S' e' q hq => ?_⟩
    rw [comp_adjoin, comp_adjoin] at hq
    have hR := mem_adjoin_cases hq
      (pull (lift (q ≫ fst _ _) (e' ≫ lift (e ≫ x ≫ fst _ _ ≫ 𝒩.succ) k ≫ 𝒩.add)) 𝒩.lt)
      (fun S'' d hd => ?_) (fun S'' d hd => ?_)
    · rwa [holds_pull, Category.id_comp] at hR
    · have k' := 𝒩.lt_add_left (hk (d ≫ e') (d ≫ q) (by simpa only [Category.assoc] using hd))
        (d ≫ e' ≫ e ≫ x ≫ fst _ _ ≫ 𝒩.succ)
      simp only [holds_pull, comp_lift, comp_lift_assoc, Category.assoc] at k' ⊢
      exact k'
    · have k' := 𝒩.lt_succ_add (d ≫ e' ≫ e ≫ x ≫ fst _ _) (d ≫ e' ≫ k)
      have hq' : d ≫ q ≫ fst _ _ = d ≫ e' ≫ e ≫ x ≫ fst _ _ := by
        rw [← Category.assoc d q, hd]
        simp only [Category.assoc]
      simp only [holds_pull, comp_lift, comp_lift_assoc, Category.assoc, hq'] at k' ⊢
      exact k'

/-- **A finite subset of `N × N` is undefined at its bound**: `(k, m) ∈ A` with `k` a bound makes
the context degenerate. -/
theorem degenerate_of_mem {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} {k m : T ⟶ 𝒩.N}
    (hk : ∀ ⦃S' : C⦄ (e' : S' ⟶ T) (q : S' ⟶ 𝒩.N ⊗ 𝒩.N), Mem ρ q (e' ≫ A) →
      𝒩.lt.Factors (lift (q ≫ fst _ _) (e' ≫ k)))
    (h : Mem ρ (lift k m) A) : Truth.Degenerate ρ T := by
  have k' := hk (𝟙 T) (lift k m) (by rwa [Category.id_comp])
  rw [lift_fst, Category.id_comp] at k'
  exact 𝒩.degenerate_of_lt_self ρ k'

end FinitePower

end EffectiveDomainTheory
