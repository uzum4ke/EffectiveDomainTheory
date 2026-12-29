import EffectiveDomainTheory.PartialFunctions.OmegaCpos

/-!
# Synthetic continuity (Theorem 35.5, second half)

Let the model principles of §35.2 hold.

* **`Σ`-predicates on an ω-cpo are Scott open for sequences.** Let `X` be an ω-cpo and let
  `P ⊆ X × Γ` be `Σ`-classified. Then `P` is upper (`ModelPrinciples.sigma_upper`), and
  `P(⋁ₙ aₙ)` implies `∃n. P(aₙ)` (`ModelPrinciples.sigma_inductive`).

  For a truth value `s = ∃j. D(j)` in `Σ` one forms an increasing sequence which is `x` until a
  hit of `D` and `x'` from then on (`ModelPrinciples.exists_switch`), or which follows `a` until a
  hit and then stops (`ModelPrinciples.exists_freeze`). If the conclusion failed, the value of `P`
  at its supremum would be `¬s`, so `Σ` would be closed under complements. This is impossible, and
  the conclusion follows by Markov's principle.
* **Theorem 35.5, continuity.** Every internal map from an ω-cpo to a domain is monotone
  (`ModelPrinciples.monotone`) and preserves the suprema of increasing sequences
  (`ModelPrinciples.preserves_sup`). The map may have parameters. For a compact `b` of the base,
  `b ≤ f(x)` is `Σ`-classified in `x` (`ModelPrinciples.admissible_basic_le`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T W Y Z Γ Δ : C}

open NumeralObject

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} {X : OmegaCat ρ}

/-! ## Sequences controlled by a decidable set of stages -/

/-- The sequence which is `x` until the first hit of `D` and `x'` afterwards. Its supremum is `x'`
if there is a hit, and `x` if there is none. -/
theorem exists_switch (hX : 𝒩.IsOmegaCpo X) {D : Subobject (𝒩.N ⊗ W)}
    (hD : Truth.IsDecidable ρ D) {x x' : W ⟶ X.carrier} (hx : X.relates x x') :
    ∃ z : W ⟶ X.carrier,
      (∀ ⦃T : C⦄ (w : T ⟶ W), (existsOn 𝒩.N D).Factors w → w ≫ z = w ≫ x') ∧
      (∀ ⦃T : C⦄ (w : T ⟶ W), (Truth.neg ρ (existsOn 𝒩.N D)).Factors w → w ≫ z = w ≫ x) := by
  let q : 𝒩.N ⊗ W ⟶ X.carrier := 𝒩.recP x
    (Truth.cond (hD.pull (fst _ X.carrier)) (fst _ _ ≫ snd _ _ ≫ x') (snd _ _))
  have q0 : ∀ {T : C} (w : T ⟶ W), lift (𝒩.zeroAt T) w ≫ q = w ≫ x := fun w => 𝒩.recP_zero _ _ w
  have q1 : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), D.Factors (lift n w) →
      lift (n ≫ 𝒩.succ) w ≫ q = w ≫ x' := by
    intro T n w h
    rw [𝒩.recP_succ, Truth.cond_pos _ _ _ (by rwa [holds_pull, lift_fst]), lift_fst_assoc,
      lift_snd_assoc]
  have q2 : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), (Truth.neg ρ D).Factors (lift n w) →
      lift (n ≫ 𝒩.succ) w ≫ q = lift n w ≫ q := by
    intro T n w h
    rw [𝒩.recP_succ, Truth.cond_neg _ _ _ (by rwa [← Truth.pull_neg, holds_pull, lift_fst]),
      lift_snd]
  -- every term is below `x'`
  have hle : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), X.relates (lift n w ≫ q) (w ≫ x') := by
    intro T n w
    let A : Subobject (𝒩.N ⊗ W) := pull (lift q (snd _ _ ≫ x')) X.matrix
    have hA : ∀ {S : C} (n : S ⟶ 𝒩.N) (w : S ⟶ W), A.Factors (lift n w) ↔
        X.relates (lift n w ≫ q) (w ≫ x') := by
      intro S n w
      rw [holds_pull, comp_lift, lift_snd_assoc]
    refine (hA n w).mp (𝒩.induction A (fun S w => (hA _ w).mpr ?_) (fun S n w ih => ?_) n w)
    · rw [q0]
      exact X.reindex w hx
    · refine hD.by_cases (lift n w) (fun V e he => ?_) (fun V e he => ?_)
      · rw [comp_lift] at he ⊢
        rw [← Category.assoc, hA, q1 _ _ he]
        exact X.refl _
      · rw [comp_lift] at he ⊢
        rw [← Category.assoc, hA, q2 _ _ he, ← hA, ← comp_lift]
        exact holds_precomp ih e
  have hq : 𝒩.IsIncreasing X q := fun T n w => by
    refine hD.by_cases (lift n w) (fun V e he => ?_) (fun V e he => ?_)
    · rw [comp_lift] at he
      simp only [comp_lift, ← Category.assoc]
      rw [q1 _ _ he]
      exact hle _ _
    · rw [comp_lift] at he
      simp only [comp_lift, ← Category.assoc]
      rw [q2 _ _ he]
      exact X.refl _
  obtain ⟨z, hz⟩ := hX.exists_sup q hq
  refine ⟨z, fun T w h => ?_, fun T w h => ?_⟩
  · refine hX.separated ((hz w _).mpr fun S e n => ?_) ?_
    · rw [← Category.assoc]
      exact hle _ _
    · obtain ⟨S, d, hd, n, hn⟩ := (holds_existsOn ..).mp h
      refine X.reflect d ?_
      have k := hz.le (n ≫ 𝒩.succ) (d ≫ w)
      rw [q1 _ _ hn] at k
      simpa only [Category.assoc] using k
  · -- without a hit the sequence is constant
    have hc : ∀ {S : C} (n : S ⟶ 𝒩.N) (s : S ⟶ T), lift n (s ≫ w) ≫ q = s ≫ w ≫ x := by
      intro S n s
      have k := 𝒩.induction_eq (f := 𝒩.N ◁ w ≫ q) (g := snd _ _ ≫ w ≫ x)
        (fun S s => by rw [← Category.assoc, lift_whiskerLeft, q0, lift_snd_assoc, Category.assoc])
        (fun S n s ih => by
          rw [← Category.assoc, lift_whiskerLeft, lift_snd_assoc] at ih ⊢
          rw [q2, ih]
          refine (Truth.holds_neg ..).mpr fun V e he => ?_
          refine Truth.degenerate_of_neg (holds_precomp h (e ≫ s)) ?_
          rw [holds_existsOn]
          refine Locally.here ⟨e ≫ n, ?_⟩
          rw [Category.id_comp, Category.assoc, ← comp_lift]
          exact he) n s
      rwa [← Category.assoc, lift_whiskerLeft, lift_snd_assoc] at k
    refine hX.separated ((hz w _).mpr fun S e n => ?_) ?_
    · rw [hc]
      exact X.refl _
    · have k := hz.le (𝒩.zeroAt T) w
      rwa [q0] at k

/-- The sequence which follows `a` until the first hit of `D` and then stops. Its supremum is a
term of `a` if there is a hit, and the supremum of `a` if there is none. -/
theorem exists_freeze (hX : 𝒩.IsOmegaCpo X) {D : Subobject (𝒩.N ⊗ W)}
    (hD : Truth.IsDecidable ρ D) {a : 𝒩.N ⊗ W ⟶ X.carrier} (ha : 𝒩.IsIncreasing X a)
    {s : W ⟶ X.carrier} (hs : 𝒩.IsChainSup X a s) :
    ∃ z : W ⟶ X.carrier,
      (∀ ⦃T : C⦄ (w : T ⟶ W), (existsOn 𝒩.N D).Factors w →
        Locally T (fun S d => ∃ n : S ⟶ 𝒩.N, d ≫ w ≫ z = lift n (d ≫ w) ≫ a)) ∧
      (∀ ⦃T : C⦄ (w : T ⟶ W), (Truth.neg ρ (existsOn 𝒩.N D)).Factors w → w ≫ z = w ≫ s) := by
  -- `b n` is true while there is no hit below `n`
  let b : 𝒩.N ⊗ W ⟶ (Two.obj ρ).carrier := 𝒩.recP (toUnit _ ≫ Two.one ρ)
    (Truth.cond (hD.pull (fst _ _)) (toUnit _ ≫ Two.zero ρ) (snd _ _))
  have b0 : ∀ {T : C} (w : T ⟶ W), lift (𝒩.zeroAt T) w ≫ b = toUnit T ≫ Two.one ρ := by
    intro T w
    rw [𝒩.recP_zero, ← Category.assoc, comp_toUnit]
  have b1 : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), D.Factors (lift n w) →
      lift (n ≫ 𝒩.succ) w ≫ b = toUnit T ≫ Two.zero ρ := by
    intro T n w h
    rw [𝒩.recP_succ, Truth.cond_pos _ _ _ (by rwa [holds_pull, lift_fst]), ← Category.assoc,
      comp_toUnit]
  have b2 : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), (Truth.neg ρ D).Factors (lift n w) →
      lift (n ≫ 𝒩.succ) w ≫ b = lift n w ≫ b := by
    intro T n w h
    rw [𝒩.recP_succ, Truth.cond_neg _ _ _ (by rwa [← Truth.pull_neg, holds_pull, lift_fst]),
      lift_snd]
  let H : Subobject (𝒩.N ⊗ W) := Two.support b
  have hH : Truth.IsDecidable ρ H := Two.isDecidable_support b
  -- the sequence
  let next : (𝒩.N ⊗ W) ⊗ X.carrier ⟶ 𝒩.N ⊗ W := fst _ _ ≫ 𝒩.succ ▷ W
  let q : 𝒩.N ⊗ W ⟶ X.carrier := 𝒩.recP (lift (𝒩.zeroAt W) (𝟙 W) ≫ a)
    (Truth.cond (hH.pull next) (next ≫ a) (snd _ _))
  have q0 : ∀ {T : C} (w : T ⟶ W), lift (𝒩.zeroAt T) w ≫ q = lift (𝒩.zeroAt T) w ≫ a := by
    intro T w
    rw [𝒩.recP_zero, ← Category.assoc, comp_lift, comp_zeroAt, Category.comp_id]
  have hnext : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W) (x : T ⟶ X.carrier),
      lift (lift n w) x ≫ next = lift (n ≫ 𝒩.succ) w := by
    intro T n w x
    simp only [next, lift_fst_assoc, lift_whiskerRight]
  have q1 : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), H.Factors (lift (n ≫ 𝒩.succ) w) →
      lift (n ≫ 𝒩.succ) w ≫ q = lift (n ≫ 𝒩.succ) w ≫ a := by
    intro T n w h
    rw [𝒩.recP_succ, Truth.cond_pos _ _ _ (by rwa [holds_pull, hnext]), ← Category.assoc, hnext]
  have q2 : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W),
      (Truth.neg ρ H).Factors (lift (n ≫ 𝒩.succ) w) →
        lift (n ≫ 𝒩.succ) w ≫ q = lift n w ≫ q := by
    intro T n w h
    rw [𝒩.recP_succ, Truth.cond_neg _ _ _ (by rwa [← Truth.pull_neg, holds_pull, hnext]),
      lift_snd]
  -- every term is below the corresponding term of `a`
  have hle : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W),
      X.relates (lift n w ≫ q) (lift n w ≫ a) := by
    intro T n w
    let A : Subobject (𝒩.N ⊗ W) := pull (lift q a) X.matrix
    have hA : ∀ {S : C} (n : S ⟶ 𝒩.N) (w : S ⟶ W), A.Factors (lift n w) ↔
        X.relates (lift n w ≫ q) (lift n w ≫ a) := by
      intro S n w
      rw [holds_pull, comp_lift]
    refine (hA n w).mp (𝒩.induction A (fun S w => (hA _ w).mpr ?_) (fun S n w ih => ?_) n w)
    · rw [q0]
      exact X.refl _
    · refine hH.by_cases (lift (n ≫ 𝒩.succ) w) (fun V e he => ?_) (fun V e he => ?_)
      · rw [comp_lift, ← Category.assoc] at he ⊢
        rw [hA, q1 _ _ he]
        exact X.refl _
      · rw [comp_lift, ← Category.assoc] at he ⊢
        rw [hA, q2 _ _ he]
        refine X.trans ((hA _ _).mp ?_) (ha _ _)
        rw [← comp_lift]
        exact holds_precomp ih e
  have hq : 𝒩.IsIncreasing X q := fun T n w => by
    refine hH.by_cases (lift (n ≫ 𝒩.succ) w) (fun V e he => ?_) (fun V e he => ?_)
    · rw [comp_lift, ← Category.assoc] at he
      simp only [comp_lift, ← Category.assoc]
      rw [q1 _ _ he]
      exact X.trans (hle _ _) (ha _ _)
    · rw [comp_lift, ← Category.assoc] at he
      simp only [comp_lift, ← Category.assoc]
      rw [q2 _ _ he]
      exact X.refl _
  -- every term is a term of `a`
  have hterm : ∀ {T : C} (n : T ⟶ 𝒩.N) (w : T ⟶ W), Locally T (fun S d =>
      ∃ m : S ⟶ 𝒩.N, d ≫ lift n w ≫ q = lift m (d ≫ w) ≫ a) := by
    intro T n w
    let F : Subobject (𝒩.N ⊗ (𝒩.N ⊗ W)) :=
      pull (lift (snd _ _ ≫ q) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ a)) (graph (𝟙 X.carrier))
    have hF : ∀ {S : C} (m n : S ⟶ 𝒩.N) (w : S ⟶ W), F.Factors (lift m (lift n w)) ↔
        lift n w ≫ q = lift m w ≫ a := by
      intro S m n w
      simp only [F, holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd,
        factors_graph_id]
    have hE : ∀ {S : C} (n : S ⟶ 𝒩.N) (w : S ⟶ W), (existsOn 𝒩.N F).Factors (lift n w) ↔
        Locally S (fun V d => ∃ m : V ⟶ 𝒩.N, d ≫ lift n w ≫ q = lift m (d ≫ w) ≫ a) := by
      intro S n w
      simp only [holds_existsOn, comp_lift, hF, comp_lift_assoc]
    refine (hE n w).mp (𝒩.induction _ (fun S w => (hE _ w).mpr (Locally.here ⟨𝒩.zeroAt S, ?_⟩))
      (fun S n w ih => ?_) n w)
    · rw [Category.id_comp, Category.id_comp, q0]
    · refine hH.by_cases (lift (n ≫ 𝒩.succ) w) (fun V e he => ?_) (fun V e he => ?_)
      · rw [comp_lift, ← Category.assoc] at he ⊢
        refine (hE _ _).mpr (Locally.here ⟨(e ≫ n) ≫ 𝒩.succ, ?_⟩)
        rw [Category.id_comp, Category.id_comp, q1 _ _ he]
      · rw [comp_lift, ← Category.assoc] at he ⊢
        refine (hE _ _).mpr ?_
        rw [q2 _ _ he]
        refine (hE _ _).mp ?_
        rw [← comp_lift]
        exact holds_precomp ih e
  obtain ⟨z, hz⟩ := hX.exists_sup q hq
  refine ⟨z, fun T w h => ?_, fun T w h => ?_⟩
  · -- after a hit at `i` the sequence is constant
    refine ((holds_existsOn ..).mp h).bind fun S d ⟨i, hi⟩ => ?_
    have hstop : ∀ {V : C} (e : V ⟶ S) (c : V ⟶ 𝒩.N),
        lift (lift c (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add) (e ≫ d ≫ w) ≫ b = toUnit V ≫ Two.zero ρ ∧
        lift (lift c (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add) (e ≫ d ≫ w) ≫ q =
          e ≫ lift (i ≫ 𝒩.succ) (d ≫ w) ≫ q := by
      let m : 𝒩.N ⊗ S ⟶ 𝒩.N ⊗ W :=
        lift (lift (fst _ _) (snd _ _ ≫ i ≫ 𝒩.succ) ≫ 𝒩.add) (snd _ _ ≫ d ≫ w)
      have hm : ∀ {V : C} (c : V ⟶ 𝒩.N) (e : V ⟶ S), lift c e ≫ m =
          lift (lift c (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add) (e ≫ d ≫ w) := by
        intro V c e
        simp only [m, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc]
      have hb : ∀ {V : C} (c : V ⟶ 𝒩.N) (e : V ⟶ S),
          lift c e ≫ m ≫ b = lift c e ≫ toUnit _ ≫ Two.zero ρ := fun c e =>
        𝒩.induction_eq (fun V e => by
          rw [← Category.assoc, hm, 𝒩.zero_add, ← Category.assoc, b1, comp_toUnit_assoc]
          rw [← comp_lift]
          exact holds_precomp hi e)
        (fun V c e ih => by
          rw [← Category.assoc, hm, comp_toUnit_assoc] at ih ⊢
          rw [succ_add]
          refine hD.hom_ext (lift (lift c (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add) (e ≫ d ≫ w))
            (fun U f hf => ?_) (fun U f hf => ?_)
          · rw [comp_lift] at hf
            rw [← Category.assoc, comp_lift, ← Category.assoc, b1 _ _ hf, ← Category.assoc,
              comp_toUnit]
          · rw [comp_lift] at hf
            rw [← Category.assoc, comp_lift, ← Category.assoc, b2 _ _ hf, ← ih]
            simp only [comp_lift_assoc]) c e
      intro V e c
      refine ⟨?_, ?_⟩
      · have k := hb c e
        rwa [← Category.assoc, hm, comp_toUnit_assoc] at k
      · have k := 𝒩.induction_eq (f := m ≫ q)
          (g := snd _ _ ≫ lift (i ≫ 𝒩.succ) (d ≫ w) ≫ q)
          (fun V e => by
            rw [← Category.assoc, hm, 𝒩.zero_add, lift_snd_assoc, comp_lift_assoc])
          (fun V c e ih => by
            rw [← Category.assoc, hm, lift_snd_assoc] at ih ⊢
            rw [succ_add, q2, ih]
            have k := hb (c ≫ 𝒩.succ) e
            rw [← Category.assoc, hm, comp_toUnit_assoc, succ_add] at k
            exact (Two.not_holds_support b _).mpr k) c e
        rwa [← Category.assoc, hm, lift_snd_assoc] at k
    refine (hterm (i ≫ 𝒩.succ) (d ≫ w)).map fun V e ⟨m, hm⟩ => ⟨m, ?_⟩
    have hzw : (d ≫ w) ≫ z = lift (i ≫ 𝒩.succ) (d ≫ w) ≫ q := by
      refine hX.separated ((hz _ _).mpr fun U f n => ?_) (hz.le _ _)
      refine hq.le_of_le (f ≫ i ≫ 𝒩.succ) n (f ≫ d ≫ w) _ ?_ fun U' f' c => ?_
      · rw [← comp_lift, Category.assoc]
        exact X.refl _
      · have k := (hstop (f' ≫ f) c).2
        simp only [Category.assoc] at k ⊢
        rw [k]
        exact X.refl _
    simp only [Category.assoc] at hzw hm ⊢
    rw [hzw, hm]
  · -- without a hit the sequence is `a`
    have hall : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T), lift n (e ≫ w) ≫ b = toUnit S ≫ Two.one ρ := by
      intro S n e
      have k := 𝒩.induction_eq (f := 𝒩.N ◁ w ≫ b) (g := toUnit _ ≫ Two.one ρ)
        (fun S s => by
          rw [← Category.assoc, lift_whiskerLeft, b0, ← Category.assoc, comp_toUnit])
        (fun S n s ih => by
          rw [← Category.assoc, lift_whiskerLeft, ← Category.assoc, comp_toUnit] at ih ⊢
          rw [b2, ih]
          refine (Truth.holds_neg ..).mpr fun V e he => ?_
          refine Truth.degenerate_of_neg (holds_precomp h (e ≫ s)) ?_
          rw [holds_existsOn]
          refine Locally.here ⟨e ≫ n, ?_⟩
          rw [Category.id_comp, Category.assoc, ← comp_lift]
          exact he) n e
      rwa [← Category.assoc, lift_whiskerLeft, ← Category.assoc, comp_toUnit] at k
    have heq : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T), lift n (e ≫ w) ≫ q = lift n (e ≫ w) ≫ a := by
      intro S n e
      have k : 𝒩.N ◁ w ≫ q = 𝒩.N ◁ w ≫ a := 𝒩.natCases_ext
        (fun S s => by rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, q0])
        (fun S n s => by
          rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, q1]
          exact (Two.holds_support b _).mpr (hall _ _))
      have k := congrArg (lift n e ≫ ·) k
      simpa only [← Category.assoc, lift_whiskerLeft] using k
    refine hX.separated ((hz w _).mpr fun S e n => ?_) ((hs w _).mpr fun S e n => ?_)
    · rw [heq, ← Category.assoc]
      exact hs.le _ _
    · rw [← heq, ← Category.assoc]
      exact hz.le _ _

/-! ## `Σ`-predicates on an ω-cpo -/

variable (hM : ModelPrinciples ρ σ 𝒩) (hX : 𝒩.IsOmegaCpo X)
include hM hX

/-- **A `Σ`-predicate on an ω-cpo is upper.** -/
theorem sigma_upper {P : Subobject (X.carrier ⊗ Γ)} (hP : Admissible ρ σ P)
    {x x' : T ⟶ X.carrier} (hx : X.relates x x') (γ : T ⟶ Γ) (h : P.Factors (lift x γ)) :
    P.Factors (lift x' γ) := by
  refine hM.of_not_not hP ((Truth.holds_neg ..).mpr fun S e he => ?_)
  refine hM.degenerate_of_complements fun Δ t K hK => ?_
  obtain ⟨W, q, hq, D, hD, hKD⟩ := (hM.rosolini K).mp hK
  obtain ⟨z, hz₁, hz₀⟩ := exists_switch (ρ := ρ) hX hD (X.reindex ((q ≫ t) ≫ e) hx)
  refine admissible_of_cover q _ ?_
  have key : pull q (Truth.neg ρ K) = pull (lift z (((q ≫ t) ≫ e) ≫ γ)) P := by
    rw [Truth.pull_neg, hKD]
    refine eq_of_holds fun V w => ?_
    rw [holds_pull, comp_lift]
    constructor
    · intro hw
      rw [hz₀ w hw, ← comp_lift, ← comp_lift]
      exact holds_precomp (holds_precomp h _) w
    · intro hw
      refine (Truth.holds_neg ..).mpr fun U f hf => ?_
      have k := holds_precomp hw f
      rw [comp_lift, ← Category.assoc, ← Category.assoc f w (_ ≫ γ), hz₁ _ hf, ← comp_lift,
        ← comp_lift] at k
      refine Truth.degenerate_of_neg (holds_precomp he ((f ≫ w) ≫ q ≫ t)) ?_
      simpa only [Category.assoc] using k
  change Admissible ρ σ (pull q (Truth.neg ρ K))
  rw [key]
  exact admissible_pullback ρ σ _ hP

/-- **A `Σ`-predicate on an ω-cpo is inaccessible by increasing sequences**: if it holds at the
supremum it holds at some term. -/
theorem sigma_inductive {P : Subobject (X.carrier ⊗ Γ)} (hP : Admissible ρ σ P)
    {a : 𝒩.N ⊗ T ⟶ X.carrier} (ha : 𝒩.IsIncreasing X a) {s : T ⟶ X.carrier}
    (hs : 𝒩.IsChainSup X a s) (γ : T ⟶ Γ) (h : P.Factors (lift s γ)) :
    Locally T (fun S d => ∃ n : S ⟶ 𝒩.N, P.Factors (lift (lift n d ≫ a) (d ≫ γ))) := by
  let Q : Subobject (𝒩.N ⊗ T) := pull (lift a (snd _ _ ≫ γ)) P
  have hQ : ∀ {S : C} (n : S ⟶ 𝒩.N) (d : S ⟶ T), Q.Factors (lift n d) ↔
      P.Factors (lift (lift n d ≫ a) (d ≫ γ)) := by
    intro S n d
    rw [holds_pull, comp_lift, lift_snd_assoc]
  have hQa : Admissible ρ σ (existsOn 𝒩.N Q) :=
    hM.overt.admissible_existsOn (admissible_pullback ρ σ _ hP)
  suffices hh : (existsOn 𝒩.N Q).Factors (𝟙 T) by
    have k := (holds_existsOn ..).mp hh
    simpa only [Category.comp_id, hQ] using k
  refine hM.of_not_not hQa ((Truth.holds_neg ..).mpr fun S e he => ?_)
  refine hM.degenerate_of_complements fun Δ t K hK => ?_
  obtain ⟨W, q, hq, D, hD, hKD⟩ := (hM.rosolini K).mp hK
  let g : W ⟶ T := (q ≫ t) ≫ e
  obtain ⟨z, hz₁, hz₀⟩ := exists_freeze (ρ := ρ) hX hD (ha.substitute g) (hs.substitute g)
  refine admissible_of_cover q _ ?_
  have key : pull q (Truth.neg ρ K) = pull (lift z (g ≫ γ)) P := by
    rw [Truth.pull_neg, hKD]
    refine eq_of_holds fun V w => ?_
    rw [holds_pull, comp_lift]
    constructor
    · intro hw
      rw [hz₀ w hw, ← comp_lift, ← comp_lift]
      exact holds_precomp (holds_precomp h _) w
    · intro hw
      refine (Truth.holds_neg ..).mpr fun U f hf => ?_
      obtain ⟨U', c, hc, n, hn⟩ := hz₁ _ hf
      refine Truth.Degenerate.of_cover c ?_
      refine Truth.degenerate_of_neg (holds_precomp he (c ≫ f ≫ w ≫ q ≫ t)) ?_
      rw [holds_existsOn]
      refine Locally.here ⟨n, (hQ _ _).mpr ?_⟩
      have k := holds_precomp hw (c ≫ f)
      rw [comp_lift] at k
      rw [lift_whiskerLeft_assoc] at hn
      simp only [Category.assoc, Category.id_comp, Category.comp_id, g] at k hn ⊢
      rw [hn] at k
      exact k
  change Admissible ρ σ (pull q (Truth.neg ρ K))
  rw [key]
  exact admissible_pullback ρ σ _ hP

/-- A `Σ`-predicate at the supremum of an increasing sequence: `P(⋁ₙ aₙ) ⇔ ∃n. P(aₙ)`. -/
theorem sigma_sup_iff {P : Subobject (X.carrier ⊗ Γ)} (hP : Admissible ρ σ P)
    {a : 𝒩.N ⊗ T ⟶ X.carrier} (ha : 𝒩.IsIncreasing X a) {s : T ⟶ X.carrier}
    (hs : 𝒩.IsChainSup X a s) (γ : T ⟶ Γ) : P.Factors (lift s γ) ↔
      Locally T (fun S d => ∃ n : S ⟶ 𝒩.N, P.Factors (lift (lift n d ≫ a) (d ≫ γ))) := by
  refine ⟨hM.sigma_inductive hX hP ha hs γ, fun ⟨S, d, hd, n, hn⟩ => holds_of_cover d ?_⟩
  rw [comp_lift]
  exact hM.sigma_upper hX hP (hs.le n d) _ hn

end ModelPrinciples

/-! ## Maps into a domain -/

namespace ModelPrinciples

variable [HasFiniteCoproducts C]
variable {𝒩 : NumeralObject C} {X D : OmegaCat ρ} (hM : ModelPrinciples ρ σ 𝒩)
include hM

omit [HasFiniteCoproducts C] in
/-- For compact basic elements `b`, the predicate `b ≤ y` is `Σ`-classified: it says
`∃n. b ≤ cₙ` for an increasing sequence `c` of basic elements with supremum `y`. -/
theorem admissible_basic_le {B : Subobject D.carrier}
    (hdec : Truth.IsDecidable ρ (D.induced B.arrow).matrix)
    (hgen : ∀ ⦃Γ : C⦄ (x : Γ ⟶ D.carrier), Locally Γ (fun S e => ∃ b : 𝒩.N ⊗ S ⟶ (B : C),
      𝒩.IsIncreasing D (b ≫ B.arrow) ∧ 𝒩.IsChainSup D (b ≫ B.arrow) (e ≫ x)))
    (hB : 𝒩.IsCompact D B.arrow) (b : Γ ⟶ (B : C)) (y : Γ ⟶ D.carrier) :
    Admissible ρ σ (pull (lift (b ≫ B.arrow) y) D.matrix) := by
  obtain ⟨S, e, he, c, hc, hs⟩ := hgen y
  refine admissible_of_cover e _ ?_
  let Q : Subobject (𝒩.N ⊗ S) := pull (lift (snd _ _ ≫ e ≫ b) c) (D.induced B.arrow).matrix
  have hQ : Admissible ρ σ Q := hM.admissible_of_decidable (hdec.pull _)
  have key : pull e (pull (lift (b ≫ B.arrow) y) D.matrix) = existsOn 𝒩.N Q :=
    eq_of_holds fun T s => by
      rw [holds_pull, holds_pull, holds_existsOn, comp_lift]
      simp only [Q, holds_pull, comp_lift, lift_snd_assoc]
      have hr : ∀ {V : C} (d : V ⟶ T) (n : V ⟶ 𝒩.N),
          (D.induced B.arrow).matrix.Factors
            (lift ((d ≫ s) ≫ e ≫ b) (lift n (d ≫ s) ≫ c)) ↔
          D.relates (d ≫ s ≫ e ≫ b ≫ B.arrow) (lift n (d ≫ s) ≫ c ≫ B.arrow) := by
        intro V d n
        refine (OmegaCat.induced_relates D B.arrow _ _).trans ?_
        simp only [Category.assoc]
      simp only [hr]
      constructor
      · intro h
        have hs' := hs.substitute s
        have hc' := hc.substitute s
        have k := hB (s ≫ e ≫ b) _ _ hc' hs' (by simpa only [Category.assoc] using h)
        refine k.map fun V d ⟨n, hn⟩ => ⟨n, ?_⟩
        rw [lift_whiskerLeft_assoc] at hn
        simpa only [Category.assoc] using hn
      · rintro ⟨V, d, hd, n, hn⟩
        refine D.reflect d ?_
        have k := D.trans hn (hs.le n (d ≫ s))
        simpa only [Category.assoc] using k
  change Admissible ρ σ (pull e (pull (lift (b ≫ B.arrow) y) D.matrix))
  rw [key]
  exact hM.overt.admissible_existsOn hQ

omit [HasFiniteCoproducts C] in
private theorem admissible_below {B : Subobject D.carrier}
    (hdec : Truth.IsDecidable ρ (D.induced B.arrow).matrix)
    (hgen : ∀ ⦃Γ : C⦄ (x : Γ ⟶ D.carrier), Locally Γ (fun S e => ∃ b : 𝒩.N ⊗ S ⟶ (B : C),
      𝒩.IsIncreasing D (b ≫ B.arrow) ∧ 𝒩.IsChainSup D (b ≫ B.arrow) (e ≫ x)))
    (hB : 𝒩.IsCompact D B.arrow) (f : X.carrier ⊗ Γ ⟶ D.carrier) :
    ∃ P : Subobject (X.carrier ⊗ ((B : C) ⊗ Γ)), Admissible ρ σ P ∧
      ∀ ⦃T : C⦄ (x : T ⟶ X.carrier) (b : T ⟶ (B : C)) (γ : T ⟶ Γ),
        P.Factors (lift x (lift b γ)) ↔ D.relates (b ≫ B.arrow) (lift x γ ≫ f) := by
  refine ⟨pull (lift ((snd _ _ ≫ fst _ _) ≫ B.arrow)
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ f)) D.matrix,
    hM.admissible_basic_le hdec hgen hB _ _, fun T x b γ => ?_⟩
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd,
    lift_fst_assoc, Category.assoc]

/-- **Theorem 35.5, monotonicity.** Every internal map from an ω-cpo to a domain is monotone, in
every parameter context. -/
theorem monotone (hX : 𝒩.IsOmegaCpo X) (hD : 𝒩.IsDomain D) (f : X.carrier ⊗ Γ ⟶ D.carrier)
    {x x' : T ⟶ X.carrier} (h : X.relates x x') (γ : T ⟶ Γ) :
    D.relates (lift x γ ≫ f) (lift x' γ ≫ f) := by
  obtain ⟨B, hb, hc⟩ := hD.base
  obtain ⟨P, hP, hPf⟩ := hM.admissible_below (X := X) hb.decidable hb.generates hc f
  obtain ⟨S, e, he, c, hci, hs⟩ := hb.generates (lift x γ ≫ f)
  refine D.reflect e ?_
  have k := (hs (𝟙 S) (e ≫ lift x' γ ≫ f)).mpr fun V d n => ?_
  · rwa [Category.id_comp] at k
  · rw [Category.comp_id, ← Category.assoc, ← Category.assoc d e, ← Category.assoc, comp_lift,
      ← hPf]
    refine hM.sigma_upper hX hP (X.reindex (d ≫ e) h) _ ((hPf _ _ _).mpr ?_)
    have k := hs.le n d
    rw [← Category.assoc] at k
    simpa only [comp_lift_assoc, Category.assoc] using k

/-- **Theorem 35.5, continuity.** Every internal map from an ω-cpo to a domain preserves the
suprema of increasing sequences, in every parameter context. -/
theorem preserves_sup (hX : 𝒩.IsOmegaCpo X) (hD : 𝒩.IsDomain D)
    (f : X.carrier ⊗ Γ ⟶ D.carrier) {a : 𝒩.N ⊗ T ⟶ X.carrier} (ha : 𝒩.IsIncreasing X a)
    {s : T ⟶ X.carrier} (hs : 𝒩.IsChainSup X a s) (γ : T ⟶ Γ) :
    𝒩.IsIncreasing D (lift a (snd _ _ ≫ γ) ≫ f) ∧
      𝒩.IsChainSup D (lift a (snd _ _ ≫ γ) ≫ f) (lift s γ ≫ f) := by
  have hterm : ∀ {S : C} (n : S ⟶ 𝒩.N) (t : S ⟶ T),
      lift n t ≫ lift a (snd _ _ ≫ γ) ≫ f = lift (lift n t ≫ a) (t ≫ γ) ≫ f := by
    intro S n t
    rw [← Category.assoc, comp_lift, lift_snd_assoc]
  refine ⟨fun S n t => ?_, fun S t z => ⟨fun h V e n => ?_, fun h => ?_⟩⟩
  · rw [hterm, hterm]
    exact hM.monotone hX hD f (ha n t) _
  · rw [hterm]
    have k := hM.monotone hX hD f (hs.le n (e ≫ t)) ((e ≫ t) ≫ γ)
    refine D.trans k ?_
    have k' := D.reindex e h
    simpa only [comp_lift_assoc, Category.assoc] using k'
  · obtain ⟨B, hb, hc⟩ := hD.base
    obtain ⟨P, hP, hPf⟩ := hM.admissible_below (X := X) hb.decidable hb.generates hc f
    obtain ⟨V, e, he, c, hci, hcs⟩ := hb.generates (t ≫ lift s γ ≫ f)
    refine D.reflect e ?_
    have k := (hcs (𝟙 V) (e ≫ z)).mpr fun U d n => ?_
    · rwa [Category.id_comp] at k
    · rw [Category.comp_id]
      let t' : U ⟶ T := d ≫ e ≫ t
      have hbn : D.relates ((lift n d ≫ c) ≫ B.arrow) (lift (t' ≫ s) (t' ≫ γ) ≫ f) := by
        have k := hcs.le n d
        rw [← Category.assoc] at k
        simpa only [t', comp_lift_assoc, Category.assoc] using k
      have k := hM.sigma_inductive hX hP (ha.substitute t') (hs.substitute t')
        (lift (lift n d ≫ c) (t' ≫ γ)) ((hPf _ _ _).mpr hbn)
      obtain ⟨U', r, hr, m, hm⟩ := k
      refine D.reflect r ?_
      rw [comp_lift, hPf, lift_whiskerLeft_assoc] at hm
      have k' := h (r ≫ d ≫ e) m
      rw [hterm] at k'
      simp only [t', Category.assoc] at hm k' ⊢
      exact D.trans hm k'

end ModelPrinciples

end EffectiveDomainTheory
