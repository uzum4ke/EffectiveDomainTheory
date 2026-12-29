import EffectiveDomainTheory.PartialFunctions.ModelPrinciples
import EffectiveDomainTheory.PartialFunctions.SortedGraphs
import EffectiveDomainTheory.Semidecidability.Compactness
import EffectiveDomainTheory.Semidecidability.RosoliniLattice

/-!
# Weak sequential openness (Lemma 35.3)

"Let `S` be the object of nonincreasing binary streams, `∞` the all-one stream and `k̄` the stream
with first zero at `k`. Every `V : S → Σ` satisfies `V(∞) ⇒ ∃k. V(k̄)`."

* `BinaryStream.nonincreasing` is the object `S`, a subobject of `2ᴺ`
  (`BinaryStream.factors_nonincreasing`). `BinaryStream.infinity` and `BinaryStream.firstZero` are
  `∞` and `k ↦ k̄` in `2ᴺ`, and `BinaryStream.top` and `BinaryStream.bar` the same as elements of
  `S`. The stream `k̄` is characterized by its first zero (`BinaryStream.eq_firstZero`).
* `ModelPrinciples.weak_open` is the lemma, for a `Σ`-classified `P ⊆ S × Γ`, so with parameters.
  `ModelPrinciples.weak_open_le` is the inclusion of predicates, and `ModelPrinciples.weak_open_map`
  the statement for a map `V : S × Γ → Σ`.

As in the manuscript, one puts the diagonal halting predicates into the streams. For a semidecidable
`s = ∃j. D(j)` with `D` decidable let `α(n)` be `0` if there is a hit of `D` at a stage `≤ n` and `1`
otherwise. Then `α = ∞` if there is no hit, and `α = k̄` for the first hit `k`. If `V(k̄)` failed for
all `k`, then `V(α)` would hold exactly when `s` does not, so `Σ` would be closed under complements.
This is impossible by the diagonal (`ModelPrinciples.degenerate_of_complements`), and `∃k. V(k̄)`
follows since the members of `Σ` are `¬¬`-stable.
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
variable {S T W Γ : C}

/-! ## Nonincreasing binary streams -/

namespace BinaryStream

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- The object `2ᴺ` of binary streams. -/
abbrev Streams : C := (ihom 𝒩.N).obj (Two.obj ρ).carrier

variable {𝒩} in
/-- `α(n + 1) ≤ α(n)` for all `n`, in every context. -/
def IsNonincreasing (α : T ⟶ Streams ρ 𝒩) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
    (Two.obj ρ).relates (app (e ≫ α) (n ≫ 𝒩.succ)) (app (e ≫ α) n)

variable (ρ) in
/-- **The object `S` of nonincreasing binary streams.** -/
def nonincreasing : Subobject (Streams ρ 𝒩) := forallOn ρ 𝒩.N
  (pull (lift (app (snd _ _) (fst _ _ ≫ 𝒩.succ)) (app (snd _ _) (fst _ _))) (Two.obj ρ).matrix)

variable {𝒩}

theorem factors_nonincreasing (α : T ⟶ Streams ρ 𝒩) :
    (nonincreasing ρ 𝒩).Factors α ↔ IsNonincreasing α := by
  rw [nonincreasing, holds_forallOn]
  simp only [holds_pull, comp_lift, comp_app, lift_snd, lift_fst, lift_fst_assoc]
  rfl

variable (ρ 𝒩) in
/-- The all-one stream `∞`. -/
def infinity : 𝟙_ C ⟶ Streams ρ 𝒩 := lam (toUnit _ ≫ Two.one ρ)

variable (ρ 𝒩) in
/-- `k̄`, whose `n`-th entry is `1` exactly when `n < k`. -/
def firstZero : 𝒩.N ⟶ Streams ρ 𝒩 := lam (Two.ofDecidable (𝒩.isDecidable_lt ρ))

theorem app_infinity (e : T ⟶ 𝟙_ C) (n : T ⟶ 𝒩.N) :
    app (e ≫ infinity ρ 𝒩) n = toUnit T ≫ Two.one ρ := by
  rw [infinity, app_lam, ← Category.assoc, comp_toUnit]

/-- `k̄(n) = 1 ⇔ n < k`. -/
theorem app_firstZero (k n : T ⟶ 𝒩.N) :
    app (k ≫ firstZero ρ 𝒩) n = toUnit T ≫ Two.one ρ ↔ 𝒩.lt.Factors (lift n k) := by
  rw [firstZero, app_lam, ← Two.holds_support, Two.support_ofDecidable]

/-- Equality in `2` from equivalence of the values `1`. -/
theorem two_ext {x y : T ⟶ (Two.obj ρ).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ Two.one ρ ↔ e ≫ y = toUnit S ≫ Two.one ρ) :
    x = y :=
  Two.support_injective (eq_of_holds fun S e => by
    rw [Two.holds_support, Two.holds_support]
    exact h e)

/-- `x ≤ y` in `2` when `x = 1` gives `y = 1`. -/
theorem two_relates {x y : T ⟶ (Two.obj ρ).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ Two.one ρ → e ≫ y = toUnit S ≫ Two.one ρ) :
    (Two.obj ρ).relates x y :=
  (Two.relates_iff x y).mpr fun S e he => by
    have k := h e (Two.eq_one_of_holds (by rwa [Category.assoc]))
    rw [← Category.assoc, k, Category.assoc]
    exact Two.holds_one _

theorem one_of_relates {x y : T ⟶ (Two.obj ρ).carrier} (h : (Two.obj ρ).relates x y)
    (hx : x = toUnit T ≫ Two.one ρ) : y = toUnit T ≫ Two.one ρ :=
  Two.eq_one_of_holds (by
    have k := (Two.relates_iff x y).mp h (𝟙 T) (by
      rw [Category.id_comp, hx, Category.assoc]
      exact Two.holds_one _)
    rwa [Category.id_comp] at k)

theorem infinity_nonincreasing : (nonincreasing ρ 𝒩).Factors (infinity ρ 𝒩) :=
  (factors_nonincreasing _).mpr fun S e n => by
    rw [app_infinity, app_infinity]
    exact (Two.obj ρ).refl _

theorem firstZero_nonincreasing : (nonincreasing ρ 𝒩).Factors (firstZero ρ 𝒩) :=
  (factors_nonincreasing _).mpr fun S e n => two_relates fun V d hd => by
    rw [comp_app, ← Category.assoc, app_firstZero] at hd ⊢
    refine NumeralObject.lt_trans ?_ hd
    rw [← Category.assoc]
    exact 𝒩.lt_succ_self _

variable (ρ 𝒩) in
/-- `∞`, as an element of `S`. -/
def top : 𝟙_ C ⟶ (nonincreasing ρ 𝒩 : C) :=
  (nonincreasing ρ 𝒩).factorThru (infinity ρ 𝒩) infinity_nonincreasing

variable (ρ 𝒩) in
/-- `k ↦ k̄`, as a map into `S`. -/
def bar : 𝒩.N ⟶ (nonincreasing ρ 𝒩 : C) :=
  (nonincreasing ρ 𝒩).factorThru (firstZero ρ 𝒩) firstZero_nonincreasing

@[reassoc (attr := simp)] theorem top_arrow :
    top ρ 𝒩 ≫ (nonincreasing ρ 𝒩).arrow = infinity ρ 𝒩 := Subobject.factorThru_arrow ..

@[reassoc (attr := simp)] theorem bar_arrow :
    bar ρ 𝒩 ≫ (nonincreasing ρ 𝒩).arrow = firstZero ρ 𝒩 := Subobject.factorThru_arrow ..

/-- If `α` is nonincreasing and `α(d + x) = 1`, then `α(x) = 1`. -/
theorem IsNonincreasing.one_of_add {α : T ⟶ Streams ρ 𝒩} (h : IsNonincreasing α)
    (d x : T ⟶ 𝒩.N) (hd : app α (lift d x ≫ 𝒩.add) = toUnit T ≫ Two.one ρ) :
    app α x = toUnit T ≫ Two.one ρ := by
  let P : Subobject (𝒩.N ⊗ (𝒩.N ⊗ T)) :=
    Two.support (app (snd _ _ ≫ snd _ _ ≫ α) (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add))
  let Q : Subobject (𝒩.N ⊗ (𝒩.N ⊗ T)) :=
    Two.support (app (snd _ _ ≫ snd _ _ ≫ α) (snd _ _ ≫ fst _ _))
  have hP : ∀ {S : C} (d x : S ⟶ 𝒩.N) (t : S ⟶ T), P.Factors (lift d (lift x t)) ↔
      app (t ≫ α) (lift d x ≫ 𝒩.add) = toUnit S ≫ Two.one ρ := by
    intro S d x t
    rw [Two.holds_support, comp_app, lift_snd_assoc, lift_snd_assoc, comp_lift_assoc, lift_fst,
      lift_snd_assoc, lift_fst]
  have hQ : ∀ {S : C} (d x : S ⟶ 𝒩.N) (t : S ⟶ T), Q.Factors (lift d (lift x t)) ↔
      app (t ≫ α) x = toUnit S ≫ Two.one ρ := by
    intro S d x t
    rw [Two.holds_support, comp_app, lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst]
  have key := (hQ d x (𝟙 T)).mp (𝒩.induction_imp ρ P Q (fun S γ hγ => ?_)
    (fun S n γ ih hγ => ?_) d (lift x (𝟙 T)) ((hP d x (𝟙 T)).mpr (by rwa [Category.id_comp])))
  · rwa [Category.id_comp] at key
  · obtain ⟨x, t, rfl⟩ := exists_eq_lift γ
    rw [hP, 𝒩.zero_add] at hγ
    exact (hQ _ _ _).mpr hγ
  · obtain ⟨x, t, rfl⟩ := exists_eq_lift γ
    rw [hP, 𝒩.succ_add] at hγ
    have k := ih (𝟙 S)
    rw [Category.id_comp, Category.id_comp, hP, hQ] at k
    exact (hQ _ _ _).mpr (k (one_of_relates (h t _) hγ))

/-- If `α` is nonincreasing, `α(n) = 1` and `k < n`, then `α(k) = 1`. -/
theorem IsNonincreasing.one_of_lt {α : T ⟶ Streams ρ 𝒩} (h : IsNonincreasing α)
    {k n : T ⟶ 𝒩.N} (hkn : 𝒩.lt.Factors (lift k n)) (hn : app α n = toUnit T ≫ Two.one ρ) :
    app α k = toUnit T ≫ Two.one ρ := by
  obtain ⟨S, e, he, d, hd⟩ := (𝒩.factors_lt k n).mp hkn
  have h' : IsNonincreasing (e ≫ α) := fun V c m => by
    simpa only [Category.assoc] using h (c ≫ e) m
  have k₁ : app (e ≫ α) (lift d (e ≫ k ≫ 𝒩.succ) ≫ 𝒩.add) = toUnit S ≫ Two.one ρ := by
    rw [hd, ← comp_app, hn, comp_toUnit_assoc]
  have k₂ := h'.one_of_add d (e ≫ k ≫ 𝒩.succ) k₁
  have k₃ := h e (e ≫ k)
  rw [Category.assoc] at k₃
  have k₄ := one_of_relates k₃ k₂
  refine (cancel_epi e).mp ?_
  rw [comp_app, k₄, comp_toUnit_assoc]

/-- **`k̄` is the nonincreasing stream with first zero at `k`.** -/
theorem eq_firstZero {α : T ⟶ Streams ρ 𝒩} (h : IsNonincreasing α) {k : T ⟶ 𝒩.N}
    (h0 : app α k = toUnit T ≫ Two.zero ρ)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift i (e ≫ k)) →
      app (e ≫ α) i = toUnit S ≫ Two.one ρ) : α = k ≫ firstZero ρ 𝒩 := by
  refine app_ext fun S e n => two_ext fun V d => ?_
  rw [comp_app, comp_app, ← Category.assoc e k, ← Category.assoc d (e ≫ k), app_firstZero]
  constructor
  · intro hn
    have h' : IsNonincreasing (d ≫ e ≫ α) := fun V c m => by
      simpa only [Category.assoc] using h (c ≫ d ≫ e) m
    have hzero : app (d ≫ e ≫ α) (d ≫ e ≫ k) = toUnit V ≫ Two.zero ρ := by
      rw [← comp_app, ← comp_app, h0, comp_toUnit_assoc, comp_toUnit_assoc]
    -- `α(k) = 1` is a contradiction
    have hdeg : ∀ ⦃U : C⦄ (c : U ⟶ V),
        app (c ≫ d ≫ e ≫ α) (c ≫ d ≫ e ≫ k) = toUnit U ≫ Two.one ρ →
          Truth.Degenerate ρ U := by
      intro U c hc
      rw [← comp_app, hzero, comp_toUnit_assoc] at hc
      refine Two.degenerate_of_one_le_zero ?_
      rw [hc]
      exact (Two.obj ρ).refl _
    refine NumeralObject.trichotomy ρ (d ≫ n) (d ≫ e ≫ k) (fun U c hc => ?_) (fun U c hc => ?_)
      (fun U c hc => ?_)
    · simpa only [comp_lift, Category.assoc] using hc
    · refine (hdeg c ?_).factors _ _
      rw [← hc, ← comp_app, hn, comp_toUnit_assoc]
    · refine (hdeg c ?_).factors _ _
      have h'' : IsNonincreasing (c ≫ d ≫ e ≫ α) := fun V b m => by
        simpa only [Category.assoc] using h (b ≫ c ≫ d ≫ e) m
      refine h''.one_of_lt hc ?_
      rw [← comp_app, hn, comp_toUnit_assoc]
  · intro hn
    have k := h1 (d ≫ e) (d ≫ n) (by simpa only [Category.assoc] using hn)
    rwa [Category.assoc] at k

/-- `k̄(k) = 0`. -/
theorem app_firstZero_self (k : T ⟶ 𝒩.N) :
    app (k ≫ firstZero ρ 𝒩) k = toUnit T ≫ Two.zero ρ :=
  Two.eq_zero_of_not fun S e he => by
    have k' := Two.eq_one_of_holds (x := e ≫ app (k ≫ firstZero ρ 𝒩) k) (by
      rwa [Category.assoc])
    rw [comp_app, ← Category.assoc, app_firstZero] at k'
    exact 𝒩.degenerate_of_lt_self ρ k'

end BinaryStream

/-! ## The lemma -/

namespace ModelPrinciples

open BinaryStream

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- **Lemma 35.3** (weak sequential openness), with parameters: for a `Σ`-classified
`V ⊆ S × Γ`, `V(∞, γ)` implies `∃k. V(k̄, γ)`. -/
theorem weak_open {P : Subobject ((nonincreasing ρ 𝒩 : C) ⊗ Γ)} (hP : Admissible ρ σ P)
    (γ : T ⟶ Γ) (h : P.Factors (lift (toUnit T ≫ BinaryStream.top ρ 𝒩) γ)) :
    Locally T (fun S d => ∃ k : S ⟶ 𝒩.N, P.Factors (lift (k ≫ bar ρ 𝒩) (d ≫ γ))) := by
  let Q : Subobject (𝒩.N ⊗ T) := pull (lift (fst _ _ ≫ bar ρ 𝒩) (snd _ _ ≫ γ)) P
  have hQ : ∀ {S : C} (k : S ⟶ 𝒩.N) (d : S ⟶ T), Q.Factors (lift k d) ↔
      P.Factors (lift (k ≫ bar ρ 𝒩) (d ≫ γ)) := by
    intro S k d
    rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
  have hQa : Admissible ρ σ (existsOn 𝒩.N Q) :=
    hM.overt.admissible_existsOn (admissible_pullback ρ σ _ hP)
  suffices hh : (existsOn 𝒩.N Q).Factors (𝟙 T) by
    have k := (holds_existsOn ..).mp hh
    simpa only [Category.comp_id, hQ] using k
  refine hM.of_not_not hQa ((Truth.holds_neg ..).mpr fun S e he => ?_)
  refine hM.degenerate_of_complements fun Δ t K hK => ?_
  obtain ⟨W, q, hq, D, hD, hKD⟩ := (hM.rosolini K).mp hK
  -- the stream `α(n) = [no hit of D at a stage ≤ n]`
  let noHit : Subobject (𝒩.N ⊗ W) :=
    pull (lift (fst _ _ ≫ 𝒩.succ) (snd _ _)) (Truth.neg ρ (𝒩.boundedExists D))
  have hnoHit : Truth.IsDecidable ρ noHit := (𝒩.isDecidable_boundedExists hD).neg.pull _
  let α : W ⟶ Streams ρ 𝒩 := lam (Two.ofDecidable hnoHit)
  have hα : ∀ {U : C} (w : U ⟶ W) (n : U ⟶ 𝒩.N), app (w ≫ α) n = toUnit U ≫ Two.one ρ ↔
      ∀ ⦃V : C⦄ (c : V ⟶ U) (i : V ⟶ 𝒩.N), 𝒩.lt.Factors (lift i ((c ≫ n) ≫ 𝒩.succ)) →
        D.Factors (lift i (c ≫ w)) → Truth.Degenerate ρ V := by
    intro U w n
    rw [app_lam, ← Two.holds_support, Two.support_ofDecidable, holds_pull, comp_lift,
      lift_fst_assoc, lift_snd, Truth.holds_neg]
    simp only [comp_lift, 𝒩.holds_boundedExists]
    constructor
    · intro hn V c i hi hDi
      refine hn c (Locally.here ⟨i, ?_, ?_⟩)
      · simpa only [Category.id_comp, Category.assoc] using hi
      · simpa only [Category.id_comp] using hDi
    · rintro hn V c ⟨V', b, hb, i, hi, hDi⟩
      refine Truth.Degenerate.of_cover b (hn (b ≫ c) i ?_ ?_)
      · simpa only [Category.assoc] using hi
      · simpa only [Category.assoc] using hDi
  have hαn : (nonincreasing ρ 𝒩).Factors α := (factors_nonincreasing α).mpr fun U w n =>
    two_relates fun V d hd => by
      rw [comp_app, ← Category.assoc, hα] at hd ⊢
      intro V' c i hi hDi
      refine hd c i ?_ hDi
      have k := NumeralObject.lt_trans hi (𝒩.lt_succ_self _)
      simpa only [Category.assoc] using k
  let z : W ⟶ (nonincreasing ρ 𝒩 : C) := (nonincreasing ρ 𝒩).factorThru α hαn
  have hz : z ≫ (nonincreasing ρ 𝒩).arrow = α := Subobject.factorThru_arrow ..
  -- without a hit it is `∞`
  have hz₀ : ∀ {U : C} (w : U ⟶ W), (Truth.neg ρ (existsOn 𝒩.N D)).Factors w →
      w ≫ z = toUnit U ≫ BinaryStream.top ρ 𝒩 := by
    intro U w hw
    refine (cancel_mono (nonincreasing ρ 𝒩).arrow).mp ?_
    rw [Category.assoc, hz, Category.assoc, top_arrow]
    refine app_ext fun V d n => ?_
    rw [← Category.assoc, ← Category.assoc, app_infinity, hα]
    intro V' c i _ hDi
    refine Truth.degenerate_of_neg (holds_precomp hw (c ≫ d)) ((holds_existsOn ..).mpr
      (Locally.here ⟨i, ?_⟩))
    simpa only [Category.id_comp, Category.assoc] using hDi
  -- with the first hit at `k` it is `k̄`
  have hz₁ : ∀ {U : C} (w : U ⟶ W) (k : U ⟶ 𝒩.N), (𝒩.isLeast ρ D).Factors (lift k w) →
      w ≫ z = k ≫ bar ρ 𝒩 := by
    intro U w k hk
    rw [NumeralObject.isLeast, holds_inf, NumeralObject.factors_noneBelow] at hk
    refine (cancel_mono (nonincreasing ρ 𝒩).arrow).mp ?_
    rw [Category.assoc, hz, Category.assoc, bar_arrow]
    refine eq_firstZero (fun V d n => ?_) ?_ (fun V d i hi => ?_)
    · have r := (factors_nonincreasing α).mp hαn (d ≫ w) n
      rwa [Category.assoc] at r
    · refine Two.eq_zero_of_not fun V d hd => ?_
      have r := Two.eq_one_of_holds (x := d ≫ app (w ≫ α) k) (by rwa [Category.assoc])
      rw [comp_app, ← Category.assoc, hα] at r
      refine r (𝟙 V) (d ≫ k) ?_ ?_
      · rw [Category.id_comp]
        exact 𝒩.lt_succ_self _
      · rw [Category.id_comp, ← comp_lift]
        exact holds_precomp hk.1 d
    · rw [← Category.assoc, hα]
      intro V' c j hj hDj
      have hj' : 𝒩.lt.Factors (lift j ((c ≫ d) ≫ k)) := by
        refine 𝒩.lt_succ_cases ρ hj (fun U' b hb => ?_) (fun U' b hb => ?_)
        · have r := holds_precomp (holds_precomp hi c) b
          simp only [comp_lift, Category.assoc] at r hb ⊢
          exact NumeralObject.lt_trans hb r
        · have r := holds_precomp (holds_precomp hi c) b
          simp only [comp_lift, Category.assoc] at r hb ⊢
          rwa [hb]
      refine Truth.degenerate_of_neg (hk.2 (c ≫ d) j hj') ?_
      simpa only [Category.assoc] using hDj
  refine admissible_of_cover q _ ?_
  have key : pull q (Truth.neg ρ K) = pull (lift z (((q ≫ t) ≫ e) ≫ γ)) P := by
    rw [Truth.pull_neg, hKD]
    refine eq_of_holds fun V w => ?_
    rw [holds_pull, comp_lift]
    constructor
    · intro hw
      rw [hz₀ w hw]
      have k := holds_precomp h (w ≫ (q ≫ t) ≫ e)
      rw [comp_lift, comp_toUnit_assoc] at k
      simpa only [Category.assoc] using k
    · intro hw
      refine (Truth.holds_neg ..).mpr fun U f hf => ?_
      obtain ⟨U₁, c₁, hc₁, n, hn⟩ := (holds_existsOn ..).mp hf
      obtain ⟨U₂, c₂, hc₂, k, hk⟩ := (holds_existsOn ..).mp (NumeralObject.exists_isLeast hD hn)
      refine Truth.Degenerate.of_cover c₁ (Truth.Degenerate.of_cover c₂ ?_)
      refine Truth.degenerate_of_neg (holds_precomp he (c₂ ≫ c₁ ≫ f ≫ w ≫ q ≫ t)) ?_
      rw [holds_existsOn]
      refine Locally.here ⟨k, (hQ _ _).mpr ?_⟩
      have r := holds_precomp hw (c₂ ≫ c₁ ≫ f)
      rw [comp_lift, ← Category.assoc _ w z, hz₁ ((c₂ ≫ c₁ ≫ f) ≫ w) k (by
        simpa only [Category.assoc] using hk)] at r
      simpa only [Category.id_comp, Category.comp_id, Category.assoc] using r
  change Admissible ρ σ (pull q (Truth.neg ρ K))
  rw [key]
  exact admissible_pullback ρ σ _ hP

/-- **Lemma 35.3** as an inclusion of predicates: `V(∞) ⇒ ∃k. V(k̄)`. -/
theorem weak_open_le {P : Subobject ((nonincreasing ρ 𝒩 : C) ⊗ Γ)} (hP : Admissible ρ σ P) :
    pull (lift (toUnit Γ ≫ BinaryStream.top ρ 𝒩) (𝟙 Γ)) P ≤
      existsOn 𝒩.N (pull (lift (fst _ _ ≫ bar ρ 𝒩) (snd _ _)) P) := by
  refine le_iff_holds.mpr fun T γ hγ => (holds_existsOn ..).mpr ?_
  rw [holds_pull, comp_lift, comp_toUnit_assoc, Category.comp_id] at hγ
  refine (hM.weak_open hP γ hγ).map fun S d ⟨k, hk⟩ => ⟨k, ?_⟩
  rwa [holds_pull, comp_lift, lift_fst_assoc, lift_snd]

/-- **Lemma 35.3** for a map `V : S × Γ → Σ`. -/
theorem weak_open_map (V : (nonincreasing ρ 𝒩 : C) ⊗ Γ ⟶ (σ : C)) (γ : T ⟶ Γ)
    (h : Truth.Holds ρ (lift (toUnit T ≫ BinaryStream.top ρ 𝒩) γ ≫ V ≫ σ.arrow)) :
    Locally T (fun S d => ∃ k : S ⟶ 𝒩.N,
      Truth.Holds ρ (lift (k ≫ bar ρ 𝒩) (d ≫ γ) ≫ V ≫ σ.arrow)) := by
  have k := hM.weak_open (P := ρ.homEquiv (V ≫ σ.arrow)) ⟨V, rfl⟩ γ ((Truth.holds_comp ..).mp h)
  exact k.map fun S d ⟨k, hk⟩ => ⟨k, (Truth.holds_comp ..).mpr hk⟩

end ModelPrinciples

end EffectiveDomainTheory
