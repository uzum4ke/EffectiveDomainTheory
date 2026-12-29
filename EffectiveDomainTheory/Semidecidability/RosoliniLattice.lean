import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.Programs.FiniteBounds

/-!
# The Rosolini object is a lattice (Lemma 3.3); finite sums are overt (Lemma 6.1)

This file proves Lemma 3.3 in every topos `E` with a natural numbers object `N`, for the
Rosolini object `Σ` of Definition 3.2: the image of the finite-hit map `2ᴺ → Ω` with
`2 = 1 + 1`. No hypothesis on `E` is used beyond the topos structure and `N`. In particular
neither dominance nor overtness of `N` is assumed.

* `isRosolini_of_isDisjointUnion`, `isRosolini_two`: by `isRosolini_of_bits`, the members of
  `Σ` are, in every context and locally on a regular cover, the truth values `∃n. D(n)` with `D`
  decidable. Here `2` is any disjoint union of two points, such as the chosen `1 ⨿ 1`.
* `IsRosolini.admissible_top`, `IsRosolini.admissible_falsum`, `IsRosolini.top_mem`,
  `IsRosolini.bot_mem`: `⊤` and `⊥` are decidable, hence in `Σ`.
* `IsRosolini.admissible_disj`, `IsRosolini.admissible_sup`: `(∃n. D(n)) ∨ (∃n. E(n))` is
  `∃n. D(n) ∨ E(n)` (`Truth.existsOn_disj`). This is the interleaving of two streams.
* `IsRosolini.admissible_inf`: `(∃n. D(n)) ∧ (∃n. E(n))` is
  `∃k. (∃i < k. D(i)) ∧ (∃i < k. E(i))` (`NumeralObject.existsOn_inf_eq`). The bounded
  existential of a decidable predicate is decidable, by induction on the bound
  (`NumeralObject.isDecidable_boundedExists`). This is the manuscript's stream whose `k`-th value
  is one exactly when each input stream has a hit at a stage below `k`.
* `rosolini_lattice`: **Lemma 3.3**, bundled for `Σ = rosoliniObject ρ 𝒩`.
* `IsRosolini.overt_initial`, `IsRosolini.overt_sum`, `IsRosolini.overt_fin`: the clauses of
  **Lemma 6.1** that need `⊥` and binary joins in `Σ`: `∅` and binary sums of overt objects
  are overt, and so is every finite discrete object `1 + ⋯ + 1`.
* `Relative.semidecidable_inf`, `Relative.semidecidable_sup`, `Relative.semidecidable_falsum`,
  `Relative.rosolini_lattice`: the case `E = RT(B, A)`, for its realizability `Σ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X Y Γ : C}

/-! ## Disjunction -/

namespace Truth

theorem pull_disj (f : S ⟶ Γ) (P Q : Subobject Γ) :
    pull f (disj ρ P Q) = disj ρ (pull f P) (pull f Q) :=
  eq_of_holds fun _ x => disj_pull f P Q x

/-- `(∃x. D(x)) ∨ (∃x. E(x))` is `∃x. D(x) ∨ E(x)`. -/
theorem existsOn_disj (D E : Subobject (X ⊗ Γ)) :
    existsOn X (disj ρ D E) = disj ρ (existsOn X D) (existsOn X E) := by
  refine eq_of_holds fun T x => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, e, he, a, ha⟩ := (holds_existsOn _ x).mp h
    have := he
    apply holds_of_cover e
    have k := disj_elim ha (pull (e ≫ x) (disj ρ (existsOn X D) (existsOn X E)))
      (fun S' d hd => (holds_pull ..).mpr (disj_inl _ ((holds_existsOn _ _).mpr
        (Locally.here ⟨d ≫ a, by simpa only [Category.id_comp, comp_lift] using hd⟩))))
      (fun S' d hd => (holds_pull ..).mpr (disj_inr _ ((holds_existsOn _ _).mpr
        (Locally.here ⟨d ≫ a, by simpa only [Category.id_comp, comp_lift] using hd⟩))))
    simpa only [holds_pull, Category.id_comp] using k
  · have k := disj_elim h (pull x (existsOn X (disj ρ D E)))
      (fun S e he => (holds_pull ..).mpr ((holds_existsOn _ _).mpr
        (((holds_existsOn _ _).mp he).map fun S' d ⟨a, ha⟩ => ⟨a, disj_inl _ ha⟩)))
      (fun S e he => (holds_pull ..).mpr ((holds_existsOn _ _).mpr
        (((holds_existsOn _ _).mp he).map fun S' d ⟨a, ha⟩ => ⟨a, disj_inr _ ha⟩)))
    simpa only [holds_pull, Category.id_comp] using k

/-- The impredicative disjunction is the least upper bound of subobjects, whenever one exists. -/
theorem disj_eq_of_isLUB {P Q R : Subobject Γ} (hP : P ≤ R) (hQ : Q ≤ R)
    (hR : ∀ R' : Subobject Γ, P ≤ R' → Q ≤ R' → R ≤ R') : disj ρ P Q = R := by
  refine le_antisymm (le_iff_holds.mpr fun T x h => ?_)
    (hR _ (le_iff_holds.mpr fun _ _ h => disj_inl Q h)
      (le_iff_holds.mpr fun _ _ h => disj_inr P h))
  have k := disj_elim h (pull x R)
    (fun S e he => (holds_pull ..).mpr (Subobject.factors_of_le _ hP he))
    (fun S e he => (holds_pull ..).mpr (Subobject.factors_of_le _ hQ he))
  simpa only [holds_pull, Category.id_comp] using k

/-- With binary coproducts, the impredicative disjunction is the join of subobjects. -/
theorem disj_eq_sup [HasBinaryCoproducts C] (P Q : Subobject Γ) : disj ρ P Q = P ⊔ Q :=
  disj_eq_of_isLUB le_sup_left le_sup_right fun _ => sup_le

end Truth

/-! ## Bounded existential quantification over numerals -/

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-- `∃i < k. D(i, γ)`, in the variables `(k, γ)`. -/
def boundedExists (D : Subobject (𝒩.N ⊗ Γ)) : Subobject (𝒩.N ⊗ Γ) :=
  existsOn 𝒩.N (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) 𝒩.lt ⊓
    pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) D)

theorem holds_boundedExists (D : Subobject (𝒩.N ⊗ Γ)) (k : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    (𝒩.boundedExists D).Factors (lift k γ) ↔ Locally T (fun S e => ∃ i : S ⟶ 𝒩.N,
      𝒩.lt.Factors (lift i (e ≫ k)) ∧ D.Factors (lift i (e ≫ γ))) := by
  rw [boundedExists, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]

/-- Nothing lies below `0`. -/
theorem boundedExists_zero (D : Subobject (𝒩.N ⊗ Γ)) (γ : T ⟶ Γ) :
    Truth.falsum ρ T = pull (lift (𝒩.zeroAt T) γ) (𝒩.boundedExists D) := by
  refine eq_of_holds fun S x => ⟨fun hx => ((Truth.holds_falsum ρ x).mp hx).factors _ _,
    fun hx => (Truth.holds_falsum ρ x).mpr ?_⟩
  rw [holds_pull, comp_lift, comp_zeroAt, holds_boundedExists] at hx
  exact Truth.Degenerate.of_locally (hx.map fun S' e ⟨i, hi, _⟩ =>
    𝒩.degenerate_of_lt_zero ρ (by rwa [comp_zeroAt] at hi))

/-- `∃i < k + 1. D(i)` is `(∃i < k. D(i)) ∨ D(k)`. -/
theorem boundedExists_succ (D : Subobject (𝒩.N ⊗ Γ)) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    pull (lift (n ≫ 𝒩.succ) γ) (𝒩.boundedExists D) =
      Truth.disj ρ (pull (lift n γ) (𝒩.boundedExists D)) (pull (lift n γ) D) := by
  refine eq_of_holds fun S x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [holds_pull, comp_lift, holds_boundedExists] at hx
    obtain ⟨S', e, he, i, hi, hDi⟩ := hx
    have := he
    apply holds_of_cover e
    refine 𝒩.lt_succ_cases ρ (i := i) (k := e ≫ x ≫ n) (by simpa only [Category.assoc] using hi)
      (fun S'' d hd => ?_) (fun S'' d hd => ?_)
    · refine Truth.disj_inl _ ?_
      rw [holds_pull, comp_lift, holds_boundedExists]
      refine Locally.here ⟨d ≫ i, by simpa only [Category.id_comp, Category.assoc] using hd, ?_⟩
      simpa only [Category.id_comp, Category.assoc, comp_lift] using holds_precomp hDi d
    · refine Truth.disj_inr _ ?_
      rw [holds_pull, comp_lift]
      have k := holds_precomp hDi d
      rw [comp_lift, hd] at k
      simpa only [Category.assoc] using k
  · have k := Truth.disj_elim hx (pull x (pull (lift (n ≫ 𝒩.succ) γ) (𝒩.boundedExists D)))
      (fun S' e he => by
        rw [holds_pull, holds_pull, comp_lift, holds_boundedExists]
        rw [holds_pull, comp_lift, holds_boundedExists] at he
        refine he.map fun S'' d ⟨i, hi, hDi⟩ => ⟨i, ?_, by simpa only [Category.assoc] using hDi⟩
        simpa only [Category.assoc] using 𝒩.lt_succ_of_lt hi)
      (fun S' e he => by
        rw [holds_pull, holds_pull, comp_lift, holds_boundedExists]
        rw [holds_pull, comp_lift] at he
        refine Locally.here ⟨(e ≫ x) ≫ n, ?_, by simpa only [Category.id_comp, Category.assoc]
          using he⟩
        simpa only [Category.id_comp, Category.assoc] using 𝒩.lt_succ_self ((e ≫ x) ≫ n))
    simpa only [holds_pull, Category.id_comp] using k

/-- The bounded existential of a decidable predicate is decidable. -/
theorem isDecidable_boundedExists {D : Subobject (𝒩.N ⊗ Γ)} (hD : Truth.IsDecidable ρ D) :
    Truth.IsDecidable ρ (𝒩.boundedExists D) := by
  let A : Subobject (𝒩.N ⊗ Γ) := pull (Truth.name ρ (𝒩.boundedExists D)) (Truth.decidable ρ)
  have hA : ∀ {T : C} (x : T ⟶ 𝒩.N ⊗ Γ),
      A.Factors x ↔ Truth.IsDecidable ρ (pull x (𝒩.boundedExists D)) := by
    intro T x
    rw [holds_pull, Truth.IsDecidable, Truth.name_pull]
  have k := 𝒩.induction A
    (fun T γ => (hA _).mpr (Truth.isDecidable_falsum.of_eq (𝒩.boundedExists_zero D γ)))
    (fun T n γ hn => (hA _).mpr (by
      rw [𝒩.boundedExists_succ]
      exact ((hA _).mp hn).disj (hD.pull _)))
    (fst _ _) (snd _ _)
  rw [lift_fst_snd, hA] at k
  simpa only [Subobject.pullback_id] using k

/-- `(∃n. D(n)) ∧ (∃n. E(n))` is `∃k. (∃i < k. D(i)) ∧ (∃i < k. E(i))`. -/
theorem existsOn_inf_eq (D E : Subobject (𝒩.N ⊗ Γ)) :
    existsOn 𝒩.N D ⊓ existsOn 𝒩.N E =
      existsOn 𝒩.N (𝒩.boundedExists D ⊓ 𝒩.boundedExists E) := by
  refine eq_of_holds fun T x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [holds_inf] at hx
    obtain ⟨S, e, he, n, hn⟩ := (holds_existsOn D x).mp hx.1
    have := he
    obtain ⟨S', d, hd, m, hm⟩ := (holds_existsOn E (e ≫ x)).mp (holds_precomp hx.2 e)
    have := hd
    apply holds_of_cover e
    apply holds_of_cover d
    rw [holds_existsOn]
    refine Locally.here ⟨lift (d ≫ n) (m ≫ 𝒩.succ) ≫ 𝒩.add, ?_⟩
    rw [Category.id_comp, holds_inf, holds_boundedExists, holds_boundedExists]
    have e₁ : lift (d ≫ n) (m ≫ 𝒩.succ) ≫ 𝒩.add = lift ((d ≫ n) ≫ 𝒩.succ) m ≫ 𝒩.add := by
      rw [𝒩.add_succ, 𝒩.succ_add]
    refine ⟨Locally.here ⟨d ≫ n, ?_, ?_⟩, Locally.here ⟨m, ?_, ?_⟩⟩
    · rw [Category.id_comp, e₁]
      exact 𝒩.lt_succ_add _ _
    · simpa only [Category.id_comp, comp_lift] using holds_precomp hn d
    · rw [Category.id_comp]
      exact 𝒩.lt_add_left (𝒩.lt_succ_self m) (d ≫ n)
    · simpa only [Category.id_comp] using hm
  · obtain ⟨S, e, he, k, hk⟩ := (holds_existsOn _ x).mp hx
    have := he
    rw [holds_inf] at hk
    rw [holds_inf]
    refine ⟨holds_of_cover e ?_, holds_of_cover e ?_⟩
    · exact (holds_existsOn _ _).mpr (((𝒩.holds_boundedExists D k (e ≫ x)).mp hk.1).map
        fun S' d ⟨i, _, hi⟩ => ⟨i, hi⟩)
    · exact (holds_existsOn _ _).mpr (((𝒩.holds_boundedExists E k (e ≫ x)).mp hk.2).map
        fun S' d ⟨i, _, hi⟩ => ⟨i, hi⟩)

end NumeralObject

/-! ## The lattice operations of a Rosolini object -/

namespace IsRosolini

variable {𝒩 : NumeralObject C} (h : IsRosolini ρ σ 𝒩)
include h

theorem admissible_of_decidable {P : Subobject Γ} (hP : Truth.IsDecidable ρ P) :
    Admissible ρ σ P :=
  (h P).mpr (Locally.here ⟨pull (snd _ _) P, hP.pull _, by
    rw [𝒩.existsOn_pull_snd]
    exact Subobject.pullback_id P⟩)

/-- `⊤ ∈ Σ`, in every context. -/
theorem admissible_top : Admissible ρ σ (⊤ : Subobject Γ) :=
  h.admissible_of_decidable Truth.isDecidable_top

/-- `⊥ ∈ Σ`, in every context. -/
theorem admissible_falsum : Admissible ρ σ (Truth.falsum ρ Γ) :=
  h.admissible_of_decidable Truth.isDecidable_falsum

theorem top_mem : σ.Factors (Truth.top ρ) := by
  rw [← SemidecidableUpper.admissible_homEquiv_iff (ρ := ρ), Truth.top, Truth.homEquiv_name]
  exact h.admissible_top

theorem bot_mem : σ.Factors (Truth.bot ρ) := by
  rw [← SemidecidableUpper.admissible_homEquiv_iff (ρ := ρ)]
  have e : ρ.homEquiv (Truth.bot ρ) = Truth.falsum ρ (𝟙_ C) := eq_of_holds fun T x => by
    rw [← Truth.holds_comp, Truth.holds_bot, Truth.holds_falsum]
  rw [e]
  exact h.admissible_falsum

theorem admissible_bot [HasInitial C] [InitialMonoClass C] :
    Admissible ρ σ (⊥ : Subobject Γ) := by
  rw [← Two.falsum_eq_bot (ρ := ρ)]
  exact h.admissible_falsum

/-- `Σ` is closed under binary joins, in every context. -/
theorem admissible_disj {P Q : Subobject Γ} (hP : Admissible ρ σ P) (hQ : Admissible ρ σ Q) :
    Admissible ρ σ (Truth.disj ρ P Q) := by
  refine (h _).mpr (((h P).mp hP).bind fun S e ⟨D, hD, hPD⟩ => ?_)
  refine ((h (pull e Q)).mp (admissible_pullback ρ σ e hQ)).map fun S' d ⟨E, hE, hQE⟩ => ?_
  refine ⟨Truth.disj ρ (pull (𝒩.N ◁ d) D) E, (hD.pull _).disj hE, ?_⟩
  calc pull (d ≫ e) (Truth.disj ρ P Q) = pull d (pull e (Truth.disj ρ P Q)) :=
        Subobject.pullback_comp _ _ _
    _ = pull d (Truth.disj ρ (pull e P) (pull e Q)) := by rw [Truth.pull_disj]
    _ = Truth.disj ρ (pull d (pull e P)) (pull d (pull e Q)) := Truth.pull_disj _ _ _
    _ = Truth.disj ρ (pull d (existsOn 𝒩.N D)) (existsOn 𝒩.N E) := by rw [hPD, hQE]
    _ = Truth.disj ρ (existsOn 𝒩.N (pull (𝒩.N ◁ d) D)) (existsOn 𝒩.N E) := by
        rw [existsOn_substitute]
    _ = existsOn 𝒩.N (Truth.disj ρ (pull (𝒩.N ◁ d) D) E) := (Truth.existsOn_disj _ _).symm

theorem admissible_sup [HasBinaryCoproducts C] {P Q : Subobject Γ} (hP : Admissible ρ σ P)
    (hQ : Admissible ρ σ Q) : Admissible ρ σ (P ⊔ Q) := by
  rw [← Truth.disj_eq_sup (ρ := ρ)]
  exact h.admissible_disj hP hQ

/-- `Σ` is closed under binary meets, in every context. -/
theorem admissible_inf {P Q : Subobject Γ} (hP : Admissible ρ σ P) (hQ : Admissible ρ σ Q) :
    Admissible ρ σ (P ⊓ Q) := by
  refine (h _).mpr (((h P).mp hP).bind fun S e ⟨D, hD, hPD⟩ => ?_)
  refine ((h (pull e Q)).mp (admissible_pullback ρ σ e hQ)).map fun S' d ⟨E, hE, hQE⟩ => ?_
  refine ⟨𝒩.boundedExists (pull (𝒩.N ◁ d) D) ⊓ 𝒩.boundedExists E,
    (𝒩.isDecidable_boundedExists (hD.pull _)).inf (𝒩.isDecidable_boundedExists hE), ?_⟩
  calc pull (d ≫ e) (P ⊓ Q) = pull d (pull e P) ⊓ pull d (pull e Q) :=
        eq_of_holds fun _ x => by simp only [holds_pull, holds_inf, Category.assoc]
    _ = existsOn 𝒩.N (pull (𝒩.N ◁ d) D) ⊓ existsOn 𝒩.N E := by
        rw [hPD, hQE, existsOn_substitute]
    _ = _ := 𝒩.existsOn_inf_eq _ _

/-! ### Lemma 6.1: the clauses that use `⊥` and joins in `Σ` -/

/-- `∅` is overt. -/
theorem overt_initial [HasInitial C] [InitialMonoClass C] [BraidedCategory C] :
    Overt ρ σ (⊥_ C) :=
  EffectiveDomainTheory.overt_initial fun _ => h.admissible_bot

/-- Binary sums of overt objects are overt. -/
theorem overt_sum [HasBinaryCoproducts C] [BraidedCategory C] (hX : Overt ρ σ X)
    (hY : Overt ρ σ Y) : Overt ρ σ (X ⨿ Y) :=
  Overt.sum h.admissible_sup hX hY

/-- **The chain `2` is overt**: `∃b : 2. P(b)` is `P(0) ∨ P(1)`. -/
theorem overt_two : Overt ρ σ (Two.obj ρ).carrier := by
  intro T P hP
  have e : existsOn (Two.obj ρ).carrier P =
      Truth.disj ρ (pull (lift (toUnit T ≫ Two.zero ρ) (𝟙 T)) P)
        (pull (lift (toUnit T ≫ Two.one ρ) (𝟙 T)) P) := by
    refine eq_of_holds fun S x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨S', d, hd, b, hb⟩ := (holds_existsOn _ x).mp hx
      have := hd
      apply holds_of_cover d
      have k := Two.cases b (pull (d ≫ x)
        (Truth.disj ρ (pull (lift (toUnit T ≫ Two.zero ρ) (𝟙 T)) P)
          (pull (lift (toUnit T ≫ Two.one ρ) (𝟙 T)) P)))
        (fun S'' e he => (holds_pull ..).mpr (Truth.disj_inr _ (by
          have k' := holds_precomp hb e
          rw [comp_lift, he] at k'
          simpa only [holds_pull, comp_lift, comp_toUnit_assoc, Category.comp_id,
            Category.assoc] using k')))
        (fun S'' e he => (holds_pull ..).mpr (Truth.disj_inl _ (by
          have k' := holds_precomp hb e
          rw [comp_lift, he] at k'
          simpa only [holds_pull, comp_lift, comp_toUnit_assoc, Category.comp_id,
            Category.assoc] using k')))
      simpa only [holds_pull, Category.id_comp] using k
    · have k := Truth.disj_elim hx (pull x (existsOn (Two.obj ρ).carrier P))
        (fun S' e he => (holds_pull ..).mpr ((holds_existsOn _ _).mpr
          (Locally.here ⟨toUnit S' ≫ Two.zero ρ, by
            simpa only [holds_pull, comp_lift, comp_toUnit_assoc, Category.comp_id,
              Category.id_comp, Category.assoc] using he⟩)))
        (fun S' e he => (holds_pull ..).mpr ((holds_existsOn _ _).mpr
          (Locally.here ⟨toUnit S' ≫ Two.one ρ, by
            simpa only [holds_pull, comp_lift, comp_toUnit_assoc, Category.comp_id,
              Category.id_comp, Category.assoc] using he⟩)))
      simpa only [holds_pull, Category.id_comp] using k
  change Admissible ρ σ (existsOn _ P)
  rw [e]
  exact h.admissible_disj (admissible_pullback ρ σ _ hP) (admissible_pullback ρ σ _ hP)

/-- **Finite discrete objects are overt**: `1 + ⋯ + 1` with `n` summands. -/
theorem overt_fin [HasFiniteCoproducts C] [InitialMonoClass C] [BraidedCategory C] (n : ℕ) :
    Overt ρ σ (∐ fun _ : Fin n => 𝟙_ C) := by
  induction n with
  | zero =>
    let hI : IsInitial (∐ fun _ : Fin 0 => 𝟙_ C) :=
      IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => Fin.elim0 i)
        (fun _ _ => Sigma.hom_ext _ _ fun i => Fin.elim0 i)
    exact Overt.of_cover (initialIsInitial.uniqueUpToIso hI).hom h.overt_initial
  | succ n ih =>
    let f : Fin (n + 1) → C := fun _ => 𝟙_ C
    let t := extendCofanIsColimit f (coproductIsCoproduct fun _ : Fin n => 𝟙_ C)
      (coprodIsCoprod (𝟙_ C) (∐ fun _ : Fin n => 𝟙_ C))
    exact Overt.of_cover (t.coconePointUniqueUpToIso (colimit.isColimit _)).hom
      (h.overt_sum overt_unit ih)

end IsRosolini

/-! ## Lemma 3.3 -/

/-- In a topos, every disjoint union `2` of two points gives a Rosolini object whose members are
the countable disjunctions of decidable truth values. -/
theorem isRosolini_of_isDisjointUnion (𝒩 : NumeralObject C) {Bit : C} {f t : 𝟙_ C ⟶ Bit}
    [Mono t] (h2 : FiniteSums.IsDisjointUnion ρ f t) :
    IsRosolini ρ (rosoliniImage (finiteHit ρ 𝒩.N (Subobject.mk t))) 𝒩 := by
  refine isRosolini_of_bits (f := f) 𝒩 h2.symm.isDecidable_left (Subobject.mk_factors_self t) ?_
  refine (Truth.holds_neg _ _).mpr fun S e he => ?_
  obtain ⟨a, ha⟩ := (Subobject.mk_factors_iff _ _).mp he
  exact h2.disjoint e a ha.symm

variable (ρ) in
include ρ in
/-- The true point `inr : 1 → 1 ⨿ 1` is monic: coproducts in a topos are disjoint unions. -/
theorem mono_two_inr [HasBinaryCoproducts C] : Mono (coprod.inr : 𝟙_ C ⟶ 𝟙_ C ⨿ 𝟙_ C) :=
  (FiniteSums.coprod_isDisjointUnion ρ _ _).mono_right

variable (ρ) in
/-- The Rosolini object of Definition 3.2: the image of `2ᴺ → Ω` for `2 = 1 ⨿ 1`, whose true
point is the right injection. -/
abbrev rosoliniObject [HasBinaryCoproducts C] (𝒩 : NumeralObject C) : Subobject Ω :=
  have := mono_two_inr ρ (C := C)
  rosoliniImage (finiteHit ρ 𝒩.N (Subobject.mk (coprod.inr : 𝟙_ C ⟶ 𝟙_ C ⨿ 𝟙_ C)))

theorem isRosolini_two [HasBinaryCoproducts C] (𝒩 : NumeralObject C) :
    IsRosolini ρ (rosoliniObject ρ 𝒩) 𝒩 :=
  have := mono_two_inr ρ (C := C)
  isRosolini_of_isDisjointUnion 𝒩 (FiniteSums.coprod_isDisjointUnion ρ _ _)

/-- **Lemma 3.3.** The Rosolini object contains `⊥` and `⊤` and is closed under binary meets and
joins, uniformly in parameters: in every context `Γ`, the `Σ`-classified subobjects of `Γ`
contain `⊥` and `⊤` and are closed under `⊓` and `⊔`. -/
theorem rosolini_lattice [HasBinaryCoproducts C] (𝒩 : NumeralObject C) :
    (rosoliniObject ρ 𝒩).Factors (Truth.bot ρ) ∧ (rosoliniObject ρ 𝒩).Factors (Truth.top ρ) ∧
      (∀ Γ : C, Admissible ρ (rosoliniObject ρ 𝒩) (Truth.falsum ρ Γ)) ∧
      (∀ Γ : C, Admissible ρ (rosoliniObject ρ 𝒩) (⊤ : Subobject Γ)) ∧
      (∀ {Γ : C} {P Q : Subobject Γ}, Admissible ρ (rosoliniObject ρ 𝒩) P →
        Admissible ρ (rosoliniObject ρ 𝒩) Q → Admissible ρ (rosoliniObject ρ 𝒩) (P ⊓ Q)) ∧
      (∀ {Γ : C} {P Q : Subobject Γ}, Admissible ρ (rosoliniObject ρ 𝒩) P →
        Admissible ρ (rosoliniObject ρ 𝒩) Q → Admissible ρ (rosoliniObject ρ 𝒩) (P ⊔ Q)) :=
  let h := isRosolini_two (ρ := ρ) 𝒩
  ⟨h.bot_mem, h.top_mem, fun _ => h.admissible_falsum, fun _ => h.admissible_top,
    h.admissible_inf, h.admissible_sup⟩

/-! ## The case `RT(B, A)` -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

variable {A : Type u} {p : RelativePCA A}

theorem semidecidable_inf {X : RealizabilityObject.{u, max u v} p} {P Q : Subobject X}
    (hP : Semidecidable p P) (hQ : Semidecidable p Q) : Semidecidable p (P ⊓ Q) :=
  isRosolini.admissible_inf hP hQ

/-- In `RT(B, A)` the join of subobjects is the impredicative disjunction. -/
theorem disj_eq_sup {X : RealizabilityObject.{u, max u v} p} (P Q : Subobject X) :
    Truth.disj truthRepresentation P Q = P ⊔ Q :=
  Truth.disj_eq_of_isLUB le_sup_left le_sup_right fun _ => sup_le

theorem semidecidable_sup {X : RealizabilityObject.{u, max u v} p} {P Q : Subobject X}
    (hP : Semidecidable p P) (hQ : Semidecidable p Q) : Semidecidable p (P ⊔ Q) := by
  rw [← disj_eq_sup]
  exact isRosolini.admissible_disj hP hQ

theorem semidecidable_falsum (X : RealizabilityObject.{u, max u v} p) :
    Semidecidable p (Truth.falsum truthRepresentation X) :=
  isRosolini.admissible_falsum

/-- **Lemma 3.3 in `RT(B, A)`**, for the realizability Rosolini object
`Σ = rosoliniImage (finiteHit ρ N 1)` (`rosoliniImage_finiteHit`). -/
theorem rosolini_lattice :
    (sigmaTruth.{u, v} p).Factors (Truth.bot truthRepresentation) ∧
      (sigmaTruth.{u, v} p).Factors (Truth.top truthRepresentation) ∧
      (∀ X : RealizabilityObject.{u, max u v} p,
        Semidecidable p (Truth.falsum truthRepresentation X)) ∧
      (∀ X : RealizabilityObject.{u, max u v} p, Semidecidable p (⊤ : Subobject X)) ∧
      (∀ {X : RealizabilityObject.{u, max u v} p} {P Q : Subobject X},
        Semidecidable p P → Semidecidable p Q → Semidecidable p (P ⊓ Q)) ∧
      (∀ {X : RealizabilityObject.{u, max u v} p} {P Q : Subobject X},
        Semidecidable p P → Semidecidable p Q → Semidecidable p (P ⊔ Q)) :=
  ⟨isRosolini.bot_mem, isRosolini.top_mem, semidecidable_falsum, semidecidable_top,
    semidecidable_inf, semidecidable_sup⟩

end Relative

end EffectiveDomainTheory
