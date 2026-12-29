import EffectiveDomainTheory.Programs.NumericalSubsets

/-!
# Rice's theorem on program indices and on indices of c.e. sets (Theorem 44.1)

Theorem 44.1 (Rice): "Every decidable extensional property of partial computable functions is
constant. Hence the index set of a nontrivial extensional property is not computable. The
analogous statement holds for c.e. subsets of `N`. *Proof.* The classifier of an extensional
decidable index predicate equalizes the kernel pair of the program cover. By Proposition 39.3, it
descends to a decision `P → 2`, which is constant by Theorem 36.2. The finite-subset statement uses
the same descent to `W`."

* `ModelPrinciples.exists_eq_pull_snd_of_decidable` (and `_subsets`): **a decidable predicate on
  names and parameters that is saturated along a presentation `q : B ↠ PtΣ(F)` (resp. `PtΣ(W)`)
  does not depend on the name**: it descends to a decidable predicate on `PtΣ(F) × Γ`, whose
  characteristic decision is constant by Theorem 36.2.
* `rice_programCover`, `rice_subsetsCover`: the same at the numerical covers `q : N ↠ PC` and
  `e ↦ W_e`, and in the form of decisions `N × Γ → 2` respecting `q` (`riceDecision_programCover`,
  `riceDecision_subsetsCover`).
* **Externally**: a decidable index set is the support of a tracked bit function on `N`
  (`bitSubobject`). Extensionality makes it saturated along the cover, so it is constant
  (`rice`, for `φ_e = φ_d`; `rice_subsets`, for `W_e = W_d`), and the index set of a nontrivial
  extensional property is not recursive (`not_recursive_of_nontrivial`,
  `not_recursive_of_nontrivial_subsets`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open ObservedDcpo (pts)
open Descent

/-! ## Decidable saturated predicates on names are constant -/

section Models

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C}

namespace ModelPrinciples

variable (hM : ModelPrinciples ρ σ 𝒩)

/-- **Rice, predicate form** (Theorem 44.1 by Proposition 39.3 and Theorem 36.2): a decidable
predicate on names and parameters, saturated along a presentation `q : B ↠ PtΣ(F)`, does not depend
on the name. -/
theorem exists_eq_pull_snd_of_decidable {B Γ : C}
    (q : B ⟶ (pts (FunctionObject.observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q]
    {K : Subobject (B ⊗ Γ)} (hK : Truth.IsDecidable ρ K) (hs : Saturated q K) :
    ∃ D : Subobject Γ, K = pull (snd B Γ) D := by
  have hD : Truth.IsDecidable ρ (descendPredicate q K) :=
    (isDecidable_pull_cover_iff (q ▷ Γ) _).mp (by rw [pull_descendPredicate q hs]; exact hK)
  obtain ⟨c, hc, -⟩ := hM.decision_computation (Two.ofDecidable hD)
  refine ⟨Two.support c, ?_⟩
  have e : descendPredicate q K = pull (snd _ Γ) (Two.support c) := by
    rw [Two.pull_support, ← hc, Two.support_ofDecidable]
  rw [← pull_descendPredicate q hs, e, Points.pull_pull, whiskerRight_snd]

/-- **Rice for enumerable sets, predicate form**: the same for a presentation `q : B ↠ PtΣ(W)`. -/
theorem exists_eq_pull_snd_of_decidable_subsets {B Γ : C}
    (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q]
    {K : Subobject (B ⊗ Γ)} (hK : Truth.IsDecidable ρ K) (hs : Saturated q K) :
    ∃ D : Subobject Γ, K = pull (snd B Γ) D := by
  have hD : Truth.IsDecidable ρ (descendPredicate q K) :=
    (isDecidable_pull_cover_iff (q ▷ Γ) _).mp (by rw [pull_descendPredicate q hs]; exact hK)
  obtain ⟨c, hc, -⟩ := hM.decision_subsets (Two.ofDecidable hD)
  refine ⟨Two.support c, ?_⟩
  have e : descendPredicate q K = pull (snd _ Γ) (Two.support c) := by
    rw [Two.pull_support, ← hc, Two.support_ofDecidable]
  rw [← pull_descendPredicate q hs, e, Points.pull_pull, whiskerRight_snd]

end ModelPrinciples

end Models

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn)
open FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Rice at the numerical covers -/

variable (R : RegisterRealization p o)

/-- **Theorem 44.1 (Rice), internally**: a decidable predicate on program indices and parameters
that is saturated along `q : N ↠ PC` does not depend on the index. -/
theorem rice_programCover {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Truth.IsDecidable truthRepresentation K) (hs : Saturated (programCover.{v} R) K) :
    ∃ D : Subobject Γ, K = pull (snd _ Γ) D :=
  have := isRegularEpi_programCover R
  R.numerical.modelPrinciples.exists_eq_pull_snd_of_decidable (programCover.{v} R) hK hs

/-- **Theorem 44.1 for c.e. sets, internally**: the same along the enumeration `e ↦ W_e`. -/
theorem rice_subsetsCover {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Truth.IsDecidable truthRepresentation K) (hs : Saturated (subsetsCover.{v} R) K) :
    ∃ D : Subobject Γ, K = pull (snd _ Γ) D :=
  have := isRegularEpi_subsetsCover R
  R.numerical.modelPrinciples.exists_eq_pull_snd_of_decidable_subsets (subsetsCover.{v} R) hK hs

/-- The partial map classifiers of `RT(p)`. -/
abbrev partialMaps (A : RealizabilityObject.{0, v} p) :
    PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} p) A :=
  PartialSingleton.classifier R.numerical.modelPrinciples.dominance A

/-- **Theorem 44.1, decision form**: a decision `N × Γ → 2` respecting `q` is constant in the
index. -/
theorem riceDecision_programCover {Γ : RealizabilityObject.{0, v} p}
    (d : (modelNumerals.{0, v} p).N ⊗ Γ ⟶ (Two.obj truthRepresentation).carrier)
    (h : Respects (programCover.{v} R) d) :
    ∃! c : Γ ⟶ (Two.obj truthRepresentation).carrier, d = snd _ Γ ≫ c :=
  have := isRegularEpi_programCover R
  (R.numerical.modelPrinciples.indexTheory (partialMaps R)).rice (programCover.{v} R) d h

/-- **Theorem 44.1 for c.e. sets, decision form.** -/
theorem riceDecision_subsetsCover {Γ : RealizabilityObject.{0, v} p}
    (d : (modelNumerals.{0, v} p).N ⊗ Γ ⟶ (Two.obj truthRepresentation).carrier)
    (h : Respects (subsetsCover.{v} R) d) :
    ∃! c : Γ ⟶ (Two.obj truthRepresentation).carrier, d = snd _ Γ ≫ c :=
  have := isRegularEpi_subsetsCover R
  (R.numerical.modelPrinciples.indexTheory (partialMaps R)).rice_subsets (subsetsCover.{v} R) d h

/-! ## Decidable index sets -/

/-- A tracked bit function as a map of assemblies. -/
def bitsMap (b : ℕ → Bool) (hb : Tracked p b) : numerals.{0, v} p ⟶ bits.{0, v} p where
  toFun n := ULift.up (b n.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := hb
    refine ⟨t, ht, fun a n ha => ⟨bit p (b n.down), ?_, rfl⟩⟩
    subst ha
    exact Part.eq_some_iff.mp (k n.down)

/-- **The decidable index set `{e | b(e)}`** of a tracked bit function. -/
def bitSubobject (b : ℕ → Bool) (hb : Tracked p b) : Subobject (modelNumerals.{0, v} p).N :=
  pull (Assembly.quotientMap (bitsMap.{v} b hb)) (trueBit.{0, v} p)

theorem isDecidable_bitSubobject (b : ℕ → Bool) (hb : Tracked p b) :
    Truth.IsDecidable truthRepresentation (bitSubobject.{v} b hb) :=
  isDecidable_trueBit.pull _

theorem factors_bitSubobject (b : ℕ → Bool) (hb : Tracked p b) {W : Assembly.{0, v} p}
    (α : W ⟶ numerals.{0, v} p) :
    (bitSubobject.{v} b hb).Factors (numQ α) ↔ ∀ w, b (α w).down = true := by
  rw [bitSubobject, holds_pull, numQ, ← quotientMap_comp, factors_trueBit_iff]
  rfl

theorem factors_bitSubobject_numPt (b : ℕ → Bool) (hb : Tracked p b) (e : ℕ) :
    (bitSubobject.{v} b hb).Factors (numPt.{v} p e) ↔ b e = true :=
  (factors_bitSubobject b hb _).trans ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- **An extensional index set is saturated along a cover whose kernel pair it respects**, read on
tracked families over partitioned covers. -/
theorem saturated_bitSubobject {P : RealizabilityObject.{0, v} p}
    (q : (modelNumerals.{0, v} p).N ⟶ P) (b : ℕ → Bool) (hb : Tracked p b)
    (hext : ∀ {V : Assembly.{0, v} p} (α α' : V ⟶ numerals.{0, v} p),
      numQ α ≫ q = numQ α' ≫ q → ∀ w, b (α w).down = true → b (α' w).down = true)
    (Γ : RealizabilityObject.{0, v} p) :
    Saturated q (pull (fst _ Γ) (bitSubobject.{v} b hb)) := by
  intro T c c' γ hcc hK
  rw [holds_pull, lift_fst] at hK ⊢
  obtain ⟨W, _, d, hd⟩ := exists_partitioned_cover T
  obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ c)
  obtain ⟨α', hα'⟩ := exists_numerals_lift (d ≫ c')
  have heq : numQ α ≫ q = numQ α' ≫ q := by
    rw [hα, hα', Category.assoc, Category.assoc, hcc]
  have k := holds_precomp hK d
  rw [← hα, factors_bitSubobject] at k
  refine holds_of_cover d ?_
  rw [← hα', factors_bitSubobject]
  exact fun w => hext α α' heq w (k w)

/-- **A saturated decidable index set is constant**, read at numerals. -/
theorem bit_eq_of_saturated {P : RealizabilityObject.{0, v} p}
    {q : (modelNumerals.{0, v} p).N ⟶ P}
    (hrice : ∀ {K : Subobject ((modelNumerals.{0, v} p).N ⊗ 𝟙_ (RealizabilityObject.{0, v} p))},
      Truth.IsDecidable truthRepresentation K → Saturated q K →
        ∃ D : Subobject (𝟙_ (RealizabilityObject.{0, v} p)), K = pull (snd _ _) D)
    (b : ℕ → Bool) (hb : Tracked p b)
    (hext : ∀ {V : Assembly.{0, v} p} (α α' : V ⟶ numerals.{0, v} p),
      numQ α ≫ q = numQ α' ≫ q → ∀ w, b (α w).down = true → b (α' w).down = true)
    (e e' : ℕ) : b e = b e' := by
  obtain ⟨D, hD⟩ := hrice ((isDecidable_bitSubobject b hb).pull _)
    (saturated_bitSubobject q b hb hext _)
  have key : ∀ n, b n = true ↔ D.Factors (toUnit (globalOne.{0, v} p)) := fun n => by
    rw [← factors_bitSubobject_numPt b hb n, ← lift_fst (numPt.{v} p n) (toUnit _),
      ← holds_pull, hD, holds_pull, lift_snd]
  exact Bool.eq_iff_iff.mpr ((key e).trans (key e').symm)

include R in
/-- The bits `d(e) = 0` of a total function. -/
theorem tracked_isZero {d : ℕ → ℕ} (hd : TotalIn o.oracle d) :
    Tracked p (fun n => decide (d n < 1)) :=
  Tracked.ltPair.comp ((R.tracked hd).pair (Tracked.const (Y := ℕ) (y := 1) (numeral_mem p 1)))

include R in
/-- **Theorem 44.1 (Rice).** Every decidable extensional property of partial recursive functions
is constant. -/
theorem rice {A : Set ℕ} (hA : ∃ d, TotalIn o.oracle d ∧ ∀ e, d e = 0 ↔ e ∈ A)
    (hext : ∀ e e', ProgEq o e e' → e ∈ A → e' ∈ A) (e e' : ℕ) : e ∈ A ↔ e' ∈ A := by
  obtain ⟨d, hd, hdA⟩ := hA
  have hb : ∀ n, decide (d n < 1) = true ↔ n ∈ A := fun n => by
    rw [decide_eq_true_iff, Nat.lt_one_iff, hdA]
  have k := bit_eq_of_saturated.{0} (fun hK hs => rice_programCover R hK hs) _
    (tracked_isZero R hd) (fun α α' heq w h => (hb _).mpr (hext _ _
      ((programCover_eq_iff_eval R α α').mp heq w) ((hb _).mp h))) e e'
  rw [← hb, ← hb, k]

include R in
/-- **Theorem 44.1: the index set of a nontrivial extensional property is not recursive.** -/
theorem not_recursive_of_nontrivial {A : Set ℕ}
    (hext : ∀ e e', ProgEq o e e' → e ∈ A → e' ∈ A) {e₁ e₂ : ℕ} (h₁ : e₁ ∈ A) (h₂ : e₂ ∉ A) :
    ¬ ∃ d, TotalIn o.oracle d ∧ ∀ e, d e = 0 ↔ e ∈ A :=
  fun hA => h₂ ((rice R hA hext e₁ e₂).mp h₁)

include R in
/-- **Theorem 44.1 for c.e. subsets of `N`**: every decidable property of indices of c.e. sets
that respects `W_e = W_d` is constant. -/
theorem rice_subsets {A : Set ℕ} (hA : ∃ d, TotalIn o.oracle d ∧ ∀ e, d e = 0 ↔ e ∈ A)
    (hext : ∀ e e', DomEq o e e' → e ∈ A → e' ∈ A) (e e' : ℕ) : e ∈ A ↔ e' ∈ A := by
  obtain ⟨d, hd, hdA⟩ := hA
  have hb : ∀ n, decide (d n < 1) = true ↔ n ∈ A := fun n => by
    rw [decide_eq_true_iff, Nat.lt_one_iff, hdA]
  have k := bit_eq_of_saturated.{0} (fun hK hs => rice_subsetsCover R hK hs) _
    (tracked_isZero R hd) (fun α α' heq w h => (hb _).mpr (hext _ _
      (fun n => (subsetsCover_eq_iff R α α').mp heq w n) ((hb _).mp h))) e e'
  rw [← hb, ← hb, k]

include R in
/-- **Theorem 44.1 for c.e. sets: the index set of a nontrivial property of c.e. sets is not
recursive.** -/
theorem not_recursive_of_nontrivial_subsets {A : Set ℕ}
    (hext : ∀ e e', DomEq o e e' → e ∈ A → e' ∈ A) {e₁ e₂ : ℕ} (h₁ : e₁ ∈ A) (h₂ : e₂ ∉ A) :
    ¬ ∃ d, TotalIn o.oracle d ∧ ∀ e, d e = 0 ↔ e ∈ A :=
  fun hA => h₂ ((rice_subsets R hA hext e₁ e₂).mp h₁)

end Relative

end EffectiveDomainTheory
