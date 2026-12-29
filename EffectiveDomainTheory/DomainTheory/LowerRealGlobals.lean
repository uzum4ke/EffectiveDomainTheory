import EffectiveDomainTheory.DomainTheory.RationalPoints
import Mathlib.Analysis.Real.Cardinality

/-!
# Global lower reals that are not computably enumerable (Proposition 19.14)

*Proposition 19.14*, second sentence. "The underlying object `D` also has global elements with
rational membership that is not computably enumerable."

*Proof, part (iii).* "For an external real `α ∈ [0, 1]`, form the partitioned assembly
`C_α = {(q, r) ∈ ℚ² | q < r < α}`, named by rational-pair codes, and take the regular image of its
first projection … Consequently `I_α` is an internal rounded ideal and determines `1 → D`, with
external rational support `{q : q < α}`. For any `α` whose lower cut is not c.e., part (i) proves
that this global element does not factor through `Pt D`. Such reals exist because there are only
countably many c.e. subsets of `ℚ`, whereas the real interval is uncountable in the external
set-theoretic metatheory."

The first sentence of the proposition is `Relative.exists_globalPoint_iff` (RationalPoints). This
file proves the second for every `RT(p)` with a register realization, `Eff` among them
(`ObservationExamplesEff`).

* `Relative.codesBelow`: the partitioned assembly of codes `r` of rationals below `α`, each named
  by its numeral. `Relative.belowFamily α` is the union of the rays `(−∞, r)` over these codes,
  `{q | ∃ r [r < α ∧ q < r]}`: the regular image of `C_α → ℚ`, with `C_α` presented by codes of
  its second coordinate (`RationalOrder.rayUnion`).
* `Relative.isCut_belowFamily`: it is an inhabited lower cut with no greatest element, hence a
  rounded ideal; `Relative.lowerRealPoint α : 1 → D` is the global element it determines.
* `Relative.mem_lowerRealPoint`: its external rational support is `{q : q < α}`.
* `Relative.not_factors_ratPoints`: if `{q : q < α}` is not c.e., `lowerRealPoint α` does not
  factor through `Pt D`.
* `Relative.exists_not_ratCE`: some `α ∈ [0, 1]` has a lower cut that is not c.e., by countability.
* `Relative.exists_global_not_ratCE`: Proposition 19.14, second sentence.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

variable (p) in
/-- The codes of the rationals below `α`, each named by its numeral: a partitioned assembly. -/
abbrev codesBelow (α : ℝ) : Assembly.{0, v} p :=
  Assembly.restrict (numerals.{0, v} p) fun n => (ratDecode n.down : ℝ) < α

/-- The rational coded by a member of `codesBelow α`. -/
def belowEnum (α : ℝ) : codesBelow.{v} p α ⟶ rationals.{0, v} p where
  toFun n := ULift.up (ratDecode n.val.down)
  tracked := ⟨p.identity, RelativePCA.identity_mem, fun a n ha =>
    ⟨a, by simp, n.val.down, ha, rfl⟩⟩

@[simp] theorem belowEnum_apply (α : ℝ) (n : codesBelow.{v} p α) :
    (belowEnum α n).down = ratDecode n.val.down := rfl

/-- The code of `r < α`, a global element of `codesBelow α`. -/
def belowCodePoint {α : ℝ} (r : ℚ) (hr : (r : ℝ) < α) : (codesBelow.{v} p α).Point :=
  ⟨⟨ULift.up (ratCode r), show ((ratDecode (ratCode r) : ℚ) : ℝ) < α by
      rw [ratDecode_ratCode]; exact hr⟩, numeral p (ratCode r),
    numeral_mem p _, rfl⟩

variable (p) in
/-- `I_α = {q | ∃ r [r < α ∧ q < r]}`: the union of the rays `(−∞, r)` over the codes of the
rationals `r < α`, the regular image of `C_α → ℚ`. -/
def belowFamily (α : ℝ) : Subobject (ratObject.{0, v} p ⊗ globalOne.{0, v} p) :=
  (ratOrder.{0, v} p).rayUnion (Assembly.quotientMap (belowEnum α))
    (⊤ : Subobject (Assembly.quotientObject (codesBelow.{v} p α) ⊗ globalOne.{0, v} p))

/-- `I_α` is an inhabited lower cut with no greatest element. -/
theorem isCut_belowFamily (α : ℝ) : (ratOrder.{0, v} p).IsCut (belowFamily.{v} p α) := by
  obtain ⟨r, hr⟩ := exists_rat_lt α
  exact (ratOrder.{0, v} p).isCut_rayUnion _ _ fun j => Locally.here
    ⟨j ≫ Assembly.quotientMap (Assembly.constPoint _ (belowCodePoint r hr)),
      Subobject.top_factors _⟩

variable (p) in
/-- **Proposition 19.14(iii)**: the global element `1 → D` determined by the rounded ideal
`I_α`. -/
def lowerRealPoint (α : ℝ) : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier :=
  (ratOrder.{0, v} p).ofCut (isCut_belowFamily α)

/-- **Proposition 19.14(iii)**: `lowerRealPoint α` has external rational support `{q : q < α}`. -/
theorem mem_lowerRealPoint (α : ℝ) (q : ℚ) :
    (ratCuts.{v} p).Mem (ratPt p q) (lowerRealPoint p α) ↔ (q : ℝ) < α := by
  rw [← Category.id_comp (lowerRealPoint p α), lowerRealPoint, RationalOrder.mem_ofCut,
    belowFamily, RationalOrder.holds_rayUnion]
  constructor
  · rintro ⟨T, e, he, x, -, hqx⟩
    obtain ⟨V, _, d, hd⟩ := exists_partitioned_cover T
    obtain ⟨ν, hν⟩ := Assembly.embedding_full (d ≫ x)
    have : IsRegularEpi (d ≫ e) := isRegularEpi_comp _ _
    obtain ⟨w⟩ := nonempty_of_globalCover (d ≫ e)
    have k := holds_precomp hqx d
    rw [comp_lift, ← Category.assoc, ← Category.assoc, ← hν, ← quotientMap_comp,
      ratLt_ratPt] at k
    have h1 := k w
    rw [Assembly.comp_apply, belowEnum_apply] at h1
    have h2 : (ratDecode (ν w).val.down : ℝ) < α := (ν w).property
    exact lt_trans (by exact_mod_cast h1) h2
  · intro hq
    obtain ⟨r, hqr, hrα⟩ := exists_rat_btwn hq
    refine Locally.here ⟨Assembly.quotientMap (Assembly.constPoint _ (belowCodePoint r hrα)),
      Subobject.top_factors _, ?_⟩
    have e : Assembly.quotientMap (Assembly.constPoint (Assembly.partitionedUnit p)
          (belowCodePoint r hrα)) ≫ Assembly.quotientMap (belowEnum α) =
        Assembly.quotientMap (Assembly.constPoint _ (ratPoint (p := p) r)) := by
      rw [← quotientMap_comp]
      exact congrArg Assembly.quotientMap
        (Assembly.Hom.ext fun _ => ULift.ext (ratDecode_ratCode r))
    have hqr' : q < r := by exact_mod_cast hqr
    rw [e, Category.id_comp]
    exact (ratOrder_lt _ _).mpr fun _ => hqr'

include o in
/-- **Proposition 19.14(iii)**: if the lower cut of `α` is not c.e., part (i) shows that
`lowerRealPoint α` does not factor through `Pt D`. -/
theorem not_factors_ratPoints (R : RegisterRealization p o) {α : ℝ}
    (hα : ¬ RatCE o {q : ℚ | (q : ℝ) < α}) : ¬ (ratPoints.{v} p).Factors (lowerRealPoint p α) :=
  fun h => hα ((exists_globalPoint_iff R _).mp ⟨lowerRealPoint p α, h, mem_lowerRealPoint α⟩).2

variable (o) in
/-- **Proposition 19.14(iii)**: some `α ∈ [0, 1]` has a lower cut that is not c.e.: there are only
countably many c.e. sets of rationals, and the real interval is uncountable. -/
theorem exists_not_ratCE : ∃ α ∈ Set.Icc (0 : ℝ) 1, ¬ RatCE o {q : ℚ | (q : ℝ) < α} := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  choose e he using fun α : Set.Icc (0 : ℝ) 1 => h α.val α.property
  have hinj : Function.Injective e := by
    intro α β hαβ
    have hcut : ∀ q : ℚ, (q : ℝ) < α.val ↔ (q : ℝ) < β.val := fun q => by
      have h1 := he α (ratCode q)
      have h2 := he β (ratCode q)
      rw [ratDecode_ratCode] at h1 h2
      rw [hαβ] at h1
      exact h1.trans h2.symm
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      exact absurd ((hcut q).mpr h2) (not_lt.mpr h1.le)
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      exact absurd ((hcut q).mp h2) (not_lt.mpr h1.le)
  have hc : Countable (Set.Icc (0 : ℝ) 1) := hinj.countable
  have hle := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [Cardinal.mk_Icc_real zero_lt_one] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

include o in
/-- **Proposition 19.14**, second sentence: the underlying object `D` has global elements whose
rational membership is not c.e.; they do not factor through `Pt D`. -/
theorem exists_global_not_ratCE (R : RegisterRealization p o) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ q : ℚ, (ratCuts.{v} p).Mem (ratPt p q) (lowerRealPoint p α) ↔ (q : ℝ) < α) ∧
        ¬ RatCE o {q : ℚ | (ratCuts.{v} p).Mem (ratPt p q) (lowerRealPoint p α)} ∧
          ¬ (ratPoints.{v} p).Factors (lowerRealPoint p α) := by
  obtain ⟨α, hα01, hα⟩ := exists_not_ratCE o
  have hS : {q : ℚ | (ratCuts.{v} p).Mem (ratPt p q) (lowerRealPoint p α)} =
      {q : ℚ | (q : ℝ) < α} := Set.ext fun q => mem_lowerRealPoint α q
  exact ⟨α, hα01, mem_lowerRealPoint α, hS ▸ hα, not_factors_ratPoints R hα⟩

end Relative

end EffectiveDomainTheory
