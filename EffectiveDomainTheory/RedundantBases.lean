import EffectiveDomainTheory.SetDcpos
import EffectiveDomainTheory.RoundedMaps

/-!
# A redundant presentation (Remark 4.47)

This file works in the model in sets, which the standalone manuscript, *Synthetic Computability via
Effective Domain Theory*, does not use. It is an extension (see the Extensions section of
`docs/standalone-index.md`), and its numbers refer to the earlier manuscript *Synthetic Algorithmic
Information and Randomness*. The standalone's Remark 20.4 states the converse failure in `Eff`.

For every presentation `I(b) ⇒ r(b) ≪ I` (`ApproximationPresentation.basic_wayBelow`).
Remark 4.47 says the converse need not hold for a redundant presentation. Here is a witness in
the Set model. Take the two-element order `B = {false < true}` and let every row be
`r(b) = {false}`. Then:

* `r` lies below the principal ideals and `r ⋆ r = r`, and the presentation is searchable
  (`isSearchable`);
* every rounded ideal is `{false}`, so `D_r` has one point (`rounded_eq`) and everything in it
  is way below everything (`wayBelow_all`);
* hence `r(true) ≪ r(true)` although `true ∉ r(true)` (`converse_fails`), and the
  presentation is not exact (`not_isExact`).

The basis element `true` is redundant: it has the same row as `false`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveDomainTheory.SetModel

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace Redundant

/-- The single row `{false}` is an ideal of `{false < true}`. -/
theorem row_isSetIdeal : IsSetIdeal ({false} : Set Bool) where
  lower := by
    intro a b hab ha
    rw [Set.mem_singleton_iff] at ha ⊢
    subst ha
    cases b
    · rfl
    · exact absurd hab (by decide)
  nonempty := ⟨false, rfl⟩
  directed := fun x hx y hy => ⟨false, rfl, le_of_eq hx, le_of_eq hy⟩

/-- The basis `{false < true}`. -/
abbrev B : OmegaCat truthRepresentation.{0} := ofOrder Bool

/-- `b ↦ {false}`. -/
def rowArrow : Bool ⟶ (Ideal.obj B).carrier := toUnit Bool ≫ idealOf {false} row_isSetIdeal

theorem mem_row {Γ : Type} (a x : Γ ⟶ Bool) :
    Ideal.Mem B a (x ≫ rowArrow) ↔ ∀ γ, a γ = false := by
  rw [mem_iff]
  refine forall_congr' fun γ => ?_
  have h : (x ≫ rowArrow) γ = idealOf {false} row_isSetIdeal PUnit.unit := rfl
  rw [h, members_idealOf]
  rfl

/-- The constant rows, as an ideal-valued arrow. -/
def r : B ⟶ Ideal.obj B :=
  OmegaFunctor.ofArrow rowArrow (by
    intro T x y _
    have h : x ≫ rowArrow = y ≫ rowArrow := by
      rw [rowArrow, ← Category.assoc, ← Category.assoc, toUnit_unique (x ≫ toUnit _)]
    rw [h]
    exact (Ideal.obj B).refl _)

/-- The redundant presentation `({false < true}, b ↦ {false})`. -/
def presentation : ApproximationPresentation truthRepresentation.{0} where
  B := B
  r := r
  le_yoneda := by
    intro T x
    apply (Ideal.relates_iff ..).mpr
    intro V e a ha
    rw [← Category.assoc] at ha
    have ha' := (mem_row a (e ≫ x)).mp ha
    rw [← Category.assoc, Ideal.mem_yoneda, ofOrder_relates]
    intro γ
    rw [ha' γ]
    exact Bool.false_le _
  idempotent := by
    apply OmegaFunctor.ext
    apply Ideal.ext
    intro T e a
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend]
    change _ ↔ Ideal.Mem B a (e ≫ rowArrow)
    rw [mem_row]
    constructor
    · rintro ⟨V, d, hd, p, -, hap⟩
      have h := (mem_row _ _).mp hap
      intro γ
      obtain ⟨v, rfl⟩ := (epi_iff_surjective d).mp inferInstance γ
      exact h v
    · intro h
      refine Locally.here ⟨a, ?_, ?_⟩
      · rw [Category.id_comp]
        exact (mem_row a e).mpr h
      · have := (mem_row (𝟙 T ≫ a) a).mpr (fun γ => h γ)
        exact this

theorem approx_iff {Γ : Type} (a b : Γ ⟶ Bool) :
    presentation.Approx a b ↔ ∀ γ, a γ = false :=
  mem_row a b

/-- The presentation is searchable: in Set every set is overt and every relation is
`Σ`-valued. -/
theorem isSearchable : presentation.IsSearchable sigma.{0} where
  overt := overt _
  classified := by
    rw [sigma_eq_top]
    exact admissible_all _ _

/-- Every rounded ideal is `{false}`. -/
theorem mem_rounded {Γ : Type} (b : Γ ⟶ Bool) (I : Γ ⟶ presentation.rounded.carrier) :
    presentation.Mem b I ↔ ∀ γ, b γ = false := by
  rw [ApproximationPresentation.mem_iff_rounded]
  constructor
  · rintro ⟨V, d, hd, a, -, hba⟩
    have h := (approx_iff _ _).mp hba
    intro γ
    obtain ⟨v, rfl⟩ := (epi_iff_surjective d).mp inferInstance γ
    exact h v
  · intro h
    have hI := Ideal.inhabited presentation.B (I ≫ presentation.locus.arrow)
    refine hI.map fun V d ⟨a, ha⟩ => ⟨a, ?_, (approx_iff _ _).mpr fun v => h (d v)⟩
    simpa only [ApproximationPresentation.Mem, Category.assoc] using ha

/-- `D_r` has exactly one point. -/
theorem rounded_eq {Γ : Type} (I J : Γ ⟶ presentation.rounded.carrier) : I = J :=
  presentation.rounded_ext fun _ e b =>
    (mem_rounded b (e ≫ I)).trans (mem_rounded b (e ≫ J)).symm

/-- In the one-point dcpo `D_r` every element is way below every element. -/
theorem wayBelow_all {Γ : Type} (p x : Γ ⟶ presentation.rounded.carrier) :
    (Ideal.wayBelow presentation.completion).Holds p x := by
  rw [Ideal.wayBelow_iff]
  intro T e I _
  obtain ⟨V, d, hd, z, hz⟩ := Ideal.inhabited _ I
  apply Ideal.mem_reflect _ d
  rw [rounded_eq (d ≫ e ≫ p) z]
  exact hz

/-- **Remark 4.47.** The converse of `I(b) ⇒ r(b) ≪ I` need not hold for a redundant
searchable presentation: `r(true) ≪ r(true)`, but `true ∉ r(true)`. -/
theorem converse_fails :
    ∃ R : ApproximationPresentation truthRepresentation.{0}, R.IsSearchable sigma.{0} ∧
      ∃ (b : 𝟙_ Type ⟶ R.B.carrier) (I : 𝟙_ Type ⟶ R.rounded.carrier),
        (Ideal.wayBelow R.completion).Holds (b ≫ R.basic.arrow) I ∧ ¬ R.Mem b I :=
  ⟨presentation, isSearchable, point true, point true ≫ presentation.basic.arrow,
    wayBelow_all _ _, fun h => absurd ((mem_rounded _ _).mp h PUnit.unit) (by decide)⟩

/-- Remark 4.47: the redundant presentation is not exact. -/
theorem not_isExact : ¬ presentation.IsExact := fun hx =>
  absurd (((approx_iff _ _).mp ((hx (point true) (point true)).mpr (wayBelow_all _ _)))
    PUnit.unit) (by decide)

end Redundant

end EffectiveDomainTheory.SetModel
