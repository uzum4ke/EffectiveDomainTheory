import EffectiveDomainTheory.RoundedMaps
import EffectiveDomainTheory.DecidableLogic

/-!
# A redundant presentation of the one-point dcpo (Remark 20.4)

*Remark 20.4.* "One always has `I(b) ⇒ r(b) ≪ I`. The converse need not hold for a redundant
presentation."

The forward implication is `ApproximationPresentation.basic_wayBelow`, and for exact
presentations the converse is `ApproximationPresentation.mem_iff_wayBelow` (RoundedMaps). This
file gives the redundant witness for any dominance in a regular cartesian closed category. Take
the decidable truth values `2 = {0 ≤ 1}` as basis and let every row be `r(b) = ↓0`. Then:

* `r ≤ y` because `0` is least, and `r ⋆ r = r` because `0 ∈ ↓0` (`RedundantTwo.presentation`);
* `ρ(a, b) ⇔ a ≤ 0` is decidable, hence `Σ`-classified once `⊥ ∈ Σ`, and the presentation is
  searchable when `2` is overt (`RedundantTwo.isSearchable`);
* every rounded ideal is `↓0`, so `D_r` has one point (`RedundantTwo.rounded_eq`) and everything
  in it is way below everything (`RedundantTwo.wayBelow_all`);
* hence `r(1) ≪ r(1)` although `1 ∉ r(1)` in a nondegenerate context
  (`RedundantTwo.converse_fails`), and the presentation is not exact
  (`RedundantTwo.not_isExact`).

The basis element `1` is redundant: it has the same row as `0`. `ObservationExamplesEff`
instantiates the hypotheses (`⊥ ∈ Σ`, `2` overt, a nondegenerate global context) in `Eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace RedundantTwo

variable (ρ) in
/-- The principal ideal `↓0` of `2`. -/
def zeroIdeal : 𝟙_ C ⟶ (Ideal.obj (Two.obj ρ)).carrier :=
  Two.zero ρ ≫ (Ideal.yoneda (Two.obj ρ)).arrow

theorem mem_zeroIdeal (a : Γ ⟶ (Two.obj ρ).carrier) (e : Γ ⟶ 𝟙_ C) :
    Ideal.Mem (Two.obj ρ) a (e ≫ zeroIdeal ρ) ↔
      (Two.obj ρ).relates a (toUnit Γ ≫ Two.zero ρ) := by
  rw [zeroIdeal, ← Category.assoc, Ideal.mem_yoneda, toUnit_unique e (toUnit Γ)]

variable (ρ) in
/-- Every row is `↓0`: `r(b) = ↓0`. -/
def r : Two.obj ρ ⟶ Ideal.obj (Two.obj ρ) :=
  OmegaFunctor.ofArrow (toUnit _ ≫ zeroIdeal ρ) (by
    intro T x y _
    rw [comp_toUnit_assoc, comp_toUnit_assoc]
    exact (Ideal.obj (Two.obj ρ)).refl _)

theorem mem_row (a x : Γ ⟶ (Two.obj ρ).carrier) :
    Ideal.Mem (Two.obj ρ) a (x ≫ (r ρ).arrow) ↔ (Two.obj ρ).relates a (toUnit Γ ≫ Two.zero ρ) := by
  change Ideal.Mem _ a (x ≫ toUnit _ ≫ zeroIdeal ρ) ↔ _
  rw [← Category.assoc, mem_zeroIdeal]

variable (ρ) in
/-- The redundant presentation `(2, b ↦ ↓0)`. -/
def presentation : ApproximationPresentation ρ where
  B := Two.obj ρ
  r := r ρ
  le_yoneda := by
    intro T x
    apply (Ideal.relates_iff ..).mpr
    intro V e a ha
    rw [← Category.assoc, mem_row] at ha
    rw [← Category.assoc, Ideal.mem_yoneda]
    exact (Two.obj ρ).trans ha (Two.zero_le _)
  idempotent := by
    apply OmegaFunctor.ext
    apply Ideal.ext
    intro T e a
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_row]
    constructor
    · rintro ⟨V, d, hd, p, -, hap⟩
      have := hd
      rw [mem_row] at hap
      exact (Two.obj ρ).reflect d (by rw [comp_toUnit_assoc]; exact hap)
    · intro h
      refine Locally.here ⟨a, ?_, ?_⟩
      · rw [Category.id_comp, mem_row]
        exact h
      · rw [Category.id_comp, mem_row]
        exact h

theorem approx_iff (a b : Γ ⟶ (Two.obj ρ).carrier) :
    (presentation ρ).Approx a b ↔ (Two.obj ρ).relates a (toUnit Γ ≫ Two.zero ρ) :=
  mem_row a b

theorem factors_relation_iff
    (x : Γ ⟶ (presentation ρ).B.carrier ⊗ (presentation ρ).B.carrier) :
    (presentation ρ).relation.Factors x ↔
      (Two.obj ρ).relates (x ≫ fst _ _) (toUnit Γ ≫ Two.zero ρ) := by
  have hx : lift (x ≫ fst _ _) (x ≫ snd _ _) = x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h := (presentation ρ).relation_holds (x ≫ fst _ _) (x ≫ snd _ _)
  rw [hx] at h
  exact h.trans (approx_iff _ _)

/-- `ρ(a, b) ⇔ a ≤ 0` is decidable, by case analysis on `a`. -/
theorem isDecidable_relation : Truth.IsDecidable ρ (presentation ρ).relation := by
  refine (Truth.isDecidable_iff _).mpr fun T x t h1 h0 => ?_
  have k := Two.cases (x ≫ fst _ _) (pull t (Truth.value ρ))
    (fun S e he => (holds_pull ..).mpr (h0 e fun V d hd => Two.degenerate_of_one_le_zero (by
      have hr := (factors_relation_iff _).mp hd
      simp only [Category.assoc] at hr
      rwa [he, comp_toUnit_assoc] at hr)))
    (fun S e he => (holds_pull ..).mpr (h1 e ((factors_relation_iff _).mpr (by
      rw [Category.assoc, he]
      exact (Two.obj ρ).refl _))))
  simpa only [holds_pull, Category.id_comp] using k

/-- The presentation is searchable when `⊥ ∈ Σ` and `2` is overt. -/
theorem isSearchable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) : (presentation ρ).IsSearchable σ :=
  ⟨hover, Truth.IsDecidable.admissible hD hbot isDecidable_relation⟩

/-- Every rounded ideal is `↓0`. -/
theorem mem_rounded (b : Γ ⟶ (presentation ρ).B.carrier)
    (I : Γ ⟶ (presentation ρ).rounded.carrier) :
    (presentation ρ).Mem b I ↔ (Two.obj ρ).relates b (toUnit Γ ≫ Two.zero ρ) := by
  rw [ApproximationPresentation.mem_iff_rounded]
  constructor
  · rintro ⟨V, d, hd, a, -, hba⟩
    have := hd
    exact (Two.obj ρ).reflect d (by rw [comp_toUnit_assoc]; exact (approx_iff _ _).mp hba)
  · intro h
    have hI := Ideal.inhabited (presentation ρ).B (I ≫ (presentation ρ).locus.arrow)
    refine hI.map fun V d ⟨a, ha⟩ => ⟨a, ?_, (approx_iff _ _).mpr ?_⟩
    · simpa only [ApproximationPresentation.Mem, Category.assoc] using ha
    · have h' := (Two.obj ρ).reindex d h
      rwa [comp_toUnit_assoc] at h'

/-- `D_r` has exactly one point. -/
theorem rounded_eq (I J : Γ ⟶ (presentation ρ).rounded.carrier) : I = J :=
  (presentation ρ).rounded_ext fun _ e b =>
    (mem_rounded b (e ≫ I)).trans (mem_rounded b (e ≫ J)).symm

/-- In the one-point dcpo `D_r` every element is way below every element. -/
theorem wayBelow_all (p x : Γ ⟶ (presentation ρ).rounded.carrier) :
    (Ideal.wayBelow (presentation ρ).completion).Holds p x := by
  rw [Ideal.wayBelow_iff]
  intro T e I _
  obtain ⟨V, d, hd, z, hz⟩ := Ideal.inhabited _ I
  have := hd
  apply Ideal.mem_reflect _ d
  rw [rounded_eq (d ≫ e ≫ p) z]
  exact hz

/-- In a nondegenerate context `1 ≤ 0` fails at the global elements. -/
private theorem not_one_le_zero (hnd : ¬ Truth.Degenerate ρ (𝟙_ C))
    (h : (Two.obj ρ).relates (Two.one ρ) (toUnit (𝟙_ C) ≫ Two.zero ρ)) : False :=
  hnd (Two.degenerate_of_one_le_zero (by
    simpa only [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp] using h))

/-- **Remark 20.4.** The converse of `I(b) ⇒ r(b) ≪ I` need not hold for a redundant searchable
presentation: `r(1) ≪ r(1)`, but `1 ∉ r(1)`. -/
theorem converse_fails (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ∃ R : ApproximationPresentation ρ, R.IsSearchable σ ∧
      ∃ (b : 𝟙_ C ⟶ R.B.carrier) (I : 𝟙_ C ⟶ R.rounded.carrier),
        (Ideal.wayBelow R.completion).Holds (b ≫ R.basic.arrow) I ∧ ¬ R.Mem b I :=
  ⟨presentation ρ, isSearchable hD hbot hover, Two.one ρ,
    Two.one ρ ≫ (presentation ρ).basic.arrow, wayBelow_all _ _,
    fun h => not_one_le_zero hnd ((mem_rounded _ _).mp h)⟩

/-- **Remark 20.4**: the redundant presentation is not exact. -/
theorem not_isExact (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) : ¬ (presentation ρ).IsExact :=
  fun hx => not_one_le_zero hnd
    ((approx_iff _ _).mp ((hx (Two.one ρ) (Two.one ρ)).mpr (wayBelow_all _ _)))

end RedundantTwo

end EffectiveDomainTheory
