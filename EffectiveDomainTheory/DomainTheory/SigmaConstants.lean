import EffectiveDomainTheory.PartialFunctions.DiscreteDecisions
import EffectiveDomainTheory.Foundations.DecidableLogic

/-!
# The `Σ`-constant observations (Examples 15.4, 15.6 and 31.1)

Examples 15.4, 15.6 and 31.1 equip an internal dcpo with "the family of `Σ`-constant
observations": the upper predicates `x ↦ s` with `s ∈ Σ`. The manuscript notes that they form an
observation structure, because finite meets and overt joins of constants are computed pointwise.
This file proves that for any preorder with a global point. Each of the three examples has one:
`0` in `2`, `⊥` in `Ω` and in `∇D₀`.

* `Upper.evalAt p`: evaluation of an upper predicate at a global point `p`, a retraction of the
  constant map `Ω → Up(P)` (`Upper.constant_evalAt`).
* `Upper.constLocus σ P`: the image of `Σ ↪ Ω → Up(P)`. A predicate is `Σ`-constant exactly when
  it is `x ↦ s` for some `s : Γ → Σ` (`Upper.factors_constLocus`). Equivalently it is `Σ`-valued
  and takes the value it has at `p` everywhere (`Upper.factors_constLocus_iff`).
* `Upper.constLocus_isObservation`: **the `Σ`-constants form an observation structure.** Meets
  and overt unions of constants are constant, and the `Σ`-valued predicates are closed under
  them (Proposition 19.9).
* `ObservedDcpo.sigmaConstant D p`: an internal dcpo observed by its `Σ`-constants. Constants are
  Scott open.
* `ObservedPreorder.points_eq_top_of_le_uppers`: if every observation is `Σ`-valued then every
  point is effective. This applies to the `Σ`-constants (`ObservedDcpo.sigmaConstant_points`)
  and to the observations `Σ^A` of a discrete dcpo (`DiscreteDcpo.observed_points`).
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

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- A truth value lies in `Σ` exactly when the subobject it names is `Σ`-classified. -/
theorem admissible_homEquiv_iff' (p : Γ ⟶ Ω) : Admissible ρ σ (ρ.homEquiv p) ↔ σ.Factors p := by
  rw [admissible_iff_factor, Equiv.symm_apply_apply]
  exact (InternalLogic.factors_iff_arrow σ p).symm

namespace Upper

/-! ## Evaluation at a global point -/

section Eval

variable {P : OmegaCat ρ} (p : 𝟙_ C ⟶ P.carrier)

/-- Evaluation of upper predicates at the global point `p`. -/
def evalAt : (obj P).carrier ⟶ Ω :=
  Truth.name ρ (Points.value P (toUnit _ ≫ p) (𝟙 _))

theorem holds_evalAt (U : Γ ⟶ (obj P).carrier) :
    Truth.Holds ρ (U ≫ evalAt p) ↔ Mem P (toUnit Γ ≫ p) U := by
  rw [evalAt, Truth.holds_name, Points.factors_value, Category.comp_id, comp_toUnit_assoc]

theorem homEquiv_evalAt (U : Γ ⟶ (obj P).carrier) :
    ρ.homEquiv (U ≫ evalAt p) = Points.value P (toUnit Γ ≫ p) U :=
  eq_of_holds fun _ k => by
    rw [← Truth.pull_value, holds_pull]
    change Truth.Holds ρ (k ≫ U ≫ evalAt p) ↔ _
    rw [← Category.assoc, holds_evalAt, Points.factors_value, comp_toUnit_assoc]

/-- Evaluation at `p` is a retraction of the constant predicates. -/
@[reassoc (attr := simp)] theorem constant_evalAt : constant P ≫ evalAt p = 𝟙 Ω :=
  Truth.ext fun _ e => by
    rw [← Category.assoc, holds_evalAt, mem_constant, Category.comp_id]

include p in
theorem mono_constant : Mono (constant P) :=
  ⟨fun g h e => by
    have := congrArg (· ≫ evalAt p) e
    simpa only [Category.assoc, constant_evalAt, Category.comp_id] using this⟩

end Eval

/-! ## The `Σ`-constant upper predicates -/

variable (σ) in
/-- The `Σ`-constant upper predicates `x ↦ s`, `s ∈ Σ`: the image of `Σ ↪ Ω → Up(P)`. -/
def constLocus (P : OmegaCat ρ) : Subobject (obj P).carrier :=
  imageSubobject (σ.arrow ≫ constant P)

section Locus

variable {P : OmegaCat ρ} (p : 𝟙_ C ⟶ P.carrier)

include p in
/-- On a preorder with a global point, a predicate is `Σ`-constant exactly when it is `x ↦ s`
for some `s : Γ → Σ`. -/
theorem factors_constLocus (U : Γ ⟶ (obj P).carrier) :
    (constLocus σ P).Factors U ↔ ∃ s : Γ ⟶ (σ : C), s ≫ σ.arrow ≫ constant P = U := by
  have := mono_constant p
  rw [constLocus, imageSubobject_mono, Subobject.mk_factors_iff]
  exact Iff.rfl

/-- A predicate is constant when its value everywhere is its value at `p`. -/
def IsConst (U : Γ ⟶ (obj P).carrier) : Prop :=
  ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier), Mem P x (e ≫ U) ↔ Mem P (toUnit T ≫ p) (e ≫ U)

theorem isConst_iff (U : Γ ⟶ (obj P).carrier) :
    IsConst p U ↔ U ≫ evalAt p ≫ constant P = U := by
  constructor
  · intro h
    apply ext P
    intro T e x
    rw [← Category.assoc, ← Category.assoc, mem_constant, holds_evalAt]
    exact (h e x).symm
  · intro h T e x
    rw [← h]
    simp only [← Category.assoc]
    rw [mem_constant, mem_constant]

theorem isConst_const (t : Γ ⟶ Ω) : IsConst p (t ≫ constant P) := fun T e x => by
  rw [← Category.assoc, mem_constant, mem_constant]

/-- A `Σ`-constant predicate is `Σ`-valued and constant. -/
theorem factors_constLocus_iff (U : Γ ⟶ (obj P).carrier) :
    (constLocus σ P).Factors U ↔ (SemidecidableUpper.uppers σ P).Factors U ∧ IsConst p U := by
  rw [factors_constLocus p]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(SemidecidableUpper.factors_uppers_iff _).mpr fun T e x => ?_, ?_⟩
    · have h : e ≫ s ≫ σ.arrow ≫ constant P = (e ≫ s ≫ σ.arrow) ≫ constant P := by
        simp only [Category.assoc]
      rw [h, Points.value_constant, admissible_homEquiv_iff']
      simpa only [Category.assoc] using Subobject.factors_comp_arrow (e ≫ s)
    · simpa only [Category.assoc] using isConst_const p (s ≫ σ.arrow)
  · rintro ⟨hU, hc⟩
    have hv := (SemidecidableUpper.factors_uppers_iff U).mp hU (𝟙 Γ) (toUnit Γ ≫ p)
    rw [Category.id_comp, ← homEquiv_evalAt, admissible_homEquiv_iff'] at hv
    refine ⟨σ.factorThru _ hv, ?_⟩
    rw [Subobject.factorThru_arrow_assoc, Category.assoc]
    exact (isConst_iff p U).mp hc

include p in
theorem constLocus_le_uppers : constLocus σ P ≤ SemidecidableUpper.uppers σ P :=
  le_iff_holds.mpr fun _ U hU => ((factors_constLocus_iff p U).mp hU).1

include p in
/-- **The `Σ`-constants form an observation structure** (Examples 15.4, 15.6 and 31.1):
finite meets and overt unions of constants are constant, computed pointwise. -/
theorem constLocus_isObservation (hD : IsDominance ρ σ) :
    IsObservationStructure σ P (constLocus σ P) where
  constant j s := (holds_globalFamily ..).mpr ((factors_constLocus p _).mpr ⟨s, rfl⟩)
  top j := by
    rw [holds_globalFamily, factors_constLocus_iff p]
    refine ⟨(holds_globalFamily ..).mp ((SemidecidableUpper.uppers_isObservation hD P).top j), ?_⟩
    intro T e x
    rw [comp_toUnit_assoc]
    exact iff_of_true (mem_top _ _ _) (mem_top _ _ _)
  meet j U V hU hV := by
    rw [holds_globalFamily, factors_constLocus_iff p] at hU hV ⊢
    refine ⟨(holds_globalFamily ..).mp ((SemidecidableUpper.uppers_isObservation hD P).meet j
      ((holds_globalFamily ..).mpr hU.1) ((holds_globalFamily ..).mpr hV.1)), ?_⟩
    intro T e x
    rw [comp_lift_assoc, mem_meet, mem_meet, hU.2 e x, hV.2 e x]
  union j S hS ho := by
    rw [holds_globalFamily, factors_constLocus_iff p]
    have hc : ∀ ⦃T' : C⦄ (e : T' ⟶ _) (V : T' ⟶ (obj P).carrier),
        Family.Holds S V e → IsConst p V := fun _ e V h =>
      ((factors_constLocus_iff p V).mp ((holds_globalFamily ..).mp (hS e V h))).2
    refine ⟨(holds_globalFamily ..).mp ((SemidecidableUpper.uppers_isObservation hD P).union j S
      (fun _ e V h => (holds_globalFamily ..).mpr (Subobject.factors_of_le V
        (constLocus_le_uppers p) ((holds_globalFamily ..).mp (hS e V h)))) ho), ?_⟩
    intro T e x
    rw [mem_union, mem_union]
    constructor
    · exact fun h => h.map fun _ d ⟨V, hV, hx⟩ => ⟨V, hV, by
        have k := (hc _ V hV) (𝟙 _) (d ≫ x)
        rw [Category.id_comp] at k
        rw [comp_toUnit_assoc]
        exact k.mp hx⟩
    · exact fun h => h.map fun _ d ⟨V, hV, hx⟩ => ⟨V, hV, by
        have k := (hc _ V hV) (𝟙 _) (d ≫ x)
        rw [Category.id_comp] at k
        rw [comp_toUnit_assoc] at hx
        exact k.mpr hx⟩

end Locus

end Upper

open Upper

/-! ## Effective points -/

namespace ObservedPreorder

/-- If every observation is `Σ`-valued, every point is effective. -/
theorem points_eq_top_of_le_uppers {X : ObservedPreorder ρ σ}
    (h : X.obs ≤ SemidecidableUpper.uppers σ X.carrier) : X.points = ⊤ := by
  apply eq_top_iff.mpr
  apply le_iff_holds.mpr
  intro T x _
  apply (Points.factors_points_iff x).mpr
  intro T' e U hU
  simpa only [Category.id_comp] using
    (SemidecidableUpper.factors_uppers_iff U).mp (Subobject.factors_of_le U h hU) (𝟙 _) (e ≫ x)

end ObservedPreorder

namespace ObservedDcpo

variable (σ) in
/-- An internal dcpo with a global point, observed by its `Σ`-constant predicates. -/
abbrev sigmaConstant (hD : IsDominance ρ σ) (D : Ideal.Algebra ρ) (p : 𝟙_ C ⟶ D.A.carrier) :
    ObservedDcpo ρ σ where
  dcpo := D
  obs := constLocus σ D.A
  isObservation := constLocus_isObservation p hD
  scott _ U hU := by
    obtain ⟨s, rfl⟩ := (factors_constLocus p U).mp hU
    rw [← Category.assoc]
    exact isScott_constant _

/-- Every point of a dcpo observed by its `Σ`-constants is effective. -/
theorem sigmaConstant_points (hD : IsDominance ρ σ) (D : Ideal.Algebra ρ)
    (p : 𝟙_ C ⟶ D.A.carrier) : (ObservedPreorder.underlying (sigmaConstant σ hD D p)).points = ⊤ :=
  ObservedPreorder.points_eq_top_of_le_uppers (constLocus_le_uppers p)

end ObservedDcpo

namespace DiscreteDcpo

/-- Every point of a discrete dcpo observed by `Σ^A` is effective. -/
theorem observed_points (hD : IsDominance ρ σ) (A : C) :
    (ObservedPreorder.underlying (observed σ A hD)).points = ⊤ :=
  ObservedPreorder.points_eq_top_of_le_uppers le_rfl

end DiscreteDcpo

end EffectiveDomainTheory
