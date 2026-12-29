import EffectiveDomainTheory.PartialFunctions.Guarded.FirstEntry
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExtents
import EffectiveDomainTheory.PartialFunctions.Recursion.FiniteReturns

/-!
# The first-entry decomposition determines the diagram (§36, after Definition 36.7)

The decomposition `B(a) ≅ Σ_{x ≥ a} ▷B(x)` determines `B` by induction. If `Z` is a diagram over the
constant diagram of `D` with an isomorphism `e : Z ≅ Σ_{Δp} (Δq)* ▷ Z`, then there is exactly one
morphism `Z → B` which respects the two decompositions, and it is an isomorphism
(`InverseDiagram.firstEntry_unique`).

* **Unrolling.** An element `z` at stage `n` over `a` has a first entry `x ≥ a`
  (`InverseDiagram.firstOf`) and a rest in `▷Z(x)` (`InverseDiagram.restOf`). Repeating this gives
  the entries `x₀ ≤ ⋯ ≤ x_n` (`InverseDiagram.entryOf`, `InverseDiagram.unroll`).
* **Uniqueness, injectivity and surjectivity** are proved by induction on the stage.

For a least element `⊥` the diagram of histories is recovered as `Hist D = B(⊥)`
(`InverseDiagram.historiesIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {D : OmegaCat ρ}

namespace InverseDiagram

/-! ## `Hist D = B(⊥)` -/

section Least

variable (b : 𝟙_ C ⟶ D.carrier)
  (hb : ∀ ⦃T : C⦄ (d : T ⟶ D.carrier), D.relates (toUnit T ≫ b) d)

variable (X 𝒩) in
/-- **`Hist D = B(⊥)`** for a least element `⊥`, over any parameter object. -/
def historiesIso : historyDiagram X 𝒩 D ≅ baseChange (toUnit X ≫ b) (startAbove 𝒩 D) :=
  let H := historyDiagram X 𝒩 D
  have hle : D.relates (H.base ≫ toUnit X ≫ b) (headOf (prefixOf (𝟙 H.total))) := by
    rw [← Category.assoc, toUnit_unique (H.base ≫ toUnit X) (toUnit _)]
    exact hb _
  isoOfArrow
    { arrow := baseLift (toUnit X ≫ b) (aboveAt (prefixOf (𝟙 H.total)) _ hle) H.base
        (aboveAt_base _ _ _)
      stage := by
        rw [baseLift_stage, ← abovePrefix_len, aboveAt_prefix_assoc, prefixOf_len,
          Category.id_comp]
      base := baseLift_base _ _ _ _
      natural := fun T w w' m h => by
        have k := (history_res _ _ _).mp h
        have e : ∀ v : T ⟶ H.total, (v ≫ aboveAt (prefixOf (𝟙 H.total)) _ hle) ≫
            abovePrefix 𝒩 D = prefixOf v := fun v => by
          rw [Category.assoc, aboveAt_prefix, comp_prefixOf, Category.comp_id]
        have e' : ∀ v : T ⟶ H.total, (v ≫ aboveAt (prefixOf (𝟙 H.total)) _ hle) ≫
            (startAbove 𝒩 D).base = v ≫ H.base ≫ toUnit X ≫ b := fun v => by
          rw [Category.assoc, aboveAt_base]
        rw [baseChange_res, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          baseLift_proj, baseLift_base, above_res, e, e, e', e']
        refine ⟨⟨k.1, ?_⟩, k.2⟩
        rw [← Category.assoc, ← Category.assoc w, k.2] }
    (atPrefix (baseProj _ _ ≫ abovePrefix 𝒩 D) (baseChange _ _).base)
    (by
      rw [comp_atPrefix, baseLift_proj_assoc, baseLift_base, aboveAt_prefix]
      have k := atPrefix_eta (𝟙 H.total)
      rwa [Category.id_comp] at k)
    (baseChange_hom_ext _
      (by
        rw [Category.assoc, baseLift_proj, Category.id_comp]
        refine above_ext ?_ ?_
        · rw [Category.assoc, aboveAt_prefix, comp_prefixOf, Category.comp_id, prefixOf_atPrefix]
        · rw [Category.assoc, aboveAt_base, ← Category.assoc, atPrefix_base, baseProj_base])
      (by rw [Category.assoc, baseLift_base, atPrefix_base, Category.id_comp]))

end Least

/-! ## The first entry and the rest of an element -/

section Fixed

variable [HasFiniteCoproducts C] {Z Z' : InverseDiagram 𝒩 D.carrier}
variable (e : Z ≅ (firstEntryFunctor 𝒩 D).obj Z) (e' : Z' ≅ (firstEntryFunctor 𝒩 D).obj Z')

/-- The rest of an element, in `▷Z` over its first entry. -/
def restOf : Z.total ⟶ (later ρ Z).total :=
  (e.hom.arrow : Z.total ⟶ (baseChange (upperOf D) (later ρ Z)).total) ≫
    baseProj (upperOf D) (later ρ Z)

/-- The pair of the base point and the first entry. -/
def pairOf : Z.total ⟶ (D.matrix : C) :=
  (e.hom.arrow : Z.total ⟶ (baseChange (upperOf D) (later ρ Z)).total) ≫
    (baseChange (upperOf D) (later ρ Z)).base

/-- The first entry of an element. -/
def firstOf : Z.total ⟶ D.carrier := restOf e ≫ (later ρ Z).base

theorem pairOf_lower : pairOf e ≫ lowerOf D = Z.base :=
  (Category.assoc _ _ _).trans e.hom.base

theorem pairOf_upper : pairOf e ≫ upperOf D = firstOf e := by
  rw [pairOf, firstOf, restOf, Category.assoc, Category.assoc, baseProj_base]

theorem restOf_stage : restOf e ≫ (later ρ Z).stage = Z.stage := by
  rw [restOf, Category.assoc, baseProj_stage]
  exact e.hom.stage

theorem base_le_firstOf (z : T ⟶ Z.total) : D.relates (z ≫ Z.base) (z ≫ firstOf e) := by
  have k := pair_le (z ≫ pairOf e)
  rwa [Category.assoc, Category.assoc, pairOf_lower, pairOf_upper] at k

theorem restOf_res {z w : T ⟶ Z.total} {m : T ⟶ 𝒩.N} (h : Z.Res z m w) :
    (later ρ Z).Res (z ≫ restOf e) m (w ≫ restOf e) := by
  have k := ((baseChange_res _ _ _ _).mp ((dependentSum_res _ _ _ _ _).mp (e.hom.natural h))).1
  rw [restOf, ← Category.assoc, ← Category.assoc]
  exact k

/-- An element is determined by its base point and its rest. -/
theorem restOf_ext {z w : T ⟶ Z.total} (hb : z ≫ Z.base = w ≫ Z.base)
    (hr : z ≫ restOf e = w ≫ restOf e) : z = w := by
  have hinj : (z ≫ e.hom.arrow : T ⟶ (baseChange (upperOf D) (later ρ Z)).total) =
      w ≫ e.hom.arrow := by
    refine baseChange_hom_ext (upperOf D) ?_ ?_
    · exact (Category.assoc _ _ _).trans (hr.trans (Category.assoc _ _ _).symm)
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      change z ≫ pairOf e = w ≫ pairOf e
      refine pair_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pairOf_lower, hb]
      · rw [Category.assoc, Category.assoc, pairOf_upper, firstOf, ← Category.assoc, hr,
          Category.assoc]
  rw [← hom_inv_apply e z, ← hom_inv_apply e w]
  exact congrArg (· ≫ e.inv.arrow) hinj

/-- Every element of `▷Z(x)` with `a ≤ x` is the rest of an element over `a`. -/
theorem exists_of_rest (a : T ⟶ D.carrier) (y : T ⟶ (later ρ Z).total)
    (h : D.relates a (y ≫ (later ρ Z).base)) :
    ∃ z : T ⟶ Z.total, z ≫ Z.base = a ∧ z ≫ restOf e = y := by
  obtain ⟨r, h₁, h₂⟩ := exists_pair h
  let q : T ⟶ ((firstEntryFunctor 𝒩 D).obj Z).total :=
    (baseLift (upperOf D) y r h₂.symm : T ⟶ (baseChange (upperOf D) (later ρ Z)).total)
  have hq : (q ≫ e.inv.arrow) ≫ e.hom.arrow = q := hom_inv_apply e.symm q
  refine ⟨q ≫ e.inv.arrow, ?_, ?_⟩
  · have k : (q ≫ e.inv.arrow) ≫ pairOf e = r := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (baseChange (upperOf D) (later ρ Z)).base) hq).trans
        (baseLift_base _ _ _ _))
    rw [← pairOf_lower e]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ lowerOf D) k).trans h₁)
  · rw [restOf, ← Category.assoc]
    exact (congrArg (· ≫ baseProj (upperOf D) (later ρ Z)) hq).trans (baseLift_proj _ _ _ _)

/-- **Respecting the decompositions** means commuting with the rest. -/
theorem respects_iff (φ : Z ⟶ Z') : φ ≫ e'.hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ ↔
    φ.arrow ≫ restOf e' = restOf e ≫ (laterMap ρ φ).arrow := by
  have hp : ((firstEntryFunctor 𝒩 D).map φ).arrow ≫ baseProj (upperOf D) (later ρ Z') =
      baseProj (upperOf D) (later ρ Z) ≫ (laterMap ρ φ).arrow :=
    baseChangeMap_proj (upperOf D) (laterMap ρ φ)
  have hr : (e.hom ≫ (firstEntryFunctor 𝒩 D).map φ).arrow ≫ baseProj (upperOf D) (later ρ Z') =
      restOf e ≫ (laterMap ρ φ).arrow := by
    rw [comp_arrow, restOf, Category.assoc]
    exact (congrArg (e.hom.arrow ≫ ·) hp).trans (Category.assoc _ _ _).symm
  constructor
  · intro h
    rw [← hr, ← h, comp_arrow, restOf]
    exact (Category.assoc _ _ _).symm
  · intro h
    refine hom_ext (baseChange_hom_ext (upperOf D) ?_ ?_)
    · refine Eq.trans ?_ hr.symm
      rw [← h, comp_arrow, restOf]
      exact Category.assoc _ _ _
    · refine pair_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((φ ≫ e'.hom).base.trans
          ((e.hom ≫ (firstEntryFunctor 𝒩 D).map φ).base.symm.trans (Category.assoc _ _ _).symm))
      · have up : ∀ q : Z.total ⟶ (baseChange (upperOf D) (later ρ Z')).total,
            (q ≫ (baseChange (upperOf D) (later ρ Z')).base) ≫ upperOf D =
              (q ≫ baseProj (upperOf D) (later ρ Z')) ≫ (later ρ Z').base := fun q => by
          rw [Category.assoc, Category.assoc, baseProj_base]
        refine (up _).trans (Eq.trans (congrArg (· ≫ (later ρ Z').base) ?_) (up _).symm)
        refine Eq.trans ?_ hr.symm
        rw [← h, comp_arrow, restOf]
        exact Category.assoc _ _ _

/-! ## Unrolling -/

private theorem exists_capOf : ∃ z : D.carrier ⟶ Z.total,
    z ≫ Z.base = 𝟙 _ ∧ z ≫ restOf e = laterZero ρ Z :=
  exists_of_rest e (𝟙 _) (laterZero ρ Z) (by
    have k := laterZero_base (A := Z) ρ (𝟙 D.carrier)
    rw [Category.id_comp] at k
    rw [k]
    exact D.refl _)

private theorem exists_stepOf : ∃ s : (later ρ Z).total ⟶ Z.total,
    laterZero ρ Z ≫ s = (exists_capOf e).choose ∧ laterSucc ρ Z ≫ s = 𝟙 _ :=
  (later_isDisjointUnion ρ Z).exists_desc _ _

/-- The next element: the rest at a successor stage, and a repetition of the first entry at stage
zero. -/
def stepOf : Z.total ⟶ Z.total := restOf e ≫ (exists_stepOf e).choose

theorem stepOf_succ {z y : T ⟶ Z.total} (h : z ≫ restOf e = y ≫ laterSucc ρ Z) :
    z ≫ stepOf e = y := by
  rw [stepOf, ← Category.assoc, h, Category.assoc, (exists_stepOf e).choose_spec.2,
    Category.comp_id]

theorem stepOf_base (z : T ⟶ Z.total) : (z ≫ stepOf e) ≫ Z.base = z ≫ firstOf e := by
  refine (later_isDisjointUnion ρ Z).hom_ext_cases (z ≫ restOf e) (fun S d x hx => ?_)
    fun S d y hy => ?_
  · have k : d ≫ z ≫ stepOf e = x ≫ (exists_capOf e).choose := by
      rw [stepOf, ← Category.assoc z, ← Category.assoc d, hx, Category.assoc,
        (exists_stepOf e).choose_spec.1]
    rw [← Category.assoc, k, Category.assoc, (exists_capOf e).choose_spec.1, firstOf,
      ← Category.assoc z, ← Category.assoc d, hx, laterZero_base, Category.comp_id]
  · rw [← Category.assoc, ← Category.assoc, stepOf_succ e ((Category.assoc _ _ _).trans hy),
      firstOf, ← Category.assoc z, ← Category.assoc d, hy, laterSucc_base]

/-- The first entry of the element reached after `i` steps. -/
def entryOf : 𝒩.N ⊗ Z.total ⟶ D.carrier := 𝒩.iter (𝟙 _) (stepOf e) ≫ firstOf e

theorem entryOf_zero (z : T ⟶ Z.total) : lift (𝒩.zeroAt T) z ≫ entryOf e = z ≫ firstOf e := by
  rw [entryOf, ← Category.assoc, 𝒩.iter_zero, Category.comp_id]

theorem entryOf_succ (i : T ⟶ 𝒩.N) (z : T ⟶ Z.total) :
    lift (i ≫ 𝒩.succ) z ≫ entryOf e = lift i (z ≫ stepOf e) ≫ entryOf e := by
  have h₁ : (𝒩.N ◁ stepOf e) ≫ 𝒩.iter (𝟙 _) (stepOf e) = 𝒩.iter (stepOf e) (stepOf e) :=
    𝒩.iter_unique _ _ _
      (fun T z => by
        rw [← Category.assoc, lift_whiskerLeft, 𝒩.iter_zero, Category.comp_id])
      (fun T n z => by
        rw [← Category.assoc, lift_whiskerLeft, 𝒩.iter_succ, ← Category.assoc (lift n z),
          ← Category.assoc (lift n z), lift_whiskerLeft, Category.assoc])
  have h₂ : 𝒩.iter (𝟙 _) (stepOf e) ≫ stepOf e = 𝒩.iter (stepOf e) (stepOf e) :=
    𝒩.iter_unique _ _ _
      (fun T z => by rw [← Category.assoc, 𝒩.iter_zero, Category.comp_id])
      (fun T n z => by rw [← Category.assoc, 𝒩.iter_succ, Category.assoc])
  rw [entryOf, ← Category.assoc, 𝒩.iter_succ, h₂, ← h₁, ← Category.assoc, lift_whiskerLeft,
    Category.assoc]

theorem entryOf_increasing : 𝒩.IsIncreasing D (entryOf e) := fun T i z => by
  have k : lift (i ≫ 𝒩.succ) z ≫ entryOf e =
      ((lift i z ≫ 𝒩.iter (𝟙 _) (stepOf e)) ≫ stepOf e) ≫ firstOf e := by
    rw [entryOf, ← Category.assoc, 𝒩.iter_succ, ← Category.assoc (lift i z)]
  rw [k, entryOf, ← Category.assoc, ← stepOf_base e]
  exact base_le_firstOf e _

/-- Truncation keeps the entries up to `m`. -/
theorem entryOf_res {z w : T ⟶ Z.total} {m i : T ⟶ 𝒩.N} (h : Z.Res z m w)
    (hi : 𝒩.le.Factors (lift i m)) : lift i w ≫ entryOf e = lift i z ≫ entryOf e := by
  let Γ := (Z.total ⊗ 𝒩.N) ⊗ Z.total
  let P : Subobject (𝒩.N ⊗ Γ) := pull (snd _ _) (resGraph Z) ⊓
    pull (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) 𝒩.le
  let Q : Subobject (𝒩.N ⊗ Γ) := equalizerSubobject
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ entryOf e)
    (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _) ≫ entryOf e)
  have hP : ∀ {S : C} (i m : S ⟶ 𝒩.N) (z w : S ⟶ Z.total),
      P.Factors (lift i (lift (lift z m) w)) ↔ Z.Res z m w ∧ 𝒩.le.Factors (lift i m) := by
    intro S i m z w
    simp only [P, holds_inf, holds_pull, lift_snd, factors_resGraph, comp_lift, lift_fst,
      lift_snd_assoc, lift_fst_assoc]
  have hQ : ∀ {S : C} (i m : S ⟶ 𝒩.N) (z w : S ⟶ Z.total),
      Q.Factors (lift i (lift (lift z m) w)) ↔
        lift i w ≫ entryOf e = lift i z ≫ entryOf e := by
    intro S i m z w
    simp only [Q, equalizerSubobject_factors_iff, comp_lift_assoc, lift_fst, lift_snd_assoc,
      lift_snd, lift_fst_assoc]
  have eta : ∀ {S : C} (γ : S ⟶ Γ), ∃ z m w, γ = lift (lift z m) w := fun γ => by
    obtain ⟨p, w, rfl⟩ := exists_eq_lift γ
    obtain ⟨z, m, rfl⟩ := exists_eq_lift p
    exact ⟨z, m, w, rfl⟩
  refine (hQ i m z w).mp (𝒩.induction_forall ρ P Q (fun S γ h => ?_) (fun S n ih γ h => ?_) i _
    ((hP i m z w).mpr ⟨h, hi⟩))
  · obtain ⟨z, m, w, rfl⟩ := eta γ
    have k := (restOf_res e ((hP _ _ _ _).mp h).1).base
    rw [hQ, entryOf_zero, entryOf_zero, firstOf, ← Category.assoc, ← Category.assoc]
    exact k
  · obtain ⟨z, m, w, rfl⟩ := eta γ
    obtain ⟨hr, hle⟩ := (hP _ _ _ _).mp h
    obtain ⟨m', rfl, hle'⟩ := 𝒩.exists_pred_of_succ_le hle
    have hr' := restOf_res e hr
    obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hr'.le
    obtain ⟨y, hy, -⟩ := later_succ ρ hj
    rw [hy] at hr'
    obtain ⟨y', hyy, hy'⟩ := later_res_succ ρ hr'
    have k := (hQ _ _ _ _).mp (ih (𝟙 S) (lift (lift y m') y')
      ((hP _ _ _ _).mpr ⟨hyy, by rwa [Category.id_comp]⟩))
    rw [Category.id_comp] at k
    rw [hQ, entryOf_succ, entryOf_succ, stepOf_succ e hy, stepOf_succ e hy']
    exact k

private theorem exists_unrolled : ∃ w : Z.total ⟶ 𝒩.Prefix D, w ≫ 𝒩.len D = Z.stage ∧
    ∀ ⦃S : C⦄ (z : S ⟶ Z.total) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (z ≫ Z.stage)) →
      entry (z ≫ w) i = lift i z ≫ entryOf e :=
  exists_prefix Z.stage (entryOf e) fun _ z _ _ hij _ => increasing_le (entryOf_increasing e) z hij

/-- The entries of an element, as a prefix. -/
def unrolled : Z.total ⟶ 𝒩.Prefix D := (exists_unrolled e).choose

theorem unrolled_len (z : T ⟶ Z.total) : (z ≫ unrolled e) ≫ 𝒩.len D = z ≫ Z.stage := by
  rw [Category.assoc, unrolled, (exists_unrolled e).choose_spec.1]

theorem entry_unrolled (z : T ⟶ Z.total) (i : T ⟶ 𝒩.N)
    (h : 𝒩.le.Factors (lift i (z ≫ Z.stage))) :
    entry (z ≫ unrolled e) i = lift i z ≫ entryOf e := (exists_unrolled e).choose_spec.2 z i h

theorem unrolled_head (z : T ⟶ Z.total) : headOf (z ≫ unrolled e) = z ≫ firstOf e := by
  rw [headOf, entry_unrolled e z _ (𝒩.zero_le _), entryOf_zero]

theorem base_le_unrolled : D.relates Z.base (headOf (unrolled e)) := by
  have k := base_le_firstOf e (𝟙 Z.total)
  rwa [← unrolled_head, Category.id_comp, Category.id_comp] at k

/-- **Unrolling** `Z → B`. -/
def unroll : Z ⟶ startAbove 𝒩 D where
  arrow := aboveAt (unrolled e) Z.base (base_le_unrolled e)
  stage := by
    have k := unrolled_len e (𝟙 Z.total)
    rw [Category.id_comp, Category.id_comp] at k
    rw [← abovePrefix_len, aboveAt_prefix_assoc, k]
  base := aboveAt_base _ _ _
  natural T z w m h := by
    rw [above_res, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      aboveAt_prefix, aboveAt_base]
    refine ⟨⟨?_, ?_, fun S d i hi => ?_⟩, h.base⟩
    · rw [unrolled_len]
      exact h.le
    · rw [unrolled_len, h.stage]
    · have h' := h.comp d
      rw [← Category.assoc, ← Category.assoc, entry_unrolled e _ _ (by rwa [h'.stage]),
        entry_unrolled e _ _ (𝒩.le_trans hi h'.le), entryOf_res e h' hi]

theorem unroll_prefix (z : T ⟶ Z.total) :
    (z ≫ (unroll e).arrow) ≫ abovePrefix 𝒩 D = z ≫ unrolled e :=
  (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (aboveAt_prefix _ _ (base_le_unrolled e)))

/-! ## The decomposition of `B` -/

/-- The rest of a prefix `x₀ ≤ ⋯ ≤ x_n` above `a` is the prefix itself, in `▷B(x₀)`. -/
theorem restOf_startAbove (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ restOf (firstEntryIso 𝒩 D)) ≫ (laterStartAbove 𝒩 D).hom.arrow =
      b ≫ abovePrefix 𝒩 D := by
  have k : b ≫ restOf (firstEntryIso 𝒩 D) =
      (b ≫ abovePrefix 𝒩 D : T ⟶ (headed 𝒩 D).total) ≫ (laterStartAbove 𝒩 D).inv.arrow := by
    rw [← startAboveIso_proj, Category.assoc (b ≫ _), Category.assoc b, restOf]
    refine congrArg (b ≫ ·) ?_
    have h := baseChangeMap_proj (upperOf D) (laterStartAbove 𝒩 D).inv
    exact (Category.assoc _ _ _).trans (congrArg ((startAboveIso 𝒩 D).hom.arrow ≫ ·) h)
  rw [k]
  exact hom_inv_apply (laterStartAbove 𝒩 D).symm _

theorem firstOf_startAbove (b : T ⟶ (startAbove 𝒩 D).total) :
    b ≫ firstOf (firstEntryIso 𝒩 D) = headOf (b ≫ abovePrefix 𝒩 D) := by
  rw [firstOf, ← Category.assoc, ← base_comp (laterStartAbove 𝒩 D).hom, restOf_startAbove]
  exact headed_base _

/-- At a successor stage the prefix is a head with a prefix above it. -/
theorem prefix_of_rest {b b' : T ⟶ (startAbove 𝒩 D).total}
    (h : b ≫ restOf (firstEntryIso 𝒩 D) = b' ≫ laterSucc ρ _) :
    b ≫ abovePrefix 𝒩 D = b' ≫ cons 𝒩 D := by
  rw [← restOf_startAbove, h, laterStartAbove_succ]

/-- **Unrolling respects the decompositions.** -/
theorem unroll_respects :
    unroll e ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map (unroll e) := by
  rw [respects_iff]
  have hmono : Mono (laterStartAbove 𝒩 D).hom.arrow :=
    mono_of_mono_fac (h := 𝟙 _) (congrArg Hom.arrow (laterStartAbove 𝒩 D).hom_inv_id)
  refine (cancel_mono (laterStartAbove 𝒩 D).hom.arrow).mp ?_
  have key : ∀ z : Z.total ⟶ Z.total, z ≫ unrolled e =
      ((z ≫ restOf e) ≫ (laterMap ρ (unroll e)).arrow) ≫ (laterStartAbove 𝒩 D).hom.arrow := by
    intro z
    refine (later_isDisjointUnion ρ Z).hom_ext_cases (z ≫ restOf e) (fun S d x hx => ?_)
      fun S d y hy => ?_
    · have hs : ((d ≫ z) ≫ unrolled e) ≫ 𝒩.len D = 𝒩.zeroAt S := by
        rw [unrolled_len, ← restOf_stage e, ← Category.assoc, Category.assoc d, hx,
          laterZero_stage]
      have hf : (d ≫ z) ≫ firstOf e = x := by
        rw [firstOf, ← Category.assoc, Category.assoc d, hx, laterZero_base]
      rw [← Category.assoc, eq_single hs, unrolled_head, hf, ← Category.assoc, ← Category.assoc, hx,
        Category.assoc x, laterZero_map, laterStartAbove_zero]
    · have hy' : (d ≫ z) ≫ restOf e = y ≫ laterSucc ρ Z := (Category.assoc _ _ _).trans hy
      have hst : (d ≫ z) ≫ Z.stage = (y ≫ Z.stage) ≫ 𝒩.succ := by
        rw [← restOf_stage e, ← Category.assoc, hy', laterSucc_stage, restOf_stage]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hy, Category.assoc y,
        laterSucc_map, ← Category.assoc y, laterStartAbove_succ]
      refine prefix_ext_cons ?_ ?_ fun V c i hi => ?_
      · rw [unrolled_len, cons_len, stage_comp, hst]
      · rw [unrolled_head, cons_head, base_comp, firstOf, ← Category.assoc, hy', laterSucc_base]
      · rw [unrolled_len] at hi
        have hi' : 𝒩.le.Factors (lift i ((c ≫ y) ≫ Z.stage)) := by
          rw [hst, ← Category.assoc, 𝒩.succ_le_succ_iff] at hi
          rwa [Category.assoc]
        rw [← Category.assoc, entry_unrolled e _ _ (by rwa [Category.assoc]), entryOf_succ,
          stepOf_succ e (y := c ≫ y) (by rw [Category.assoc, hy', Category.assoc]),
          ← Category.assoc c, cons_succ, ← Category.assoc c, unroll_prefix,
          entry_unrolled e _ _ hi']
  have k := key (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at k
  rw [← k, restOf_startAbove]
  have k' := unroll_prefix e (𝟙 _)
  rwa [Category.id_comp, Category.id_comp] at k'

/-! ## Uniqueness, injectivity and surjectivity -/

variable {e} {φ : Z ⟶ startAbove 𝒩 D}

/-- What respecting the decompositions says at a generalized element. -/
theorem respects_at (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ)
    (z : T ⟶ Z.total) : (z ≫ φ.arrow) ≫ restOf (firstEntryIso 𝒩 D) =
      (z ≫ restOf e) ≫ (laterMap ρ φ).arrow := by
  rw [Category.assoc, (respects_iff e _ φ).mp h, Category.assoc]

theorem respects_succ (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ)
    {z y : T ⟶ Z.total} (hz : z ≫ restOf e = y ≫ laterSucc ρ Z) :
    (z ≫ φ.arrow) ≫ restOf (firstEntryIso 𝒩 D) = (y ≫ φ.arrow) ≫ laterSucc ρ _ := by
  rw [respects_at h, hz, Category.assoc, laterSucc_map, Category.assoc]

theorem respects_firstOf
    (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ)
    (z : T ⟶ Z.total) : headOf ((z ≫ φ.arrow) ≫ abovePrefix 𝒩 D) = z ≫ firstOf e := by
  rw [← firstOf_startAbove, firstOf, ← Category.assoc, respects_at h, base_comp, firstOf,
    Category.assoc]

/-- The entries of the image are those found by unrolling, by induction on the index. -/
theorem respects_entry (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ)
    (z : T ⟶ Z.total) (i : T ⟶ 𝒩.N) (hi : 𝒩.le.Factors (lift i (z ≫ Z.stage))) :
    entry ((z ≫ φ.arrow) ≫ abovePrefix 𝒩 D) i = lift i z ≫ entryOf e := by
  let P : Subobject (𝒩.N ⊗ Z.total) := pull (lift (fst _ _) (snd _ _ ≫ Z.stage)) 𝒩.le
  let Q : Subobject (𝒩.N ⊗ Z.total) := equalizerSubobject
    (entry ((snd _ _ ≫ φ.arrow) ≫ abovePrefix 𝒩 D) (fst _ _)) (entryOf e)
  have hP : ∀ {S : C} (i : S ⟶ 𝒩.N) (z : S ⟶ Z.total), P.Factors (lift i z) ↔
      𝒩.le.Factors (lift i (z ≫ Z.stage)) := fun i z => by
    rw [holds_pull, comp_lift, lift_fst, lift_snd_assoc]
  have hQ : ∀ {S : C} (i : S ⟶ 𝒩.N) (z : S ⟶ Z.total), Q.Factors (lift i z) ↔
      entry ((z ≫ φ.arrow) ≫ abovePrefix 𝒩 D) i = lift i z ≫ entryOf e := fun i z => by
    rw [equalizerSubobject_factors_iff, comp_entry, lift_fst, ← Category.assoc, ← Category.assoc,
      lift_snd]
  refine (hQ i z).mp (𝒩.induction_forall ρ P Q (fun S z _ => ?_) (fun S n ih z hz => ?_) i z
    ((hP i z).mpr hi))
  · rw [hQ, entryOf_zero]
    exact respects_firstOf h z
  · have hz := (hP _ _).mp hz
    obtain ⟨j, hj, hnj⟩ := 𝒩.exists_pred_of_succ_le hz
    obtain ⟨y, hy, hs⟩ := later_succ ρ (w := z ≫ restOf e) (n := j)
      (by rw [Category.assoc, restOf_stage, hj])
    have k := (hQ _ _).mp (ih (𝟙 S) y ((hP _ _).mpr (by rwa [Category.id_comp, hs])))
    rw [Category.id_comp] at k
    rw [hQ, entryOf_succ, stepOf_succ e hy, prefix_of_rest (respects_succ h hy), cons_succ, k]

/-- **Uniqueness.** -/
theorem respects_unique
    (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ) : φ = unroll e := by
  apply hom_ext
  refine above_ext (prefix_ext ?_ fun S d i hi => ?_) (φ.base.trans (unroll e).base.symm)
  · rw [Category.assoc, Category.assoc, abovePrefix_len, φ.stage, (unroll e).stage]
  · have hd : 𝒩.le.Factors (lift i (d ≫ Z.stage)) := by
      rwa [Category.assoc, abovePrefix_len, φ.stage] at hi
    rw [← Category.assoc, ← Category.assoc, respects_entry h d i hd,
      respects_entry (unroll_respects e) d i hd]

/-- Injectivity, by induction on the stage. -/
theorem respects_injective
    (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ)
    {z w : T ⟶ Z.total} (hzw : z ≫ φ.arrow = w ≫ φ.arrow) : z = w := by
  let P : Subobject (𝒩.N ⊗ (Z.total ⊗ Z.total)) :=
    equalizerSubobject ((snd _ _ ≫ fst _ _) ≫ Z.stage) (fst _ _) ⊓
      equalizerSubobject ((snd _ _ ≫ fst _ _) ≫ φ.arrow) ((snd _ _ ≫ snd _ _) ≫ φ.arrow)
  let Q : Subobject (𝒩.N ⊗ (Z.total ⊗ Z.total)) :=
    equalizerSubobject (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
  have hP : ∀ {S : C} (n : S ⟶ 𝒩.N) (z w : S ⟶ Z.total), P.Factors (lift n (lift z w)) ↔
      z ≫ Z.stage = n ∧ z ≫ φ.arrow = w ≫ φ.arrow := by
    intro S n z w
    simp only [P, holds_inf, equalizerSubobject_factors_iff, Category.assoc, lift_snd_assoc,
      lift_fst_assoc, lift_fst]
  have hQ : ∀ {S : C} (n : S ⟶ 𝒩.N) (z w : S ⟶ Z.total), Q.Factors (lift n (lift z w)) ↔
      z = w := by
    intro S n z w
    simp only [Q, equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst, lift_snd]
  have hb : ∀ {S : C} {z w : S ⟶ Z.total}, z ≫ φ.arrow = w ≫ φ.arrow →
      z ≫ Z.base = w ≫ Z.base := fun k => by rw [← base_comp φ, k, base_comp]
  have hs : ∀ {S : C} {z w : S ⟶ Z.total}, z ≫ φ.arrow = w ≫ φ.arrow →
      z ≫ Z.stage = w ≫ Z.stage := fun k => by rw [← stage_comp φ, k, stage_comp]
  have hf : ∀ {S : C} {z w : S ⟶ Z.total}, z ≫ φ.arrow = w ≫ φ.arrow →
      z ≫ firstOf e = w ≫ firstOf e := fun k => by
    rw [← respects_firstOf h, k, respects_firstOf h]
  refine (hQ (z ≫ Z.stage) z w).mp (𝒩.induction_forall ρ P Q (fun S γ hγ => ?_)
    (fun S n ih γ hγ => ?_) _ _ ((hP _ z w).mpr ⟨rfl, hzw⟩))
  · obtain ⟨z, w, rfl⟩ := exists_eq_lift γ
    obtain ⟨h₁, h₂⟩ := (hP _ _ _).mp hγ
    refine (hQ _ _ _).mpr (restOf_ext e (hb h₂) ?_)
    rw [later_zero ρ (w := z ≫ restOf e) (by rw [Category.assoc, restOf_stage, h₁]),
      later_zero ρ (w := w ≫ restOf e) (by rw [Category.assoc, restOf_stage, ← hs h₂, h₁])]
    have k := hf h₂
    rw [firstOf, ← Category.assoc, ← Category.assoc] at k
    rw [k]
  · obtain ⟨z, w, rfl⟩ := exists_eq_lift γ
    obtain ⟨h₁, h₂⟩ := (hP _ _ _).mp hγ
    obtain ⟨y, hy, hys⟩ := later_succ ρ (w := z ≫ restOf e) (n := n)
      (by rw [Category.assoc, restOf_stage, h₁])
    obtain ⟨y', hy', -⟩ := later_succ ρ (w := w ≫ restOf e) (n := n)
      (by rw [Category.assoc, restOf_stage, ← hs h₂, h₁])
    have k : y ≫ φ.arrow = y' ≫ φ.arrow := (cancel_mono (laterSucc ρ _)).mp (by
      rw [← respects_succ h hy, ← respects_succ h hy', h₂])
    have k' := (hQ _ _ _).mp (ih (𝟙 S) (lift y y')
      ((hP _ _ _).mpr ⟨by rw [hys, Category.id_comp], k⟩))
    exact (hQ _ _ _).mpr (restOf_ext e (hb h₂) (by rw [hy, hy', k']))

/-- Surjectivity, by induction on the stage. -/
theorem respects_surjective
    (h : φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ)
    (b : T ⟶ (startAbove 𝒩 D).total) : ∃ z : T ⟶ Z.total, z ≫ φ.arrow = b := by
  have hm : Mono φ.arrow := ⟨fun z w k => respects_injective h k⟩
  let B := startAbove 𝒩 D
  let β := firstEntryIso 𝒩 D
  let P : Subobject (𝒩.N ⊗ B.total) := equalizerSubobject (snd _ _ ≫ B.stage) (fst _ _)
  let Q : Subobject (𝒩.N ⊗ B.total) := pull (snd _ _) (Subobject.mk φ.arrow)
  have hP : ∀ {S : C} (n : S ⟶ 𝒩.N) (b : S ⟶ B.total), P.Factors (lift n b) ↔
      b ≫ B.stage = n := fun n b => by
    rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst]
  have hQ : ∀ {S : C} (n : S ⟶ 𝒩.N) (b : S ⟶ B.total), Q.Factors (lift n b) ↔
      ∃ z : S ⟶ Z.total, z ≫ φ.arrow = b := fun n b => by
    rw [holds_pull, lift_snd, Subobject.mk_factors_iff]
    rfl
  -- an element with the right rest is a preimage
  have hz : ∀ {S : C} (b : S ⟶ B.total) (y : S ⟶ (later ρ Z).total),
      b ≫ restOf β = y ≫ (laterMap ρ φ).arrow → ∃ z : S ⟶ Z.total, z ≫ φ.arrow = b := by
    intro S b y hy
    have k := base_le_firstOf β b
    rw [firstOf, ← Category.assoc, hy, base_comp] at k
    obtain ⟨z, h₁, h₂⟩ := exists_of_rest e _ y k
    exact ⟨z, restOf_ext β (by rw [base_comp, h₁]) (by rw [respects_at h, h₂, hy])⟩
  refine (hQ (b ≫ B.stage) b).mp (𝒩.induction_forall ρ P Q (fun S b hb => ?_)
    (fun S n ih b hb => ?_) _ _ ((hP _ b).mpr rfl))
  · have hb := (hP _ _).mp hb
    have k := later_zero ρ (w := b ≫ restOf β) (by rw [Category.assoc, restOf_stage, hb])
    refine (hQ _ _).mpr (hz b (((b ≫ restOf β) ≫ (later ρ B).base) ≫ laterZero ρ Z) ?_)
    rw [Category.assoc _ (laterZero ρ Z), laterZero_map]
    exact k
  · have hb := (hP _ _).mp hb
    obtain ⟨b', hb', hs⟩ := later_succ ρ (w := b ≫ restOf β) (n := n)
      (by rw [Category.assoc, restOf_stage, hb])
    obtain ⟨y, rfl⟩ := (hQ _ _).mp (ih (𝟙 S) b' ((hP _ _).mpr (by rw [hs, Category.id_comp])))
    refine (hQ _ _).mpr (hz b (y ≫ laterSucc ρ Z) ?_)
    rw [Category.assoc y, laterSucc_map, ← Category.assoc]
    exact hb'

/-- **The first-entry decomposition determines the diagram.** For every `Z` over `ΔD` with an
isomorphism `Z ≅ Σ_{Δp} (Δq)* ▷ Z` there is exactly one isomorphism `Z ≅ B` which respects the
decompositions. -/
theorem firstEntry_unique (e : Z ≅ (firstEntryFunctor 𝒩 D).obj Z) : ∃! φ : Z ≅ startAbove 𝒩 D,
    φ.hom ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ.hom := by
  have h := unroll_respects e
  obtain ⟨g, hg⟩ := respects_surjective h (𝟙 _)
  refine ⟨isoOfArrow (unroll e) g ?_ hg, h, fun ψ hψ => Iso.ext (respects_unique hψ)⟩
  exact respects_injective h (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp])

/-- There is also only one morphism which respects the decompositions. -/
theorem firstEntry_hom_unique (e : Z ≅ (firstEntryFunctor 𝒩 D).obj Z) :
    ∃! φ : Z ⟶ startAbove 𝒩 D,
      φ ≫ (firstEntryIso 𝒩 D).hom = e.hom ≫ (firstEntryFunctor 𝒩 D).map φ :=
  ⟨unroll e, unroll_respects e, fun _ h => respects_unique h⟩

end Fixed

end InverseDiagram

end EffectiveDomainTheory
