import EffectiveDomainTheory.PartialFunctions.Guarded.ComparisonExample
import EffectiveDomainTheory.PartialFunctions.Guarded.Histories
import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixEnumeration

/-!
# The internal ideal unit on `Hist Σ` cannot split (§36)

Let `P` be a poset with a least element.

* **`▷ΔP` is an order retract of `Hist P`** (`InverseDiagram.insertLater_projectLater`). The
  insertion (`InverseDiagram.insertLater`) puts bottom at stage zero and sends `q` to
  `(⊥, q, …, q)` at positive stages. The projection (`InverseDiagram.projectLater`) is the entry `1`
  at positive stages and the terminal map at stage zero. Both commute with truncation.
* **A splitting of the internal unit on `Hist P` gives one on `▷ΔP`**
  (`InverseDiagram.exists_retraction_later`), by naturality of the unit.
* **A splitting of the internal unit on `Hist Σ` gives a map `Ω → Σ` fixing both endpoints**
  (`InverseDiagram.exists_fixing_endpoints_histories`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice EffectiveTopos.Partiality NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X Γ : C} {𝒩 : NumeralObject C}

namespace NumeralObject

open InverseDiagram

variable [HasFiniteCoproducts C] [∀ S : C, MonoidalClosed (Over S)]
variable {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier}
variable (hb : ∀ ⦃T : C⦄ (y : T ⟶ K.carrier), K.relates (toUnit T ≫ b) y)

omit [HasFiniteCoproducts C] [∀ S : C, MonoidalClosed (Over S)] in
variable (ρ 𝒩) in
theorem min_oneAt (j : T ⟶ 𝒩.N) : lift (oneAt 𝒩 T) (j ≫ 𝒩.succ) ≫ 𝒩.min ρ = oneAt 𝒩 T :=
  𝒩.min_of_le ρ ((𝒩.succ_le_succ_iff _ _).mpr (𝒩.zero_le _))

/-- The truncation of `(⊥, q, …, q)` to a positive stage has the same form. -/
theorem takes_fromAt_one {k n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift k n)) (q : T ⟶ K.carrier) :
    Takes (fromAt hb (n ≫ 𝒩.succ) (oneAt 𝒩 T) q) (k ≫ 𝒩.succ)
      (fromAt hb (k ≫ 𝒩.succ) (oneAt 𝒩 T) q) where
  le := by
    rw [fromAt_len]
    exact (𝒩.succ_le_succ_iff _ _).mpr h
  len := fromAt_len hb _ _ _
  entry S e i hi := by
    refine 𝒩.hom_ext_on ρ i (fun U d hd => ?_) (fun U d j hd => ?_)
    · have l : ∀ j : T ⟶ 𝒩.N, 𝒩.lt.Factors
          (lift (d ≫ i) ((d ≫ e) ≫ lift (oneAt 𝒩 T) (j ≫ 𝒩.succ) ≫ 𝒩.min ρ)) := fun j => by
        rw [min_oneAt, comp_oneAt, hd]
        exact 𝒩.lt_succ_self _
      rw [comp_entry, comp_entry, ← Category.assoc, ← Category.assoc,
        entry_fromAt_of_lt hb _ _ _ _ _ (l k), entry_fromAt_of_lt hb _ _ _ _ _ (l n)]
    · have l : ∀ j : T ⟶ 𝒩.N, 𝒩.le.Factors
          (lift ((d ≫ e) ≫ lift (oneAt 𝒩 T) (j ≫ 𝒩.succ) ≫ 𝒩.min ρ) (d ≫ i)) := fun j' => by
        rw [min_oneAt, comp_oneAt, hd]
        exact (𝒩.succ_le_succ_iff _ _).mpr (𝒩.zero_le _)
      rw [comp_entry, comp_entry, ← Category.assoc, ← Category.assoc,
        entry_fromAt_of_le hb _ _ _ _ _ (l k), entry_fromAt_of_le hb _ _ _ _ _ (l n)]

end NumeralObject

namespace InverseDiagram

variable [HasFiniteCoproducts C] [∀ S : C, MonoidalClosed (Over S)]
variable {P : OmegaCat ρ} (hP : P.IsSeparated) {b : 𝟙_ C ⟶ P.carrier}
variable (hb : ∀ ⦃T : C⦄ (y : T ⟶ P.carrier), P.relates (toUnit T ≫ b) y)

/-! ## The projection -/

section Project

variable (X 𝒩 P) in
/-- `(n, x, w₁)` for a prefix `w` of length `n`. -/
def firstEntryArrow : (historyDiagram X 𝒩 P).total ⟶ (const X 𝒩 P.carrier).total :=
  constElement (historyDiagram X 𝒩 P).stage (historyDiagram X 𝒩 P).base
    (entry (prefixOf (𝟙 _)) (oneAt 𝒩 _))

theorem comp_firstEntryArrow (a : T ⟶ (historyDiagram X 𝒩 P).total) :
    a ≫ firstEntryArrow X 𝒩 P = constElement (a ≫ (historyDiagram X 𝒩 P).stage)
      (a ≫ (historyDiagram X 𝒩 P).base) (entry (prefixOf a) (oneAt 𝒩 T)) := by
  rw [firstEntryArrow, comp_constElement, comp_entry, comp_prefixOf, Category.comp_id, comp_oneAt]

variable (X 𝒩 P) in
/-- **The projection `Hist P → ▷ΔP`**: the entry `1` at positive stages, and the terminal map at
stage zero. -/
def projectLaterHom : historyDiagram X 𝒩 P ⟶ shiftConst ρ X 𝒩 P.carrier where
  arrow := firstEntryArrow X 𝒩 P ≫ (next ρ (const X 𝒩 P.carrier)).arrow
  stage := by
    rw [Category.assoc, Hom.stage]
    exact constElement_stage _ _ _
  base := by
    rw [Category.assoc, Hom.base]
    exact constElement_base _ _ _
  natural T a a' m h := by
    have hs : ∀ {T : C} (c : T ⟶ (historyDiagram X 𝒩 P).total),
        (c ≫ firstEntryArrow X 𝒩 P ≫ (next ρ (const X 𝒩 P.carrier)).arrow) ≫
          (shiftConst ρ X 𝒩 P.carrier).stage = c ≫ (historyDiagram X 𝒩 P).stage := fun c => by
      rw [Category.assoc, Category.assoc, Hom.stage]
      exact congrArg (c ≫ ·) (constElement_stage _ _ _)
    have hb' : ∀ {T : C} (c : T ⟶ (historyDiagram X 𝒩 P).total),
        (c ≫ firstEntryArrow X 𝒩 P ≫ (next ρ (const X 𝒩 P.carrier)).arrow) ≫
          (shiftConst ρ X 𝒩 P.carrier).base = c ≫ (historyDiagram X 𝒩 P).base := fun c => by
      rw [Category.assoc, Category.assoc, Hom.base]
      exact congrArg (c ≫ ·) (constElement_base _ _ _)
    obtain ⟨c, hc⟩ := exists_res (A := shiftConst ρ X 𝒩 P.carrier) (m := m)
      (a := a ≫ firstEntryArrow X 𝒩 P ≫ (next ρ (const X 𝒩 P.carrier)).arrow)
      (by rw [hs]; exact h.le)
    have e : a' ≫ firstEntryArrow X 𝒩 P ≫ (next ρ (const X 𝒩 P.carrier)).arrow = c := by
      refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k he => ?_)
      · have l₁ := later_zero ρ (w := e ≫ c) (by rw [Category.assoc, hc.stage, he])
        have l₂ := later_zero ρ (A := const X 𝒩 P.carrier)
          (w := e ≫ a' ≫ firstEntryArrow X 𝒩 P ≫ (next ρ (const X 𝒩 P.carrier)).arrow)
          ((Category.assoc _ _ _).trans (by rw [hs, h.stage, he]))
        refine l₂.trans (Eq.trans (congrArg (· ≫ laterZero ρ _) ?_) l₁.symm)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (e ≫ ·) ((hb' a').trans (h.base.trans ((hb' a).symm.trans hc.base.symm)))
      · have hr := (history_res _ _ _).mp (h.comp e)
        have k₁ : (const X 𝒩 P.carrier).Res ((e ≫ a) ≫ firstEntryArrow X 𝒩 P) (e ≫ m)
            ((e ≫ a') ≫ firstEntryArrow X 𝒩 P) := by
          rw [const_res, comp_firstEntryArrow, comp_firstEntryArrow, constElement_stage,
            constElement_base, constElement_val]
          refine ⟨(h.comp e).le, ?_⟩
          have hone : 𝒩.le.Factors (lift (oneAt 𝒩 S) (𝟙 S ≫ e ≫ m)) := by
            rw [Category.id_comp, he]
            exact (𝒩.succ_le_succ_iff _ _).mpr (𝒩.zero_le _)
          have l := hr.1.entry (𝟙 S) (oneAt 𝒩 S) hone
          rw [Category.id_comp, Category.id_comp] at l
          rw [l, (h.comp e).stage, (h.comp e).base]
        have k₂ := (next ρ (const X 𝒩 P.carrier)).natural k₁
        have k₃ := hc.comp e
        have k₄ := k₂.unique (by simpa only [Category.assoc] using k₃)
        simpa only [Category.assoc] using k₄
    rw [e]
    exact hc

theorem comp_projectLaterHom (a : T ⟶ (historyDiagram X 𝒩 P).total) :
    a ≫ (projectLaterHom X 𝒩 P).arrow =
      constElement (a ≫ (historyDiagram X 𝒩 P).stage) (a ≫ (historyDiagram X 𝒩 P).base)
        (entry (prefixOf a) (oneAt 𝒩 T)) ≫ (next ρ (const X 𝒩 P.carrier)).arrow := by
  rw [← comp_firstEntryArrow, Category.assoc]
  rfl

variable (X 𝒩 P) in
/-- The projection is monotone. -/
def projectLater : histories X 𝒩 P ⟶ laterConst X 𝒩 P :=
  OmegaFunctor.ofArrow (projectLaterHom X 𝒩 P) fun {D} f g h => by
    have k := (below_histories _ _).mp ((below_iff f g).mp h)
    refine (below_iff _ _).mpr (below_laterConst.mpr (related_valueRel.mpr ⟨?_, ?_, ?_⟩))
    · exact (f ≫ projectLaterHom X 𝒩 P).stage.trans (g ≫ projectLaterHom X 𝒩 P).stage.symm
    · exact (f ≫ projectLaterHom X 𝒩 P).base.trans (g ≫ projectLaterHom X 𝒩 P).base.symm
    · intro S e d₁ d₂ h₁ h₂
      rw [comp_arrow, comp_projectLaterHom, ← Category.assoc] at h₁ h₂
      rw [hasVal_next h₁, hasVal_next h₂, Category.assoc, Category.assoc, constElement_val,
        constElement_val, comp_entry, comp_entry]
      exact k.2.2 e _

end Project

/-! ## The insertion -/

section Insert

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- An element of `▷ΔP` at a positive stage. -/
theorem exists_succElement {w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total} {k : T ⟶ 𝒩.N}
    (h : w ≫ (shiftConst ρ X 𝒩 P.carrier).stage = k ≫ 𝒩.succ) :
    ∃ q, w = succElement ρ k (w ≫ (shiftConst ρ X 𝒩 P.carrier).base) q := by
  obtain ⟨q, hq⟩ := exists_hasVal h
  exact ⟨q, hq.eq_succElement h⟩

include hP

variable (X 𝒩) in
/-- `(⊥, q, …, q)` at positive stages and `⊥` at stage zero. -/
def insertLaterArrow : (shiftConst ρ X 𝒩 P.carrier).total ⟶ (historyDiagram X 𝒩 P).total :=
  (coprod.desc (atPrefix (fromAt hb (𝒩.zeroAt X) (𝒩.zeroAt X) (toUnit X ≫ b)) (𝟙 X))
    (atPrefix (fromAt hb ((const X 𝒩 P.carrier).stage ≫ 𝒩.succ) (oneAt 𝒩 _)
      (constVal X 𝒩 P.carrier)) (const X 𝒩 P.carrier).base) :
    X ⨿ (const X 𝒩 P.carrier).total ⟶ (historyDiagram X 𝒩 P).total)

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem laterZero_insert (x : T ⟶ X) : (x ≫ laterZero ρ (const X 𝒩 P.carrier)) ≫
    insertLaterArrow X 𝒩 hb = atPrefix (fromAt hb (𝒩.zeroAt T) (𝒩.zeroAt T) (toUnit T ≫ b)) x := by
  rw [Category.assoc, laterZero, insertLaterArrow]
  refine (congrArg (x ≫ ·) (coprod.inl_desc _ _)).trans ?_
  rw [comp_atPrefix, comp_fromAt hb hP, comp_zeroAt, Category.comp_id, comp_toUnit_assoc]

theorem succElement_insert (k : T ⟶ 𝒩.N) (x : T ⟶ X) (q : T ⟶ P.carrier) :
    succElement ρ k x q ≫ insertLaterArrow X 𝒩 hb =
      atPrefix (fromAt hb (k ≫ 𝒩.succ) (oneAt 𝒩 T) q) x := by
  rw [succElement, Category.assoc, laterSucc, insertLaterArrow]
  refine (congrArg (constElement k x q ≫ ·) (coprod.inr_desc _ _)).trans ?_
  rw [comp_atPrefix, comp_fromAt hb hP, comp_oneAt, ← Category.assoc, constElement_stage,
    constElement_val, constElement_base]

variable (X 𝒩) in
theorem insertLater_stage : insertLaterArrow X 𝒩 hb ≫ (historyDiagram X 𝒩 P).stage =
    (shiftConst ρ X 𝒩 P.carrier).stage := by
  have key : ∀ {T : C} (w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total),
      w ≫ insertLaterArrow X 𝒩 hb ≫ (historyDiagram X 𝒩 P).stage =
        w ≫ (shiftConst ρ X 𝒩 P.carrier).stage := fun {T} w => by
    refine 𝒩.hom_ext_on ρ (w ≫ (shiftConst ρ X 𝒩 P.carrier).stage) (fun S e he => ?_)
      (fun S e k he => ?_)
    · have l := later_zero ρ (w := e ≫ w) ((Category.assoc _ _ _).trans he)
      rw [he, ← Category.assoc, ← Category.assoc, l, laterZero_insert hP hb, atPrefix_stage,
        fromAt_len]
    · obtain ⟨q, hq⟩ := exists_succElement (w := e ≫ w) ((Category.assoc _ _ _).trans he)
      rw [he, ← Category.assoc, ← Category.assoc, hq, succElement_insert hP hb, atPrefix_stage,
        fromAt_len]
  simpa only [Category.id_comp] using key (𝟙 _)

variable (X 𝒩) in
theorem insertLater_base : insertLaterArrow X 𝒩 hb ≫ (historyDiagram X 𝒩 P).base =
    (shiftConst ρ X 𝒩 P.carrier).base := by
  have key : ∀ {T : C} (w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total),
      w ≫ insertLaterArrow X 𝒩 hb ≫ (historyDiagram X 𝒩 P).base =
        w ≫ (shiftConst ρ X 𝒩 P.carrier).base := fun {T} w => by
    refine 𝒩.hom_ext_on ρ (w ≫ (shiftConst ρ X 𝒩 P.carrier).stage) (fun S e he => ?_)
      (fun S e k he => ?_)
    · have l := later_zero ρ (w := e ≫ w) ((Category.assoc _ _ _).trans he)
      rw [← Category.assoc, ← Category.assoc, l, laterZero_insert hP hb, atPrefix_base,
        ← Category.assoc, l]
    · obtain ⟨q, hq⟩ := exists_succElement (w := e ≫ w) ((Category.assoc _ _ _).trans he)
      rw [← Category.assoc, ← Category.assoc, hq, succElement_insert hP hb, atPrefix_base,
        ← Category.assoc, hq, succElement_base]
  simpa only [Category.id_comp] using key (𝟙 _)

/-- The entry `0` of an inserted prefix is bottom. -/
theorem entry_zero_insert (w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total) :
    entry (prefixOf (w ≫ insertLaterArrow X 𝒩 hb)) (𝒩.zeroAt T) = toUnit T ≫ b := by
  refine 𝒩.hom_ext_on ρ (w ≫ (shiftConst ρ X 𝒩 P.carrier).stage) (fun S e he => ?_)
    (fun S e k he => ?_)
  · have l := later_zero ρ (w := e ≫ w) ((Category.assoc _ _ _).trans he)
    rw [comp_entry, comp_prefixOf, ← Category.assoc, l, laterZero_insert hP hb, prefixOf_atPrefix,
      comp_zeroAt, entry_fromAt, comp_toUnit_assoc]
  · obtain ⟨q, hq⟩ := exists_succElement (w := e ≫ w) ((Category.assoc _ _ _).trans he)
    rw [comp_entry, comp_prefixOf, ← Category.assoc, hq, succElement_insert hP hb,
      prefixOf_atPrefix, comp_zeroAt, comp_toUnit_assoc]
    have k := entry_fromAt_of_lt hb (k ≫ 𝒩.succ) (oneAt 𝒩 S) q (𝟙 S) (𝒩.zeroAt S) (by
      rw [Category.id_comp, min_oneAt]
      exact 𝒩.lt_succ_self _)
    rwa [Category.id_comp] at k

variable (X 𝒩) in
/-- **The insertion `▷ΔP → Hist P`**: `⊥` at stage zero, and `(⊥, q, …, q)` at positive stages. -/
def insertLaterHom : shiftConst ρ X 𝒩 P.carrier ⟶ historyDiagram X 𝒩 P where
  arrow := insertLaterArrow X 𝒩 hb
  stage := insertLater_stage X 𝒩 hP hb
  base := insertLater_base X 𝒩 hP hb
  natural T a a' m h := by
    have hs : ∀ {T : C} (w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total),
        (w ≫ insertLaterArrow X 𝒩 hb) ≫ (historyDiagram X 𝒩 P).stage =
          w ≫ (shiftConst ρ X 𝒩 P.carrier).stage := fun w =>
      (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (insertLater_stage X 𝒩 hP hb))
    have hbs : ∀ {T : C} (w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total),
        (w ≫ insertLaterArrow X 𝒩 hb) ≫ (historyDiagram X 𝒩 P).base =
          w ≫ (shiftConst ρ X 𝒩 P.carrier).base := fun w =>
      (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (insertLater_base X 𝒩 hP hb))
    obtain ⟨c, hc⟩ := exists_res (A := historyDiagram X 𝒩 P) (m := m)
      (a := a ≫ insertLaterArrow X 𝒩 hb) (by rw [hs]; exact h.le)
    have e : a' ≫ insertLaterArrow X 𝒩 hb = c := by
      refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k he => ?_)
      · have l := later_zero ρ (w := e ≫ a') ((Category.assoc _ _ _).trans (by rw [h.stage, he]))
        rw [← Category.assoc, l, laterZero_insert hP hb, ← atPrefix_eta (e ≫ c)]
        have hc' := (history_res _ _ _).mp (hc.comp e)
        congr 1
        · refine prefix_ext ?_ fun U d i hi => ?_
          · rw [fromAt_len, hc'.1.len, he]
          · rw [fromAt_len, comp_zeroAt] at hi
            obtain rfl := 𝒩.eq_zero_of_le_zero ρ hi
            have k₁ := hc'.1.entry d (𝒩.zeroAt U) (𝒩.zero_le _)
            have k₂ := entry_zero_insert (X := X) hP hb ((d ≫ e) ≫ a)
            rw [comp_fromAt hb hP, comp_zeroAt, entry_fromAt, k₁, comp_prefixOf,
              comp_toUnit_assoc, ← k₂]
            simp only [Category.assoc]
        · rw [hc'.2, Category.assoc, Category.assoc, Category.assoc]
          exact congrArg (e ≫ ·) (h.base.trans ((hbs a).symm.trans (Category.assoc _ _ _)))
      · have hle := (h.comp e).le
        rw [he] at hle
        obtain ⟨k', hk', hkk⟩ := 𝒩.exists_pred_of_succ_le hle
        obtain ⟨q, hq⟩ := exists_succElement hk'
        have hr := h.comp e
        rw [hq, he, succElement] at hr
        obtain ⟨b', hb₁, hb₂⟩ := later_res_succ ρ hr
        have hb₃ := ((const_res _ _ _).mp hb₁).2
        rw [constElement_base, constElement_val] at hb₃
        have hr' := hc.comp e
        rw [← Category.assoc, hq, succElement_insert hP hb, he] at hr'
        have k₁ : (e ≫ a') ≫ insertLaterArrow X 𝒩 hb = _ :=
          (congrArg (· ≫ insertLaterArrow X 𝒩 hb)
            (hb₂.trans (congrArg (· ≫ laterSucc ρ _) hb₃))).trans
            (succElement_insert hP hb k _ q)
        rw [← Category.assoc, k₁]
        exact (res_atPrefix (takes_fromAt_one hb hkk q) _).unique hr'
    rw [e]
    exact hc

/-- The insertion preserves the order of entries. -/
theorem entry_insert_mono {a a' : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total}
    (h : Related (valueRel ρ X 𝒩 P.matrix) a a') (i : T ⟶ 𝒩.N) :
    P.relates (entry (prefixOf (a ≫ insertLaterArrow X 𝒩 hb)) i)
      (entry (prefixOf (a' ≫ insertLaterArrow X 𝒩 hb)) i) := by
  refine 𝒩.cases_on ρ (R := P.matrix) (a ≫ (shiftConst ρ X 𝒩 P.carrier).stage)
    (fun S e he => ?_) (fun S e k he => ?_)
  · have l := later_zero ρ (w := e ≫ a) ((Category.assoc _ _ _).trans he)
    have l' := later_zero ρ (w := e ≫ a') ((Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) h.stage.symm).trans he))
    have hbase : (e ≫ a) ≫ (later ρ (const X 𝒩 P.carrier)).base =
        (e ≫ a') ≫ (later ρ (const X 𝒩 P.carrier)).base := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (e ≫ ·) h.base
    have ea : e ≫ a = e ≫ a' := l.trans ((congrArg (· ≫ laterZero ρ _) hbase).trans l'.symm)
    rw [comp_lift, comp_entry, comp_entry, comp_prefixOf, comp_prefixOf, ← Category.assoc,
      ← Category.assoc, ea]
    exact P.refl _
  · have he₁ : (e ≫ a) ≫ (shiftConst ρ X 𝒩 P.carrier).stage = k ≫ 𝒩.succ :=
      (Category.assoc _ _ _).trans he
    have he₂ : (e ≫ a') ≫ (shiftConst ρ X 𝒩 P.carrier).stage = k ≫ 𝒩.succ :=
      (h.comp e).stage.symm.trans he₁
    obtain ⟨q, hq⟩ := exists_hasVal he₁
    obtain ⟨q', hq'⟩ := exists_hasVal he₂
    have hr : P.relates q q' :=
      (related_valueRel_succ hq hq' (h.comp e).stage (h.comp e).base).mp (h.comp e)
    rw [comp_lift, comp_entry, comp_entry, comp_prefixOf, comp_prefixOf, ← Category.assoc,
      ← Category.assoc, hq.eq_succElement he₁, hq'.eq_succElement he₂,
      succElement_insert hP hb, succElement_insert hP hb, prefixOf_atPrefix, prefixOf_atPrefix]
    have k₁ := ((𝒩.prefixOrder_relates P _ _).mp
      (fromAt_mono hb (k ≫ 𝒩.succ) (oneAt 𝒩 S) hr)).2 (𝟙 S) (e ≫ i)
    rwa [Category.id_comp, Category.id_comp] at k₁

variable (X 𝒩) in
/-- The insertion is monotone. -/
def insertLater : laterConst X 𝒩 P ⟶ histories X 𝒩 P :=
  OmegaFunctor.ofArrow (insertLaterHom X 𝒩 hP hb) fun D f g h => by
    have k := below_laterConst.mp ((below_iff f g).mp h)
    refine (below_iff _ _).mpr ((below_histories _ _).mpr ⟨?_, ?_, fun S e i => ?_⟩)
    · exact (f ≫ insertLaterHom X 𝒩 hP hb).stage.trans (g ≫ insertLaterHom X 𝒩 hP hb).stage.symm
    · exact (f ≫ insertLaterHom X 𝒩 hP hb).base.trans (g ≫ insertLaterHom X 𝒩 hP hb).base.symm
    · have k' := entry_insert_mono hP hb (k.comp e) i
      have e₁ : ∀ f : D ⟶ (laterConst X 𝒩 P).carrier,
          prefixOf ((e ≫ f.arrow) ≫ insertLaterArrow X 𝒩 hb) =
            e ≫ prefixOf (f ≫ insertLaterHom X 𝒩 hP hb).arrow := fun f =>
        (congrArg prefixOf (Category.assoc _ _ _)).trans (comp_prefixOf _ e).symm
      rwa [e₁, e₁] at k'

/-- `r i = 1` on elements of `▷ΔP`. -/
theorem insert_project (w : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total) :
    (w ≫ insertLaterArrow X 𝒩 hb) ≫ (projectLaterHom X 𝒩 P).arrow = w := by
  refine 𝒩.hom_ext_on ρ (w ≫ (shiftConst ρ X 𝒩 P.carrier).stage) (fun S e he => ?_)
    (fun S e k he => ?_)
  · have l := later_zero ρ (w := e ≫ w) ((Category.assoc _ _ _).trans he)
    rw [← Category.assoc, ← Category.assoc, l, laterZero_insert hP hb, comp_projectLaterHom,
      atPrefix_stage, atPrefix_base, fromAt_len, next_zero ρ (constElement_stage _ _ _),
      constElement_base]
  · obtain ⟨q, hq⟩ := exists_succElement (w := e ≫ w) ((Category.assoc _ _ _).trans he)
    rw [← Category.assoc, ← Category.assoc, hq, succElement_insert hP hb, comp_projectLaterHom,
      atPrefix_stage, atPrefix_base, fromAt_len, prefixOf_atPrefix, entry_fromAt,
      constElement_next]

variable (X 𝒩) in
/-- **`▷ΔP` is an order retract of `Hist P`**, for a poset `P` with a least element. -/
theorem insertLater_projectLater : insertLater X 𝒩 hP hb ≫ projectLater X 𝒩 P = 𝟙 _ := by
  apply OmegaFunctor.ext
  apply hom_ext
  have k := insert_project (X := X) (𝒩 := 𝒩) hP hb (𝟙 _)
  rwa [Category.id_comp] at k

end Insert

/-! ## The internal unit -/

section Unit

variable [MonoidalClosed (InverseDiagram 𝒩 X)]

include hP hb in
/-- **A splitting of the internal unit on `Hist P` gives one on `▷ΔP`**: naturality of the unit on
the insertion `i` gives the retraction `r a J^int(i)`. -/
theorem exists_retraction_later (σ : Subobject Ω)
    (a : (internalSubmonad X 𝒩 ρ σ).obj (histories X 𝒩 P) ⟶ histories X 𝒩 P)
    (ha : (internalSubmonad X 𝒩 ρ σ).unit (histories X 𝒩 P) ≫ a = 𝟙 _) :
    (internalSubmonad X 𝒩 ρ σ).unit (laterConst X 𝒩 P) ≫
      (internalSubmonad X 𝒩 ρ σ).map (insertLater X 𝒩 hP hb) ≫ a ≫ projectLater X 𝒩 P = 𝟙 _ := by
  have h := (internalSubmonad X 𝒩 ρ σ).monad.η.naturality (insertLater X 𝒩 hP hb)
  change insertLater X 𝒩 hP hb ≫ (internalSubmonad X 𝒩 ρ σ).unit (histories X 𝒩 P) =
    (internalSubmonad X 𝒩 ρ σ).unit (laterConst X 𝒩 P) ≫
      (internalSubmonad X 𝒩 ρ σ).map (insertLater X 𝒩 hP hb) at h
  rw [← Category.assoc, ← h, Category.assoc, ← Category.assoc _ a, ha, Category.id_comp,
    insertLater_projectLater]

variable {σ : Subobject Ω} (hbot : σ.Factors (Truth.bot ρ)) (htop : σ.Factors (Truth.top ρ))

include hbot htop in
/-- **A splitting of the internal unit on `Hist Σ` gives a map `Ω → Σ` fixing both endpoints.** -/
theorem exists_fixing_endpoints_histories (x : 𝟙_ C ⟶ X)
    (a : (internalSubmonad X 𝒩 ρ σ).obj (histories X 𝒩 (SemidecidableUpper.sigma ρ σ)) ⟶
      histories X 𝒩 (SemidecidableUpper.sigma ρ σ))
    (ha : (internalSubmonad X 𝒩 ρ σ).unit (histories X 𝒩 (SemidecidableUpper.sigma ρ σ)) ≫ a =
      𝟙 _) : ∃ g : Ω ⟶ (σ : C), Truth.bot ρ ≫ g ≫ σ.arrow = Truth.bot ρ ∧
        Truth.top ρ ≫ g ≫ σ.arrow = Truth.top ρ :=
  exists_fixing_endpoints hbot htop x _ (exists_retraction_later
    (OmegaCat.induced_separated (Truth.separated ρ) σ.arrow)
    (Endpoint.sigmaBot_isBottom hbot) σ a ha)

end Unit

end InverseDiagram

end EffectiveDomainTheory
