import EffectiveDomainTheory.PartialFunctions.Guarded.CompatibleFamilies
import EffectiveDomainTheory.PartialFunctions.Guarded.Prefixes
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedOrders

/-!
# Increasing histories (Definition 36.7)

For an internal poset `D` the diagram `Hist D` has the stages `C_n D = Mon(T_n, D)`, ordered
componentwise, with truncation for restriction.

* **The diagram** (`InverseDiagram.historyDiagram`) and its order (`InverseDiagram.histories`,
  `InverseDiagram.below_histories`), over any parameter object `X`. For `X = 1` it is the object of
  the topos of trees in the text. In general it is `Hist D` in the slice over `ΔX`, so a morphism
  `Hist D → Hist E` over `X` is a family of causal maps with parameters in `X`.
* **Causal maps** are the morphisms of the underlying diagrams (`InverseDiagram.Causal`). A causal
  map is determined by its last outputs `A(x)_n` (`InverseDiagram.causal_ext`), and any last outputs
  which increase under truncation occur (`InverseDiagram.exists_causal`).
* **Complete histories** (`InverseDiagram.exists_history`): the compatible families of prefixes are
  the increasing sequences, recovered from the last entries by truncation.
* **`Hist F`** for a monotone `F` acts on the entries (`InverseDiagram.historyMap`).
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
variable {S T X : C} {𝒩 : NumeralObject C} {D E K : OmegaCat ρ}

/-! ## More on truncation -/

namespace NumeralObject

/-- The code of a truncation: `(x_{≤ m})_i = x_{min(i, m)}`. -/
theorem Takes.entry_eq {w w' : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (h : Takes w m w') (i : T ⟶ 𝒩.N) :
    NumeralObject.entry w' i = NumeralObject.entry w (lift i m ≫ 𝒩.min ρ) := by
  have k := h.entry (𝟙 T) (lift i m ≫ 𝒩.min ρ) (by
    rw [Category.id_comp]
    exact 𝒩.min_le_right ρ i m)
  rw [Category.id_comp, Category.id_comp] at k
  rw [← k, ← entry_min w' i, h.len]

theorem Takes.of_cover {w w' : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (e : S ⟶ T) [IsRegularEpi e]
    (h : Takes (e ≫ w) (e ≫ m) (e ≫ w')) : Takes w m w' := by
  have hle : 𝒩.le.Factors (lift m (w ≫ 𝒩.len D)) := holds_of_cover e (by
    rw [comp_lift, ← Category.assoc]
    exact h.le)
  obtain ⟨w₁, h₁⟩ := exists_takes w m hle
  rwa [(cancel_epi e).mp ((h₁.comp e).unique h)] at h₁

/-- A smaller truncation is one of a larger one. -/
theorem Takes.through {w w₁ w₂ : T ⟶ 𝒩.Prefix D} {m k : T ⟶ 𝒩.N} (h₁ : Takes w m w₁)
    (hk : 𝒩.le.Factors (lift k m)) (h₂ : Takes w k w₂) : Takes w₁ k w₂ := by
  obtain ⟨w₃, h₃⟩ := exists_takes w₁ k (by rwa [h₁.len])
  rwa [(h₁.trans h₃).unique h₂] at h₃

variable (𝒩 D) in
/-- `(i, x) ↦ x_{≤ min(i, n)}` for a prefix `x` of length `n`. -/
def cutPrefix : 𝒩.N ⊗ 𝒩.Prefix D ⟶ 𝒩.Prefix D :=
  (exists_takes (snd 𝒩.N (𝒩.Prefix D)) (lift (fst _ _) (snd _ _ ≫ 𝒩.len D) ≫ 𝒩.min ρ)
    (𝒩.min_le_right ρ _ _)).choose

theorem takes_cutPrefix (w : T ⟶ 𝒩.Prefix D) (i : T ⟶ 𝒩.N) :
    Takes w (lift i (w ≫ 𝒩.len D) ≫ 𝒩.min ρ) (lift i w ≫ 𝒩.cutPrefix D) := by
  have k := (exists_takes (snd 𝒩.N (𝒩.Prefix D))
    (lift (fst _ _) (snd _ _ ≫ 𝒩.len D) ≫ 𝒩.min ρ) (𝒩.min_le_right ρ _ _)).choose_spec.comp
      (lift i w)
  rwa [lift_snd, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc] at k

theorem takes_cutPrefix_of_le (w : T ⟶ 𝒩.Prefix D) {i : T ⟶ 𝒩.N}
    (h : 𝒩.le.Factors (lift i (w ≫ 𝒩.len D))) : Takes w i (lift i w ≫ 𝒩.cutPrefix D) := by
  have k := takes_cutPrefix w i
  rwa [𝒩.min_of_le ρ h] at k

variable (𝒩) in
/-- The constant prefix. -/
theorem exists_constPrefix (n : T ⟶ 𝒩.N) (d : T ⟶ D.carrier) :
    ∃ w : T ⟶ 𝒩.Prefix D, w ≫ 𝒩.len D = n ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), entry (e ≫ w) i = e ≫ d := by
  obtain ⟨w, hl, he⟩ := exists_prefix n (snd 𝒩.N T ≫ d) fun S e i j _ _ => by
    rw [lift_snd_assoc, lift_snd_assoc]
    exact D.refl _
  refine ⟨w, hl, fun S e i => ?_⟩
  have k := he e (lift i (e ≫ n) ≫ 𝒩.min ρ) (𝒩.min_le_right ρ _ _)
  rw [lift_snd_assoc] at k
  rw [← k, ← entry_min (e ≫ w) i, Category.assoc, hl]

end NumeralObject

namespace InverseDiagram

/-! ## The diagram of prefixes -/

variable (X 𝒩 D) in
/-- Truncation, with the parameter fixed. -/
def HistRes ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix D ⊗ X) (m : T ⟶ 𝒩.N) (w' : T ⟶ 𝒩.Prefix D ⊗ X) : Prop :=
  Takes (w ≫ fst _ _) m (w' ≫ fst _ _) ∧ w' ≫ snd _ _ = w ≫ snd _ _

variable (X 𝒩 D) in
theorem isRestriction_history :
    IsRestriction (𝒩.Prefix D ⊗ X) (fst _ _ ≫ 𝒩.len D) (snd _ _) (HistRes X 𝒩 D) where
  comp S T e a b m h := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc]
      exact h.1.comp e
    · rw [Category.assoc, Category.assoc, h.2]
  ex T a m h := by
    obtain ⟨w, hw⟩ := exists_takes (a ≫ fst _ _) m (by rwa [Category.assoc])
    exact ⟨lift w (a ≫ snd _ _), by rwa [lift_fst], lift_snd _ _⟩
  unique T a b c m h h' :=
    CartesianMonoidalCategory.hom_ext _ _ (h.1.unique h'.1) (h.2.trans h'.2.symm)
  le T a b m h := by
    rw [← Category.assoc]
    exact h.1.le
  stage T a b m h := by
    rw [← Category.assoc]
    exact h.1.len
  base T a b m h := h.2
  refl T a := by
    refine ⟨?_, rfl⟩
    rw [← Category.assoc]
    exact takes_self _
  trans T a b c m k h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable (X 𝒩 D) in
/-- **The diagram `Hist D`**: the stage `n` is `C_n D = Mon(T_n, D)`, with truncation for
restriction. -/
def historyDiagram : InverseDiagram 𝒩 X := ofRelation (isRestriction_history X 𝒩 D)

/-- The element of `Hist D` given by a prefix, over a parameter. -/
def atPrefix (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) : T ⟶ (historyDiagram X 𝒩 D).total :=
  (lift w x : T ⟶ 𝒩.Prefix D ⊗ X)

/-- The prefix of an element of `Hist D`. -/
def prefixOf (a : T ⟶ (historyDiagram X 𝒩 D).total) : T ⟶ 𝒩.Prefix D :=
  (a : T ⟶ 𝒩.Prefix D ⊗ X) ≫ fst _ _

section Elements

variable (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) (a : T ⟶ (historyDiagram X 𝒩 D).total)

@[simp] theorem prefixOf_atPrefix : prefixOf (atPrefix w x) = w := lift_fst _ _

@[simp] theorem atPrefix_base : atPrefix w x ≫ (historyDiagram X 𝒩 D).base = x := lift_snd _ _

@[simp] theorem atPrefix_stage : atPrefix w x ≫ (historyDiagram X 𝒩 D).stage = w ≫ 𝒩.len D := by
  change lift w x ≫ fst _ _ ≫ 𝒩.len D = _
  rw [lift_fst_assoc]

theorem prefixOf_len : prefixOf a ≫ 𝒩.len D = a ≫ (historyDiagram X 𝒩 D).stage :=
  Category.assoc _ _ _

theorem atPrefix_eta : atPrefix (prefixOf a) (a ≫ (historyDiagram X 𝒩 D).base) = a := by
  change lift (a ≫ fst (𝒩.Prefix D) X) (a ≫ snd (𝒩.Prefix D) X) = a
  rw [← comp_lift, lift_fst_snd]
  exact Category.comp_id _

theorem comp_atPrefix (e : S ⟶ T) : e ≫ atPrefix w x = atPrefix (e ≫ w) (e ≫ x) := comp_lift _ _ _

theorem comp_prefixOf (e : S ⟶ T) : e ≫ prefixOf a = prefixOf (e ≫ a) :=
  (Category.assoc _ _ _).symm

end Elements

theorem history_res (a : T ⟶ (historyDiagram X 𝒩 D).total) (m : T ⟶ 𝒩.N)
    (b : T ⟶ (historyDiagram X 𝒩 D).total) : (historyDiagram X 𝒩 D).Res a m b ↔
      Takes (prefixOf a) m (prefixOf b) ∧
        b ≫ (historyDiagram X 𝒩 D).base = a ≫ (historyDiagram X 𝒩 D).base :=
  ofRelation_res (isRestriction_history X 𝒩 D) a m b

theorem res_atPrefix {w w' : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (h : Takes w m w') (x : T ⟶ X) :
    (historyDiagram X 𝒩 D).Res (atPrefix w x) m (atPrefix w' x) := by
  rw [history_res, prefixOf_atPrefix, prefixOf_atPrefix, atPrefix_base, atPrefix_base]
  exact ⟨h, rfl⟩

/-! ## The componentwise order -/

variable (X 𝒩 D) in
/-- The componentwise order, on pairs of prefixes of the same length. -/
def historyOrder : Subobject (historyDiagram X 𝒩 D ⊗ historyDiagram X 𝒩 D).total :=
  forallOn ρ 𝒩.N (pull (lift
    (entry (snd _ _ ≫ prefixOf (fst (historyDiagram X 𝒩 D) (historyDiagram X 𝒩 D)).arrow)
      (fst _ _))
    (entry (snd _ _ ≫ prefixOf (snd (historyDiagram X 𝒩 D) (historyDiagram X 𝒩 D)).arrow)
      (fst _ _))) D.matrix)

theorem factors_historyOrder (w : T ⟶ (historyDiagram X 𝒩 D ⊗ historyDiagram X 𝒩 D).total) :
    (historyOrder X 𝒩 D).Factors w ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      D.relates
        (entry (e ≫ prefixOf (w ≫ (fst (historyDiagram X 𝒩 D) (historyDiagram X 𝒩 D)).arrow)) i)
        (entry (e ≫ prefixOf (w ≫ (snd (historyDiagram X 𝒩 D) (historyDiagram X 𝒩 D)).arrow))
          i) := by
  rw [historyOrder, holds_forallOn]
  refine forall₃_congr fun S e i => ?_
  rw [holds_pull, comp_lift, comp_entry, comp_entry, lift_snd_assoc, lift_snd_assoc, lift_fst,
    Category.assoc, Category.assoc, comp_prefixOf _ w, comp_prefixOf _ w]

variable (X 𝒩 D) in
theorem isClosed_historyOrder : IsClosed _ (historyOrder X 𝒩 D) := by
  intro T w w' m h hw
  rw [factors_historyOrder] at hw ⊢
  have h' := (prod_res _ _ _).mp h
  have h₁ := ((history_res _ _ _).mp h'.1).1
  have h₂ := ((history_res _ _ _).mp h'.2).1
  intro S e i
  rw [(h₁.comp e).entry_eq, (h₂.comp e).entry_eq]
  exact hw e _

variable (X 𝒩 D) in
theorem historyOrder_refl ⦃T : InverseDiagram 𝒩 X⦄ (f : T ⟶ historyDiagram X 𝒩 D) :
    (ofStages _ (isClosed_historyOrder X 𝒩 D)).Factors (lift f f) :=
  (factors_iff_at _ _).mpr ((at_ofStages _ _ _).mpr ((factors_historyOrder _).mpr fun S e i => by
    rw [← comp_arrow, ← comp_arrow, lift_fst, lift_snd]
    exact D.refl _))

variable (X 𝒩 D) in
theorem historyOrder_trans ⦃T : InverseDiagram 𝒩 X⦄ {f g h : T ⟶ historyDiagram X 𝒩 D}
    (hfg : (ofStages _ (isClosed_historyOrder X 𝒩 D)).Factors (lift f g))
    (hgh : (ofStages _ (isClosed_historyOrder X 𝒩 D)).Factors (lift g h)) :
    (ofStages _ (isClosed_historyOrder X 𝒩 D)).Factors (lift f h) := by
  have hfg := (factors_historyOrder _).mp ((at_ofStages _ _ _).mp ((factors_iff_at _ _).mp hfg))
  have hgh := (factors_historyOrder _).mp ((at_ofStages _ _ _).mp ((factors_iff_at _ _).mp hgh))
  refine (factors_iff_at _ _).mpr ((at_ofStages _ _ _).mpr
    ((factors_historyOrder _).mpr fun S e i => ?_))
  have k₁ := hfg e i
  have k₂ := hgh e i
  rw [← comp_arrow, ← comp_arrow, lift_fst, lift_snd] at k₁ k₂ ⊢
  exact D.trans k₁ k₂

variable (X 𝒩 D) in
/-- **`Hist D` as a diagram of posets**, ordered componentwise. -/
def histories : OmegaCat (truthRepresentation X 𝒩 ρ) :=
  OmegaCat.ofMatrix (A := historyDiagram X 𝒩 D) (ofStages _ (isClosed_historyOrder X 𝒩 D))
    (historyOrder_refl X 𝒩 D) (historyOrder_trans X 𝒩 D)

@[simp] theorem histories_carrier : (histories X 𝒩 D).carrier = historyDiagram X 𝒩 D := rfl

theorem below_histories (a b : T ⟶ (historyDiagram X 𝒩 D).total) :
    Below (histories X 𝒩 D) a b ↔
      a ≫ (historyDiagram X 𝒩 D).stage = b ≫ (historyDiagram X 𝒩 D).stage ∧
        a ≫ (historyDiagram X 𝒩 D).base = b ≫ (historyDiagram X 𝒩 D).base ∧
          ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
            D.relates (entry (e ≫ prefixOf a) i) (entry (e ≫ prefixOf b) i) := by
  have e : (histories X 𝒩 D).matrix = ofStages _ (isClosed_historyOrder X 𝒩 D) := by
    exact OmegaCat.matrix_ofMatrix _ (historyOrder_refl X 𝒩 D) (historyOrder_trans X 𝒩 D)
  constructor
  · intro h
    refine ⟨h.stage, h.base, ?_⟩
    obtain ⟨w, rfl, rfl, hw⟩ := h
    rw [e, at_ofStages, factors_historyOrder] at hw
    exact hw
  · rintro ⟨hs, hb, h⟩
    refine (related_iff_pair hs hb).mpr ?_
    rw [e, at_ofStages, factors_historyOrder]
    intro S d i
    have k₁ := pair_fst a b hs hb
    have k₂ := pair_snd a b hs hb
    rw [k₁, k₂]
    exact h d i

theorem separated_histories (h : D.IsSeparated) : (histories X 𝒩 D).IsSeparated := by
  intro T f g hfg hgf
  obtain ⟨hs, hb, h₁⟩ := (below_histories _ _).mp ((below_iff f g).mp hfg)
  obtain ⟨-, -, h₂⟩ := (below_histories _ _).mp ((below_iff g f).mp hgf)
  apply hom_ext
  rw [← atPrefix_eta f.arrow, ← atPrefix_eta g.arrow, hb]
  congr 1
  refine prefix_ext (by rw [prefixOf_len, prefixOf_len, hs]) fun S e i _ => ?_
  exact h (h₁ e i) (h₂ e i)

/-! ## Causal maps -/

variable (X 𝒩 D E) in
/-- **A causal map** `Hist D → Hist E`: a map of the underlying diagrams. Over `X` it is a family of
causal maps with parameters in `X`. -/
abbrev Causal := historyDiagram X 𝒩 D ⟶ historyDiagram X 𝒩 E

variable (A B : Causal X 𝒩 D E)

/-- The output prefix of a causal map on a prefix. -/
def outputs (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) : T ⟶ 𝒩.Prefix E := prefixOf (atPrefix w x ≫ A.arrow)

/-- **The last output `A(x)_n`** on a prefix `x_{≤ n}`. -/
def lastOutput (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) : T ⟶ E.carrier := lastOf (outputs A w x)

variable {A B} {w w' : T ⟶ 𝒩.Prefix D} {x : T ⟶ X} {m : T ⟶ 𝒩.N}

theorem comp_outputs (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    e ≫ outputs A w x = outputs A (e ≫ w) (e ≫ x) := by
  rw [outputs, comp_prefixOf, ← Category.assoc, comp_atPrefix, outputs]

theorem comp_lastOutput (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    e ≫ lastOutput A w x = lastOutput A (e ≫ w) (e ≫ x) := by
  rw [lastOutput, comp_lastOf, comp_outputs, lastOutput]

theorem outputs_len (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    outputs A w x ≫ 𝒩.len E = w ≫ 𝒩.len D := by
  rw [outputs, prefixOf_len, stage_comp, atPrefix_stage]

theorem atPrefix_comp (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    atPrefix w x ≫ A.arrow = atPrefix (outputs A w x) x := by
  rw [← atPrefix_eta (atPrefix w x ≫ A.arrow), base_comp, atPrefix_base]
  rfl

/-- A causal map commutes with truncation. -/
theorem takes_outputs (h : Takes w m w') : Takes (outputs A w x) m (outputs A w' x) :=
  ((history_res _ _ _).mp (A.natural (res_atPrefix h x))).1

/-- **The entry `A(x)_m`** of the output is the last output on `x_{≤ m}`. -/
theorem entry_outputs (h : Takes w m w') : entry (outputs A w x) m = lastOutput A w' x :=
  (takes_outputs h).last.symm

/-- Last outputs increase with the prefix. -/
theorem lastOutput_mono (h : Takes w m w') : E.relates (lastOutput A w' x) (lastOutput A w x) := by
  rw [← entry_outputs h]
  exact entry_le_last _ _

/-- A causal map is determined by its last outputs. -/
theorem causal_ext (h : ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X),
    lastOutput A w x = lastOutput B w x) : A = B := by
  apply hom_ext
  let g : (historyDiagram X 𝒩 D).total ⟶ (historyDiagram X 𝒩 D).total := 𝟙 _
  have hA : ∀ A : Causal X 𝒩 D E, A.arrow = atPrefix (outputs A (prefixOf g)
      (g ≫ (historyDiagram X 𝒩 D).base)) (g ≫ (historyDiagram X 𝒩 D).base) := fun A => by
    rw [← atPrefix_comp, atPrefix_eta, Category.id_comp]
  rw [hA A, hA B]
  congr 1
  refine prefix_ext (by rw [outputs_len, outputs_len]) fun S e i hi => ?_
  rw [comp_outputs, comp_outputs]
  have ht : Takes (e ≫ prefixOf g) i (lift i (e ≫ prefixOf g) ≫ 𝒩.cutPrefix D) :=
    takes_cutPrefix_of_le _ (by rwa [outputs_len, ← Category.assoc] at hi)
  rw [entry_outputs ht, entry_outputs ht]
  exact h _ _

/-- **Causal maps from last outputs.** A family `f(x_{≤ n})` which increases with the prefix is the
family of last outputs of a unique causal map. -/
theorem exists_causal (f : 𝒩.Prefix D ⊗ X ⟶ E.carrier)
    (hf : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix D) (m : T ⟶ 𝒩.N) (x : T ⟶ X), Takes w m w' →
      E.relates (lift w' x ≫ f) (lift w x ≫ f)) :
    ∃ A : Causal X 𝒩 D E, ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X),
      lastOutput A w x = lift w x ≫ f := by
  let P := 𝒩.Prefix D ⊗ X
  let a : 𝒩.N ⊗ P ⟶ E.carrier :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.cutPrefix D) (snd _ _ ≫ snd _ _) ≫ f
  have ha : ∀ {S : C} (e : S ⟶ P) (i : S ⟶ 𝒩.N),
      lift i e ≫ a = lift (lift i (e ≫ fst _ _) ≫ 𝒩.cutPrefix D) (e ≫ snd _ _) ≫ f := by
    intro S e i
    rw [← Category.assoc, comp_lift, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
      lift_snd_assoc]
  obtain ⟨v, hl, he⟩ := exists_prefix (D := E) (fst (𝒩.Prefix D) X ≫ 𝒩.len D) a
    fun S e i j hij hj => by
      rw [ha, ha]
      have hj' : 𝒩.le.Factors (lift j ((e ≫ fst _ _) ≫ 𝒩.len D)) := by rwa [Category.assoc]
      exact hf _ _ i _ ((takes_cutPrefix_of_le _ hj').through hij
        (takes_cutPrefix_of_le _ (𝒩.le_trans hij hj')))
  have hv : ∀ {S : C} (e : S ⟶ P) (i : S ⟶ 𝒩.N) (w : S ⟶ 𝒩.Prefix D),
      Takes (e ≫ fst _ _) i w → entry (e ≫ v) i = lift w (e ≫ snd _ _) ≫ f := by
    intro S e i w hw
    have hi := hw.le
    rw [Category.assoc] at hi
    rw [he e i hi, ha, (takes_cutPrefix_of_le (e ≫ fst _ _) hw.le).unique hw]
  let A : Causal X 𝒩 D E :=
    { arrow := (lift v (snd _ _) : 𝒩.Prefix D ⊗ X ⟶ 𝒩.Prefix E ⊗ X)
      stage := by
        change lift v (snd _ _) ≫ fst _ _ ≫ 𝒩.len E = fst _ _ ≫ 𝒩.len D
        rw [lift_fst_assoc, hl]
      base := lift_snd _ _
      natural := fun T a b m h => by
        have h' := (history_res a m b).mp h
        let a' : T ⟶ 𝒩.Prefix D ⊗ X := a
        let b' : T ⟶ 𝒩.Prefix D ⊗ X := b
        have ea : prefixOf (a ≫ (lift v (snd _ _) : 𝒩.Prefix D ⊗ X ⟶ 𝒩.Prefix E ⊗ X)) = a' ≫ v := by
          change (a' ≫ lift v (snd _ _)) ≫ fst _ _ = _
          rw [Category.assoc, lift_fst]
        have eb : prefixOf (b ≫ (lift v (snd _ _) : 𝒩.Prefix D ⊗ X ⟶ 𝒩.Prefix E ⊗ X)) = b' ≫ v := by
          change (b' ≫ lift v (snd _ _)) ≫ fst _ _ = _
          rw [Category.assoc, lift_fst]
        have hx : b' ≫ snd _ _ = a' ≫ snd _ _ := h'.2
        have ht : Takes (a' ≫ fst _ _) m (b' ≫ fst _ _) := h'.1
        refine (history_res _ _ _).mpr ⟨?_, ?_⟩
        · rw [ea, eb]
          refine ⟨?_, ?_, fun S e i hi => ?_⟩
          · rw [Category.assoc, hl, ← Category.assoc]
            exact ht.le
          · rw [Category.assoc, hl, ← Category.assoc]
            exact ht.len
          · have hta := ht.comp e
            have hle := 𝒩.le_trans hi hta.le
            obtain ⟨w₀, h₁⟩ := exists_takes (e ≫ a' ≫ fst _ _) i hle
            have h₂ := hta.through hi h₁
            rw [← Category.assoc] at h₁ h₂
            rw [← Category.assoc e a', ← Category.assoc e b', hv _ i _ h₁, hv _ i _ h₂,
              Category.assoc, hx, Category.assoc]
        · change (b' ≫ lift v (snd _ _)) ≫ snd _ _ = (a' ≫ lift v (snd _ _)) ≫ snd _ _
          rw [Category.assoc, Category.assoc, lift_snd, hx] }
  refine ⟨A, fun T w x => ?_⟩
  have e : outputs A w x = lift w x ≫ v := by
    change (lift w x ≫ lift v (snd _ _)) ≫ fst _ _ = _
    rw [Category.assoc, lift_fst]
  have k := hv (lift w x) (w ≫ 𝒩.len D) w (by rw [lift_fst]; exact takes_self w)
  rw [lift_snd] at k
  rw [lastOutput, lastOf, outputs_len, e, k]

/-- The causal map with the given last outputs. -/
def causalOf (f : 𝒩.Prefix D ⊗ X ⟶ E.carrier)
    (hf : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix D) (m : T ⟶ 𝒩.N) (x : T ⟶ X), Takes w m w' →
      E.relates (lift w' x ≫ f) (lift w x ≫ f)) : Causal X 𝒩 D E := (exists_causal f hf).choose

theorem lastOutput_causalOf (f : 𝒩.Prefix D ⊗ X ⟶ E.carrier) (hf) (w : T ⟶ 𝒩.Prefix D)
    (x : T ⟶ X) : lastOutput (causalOf f hf) w x = lift w x ≫ f :=
  (exists_causal f hf).choose_spec w x

/-- The pointwise order of causal maps is tested on last outputs. -/
theorem below_causal_iff : (histories X 𝒩 E).relates A B ↔ ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix D)
    (x : T ⟶ X), E.relates (lastOutput A w x) (lastOutput B w x) := by
  rw [below_iff, below_histories]
  constructor
  · rintro ⟨-, -, h⟩ T w x
    have k := h (atPrefix w x) (w ≫ 𝒩.len D)
    rw [comp_prefixOf, comp_prefixOf] at k
    change E.relates (entry (outputs A w x) _) (entry (outputs B w x) _) at k
    rwa [lastOutput, lastOutput, lastOf, lastOf, outputs_len, outputs_len]
  · intro h
    refine ⟨A.stage.trans B.stage.symm, A.base.trans B.base.symm, fun S e i => ?_⟩
    have hA : ∀ A : Causal X 𝒩 D E, e ≫ prefixOf A.arrow =
        outputs A (prefixOf e) (e ≫ (historyDiagram X 𝒩 D).base) := fun A => by
      rw [outputs, atPrefix_eta, comp_prefixOf]
    rw [hA A, hA B, ← entry_min (outputs A _ _), ← entry_min (outputs B _ _), outputs_len,
      outputs_len]
    have ht := takes_cutPrefix (prefixOf e) i
    rw [entry_outputs ht, entry_outputs ht]
    exact h _ _

/-! ## Complete histories -/

/-- A complete history: a compatible family of prefixes. -/
abbrev Complete (X : C) (𝒩 : NumeralObject C) (D : OmegaCat ρ) : C :=
  compatibleObject ρ (historyDiagram X 𝒩 D)

/-- The prefix `x_{≤ n}` of a complete history. -/
def upTo (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) : T ⟶ 𝒩.Prefix D := prefixOf (familyAt φ n)

/-- **The term `x_n`** of a complete history, the last entry of `x_{≤ n}`. -/
def term (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) : T ⟶ D.carrier := lastOf (upTo φ n)

/-- The sequence of the terms. -/
def terms (φ : T ⟶ Complete X 𝒩 D) : 𝒩.N ⊗ T ⟶ D.carrier := term (snd _ _ ≫ φ) (fst _ _)

variable {φ ψ : T ⟶ Complete X 𝒩 D}

theorem comp_upTo (e : S ⟶ T) (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    e ≫ upTo φ n = upTo (e ≫ φ) (e ≫ n) := by
  rw [upTo, comp_prefixOf, comp_familyAt, upTo]

theorem comp_term (e : S ⟶ T) (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    e ≫ term φ n = term (e ≫ φ) (e ≫ n) := by
  rw [term, comp_lastOf, comp_upTo, term]

theorem terms_app (φ : T ⟶ Complete X 𝒩 D) (e : S ⟶ T) (n : S ⟶ 𝒩.N) :
    lift n e ≫ terms φ = term (e ≫ φ) n := by
  rw [terms, comp_term, lift_snd_assoc, lift_fst]

theorem upTo_len (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) : upTo φ n ≫ 𝒩.len D = n := by
  rw [upTo, prefixOf_len, familyAt_stage]

theorem familyAt_history (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    familyAt φ n = atPrefix (upTo φ n) (φ ≫ familiesBase ρ _) := by
  rw [upTo, ← familyAt_base φ n, atPrefix_eta]

theorem takes_upTo (φ : T ⟶ Complete X 𝒩 D) {m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n)) :
    Takes (upTo φ n) m (upTo φ m) := ((history_res _ _ _).mp (familyAt_res φ h)).1

/-- The entries of `x_{≤ n}` are the terms. -/
theorem entry_upTo (φ : T ⟶ Complete X 𝒩 D) {m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n)) :
    entry (upTo φ n) m = term φ m := (takes_upTo φ h).last.symm

theorem term_mono (φ : T ⟶ Complete X 𝒩 D) {m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n)) :
    D.relates (term φ m) (term φ n) := by
  rw [← entry_upTo φ h]
  exact entry_le_last _ _

/-- The terms increase. -/
theorem terms_increasing (φ : T ⟶ Complete X 𝒩 D) : 𝒩.IsIncreasing D (terms φ) := fun S n e => by
  rw [terms_app, terms_app]
  exact term_mono _ (𝒩.le_succ (𝒩.le_refl n))

/-- **A compatible family of prefixes is recovered from its last entries.** -/
theorem history_ext (hb : φ ≫ familiesBase ρ _ = ψ ≫ familiesBase ρ _)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N), term (e ≫ φ) n = term (e ≫ ψ) n) : φ = ψ := by
  refine family_ext fun S e n => ?_
  rw [familyAt_history, familyAt_history, Category.assoc, Category.assoc, hb]
  congr 1
  refine prefix_ext (by rw [upTo_len, upTo_len]) fun V d i hi => ?_
  rw [upTo_len] at hi
  rw [comp_upTo, comp_upTo, entry_upTo _ hi, entry_upTo _ hi, ← Category.assoc, ← Category.assoc]
  exact h (d ≫ e) i

/-- An increasing sequence is monotone. -/
theorem increasing_le {a : 𝒩.N ⊗ T ⟶ D.carrier} (h : 𝒩.IsIncreasing D a) (e : S ⟶ T)
    {i j : S ⟶ 𝒩.N} (hij : 𝒩.le.Factors (lift i j)) :
    D.relates (lift i e ≫ a) (lift j e ≫ a) := by
  obtain ⟨V, c, hc, d, hd⟩ := (𝒩.factors_le i j).mp hij
  refine D.reflect c ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, ← hd]
  exact h.le_add d (c ≫ i) (c ≫ e)

/-- **Every increasing sequence is a complete history.** -/
theorem exists_history {a : 𝒩.N ⊗ T ⟶ D.carrier} (h : 𝒩.IsIncreasing D a) (x : T ⟶ X) :
    ∃ φ : T ⟶ Complete X 𝒩 D, φ ≫ familiesBase ρ _ = x ∧ terms φ = a := by
  obtain ⟨w, hl, he⟩ := exists_prefix (fst 𝒩.N T) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ a)
    fun S e i j hij _ => by
      rw [comp_lift_assoc, comp_lift_assoc, lift_fst, lift_fst, lift_snd_assoc, lift_snd_assoc]
      exact increasing_le h _ hij
  have he' : ∀ {S : C} (e : S ⟶ T) (n i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i n) →
      entry (lift n e ≫ w) i = lift i e ≫ a := by
    intro S e n i hi
    rw [he (lift n e) i (by rwa [lift_fst]), comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd]
  have hl' : ∀ {S : C} (e : S ⟶ T) (n : S ⟶ 𝒩.N), (lift n e ≫ w) ≫ 𝒩.len D = n := by
    intro S e n
    rw [Category.assoc, hl, lift_fst]
  have hc : IsCompatible (A := historyDiagram X 𝒩 D) x (atPrefix w (snd _ _ ≫ x)) :=
    { stage := by rw [atPrefix_stage, hl]
      base := atPrefix_base _ _
      res := fun S e m n hmn => by
        rw [comp_atPrefix, comp_atPrefix, lift_snd_assoc, lift_snd_assoc]
        refine res_atPrefix ⟨?_, hl' e m, fun V d i hi => ?_⟩ _
        · rwa [hl']
        · rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, he' _ _ _ hi,
            he' _ _ _ (𝒩.le_trans hi (𝒩.le_precomp hmn d))] }
  obtain ⟨φ, hφ⟩ := exists_compatible (ρ := ρ) hc
  have hu : ∀ {S : C} (e : S ⟶ T) (n : S ⟶ 𝒩.N), upTo (e ≫ φ) n = lift n e ≫ w := by
    intro S e n
    rw [upTo, hφ, comp_atPrefix, prefixOf_atPrefix]
  refine ⟨φ, ?_, ?_⟩
  · have k := familyAt_base φ (𝒩.zeroAt T)
    have k' := hφ (𝟙 T) (𝒩.zeroAt T)
    rw [Category.id_comp] at k'
    rw [← k, k', comp_atPrefix, atPrefix_base, lift_snd_assoc, Category.id_comp]
  · rw [terms, term, hu, lift_fst_snd, Category.id_comp, lastOf, hl]
    have k := he' (snd 𝒩.N T) (fst _ _) (fst _ _) (𝒩.le_refl _)
    rwa [lift_fst_snd, Category.id_comp, Category.id_comp] at k

/-- The action of a causal map on complete histories. -/
abbrev onComplete (A : Causal X 𝒩 D E) : Complete X 𝒩 D ⟶ Complete X 𝒩 E :=
  ((familiesOver ρ X 𝒩).map A).left

theorem onComplete_base (A : Causal X 𝒩 D E) (φ : T ⟶ Complete X 𝒩 D) :
    (φ ≫ onComplete A) ≫ familiesBase ρ _ = φ ≫ familiesBase ρ _ := by
  rw [Category.assoc]
  exact congrArg (φ ≫ ·) (Over.w ((familiesOver ρ X 𝒩).map A))

theorem upTo_onComplete (A : Causal X 𝒩 D E) (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    upTo (φ ≫ onComplete A) n = outputs A (upTo φ n) (φ ≫ familiesBase ρ _) := by
  rw [upTo, familyAt_map, familyAt_history, outputs]

/-- **`A(x)_n`** depends only on `x_{≤ n}`. -/
theorem term_onComplete (A : Causal X 𝒩 D E) (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete A) n = lastOutput A (upTo φ n) (φ ≫ familiesBase ρ _) := by
  rw [term, upTo_onComplete, lastOutput]

/-- **Every prefix extends by repetition** of its last entry to the complete history `x^{[n]}`. -/
theorem exists_repeat (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    ∃ φ : T ⟶ Complete X 𝒩 D, φ ≫ familiesBase ρ _ = x ∧ upTo φ (w ≫ 𝒩.len D) = w ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), term (e ≫ φ) i = entry (e ≫ w) i := by
  have ha : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      lift i e ≫ entry (snd 𝒩.N T ≫ w) (fst _ _) = entry (e ≫ w) i := by
    intro S e i
    rw [comp_entry, lift_snd_assoc, lift_fst]
  obtain ⟨φ, hb, ht⟩ := exists_history (X := X) (D := D)
    (a := entry (snd 𝒩.N T ≫ w) (fst _ _)) (fun S n e => by
      rw [ha, ha]
      exact entry_mono _ (𝒩.le_succ (𝒩.le_refl n))) x
  have ht' : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), term (e ≫ φ) i = entry (e ≫ w) i := by
    intro S e i
    rw [← terms_app, ht, ha]
  refine ⟨φ, hb, prefix_ext (upTo_len _ _) fun S e i hi => ?_, fun S e i => ht' e i⟩
  rw [upTo_len] at hi
  rw [comp_upTo, entry_upTo _ hi, ht']

/-- The constant history `ā`. -/
theorem exists_constant (d : T ⟶ D.carrier) (x : T ⟶ X) :
    ∃ φ : T ⟶ Complete X 𝒩 D, φ ≫ familiesBase ρ _ = x ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), term (e ≫ φ) i = e ≫ d := by
  obtain ⟨φ, hb, ht⟩ := exists_history (X := X) (D := D) (a := snd 𝒩.N T ≫ d) (fun S n e => by
    rw [lift_snd_assoc, lift_snd_assoc]
    exact D.refl _) x
  exact ⟨φ, hb, fun S e i => by rw [← terms_app, ht, lift_snd_assoc]⟩

/-- **Complete histories in every context test the equality of causal maps.** -/
theorem causal_ext_complete (h : ∀ ⦃T : C⦄ (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N),
    term (φ ≫ onComplete A) n = term (φ ≫ onComplete B) n) : A = B :=
  causal_ext fun T w x => by
    obtain ⟨φ, hb, hw, -⟩ := exists_repeat w x
    have k := h φ (w ≫ 𝒩.len D)
    rwa [term_onComplete, term_onComplete, hw, hb] at k

/-- **Complete histories in every context test the order of causal maps.** -/
theorem below_causal_iff_complete : (histories X 𝒩 E).relates A B ↔
    ∀ ⦃T : C⦄ (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N),
      E.relates (term (φ ≫ onComplete A) n) (term (φ ≫ onComplete B) n) := by
  rw [below_causal_iff]
  constructor
  · intro h T φ n
    rw [term_onComplete, term_onComplete]
    exact h _ _
  · intro h T w x
    obtain ⟨φ, hb, hw, -⟩ := exists_repeat w x
    have k := h φ (w ≫ 𝒩.len D)
    rwa [term_onComplete, term_onComplete, hw, hb] at k

/-! ## The entrywise map -/

/-- A family of monotone maps `D → E` with parameters in `X`. -/
def IsMonotoneOver (F : D.carrier ⊗ X ⟶ E.carrier) : Prop :=
  ∀ ⦃T : C⦄ (d d' : T ⟶ D.carrier) (x : T ⟶ X), D.relates d d' →
    E.relates (lift d x ≫ F) (lift d' x ≫ F)

/-- **`Hist F`** for a family `F` of monotone maps: `(Hist F)(x)_n = F(x_n)`. -/
def historyMap (F : D.carrier ⊗ X ⟶ E.carrier) (hF : IsMonotoneOver F) : Causal X 𝒩 D E :=
  causalOf (lift (lastOf (fst _ _)) (snd _ _) ≫ F) fun T w w' m x h => by
    rw [comp_lift_assoc, comp_lift_assoc, comp_lastOf, comp_lastOf, lift_fst, lift_fst, lift_snd,
      lift_snd, h.last]
    exact hF _ _ _ (entry_le_last _ _)

theorem lastOutput_historyMap (F : D.carrier ⊗ X ⟶ E.carrier) (hF : IsMonotoneOver F)
    (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    lastOutput (historyMap F hF) w x = lift (lastOf w) x ≫ F := by
  rw [historyMap, lastOutput_causalOf, comp_lift_assoc, comp_lastOf, lift_fst, lift_snd]

theorem term_historyMap (F : D.carrier ⊗ X ⟶ E.carrier) (hF : IsMonotoneOver F)
    (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) : term (φ ≫ onComplete (historyMap F hF)) n =
      lift (term φ n) (φ ≫ familiesBase ρ _) ≫ F := by
  rw [term_onComplete, lastOutput_historyMap, term]

end InverseDiagram

end EffectiveDomainTheory
