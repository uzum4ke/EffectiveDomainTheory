import EffectiveDomainTheory.PartialFunctions.Guarded.InverseConstants
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSums
import EffectiveDomainTheory.PartialFunctions.Guarded.RunningSubstitution
import EffectiveDomainTheory.Semidecidability.Compactness

/-!
# The diagram of return tags (§34.7)

`Q = Q(Y)` has the stages `Qₙ = 1 + ({k : N | k < n} × Y)`. Restriction to `m ≤ n` retains `(k, y)`
precisely for `k < m`, and sends everything else to the pending symbol `*`.

* `InverseDiagram.returnTags`: the diagram `Q(Y)` over `X`. For `X = 1` it is the one of the text.
* `InverseDiagram.HasTag`: the element is `(k, y)`. An element is determined by its stage, its base
  point and its tags (`InverseDiagram.tags_ext`).
* `InverseDiagram.returnTags_res`: restriction retains exactly the tags below the cutoff.
* **`InverseDiagram.theta : ▷(ΔY + Q) ≅ Q`**. Both sides are terminal at stage zero. At a successor
  it sends `y` in the first summand to `(0, y)` (`InverseDiagram.theta_return`), fixes `*` and
  increments the tags in the second summand (`InverseDiagram.theta_continue`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic FiniteSums

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}

/-! ## Decidable cases -/

/-- A decidable subobject and its negation form a disjoint union. -/
theorem Truth.IsDecidable.isDisjointUnion {T : C} {P : Subobject T} (h : Truth.IsDecidable ρ P) :
    IsDisjointUnion ρ P.arrow (Truth.neg ρ P).arrow where
  mono_left := inferInstance
  mono_right := inferInstance
  disjoint S x y e := by
    have hx : P.Factors (x ≫ P.arrow) := Subobject.factors_comp_arrow x
    have hy : (Truth.neg ρ P).Factors (x ≫ P.arrow) := by
      rw [e]
      exact Subobject.factors_comp_arrow y
    exact (Truth.holds_neg P _).mp hy (𝟙 S) (by rwa [Category.id_comp])
  cover R h₁ h₂ := by
    refine eq_of_holds fun S x => iff_of_true ?_ (IndexedLogic.holds_top x)
    refine h.by_cases x (fun S' e he => ?_) fun S' e he => ?_
    · rw [← P.factorThru_arrow _ he]
      exact holds_precomp h₁ _
    · rw [← (Truth.neg ρ P).factorThru_arrow _ he]
      exact holds_precomp h₂ _

/-- `i < k ⇔ i + 1 ≤ k`. -/
theorem NumeralObject.lt_iff_succ_le {𝒩 : NumeralObject C} {T : C} (i k : T ⟶ 𝒩.N) :
    𝒩.lt.Factors (lift i k) ↔ 𝒩.le.Factors (lift (i ≫ 𝒩.succ) k) :=
  (𝒩.factors_lt i k).trans (𝒩.factors_le (i ≫ 𝒩.succ) k).symm

/-- `i < j ≤ k` implies `i < k`. -/
theorem NumeralObject.lt_of_lt_of_le {𝒩 : NumeralObject C} {T : C} {i j k : T ⟶ 𝒩.N}
    (h : 𝒩.lt.Factors (lift i j)) (h' : 𝒩.le.Factors (lift j k)) : 𝒩.lt.Factors (lift i k) :=
  (𝒩.lt_iff_succ_le i k).mpr (𝒩.le_trans ((𝒩.lt_iff_succ_le i j).mp h) h')

variable [HasFiniteCoproducts C] {S T X : C} {𝒩 : NumeralObject C} {Y : C}

namespace InverseDiagram

/-! ## The stages -/

section Tags

variable (X 𝒩 Y) in
/-- The total object: the pending symbol at `(n, x)`, and `((k < n), y)` over `x`. -/
abbrev tagTotal : C := (𝒩.N ⊗ X) ⨿ ((𝒩.lt : C) ⊗ (Y ⊗ X))

variable (X 𝒩 Y) in
def tagStage : tagTotal X 𝒩 Y ⟶ 𝒩.N := coprod.desc (fst _ _) (fst _ _ ≫ 𝒩.lt.arrow ≫ snd _ _)

variable (X 𝒩 Y) in
def tagBase : tagTotal X 𝒩 Y ⟶ X := coprod.desc (snd _ _) (snd _ _ ≫ snd _ _)

/-- `*` at the stage `n` over `x`. -/
def pendingArrow (n : T ⟶ 𝒩.N) (x : T ⟶ X) : T ⟶ tagTotal X 𝒩 Y := lift n x ≫ coprod.inl

/-- `(k, y)` over `x`, for `t = (k < n)`. -/
def taggedArrow (t : T ⟶ (𝒩.lt : C)) (y : T ⟶ Y) (x : T ⟶ X) : T ⟶ tagTotal X 𝒩 Y :=
  lift t (lift y x) ≫ coprod.inr

/-- The element is `(k, y)`. -/
def TagAt (w : T ⟶ tagTotal X 𝒩 Y) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) : Prop :=
  ∃ (t : T ⟶ (𝒩.lt : C)) (x : T ⟶ X), w = taggedArrow t y x ∧ t ≫ 𝒩.lt.arrow ≫ fst _ _ = k

theorem comp_pendingArrow (e : S ⟶ T) (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    e ≫ pendingArrow (Y := Y) n x = pendingArrow (e ≫ n) (e ≫ x) := by
  rw [pendingArrow, pendingArrow, ← Category.assoc, comp_lift]

theorem comp_taggedArrow (e : S ⟶ T) (t : T ⟶ (𝒩.lt : C)) (y : T ⟶ Y) (x : T ⟶ X) :
    e ≫ taggedArrow t y x = taggedArrow (e ≫ t) (e ≫ y) (e ≫ x) := by
  rw [taggedArrow, taggedArrow, ← Category.assoc, comp_lift, comp_lift]

theorem pendingArrow_stage (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    pendingArrow n x ≫ tagStage X 𝒩 Y = n := by
  rw [pendingArrow, tagStage, Category.assoc, coprod.inl_desc, lift_fst]

theorem pendingArrow_base (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    pendingArrow n x ≫ tagBase X 𝒩 Y = x := by
  rw [pendingArrow, tagBase, Category.assoc, coprod.inl_desc, lift_snd]

theorem taggedArrow_stage (t : T ⟶ (𝒩.lt : C)) (y : T ⟶ Y) (x : T ⟶ X) :
    taggedArrow t y x ≫ tagStage X 𝒩 Y = t ≫ 𝒩.lt.arrow ≫ snd _ _ := by
  rw [taggedArrow, tagStage, Category.assoc, coprod.inr_desc, lift_fst_assoc]

theorem taggedArrow_base (t : T ⟶ (𝒩.lt : C)) (y : T ⟶ Y) (x : T ⟶ X) :
    taggedArrow t y x ≫ tagBase X 𝒩 Y = x := by
  rw [taggedArrow, tagBase, Category.assoc, coprod.inr_desc, lift_snd_assoc, lift_snd]

variable {w w' : T ⟶ tagTotal X 𝒩 Y} {k k' : T ⟶ 𝒩.N} {y y' : T ⟶ Y}

theorem TagAt.comp (h : TagAt w k y) (e : S ⟶ T) : TagAt (e ≫ w) (e ≫ k) (e ≫ y) := by
  obtain ⟨t, x, rfl, rfl⟩ := h
  exact ⟨e ≫ t, e ≫ x, comp_taggedArrow e t y x, Category.assoc _ _ _⟩

theorem TagAt.lt (h : TagAt w k y) : 𝒩.lt.Factors (lift k (w ≫ tagStage X 𝒩 Y)) := by
  obtain ⟨t, x, rfl, rfl⟩ := h
  rw [taggedArrow_stage, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_comp_arrow t

theorem exists_tagAt (n : T ⟶ 𝒩.N) (x : T ⟶ X) (h : 𝒩.lt.Factors (lift k n)) (y : T ⟶ Y) :
    ∃ w : T ⟶ tagTotal X 𝒩 Y, TagAt w k y ∧ w ≫ tagStage X 𝒩 Y = n ∧ w ≫ tagBase X 𝒩 Y = x := by
  refine ⟨taggedArrow (𝒩.lt.factorThru _ h) y x, ⟨_, x, rfl, ?_⟩, ?_, taggedArrow_base _ _ _⟩
  · rw [← Category.assoc, Subobject.factorThru_arrow, lift_fst]
  · rw [taggedArrow_stage, ← Category.assoc, Subobject.factorThru_arrow, lift_snd]

variable (ρ) in
include ρ in
theorem TagAt.unique (h : TagAt w k y) (h' : TagAt w k' y') : k = k' ∧ y = y' := by
  obtain ⟨t, x, rfl, rfl⟩ := h
  obtain ⟨t', x', e, rfl⟩ := h'
  have := (coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))).mono_right
  have e' := (cancel_mono (coprod.inr : (𝒩.lt : C) ⊗ (Y ⊗ X) ⟶ tagTotal X 𝒩 Y)).mp e
  have e₁ : t = t' := by simpa only [lift_fst] using congrArg (· ≫ fst _ _) e'
  have e₂ : y = y' := by
    simpa only [lift_snd_assoc, lift_fst] using congrArg (· ≫ snd _ _ ≫ fst _ _) e'
  exact ⟨by rw [e₁], e₂⟩

/-- A tagged element is determined by its tag, its stage and its base point. -/
theorem TagAt.ext (h : TagAt w k y) (h' : TagAt w' k y)
    (hs : w ≫ tagStage X 𝒩 Y = w' ≫ tagStage X 𝒩 Y)
    (hb : w ≫ tagBase X 𝒩 Y = w' ≫ tagBase X 𝒩 Y) : w = w' := by
  obtain ⟨t, x, rfl, hk⟩ := h
  obtain ⟨t', x', rfl, hk'⟩ := h'
  rw [taggedArrow_stage, taggedArrow_stage] at hs
  rw [taggedArrow_base, taggedArrow_base] at hb
  have e : t = t' := by
    refine (cancel_mono 𝒩.lt.arrow).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, hk, hk']
    · rw [Category.assoc, Category.assoc, hs]
  rw [e, hb]

variable (ρ) in
include ρ in
/-- The pending symbol has no tag. -/
theorem TagAt.degenerate_pending {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (h : TagAt (pendingArrow (Y := Y) n x) k y) : Truth.Degenerate ρ T := by
  obtain ⟨t, x', e, -⟩ := h
  exact (coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))).disjoint _ _ e

/-- In a degenerate context everything holds. -/
theorem tagAt_of_degenerate (h : Truth.Degenerate ρ T) (w : T ⟶ tagTotal X 𝒩 Y) (k : T ⟶ 𝒩.N)
    (y : T ⟶ Y) : TagAt w k y := by
  obtain ⟨t⟩ := exists_hom_of_degenerate h (𝒩.lt : C)
  obtain ⟨x⟩ := exists_hom_of_degenerate h X
  exact ⟨t, x, eq_of_degenerate h _ _, eq_of_degenerate h _ _⟩

variable (X 𝒩 Y) in
/-- The graph of the tags. -/
def tagGraph : (𝒩.lt : C) ⊗ (Y ⊗ X) ⟶ tagTotal X 𝒩 Y ⊗ (𝒩.N ⊗ Y) :=
  lift coprod.inr (lift (fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) (snd _ _ ≫ fst _ _))

variable (ρ X 𝒩 Y) in
include ρ in
theorem mono_tagGraph : Mono (tagGraph X 𝒩 Y) := by
  have := (coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))).mono_right
  have h : Mono (tagGraph X 𝒩 Y ≫ fst _ _) := by
    rw [tagGraph, lift_fst]
    infer_instance
  exact mono_of_mono _ (fst _ _)

variable (ρ X 𝒩 Y) in
/-- The tags, as a predicate. -/
def tagLocus : Subobject (tagTotal X 𝒩 Y ⊗ (𝒩.N ⊗ Y)) :=
  haveI := mono_tagGraph ρ X 𝒩 Y
  Subobject.mk (tagGraph X 𝒩 Y)

theorem factors_tagLocus (w : T ⟶ tagTotal X 𝒩 Y) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    (tagLocus ρ X 𝒩 Y).Factors (lift w (lift k y)) ↔ TagAt w k y := by
  have := mono_tagGraph ρ X 𝒩 Y
  rw [tagLocus, Subobject.mk_factors_iff]
  have e : ∀ g : T ⟶ (𝒩.lt : C) ⊗ (Y ⊗ X), g ≫ tagGraph X 𝒩 Y = lift (g ≫ coprod.inr)
      (lift (g ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) (g ≫ snd _ _ ≫ fst _ _)) := fun g => by
    rw [tagGraph, comp_lift, comp_lift]
  constructor
  · rintro ⟨(g : T ⟶ (𝒩.lt : C) ⊗ (Y ⊗ X)), hg⟩
    replace hg := (e g).symm.trans hg
    have h₁ : g ≫ coprod.inr = w := by simpa only [lift_fst] using congrArg (· ≫ fst _ _) hg
    have h₂ : g ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _ = k := by
      simpa only [lift_snd_assoc, lift_fst] using congrArg (· ≫ snd _ _ ≫ fst _ _) hg
    have h₃ : g ≫ snd _ _ ≫ fst _ _ = y := by
      simpa only [lift_snd_assoc, lift_snd] using congrArg (· ≫ snd _ _ ≫ snd _ _) hg
    refine ⟨g ≫ fst _ _, g ≫ snd _ _ ≫ snd _ _, ?_, by rw [Category.assoc, h₂]⟩
    rw [taggedArrow, ← h₁, ← h₃, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd,
      Category.comp_id, lift_fst_snd, Category.comp_id]
  · rintro ⟨t, x, rfl, rfl⟩
    refine ⟨lift t (lift y x), (e _).trans ?_⟩
    rw [lift_fst_assoc, lift_snd_assoc, lift_fst]
    rfl

variable (ρ) in
include ρ in
/-- **An element is determined by its stage, its base point and its tags.** -/
theorem tagTotal_ext (hs : w ≫ tagStage X 𝒩 Y = w' ≫ tagStage X 𝒩 Y)
    (hb : w ≫ tagBase X 𝒩 Y = w' ≫ tagBase X 𝒩 Y)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y), TagAt (e ≫ w) k y ↔ TagAt (e ≫ w') k y) :
    w = w' := by
  have hU := coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))
  have tag : ∀ {S : C} (a : S ⟶ (𝒩.lt : C) ⊗ (Y ⊗ X)), TagAt (X := X) (a ≫ coprod.inr)
      (a ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) (a ≫ snd _ _ ≫ fst _ _) := fun a =>
    ⟨a ≫ fst _ _, a ≫ snd _ _ ≫ snd _ _, by
      rw [taggedArrow, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id,
        lift_fst_snd, Category.comp_id], Category.assoc _ _ _⟩
  have key : ∀ {S : C} (e : S ⟶ T) (a : S ⟶ (𝒩.lt : C) ⊗ (Y ⊗ X)),
      (e ≫ w = a ≫ coprod.inr ∨ e ≫ w' = a ≫ coprod.inr) → e ≫ w = e ≫ w' := fun e a ha => by
    have hs' : (e ≫ w) ≫ tagStage X 𝒩 Y = (e ≫ w') ≫ tagStage X 𝒩 Y := by
      rw [Category.assoc, Category.assoc, hs]
    have hb' : (e ≫ w) ≫ tagBase X 𝒩 Y = (e ≫ w') ≫ tagBase X 𝒩 Y := by
      rw [Category.assoc, Category.assoc, hb]
    rcases ha with ha | ha
    · have k := tag a
      rw [← ha] at k
      exact k.ext ((h e _ _).mp k) hs' hb'
    · have k := tag a
      rw [← ha] at k
      exact ((h e _ _).mpr k).ext k hs' hb'
  refine hU.hom_ext_cases w (fun S e a ha => ?_) fun S e a ha => key e a (.inl ha)
  refine hU.hom_ext_cases (e ≫ w') (fun U d a' ha' => ?_) fun U d a' ha' => ?_
  · have e₁ : d ≫ e ≫ w = (d ≫ a) ≫ coprod.inl := by rw [ha, Category.assoc]
    have st : ∀ c : U ⟶ 𝒩.N ⊗ X, (c ≫ coprod.inl) ≫ tagStage X 𝒩 Y = c ≫ fst _ _ := fun c => by
      rw [Category.assoc, tagStage, coprod.inl_desc]
    have ba : ∀ c : U ⟶ 𝒩.N ⊗ X, (c ≫ coprod.inl) ≫ tagBase X 𝒩 Y = c ≫ snd _ _ := fun c => by
      rw [Category.assoc, tagBase, coprod.inl_desc]
    have h₁ : (d ≫ a) ≫ fst _ _ = a' ≫ fst _ _ := by
      rw [← st, ← st, ← e₁, ← ha']
      simp only [Category.assoc, hs]
    have h₂ : (d ≫ a) ≫ snd _ _ = a' ≫ snd _ _ := by
      rw [← ba, ← ba, ← e₁, ← ha']
      simp only [Category.assoc, hb]
    rw [e₁, ha']
    exact congrArg (· ≫ coprod.inl) (CartesianMonoidalCategory.hom_ext _ _ h₁ h₂)
  · rw [← Category.assoc, ← Category.assoc]
    exact key (d ≫ e) a' (.inr (by rw [Category.assoc, ha']))

/-! ## Restriction -/

/-- **Restriction to `m ≤ n`** retains `(k, y)` precisely for `k < m`. -/
def TagRes ⦃T : C⦄ (w : T ⟶ tagTotal X 𝒩 Y) (m : T ⟶ 𝒩.N) (w' : T ⟶ tagTotal X 𝒩 Y) : Prop :=
  𝒩.le.Factors (lift m (w ≫ tagStage X 𝒩 Y)) ∧ w' ≫ tagStage X 𝒩 Y = m ∧
    w' ≫ tagBase X 𝒩 Y = w ≫ tagBase X 𝒩 Y ∧
    ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y), TagAt (e ≫ w') k y ↔
      TagAt (e ≫ w) k y ∧ 𝒩.lt.Factors (lift k (e ≫ m))

theorem TagRes.comp {m : T ⟶ 𝒩.N} (h : TagRes w m w') (e : S ⟶ T) :
    TagRes (e ≫ w) (e ≫ m) (e ≫ w') := by
  refine ⟨?_, ?_, ?_, fun U d k y => ?_⟩
  · rw [Category.assoc]
    exact 𝒩.le_precomp h.1 e
  · rw [Category.assoc, h.2.1]
  · rw [Category.assoc, Category.assoc, h.2.2.1]
  · have k' := h.2.2.2 (d ≫ e) k y
    simpa only [Category.assoc] using k'

/-- Restriction is checked on the pieces of a disjoint union. -/
theorem tagRes_of_cases {Z₁ Z₂ U : C} {i : Z₁ ⟶ U} {j : Z₂ ⟶ U} (hU : IsDisjointUnion ρ i j)
    (z : T ⟶ U) {m : T ⟶ 𝒩.N}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ Z₁), e ≫ z = a ≫ i → TagRes (e ≫ w) (e ≫ m) (e ≫ w'))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ Z₂), e ≫ z = a ≫ j → TagRes (e ≫ w) (e ≫ m) (e ≫ w')) :
    TagRes w m w' := by
  have le : ∀ {S : C} (e : S ⟶ T), TagRes (e ≫ w) (e ≫ m) (e ≫ w') →
      𝒩.le.Factors (e ≫ lift m (w ≫ tagStage X 𝒩 Y)) := fun e h => by
    rw [comp_lift, ← Category.assoc]
    exact h.1
  refine ⟨hU.cases z (fun S e a ha => le e (h₁ e a ha)) fun S e a ha => le e (h₂ e a ha),
    hU.hom_ext_cases z (fun S e a ha => ?_) (fun S e a ha => ?_),
    hU.hom_ext_cases z (fun S e a ha => ?_) (fun S e a ha => ?_), fun S e k y => ⟨fun h => ?_,
      fun h => ?_⟩⟩
  · rw [← Category.assoc, (h₁ e a ha).2.1]
  · rw [← Category.assoc, (h₂ e a ha).2.1]
  · rw [← Category.assoc, ← Category.assoc, (h₁ e a ha).2.2.1]
  · rw [← Category.assoc, ← Category.assoc, (h₂ e a ha).2.2.1]
  · have key : ∀ {V : C} (d : V ⟶ S), TagRes ((d ≫ e) ≫ w) ((d ≫ e) ≫ m) ((d ≫ e) ≫ w') →
        TagAt (d ≫ e ≫ w) (d ≫ k) (d ≫ y) ∧
          𝒩.lt.Factors (lift (d ≫ k) (d ≫ e ≫ m)) := fun d hd => by
      have k' := (hd.2.2.2 (𝟙 _) (d ≫ k) (d ≫ y)).mp (by
        rw [Category.id_comp, Category.assoc]
        exact h.comp d)
      simpa only [Category.id_comp, Category.assoc] using k'
    constructor
    · refine (factors_tagLocus (ρ := ρ) _ _ _).mp (hU.cases (e ≫ z) (fun V d a ha => ?_)
        fun V d a ha => ?_)
      · rw [comp_lift, comp_lift]
        exact (factors_tagLocus _ _ _).mpr (key d (h₁ _ a (by rw [Category.assoc, ha]))).1
      · rw [comp_lift, comp_lift]
        exact (factors_tagLocus _ _ _).mpr (key d (h₂ _ a (by rw [Category.assoc, ha]))).1
    · refine hU.cases (e ≫ z) (fun V d a ha => ?_) fun V d a ha => ?_
      · rw [comp_lift]
        exact (key d (h₁ _ a (by rw [Category.assoc, ha]))).2
      · rw [comp_lift]
        exact (key d (h₂ _ a (by rw [Category.assoc, ha]))).2
  · have key : ∀ {V : C} (d : V ⟶ S), TagRes ((d ≫ e) ≫ w) ((d ≫ e) ≫ m) ((d ≫ e) ≫ w') →
        TagAt (d ≫ e ≫ w') (d ≫ k) (d ≫ y) := fun d hd => by
      have k' := (hd.2.2.2 (𝟙 _) (d ≫ k) (d ≫ y)).mpr (by
        rw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, ← comp_lift]
        exact ⟨h.1.comp d, holds_precomp h.2 d⟩)
      simpa only [Category.id_comp, Category.assoc] using k'
    refine (factors_tagLocus (ρ := ρ) _ _ _).mp (hU.cases (e ≫ z) (fun V d a ha => ?_)
      fun V d a ha => ?_)
    · rw [comp_lift, comp_lift]
      exact (factors_tagLocus _ _ _).mpr (key d (h₁ _ a (by rw [Category.assoc, ha])))
    · rw [comp_lift, comp_lift]
      exact (factors_tagLocus _ _ _).mpr (key d (h₂ _ a (by rw [Category.assoc, ha])))

variable (ρ) in
include ρ in
/-- Restriction to the pending symbol, when no tag lies below the cutoff. -/
theorem tagRes_pending {m : T ⟶ 𝒩.N} (hm : 𝒩.le.Factors (lift m (w ≫ tagStage X 𝒩 Y)))
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y), TagAt (e ≫ w) k y →
      𝒩.lt.Factors (lift k (e ≫ m)) → Truth.Degenerate ρ S) :
    TagRes w m (pendingArrow m (w ≫ tagBase X 𝒩 Y)) := by
  refine ⟨hm, pendingArrow_stage _ _, pendingArrow_base _ _, fun S e k y => ⟨fun k' => ?_,
    fun k' => tagAt_of_degenerate (h e k y k'.1 k'.2) _ _ _⟩⟩
  rw [comp_pendingArrow] at k'
  have hd := k'.degenerate_pending ρ
  exact ⟨tagAt_of_degenerate hd _ _ _, hd.factors _ _⟩

variable (ρ) in
include ρ in
/-- Restriction keeps a tag below the cutoff. -/
theorem tagRes_tagged {m : T ⟶ 𝒩.N} (hm : 𝒩.le.Factors (lift m (w ≫ tagStage X 𝒩 Y)))
    (h : TagAt w k y) (h' : TagAt w' k y) (hs : w' ≫ tagStage X 𝒩 Y = m)
    (hb : w' ≫ tagBase X 𝒩 Y = w ≫ tagBase X 𝒩 Y) : TagRes w m w' := by
  refine ⟨hm, hs, hb, fun S e k₁ y₁ => ⟨fun a => ?_, fun a => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := a.unique ρ (h'.comp e)
    refine ⟨h.comp e, ?_⟩
    have := (h'.comp e).lt
    rwa [Category.assoc, hs] at this
  · obtain ⟨rfl, rfl⟩ := a.1.unique ρ (h.comp e)
    exact h'.comp e

variable (ρ X 𝒩 Y) in
include ρ in
theorem isRestriction_tags :
    IsRestriction (tagTotal X 𝒩 Y) (tagStage X 𝒩 Y) (tagBase X 𝒩 Y) (TagRes (Y := Y)) where
  comp S T e a b m h := h.comp e
  ex T w m h := by
    have hU := coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))
    have hle : ∀ {S : C} (e : S ⟶ T),
        𝒩.le.Factors (lift (e ≫ m) ((e ≫ w) ≫ tagStage X 𝒩 Y)) := fun e => by
      rw [Category.assoc]
      exact 𝒩.le_precomp h e
    obtain ⟨b, h₁, h₂⟩ := hU.exists_cases (D := tagTotal X 𝒩 Y) w
      (P₁ := fun S e b => TagRes (e ≫ w) (e ≫ m) b) (P₂ := fun S e b => TagRes (e ≫ w) (e ≫ m) b)
      (fun S S' e d b hb => by simpa only [Category.assoc] using hb.comp d)
      (fun S S' e d b hb => by simpa only [Category.assoc] using hb.comp d)
      (fun S e a ha => ⟨_, tagRes_pending ρ (hle e) fun U d k y hk _ => by
        have hp : d ≫ e ≫ w = pendingArrow (d ≫ a ≫ fst _ _) (d ≫ a ≫ snd _ _) := by
          rw [ha, pendingArrow, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id,
            Category.assoc]
        rw [hp] at hk
        exact hk.degenerate_pending ρ⟩)
      (fun S e a ha => by
        let k : S ⟶ 𝒩.N := a ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _
        let y : S ⟶ Y := a ≫ snd _ _ ≫ fst _ _
        have hw : TagAt (e ≫ w) k y := ⟨a ≫ fst _ _, a ≫ snd _ _ ≫ snd _ _, by
          rw [ha, taggedArrow, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd,
            Category.comp_id, lift_fst_snd, Category.comp_id], Category.assoc _ _ _⟩
        have hP := ((𝒩.isDecidable_lt ρ).pull (lift k (e ≫ m))).isDisjointUnion
        obtain ⟨b, h₁, h₂⟩ := hP.exists_cases (D := tagTotal X 𝒩 Y) (𝟙 S)
          (P₁ := fun U d b => TagRes (d ≫ e ≫ w) (d ≫ e ≫ m) b)
          (P₂ := fun U d b => TagRes (d ≫ e ≫ w) (d ≫ e ≫ m) b)
          (fun U U' d c b hb => by simpa only [Category.assoc] using hb.comp c)
          (fun U U' d c b hb => by simpa only [Category.assoc] using hb.comp c)
          (fun U d c hc => by
            rw [Category.comp_id] at hc
            have hlt : 𝒩.lt.Factors (lift (d ≫ k) (d ≫ e ≫ m)) := by
              rw [← comp_lift, ← holds_pull, hc]
              exact Subobject.factors_comp_arrow c
            obtain ⟨b, hb, hs, hx⟩ := exists_tagAt (d ≫ e ≫ m) ((d ≫ e ≫ w) ≫ tagBase X 𝒩 Y) hlt
              (d ≫ y)
            refine ⟨b, tagRes_tagged ρ ?_ (hw.comp d) hb hs hx⟩
            have := hle (d ≫ e)
            simpa only [Category.assoc] using this)
          (fun U d c hc => by
            rw [Category.comp_id] at hc
            refine ⟨_, tagRes_pending ρ ?_ fun V c' k₁ y₁ hk₁ hlt => ?_⟩
            · have := hle (d ≫ e)
              simpa only [Category.assoc] using this
            · obtain ⟨rfl, rfl⟩ := hk₁.unique ρ ((hw.comp d).comp c')
              have hn : (Truth.neg ρ (pull (lift k (e ≫ m)) 𝒩.lt)).Factors d := by
                rw [hc]
                exact Subobject.factors_comp_arrow c
              refine (Truth.holds_neg _ _).mp hn c' ?_
              rw [holds_pull, comp_lift]
              simpa only [Category.assoc] using hlt)
        refine ⟨b, tagRes_of_cases hP (𝟙 S) (fun U d c hc => ?_) fun U d c hc => ?_⟩
        · exact h₁ d c hc
        · exact h₂ d c hc)
    exact ⟨b, tagRes_of_cases hU w h₁ h₂⟩
  unique T a b c m h h' := tagTotal_ext ρ (h.2.1.trans h'.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm)
    fun S e k y => (h.2.2.2 e k y).trans (h'.2.2.2 e k y).symm
  le T a b m h := h.1
  stage T a b m h := h.2.1
  base T a b m h := h.2.2.1
  refl T a := ⟨𝒩.le_refl _, rfl, rfl, fun S e k y => ⟨fun h => ⟨h, by
    have := h.lt
    rwa [Category.assoc] at this⟩, And.left⟩⟩
  trans T a b c m k h h' := by
    have hle : 𝒩.le.Factors (lift k m) := by
      rw [← h.2.1]
      exact h'.1
    refine ⟨𝒩.le_trans hle h.1, h'.2.1, h'.2.2.1.trans h.2.2.1, fun S e j y => ?_⟩
    rw [h'.2.2.2 e j y, h.2.2.2 e j y]
    exact ⟨fun ⟨⟨h₁, _⟩, h₂⟩ => ⟨h₁, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨⟨h₁, 𝒩.lt_of_lt_of_le h₂ (𝒩.le_precomp hle e)⟩, h₂⟩⟩

end Tags

/-! ## The diagram -/

section Diagram

variable (ρ X 𝒩 Y) in
/-- **The diagram `Q(Y)`**, with `Qₙ = 1 + ({k | k < n} × Y)`. -/
def returnTags : InverseDiagram 𝒩 X := ofRelation (isRestriction_tags ρ X 𝒩 Y)

/-- The element is `(k, y)`. -/
def HasTag (w : T ⟶ (returnTags ρ X 𝒩 Y).total) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) : Prop :=
  TagAt (X := X) (Y := Y) (𝒩 := 𝒩) w k y

/-- The element is the pending symbol. -/
def IsPending (w : T ⟶ (returnTags ρ X 𝒩 Y).total) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y), HasTag (e ≫ w) k y → Truth.Degenerate ρ S

variable (ρ Y) in
/-- `*` at the stage `n` over `x`. -/
def pending (n : T ⟶ 𝒩.N) (x : T ⟶ X) : T ⟶ (returnTags ρ X 𝒩 Y).total :=
  pendingArrow (Y := Y) n x

variable {w w' : T ⟶ (returnTags ρ X 𝒩 Y).total} {k k' m : T ⟶ 𝒩.N} {y y' : T ⟶ Y}

@[simp] theorem pending_stage (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    pending ρ Y n x ≫ (returnTags ρ X 𝒩 Y).stage = n := pendingArrow_stage n x

@[simp] theorem pending_base (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    pending ρ Y n x ≫ (returnTags ρ X 𝒩 Y).base = x := pendingArrow_base n x

theorem isPending_pending (n : T ⟶ 𝒩.N) (x : T ⟶ X) : IsPending (pending ρ Y n x) :=
  fun S e k y h => by
    have h' : TagAt (e ≫ pendingArrow (Y := Y) n x) k y := h
    rw [comp_pendingArrow] at h'
    exact h'.degenerate_pending ρ

theorem HasTag.comp (h : HasTag w k y) (e : S ⟶ T) : HasTag (e ≫ w) (e ≫ k) (e ≫ y) :=
  TagAt.comp h e

theorem HasTag.lt (h : HasTag w k y) : 𝒩.lt.Factors (lift k (w ≫ (returnTags ρ X 𝒩 Y).stage)) :=
  TagAt.lt h

theorem HasTag.unique (h : HasTag w k y) (h' : HasTag w k' y') : k = k' ∧ y = y' :=
  TagAt.unique ρ h h'

variable (ρ) in
theorem exists_hasTag (n : T ⟶ 𝒩.N) (x : T ⟶ X) (h : 𝒩.lt.Factors (lift k n)) (y : T ⟶ Y) :
    ∃ w : T ⟶ (returnTags ρ X 𝒩 Y).total, HasTag w k y ∧
      w ≫ (returnTags ρ X 𝒩 Y).stage = n ∧ w ≫ (returnTags ρ X 𝒩 Y).base = x :=
  exists_tagAt n x h y

theorem hasTag_of_degenerate (h : Truth.Degenerate ρ T) (w : T ⟶ (returnTags ρ X 𝒩 Y).total)
    (k : T ⟶ 𝒩.N) (y : T ⟶ Y) : HasTag w k y := tagAt_of_degenerate h w k y

/-- **An element is determined by its stage, its base point and its tags.** -/
theorem tags_ext (hs : w ≫ (returnTags ρ X 𝒩 Y).stage = w' ≫ (returnTags ρ X 𝒩 Y).stage)
    (hb : w ≫ (returnTags ρ X 𝒩 Y).base = w' ≫ (returnTags ρ X 𝒩 Y).base)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y),
      HasTag (e ≫ w) k y ↔ HasTag (e ≫ w') k y) :
    w = w' := tagTotal_ext ρ hs hb h

theorem HasTag.ext (h : HasTag w k y) (h' : HasTag w' k y)
    (hs : w ≫ (returnTags ρ X 𝒩 Y).stage = w' ≫ (returnTags ρ X 𝒩 Y).stage)
    (hb : w ≫ (returnTags ρ X 𝒩 Y).base = w' ≫ (returnTags ρ X 𝒩 Y).base) : w = w' :=
  TagAt.ext h h' hs hb

theorem IsPending.ext (h : IsPending w) (h' : IsPending w')
    (hs : w ≫ (returnTags ρ X 𝒩 Y).stage = w' ≫ (returnTags ρ X 𝒩 Y).stage)
    (hb : w ≫ (returnTags ρ X 𝒩 Y).base = w' ≫ (returnTags ρ X 𝒩 Y).base) : w = w' :=
  tags_ext hs hb fun S e k y => ⟨fun a => hasTag_of_degenerate (h e k y a) _ _ _,
    fun a => hasTag_of_degenerate (h' e k y a) _ _ _⟩

theorem IsPending.comp (h : IsPending w) (e : S ⟶ T) : IsPending (e ≫ w) := fun U d k y a =>
  h (d ≫ e) k y (by rwa [Category.assoc])

/-- At stage zero every element is pending. -/
theorem isPending_zero (h : w ≫ (returnTags ρ X 𝒩 Y).stage = 𝒩.zeroAt T) : IsPending w :=
  fun S e k y a => by
    have hl := a.lt
    rw [Category.assoc, h, 𝒩.comp_zeroAt] at hl
    exact 𝒩.degenerate_of_lt_zero ρ hl

/-- **Restriction to `m` retains `(k, y)` precisely for `k < m`**, and sends everything else to
`*`. -/
theorem returnTags_res : (returnTags ρ X 𝒩 Y).Res w m w' ↔
    𝒩.le.Factors (lift m (w ≫ (returnTags ρ X 𝒩 Y).stage)) ∧
      w' ≫ (returnTags ρ X 𝒩 Y).stage = m ∧
      w' ≫ (returnTags ρ X 𝒩 Y).base = w ≫ (returnTags ρ X 𝒩 Y).base ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y), HasTag (e ≫ w') k y ↔
        HasTag (e ≫ w) k y ∧ 𝒩.lt.Factors (lift k (e ≫ m)) :=
  ofRelation_res (isRestriction_tags ρ X 𝒩 Y) w m w'

variable (ρ) in
/-- **Case analysis**: an element is `*` or has a tag. -/
theorem tags_cases (w : T ⟶ (returnTags ρ X 𝒩 Y).total) {Γ : C} {R : Subobject Γ} {q : T ⟶ Γ}
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T), IsPending (e ≫ w) → R.Factors (e ≫ q))
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (y : S ⟶ Y), HasTag (e ≫ w) k y →
      R.Factors (e ≫ q)) : R.Factors q := by
  refine (coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))).cases
    (w : T ⟶ tagTotal X 𝒩 Y) (fun S e a ha => h₀ e ?_) fun S e a ha => ?_
  · have hp : e ≫ w = pending ρ Y (a ≫ fst _ _) (a ≫ snd _ _) := by
      refine ha.trans ?_
      change _ = lift _ _ ≫ coprod.inl
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hp]
    exact isPending_pending _ _
  · refine h₁ e (a ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) (a ≫ snd _ _ ≫ fst _ _)
      ⟨a ≫ fst _ _, a ≫ snd _ _ ≫ snd _ _, ha.trans ?_, Category.assoc _ _ _⟩
    rw [taggedArrow, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id,
      lift_fst_snd, Category.comp_id]

end Diagram

/-! ## The isomorphism `θ` -/

section Theta

variable (X 𝒩 Y) in
/-- `(k < n)` gives `(k + 1 < n + 1)`. -/
theorem lt_succ_factors : 𝒩.lt.Factors (lift (𝒩.lt.arrow ≫ fst _ _ ≫ 𝒩.succ)
    (𝒩.lt.arrow ≫ snd _ _ ≫ 𝒩.succ)) := by
  have h : 𝒩.lt.Factors (lift (𝒩.lt.arrow ≫ fst _ _) (𝒩.lt.arrow ≫ snd _ _)) := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
    exact Subobject.factors_self _
  rw [𝒩.lt_iff_succ_le] at h ⊢
  have h' := (𝒩.succ_le_succ_iff _ _).mpr h
  simpa only [Category.assoc] using h'

variable (X 𝒩 Y) in
/-- The tags are incremented, and `*` is fixed. -/
def increment : tagTotal X 𝒩 Y ⟶ tagTotal X 𝒩 Y :=
  coprod.desc (pendingArrow (fst _ _ ≫ 𝒩.succ) (snd _ _))
    (taggedArrow (fst _ _ ≫ 𝒩.lt.factorThru _ (lt_succ_factors 𝒩)) (snd _ _ ≫ fst _ _)
      (snd _ _ ≫ snd _ _))

variable (X 𝒩 Y) in
theorem increment_stage : increment X 𝒩 Y ≫ tagStage X 𝒩 Y = tagStage X 𝒩 Y ≫ 𝒩.succ := by
  apply coprod.hom_ext
  · rw [increment, coprod.inl_desc_assoc, pendingArrow_stage, tagStage, coprod.inl_desc_assoc]
  · rw [increment, coprod.inr_desc_assoc, taggedArrow_stage, tagStage, coprod.inr_desc_assoc,
      Category.assoc, ← Category.assoc (𝒩.lt.factorThru _ _), Subobject.factorThru_arrow, lift_snd,
      Category.assoc, Category.assoc]

variable (X 𝒩 Y) in
theorem increment_base : increment X 𝒩 Y ≫ tagBase X 𝒩 Y = tagBase X 𝒩 Y := by
  apply coprod.hom_ext
  · rw [increment, coprod.inl_desc_assoc, pendingArrow_base, tagBase, coprod.inl_desc]
  · rw [increment, coprod.inr_desc_assoc, taggedArrow_base, tagBase, coprod.inr_desc]

theorem TagAt.increment {w : T ⟶ tagTotal X 𝒩 Y} {k : T ⟶ 𝒩.N} {y : T ⟶ Y} (h : TagAt w k y) :
    TagAt (w ≫ increment X 𝒩 Y) (k ≫ 𝒩.succ) y := by
  obtain ⟨t, x, rfl, rfl⟩ := h
  refine ⟨t ≫ 𝒩.lt.factorThru _ (lt_succ_factors 𝒩), x, ?_, ?_⟩
  · rw [taggedArrow, Category.assoc, InverseDiagram.increment, coprod.inr_desc, comp_taggedArrow,
      lift_fst_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst, lift_snd]
  · rw [Category.assoc, ← Category.assoc (𝒩.lt.factorThru _ _), Subobject.factorThru_arrow,
      lift_fst, Category.assoc, Category.assoc]

variable (ρ) in
include ρ in
/-- The tags of an incremented element. -/
theorem tagAt_increment {w : T ⟶ tagTotal X 𝒩 Y} {k : T ⟶ 𝒩.N} {y : T ⟶ Y} :
    TagAt (w ≫ increment X 𝒩 Y) k y ↔ ∃ j, k = j ≫ 𝒩.succ ∧ TagAt w j y := by
  refine ⟨fun h => ?_, fun ⟨j, e, h⟩ => e ▸ h.increment⟩
  have hU := coprod_isDisjointUnion ρ (𝒩.N ⊗ X) ((𝒩.lt : C) ⊗ (Y ⊗ X))
  -- the predecessor exists on both pieces, and is unique
  have hk : (Subobject.mk 𝒩.succ).Factors k := by
    refine hU.cases w (fun S e a ha => ?_) fun S e a ha => ?_
    · have h' := h.comp e
      rw [← Category.assoc, ha, Category.assoc, InverseDiagram.increment, coprod.inl_desc,
        comp_pendingArrow] at h'
      exact (h'.degenerate_pending ρ).factors _ _
    · have hw : TagAt (e ≫ w) (a ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) (a ≫ snd _ _ ≫ fst _ _) :=
        ⟨a ≫ fst _ _, a ≫ snd _ _ ≫ snd _ _, by
          rw [ha, taggedArrow, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd,
            Category.comp_id, lift_fst_snd, Category.comp_id], Category.assoc _ _ _⟩
      have h' := h.comp e
      rw [← Category.assoc] at h'
      rw [(h'.unique ρ hw.increment).1]
      exact (Subobject.mk_factors_iff _ _).mpr ⟨_, rfl⟩
  obtain ⟨(j : T ⟶ 𝒩.N), (hj : j ≫ 𝒩.succ = k)⟩ := (Subobject.mk_factors_iff _ _).mp hk
  subst hj
  refine ⟨j, rfl, (factors_tagLocus (ρ := ρ) _ _ _).mp (hU.cases w (fun S e a ha => ?_)
    fun S e a ha => ?_)⟩
  · have h' := h.comp e
    rw [← Category.assoc, ha, Category.assoc, InverseDiagram.increment, coprod.inl_desc,
      comp_pendingArrow] at h'
    exact (h'.degenerate_pending ρ).factors _ _
  · have hw : TagAt (e ≫ w) (a ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) (a ≫ snd _ _ ≫ fst _ _) :=
      ⟨a ≫ fst _ _, a ≫ snd _ _ ≫ snd _ _, by
        rw [ha, taggedArrow, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd,
          Category.comp_id, lift_fst_snd, Category.comp_id], Category.assoc _ _ _⟩
    have h' := h.comp e
    rw [← Category.assoc] at h'
    obtain ⟨e₁, e₂⟩ := h'.unique ρ hw.increment
    have e₃ : e ≫ j = a ≫ fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _ := (cancel_mono 𝒩.succ).mp (by
      rw [Category.assoc, e₁])
    rw [comp_lift, comp_lift, factors_tagLocus, e₃, e₂]
    exact hw

variable (ρ) in
include ρ in
/-- Incrementing commutes with restriction. -/
theorem TagRes.increment {w w' : T ⟶ tagTotal X 𝒩 Y} {m : T ⟶ 𝒩.N} (h : TagRes w m w') :
    TagRes (w ≫ increment X 𝒩 Y) (m ≫ 𝒩.succ) (w' ≫ increment X 𝒩 Y) := by
  refine ⟨?_, ?_, ?_, fun S e k y => ?_⟩
  · rw [Category.assoc, increment_stage, ← Category.assoc, 𝒩.succ_le_succ_iff]
    exact h.1
  · rw [Category.assoc, increment_stage, ← Category.assoc, h.2.1]
  · rw [Category.assoc, Category.assoc, increment_base, h.2.2.1]
  · rw [← Category.assoc, ← Category.assoc, tagAt_increment ρ, tagAt_increment ρ]
    have key : ∀ j : S ⟶ 𝒩.N, 𝒩.lt.Factors (lift (j ≫ 𝒩.succ) (e ≫ m ≫ 𝒩.succ)) ↔
        𝒩.lt.Factors (lift j (e ≫ m)) := fun j => by
      rw [𝒩.lt_iff_succ_le, ← Category.assoc e, 𝒩.succ_le_succ_iff, ← 𝒩.lt_iff_succ_le]
    constructor
    · rintro ⟨j, rfl, hj⟩
      obtain ⟨h₁, h₂⟩ := (h.2.2.2 e j y).mp hj
      exact ⟨⟨j, rfl, h₁⟩, (key j).mpr h₂⟩
    · rintro ⟨⟨j, rfl, hj⟩, hl⟩
      exact ⟨j, rfl, (h.2.2.2 e j y).mpr ⟨hj, (key j).mp hl⟩⟩

variable (X 𝒩 Y) in
/-- The direct return: `y` at the stage `n` gives `(0, y)` at the stage `n + 1`. -/
def directReturn : 𝒩.N ⊗ (Y ⊗ X) ⟶ tagTotal X 𝒩 Y :=
  taggedArrow (𝒩.lt.factorThru (lift (𝒩.zeroAt _) (fst _ _ ≫ 𝒩.succ)) (𝒩.zero_lt_succ _))
    (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)

variable (X 𝒩 Y) in
theorem directReturn_stage : directReturn X 𝒩 Y ≫ tagStage X 𝒩 Y = fst _ _ ≫ 𝒩.succ := by
  rw [directReturn, taggedArrow_stage, ← Category.assoc, Subobject.factorThru_arrow, lift_snd]

variable (X 𝒩 Y) in
theorem directReturn_base : directReturn X 𝒩 Y ≫ tagBase X 𝒩 Y = snd _ _ ≫ snd _ _ :=
  taggedArrow_base _ _ _

theorem tagAt_directReturn (a : T ⟶ 𝒩.N ⊗ (Y ⊗ X)) :
    TagAt (a ≫ directReturn X 𝒩 Y) (𝒩.zeroAt T) (a ≫ snd _ _ ≫ fst _ _) := by
  refine ⟨a ≫ 𝒩.lt.factorThru _ (𝒩.zero_lt_succ _), a ≫ snd _ _ ≫ snd _ _,
    comp_taggedArrow _ _ _ _, ?_⟩
  rw [Category.assoc, ← Category.assoc (𝒩.lt.factorThru _ _), Subobject.factorThru_arrow, lift_fst,
    𝒩.comp_zeroAt]

variable (ρ X 𝒩 Y) in
/-- The arrow of `θ` on `X + (N × (Y × X) + Q)`. -/
def thetaArrow : (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).total ⟶
    (returnTags ρ X 𝒩 Y).total :=
  (coprod.desc (pendingArrow (𝒩.zeroAt X) (𝟙 X))
    (coprod.desc (directReturn X 𝒩 Y) (increment X 𝒩 Y)) :
      X ⨿ ((𝒩.N ⊗ (Y ⊗ X)) ⨿ tagTotal X 𝒩 Y) ⟶ tagTotal X 𝒩 Y)

variable (ρ X 𝒩 Y) in
/-- The element `y` of the first summand, at the stage `n + 1`. -/
def nextReturn : (const X 𝒩 Y).total ⟶
    (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).total :=
  (sumInl ρ _ _).arrow ≫ laterSucc ρ _

variable (ρ X 𝒩 Y) in
/-- An element of the second summand, at the stage `n + 1`. -/
def nextTags : (returnTags ρ X 𝒩 Y).total ⟶
    (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).total :=
  (sumInr ρ _ _).arrow ≫ laterSucc ρ _

theorem laterZero_thetaArrow : laterZero ρ _ ≫ thetaArrow ρ X 𝒩 Y =
    pending ρ Y (𝒩.zeroAt X) (𝟙 X) := coprod.inl_desc _ _

theorem nextReturn_thetaArrow : nextReturn ρ X 𝒩 Y ≫ thetaArrow ρ X 𝒩 Y =
    directReturn X 𝒩 Y := by
  change (coprod.inl ≫ coprod.inr) ≫ coprod.desc _ _ = _
  rw [Category.assoc, coprod.inr_desc, coprod.inl_desc]

theorem nextTags_thetaArrow : nextTags ρ X 𝒩 Y ≫ thetaArrow ρ X 𝒩 Y = increment X 𝒩 Y := by
  change (coprod.inr ≫ coprod.inr) ≫ coprod.desc _ _ = _
  rw [Category.assoc, coprod.inr_desc, coprod.inr_desc]

variable (ρ) in
/-- **Case analysis** on `▷(ΔY + Q)`: stage zero, a direct return, or an element of `Q` at the
preceding stage. -/
theorem next_cases (w : T ⟶ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).total)
    {Γ : C} {R : Subobject Γ} {q : T ⟶ Γ}
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), e ≫ w = x ≫ laterZero ρ _ → R.Factors (e ≫ q))
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ (const X 𝒩 Y).total),
      e ≫ w = a ≫ nextReturn ρ X 𝒩 Y → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ (returnTags ρ X 𝒩 Y).total),
      e ≫ w = a ≫ nextTags ρ X 𝒩 Y → R.Factors (e ≫ q)) : R.Factors q := by
  refine (later_isDisjointUnion ρ _).cases w (fun S e a ha => h₀ e a ha) fun S e b hb => ?_
  refine (sum_isDisjointUnion ρ _ _).cases b (fun U d a ha => ?_) fun U d a ha => ?_
  · rw [← Category.assoc]
    refine h₁ (d ≫ e) a ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
    rfl
  · rw [← Category.assoc]
    refine h₂ (d ≫ e) a ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
    rfl

variable (ρ X 𝒩 Y) in
theorem thetaArrow_stage : thetaArrow ρ X 𝒩 Y ≫ (returnTags ρ X 𝒩 Y).stage =
    (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).stage := by
  refine (later_isDisjointUnion ρ _).hom_ext ?_ ((sum_isDisjointUnion ρ _ _).hom_ext ?_ ?_)
  · rw [← Category.assoc, laterZero_thetaArrow, pending_stage]
    exact (coprod.inl_desc _ _).symm
  · have h : nextReturn ρ X 𝒩 Y ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).stage =
        (const X 𝒩 Y).stage ≫ 𝒩.succ := by
      rw [nextReturn, laterSucc_stage, Hom.stage]
    have k : nextReturn ρ X 𝒩 Y ≫ thetaArrow ρ X 𝒩 Y ≫ (returnTags ρ X 𝒩 Y).stage =
        fst _ _ ≫ 𝒩.succ := by
      rw [← Category.assoc, nextReturn_thetaArrow]
      exact directReturn_stage X 𝒩 Y
    simpa only [nextReturn, Category.assoc] using k.trans h.symm
  · have h : nextTags ρ X 𝒩 Y ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).stage =
        (returnTags ρ X 𝒩 Y).stage ≫ 𝒩.succ := by
      rw [nextTags, laterSucc_stage, Hom.stage]
    have k : nextTags ρ X 𝒩 Y ≫ thetaArrow ρ X 𝒩 Y ≫ (returnTags ρ X 𝒩 Y).stage =
        tagStage X 𝒩 Y ≫ 𝒩.succ := by
      rw [← Category.assoc, nextTags_thetaArrow]
      exact increment_stage X 𝒩 Y
    simpa only [nextTags, Category.assoc] using k.trans h.symm

variable (ρ X 𝒩 Y) in
theorem thetaArrow_base : thetaArrow ρ X 𝒩 Y ≫ (returnTags ρ X 𝒩 Y).base =
    (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).base := by
  refine (later_isDisjointUnion ρ _).hom_ext ?_ ((sum_isDisjointUnion ρ _ _).hom_ext ?_ ?_)
  · rw [← Category.assoc, laterZero_thetaArrow, pending_base]
    exact (coprod.inl_desc _ _).symm
  · have h : nextReturn ρ X 𝒩 Y ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).base =
        (const X 𝒩 Y).base := by
      rw [nextReturn, laterSucc_base, Hom.base]
    have k : nextReturn ρ X 𝒩 Y ≫ thetaArrow ρ X 𝒩 Y ≫ (returnTags ρ X 𝒩 Y).base =
        snd _ _ ≫ snd _ _ := by
      rw [← Category.assoc, nextReturn_thetaArrow]
      exact directReturn_base X 𝒩 Y
    simpa only [nextReturn, Category.assoc] using k.trans h.symm
  · have h : nextTags ρ X 𝒩 Y ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).base =
        (returnTags ρ X 𝒩 Y).base := by
      rw [nextTags, laterSucc_base, Hom.base]
    have k : nextTags ρ X 𝒩 Y ≫ thetaArrow ρ X 𝒩 Y ≫ (returnTags ρ X 𝒩 Y).base =
        tagBase X 𝒩 Y := by
      rw [← Category.assoc, nextTags_thetaArrow]
      exact increment_base X 𝒩 Y
    simpa only [nextTags, Category.assoc] using k.trans h.symm

/-- `θ` commutes with restriction. -/
theorem thetaArrow_natural ⦃T : C⦄
    {w w' : T ⟶ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).total} {m : T ⟶ 𝒩.N}
    (h : (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).Res w m w') :
    (returnTags ρ X 𝒩 Y).Res (w ≫ thetaArrow ρ X 𝒩 Y) m (w' ≫ thetaArrow ρ X 𝒩 Y) := by
  have hs : (w' ≫ thetaArrow ρ X 𝒩 Y) ≫ (returnTags ρ X 𝒩 Y).stage = m := by
    rw [Category.assoc, thetaArrow_stage, h.stage]
  rw [← hs, ← factors_resLocus]
  have goal : ∀ {S : C} (e : S ⟶ T), (returnTags ρ X 𝒩 Y).Res (e ≫ w ≫ thetaArrow ρ X 𝒩 Y)
      (e ≫ m) (e ≫ w' ≫ thetaArrow ρ X 𝒩 Y) → (returnTags ρ X 𝒩 Y).resLocus.Factors
        (e ≫ lift (w ≫ thetaArrow ρ X 𝒩 Y) (w' ≫ thetaArrow ρ X 𝒩 Y)) := fun e he => by
    rw [comp_lift, factors_resLocus, Category.assoc e, hs]
    exact he
  -- the restriction to stage zero
  have zero : ∀ {S : C} (e : S ⟶ T), e ≫ m = 𝒩.zeroAt S → (returnTags ρ X 𝒩 Y).Res
      (e ≫ w ≫ thetaArrow ρ X 𝒩 Y) (e ≫ m) (e ≫ w' ≫ thetaArrow ρ X 𝒩 Y) := fun {S} e he => by
    have hr := h.comp e
    obtain ⟨b, hb⟩ := exists_res (A := returnTags ρ X 𝒩 Y) (a := e ≫ w ≫ thetaArrow ρ X 𝒩 Y)
      (m := e ≫ m) (by rw [he]; exact 𝒩.zero_le _)
    have e₁ : e ≫ w' ≫ thetaArrow ρ X 𝒩 Y = b := by
      refine (isPending_zero ?_).ext (isPending_zero ?_) ?_ ?_
      · rw [Category.assoc, hs, he]
      · rw [hb.stage, he]
      · rw [hb.stage, Category.assoc, hs]
      · rw [hb.base, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          thetaArrow_base, h.base]
    rw [e₁]
    exact hb
  refine 𝒩.cases_on ρ m (fun S e he => goal e (zero e he)) fun S e k he => goal e ?_
  have hr := h.comp e
  obtain ⟨n, hn, -⟩ := 𝒩.exists_pred_of_succ_le (i := k) (by rw [← he]; exact hr.le)
  obtain ⟨a, ha, -⟩ := later_succ ρ (w := e ≫ w) hn
  rw [he, ha] at hr
  obtain ⟨b, hb, hb'⟩ := later_res_succ ρ hr
  rw [← Category.assoc, ← Category.assoc, ha, hb', he]
  have hs' : ((b ≫ laterSucc ρ _) ≫ thetaArrow ρ X 𝒩 Y) ≫ (returnTags ρ X 𝒩 Y).stage =
      k ≫ 𝒩.succ := by
    rw [Category.assoc, thetaArrow_stage, laterSucc_stage, hb.stage]
  rw [← hs', ← factors_resLocus]
  have hc := (sum_res ρ a k b).mp hb
  refine (sum_isDisjointUnion ρ _ _).cases a (fun U d c hd => ?_) fun U d c hd => ?_
  · obtain ⟨c', hc', e'⟩ := hc.1 d c hd
    have e₁ : d ≫ (a ≫ laterSucc ρ _) ≫ thetaArrow ρ X 𝒩 Y = c ≫ directReturn X 𝒩 Y := by
      rw [← nextReturn_thetaArrow (ρ := ρ), nextReturn, ← Category.assoc, ← Category.assoc, hd]
      simp only [Category.assoc]
    have e₂ : d ≫ (b ≫ laterSucc ρ _) ≫ thetaArrow ρ X 𝒩 Y = c' ≫ directReturn X 𝒩 Y := by
      rw [← nextReturn_thetaArrow (ρ := ρ), nextReturn, ← Category.assoc, ← Category.assoc, e']
      simp only [Category.assoc]
      rfl
    have hv : c' ≫ snd 𝒩.N (Y ⊗ X) ≫ fst Y X = c ≫ snd 𝒩.N (Y ⊗ X) ≫ fst Y X := const_res_val hc'
    have hst : c' ≫ fst 𝒩.N (Y ⊗ X) = d ≫ k := hc'.stage
    have hba : c' ≫ snd 𝒩.N (Y ⊗ X) ≫ snd Y X = c ≫ snd 𝒩.N (Y ⊗ X) ≫ snd Y X := hc'.base
    have hle : 𝒩.le.Factors (lift (d ≫ k) (c ≫ fst 𝒩.N (Y ⊗ X))) := hc'.le
    rw [comp_lift, factors_resLocus, e₁, e₂]
    refine (ofRelation_res (isRestriction_tags ρ X 𝒩 Y) _ _ _).mpr ?_
    have t := tagAt_directReturn c'
    rw [hv] at t
    refine tagRes_tagged ρ ?_ (tagAt_directReturn c) t rfl ?_
    · change 𝒩.le.Factors (lift ((c' ≫ directReturn X 𝒩 Y) ≫ tagStage X 𝒩 Y)
        ((c ≫ directReturn X 𝒩 Y) ≫ tagStage X 𝒩 Y))
      rw [Category.assoc, Category.assoc, directReturn_stage, ← Category.assoc, ← Category.assoc,
        𝒩.succ_le_succ_iff, hst]
      exact hle
    · rw [Category.assoc, Category.assoc, directReturn_base]
      exact hba
  · obtain ⟨c', hc', e'⟩ := hc.2 d c hd
    have e₁ : d ≫ (a ≫ laterSucc ρ _) ≫ thetaArrow ρ X 𝒩 Y = c ≫ increment X 𝒩 Y := by
      rw [← nextTags_thetaArrow (ρ := ρ), nextTags, ← Category.assoc, ← Category.assoc, hd]
      simp only [Category.assoc]
    have e₂ : d ≫ (b ≫ laterSucc ρ _) ≫ thetaArrow ρ X 𝒩 Y = c' ≫ increment X 𝒩 Y := by
      rw [← nextTags_thetaArrow (ρ := ρ), nextTags, ← Category.assoc, ← Category.assoc, e']
      simp only [Category.assoc]
      rfl
    rw [comp_lift, factors_resLocus, e₁, e₂]
    refine (ofRelation_res (isRestriction_tags ρ X 𝒩 Y) _ _ _).mpr ?_
    have t := ((ofRelation_res (isRestriction_tags ρ X 𝒩 Y) c (d ≫ k) c').mp hc').increment ρ
    have e₃ : (c' ≫ increment X 𝒩 Y) ≫ tagStage X 𝒩 Y = (d ≫ k) ≫ 𝒩.succ := t.2.1
    change TagRes _ ((c' ≫ increment X 𝒩 Y) ≫ tagStage X 𝒩 Y) _
    rw [e₃]
    exact t

variable (ρ X 𝒩 Y) in
/-- The morphism `θ : ▷(ΔY + Q) → Q`. -/
def thetaHom : later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)) ⟶ returnTags ρ X 𝒩 Y where
  arrow := thetaArrow ρ X 𝒩 Y
  stage := thetaArrow_stage ρ X 𝒩 Y
  base := thetaArrow_base ρ X 𝒩 Y
  natural _ _ _ _ h := thetaArrow_natural h

theorem hasTag_nextReturn (a : T ⟶ (const X 𝒩 Y).total) :
    HasTag ((a ≫ nextReturn ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) (𝒩.zeroAt T)
      (a ≫ constVal X 𝒩 Y) := by
  rw [Category.assoc, nextReturn_thetaArrow]
  exact tagAt_directReturn (a : T ⟶ 𝒩.N ⊗ (Y ⊗ X))

/-- The tags of the image of an element of `Q` are its tags, incremented. -/
theorem hasTag_nextTags (a : T ⟶ (returnTags ρ X 𝒩 Y).total) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    HasTag ((a ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) k y ↔
      ∃ j, k = j ≫ 𝒩.succ ∧ HasTag a j y := by
  rw [Category.assoc, nextTags_thetaArrow]
  exact tagAt_increment ρ

theorem isPending_nextTags {a : T ⟶ (returnTags ρ X 𝒩 Y).total} (h : IsPending a) :
    IsPending ((a ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) := fun S e k y hk => by
  rw [← Category.assoc, ← Category.assoc, hasTag_nextTags] at hk
  obtain ⟨j, -, hj⟩ := hk
  exact h e j y hj

variable (ρ X 𝒩 Y) in
instance mono_thetaArrow : Mono (thetaArrow ρ X 𝒩 Y) where
  right_cancellation {T} w w' hw := by
    have hs : w ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).stage =
        w' ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).stage := by
      rw [← thetaArrow_stage, ← Category.assoc, hw, Category.assoc]
    have hb : w ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).base =
        w' ≫ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).base := by
      rw [← thetaArrow_base, ← Category.assoc, hw, Category.assoc]
    refine 𝒩.hom_ext_on ρ (w ≫ (later ρ _).stage) (fun S e he => ?_) fun S e n he => ?_
    · have h₁ : (e ≫ w) ≫ (later ρ _).stage = 𝒩.zeroAt S := by rw [Category.assoc, he]
      have h₂ : (e ≫ w') ≫ (later ρ _).stage = 𝒩.zeroAt S := by rw [Category.assoc, ← hs, he]
      rw [later_zero ρ h₁, later_zero ρ h₂, Category.assoc e w, Category.assoc e w', hb]
    · obtain ⟨a, ha, has⟩ := later_succ ρ (w := e ≫ w) (n := n) (by rw [Category.assoc, he])
      obtain ⟨a', ha', has'⟩ := later_succ ρ (w := e ≫ w') (n := n)
        (by rw [Category.assoc, ← hs, he])
      have hw' : (e ≫ w) ≫ thetaArrow ρ X 𝒩 Y = (e ≫ w') ≫ thetaArrow ρ X 𝒩 Y := by
        rw [Category.assoc, hw, Category.assoc]
      have hsa : ∀ {V : C} (d : V ⟶ S), (d ≫ a) ≫ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).stage =
          (d ≫ a') ≫ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).stage := fun d => by
        rw [Category.assoc, Category.assoc, has, has']
      have hb' : a ≫ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).base =
          a' ≫ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).base := by
        refine (laterSucc_base ρ a).symm.trans (Eq.trans ?_ (laterSucc_base ρ a'))
        rw [← ha, ← ha', Category.assoc, Category.assoc, hb]
      have hba : ∀ {V : C} (d : V ⟶ S), (d ≫ a) ≫ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).base =
          (d ≫ a') ≫ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).base := fun d => by
        rw [Category.assoc, Category.assoc, hb']
      rw [ha, ha'] at hw' ⊢
      refine congrArg (· ≫ laterSucc ρ _) ?_
      have U := sum_isDisjointUnion ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)
      -- a direct return is not an element of `Q`
      have dis : ∀ {V : C} (d : V ⟶ S) (c : V ⟶ (const X 𝒩 Y).total)
          (c' : V ⟶ (returnTags ρ X 𝒩 Y).total),
          (c ≫ nextReturn ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y =
            (c' ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y → Truth.Degenerate ρ V :=
        fun d c c' hcc => by
          have t := hasTag_nextReturn (ρ := ρ) c
          rw [hcc, hasTag_nextTags] at t
          obtain ⟨j, hj, -⟩ := t
          exact 𝒩.degenerate_of_zero_eq_succ ρ hj
      have eqn : ∀ {V : C} (d : V ⟶ S), (d ≫ a) ≫ laterSucc ρ _ ≫ thetaArrow ρ X 𝒩 Y =
          (d ≫ a') ≫ laterSucc ρ _ ≫ thetaArrow ρ X 𝒩 Y := fun d => by
        simpa only [Category.assoc] using congrArg (d ≫ ·) hw'
      refine U.hom_ext_cases a (fun V d c hc => ?_) fun V d c hc => ?_
      · refine U.hom_ext_cases (d ≫ a') (fun W g c' hc' => ?_) fun W g c' hc' => ?_
        · have k := eqn (g ≫ d)
          have h₁ : (g ≫ d) ≫ a = (g ≫ c) ≫ (sumInl ρ _ _).arrow := by
            rw [Category.assoc, hc, Category.assoc]
          have h₂ : (g ≫ d) ≫ a' = c' ≫ (sumInl ρ _ _).arrow := by rw [Category.assoc, hc']
          have t₁ := hasTag_nextReturn (ρ := ρ) (g ≫ c)
          have t₂ := hasTag_nextReturn (ρ := ρ) c'
          have k' : ((g ≫ c) ≫ nextReturn ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y =
              (c' ≫ nextReturn ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y := by
            rw [h₁, h₂] at k
            simpa only [nextReturn, Category.assoc] using k
          rw [k'] at t₁
          have hv := (t₁.unique t₂).2
          rw [← Category.assoc, ← Category.assoc, h₁, h₂]
          refine congrArg (· ≫ (sumInl ρ _ _).arrow) (const_ext ?_ ?_ hv)
          · rw [← (sumInl ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).stage, ← Category.assoc,
              ← Category.assoc, ← h₁, ← h₂]
            exact hsa _
          · rw [← (sumInl ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).base, ← Category.assoc,
              ← Category.assoc, ← h₁, ← h₂]
            exact hba _
        · refine eq_of_degenerate (dis (g ≫ d) (g ≫ c) c' ?_) _ _
          have k := eqn (g ≫ d)
          rw [Category.assoc g d a, hc, Category.assoc g d a', hc'] at k
          simpa only [nextReturn, nextTags, Category.assoc] using k
      · refine U.hom_ext_cases (d ≫ a') (fun W g c' hc' => ?_) fun W g c' hc' => ?_
        · refine eq_of_degenerate (dis (g ≫ d) c' (g ≫ c) ?_) _ _
          have k := eqn (g ≫ d)
          rw [Category.assoc g d a, hc, Category.assoc g d a', hc'] at k
          simpa only [nextReturn, nextTags, Category.assoc] using k.symm
        · have k := eqn (g ≫ d)
          have h₁ : (g ≫ d) ≫ a = (g ≫ c) ≫ (sumInr ρ _ _).arrow := by
            rw [Category.assoc, hc, Category.assoc]
          have h₂ : (g ≫ d) ≫ a' = c' ≫ (sumInr ρ _ _).arrow := by rw [Category.assoc, hc']
          have k' : ((g ≫ c) ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y =
              (c' ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y := by
            rw [h₁, h₂] at k
            simpa only [nextTags, Category.assoc] using k
          rw [← Category.assoc, ← Category.assoc, h₁, h₂]
          refine congrArg (· ≫ (sumInr ρ _ _).arrow) (tags_ext ?_ ?_ fun R r j y => ?_)
          · rw [← (sumInr ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).stage, ← Category.assoc,
              ← Category.assoc, ← h₁, ← h₂]
            exact hsa _
          · rw [← (sumInr ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)).base, ← Category.assoc,
              ← Category.assoc, ← h₁, ← h₂]
            exact hba _
          · have aux : ∀ c : W ⟶ (returnTags ρ X 𝒩 Y).total, HasTag (r ≫ c) j y ↔
                HasTag (r ≫ (c ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) (j ≫ 𝒩.succ) y :=
              fun c => by
                rw [← Category.assoc, ← Category.assoc, hasTag_nextTags]
                exact ⟨fun h => ⟨j, rfl, h⟩, fun ⟨i, hi, h⟩ => by
                  rwa [(cancel_mono 𝒩.succ).mp hi]⟩
            rw [aux, aux, k']

theorem nextTags_stage (a : T ⟶ (returnTags ρ X 𝒩 Y).total) :
    ((a ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) ≫ (returnTags ρ X 𝒩 Y).stage =
      (a ≫ (returnTags ρ X 𝒩 Y).stage) ≫ 𝒩.succ := by
  rw [Category.assoc a, nextTags_thetaArrow, Category.assoc, Category.assoc]
  exact congrArg (a ≫ ·) (increment_stage X 𝒩 Y)

theorem nextTags_base (a : T ⟶ (returnTags ρ X 𝒩 Y).total) :
    ((a ≫ nextTags ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) ≫ (returnTags ρ X 𝒩 Y).base =
      a ≫ (returnTags ρ X 𝒩 Y).base := by
  rw [Category.assoc a, nextTags_thetaArrow, Category.assoc]
  exact congrArg (a ≫ ·) (increment_base X 𝒩 Y)

theorem nextReturn_stage (a : T ⟶ (const X 𝒩 Y).total) :
    ((a ≫ nextReturn ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) ≫ (returnTags ρ X 𝒩 Y).stage =
      (a ≫ (const X 𝒩 Y).stage) ≫ 𝒩.succ := by
  rw [Category.assoc a, nextReturn_thetaArrow, Category.assoc, Category.assoc]
  exact congrArg (a ≫ ·) (directReturn_stage X 𝒩 Y)

theorem nextReturn_base (a : T ⟶ (const X 𝒩 Y).total) :
    ((a ≫ nextReturn ρ X 𝒩 Y) ≫ thetaArrow ρ X 𝒩 Y) ≫ (returnTags ρ X 𝒩 Y).base =
      a ≫ (const X 𝒩 Y).base := by
  rw [Category.assoc a, nextReturn_thetaArrow, Category.assoc]
  exact congrArg (a ≫ ·) (directReturn_base X 𝒩 Y)

variable (ρ X 𝒩 Y) in
theorem thetaArrow_factors :
    (Subobject.mk (thetaArrow ρ X 𝒩 Y)).Factors (𝟙 (returnTags ρ X 𝒩 Y).total) := by
  have fac : ∀ {S : C} (w : S ⟶ (returnTags ρ X 𝒩 Y).total)
      (v : S ⟶ (later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y))).total),
      w = v ≫ thetaArrow ρ X 𝒩 Y → (Subobject.mk (thetaArrow ρ X 𝒩 Y)).Factors (w ≫ 𝟙 _) :=
    fun w v h => (Subobject.mk_factors_iff _ _).mpr ⟨v, by rw [Category.comp_id, h]; rfl⟩
  refine 𝒩.cases_on ρ (returnTags ρ X 𝒩 Y).stage (fun S e he => ?_) fun S e n he => ?_
  · refine fac e ((e ≫ (returnTags ρ X 𝒩 Y).base) ≫ laterZero ρ _) ?_
    refine (isPending_zero he).ext (isPending_zero ?_) ?_ ?_
    · rw [Category.assoc, thetaArrow_stage, laterZero_stage]
    · rw [he, Category.assoc, thetaArrow_stage, laterZero_stage]
    · rw [Category.assoc, thetaArrow_base, laterZero_base]
  · have hx : ∀ {V : C} (d : V ⟶ S), (d ≫ e) ≫ (returnTags ρ X 𝒩 Y).stage = (d ≫ n) ≫ 𝒩.succ :=
      fun d => by rw [Category.assoc, he, Category.assoc]
    refine tags_cases ρ e (fun V d hd => ?_) fun V d k y hd => ?_
    · rw [← Category.assoc]
      refine fac (d ≫ e) (pending ρ Y (d ≫ n) ((d ≫ e) ≫ (returnTags ρ X 𝒩 Y).base) ≫
        nextTags ρ X 𝒩 Y) (hd.ext (isPending_nextTags (isPending_pending _ _)) ?_ ?_)
      · rw [hx, nextTags_stage, pending_stage]
      · rw [nextTags_base, pending_base]
    · rw [← Category.assoc]
      have hl := hd.lt
      rw [hx] at hl
      refine 𝒩.cases_on ρ k (fun W g hg => ?_) fun W g j hg => ?_
      · rw [← Category.assoc]
        have t := hd.comp g
        rw [hg] at t
        have t' := hasTag_nextReturn (ρ := ρ) (constElement (g ≫ d ≫ n)
          ((g ≫ d ≫ e) ≫ (returnTags ρ X 𝒩 Y).base) (g ≫ y))
        rw [constElement_val] at t'
        refine fac (g ≫ d ≫ e) _ (t.ext t' ?_ ?_)
        · rw [nextReturn_stage, constElement_stage, Category.assoc, hx]
          simp only [Category.assoc]
        · rw [nextReturn_base, constElement_base]
      · rw [← Category.assoc]
        have t := hd.comp g
        rw [hg] at t
        have hl' : 𝒩.lt.Factors (lift j (g ≫ d ≫ n)) := by
          have q := holds_precomp hl g
          rw [comp_lift, hg, 𝒩.lt_iff_succ_le, ← Category.assoc g, 𝒩.succ_le_succ_iff,
            ← 𝒩.lt_iff_succ_le] at q
          exact q
        obtain ⟨b, hb, hbs, hbb⟩ := exists_hasTag ρ (g ≫ d ≫ n)
          ((g ≫ d ≫ e) ≫ (returnTags ρ X 𝒩 Y).base) hl' (g ≫ y)
        refine fac (g ≫ d ≫ e) (b ≫ nextTags ρ X 𝒩 Y)
          (t.ext ((hasTag_nextTags b _ _).mpr ⟨j, rfl, hb⟩) ?_ ?_)
        · rw [nextTags_stage, hbs, Category.assoc, hx]
          simp only [Category.assoc]
        · rw [nextTags_base, hbb]

variable (ρ X 𝒩 Y) in
/-- **The isomorphism `θ : ▷(ΔY + Q) ≅ Q`.** -/
def theta : later ρ (sum ρ (const X 𝒩 Y) (returnTags ρ X 𝒩 Y)) ≅ returnTags ρ X 𝒩 Y :=
  haveI : Mono (thetaHom ρ X 𝒩 Y).arrow := mono_thetaArrow ρ X 𝒩 Y
  isoOfMono (thetaHom ρ X 𝒩 Y) (thetaArrow_factors ρ X 𝒩 Y)

theorem theta_hom_arrow : (theta ρ X 𝒩 Y).hom.arrow = thetaArrow ρ X 𝒩 Y := rfl

/-- `θ_{n+1}` sends `y` in the first summand to `(0, y)`. -/
theorem theta_return (a : T ⟶ (const X 𝒩 Y).total) :
    HasTag ((a ≫ nextReturn ρ X 𝒩 Y) ≫ (theta ρ X 𝒩 Y).hom.arrow) (𝒩.zeroAt T)
      (a ≫ constVal X 𝒩 Y) := hasTag_nextReturn a

/-- `θ_{n+1}` increments the tags in the second summand, and fixes `*`. -/
theorem theta_continue (a : T ⟶ (returnTags ρ X 𝒩 Y).total) (k : T ⟶ 𝒩.N) (y : T ⟶ Y) :
    HasTag ((a ≫ nextTags ρ X 𝒩 Y) ≫ (theta ρ X 𝒩 Y).hom.arrow) k y ↔
      ∃ j, k = j ≫ 𝒩.succ ∧ HasTag a j y := hasTag_nextTags a k y

end Theta

end InverseDiagram

end EffectiveDomainTheory
