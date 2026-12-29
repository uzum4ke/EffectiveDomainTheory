import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSums

/-!
# Inverse diagrams with an extent (§34.7)

The stages of a running process are subobjects of the object of states. An inverse diagram `A` over
`X` *has extent* `P ⊆ N × X` (`InverseDiagram.HasExtent`) when an element of `A` is determined by
its stage and its base point, and there is one over `(n, x)` exactly when `P(n, x)`.

* A morphism into a diagram with an extent is unique (`HasExtent.hom_unique`), and two diagrams with
  the same extent are isomorphic by a unique isomorphism (`HasExtent.iso`,
  `HasExtent.existsUnique_iso`).
* A predicate `P(n, x)` which is inherited by smaller stages is the extent of the diagram
  `InverseDiagram.ofExtent P`, whose total object is `P`.
* Extents are stable under substitution in the base (`HasExtent.baseChange`), and `▷` shifts them by
  one stage (`HasExtent.later`).
* To show that the elements of a diagram are determined by their stage and base point it suffices to
  argue by induction on the stage (`InverseDiagram.ext_of_induction`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X X' : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-- **`A` has extent `P ⊆ N × X`**: an element of `A` is determined by its stage and base point, and
there is one over `(n, x)` exactly when `P(n, x)`. -/
structure HasExtent (A : InverseDiagram 𝒩 X) (P : Subobject (𝒩.N ⊗ X)) : Prop where
  /-- Elements are determined by their stage and base point. -/
  ext : ∀ ⦃T : C⦄ {a b : T ⟶ A.total}, a ≫ A.stage = b ≫ A.stage →
    a ≫ A.base = b ≫ A.base → a = b
  /-- `P(n, x)` says that there is an element over `(n, x)`. -/
  factors_iff : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X),
    P.Factors (lift n x) ↔ ∃ a : T ⟶ A.total, a ≫ A.stage = n ∧ a ≫ A.base = x

variable {A B : InverseDiagram 𝒩 X} {P Q : Subobject (𝒩.N ⊗ X)}

omit [Regular C] [MonoidalClosed C] in
/-- The predicate `P(n, x)` on a pair. -/
theorem factors_pair (P : Subobject (𝒩.N ⊗ X)) (z : T ⟶ 𝒩.N ⊗ X) :
    P.Factors z ↔ P.Factors (lift (z ≫ fst _ _) (z ≫ snd _ _)) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]

omit [Regular C] [MonoidalClosed C] in
/-- Two predicates on `N × X` agree when they have the same instances. -/
theorem subobject_ext (h : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X),
    P.Factors (lift n x) ↔ Q.Factors (lift n x)) : P = Q :=
  le_antisymm
    (le_iff_holds.mpr fun _ z hz =>
      (factors_pair Q z).mpr ((h _ _).mp ((factors_pair P z).mp hz)))
    (le_iff_holds.mpr fun _ z hz =>
      (factors_pair P z).mpr ((h _ _).mpr ((factors_pair Q z).mp hz)))

theorem inv_hom_apply (e : A ≅ B) (b : T ⟶ B.total) :
    (b ≫ Hom.arrow e.inv) ≫ Hom.arrow e.hom = b := by
  have h : Hom.arrow e.inv ≫ Hom.arrow e.hom = 𝟙 B.total := congrArg Hom.arrow e.inv_hom_id
  rw [Category.assoc, h, Category.comp_id]

theorem hom_inv_apply (e : A ≅ B) (a : T ⟶ A.total) :
    (a ≫ Hom.arrow e.hom) ≫ Hom.arrow e.inv = a := inv_hom_apply e.symm a

/-- Elements determined by stage and base point have an extent. -/
theorem exists_extent (h : ∀ ⦃T : C⦄ {a b : T ⟶ A.total}, a ≫ A.stage = b ≫ A.stage →
    a ≫ A.base = b ≫ A.base → a = b) : ∃ P, HasExtent A P := by
  have : Mono (lift A.stage A.base) := ⟨fun {_} a b hab => h
    (by rw [← lift_fst A.stage A.base, ← Category.assoc, hab, Category.assoc])
    (by rw [← lift_snd A.stage A.base, ← Category.assoc, hab, Category.assoc])⟩
  refine ⟨Subobject.mk (lift A.stage A.base), h, fun T n x => ?_⟩
  rw [Subobject.mk_factors_iff]
  constructor
  · rintro ⟨a, ha⟩
    have ha' : a ≫ lift A.stage A.base = lift n x := ha
    refine ⟨a, ?_, ?_⟩
    · rw [← lift_fst A.stage A.base, ← Category.assoc, ha', lift_fst]
    · rw [← lift_snd A.stage A.base, ← Category.assoc, ha', lift_snd]
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a, comp_lift _ _ _⟩

namespace HasExtent

theorem factors (h : HasExtent A P) (a : T ⟶ A.total) :
    P.Factors (lift (a ≫ A.stage) (a ≫ A.base)) := (h.factors_iff _ _).mpr ⟨a, rfl, rfl⟩

theorem factors_self (h : HasExtent A P) : P.Factors (lift A.stage A.base) :=
  (h.factors_iff _ _).mpr ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

/-- The extent is determined by the diagram. -/
theorem unique (h : HasExtent A P) (h' : HasExtent A Q) : P = Q :=
  subobject_ext fun _ n x => (h.factors_iff n x).trans (h'.factors_iff n x).symm

/-- The restriction of the element over `(n, x)` to `m ≤ n` is the element over `(m, x)`. -/
theorem res_iff (h : HasExtent A P) {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N} : A.Res a m b ↔
    𝒩.le.Factors (lift m (a ≫ A.stage)) ∧ b ≫ A.stage = m ∧ b ≫ A.base = a ≫ A.base := by
  refine ⟨fun r => ⟨r.le, r.stage, r.base⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  obtain ⟨c, hc⟩ := exists_res h₁
  rwa [h.ext (h₂.trans hc.stage.symm) (h₃.trans hc.base.symm)]

/-- An extent is inherited by smaller stages. -/
theorem closed (h : HasExtent A P) {n m : T ⟶ 𝒩.N} {x : T ⟶ X} (hp : P.Factors (lift n x))
    (hm : 𝒩.le.Factors (lift m n)) : P.Factors (lift m x) := by
  obtain ⟨a, rfl, rfl⟩ := (h.factors_iff n x).mp hp
  obtain ⟨b, hb⟩ := exists_res hm
  exact (h.factors_iff _ _).mpr ⟨b, hb.stage, hb.base⟩

/-- A morphism into a diagram with an extent is unique. -/
theorem hom_unique (h : HasExtent B Q) (f g : A ⟶ B) : f = g :=
  hom_ext (h.ext (f.stage.trans g.stage.symm) (f.base.trans g.base.symm))

/-- The morphism into a diagram with extent `Q` from a diagram whose elements lie over `Q`. -/
def hom (h : HasExtent B Q) (k : Q.Factors (lift A.stage A.base)) : A ⟶ B where
  arrow := ((h.factors_iff _ _).mp k).choose
  stage := ((h.factors_iff _ _).mp k).choose_spec.1
  base := ((h.factors_iff _ _).mp k).choose_spec.2
  natural T a b m r := by
    have h₁ := ((h.factors_iff _ _).mp k).choose_spec.1
    have h₂ := ((h.factors_iff _ _).mp k).choose_spec.2
    refine h.res_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact r.le
    · rw [Category.assoc, h₁, r.stage]
    · rw [Category.assoc, Category.assoc, h₂, r.base]

/-- **Two diagrams with the same extent are isomorphic.** -/
def iso (h : HasExtent A P) (h' : HasExtent B P) : A ≅ B where
  hom := h'.hom h.factors_self
  inv := h.hom h'.factors_self
  hom_inv_id := h.hom_unique _ _
  inv_hom_id := h'.hom_unique _ _

/-- The isomorphism between two diagrams with the same extent is unique. -/
theorem existsUnique_iso (h : HasExtent A P) (h' : HasExtent B P) : ∃! _ : A ≅ B, True :=
  ⟨h.iso h', trivial, fun _ _ => Iso.ext (h'.hom_unique _ _)⟩

/-- Extents are invariant under isomorphism. -/
theorem of_iso (h : HasExtent A P) (e : A ≅ B) : HasExtent B P where
  ext T a b h₁ h₂ := by
    have k : a ≫ Hom.arrow e.inv = b ≫ Hom.arrow e.inv := h.ext
      (by rw [stage_comp, stage_comp, h₁]) (by rw [base_comp, base_comp, h₂])
    rw [← inv_hom_apply e a, k, inv_hom_apply]
  factors_iff T n x := by
    refine (h.factors_iff n x).trans ⟨fun ⟨a, h₁, h₂⟩ => ⟨a ≫ Hom.arrow e.hom, ?_, ?_⟩,
      fun ⟨b, h₁, h₂⟩ => ⟨b ≫ Hom.arrow e.inv, ?_, ?_⟩⟩
    · rw [stage_comp, h₁]
    · rw [base_comp, h₂]
    · rw [stage_comp, h₁]
    · rw [base_comp, h₂]

/-- **Extents under substitution in the base**: `u*A` has extent `{(n, x') | P(n, u x')}`. -/
theorem baseChange (h : HasExtent A P) (u : X' ⟶ X) :
    HasExtent (InverseDiagram.baseChange u A) (pull (𝒩.N ◁ u) P) where
  ext T a b h₁ h₂ := by
    refine baseChange_hom_ext u (h.ext ?_ ?_) h₂
    · rw [Category.assoc, Category.assoc, baseProj_stage, h₁]
    · rw [Category.assoc, Category.assoc, baseProj_base, ← Category.assoc, h₂, Category.assoc]
  factors_iff T n x := by
    rw [holds_pull, lift_whiskerLeft, h.factors_iff]
    constructor
    · rintro ⟨a, h₁, h₂⟩
      exact ⟨baseLift u a x h₂, by rw [baseLift_stage, h₁], baseLift_base _ _ _ _⟩
    · rintro ⟨w, h₁, h₂⟩
      refine ⟨w ≫ baseProj u A, ?_, ?_⟩
      · rw [Category.assoc, baseProj_stage, h₁]
      · rw [Category.assoc, baseProj_base, ← Category.assoc, h₂]

end HasExtent

/-! ## The diagram of a predicate -/

section OfExtent

/-- Restriction in the diagram of a predicate: `(n, x)|ₘ = (m, x)`. -/
def ExtentRes (P : Subobject (𝒩.N ⊗ X)) ⦃T : C⦄ (a : T ⟶ (P : C)) (m : T ⟶ 𝒩.N)
    (b : T ⟶ (P : C)) : Prop :=
  𝒩.le.Factors (lift m (a ≫ P.arrow ≫ fst _ _)) ∧ b ≫ P.arrow ≫ fst _ _ = m ∧
    b ≫ P.arrow ≫ snd _ _ = a ≫ P.arrow ≫ snd _ _

omit [Regular C] [MonoidalClosed C] in
theorem extent_hom_ext {a b : T ⟶ (P : C)}
    (h₁ : a ≫ P.arrow ≫ fst _ _ = b ≫ P.arrow ≫ fst _ _)
    (h₂ : a ≫ P.arrow ≫ snd _ _ = b ≫ P.arrow ≫ snd _ _) : a = b := by
  rw [← cancel_mono P.arrow]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁]
  · rw [Category.assoc, Category.assoc, h₂]

omit [Regular C] [MonoidalClosed C] in
theorem exists_extent_lift {n : T ⟶ 𝒩.N} {x : T ⟶ X} (h : P.Factors (lift n x)) :
    ∃ a : T ⟶ (P : C), a ≫ P.arrow ≫ fst _ _ = n ∧ a ≫ P.arrow ≫ snd _ _ = x :=
  ⟨P.factorThru _ h, by rw [← Category.assoc, Subobject.factorThru_arrow, lift_fst],
    by rw [← Category.assoc, Subobject.factorThru_arrow, lift_snd]⟩

omit [Regular C] [MonoidalClosed C] in
theorem factors_extent_arrow (a : T ⟶ (P : C)) :
    P.Factors (lift (a ≫ P.arrow ≫ fst _ _) (a ≫ P.arrow ≫ snd _ _)) := by
  rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_comp_arrow a

theorem isRestriction_extent
    (hP : ∀ ⦃T : C⦄ {n m : T ⟶ 𝒩.N} {x : T ⟶ X}, P.Factors (lift n x) →
      𝒩.le.Factors (lift m n) → P.Factors (lift m x)) :
    IsRestriction (P : C) (P.arrow ≫ fst _ _) (P.arrow ≫ snd _ _) (ExtentRes P) where
  comp S T e a b m h := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc]
      exact 𝒩.le_precomp h.1 e
    · rw [Category.assoc, h.2.1]
    · rw [Category.assoc, Category.assoc, h.2.2]
  ex T a m h := by
    obtain ⟨b, h₁, h₂⟩ := exists_extent_lift (hP (factors_extent_arrow a) h)
    exact ⟨b, h, h₁, h₂⟩
  unique T a b c m h h' := extent_hom_ext (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)
  le T a b m h := h.1
  stage T a b m h := h.2.1
  base T a b m h := h.2.2
  refl T a := ⟨𝒩.le_refl _, rfl, rfl⟩
  trans T a b c m k h h' := by
    have h₁ := h'.1
    rw [h.2.1] at h₁
    exact ⟨𝒩.le_trans h₁ h.1, h'.2.1, h'.2.2.trans h.2.2⟩

variable (P) in
/-- **The diagram of a predicate** `P(n, x)` which is inherited by smaller stages. -/
def ofExtent (hP : ∀ ⦃T : C⦄ {n m : T ⟶ 𝒩.N} {x : T ⟶ X}, P.Factors (lift n x) →
    𝒩.le.Factors (lift m n) → P.Factors (lift m x)) : InverseDiagram 𝒩 X :=
  ofRelation (isRestriction_extent hP)

/-- The diagram of `P` has extent `P`. -/
theorem ofExtent_hasExtent (hP : ∀ ⦃T : C⦄ {n m : T ⟶ 𝒩.N} {x : T ⟶ X}, P.Factors (lift n x) →
    𝒩.le.Factors (lift m n) → P.Factors (lift m x)) : HasExtent (ofExtent P hP) P where
  ext _ _ _ h₁ h₂ := extent_hom_ext h₁ h₂
  factors_iff T n x := by
    refine ⟨exists_extent_lift, ?_⟩
    rintro ⟨a, h₁, h₂⟩
    have k : P.Factors (lift (a ≫ P.arrow ≫ fst _ _) (a ≫ P.arrow ≫ snd _ _)) :=
      factors_extent_arrow a
    have e₁ : a ≫ P.arrow ≫ fst _ _ = n := h₁
    have e₂ : a ≫ P.arrow ≫ snd _ _ = x := h₂
    rwa [e₁, e₂] at k

end OfExtent

/-! ## Induction on the stage -/

section Induction

include ρ in
/-- Elements are determined by their stage and base point if this holds at stage zero, and at stage
`n + 1` whenever it holds at stage `n` in all contexts. -/
theorem ext_of_induction (A : InverseDiagram 𝒩 X)
    (h0 : ∀ ⦃T : C⦄ (a b : T ⟶ A.total), a ≫ A.stage = 𝒩.zeroAt T → b ≫ A.stage = 𝒩.zeroAt T →
      a ≫ A.base = b ≫ A.base → a = b)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (a b : S ⟶ A.total), a ≫ A.stage = e ≫ n → b ≫ A.stage = e ≫ n →
        a ≫ A.base = b ≫ A.base → a = b) →
      ∀ a b : T ⟶ A.total, a ≫ A.stage = n ≫ 𝒩.succ → b ≫ A.stage = n ≫ 𝒩.succ →
        a ≫ A.base = b ≫ A.base → a = b)
    ⦃T : C⦄ {a b : T ⟶ A.total} (h₁ : a ≫ A.stage = b ≫ A.stage)
    (h₂ : a ≫ A.base = b ≫ A.base) : a = b := by
  let P : Subobject (𝒩.N ⊗ (A.total ⊗ A.total)) :=
    equalizerSubobject ((snd _ _ ≫ fst _ _) ≫ A.stage) (fst _ _) ⊓
      (equalizerSubobject ((snd _ _ ≫ snd _ _) ≫ A.stage) (fst _ _) ⊓
        equalizerSubobject ((snd _ _ ≫ fst _ _) ≫ A.base) ((snd _ _ ≫ snd _ _) ≫ A.base))
  let Q : Subobject (𝒩.N ⊗ (A.total ⊗ A.total)) :=
    equalizerSubobject (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
  have hP : ∀ {S : C} (n : S ⟶ 𝒩.N) (a b : S ⟶ A.total), P.Factors (lift n (lift a b)) ↔
      a ≫ A.stage = n ∧ b ≫ A.stage = n ∧ a ≫ A.base = b ≫ A.base := by
    intro S n a b
    simp only [P, holds_inf, equalizerSubobject_factors_iff, Category.assoc, lift_snd_assoc,
      lift_fst_assoc, lift_fst]
  have hQ : ∀ {S : C} (n : S ⟶ 𝒩.N) (a b : S ⟶ A.total), Q.Factors (lift n (lift a b)) ↔
      a = b := by
    intro S n a b
    simp only [Q, equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst, lift_snd]
  have eta : ∀ {S : C} (γ : S ⟶ A.total ⊗ A.total), γ = lift (γ ≫ fst _ _) (γ ≫ snd _ _) :=
    fun γ => by rw [← comp_lift, lift_fst_snd, Category.comp_id]
  refine (hQ (a ≫ A.stage) a b).mp (𝒩.induction_forall ρ P Q (fun S γ h => ?_)
    (fun S n ih γ h => ?_) _ _ ((hP _ a b).mpr ⟨rfl, h₁.symm, h₂⟩))
  · rw [eta γ] at h ⊢
    obtain ⟨k₁, k₂, k₃⟩ := (hP _ _ _).mp h
    exact (hQ _ _ _).mpr (h0 _ _ k₁ k₂ k₃)
  · rw [eta γ] at h ⊢
    obtain ⟨k₁, k₂, k₃⟩ := (hP _ _ _).mp h
    refine (hQ _ _ _).mpr (hs n (fun S' e a b l₁ l₂ l₃ => ?_) _ _ k₁ k₂ k₃)
    exact (hQ _ _ _).mp (ih e (lift a b) ((hP _ _ _).mpr ⟨l₁, l₂, l₃⟩))

end Induction

/-! ## Extents and the later functor -/

section Later

variable [HasFiniteCoproducts C]

/-- Elements of `▷B` at stage `n + 1` over the same base point agree when those of `B` at stage `n`
do. -/
theorem later_ext_succ {n : T ⟶ 𝒩.N}
    (hB : ∀ a b : T ⟶ B.total, a ≫ B.stage = n → b ≫ B.stage = n → a ≫ B.base = b ≫ B.base →
      a = b)
    {w w' : T ⟶ (later ρ B).total} (h₁ : w ≫ (later ρ B).stage = n ≫ 𝒩.succ)
    (h₂ : w' ≫ (later ρ B).stage = n ≫ 𝒩.succ)
    (h₃ : w ≫ (later ρ B).base = w' ≫ (later ρ B).base) : w = w' := by
  obtain ⟨a, rfl, ha⟩ := later_succ ρ h₁
  obtain ⟨b, rfl, hb⟩ := later_succ ρ h₂
  rw [laterSucc_base, laterSucc_base] at h₃
  rw [hB a b ha hb h₃]

/-- Elements of `▷B` at stage zero are determined by their base point. -/
theorem later_ext_zero {w w' : T ⟶ (later ρ B).total} (h₁ : w ≫ (later ρ B).stage = 𝒩.zeroAt T)
    (h₂ : w' ≫ (later ρ B).stage = 𝒩.zeroAt T)
    (h₃ : w ≫ (later ρ B).base = w' ≫ (later ρ B).base) : w = w' := by
  rw [later_zero ρ h₁, later_zero ρ h₂, h₃]

/-- There is an element of `▷B` at stage `n + 1` over `x` exactly when there is one of `B` at stage
`n` over `x`. -/
theorem exists_later_succ_iff (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (∃ w : T ⟶ (later ρ B).total, w ≫ (later ρ B).stage = n ≫ 𝒩.succ ∧
      w ≫ (later ρ B).base = x) ↔ ∃ b : T ⟶ B.total, b ≫ B.stage = n ∧ b ≫ B.base = x := by
  constructor
  · rintro ⟨w, h₁, h₂⟩
    obtain ⟨b, rfl, hb⟩ := later_succ ρ h₁
    rw [laterSucc_base] at h₂
    exact ⟨b, hb, h₂⟩
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨b ≫ laterSucc ρ B, by rw [laterSucc_stage, h₁], by rw [laterSucc_base, h₂]⟩

/-- The elements of `▷B` are determined by their stage and base point when those of `B` are. -/
theorem HasExtent.later_ext (hB : HasExtent B Q) ⦃T : C⦄
    {a b : T ⟶ (InverseDiagram.later ρ B).total}
    (h₁ : a ≫ (InverseDiagram.later ρ B).stage = b ≫ (InverseDiagram.later ρ B).stage)
    (h₂ : a ≫ (InverseDiagram.later ρ B).base = b ≫ (InverseDiagram.later ρ B).base) :
    a = b := by
  refine 𝒩.hom_ext_on ρ (a ≫ (InverseDiagram.later ρ B).stage) (fun S e he => ?_)
    (fun S e k hk => ?_)
  · refine later_ext_zero ρ ?_ ?_ ?_
    · rw [Category.assoc, he]
    · rw [Category.assoc, ← h₁, he]
    · rw [Category.assoc, Category.assoc, h₂]
  · refine later_ext_succ ρ (n := k) (fun a b l₁ l₂ => hB.ext (l₁.trans l₂.symm)) ?_ ?_ ?_
    · rw [Category.assoc, hk]
    · rw [Category.assoc, ← h₁, hk]
    · rw [Category.assoc, Category.assoc, h₂]

/-- **The extent of `▷B`**: everything at stage zero, and at stage `n + 1` the extent of `B` at
stage `n`. -/
theorem HasExtent.exists_later (hB : HasExtent B Q) : ∃ P,
    HasExtent (InverseDiagram.later ρ B) P ∧
      (∀ ⦃T : C⦄ (x : T ⟶ X), P.Factors (lift (𝒩.zeroAt T) x)) ∧
        ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X),
          P.Factors (lift (n ≫ 𝒩.succ) x) ↔ Q.Factors (lift n x) := by
  obtain ⟨P, hP⟩ := exists_extent (hB.later_ext ρ)
  exact ⟨P, hP, fun T x => (hP.factors_iff _ _).mpr
      ⟨x ≫ laterZero ρ B, laterZero_stage ρ _, laterZero_base ρ _⟩,
    fun T n x => (hP.factors_iff _ _).trans
      ((exists_later_succ_iff ρ n x).trans (hB.factors_iff n x).symm)⟩

/-- A predicate with the same clauses is the extent of `▷B`. -/
theorem HasExtent.later (hB : HasExtent B Q)
    (h0 : ∀ ⦃T : C⦄ (x : T ⟶ X), P.Factors (lift (𝒩.zeroAt T) x))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X),
      P.Factors (lift (n ≫ 𝒩.succ) x) ↔ Q.Factors (lift n x)) :
    HasExtent (InverseDiagram.later ρ B) P := by
  obtain ⟨R, hR, r0, rs⟩ := hB.exists_later ρ
  have key : ∀ {P R : Subobject (𝒩.N ⊗ X)},
      (∀ ⦃T : C⦄ (x : T ⟶ X), R.Factors (lift (𝒩.zeroAt T) x)) →
        (∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X), P.Factors (lift (n ≫ 𝒩.succ) x) →
          R.Factors (lift (n ≫ 𝒩.succ) x)) →
        ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X), P.Factors (lift n x) → R.Factors (lift n x) := by
    intro P R k0 ks T n x hp
    refine 𝒩.cases_on ρ n (fun S e he => ?_) (fun S e k hk => ?_)
    · rw [comp_lift, he]
      exact k0 _
    · have hp' := holds_precomp hp e
      rw [comp_lift, hk] at hp' ⊢
      exact ks _ _ hp'
  have e : P = R := subobject_ext fun T n x =>
    ⟨key r0 (fun T n x hp => (rs n x).mpr ((hs n x).mp hp)) n x,
      key h0 (fun T n x hp => (hs n x).mpr ((rs n x).mp hp)) n x⟩
  rw [e]
  exact hR

end Later

end InverseDiagram

end EffectiveDomainTheory
