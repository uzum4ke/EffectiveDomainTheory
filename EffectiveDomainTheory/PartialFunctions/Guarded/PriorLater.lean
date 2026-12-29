import EffectiveDomainTheory.PartialFunctions.Guarded.LaterFunctor

/-!
# The prior–later adjunction (Construction 34.18, Theorem 34.19(ii))

The prior diagram has `(Prior A)ₙ = Aₙ₊₁`. Its total object is the pullback of the stage of `A`
along the successor: an element is a pair `(a, k)` with `stage a = k + 1`, at stage `k` over the
base point of `a`. Restriction is restriction in `A` one stage up (`InverseDiagram.prior_res`).

* The adjacent restrictions give `p_A : Prior A → A`, `(a, k) ↦ a|ₖ` (`InverseDiagram.priorP`),
  natural in `A`;
* **`Prior ⊣ ▷`** (`InverseDiagram.priorLaterAdj`): `u : Prior A → B` transposes to `ū₀ = !`,
  `ūₙ₊₁ = uₙ` (`InverseDiagram.priorLaterAdj_homEquiv_zero`,
  `InverseDiagram.priorLaterAdj_homEquiv_succ`). The unit is `ι_A : A → ▷ Prior A`, which is the
  base point at stage zero and `a ↦ (a, k)` at stage `k + 1` (`InverseDiagram.priorUnit`); the
  counit `Prior ▷ B → B` reads off the element of `B` (`InverseDiagram.priorCounit`);
* the transpose of `p_A` is `▷p_A ι_A = next_A` (`InverseDiagram.priorLaterAdj_homEquiv_priorP`);
* `Prior 1 = 1`: the prior of the terminal diagram is terminal
  (`InverseDiagram.priorTopIsTerminal`).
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
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## The prior diagram -/

section Prior

variable (A : InverseDiagram 𝒩 X)

/-- Restriction in `Prior A`: restriction in `A` one stage up. -/
def PriorRes ⦃T : C⦄ (w : T ⟶ pullback A.stage 𝒩.succ) (m : T ⟶ 𝒩.N)
    (w' : T ⟶ pullback A.stage 𝒩.succ) : Prop :=
  A.Res (w ≫ pullback.fst _ _) (m ≫ 𝒩.succ) (w' ≫ pullback.fst _ _)

variable {A}

theorem pullback_fst_stage (w : T ⟶ pullback A.stage 𝒩.succ) :
    (w ≫ pullback.fst _ _) ≫ A.stage = (w ≫ pullback.snd _ _) ≫ 𝒩.succ := by
  rw [Category.assoc, Category.assoc, pullback.condition]

theorem PriorRes.snd {w w' : T ⟶ pullback A.stage 𝒩.succ} {m : T ⟶ 𝒩.N}
    (h : PriorRes A w m w') : w' ≫ pullback.snd _ _ = m :=
  (cancel_mono 𝒩.succ).mp ((pullback_fst_stage w').symm.trans h.stage)

variable (A)

theorem isRestriction_prior : IsRestriction (pullback A.stage 𝒩.succ) (pullback.snd _ _)
    (pullback.fst _ _ ≫ A.base) (PriorRes A) where
  comp S T e a b m h := by
    have k := h.comp e
    simp only [PriorRes, Category.assoc] at k ⊢
    exact k
  ex T a m h := by
    have hle : 𝒩.le.Factors (lift (m ≫ 𝒩.succ) ((a ≫ pullback.fst _ _) ≫ A.stage)) := by
      rw [pullback_fst_stage, 𝒩.succ_le_succ_iff]
      exact h
    obtain ⟨b, hb⟩ := exists_res hle
    exact ⟨pullback.lift b m hb.stage, by rw [PriorRes, pullback.lift_fst]; exact hb⟩
  unique T a b c m h h' := pullback.hom_ext (h.unique h') (h.snd.trans h'.snd.symm)
  le T a b m h := by
    have k := h.le
    rwa [pullback_fst_stage, 𝒩.succ_le_succ_iff] at k
  stage T a b m h := h.snd
  base T a b m h := by
    have k := h.base
    simp only [Category.assoc] at k ⊢
    exact k
  refl T a := by
    rw [PriorRes, ← pullback_fst_stage]
    exact Res.refl _
  trans T a b c m k h h' := Res.trans h h'

/-- **The prior diagram** `(Prior A)ₙ = Aₙ₊₁`. -/
def prior : InverseDiagram 𝒩 X := ofRelation (isRestriction_prior A)

/-- The element of `A` underlying an element of `Prior A`. -/
abbrev priorFst : (prior A).total ⟶ A.total := pullback.fst A.stage 𝒩.succ

variable {A}

theorem prior_stage : (prior A).stage = pullback.snd A.stage 𝒩.succ := rfl

theorem prior_base : (prior A).base = priorFst A ≫ A.base := rfl

theorem priorFst_stage (w : T ⟶ (prior A).total) :
    (w ≫ priorFst A) ≫ A.stage = (w ≫ (prior A).stage) ≫ 𝒩.succ := pullback_fst_stage w

theorem prior_res (w : T ⟶ (prior A).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (prior A).total) :
    (prior A).Res w m w' ↔ A.Res (w ≫ priorFst A) (m ≫ 𝒩.succ) (w' ≫ priorFst A) :=
  ofRelation_res (isRestriction_prior A) w m w'

/-- The element `(a, k)` of `Prior A`, for `stage a = k + 1`. -/
def priorMk (a : T ⟶ A.total) (k : T ⟶ 𝒩.N) (h : a ≫ A.stage = k ≫ 𝒩.succ) :
    T ⟶ (prior A).total :=
  pullback.lift a k h

@[reassoc (attr := simp)] theorem priorMk_fst (a : T ⟶ A.total) (k : T ⟶ 𝒩.N)
    (h : a ≫ A.stage = k ≫ 𝒩.succ) :
    priorMk a k h ≫ priorFst A = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem priorMk_stage (a : T ⟶ A.total) (k : T ⟶ 𝒩.N)
    (h : a ≫ A.stage = k ≫ 𝒩.succ) :
    priorMk a k h ≫ (prior A).stage = k := pullback.lift_snd _ _ _

theorem comp_priorMk (e : S ⟶ T) (a : T ⟶ A.total) (k : T ⟶ 𝒩.N)
    (h : a ≫ A.stage = k ≫ 𝒩.succ) :
    e ≫ priorMk a k h = priorMk (e ≫ a) (e ≫ k) (by rw [Category.assoc, h, Category.assoc]) :=
  pullback.hom_ext (by simp) (by simp [priorMk])

theorem prior_hom_ext {w w' : T ⟶ (prior A).total} (h₁ : w ≫ priorFst A = w' ≫ priorFst A)
    (h₂ : w ≫ (prior A).stage = w' ≫ (prior A).stage) : w = w' :=
  pullback.hom_ext h₁ h₂

theorem eq_priorMk (w : T ⟶ (prior A).total) :
    w = priorMk (w ≫ priorFst A) (w ≫ (prior A).stage) (priorFst_stage w) :=
  prior_hom_ext (by simp) (by simp)

/-- `Prior f`, which is `f` one stage up. -/
def priorMap {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) : prior A ⟶ prior B where
  arrow := priorMk (priorFst A ≫ f.arrow) (prior A).stage (by
    rw [Category.assoc, f.stage, ← Category.id_comp (priorFst A), priorFst_stage,
      Category.id_comp])
  stage := priorMk_stage _ _ _
  base := by
    rw [prior_base, ← Category.assoc, priorMk_fst, Category.assoc, f.base, prior_base]
  natural T a b m h := by
    rw [prior_res] at h ⊢
    simp only [Category.assoc, priorMk_fst]
    simp only [← Category.assoc]
    exact f.natural h

@[reassoc (attr := simp)] theorem priorMap_fst {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) :
    (priorMap f).arrow ≫ priorFst B = priorFst A ≫ f.arrow := priorMk_fst _ _ _

@[reassoc (attr := simp)] theorem priorMap_stage {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) :
    (priorMap f).arrow ≫ (prior B).stage = (prior A).stage := priorMk_stage _ _ _

variable (X 𝒩) in
/-- **The prior functor.** -/
@[simps, implicit_reducible] def priorFunctor : InverseDiagram 𝒩 X ⥤ InverseDiagram 𝒩 X where
  obj A := prior A
  map f := priorMap f
  map_id A := hom_ext (prior_hom_ext (by simp) (by simp))
  map_comp f g := hom_ext (prior_hom_ext (by simp) (by simp))

/-! ### The adjacent restrictions `p_A : Prior A → A` -/

variable (A) in
theorem priorFst_le : 𝒩.le.Factors (lift (prior A).stage (priorFst A ≫ A.stage)) := by
  have h := priorFst_stage (𝟙 (prior A).total)
  rw [Category.id_comp, Category.id_comp] at h
  rw [h]
  exact 𝒩.le_succ (𝒩.le_refl _)

variable (A) in
/-- The arrow of `p_A`: `(a, k) ↦ a|ₖ`. -/
def priorPArrow : (prior A).total ⟶ A.total :=
  (𝒩.below A.stage).factorThru (lift (priorFst A) (prior A).stage)
      ((𝒩.factors_below _ _ _).mpr (priorFst_le A)) ≫ A.restrict

/-- `p_A (a, k) = a|ₖ`. -/
theorem priorPArrow_res (w : T ⟶ (prior A).total) :
    A.Res (w ≫ priorFst A) (w ≫ (prior A).stage) (w ≫ priorPArrow A) :=
  ⟨w ≫ (𝒩.below A.stage).factorThru _ ((𝒩.factors_below _ _ _).mpr (priorFst_le A)), by
    rw [Category.assoc, Subobject.factorThru_arrow, comp_lift], by
    rw [priorPArrow, Category.assoc]⟩

variable (A) in
/-- **The adjacent restrictions** `p_A : Prior A → A`. -/
def priorP : prior A ⟶ A where
  arrow := priorPArrow A
  stage := by
    have h := (priorPArrow_res (𝟙 (prior A).total)).stage
    rwa [Category.id_comp, Category.id_comp] at h
  base := by
    have h := (priorPArrow_res (𝟙 (prior A).total)).base
    rwa [Category.id_comp, Category.id_comp, ← prior_base] at h
  natural T a b m h := by
    rw [prior_res] at h
    have h₁ := priorPArrow_res a
    have h₂ := priorPArrow_res b
    rw [(prior_res _ _ _).mpr h |>.stage] at h₂
    have hle : 𝒩.le.Factors (lift m (a ≫ (prior A).stage)) := ((prior_res _ _ _).mpr h).le
    exact h₁.through hle (h.trans h₂)

theorem priorP_res (w : T ⟶ (prior A).total) :
    A.Res (w ≫ priorFst A) (w ≫ (prior A).stage) (w ≫ (priorP A).arrow) := priorPArrow_res w

/-- `p` is natural. -/
theorem priorP_natural {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) :
    priorMap f ≫ priorP B = priorP A ≫ f := by
  apply hom_ext
  have h₁ := priorP_res (A := B) (priorMap f).arrow
  have h₂ := f.natural (priorP_res (𝟙 (prior A).total))
  rw [priorMap_fst, priorMap_stage] at h₁
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h₂
  exact h₁.unique h₂

variable (X 𝒩) in
/-- **The adjacent restrictions as a natural transformation** `p : Prior → 1`. -/
@[simps] def priorPNat : priorFunctor X 𝒩 ⟶ 𝟭 (InverseDiagram 𝒩 X) where
  app A := priorP A
  naturality _ _ f := priorP_natural f

end Prior

/-! ## The prior–later adjunction -/

section Adjunction

variable [HasFiniteCoproducts C] (A : InverseDiagram 𝒩 X)

theorem exists_priorUnit : ∃ u : A.total ⟶ (later ρ (prior A)).total,
    (∀ ⦃S : C⦄ (e : S ⟶ A.total), e ≫ A.stage = 𝒩.zeroAt S →
      e ≫ u = (e ≫ A.base) ≫ laterZero ρ (prior A)) ∧
    ∀ ⦃S : C⦄ (e : S ⟶ A.total) (k : S ⟶ 𝒩.N) (h : e ≫ A.stage = k ≫ 𝒩.succ),
      e ≫ u = priorMk e k h ≫ laterSucc ρ (prior A) := by
  obtain ⟨u, h₁, h₂⟩ := (𝒩.isDisjointUnion ρ).exists_cases A.stage
    (P₁ := fun S e b => b = (e ≫ A.base) ≫ laterZero ρ (prior A))
    (P₂ := fun S e b => ∃ (k : S ⟶ 𝒩.N) (h : e ≫ A.stage = k ≫ 𝒩.succ),
      b = priorMk e k h ≫ laterSucc ρ (prior A))
    (fun S S' e d b hb => by
      rw [hb, ← Category.assoc, ← Category.assoc, Category.assoc d])
    (fun S S' e d b ⟨k, hk, hb⟩ => ⟨d ≫ k, by rw [Category.assoc, hk, Category.assoc], by
      rw [hb, ← Category.assoc, comp_priorMk]⟩)
    (fun S e x hx => ⟨_, rfl⟩) (fun S e y hy => ⟨_, y, hy, rfl⟩)
  refine ⟨u, fun S e he => h₁ e (toUnit S) (by rw [he]), fun S e k hk => ?_⟩
  obtain ⟨k', hk', hb⟩ := h₂ e k hk
  obtain rfl : k' = k := (cancel_mono 𝒩.succ).mp (hk'.symm.trans hk)
  exact hb

/-- The arrow of the unit `ι_A : A → ▷ Prior A`. -/
def priorUnitArrow : A.total ⟶ (later ρ (prior A)).total := (exists_priorUnit ρ A).choose

variable {A}

/-- `ι_A` is the base point at stage zero. -/
theorem priorUnit_zero {e : S ⟶ A.total} (he : e ≫ A.stage = 𝒩.zeroAt S) :
    e ≫ priorUnitArrow ρ A = (e ≫ A.base) ≫ laterZero ρ (prior A) :=
  (exists_priorUnit ρ A).choose_spec.1 e he

/-- `ι_A a = (a, k)` at stage `k + 1`. -/
theorem priorUnit_succ {e : S ⟶ A.total} {k : S ⟶ 𝒩.N} (hk : e ≫ A.stage = k ≫ 𝒩.succ) :
    e ≫ priorUnitArrow ρ A = priorMk e k hk ≫ laterSucc ρ (prior A) :=
  (exists_priorUnit ρ A).choose_spec.2 e k hk

@[reassoc] theorem priorUnitArrow_stage :
    priorUnitArrow ρ A ≫ (later ρ (prior A)).stage = A.stage := by
  refine 𝒩.hom_ext_on ρ A.stage (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [← Category.assoc, priorUnit_zero ρ he, laterZero_stage, he]
  · rw [← Category.assoc, priorUnit_succ ρ hk, laterSucc_stage, priorMk_stage, hk]

@[reassoc] theorem priorUnitArrow_base :
    priorUnitArrow ρ A ≫ (later ρ (prior A)).base = A.base := by
  refine 𝒩.hom_ext_on ρ A.stage (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [← Category.assoc, priorUnit_zero ρ he, laterZero_base]
  · rw [← Category.assoc, priorUnit_succ ρ hk, laterSucc_base, prior_base, ← Category.assoc,
      priorMk_fst]

variable (A) in
/-- **The unit** `ι_A : A → ▷ Prior A`. -/
def priorUnit : A ⟶ later ρ (prior A) where
  arrow := priorUnitArrow ρ A
  stage := priorUnitArrow_stage ρ
  base := priorUnitArrow_base ρ
  natural T a b m h := by
    have hle : 𝒩.le.Factors (lift m ((a ≫ priorUnitArrow ρ A) ≫ (later ρ (prior A)).stage)) := by
      rw [Category.assoc, priorUnitArrow_stage]
      exact h.le
    obtain ⟨c, hc⟩ := exists_res hle
    suffices hcb : c = b ≫ priorUnitArrow ρ A by rwa [← hcb]
    refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
    · have h₂ := hc.comp e
      rw [he] at h₂
      have hbz : (e ≫ b) ≫ A.stage = 𝒩.zeroAt S := by rw [Category.assoc, h.stage, he]
      rw [h₂.unique (later_res_zero ρ _), ← Category.assoc e b, priorUnit_zero ρ hbz,
        (h.comp e).base]
      simp only [Category.assoc, priorUnitArrow_base_assoc]
    · have hle' := (h.comp e).le
      rw [hk] at hle'
      obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hle'
      have hb : (e ≫ b) ≫ A.stage = k ≫ 𝒩.succ := by rw [Category.assoc, h.stage, hk]
      have h₁ : (later ρ (prior A)).Res (priorMk (e ≫ a) j hj ≫ laterSucc ρ (prior A))
          (k ≫ 𝒩.succ) (priorMk (e ≫ b) k hb ≫ laterSucc ρ (prior A)) := by
        refine later_res_inr ρ ((prior_res _ _ _).mpr ?_)
        rw [priorMk_fst, priorMk_fst, ← hk]
        exact h.comp e
      have h₂ := hc.comp e
      rw [hk, ← Category.assoc e a, priorUnit_succ ρ hj] at h₂
      rw [h₂.unique h₁, ← Category.assoc e b, priorUnit_succ ρ hb]

theorem priorUnit_arrow : (priorUnit ρ A).arrow = priorUnitArrow ρ A := rfl

/-- `ι` is natural. -/
theorem priorUnit_natural {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) :
    f ≫ priorUnit ρ B = priorUnit ρ A ≫ laterMap ρ (priorMap f) := by
  apply hom_ext
  simp only [comp_arrow, priorUnit_arrow]
  refine 𝒩.hom_ext_on ρ A.stage (fun S e he => ?_) (fun S e k hk => ?_)
  · have hf : (e ≫ f.arrow) ≫ B.stage = 𝒩.zeroAt S := by rw [Category.assoc, f.stage, he]
    rw [← Category.assoc e f.arrow, priorUnit_zero ρ hf, ← Category.assoc e (priorUnitArrow ρ A),
      priorUnit_zero ρ he, Category.assoc _ (laterZero ρ (prior A)), laterZero_map,
      Category.assoc e f.arrow, f.base]
  · have hf : (e ≫ f.arrow) ≫ B.stage = k ≫ 𝒩.succ := by rw [Category.assoc, f.stage, hk]
    rw [← Category.assoc e f.arrow, priorUnit_succ ρ hf, ← Category.assoc e (priorUnitArrow ρ A),
      priorUnit_succ ρ hk, Category.assoc, laterSucc_map, ← Category.assoc]
    congr 1
    exact prior_hom_ext (by simp) (by simp)

theorem exists_priorCounit (B : InverseDiagram 𝒩 X) : ∃ c : (prior (later ρ B)).total ⟶ B.total,
    c ≫ laterSucc ρ B = priorFst (later ρ B) ∧ c ≫ B.stage = (prior (later ρ B)).stage := by
  have h := priorFst_stage (𝟙 (prior (later ρ B)).total)
  rw [Category.id_comp, Category.id_comp] at h
  obtain ⟨b, hb, hs⟩ := later_succ ρ h
  exact ⟨b, hb.symm, hs⟩

variable (B : InverseDiagram 𝒩 X)

/-- The arrow of the counit `Prior ▷ B → B`. -/
def priorCounitArrow : (prior (later ρ B)).total ⟶ B.total := (exists_priorCounit ρ B).choose

@[reassoc (attr := simp)] theorem priorCounitArrow_laterSucc :
    priorCounitArrow ρ B ≫ laterSucc ρ B = priorFst (later ρ B) :=
  (exists_priorCounit ρ B).choose_spec.1

@[reassoc (attr := simp)] theorem priorCounitArrow_stage :
    priorCounitArrow ρ B ≫ B.stage = (prior (later ρ B)).stage :=
  (exists_priorCounit ρ B).choose_spec.2

/-- **The counit** `Prior ▷ B → B`, which reads off the element of `B`. -/
def priorCounit : prior (later ρ B) ⟶ B where
  arrow := priorCounitArrow ρ B
  stage := priorCounitArrow_stage ρ B
  base := by
    rw [prior_base, ← priorCounitArrow_laterSucc, laterSucc_base]
  natural T a b m h := by
    rw [prior_res, ← priorCounitArrow_laterSucc, ← Category.assoc, ← Category.assoc] at h
    obtain ⟨d, hd, he⟩ := later_res_succ ρ h
    rw [cancel_mono] at he
    rw [he]
    exact hd

theorem priorCounit_arrow : (priorCounit ρ B).arrow = priorCounitArrow ρ B := rfl

/-- The counit is natural. -/
theorem priorCounit_natural {B B' : InverseDiagram 𝒩 X} (f : B ⟶ B') :
    priorMap (laterMap ρ f) ≫ priorCounit ρ B' = priorCounit ρ B ≫ f := by
  apply hom_ext
  rw [comp_arrow, comp_arrow, priorCounit_arrow, priorCounit_arrow,
    ← cancel_mono (laterSucc ρ B'), Category.assoc, priorCounitArrow_laterSucc, priorMap_fst,
    Category.assoc, ← laterSucc_map, priorCounitArrow_laterSucc_assoc]

variable (A) in
/-- The first triangle identity: `Prior ι_A` followed by the counit is the identity. -/
theorem priorMap_priorUnit_priorCounit :
    priorMap (priorUnit ρ A) ≫ priorCounit ρ (prior A) = 𝟙 _ := by
  apply hom_ext
  rw [comp_arrow, priorCounit_arrow, ← cancel_mono (laterSucc ρ (prior A)), Category.assoc,
    priorCounitArrow_laterSucc, priorMap_fst, priorUnit_arrow, id_arrow, Category.id_comp]
  have h : priorFst A ≫ A.stage = (prior A).stage ≫ 𝒩.succ := by
    simpa using priorFst_stage (𝟙 (prior A).total)
  have e : priorMk (priorFst A) (prior A).stage h = 𝟙 _ := prior_hom_ext (by simp) (by simp)
  rw [priorUnit_succ ρ h, e, Category.id_comp]

/-- The second triangle identity: `ι_{▷B}` followed by `▷` of the counit is the identity. -/
theorem priorUnit_laterMap_priorCounit :
    priorUnit ρ (later ρ B) ≫ laterMap ρ (priorCounit ρ B) = 𝟙 _ := by
  apply hom_ext
  rw [comp_arrow, id_arrow, priorUnit_arrow]
  refine 𝒩.hom_ext_on ρ (later ρ B).stage (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [← Category.assoc, priorUnit_zero ρ he, Category.assoc, laterZero_map, Category.comp_id]
    exact (later_zero ρ he).symm
  · rw [← Category.assoc, priorUnit_succ ρ hk, Category.assoc, laterSucc_map, priorCounit_arrow,
      priorCounitArrow_laterSucc, priorMk_fst, Category.comp_id]

variable (X 𝒩) in
/-- **`Prior ⊣ ▷`.** -/
def priorLaterAdj : priorFunctor X 𝒩 ⊣ laterFunctor ρ X 𝒩 :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun A => priorUnit ρ A, naturality := fun _ _ f => priorUnit_natural ρ f }
      counit := { app := fun B => priorCounit ρ B
                  naturality := fun _ _ f => priorCounit_natural ρ f }
      left_triangle := by
        ext A : 2
        dsimp
        rw [Category.id_comp]
        exact priorMap_priorUnit_priorCounit ρ A
      right_triangle := by
        ext B : 2
        dsimp
        rw [Category.id_comp]
        exact priorUnit_laterMap_priorCounit ρ B }

variable {B}

theorem priorLaterAdj_homEquiv (u : prior A ⟶ B) :
    (priorLaterAdj ρ X 𝒩).homEquiv A B u = priorUnit ρ A ≫ laterMap ρ u := rfl

/-- **The transpose `ū` of `u : Prior A → B` at stage zero** is the base point. -/
theorem priorLaterAdj_homEquiv_zero (u : prior A ⟶ B) {e : S ⟶ A.total}
    (he : e ≫ A.stage = 𝒩.zeroAt S) :
    e ≫ ((priorLaterAdj ρ X 𝒩).homEquiv A B u).arrow = (e ≫ A.base) ≫ laterZero ρ B := by
  rw [priorLaterAdj_homEquiv, comp_arrow, priorUnit_arrow, ← Category.assoc,
    priorUnit_zero ρ he, Category.assoc, laterZero_map]

/-- **The transpose `ū` of `u : Prior A → B` at stage `k + 1`** is `uₖ`. -/
theorem priorLaterAdj_homEquiv_succ (u : prior A ⟶ B) {e : S ⟶ A.total} {k : S ⟶ 𝒩.N}
    (hk : e ≫ A.stage = k ≫ 𝒩.succ) :
    e ≫ ((priorLaterAdj ρ X 𝒩).homEquiv A B u).arrow =
      (priorMk e k hk ≫ u.arrow) ≫ laterSucc ρ B := by
  rw [priorLaterAdj_homEquiv, comp_arrow, priorUnit_arrow, ← Category.assoc,
    priorUnit_succ ρ hk, Category.assoc, laterSucc_map, Category.assoc]

variable (A) in
/-- **The transpose of `p_A` is `▷p_A ι_A = next_A`.** -/
theorem priorLaterAdj_homEquiv_priorP :
    (priorLaterAdj ρ X 𝒩).homEquiv A A (priorP A) = next ρ A := by
  apply hom_ext
  refine 𝒩.hom_ext_on ρ A.stage (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [priorLaterAdj_homEquiv_zero ρ _ he, next_zero ρ he]
  · have hr := priorP_res (priorMk e k hk)
    rw [priorMk_fst, priorMk_stage] at hr
    rw [priorLaterAdj_homEquiv_succ ρ _ hk, next_succ ρ hk hr]

end Adjunction

/-! ## `Prior 1 = 1` -/

section Top

variable (A : InverseDiagram 𝒩 X)

theorem toPriorTop_cond : (lift (A.stage ≫ 𝒩.succ) A.base : A.total ⟶ 𝒩.N ⊗ X) ≫
    (top X 𝒩).stage = A.stage ≫ 𝒩.succ := lift_fst _ _

/-- The morphism to `Prior 1`: `a ↦ ((stage a + 1, base a), stage a)`. -/
def toPriorTop : A ⟶ prior (top X 𝒩) where
  arrow := priorMk (lift (A.stage ≫ 𝒩.succ) A.base : A.total ⟶ 𝒩.N ⊗ X) A.stage
    (toPriorTop_cond A)
  stage := priorMk_stage _ _ _
  base := by
    rw [prior_base, priorMk_fst_assoc]
    change lift (A.stage ≫ 𝒩.succ) A.base ≫ snd _ _ ≫ 𝟙 X = A.base
    rw [Category.comp_id, lift_snd]
  natural T a b m h := by
    rw [prior_res]
    change (constant 𝒩 (𝟙 X)).Res _ _ _
    rw [constant_res]
    simp only [Category.assoc, priorMk_fst, comp_lift]
    refine ⟨?_, ?_⟩
    · rw [lift_fst, ← Category.assoc, 𝒩.succ_le_succ_iff]
      exact h.le
    · rw [lift_snd, ← Category.assoc b, h.stage, h.base]

variable {A} in
theorem toPriorTop_unique (f g : A ⟶ prior (top X 𝒩)) : f = g := by
  have key : ∀ k : A ⟶ prior (top X 𝒩),
      (k.arrow ≫ priorFst (top X 𝒩) : A.total ⟶ 𝒩.N ⊗ X) = lift (A.stage ≫ 𝒩.succ) A.base := by
    intro k
    have h₁ := priorFst_stage k.arrow
    rw [k.stage] at h₁
    have h₂ : (k.arrow ≫ priorFst (top X 𝒩)) ≫ (top X 𝒩).base = A.base := by
      rw [Category.assoc, ← prior_base, k.base]
    change (k.arrow ≫ priorFst (top X 𝒩) : A.total ⟶ 𝒩.N ⊗ X) ≫ fst _ _ = _ at h₁
    change (k.arrow ≫ priorFst (top X 𝒩) : A.total ⟶ 𝒩.N ⊗ X) ≫ snd _ _ ≫ 𝟙 X = _ at h₂
    rw [Category.comp_id] at h₂
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [h₁, lift_fst]) (by rw [h₂, lift_snd])
  exact hom_ext (prior_hom_ext ((key f).trans (key g).symm) (by rw [f.stage, g.stage]))

variable (X 𝒩) in
/-- **`Prior 1 = 1`**: the prior of the terminal diagram is terminal. -/
def priorTopIsTerminal : IsTerminal (prior (top X 𝒩)) :=
  IsTerminal.ofUniqueHom toPriorTop fun _ _ => toPriorTop_unique _ _

end Top

end InverseDiagram

end EffectiveDomainTheory
