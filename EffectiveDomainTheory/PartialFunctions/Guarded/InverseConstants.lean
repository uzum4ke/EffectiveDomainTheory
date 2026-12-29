import EffectiveDomainTheory.PartialFunctions.Guarded.InverseClassifier
import EffectiveDomainTheory.PartialFunctions.LawvereFixedPoints
import EffectiveDomainTheory.Semidecidability.Rosolini

/-!
# The stream dominance of the topos of trees (§34.6)

* **The numerals** of the topos of trees are `ΔN` (`InverseDiagram.numerals`), by stagewise
  recursion.
* **Powers of constant objects** are constant: `(ΔB)^{ΔA} ≅ Δ(B^A)`
  (`InverseDiagram.constPower`). In particular `(Δ2)^{ΔN} ≅ Δ(2^N)`.
* **Constant truth sequences** give a mono `ΔΩ ↪ Ω_𝒯` (`InverseDiagram.constTruth`). The hit
  predicate of the topos of trees is the constant one (`InverseDiagram.finiteHit_const`). Images are
  componentwise, so the stream dominance is `ΔΣ ↪ Ω_𝒯` (`InverseDiagram.streamDominance_eq`).
* **Classification.** A subobject `B ↪ A` is classified by `ΔΣ` exactly when `B₀` is classified by
  `Σ` and `Bᵢ = (r₀ᵢ)⁻¹ B₀` for all `i` (`InverseDiagram.admissible_iff`). So `ΔΣ` is a dominance
  when `Σ` is one (`InverseDiagram.isDominance_constSigma`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {S T X : C} {𝒩 : NumeralObject C}
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω}

namespace InverseDiagram

variable {A B : InverseDiagram 𝒩 X} {D E : C}

/-! ## Constant diagrams on objects of the base -/

section Const

variable (X 𝒩) in
/-- `ΔD`, the constant diagram on an object `D` of the base topos, over `X`. -/
def const (D : C) : InverseDiagram 𝒩 X := constant 𝒩 (snd D X)

variable (X 𝒩 D) in
/-- The value of an element of `ΔD`. -/
def constVal : (const X 𝒩 D).total ⟶ D := snd 𝒩.N (D ⊗ X) ≫ fst D X

/-- The element `d` of `ΔD` at the stage `n` over `x`. -/
def constElement (n : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) : T ⟶ (const X 𝒩 D).total :=
  (lift n (lift d x) : T ⟶ 𝒩.N ⊗ (D ⊗ X))

variable (n : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D)

@[simp] theorem constElement_stage : constElement n x d ≫ (const X 𝒩 D).stage = n :=
  lift_fst _ _

@[simp] theorem constElement_base : constElement n x d ≫ (const X 𝒩 D).base = x := by
  change lift n (lift d x) ≫ snd _ _ ≫ snd _ _ = x
  rw [lift_snd_assoc, lift_snd]

@[simp] theorem constElement_val : constElement n x d ≫ constVal X 𝒩 D = d := by
  change lift n (lift d x) ≫ snd _ _ ≫ fst _ _ = d
  rw [lift_snd_assoc, lift_fst]

theorem const_ext {a b : T ⟶ (const X 𝒩 D).total}
    (hs : a ≫ (const X 𝒩 D).stage = b ≫ (const X 𝒩 D).stage)
    (hb : a ≫ (const X 𝒩 D).base = b ≫ (const X 𝒩 D).base)
    (hv : a ≫ constVal X 𝒩 D = b ≫ constVal X 𝒩 D) : a = b := by
  let a' : T ⟶ 𝒩.N ⊗ (D ⊗ X) := a
  let b' : T ⟶ 𝒩.N ⊗ (D ⊗ X) := b
  change a' = b'
  apply CartesianMonoidalCategory.hom_ext
  · exact hs
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact hv
    · rw [Category.assoc, Category.assoc]
      exact hb

/-- Restriction does not change the value. -/
theorem const_res (a : T ⟶ (const X 𝒩 D).total) (m : T ⟶ 𝒩.N) (b : T ⟶ (const X 𝒩 D).total) :
    (const X 𝒩 D).Res a m b ↔ 𝒩.le.Factors (lift m (a ≫ (const X 𝒩 D).stage)) ∧
      b = constElement m (a ≫ (const X 𝒩 D).base) (a ≫ constVal X 𝒩 D) := by
  refine (constant_res (snd D X) a m b).trans (and_congr_right fun _ => ?_)
  have e : (lift m (a ≫ snd 𝒩.N (D ⊗ X)) : T ⟶ 𝒩.N ⊗ (D ⊗ X)) =
      lift m (lift (a ≫ constVal X 𝒩 D) (a ≫ (const X 𝒩 D).base)) := by
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]
      rfl
    · rw [lift_snd, Category.assoc]
      rfl
  exact Eq.congr_right e

theorem const_res_val {a b : T ⟶ (const X 𝒩 D).total} {m : T ⟶ 𝒩.N}
    (h : (const X 𝒩 D).Res a m b) : b ≫ constVal X 𝒩 D = a ≫ constVal X 𝒩 D := by
  rw [((const_res a m b).mp h).2, constElement_val]

/-- **A morphism into `ΔD` is an arrow to `D` which does not change under restriction.** -/
def toConst (A : InverseDiagram 𝒩 X) (k : A.total ⟶ D)
    (h : ∀ ⦃T : C⦄ {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N}, A.Res a m b → b ≫ k = a ≫ k) :
    A ⟶ const X 𝒩 D :=
  toConstant A (lift k A.base) (lift_snd _ _) fun T a b m hr => by
    rw [comp_lift, comp_lift, h hr, hr.base]

@[reassoc (attr := simp)] theorem toConst_val (k : A.total ⟶ D) (h) :
    (toConst A k h).arrow ≫ constVal X 𝒩 D = k := by
  change lift A.stage (lift k A.base) ≫ snd _ _ ≫ fst _ _ = k
  rw [lift_snd_assoc, lift_fst]

theorem const_hom_ext {f g : A ⟶ const X 𝒩 D}
    (h : f.arrow ≫ constVal X 𝒩 D = g.arrow ≫ constVal X 𝒩 D) : f = g :=
  hom_ext (const_ext (f.stage.trans g.stage.symm) (f.base.trans g.base.symm) h)

theorem val_natural (f : A ⟶ const X 𝒩 D) {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N}
    (h : A.Res a m b) :
    b ≫ f.arrow ≫ constVal X 𝒩 D = a ≫ f.arrow ≫ constVal X 𝒩 D := by
  rw [← Category.assoc, ← Category.assoc]
  exact const_res_val (f.natural h)

variable (X 𝒩) in
/-- `Δf`. -/
def constMap (f : D ⟶ E) : const X 𝒩 D ⟶ const X 𝒩 E :=
  toConst _ (constVal X 𝒩 D ≫ f) fun T a b m h => by
    rw [← Category.assoc, const_res_val h, Category.assoc]

@[reassoc (attr := simp)] theorem constMap_val (f : D ⟶ E) :
    (constMap X 𝒩 f).arrow ≫ constVal X 𝒩 E = constVal X 𝒩 D ≫ f := toConst_val _ _

theorem constMap_comp {E' : C} (f : D ⟶ E) (g : E ⟶ E') :
    constMap X 𝒩 (f ≫ g) = constMap X 𝒩 f ≫ constMap X 𝒩 g := const_hom_ext (by
  rw [constMap_val, comp_arrow, Category.assoc, constMap_val, constMap_val_assoc])

instance constMap_mono (f : D ⟶ E) [Mono f] : Mono (constMap X 𝒩 f) where
  right_cancellation g h e := const_hom_ext ((cancel_mono f).mp (by
    have k := congrArg (fun t => Hom.arrow t ≫ constVal X 𝒩 E) e
    simpa only [comp_arrow, Category.assoc, constMap_val] using k))

/-- **`Δ` preserves regular epimorphisms**: images of constant diagrams are componentwise. -/
theorem constMap_isRegularEpi (f : D ⟶ E) [IsRegularEpi f] :
    IsRegularEpi (constMap X 𝒩 f) := by
  rw [isRegularEpi_iff, isRegularEpi_iff_locally]
  intro T a
  let rep := localRepresentative f (a ≫ constVal X 𝒩 E)
  refine ⟨rep.context, rep.cover, rep.isRegularEpi, ?_⟩
  let e := rep.cover
  let d := rep.representative
  have hd : d ≫ f = e ≫ a ≫ constVal X 𝒩 E := rep.comm
  refine ⟨constElement (e ≫ a ≫ (const X 𝒩 E).stage) (e ≫ a ≫ (const X 𝒩 E).base) d,
    const_ext ?_ ?_ ?_⟩
  · rw [stage_comp, constElement_stage, Category.assoc]
  · rw [base_comp, constElement_base, Category.assoc]
  · rw [Category.assoc, constMap_val, ← Category.assoc, constElement_val, hd, Category.assoc]

end Const

/-! ## The numerals -/

section Numerals

variable (z : 𝟙_ (InverseDiagram 𝒩 X) ⟶ A) (s : A ⟶ A)

variable (X 𝒩) in
/-- The element of the terminal diagram at the stage `n` over `x`. -/
def unitElement : 𝒩.N ⊗ X ⟶ (𝟙_ (InverseDiagram 𝒩 X)).total :=
  (𝟙 (𝒩.N ⊗ X) : 𝒩.N ⊗ X ⟶ (top X 𝒩).total)

theorem unitElement_stage : unitElement X 𝒩 ≫ (𝟙_ (InverseDiagram 𝒩 X)).stage = fst _ _ :=
  Category.id_comp _

theorem unitElement_base : unitElement X 𝒩 ≫ (𝟙_ (InverseDiagram 𝒩 X)).base = snd _ _ := by
  change 𝟙 _ ≫ snd _ _ ≫ 𝟙 X = _
  rw [Category.id_comp, Category.comp_id]

theorem unit_total_ext {a b : T ⟶ (𝟙_ (InverseDiagram 𝒩 X)).total}
    (hs : a ≫ (𝟙_ (InverseDiagram 𝒩 X)).stage = b ≫ (𝟙_ (InverseDiagram 𝒩 X)).stage)
    (hb : a ≫ (𝟙_ (InverseDiagram 𝒩 X)).base = b ≫ (𝟙_ (InverseDiagram 𝒩 X)).base) : a = b := by
  let a' : T ⟶ 𝒩.N ⊗ X := a
  let b' : T ⟶ 𝒩.N ⊗ X := b
  change a' = b'
  apply CartesianMonoidalCategory.hom_ext
  · exact hs
  · have h : a' ≫ snd _ _ ≫ 𝟙 X = b' ≫ snd _ _ ≫ 𝟙 X := hb
    rwa [Category.comp_id] at h

/-- The recursion at a fixed stage: `f(n, k, x) = sᵏ(z(n, x))`. -/
def stageIter : 𝒩.N ⊗ (𝒩.N ⊗ X) ⟶ A.total := 𝒩.iter (unitElement X 𝒩 ≫ z.arrow) s.arrow

theorem stageIter_stage : stageIter z s ≫ A.stage = snd _ _ ≫ fst _ _ := by
  refine (𝒩.iter_unique (fst _ _) (𝟙 𝒩.N) _ (fun T γ => ?_) (fun T n γ => ?_)).trans
    (𝒩.iter_unique (fst _ _) (𝟙 𝒩.N) _ (fun T γ => ?_) (fun T n γ => ?_)).symm
  · rw [← Category.assoc, stageIter, 𝒩.iter_zero, Category.assoc, Category.assoc, z.stage,
      unitElement_stage]
  · rw [← Category.assoc, stageIter, 𝒩.iter_succ, Category.comp_id, Category.assoc,
      Category.assoc, s.stage]
  · rw [lift_snd_assoc]
  · rw [lift_snd_assoc, Category.comp_id, lift_snd_assoc]

theorem stageIter_base : stageIter z s ≫ A.base = snd _ _ ≫ snd _ _ := by
  refine (𝒩.iter_unique (snd _ _) (𝟙 X) _ (fun T γ => ?_) (fun T n γ => ?_)).trans
    (𝒩.iter_unique (snd _ _) (𝟙 X) _ (fun T γ => ?_) (fun T n γ => ?_)).symm
  · rw [← Category.assoc, stageIter, 𝒩.iter_zero, Category.assoc, Category.assoc, z.base,
      unitElement_base]
  · rw [← Category.assoc, stageIter, 𝒩.iter_succ, Category.comp_id, Category.assoc,
      Category.assoc, s.base]
  · rw [lift_snd_assoc]
  · rw [lift_snd_assoc, Category.comp_id, lift_snd_assoc]

/-- The recursion commutes with restriction. -/
theorem stageIter_res {m n : T ⟶ 𝒩.N} (x : T ⟶ X) (h : 𝒩.le.Factors (lift m n))
    (k : T ⟶ 𝒩.N) : A.Res (lift k (lift n x) ≫ stageIter z s) m
      (lift k (lift m x) ≫ stageIter z s) := by
  let Γ := 𝒩.N ⊗ T
  let a : Γ ⟶ A.total := lift (fst _ _) (snd _ _ ≫ lift n x) ≫ stageIter z s
  obtain ⟨w, hw⟩ := exists_res (A := A) (a := a) (m := snd _ _ ≫ m) (by
    have e : a ≫ A.stage = snd _ _ ≫ n := by
      rw [Category.assoc, stageIter_stage, lift_snd_assoc, Category.assoc, lift_fst]
    rw [e]
    exact 𝒩.le_precomp h _)
  have hz : ∀ ⦃S : C⦄ (e : S ⟶ T), A.Res ((e ≫ lift n x) ≫ unitElement X 𝒩 ≫ z.arrow) (e ≫ m)
      ((e ≫ lift m x) ≫ unitElement X 𝒩 ≫ z.arrow) := by
    intro S e
    rw [← Category.assoc (e ≫ lift n x), ← Category.assoc (e ≫ lift m x)]
    refine z.natural ?_
    obtain ⟨b, hb⟩ := exists_res (A := 𝟙_ (InverseDiagram 𝒩 X))
      (a := (e ≫ lift n x) ≫ unitElement X 𝒩) (m := e ≫ m) (by
        rw [Category.assoc, unitElement_stage, Category.assoc, lift_fst]
        exact 𝒩.le_precomp h e)
    have eb : b = (e ≫ lift m x) ≫ unitElement X 𝒩 := by
      apply unit_total_ext
      · rw [hb.stage, Category.assoc, unitElement_stage, Category.assoc, lift_fst]
      · rw [hb.base, Category.assoc, unitElement_base, Category.assoc, lift_snd, Category.assoc,
          unitElement_base, Category.assoc, lift_snd]
    rwa [← eb]
  have key : w = lift (fst _ _) (snd _ _ ≫ lift m x) ≫ stageIter z s := by
    refine (𝒩.iter_unique (lift m x ≫ unitElement X 𝒩 ≫ z.arrow) s.arrow _ (fun S e => ?_)
      (fun S i e => ?_)).trans (𝒩.iter_unique (lift m x ≫ unitElement X 𝒩 ≫ z.arrow) s.arrow _
        (fun S e => ?_) (fun S i e => ?_)).symm
    · have h₁ := hw.comp (lift (𝒩.zeroAt S) e)
      simp only [a, ← Category.assoc, comp_lift, lift_fst, lift_snd] at h₁
      simp only [stageIter] at h₁
      rw [𝒩.iter_zero] at h₁
      refine h₁.unique ?_
      have h₃ := hz e
      rw [comp_lift] at h₃
      simpa only [Category.assoc] using h₃
    · have h₁ := hw.comp (lift (i ≫ 𝒩.succ) e)
      have h₂ := s.natural (hw.comp (lift i e))
      simp only [a, ← Category.assoc, comp_lift, lift_fst, lift_snd] at h₁ h₂
      simp only [Category.assoc, stageIter] at h₁ h₂
      rw [𝒩.iter_succ] at h₁
      exact h₁.unique h₂
    · simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
      rw [stageIter, 𝒩.iter_zero]
      simp only [Category.assoc]
    · simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
      rw [stageIter, 𝒩.iter_succ, Category.assoc]
  have h₁ := hw.comp (lift k (𝟙 T))
  rw [key] at h₁
  simp only [a, ← Category.assoc, comp_lift, lift_fst, lift_snd, Category.id_comp] at h₁
  exact h₁

/-- The arrangement `(n, (k, x)) ↦ (k, (n, x))` of the elements of `ΔN`. -/
def numeralArgument : (const X 𝒩 𝒩.N).total ⟶ 𝒩.N ⊗ (𝒩.N ⊗ X) :=
  lift (constVal X 𝒩 𝒩.N) (lift (const X 𝒩 𝒩.N).stage (const X 𝒩 𝒩.N).base)

/-- **Stagewise recursion.** -/
def constRec : const X 𝒩 𝒩.N ⟶ A where
  arrow := numeralArgument ≫ stageIter z s
  stage := by
    rw [Category.assoc, stageIter_stage, numeralArgument, lift_snd_assoc, lift_fst]
  base := by
    rw [Category.assoc, stageIter_base, numeralArgument, lift_snd_assoc, lift_snd]
  natural T a b m h := by
    have hb := h.base
    have hs := h.stage
    have hv := const_res_val h
    rw [← Category.assoc, ← Category.assoc, numeralArgument, comp_lift, comp_lift, comp_lift,
      comp_lift, hb, hs, hv]
    exact stageIter_res z s _ h.le _

variable (X 𝒩) in
/-- `0 : 1 → ΔN`. -/
def constZero : 𝟙_ (InverseDiagram 𝒩 X) ⟶ const X 𝒩 𝒩.N :=
  toConst _ (𝒩.zeroAt _) fun _ _ _ _ _ => by rw [𝒩.comp_zeroAt, 𝒩.comp_zeroAt]

theorem numeral_recursion : ∃! f : const X 𝒩 𝒩.N ⟶ A,
    constZero X 𝒩 ≫ f = z ∧ constMap X 𝒩 𝒩.succ ≫ f = f ≫ s := by
  have hzero : (constZero X 𝒩).arrow ≫ numeralArgument =
      lift (𝒩.zeroAt _) (lift (𝟙_ (InverseDiagram 𝒩 X)).stage (𝟙_ (InverseDiagram 𝒩 X)).base) := by
    rw [numeralArgument, comp_lift, comp_lift, Hom.stage, Hom.base]
    congr 1
    exact toConst_val _ _
  have hsucc : (constMap X 𝒩 𝒩.succ).arrow ≫ numeralArgument =
      lift (constVal X 𝒩 𝒩.N ≫ 𝒩.succ) (lift (const X 𝒩 𝒩.N).stage (const X 𝒩 𝒩.N).base) := by
    rw [numeralArgument, comp_lift, comp_lift, Hom.stage, Hom.base, constMap_val]
  refine ⟨constRec z s, ⟨hom_ext ?_, hom_ext ?_⟩, fun f hf => hom_ext ?_⟩
  · change (constZero X 𝒩).arrow ≫ numeralArgument ≫ stageIter z s = z.arrow
    rw [← Category.assoc, hzero, stageIter, 𝒩.iter_zero, ← Category.assoc]
    refine (congrArg (· ≫ z.arrow) (unit_total_ext ?_ ?_)).trans (Category.id_comp _)
    · rw [Category.assoc, unitElement_stage, lift_fst, Category.id_comp]
    · rw [Category.assoc, unitElement_base, lift_snd, Category.id_comp]
  · change (constMap X 𝒩 𝒩.succ).arrow ≫ numeralArgument ≫ stageIter z s =
      (numeralArgument ≫ stageIter z s) ≫ s.arrow
    rw [← Category.assoc, hsucc, stageIter, 𝒩.iter_succ, Category.assoc]
    rfl
  · -- the recursion determines a solution at every stage
    let j : 𝒩.N ⊗ (𝒩.N ⊗ X) ⟶ (const X 𝒩 𝒩.N).total :=
      constElement (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) (fst _ _)
    have hj : numeralArgument ≫ j = 𝟙 _ := by
      apply const_ext
      · rw [Category.assoc, constElement_stage, numeralArgument, lift_snd_assoc, lift_fst,
          Category.id_comp]
      · rw [Category.assoc, constElement_base, numeralArgument, lift_snd_assoc, lift_snd,
          Category.id_comp]
      · rw [Category.assoc, constElement_val, numeralArgument, lift_fst, Category.id_comp]
    have key : j ≫ f.arrow = stageIter z s := by
      refine 𝒩.iter_unique _ _ _ (fun T γ => ?_) (fun T n γ => ?_)
      · have e : lift (𝒩.zeroAt T) γ ≫ j = (γ ≫ unitElement X 𝒩) ≫ (constZero X 𝒩).arrow := by
          apply const_ext
          · rw [Category.assoc, constElement_stage, lift_snd_assoc, stage_comp, Category.assoc,
              unitElement_stage]
          · rw [Category.assoc, constElement_base, lift_snd_assoc, base_comp, Category.assoc,
              unitElement_base]
          · rw [Category.assoc, constElement_val, lift_fst, Category.assoc]
            exact ((congrArg ((γ ≫ unitElement X 𝒩) ≫ ·) (toConst_val _ _)).trans
              (𝒩.comp_zeroAt _)).symm
        rw [← Category.assoc, e, Category.assoc, ← comp_arrow, hf.1, Category.assoc]
      · have e : lift (n ≫ 𝒩.succ) γ ≫ j = (lift n γ ≫ j) ≫ (constMap X 𝒩 𝒩.succ).arrow := by
          apply const_ext
          · rw [Category.assoc, constElement_stage, lift_snd_assoc, stage_comp, Category.assoc,
              constElement_stage, lift_snd_assoc]
          · rw [Category.assoc, constElement_base, lift_snd_assoc, base_comp, Category.assoc,
              constElement_base, lift_snd_assoc]
          · rw [Category.assoc, constElement_val, lift_fst, Category.assoc, constMap_val,
              Category.assoc, ← Category.assoc j, constElement_val, lift_fst_assoc]
        rw [← Category.assoc, e, Category.assoc, ← comp_arrow, hf.2, comp_arrow, Category.assoc,
          Category.assoc]
    change f.arrow = numeralArgument ≫ stageIter z s
    rw [← key, ← Category.assoc, hj, Category.id_comp]

variable (X 𝒩) in
/-- **The numerals of the topos of trees are `ΔN`**, by stagewise recursion. -/
def numerals : NumeralObject (InverseDiagram 𝒩 X) where
  N := const X 𝒩 𝒩.N
  zero := constZero X 𝒩
  succ := constMap X 𝒩 𝒩.succ
  isNNO := ⟨fun _ z s => numeral_recursion z s⟩

end Numerals

/-! ## Powers of constant objects -/

section Powers

/-- The pair of a constant and an element at the same stage. -/
def constPair (d : T ⟶ D) (a : T ⟶ A.total) : T ⟶ (const X 𝒩 D ⊗ A).total :=
  pair (constElement (a ≫ A.stage) (a ≫ A.base) d) a (constElement_stage _ _ _)
    (constElement_base _ _ _)

theorem comp_constPair (e : S ⟶ T) (d : T ⟶ D) (a : T ⟶ A.total) :
    e ≫ constPair d a = constPair (e ≫ d) (e ≫ a) := by
  apply prod_hom_ext
  · rw [Category.assoc, constPair, pair_fst, constPair, pair_fst]
    apply const_ext
    · rw [Category.assoc, constElement_stage, constElement_stage, Category.assoc]
    · rw [Category.assoc, constElement_base, constElement_base, Category.assoc]
    · rw [Category.assoc, constElement_val, constElement_val]
  · rw [Category.assoc, constPair, pair_snd, constPair, pair_snd]

theorem eq_constPair (w : T ⟶ (const X 𝒩 D ⊗ A).total) :
    w = constPair ((w ≫ (fst (const X 𝒩 D) A).arrow) ≫ constVal X 𝒩 D)
      (w ≫ (snd (const X 𝒩 D) A).arrow) := by
  apply prod_hom_ext
  · rw [constPair, pair_fst]
    apply const_ext
    · rw [constElement_stage, fst_stage, snd_stage]
    · rw [constElement_base, fst_base, snd_base]
    · rw [constElement_val]
  · rw [constPair, pair_snd]

theorem constPair_res (d : T ⟶ D) {a a' : T ⟶ A.total} {m : T ⟶ 𝒩.N} (h : A.Res a m a') :
    (const X 𝒩 D ⊗ A).Res (constPair d a) m (constPair d a') := by
  refine (prod_res _ _ _).mpr ⟨?_, ?_⟩
  · rw [constPair, pair_fst, constPair, pair_fst, const_res]
    rw [constElement_stage, constElement_base, constElement_val, h.stage, h.base]
    exact ⟨h.le, rfl⟩
  · rw [constPair, pair_snd, constPair, pair_snd]
    exact h

/-- The transpose of a family of constant values. -/
def constCurry (g : const X 𝒩 D ⊗ A ⟶ const X 𝒩 E) : A ⟶ const X 𝒩 ((ihom D).obj E) :=
  toConst A (MonoidalClosed.curry
    (constPair (fst D A.total) (snd D A.total) ≫ g.arrow ≫ constVal X 𝒩 E)) fun T a b m h => by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      congr 1
      rw [← Category.assoc (D ◁ b), ← Category.assoc (D ◁ a), comp_constPair, comp_constPair,
        whiskerLeft_fst, whiskerLeft_fst, whiskerLeft_snd, whiskerLeft_snd]
      exact val_natural g (constPair_res _ (h.comp (snd _ _)))

/-- The evaluation of a constant family of arrows. -/
def constUncurry (f : A ⟶ const X 𝒩 ((ihom D).obj E)) : const X 𝒩 D ⊗ A ⟶ const X 𝒩 E :=
  toConst _ (lift ((fst (const X 𝒩 D) A).arrow ≫ constVal X 𝒩 D)
      ((snd (const X 𝒩 D) A).arrow ≫ f.arrow ≫ constVal X 𝒩 _) ≫
    (ihom.ev D).app E) fun T a b m h => by
      have h₁ := ((prod_res _ _ _).mp h).1
      have h₂ := ((prod_res _ _ _).mp h).2
      simp only [← Category.assoc, comp_lift]
      have e₁ := const_res_val h₁
      have e₂ := val_natural f h₂
      simp only [← Category.assoc] at e₁ e₂
      rw [e₁, e₂]

theorem constUncurry_apply (f : A ⟶ const X 𝒩 ((ihom D).obj E)) (d : T ⟶ D) (a : T ⟶ A.total) :
    constPair d a ≫ (constUncurry f).arrow ≫ constVal X 𝒩 E =
      lift d (a ≫ f.arrow ≫ constVal X 𝒩 _) ≫ (ihom.ev D).app E := by
  rw [constUncurry, toConst_val, ← Category.assoc, comp_lift, ← Category.assoc,
    ← Category.assoc _ (snd (const X 𝒩 D) A).arrow, constPair, pair_fst, pair_snd, constElement_val]

theorem constCurry_apply (g : const X 𝒩 D ⊗ A ⟶ const X 𝒩 E) (d : T ⟶ D) (a : T ⟶ A.total) :
    lift d (a ≫ (constCurry g).arrow ≫ constVal X 𝒩 _) ≫ (ihom.ev D).app E =
      constPair d a ≫ g.arrow ≫ constVal X 𝒩 E := by
  rw [constCurry, toConst_val, ← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry, ← Category.assoc, comp_constPair, lift_fst, lift_snd]

theorem constUncurry_curry (g : const X 𝒩 D ⊗ A ⟶ const X 𝒩 E) :
    constUncurry (constCurry g) = g := const_hom_ext (by
  have k := constUncurry_apply (constCurry g)
    ((𝟙 _ ≫ (fst (const X 𝒩 D) A).arrow) ≫ constVal X 𝒩 D)
    (𝟙 _ ≫ (snd (const X 𝒩 D) A).arrow)
  rw [constCurry_apply, ← eq_constPair, Category.id_comp, Category.id_comp] at k
  exact k)

theorem constCurry_uncurry (f : A ⟶ const X 𝒩 ((ihom D).obj E)) :
    constCurry (constUncurry f) = f := const_hom_ext (by
  rw [constCurry, toConst_val, constUncurry_apply]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, whiskerLeft_fst]
  · rw [lift_snd, whiskerLeft_snd])

theorem constCurry_natural (k : B ⟶ A) (g : const X 𝒩 D ⊗ A ⟶ const X 𝒩 E) :
    constCurry ((const X 𝒩 D ◁ k) ≫ g) = k ≫ constCurry g := const_hom_ext (by
  have e : (k ≫ constCurry g).arrow ≫ constVal X 𝒩 _ =
      k.arrow ≫ (constCurry g).arrow ≫ constVal X 𝒩 _ := Category.assoc _ _ _
  rw [e, constCurry, toConst_val, constCurry, toConst_val, ← MonoidalClosed.curry_natural_left]
  congr 1
  have e' : constPair (fst D B.total) (snd D B.total) ≫ (const X 𝒩 D ◁ k).arrow =
      (D ◁ k.arrow) ≫ constPair (fst D A.total) (snd D A.total) := by
    rw [comp_constPair, whiskerLeft_fst, whiskerLeft_snd]
    apply prod_hom_ext
    · rw [Category.assoc, ← comp_arrow, whiskerLeft_fst, constPair, pair_fst, constPair, pair_fst]
      apply const_ext
      · rw [constElement_stage, constElement_stage, stage_comp]
      · rw [constElement_base, constElement_base, base_comp]
      · rw [constElement_val, constElement_val]
    · rw [Category.assoc, ← comp_arrow, whiskerLeft_snd, comp_arrow, ← Category.assoc, constPair,
        pair_snd, constPair, pair_snd]
  rw [comp_arrow, Category.assoc, ← Category.assoc, e', Category.assoc])

theorem constUncurry_natural (k : B ⟶ A) (f : A ⟶ const X 𝒩 ((ihom D).obj E)) :
    constUncurry (k ≫ f) = (const X 𝒩 D ◁ k) ≫ constUncurry f := by
  rw [← constUncurry_curry ((const X 𝒩 D ◁ k) ≫ constUncurry f), constCurry_natural,
    constCurry_uncurry]

variable [MonoidalClosed (InverseDiagram 𝒩 X)]

variable (X 𝒩 D E) in
/-- **Powers of constant objects are constant**: `(ΔE)^{ΔD} ≅ Δ(E^D)`. -/
def constPower : (ihom (const X 𝒩 D)).obj (const X 𝒩 E) ≅ const X 𝒩 ((ihom D).obj E) where
  hom := constCurry ((ihom.ev (const X 𝒩 D)).app (const X 𝒩 E))
  inv := MonoidalClosed.curry (constUncurry (𝟙 _))
  hom_inv_id := by
    rw [← MonoidalClosed.curry_natural_left, ← constUncurry_natural, Category.comp_id,
      constUncurry_curry]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq, whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    rw [← constCurry_natural, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      constCurry_uncurry]

end Powers

/-! ## Constant truth sequences -/

section ConstTruth

theorem isClosed_pullVal (P : Subobject D) :
    IsClosed (const X 𝒩 D) (pull (constVal X 𝒩 D) P) := by
  intro T a b m h ha
  rw [holds_pull] at ha ⊢
  rwa [const_res_val h]

variable (X 𝒩) in
/-- `ΔP ↪ ΔD` for `P ↪ D`. -/
def constSub (P : Subobject D) : Subobject (const X 𝒩 D) := ofStages _ (isClosed_pullVal P)

theorem at_constSub (P : Subobject D) (a : T ⟶ (const X 𝒩 D).total) :
    At (constSub X 𝒩 P) a ↔ P.Factors (a ≫ constVal X 𝒩 D) := by
  rw [constSub, at_ofStages, holds_pull]

variable (X 𝒩 ρ) in
/-- **Constant truth sequences**, `ΔΩ → Ω_𝒯`: the name of `Δ1 ↪ ΔΩ`. -/
def constTruth : const X 𝒩 Ω ⟶ truth X 𝒩 ρ :=
  (truthRepresentation X 𝒩 ρ).homEquiv.symm (constSub X 𝒩 (ρ.homEquiv (𝟙 Ω)))

/-- The predicate named by a constant family of truth values. -/
theorem at_homEquiv_const (f : A ⟶ const X 𝒩 Ω) (a : T ⟶ A.total) :
    At ((truthRepresentation X 𝒩 ρ).homEquiv (f ≫ constTruth X 𝒩 ρ)) a ↔
      Truth.Holds ρ (a ≫ f.arrow ≫ constVal X 𝒩 Ω) := by
  rw [(truthRepresentation X 𝒩 ρ).homEquiv_comp]
  change At ((Subobject.pullback f).obj ((truthRepresentation X 𝒩 ρ).homEquiv
    ((truthRepresentation X 𝒩 ρ).homEquiv.symm _))) a ↔ _
  rw [Equiv.apply_symm_apply, at_pull, at_constSub, ← Truth.holds_comp, Category.comp_id,
    Category.assoc]

/-- All entries of a constant sequence are equal: it is constant across the stages. -/
theorem entry_constTruth (w : T ⟶ (const X 𝒩 Ω).total) (i : T ⟶ 𝒩.N)
    (h : 𝒩.le.Factors (lift i (w ≫ (const X 𝒩 Ω).stage))) :
    EntryAt ρ (w ≫ (constTruth X 𝒩 ρ).arrow) i ↔ Truth.Holds ρ (w ≫ constVal X 𝒩 Ω) := by
  refine (entry_characteristic ρ (constSub X 𝒩 (ρ.homEquiv (𝟙 Ω))) w i).trans ⟨?_, fun hw => ?_⟩
  · rintro ⟨b, hb, hP⟩
    rw [at_constSub, ← Truth.holds_comp, Category.comp_id, const_res_val hb] at hP
    exact hP
  · obtain ⟨b, hb⟩ := exists_res h
    refine ⟨b, hb, ?_⟩
    rw [at_constSub, ← Truth.holds_comp, Category.comp_id, const_res_val hb]
    exact hw

instance : Mono (constTruth X 𝒩 ρ) where
  right_cancellation f g e := const_hom_ext (Truth.ext (ρ := ρ) fun T a => by
    rw [← at_homEquiv_const f a, ← at_homEquiv_const g a, e])

variable (X 𝒩) in
/-- **`ΔΣ ↪ Ω_𝒯`**, by constant truth sequences. -/
def constSigma (σ : Subobject Ω) : Subobject (truth X 𝒩 ρ) :=
  Subobject.mk (constMap X 𝒩 σ.arrow ≫ constTruth X 𝒩 ρ)

/-- The elements of an image of a composite of a regular epimorphism and a mono. -/
theorem imageSubobject_eq_mk {A B D : InverseDiagram 𝒩 X} (p : A ⟶ B) [IsRegularEpi p] (m : B ⟶ D)
    [Mono m] : imageSubobject (p ≫ m) = Subobject.mk m := by
  apply le_antisymm
  · exact imageSubobject_le_mk _ _ p rfl
  · obtain ⟨l, hl⟩ := EffectiveTopos.exists_desc_of_mono p (imageSubobject (p ≫ m)).arrow
      (factorThruImageSubobject (p ≫ m)) m (imageSubobject_arrow_comp _)
    exact Subobject.mk_le_of_comm l hl

variable [MonoidalClosed (InverseDiagram 𝒩 X)]

variable (X 𝒩) in
/-- **The hit predicate of the topos of trees is constant across stages.** -/
theorem finiteHit_const (t : Subobject D) :
    finiteHit (truthRepresentation X 𝒩 ρ) (const X 𝒩 E) (constSub X 𝒩 t) =
      ((constPower X 𝒩 E D).hom ≫ constMap X 𝒩 (finiteHit ρ E t)) ≫ constTruth X 𝒩 ρ := by
  apply (truthRepresentation X 𝒩 ρ).homEquiv.injective
  apply ext_at
  intro T s
  rw [at_homEquiv_const, finiteHit, finiteHitAlong, Equiv.apply_symm_apply, at_exists, comp_arrow,
    Category.assoc, constMap_val]
  have e : s ≫ (constPower X 𝒩 E D).hom.arrow ≫ constVal X 𝒩 _ ≫ finiteHit ρ E t =
      (s ≫ (constPower X 𝒩 E D).hom.arrow ≫ constVal X 𝒩 _) ≫ finiteHit ρ E t := by
    simp only [Category.assoc]
  rw [e, Truth.holds_comp, finiteHit, finiteHitAlong, Equiv.apply_symm_apply, holds_exists]
  constructor
  · refine fun h => h.map fun S d ⟨w, hw, ht⟩ => ?_
    rw [at_pull, at_constSub] at ht
    refine ⟨lift ((w ≫ (fst (const X 𝒩 E) _).arrow) ≫ constVal X 𝒩 E)
      (d ≫ s ≫ (constPower X 𝒩 E D).hom.arrow ≫ constVal X 𝒩 _), lift_snd _ _, ?_⟩
    change (pull _ t).Factors _
    rw [holds_pull, ← Category.assoc d s, ← hw]
    change t.Factors (lift _ (_ ≫ (constCurry _).arrow ≫ _) ≫ _)
    rw [constCurry_apply, ← eq_constPair, ← Category.assoc]
    exact ht
  · refine fun h => h.map fun S d ⟨w, hw, ht⟩ => ?_
    refine ⟨constPair (w ≫ fst _ _) (d ≫ s), pair_snd _ _ _ _, ?_⟩
    rw [at_pull, at_constSub, Category.assoc, ← constCurry_apply]
    have ew : lift (w ≫ fst _ _)
        ((d ≫ s) ≫ (constPower X 𝒩 E D).hom.arrow ≫ constVal X 𝒩 _) = w := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
      · rw [lift_snd, hw, Category.assoc]
    change t.Factors (lift (w ≫ fst _ _) ((d ≫ s) ≫ (constPower X 𝒩 E D).hom.arrow ≫
      constVal X 𝒩 _) ≫ (ihom.ev E).app D)
    rw [ew]
    exact (holds_pull _ _ _).mp ht

variable (X 𝒩) in
/-- **The stream dominance of the topos of trees is `ΔΣ ↪ Ω_𝒯`.** Here `Σ` is the image of the
hit predicate `2^N → Ω` of the base, and the left side is the image of the hit predicate
`(Δ2)^{ΔN} → Ω_𝒯`. -/
theorem streamDominance_eq (t : Subobject D) :
    rosoliniImage (finiteHit (truthRepresentation X 𝒩 ρ) (numerals X 𝒩).N (constSub X 𝒩 t)) =
      constSigma (ρ := ρ) X 𝒩 (rosoliniImage (finiteHit ρ 𝒩.N t)) := by
  let h := finiteHit ρ 𝒩.N t
  have : IsRegularEpi (factorThruImageSubobject h) := by
    unfold factorThruImageSubobject
    infer_instance
  have := constMap_isRegularEpi (X := X) (𝒩 := 𝒩) (factorThruImageSubobject h)
  have e : finiteHit (truthRepresentation X 𝒩 ρ) (numerals X 𝒩).N (constSub X 𝒩 t) =
      ((constPower X 𝒩 𝒩.N D).hom ≫ constMap X 𝒩 (factorThruImageSubobject h)) ≫
        constMap X 𝒩 (rosoliniImage h).arrow ≫ constTruth X 𝒩 ρ := by
    refine (finiteHit_const X 𝒩 t).trans ?_
    have k : constMap X 𝒩 (factorThruImageSubobject h) ≫ constMap X 𝒩 (rosoliniImage h).arrow =
        constMap X 𝒩 h :=
      (constMap_comp _ _).symm.trans (congrArg (constMap X 𝒩) (imageSubobject_arrow_comp h))
    rw [← k]
    simp only [Category.assoc]
  have : IsRegularEpi ((constPower X 𝒩 𝒩.N D).hom ≫ constMap X 𝒩 (factorThruImageSubobject h)) :=
    inferInstance
  change imageSubobject _ = _
  rw [e, imageSubobject_eq_mk]
  rfl

end ConstTruth

/-! ## Classification by `ΔΣ` -/

section Classification

variable (A) in
/-- The elements at the stage zero. -/
def zeroStage : Subobject A.total := equalizerSubobject A.stage (𝒩.zeroAt A.total)

theorem factors_zeroStage (a : T ⟶ A.total) :
    (zeroStage A).Factors a ↔ a ≫ A.stage = 𝒩.zeroAt T := by
  rw [zeroStage, equalizerSubobject_factors_iff, 𝒩.comp_zeroAt]

/-- `B₀ ↪ A₀`. -/
def zeroPart (F : Subobject A) : Subobject (zeroStage A : C) :=
  (Subobject.pullback (zeroStage A).arrow).obj (stages F)

theorem factors_zeroPart (F : Subobject A) (a : T ⟶ (zeroStage A : C)) :
    (zeroPart F).Factors a ↔ At F (a ≫ (zeroStage A).arrow) := holds_pull _ _ _

/-- `Bᵢ = (r₀ᵢ)⁻¹ B₀` for all `i`. -/
def IsInitial (F : Subobject A) : Prop :=
  ∀ ⦃T : C⦄ {a a₀ : T ⟶ A.total}, A.Res a (𝒩.zeroAt T) a₀ → (At F a ↔ At F a₀)

theorem exists_zero (a : T ⟶ A.total) : ∃ a₀ : T ⟶ A.total, A.Res a (𝒩.zeroAt T) a₀ :=
  exists_res (𝒩.zero_le _)

variable {σ : Subobject Ω}

/-- **Classification by `ΔΣ`**: `B ↪ A` is classified exactly when `B₀` is classified by `Σ` and
`Bᵢ = (r₀ᵢ)⁻¹ B₀` for all `i`. -/
theorem admissible_iff (F : Subobject A) :
    Admissible (truthRepresentation X 𝒩 ρ) (constSigma X 𝒩 σ) F ↔
      Admissible ρ σ (zeroPart F) ∧ IsInitial F := by
  have hS : ∀ f : A ⟶ truth X 𝒩 ρ, (constSigma X 𝒩 σ).Factors f ↔
      ∃ g : A ⟶ const X 𝒩 (σ : C), g ≫ constMap X 𝒩 σ.arrow ≫ constTruth X 𝒩 ρ = f := fun f => by
    rw [constSigma, Subobject.mk_factors_iff]
    rfl
  have h₀ : Admissible (truthRepresentation X 𝒩 ρ) (constSigma X 𝒩 σ) F ↔
      ∃ g : A ⟶ const X 𝒩 (σ : C),
        (truthRepresentation X 𝒩 ρ).homEquiv (g ≫ constMap X 𝒩 σ.arrow ≫ constTruth X 𝒩 ρ) = F := by
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := (hS _).mp (Subobject.factors_comp_arrow f)
      exact ⟨g, by rw [hg]⟩
    · rintro ⟨g, rfl⟩
      have k := (hS _).mpr ⟨g, rfl⟩
      exact ⟨(constSigma X 𝒩 σ).factorThru _ k, by rw [Subobject.factorThru_arrow]⟩
  have hv : ∀ (g : A ⟶ const X 𝒩 (σ : C)) ⦃T : C⦄ (a : T ⟶ A.total),
      At ((truthRepresentation X 𝒩 ρ).homEquiv
        (g ≫ constMap X 𝒩 σ.arrow ≫ constTruth X 𝒩 ρ)) a ↔
          Truth.Holds ρ (a ≫ (g.arrow ≫ constVal X 𝒩 _) ≫ σ.arrow) := fun g T a => by
    rw [← Category.assoc g, at_homEquiv_const, comp_arrow, Category.assoc, constMap_val,
      Category.assoc]
  rw [h₀]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨(zeroStage A).arrow ≫ g.arrow ≫ constVal X 𝒩 _, ?_⟩, fun T a a₀ h => ?_⟩
    · refine eq_of_holds fun T a => ?_
      rw [factors_zeroPart, hv, ← Truth.holds_comp]
      simp only [Category.assoc]
    · rw [hv, hv, ← Category.assoc a, ← Category.assoc a₀, val_natural g h]
  · rintro ⟨⟨f, hf⟩, hF⟩
    obtain ⟨r, hr⟩ := exists_zero (𝟙 A.total)
    have hr₀ : (zeroStage A).Factors r := (factors_zeroStage r).mpr hr.stage
    let k : A.total ⟶ (σ : C) := (zeroStage A).factorThru r hr₀ ≫ f
    have hres : ∀ ⦃T : C⦄ (a : T ⟶ A.total), A.Res a (𝒩.zeroAt T) (a ≫ r) := fun T a => by
      have k := hr.comp a
      rwa [Category.comp_id, 𝒩.comp_zeroAt] at k
    refine ⟨toConst A k fun T a b m h => ?_, ext_at fun T a => ?_⟩
    · have e : b ≫ r = a ≫ r := (h.trans (hres b)).unique (hres a)
      have e' : b ≫ (zeroStage A).factorThru r hr₀ = a ≫ (zeroStage A).factorThru r hr₀ :=
        (cancel_mono (zeroStage A).arrow).mp (by
          rw [Category.assoc, Category.assoc, Subobject.factorThru_arrow, e])
      rw [← Category.assoc, e', Category.assoc]
    · rw [hv, toConst_val, hF (hres a)]
      have e : a ≫ ((zeroStage A).factorThru r hr₀ ≫ f) ≫ σ.arrow =
          (a ≫ (zeroStage A).factorThru r hr₀) ≫ f ≫ σ.arrow := by simp only [Category.assoc]
      rw [e, Truth.holds_comp, hf, factors_zeroPart, Category.assoc, Subobject.factorThru_arrow]

/-- **`ΔΣ` is a dominance** when `Σ` is one: the criterion is closed under composition. -/
theorem isDominance_constSigma (hσ : IsDominance ρ σ) :
    IsDominance (truthRepresentation X 𝒩 ρ) (constSigma X 𝒩 σ) where
  total A := (admissible_iff _).mpr ⟨by
    have e : zeroPart (⊤ : Subobject A) = ⊤ := eq_of_holds fun T a => by
      rw [factors_zeroPart]
      exact iff_of_true (at_top _) (holds_top _)
    rw [e]
    exact hσ.total _, fun T a a₀ _ => iff_of_true (at_top _) (at_top _)⟩
  comp {U V W} m n _ _ hm hn := by
    obtain ⟨hm₀, hmi⟩ := (admissible_iff _).mp hm
    obtain ⟨hn₀, hni⟩ := (admissible_iff _).mp hn
    refine (admissible_iff _).mpr ⟨?_, fun T a a₀ h => ?_⟩
    · -- the parts at zero compose
      have hv : ∀ ⦃T : C⦄ (v : T ⟶ V.total), (zeroStage V).Factors v ↔
          (zeroStage W).Factors (v ≫ n.arrow) := fun T v => by
        rw [factors_zeroStage, factors_zeroStage, stage_comp]
      have k₁ : (zeroStage W).Factors ((zeroStage V).arrow ≫ n.arrow) :=
        (hv _).mp (Subobject.factors_self _)
      let n₀ : (zeroStage V : C) ⟶ (zeroStage W : C) := (zeroStage W).factorThru _ k₁
      have hn₀' : n₀ ≫ (zeroStage W).arrow = (zeroStage V).arrow ≫ n.arrow :=
        Subobject.factorThru_arrow _ _ _
      have : Mono n₀ := by
        have : Mono (n₀ ≫ (zeroStage W).arrow) := by rw [hn₀']; infer_instance
        exact mono_of_mono n₀ (zeroStage W).arrow
      let m₀ := (zeroPart (Subobject.mk m)).arrow
      have e₁ : zeroPart (Subobject.mk n) = Subobject.mk n₀ := eq_of_holds fun T a => by
        rw [factors_zeroPart, at_mk, Subobject.mk_factors_iff]
        constructor
        · rintro ⟨b, hb⟩
          have kb : (zeroStage V).Factors b := (hv b).mpr (by
            rw [hb]; exact Subobject.factors_comp_arrow a)
          refine ⟨(zeroStage V).factorThru b kb, (cancel_mono (zeroStage W).arrow).mp ?_⟩
          refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn₀').trans ?_)
          rw [← Category.assoc, Subobject.factorThru_arrow, hb]
        · rintro ⟨b, hb⟩
          refine ⟨b ≫ (zeroStage V).arrow, ?_⟩
          rw [Category.assoc, ← hn₀', ← Category.assoc]
          exact congrArg (· ≫ (zeroStage W).arrow) hb
      have e₂ : zeroPart (Subobject.mk (m ≫ n)) = Subobject.mk (m₀ ≫ n₀) :=
        eq_of_holds fun T a => by
          rw [factors_zeroPart, at_mk, Subobject.mk_factors_iff]
          constructor
          · rintro ⟨b, hb⟩
            rw [comp_arrow, ← Category.assoc] at hb
            have kb : (zeroStage V).Factors (b ≫ m.arrow) := (hv _).mpr (by
              rw [hb]; exact Subobject.factors_comp_arrow a)
            have kc : (zeroPart (Subobject.mk m)).Factors
                ((zeroStage V).factorThru (b ≫ m.arrow) kb) := by
              rw [factors_zeroPart, Subobject.factorThru_arrow, at_mk]
              exact ⟨b, rfl⟩
            refine ⟨(zeroPart (Subobject.mk m)).factorThru _ kc,
              (cancel_mono (zeroStage W).arrow).mp ?_⟩
            change (_ ≫ (zeroPart (Subobject.mk m)).arrow ≫ n₀) ≫ _ = _
            rw [← Category.assoc, Subobject.factorThru_arrow, Category.assoc, hn₀',
              ← Category.assoc, Subobject.factorThru_arrow, hb]
          · rintro ⟨b, hb⟩
            have kb : At (Subobject.mk m) ((b ≫ m₀) ≫ (zeroStage V).arrow) :=
              (factors_zeroPart _ _).mp (Subobject.factors_comp_arrow b)
            obtain ⟨c, hc⟩ := (at_mk _ _).mp kb
            refine ⟨c, ?_⟩
            rw [comp_arrow, ← Category.assoc, hc, Category.assoc, ← hn₀', ← Category.assoc,
              Category.assoc b]
            exact congrArg (· ≫ (zeroStage W).arrow) hb
      rw [e₂]
      have hm₀' : Admissible ρ σ (Subobject.mk m₀) := by
        rw [Subobject.mk_arrow]
        exact hm₀
      rw [e₁] at hn₀
      exact hσ.comp m₀ n₀ hm₀' hn₀
    · constructor
      · exact fun ha => ha.res h
      · intro ha
        obtain ⟨u, hu⟩ := (at_mk _ _).mp ha
        rw [comp_arrow, ← Category.assoc] at hu
        obtain ⟨v, hv⟩ := (at_mk n a).mp ((hni h).mpr ((at_mk n a₀).mpr ⟨_, hu⟩))
        obtain ⟨v₀, hv₀⟩ := exists_zero v
        have ev : v₀ = u ≫ m.arrow := by
          have k := n.natural hv₀
          rw [hv] at k
          exact (cancel_mono n.arrow).mp ((k.unique h).trans hu.symm)
        obtain ⟨w, hw⟩ := (at_mk m v).mp ((hmi hv₀).mpr ((at_mk m v₀).mpr ⟨u, ev.symm⟩))
        exact (at_mk _ _).mpr ⟨w, by rw [comp_arrow, ← Category.assoc, hw, hv]⟩

end Classification

end InverseDiagram

end EffectiveDomainTheory
