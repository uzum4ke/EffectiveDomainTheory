import EffectiveDomainTheory.PartialFunctions.Guarded.IdealImages
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseConstants
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedSuprema

/-!
# Constant diagrams of posets and of algebras (used in Definition 36.7)

* **`ΔP`** for a poset `P` (`InverseDiagram.constants`): every stage is `P`, and restriction does
  not change the value.
* **`ΔK`** for an algebra `K` of `J_Σ` (`InverseDiagram.constantAlgebra`): the stages are algebras
  and the restrictions are morphisms of algebras. Its family of algebras over `N × X` is the
  constant family `K`, the pullback of `K` along `N × X → 1`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Constant posets -/

section Posets

variable (X 𝒩) (P Q : OmegaCat ρ)

/-- The order of the values. -/
def constantOrder : Subobject (const X 𝒩 P.carrier ⊗ const X 𝒩 P.carrier).total :=
  pull (lift ((fst (const X 𝒩 P.carrier) (const X 𝒩 P.carrier)).arrow ≫ constVal X 𝒩 P.carrier)
    ((snd (const X 𝒩 P.carrier) (const X 𝒩 P.carrier)).arrow ≫ constVal X 𝒩 P.carrier)) P.matrix

variable {P} in
theorem factors_constantOrder (w : T ⟶ (const X 𝒩 P.carrier ⊗ const X 𝒩 P.carrier).total) :
    (constantOrder X 𝒩 P).Factors w ↔ P.relates
      ((w ≫ (fst (const X 𝒩 P.carrier) (const X 𝒩 P.carrier)).arrow) ≫ constVal X 𝒩 P.carrier)
      ((w ≫ (snd (const X 𝒩 P.carrier) (const X 𝒩 P.carrier)).arrow) ≫ constVal X 𝒩 P.carrier) := by
  rw [constantOrder, holds_pull, comp_lift, Category.assoc, Category.assoc]

theorem isClosed_constantOrder : IsClosed _ (constantOrder X 𝒩 P) := by
  intro T w w' m h hw
  rw [factors_constantOrder] at hw ⊢
  have h' := (prod_res _ _ _).mp h
  rwa [const_res_val h'.1, const_res_val h'.2]

theorem constantOrder_refl ⦃T : InverseDiagram 𝒩 X⦄ (f : T ⟶ const X 𝒩 P.carrier) :
    (ofStages _ (isClosed_constantOrder X 𝒩 P)).Factors (lift f f) :=
  (factors_iff_at _ _).mpr ((at_ofStages _ _ _).mpr ((factors_constantOrder X 𝒩 _).mpr (by
    rw [← comp_arrow, ← comp_arrow, lift_fst, lift_snd]
    exact P.refl _)))

theorem constantOrder_trans ⦃T : InverseDiagram 𝒩 X⦄ {f g h : T ⟶ const X 𝒩 P.carrier}
    (hfg : (ofStages _ (isClosed_constantOrder X 𝒩 P)).Factors (lift f g))
    (hgh : (ofStages _ (isClosed_constantOrder X 𝒩 P)).Factors (lift g h)) :
    (ofStages _ (isClosed_constantOrder X 𝒩 P)).Factors (lift f h) := by
  have k₁ := (factors_constantOrder X 𝒩 _).mp ((at_ofStages _ _ _).mp ((factors_iff_at _ _).mp hfg))
  have k₂ := (factors_constantOrder X 𝒩 _).mp ((at_ofStages _ _ _).mp ((factors_iff_at _ _).mp hgh))
  refine (factors_iff_at _ _).mpr ((at_ofStages _ _ _).mpr ((factors_constantOrder X 𝒩 _).mpr ?_))
  rw [← comp_arrow, ← comp_arrow, lift_fst, lift_snd] at k₁ k₂ ⊢
  exact P.trans k₁ k₂

/-- **`ΔP`**, the constant diagram on a poset. -/
def constants : OmegaCat (truthRepresentation X 𝒩 ρ) :=
  OmegaCat.ofMatrix (A := const X 𝒩 P.carrier) (ofStages _ (isClosed_constantOrder X 𝒩 P))
    (constantOrder_refl X 𝒩 P) (constantOrder_trans X 𝒩 P)

@[simp] theorem constants_carrier : (constants X 𝒩 P).carrier = const X 𝒩 P.carrier := rfl

variable {X 𝒩 P Q}

/-- The order of `ΔP` is the order of the values. -/
theorem below_constants (a b : T ⟶ (const X 𝒩 P.carrier).total) : Below (constants X 𝒩 P) a b ↔
    a ≫ (const X 𝒩 P.carrier).stage = b ≫ (const X 𝒩 P.carrier).stage ∧
      a ≫ (const X 𝒩 P.carrier).base = b ≫ (const X 𝒩 P.carrier).base ∧
        P.relates (a ≫ constVal X 𝒩 P.carrier) (b ≫ constVal X 𝒩 P.carrier) := by
  have e : (constants X 𝒩 P).matrix = ofStages _ (isClosed_constantOrder X 𝒩 P) := by
    exact OmegaCat.matrix_ofMatrix _ (constantOrder_refl X 𝒩 P) (constantOrder_trans X 𝒩 P)
  constructor
  · intro h
    refine ⟨h.stage, h.base, ?_⟩
    obtain ⟨w, rfl, rfl, hw⟩ := h
    rw [e, at_ofStages, factors_constantOrder] at hw
    exact hw
  · rintro ⟨hs, hb, h⟩
    refine (related_iff_pair hs hb).mpr ?_
    rw [e, at_ofStages, factors_constantOrder]
    have k₁ := pair_fst a b hs hb
    have k₂ := pair_snd a b hs hb
    rw [k₁, k₂]
    exact h

theorem separated_constants (h : P.IsSeparated) : (constants X 𝒩 P).IsSeparated := by
  intro T f g hfg hgf
  obtain ⟨hs, hb, h₁⟩ := (below_constants _ _).mp ((below_iff f g).mp hfg)
  obtain ⟨-, -, h₂⟩ := (below_constants _ _).mp ((below_iff g f).mp hgf)
  exact hom_ext (const_ext hs hb (h h₁ h₂))

variable (X 𝒩) in
/-- `Δf` for a monotone map. -/
def constantsMap (f : P ⟶ Q) : constants X 𝒩 P ⟶ constants X 𝒩 Q :=
  ofMonotone (P := constants X 𝒩 P) (Q := constants X 𝒩 Q) (constMap X 𝒩 f.arrow) fun T a b h => by
    obtain ⟨hs, hb, h⟩ := (below_constants _ _).mp h
    refine (below_constants _ _).mpr
      ⟨(stage_comp (constMap X 𝒩 f.arrow) a).trans (hs.trans (stage_comp _ b).symm),
        (base_comp (constMap X 𝒩 f.arrow) a).trans (hb.trans (base_comp _ b).symm), ?_⟩
    · rw [Category.assoc, Category.assoc, constMap_val, ← Category.assoc, ← Category.assoc]
      exact f.map_rel h

end Posets

/-! ## Constant algebras -/

section Algebras

variable [∀ S : C, MonoidalClosed (Over S)] (X 𝒩) (K : (Admitted.submonad ρ σ).Algebra)

private theorem exists_constantJoin :
    ∃ v : (idealFamily σ (constants X 𝒩 K.A)).left ⟶ K.A.carrier,
      ∀ ⦃T : C⦄ (I : T ⟶ (idealFamily σ (constants X 𝒩 K.A)).left) (z : T ⟶ K.A.carrier),
        K.A.relates (I ≫ v) z ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ (const X 𝒩 K.A.carrier).total),
          InIdeal (σ := σ) (P := constants X 𝒩 K.A) a (e ≫ I) →
            K.A.relates (a ≫ constVal X 𝒩 K.A.carrier) (e ≫ z) := by
  let P := constants X 𝒩 K.A
  have hf : ∀ {T : C} (a : T ⟶ P.carrier.total) (t : T ⟶ (idealFamily σ P).left),
      lift a t ≫ fst P.carrier.total _ ≫ constVal X 𝒩 K.A.carrier =
        a ≫ constVal X 𝒩 K.A.carrier := fun a t => lift_fst_assoc _ _ _
  obtain ⟨J, hJ⟩ := exists_image (σ := σ) (P := P) (K := K.A) (𝟙 _)
    (f := fst P.carrier.total _ ≫ constVal X 𝒩 K.A.carrier) fun S t a b h =>
      (congrArg₂ K.A.relates (hf a t) (hf b t)).mpr ((below_constants a b).mp h).2.2
  refine ⟨J ≫ K.a.arrow, fun T I z => ?_⟩
  rw [← Category.assoc, (Admitted.submonad ρ σ).algebra_sup_le K]
  constructor
  · intro h S e a ha
    refine h e _ ?_
    rw [← Category.assoc]
    refine (hJ (e ≫ I) _).mpr (Locally.here ⟨a, ?_, ?_⟩)
    · rw [Category.id_comp, Category.comp_id]
      exact ha
    · rw [Category.id_comp, Category.id_comp]
      exact (congrArg (K.A.relates _) (hf a _)).mpr (K.A.refl _)
  · intro h S e p hp
    rw [← Category.assoc] at hp
    obtain ⟨V, d, hd, a, ha, hpa⟩ := (hJ (e ≫ I) p).mp hp
    refine K.A.reflect d (K.A.trans hpa ?_)
    refine (congrArg (K.A.relates · _) (hf a _)).mpr ?_
    have k := h (d ≫ e) a (by rwa [Category.comp_id, ← Category.assoc] at ha)
    rwa [Category.assoc] at k

/-- The supremum of an admitted ideal of the constant family `K`. -/
def constantJoin : (idealFamily σ (constants X 𝒩 K.A)).left ⟶ K.A.carrier :=
  (exists_constantJoin X 𝒩 K).choose

variable {X 𝒩 K}

theorem constantJoin_le (I : T ⟶ (idealFamily σ (constants X 𝒩 K.A)).left)
    (z : T ⟶ K.A.carrier) : K.A.relates (I ≫ constantJoin X 𝒩 K) z ↔ ∀ ⦃S : C⦄ (e : S ⟶ T)
      (a : S ⟶ (const X 𝒩 K.A.carrier).total),
        InIdeal (σ := σ) (P := constants X 𝒩 K.A) a (e ≫ I) →
          K.A.relates (a ≫ constVal X 𝒩 K.A.carrier) (e ≫ z) :=
  (exists_constantJoin X 𝒩 K).choose_spec I z

variable (X 𝒩 K) in
/-- The supremum, at the stage and base point of the ideal. -/
def constantSupremum :
    (idealFamily σ (constants X 𝒩 K.A)).left ⟶ (const X 𝒩 K.A.carrier).total :=
  constElement (idealStage σ _) (idealBase σ _) (constantJoin X 𝒩 K)

theorem comp_constantSupremum (I : T ⟶ (idealFamily σ (constants X 𝒩 K.A)).left) :
    I ≫ constantSupremum X 𝒩 K = constElement (I ≫ idealStage σ (constants X 𝒩 K.A))
      (I ≫ idealBase σ (constants X 𝒩 K.A)) (I ≫ constantJoin X 𝒩 K) := by
  refine (comp_lift _ _ _).trans ?_
  exact congrArg (lift _) (comp_lift _ _ _)

/-- Restriction does not change the supremum. -/
theorem constantJoin_res {I I' : T ⟶ (idealFamily σ (constants X 𝒩 K.A)).left} {m : T ⟶ 𝒩.N}
    (h : IdealRes I m I') : I' ≫ constantJoin X 𝒩 K = I ≫ constantJoin X 𝒩 K := by
  have key : ∀ z : T ⟶ K.A.carrier, K.A.relates (I' ≫ constantJoin X 𝒩 K) z ↔
      K.A.relates (I ≫ constantJoin X 𝒩 K) z := by
    intro z
    rw [constantJoin_le, constantJoin_le]
    constructor
    · intro k S e a ha
      obtain ⟨a', hr⟩ := exists_res (A := const X 𝒩 K.A.carrier) (a := a) (m := e ≫ m) (by
        have k' := 𝒩.le_precomp h.le e
        refine (congrArg (fun t => 𝒩.le.Factors (lift (e ≫ m) t)) ?_).mpr k'
        exact ha.stage.trans (Category.assoc _ _ _))
      have k' := k e a' (h.sub e a a' ha hr)
      rwa [const_res_val hr] at k'
    · intro k S e b hb
      obtain ⟨V, c, hc, a, a', ha, hr, hba⟩ := h.dense e b hb
      refine K.A.reflect c ?_
      have k' := k (c ≫ e) a (by rwa [Category.assoc])
      have k₂ := ((below_constants _ _).mp hba).2.2
      rw [const_res_val hr, Category.assoc] at k₂
      refine K.A.trans k₂ ?_
      rwa [Category.assoc] at k'
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

variable (X 𝒩 K) in
theorem isStagedSup_constant : IsStagedSup σ (constants X 𝒩 K.A) (constantSupremum X 𝒩 K) where
  over := by
    refine (comp_lift _ _ _).trans ?_
    refine (congrArg₂ lift (constElement_stage _ _ _) (constElement_base _ _ _)).trans ?_
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  sup_le T I b hs hb := by
    rw [comp_constantSupremum]
    refine (below_constants _ _).trans ?_
    rw [constElement_stage, constElement_base, constElement_val, constantJoin_le]
    constructor
    · rintro ⟨-, -, h⟩ S e a ha
      refine (below_constants _ _).mpr ⟨?_, ?_, ?_⟩
      · refine ha.stage.trans ?_
        rw [Category.assoc, Category.assoc]
        exact congrArg (e ≫ ·) hs.symm
      · refine ha.base.trans ?_
        rw [Category.assoc, Category.assoc]
        exact congrArg (e ≫ ·) hb.symm
      · rw [Category.assoc]
        exact h e a ha
    · intro h
      refine ⟨hs.symm, hb.symm, fun S e a ha => ?_⟩
      have k := ((below_constants _ _).mp (h e a ha)).2.2
      rwa [Category.assoc] at k
  res T I I' m h := by
    rw [comp_constantSupremum, comp_constantSupremum]
    refine (const_res _ _ _).mpr ⟨?_, ?_⟩
    · rw [constElement_stage]
      exact h.le
    · rw [constElement_base, constElement_val, h.stage, h.base, constantJoin_res h]

variable (X 𝒩 K) in
/-- **`ΔK`**: the constant diagram on an algebra is a diagram of algebras. -/
def constantAlgebra : StagedAlgebra ρ σ (const X 𝒩 K.A.carrier) :=
  (isStagedSup_constant X 𝒩 K).stagedAlgebra
    (separated_constants ((Admitted.submonad ρ σ).algebra_separated K))

end Algebras

end InverseDiagram

end EffectiveDomainTheory
