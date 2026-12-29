import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraElgot
import EffectiveDomainTheory.DomainTheory.LiftedAlgebras

/-!
# Sums of observed dcpos and their effective points (Theorem 34.11, semantic comparison)

The equations `X → (Y + X)⊥` to which the semantic comparison applies have a disjoint sum of
observed dcpos in their target. We construct it and show that the comparison functor
`K : EDcpoΣ → AΣ` preserves it.

* **Every ideal is admitted for the dominance `Ω`** (`FullIdeals.inclIso`), so dcpos are the
  algebras of `J_Ω` (`FullIdeals.full`, `FullIdeals.ofFull`), and a map of `J_Ω`-algebras is a
  Scott-continuous map (`FullIdeals.scottOf`). The disjoint sum of Lemma 34.7, for `J_Ω`, is
  therefore the disjoint sum of dcpos (`FullIdeals.sumDcpo`).
* **Observations.** An upper predicate on `D + E` is determined by its restrictions, and every pair
  of upper predicates is the pair of restrictions of one (`OmegaCat.IsDisjointSum.upper_ext`,
  `OmegaCat.IsDisjointSum.exists_upper`). The observations of the sum are the predicates both of
  whose restrictions are observations (`ObservedDcpo.factors_sum_obs`). This is a coproduct of
  observed dcpos (`ObservedDcpo.sumIsColimit`).
* **Effective points.** `PtΣ(D + E)` is the disjoint sum of `PtΣ D` and `PtΣ E`
  (`Partial.points_isDisjointSum`), so `K D + K E ≅ K(D + E)` in `AΣ` (`Partial.sumPointsIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ : C}

/-! ## Upper predicates on a disjoint sum -/

namespace OmegaCat.IsDisjointSum

open Upper

variable {P Q M : OmegaCat ρ} {i : P ⟶ M} {j : Q ⟶ M}

/-- An upper predicate on a disjoint sum is determined by its restrictions. -/
theorem upper_ext (h : IsDisjointSum i j) {U V : Γ ⟶ (Upper.obj M).carrier}
    (h₁ : U ≫ comap i = V ≫ comap i) (h₂ : U ≫ comap j = V ≫ comap j) : U = V := by
  have key : ∀ {U V : Γ ⟶ (Upper.obj M).carrier}, U ≫ comap i = V ≫ comap i →
      U ≫ comap j = V ≫ comap j → ∀ ⦃T : C⦄ (e : T ⟶ Γ) (z : T ⟶ M.carrier),
        Mem M z (e ≫ U) → Mem M z (e ≫ V) := by
    intro U V h₁ h₂ T e z hz
    have step : ∀ {R : OmegaCat ρ} (k : R ⟶ M), U ≫ comap k = V ≫ comap k →
        ∀ ⦃S : C⦄ (d : S ⟶ T) (x : S ⟶ R.carrier), d ≫ z = x ≫ k.arrow →
          (Upper.family M).Factors (d ≫ lift z (e ≫ V)) := by
      intro R k hk S d x hx
      have hz' : (Upper.family M).Factors (d ≫ lift z (e ≫ U)) := holds_precomp hz d
      rw [comp_lift, hx, ← Category.assoc] at hz' ⊢
      have k₁ := (mem_comap k x ((d ≫ e) ≫ U)).mpr hz'
      rw [Category.assoc, hk, ← Category.assoc] at k₁
      exact (mem_comap k x ((d ≫ e) ≫ V)).mp k₁
    exact h.union.cases z (R := Upper.family M) (w := lift z (e ≫ V)) (step i h₁) (step j h₂)
  exact Upper.ext M fun T e z => ⟨key h₁ h₂ e z, key h₁.symm h₂.symm e z⟩

/-- **A pair of upper predicates on the summands is one upper predicate on the sum.** -/
theorem exists_upper (h : IsDisjointSum i j) (U : Γ ⟶ (Upper.obj P).carrier)
    (V : Γ ⟶ (Upper.obj Q).carrier) :
    ∃ W : Γ ⟶ (Upper.obj M).carrier, W ≫ comap i = U ∧ W ≫ comap j = V := by
  have hU := h.union.of_isPullback (firstProjection_pullback Γ i.arrow)
    (firstProjection_pullback Γ j.arrow)
  -- the truth value of `x ∈ U` on the first summand and of `y ∈ V` on the second
  obtain ⟨g, h₁, h₂⟩ := hU.exists_desc
    (Truth.name ρ (pull (P.carrier ◁ U) (Upper.family P)))
    (Truth.name ρ (pull (Q.carrier ◁ V) (Upper.family Q)))
  let F : Subobject (M.carrier ⊗ Γ) := ρ.homEquiv g
  have side : ∀ {R : OmegaCat ρ} (k : R ⟶ M) (A : Γ ⟶ (Upper.obj R).carrier),
      k.arrow ▷ Γ ≫ g = Truth.name ρ (pull (R.carrier ◁ A) (Upper.family R)) →
        ∀ ⦃T : C⦄ (p : T ⟶ R.carrier) (t : T ⟶ Γ),
          F.Factors (lift (p ≫ k.arrow) t) ↔ Mem R p (t ≫ A) := by
    intro R k A hk T p t
    rw [← Truth.holds_comp, ← lift_whiskerRight, Category.assoc, hk, Truth.holds_comp]
    rw [show ρ.homEquiv (Truth.name ρ (pull (R.carrier ◁ A) (Upper.family R))) =
      pull (R.carrier ◁ A) (Upper.family R) from ρ.homEquiv.apply_symm_apply _, holds_pull,
      lift_whiskerLeft]
  have s₁ := side i U h₁
  have s₂ := side j V h₂
  have hF : IsUpper M F := by
    intro T t x y hxy hx
    change F.Factors (lift y t)
    refine h.union.cases x (R := F) (w := lift y t) (fun S d a ha => ?_) (fun S d b hb => ?_)
    · have k := M.reindex d hxy
      rw [ha] at k
      obtain ⟨c, hc⟩ := h.exists_left_of_ge k
      rw [← hc] at k
      have hx' : F.Factors (d ≫ lift x t) := holds_precomp hx d
      rw [comp_lift, ha, s₁] at hx'
      rw [comp_lift, ← hc, s₁]
      exact Upper.upper P (h.left_full k) hx'
    · have k := M.reindex d hxy
      rw [hb] at k
      obtain ⟨c, hc⟩ := h.symm.exists_left_of_ge k
      rw [← hc] at k
      have hx' : F.Factors (d ≫ lift x t) := holds_precomp hx d
      rw [comp_lift, hb, s₂] at hx'
      rw [comp_lift, ← hc, s₂]
      exact Upper.upper Q (h.right_full k) hx'
  refine ⟨Upper.encode M F hF, Upper.ext P fun T e p => ?_, Upper.ext Q fun T e q => ?_⟩
  · rw [← Category.assoc, mem_comap, mem_encode]
    exact s₁ p e
  · rw [← Category.assoc, mem_comap, mem_encode]
    exact s₂ q e

end OmegaCat.IsDisjointSum

/-! ## Dcpos as algebras for `J_Ω` -/

namespace FullIdeals

/-- The submonad `J_Ω` of the dominance of all truth values. -/
abbrev submonad (ρ : SubobjectRepresentableBy Ω) : IdealSubmonad ρ :=
  Admitted.submonad ρ (⊤ : Subobject Ω)

/-- Every ideal is admitted for the dominance of all truth values. -/
theorem factors_locus (P : OmegaCat ρ) (I : Γ ⟶ (Ideal.obj P).carrier) :
    ((submonad ρ).locus P).Factors I :=
  (Admitted.factors_iff ⊤ P _).mpr fun _ _ _ => Subobject.top_factors _

/-- `J_Ω P ≅ Idl P`. -/
def inclIso (P : OmegaCat ρ) : (submonad ρ).obj P ≅ Ideal.obj P where
  hom := (submonad ρ).incl P
  inv := (submonad ρ).corestrict (𝟙 _) (factors_locus P _)
  hom_inv_id := (submonad ρ).hom_ext (by
    rw [Category.assoc, (submonad ρ).corestrict_incl, Category.comp_id, Category.id_comp])
  inv_hom_id := (submonad ρ).corestrict_incl _ _

@[simp] theorem inclIso_hom (P : OmegaCat ρ) : (inclIso P).hom = (submonad ρ).incl P := rfl

instance (P : OmegaCat ρ) : IsIso ((submonad ρ).incl P) := (inclIso P).isIso_hom

/-- **A dcpo is an algebra for `J_Ω`.** -/
abbrev full : Ideal.Algebra ρ ⥤ (submonad ρ).Algebra :=
  Monad.algebraFunctorOfMonadHom (Admitted.inclusion ρ (⊤ : Subobject Ω))

theorem full_obj_a (D : Ideal.Algebra ρ) : (full.obj D).a = (submonad ρ).incl D.A ≫ D.a := rfl

/-- A monotone map which preserves suprema of `J_Ω`-ideals is Scott-continuous. -/
def scottOf {D E : Ideal.Algebra ρ} (f : D.A ⟶ E.A)
    (h : (submonad ρ).map f ≫ (full.obj E).a = (full.obj D).a ≫ f) : D ⟶ E where
  f := f
  h := by
    apply (cancel_epi ((submonad ρ).incl D.A)).mp
    change (submonad ρ).incl D.A ≫ Ideal.completionFunctor.map f ≫ E.a = _
    rw [← Category.assoc, ← (submonad ρ).map_incl, Category.assoc]
    exact h.trans (Category.assoc _ _ _)

@[simp] theorem scottOf_f {D E : Ideal.Algebra ρ} (f : D.A ⟶ E.A)
    (h : (submonad ρ).map f ≫ (full.obj E).a = (full.obj D).a ≫ f) : (scottOf f h).f = f := rfl

/-- **An algebra for `J_Ω` is a dcpo** on the same poset. -/
def ofFull (A : (submonad ρ).Algebra) : Ideal.Algebra ρ :=
  Ideal.algebraOfSup ((inclIso A.A).inv ≫ A.a) ((submonad ρ).algebra_separated A) (by
    have h := Ideal.adjoint_comp (OmegaFunctor.isAdjoint_of_iso (inclIso A.A).symm)
      ((submonad ρ).algebra_sup_adjoint A)
    have e : (submonad ρ).unit A.A ≫ (inclIso A.A).symm.inv = Ideal.yoneda A.A :=
      (submonad ρ).unit_incl A.A
    rw [e] at h
    exact h)

@[simp] theorem ofFull_A (A : (submonad ρ).Algebra) : (ofFull A).A = A.A := rfl

theorem full_ofFull_a (A : (submonad ρ).Algebra) : (full.obj (ofFull A)).a = A.a := by
  change (submonad ρ).incl A.A ≫ (inclIso A.A).inv ≫ A.a = A.a
  exact (inclIso A.A).hom_inv_id_assoc _

section Sum

variable [HasFiniteCoproducts C] (D E : Ideal.Algebra ρ)

/-- **The disjoint sum of two dcpos**, on the disjoint sum of their posets. -/
def sumDcpo : Ideal.Algebra ρ :=
  ofFull (Admitted.sumAlgebra (Subobject.top_factors _) (full.obj D) (full.obj E))

@[simp] theorem sumDcpo_A : (sumDcpo D E).A = OmegaCat.sum D.A E.A := rfl

theorem full_sumDcpo_a : (full.obj (sumDcpo D E)).a =
    Admitted.sumStructure (Subobject.top_factors _) (full.obj D) (full.obj E) :=
  full_ofFull_a _

/-- The left injection, as a Scott-continuous map. -/
def dcpoInl : D ⟶ sumDcpo D E :=
  scottOf (OmegaCat.sumInl D.A E.A) (by
    rw [full_sumDcpo_a]
    exact Admitted.map_inl_sumStructure (Subobject.top_factors _) (full.obj D) (full.obj E))

/-- The right injection, as a Scott-continuous map. -/
def dcpoInr : E ⟶ sumDcpo D E :=
  scottOf (OmegaCat.sumInr D.A E.A) (by
    rw [full_sumDcpo_a]
    exact Admitted.map_inr_sumStructure (Subobject.top_factors _) (full.obj D) (full.obj E))

@[simp] theorem dcpoInl_f : (dcpoInl D E).f = OmegaCat.sumInl D.A E.A := rfl

@[simp] theorem dcpoInr_f : (dcpoInr D E).f = OmegaCat.sumInr D.A E.A := rfl

variable {D E}

/-- Copairing of Scott-continuous maps. -/
def dcpoDesc {Z : Ideal.Algebra ρ} (f : D ⟶ Z) (g : E ⟶ Z) : sumDcpo D E ⟶ Z :=
  scottOf (OmegaCat.sumDesc f.f g.f) (by
    rw [full_sumDcpo_a]
    exact (Admitted.sumAlgebraDesc (Subobject.top_factors _) (full.map f) (full.map g)).h)

@[simp] theorem dcpoDesc_f {Z : Ideal.Algebra ρ} (f : D ⟶ Z) (g : E ⟶ Z) :
    (dcpoDesc f g).f = OmegaCat.sumDesc f.f g.f := rfl

open Upper in
omit [HasFiniteCoproducts C] in
/-- Restriction of `sup* W = W†` along the image of a Scott-continuous map. -/
theorem restrict_scott {Z : Ideal.Algebra ρ} (k : D ⟶ Z) {W : Γ ⟶ (Upper.obj Z.A).carrier}
    (h : IsScott D (W ≫ comap k.f)) :
    ((W ≫ comap Z.a) ≫ comap ((submonad ρ).incl Z.A)) ≫ comap ((submonad ρ).map k.f) =
      ((W ≫ Upper.dagger Z.A) ≫ comap ((submonad ρ).incl Z.A)) ≫
        comap ((submonad ρ).map k.f) := by
  have e : ∀ V : Γ ⟶ (Upper.obj (Ideal.obj Z.A)).carrier,
      (V ≫ comap ((submonad ρ).incl Z.A)) ≫ comap ((submonad ρ).map k.f) =
        (V ≫ comap (Ideal.completionFunctor.map k.f)) ≫ comap ((submonad ρ).incl D.A) := by
    intro V
    rw [Category.assoc, ← comap_comp, (submonad ρ).map_incl, comap_comp, Category.assoc]
  rw [e, e]
  congr 1
  have hk : Ideal.completionFunctor.map k.f ≫ Z.a = D.a ≫ k.f := k.h
  rw [Category.assoc, ← comap_comp, hk, comap_comp, ← Category.assoc, h, Category.assoc,
    Category.assoc, Upper.dagger_lowerImage]

open Upper in
/-- **An upper predicate on the sum is Scott open when its restrictions are.** -/
theorem isScott_sum {W : Γ ⟶ (Upper.obj (sumDcpo D E).A).carrier}
    (h₁ : IsScott D (W ≫ comap (OmegaCat.sumInl D.A E.A)))
    (h₂ : IsScott E (W ≫ comap (OmegaCat.sumInr D.A E.A))) : IsScott (sumDcpo D E) W := by
  have hJ : OmegaCat.IsDisjointSum ((submonad ρ).map (OmegaCat.sumInl D.A E.A))
      ((submonad ρ).map (OmegaCat.sumInr D.A E.A)) :=
    Admitted.map_isDisjointSum (Subobject.top_factors _) (OmegaCat.sum_isDisjointSum D.A E.A)
  have k := hJ.upper_ext (restrict_scott (dcpoInl D E) h₁) (restrict_scott (dcpoInr D E) h₂)
  have k' := congrArg (· ≫ comap (inclIso (sumDcpo D E).A).inv) k
  have c : ∀ V : Γ ⟶ (Upper.obj (Ideal.obj (sumDcpo D E).A)).carrier,
      (V ≫ comap ((submonad ρ).incl (sumDcpo D E).A)) ≫ comap (inclIso (sumDcpo D E).A).inv =
        V := by
    intro V
    rw [Category.assoc, ← comap_comp]
    have e : (inclIso (sumDcpo D E).A).inv ≫ (submonad ρ).incl (sumDcpo D E).A = 𝟙 _ :=
      (inclIso (sumDcpo D E).A).inv_hom_id
    rw [e, comap_id, Category.comp_id]
  exact (c _).symm.trans (k'.trans (c _))

end Sum

end FullIdeals

/-! ## The sum of observed dcpos -/

namespace ObservedDcpo

open Upper FullIdeals

variable [HasFiniteCoproducts C] (X Y : ObservedDcpo ρ σ)

/-- The upper predicates on the sum both of whose restrictions are observations. -/
def sumObs : Subobject (Upper.obj (sumDcpo X.dcpo Y.dcpo).A).carrier :=
  pull (comap (OmegaCat.sumInl X.dcpo.A Y.dcpo.A)) X.obs ⊓
    pull (comap (OmegaCat.sumInr X.dcpo.A Y.dcpo.A)) Y.obs

theorem factors_sumObs (W : Γ ⟶ (Upper.obj (sumDcpo X.dcpo Y.dcpo).A).carrier) :
    (sumObs X Y).Factors W ↔
      X.obs.Factors (W ≫ comap (OmegaCat.sumInl X.dcpo.A Y.dcpo.A)) ∧
        Y.obs.Factors (W ≫ comap (OmegaCat.sumInr X.dcpo.A Y.dcpo.A)) := by
  rw [sumObs, holds_inf, holds_pull, holds_pull]

theorem isScott_sumObs ⦃T : C⦄ (W : T ⟶ (Upper.obj (sumDcpo X.dcpo Y.dcpo).A).carrier)
    (hW : (sumObs X Y).Factors W) : IsScott (sumDcpo X.dcpo Y.dcpo) W :=
  have h := (factors_sumObs X Y W).mp hW
  isScott_sum (X.scott _ h.1) (Y.scott _ h.2)

/-- **The disjoint sum of two observed dcpos.** -/
def sum : ObservedDcpo ρ σ :=
  ofGenerators (sumDcpo X.dcpo Y.dcpo) (sumObs X Y) (isScott_sumObs X Y)

@[simp] theorem sum_dcpo : (sum X Y).dcpo = sumDcpo X.dcpo Y.dcpo := rfl

/-- The left injection is effective. -/
def sumInl : X ⟶ sum X Y :=
  homOfGenerators X (hG := isScott_sumObs X Y) (dcpoInl X.dcpo Y.dcpo) fun _ V hV =>
    ((factors_sumObs X Y V).mp hV).1

/-- The right injection is effective. -/
def sumInr : Y ⟶ sum X Y :=
  homOfGenerators Y (hG := isScott_sumObs X Y) (dcpoInr X.dcpo Y.dcpo) fun _ V hV =>
    ((factors_sumObs X Y V).mp hV).2

@[simp] theorem sumInl_arrow : (sumInl X Y).map.f.arrow = coprod.inl := rfl

@[simp] theorem sumInr_arrow : (sumInr X Y).map.f.arrow = coprod.inr := rfl

/-- **The observations of the sum are the predicates both of whose restrictions are
observations.** -/
theorem factors_sum_obs (W : Γ ⟶ (Upper.obj (sum X Y).dcpo.A).carrier) :
    (sum X Y).obs.Factors W ↔
      X.obs.Factors (W ≫ comap (OmegaCat.sumInl X.dcpo.A Y.dcpo.A)) ∧
        Y.obs.Factors (W ≫ comap (OmegaCat.sumInr X.dcpo.A Y.dcpo.A)) :=
  ⟨fun h => ⟨(sumInl X Y).preserves W h, (sumInr X Y).preserves W h⟩,
    fun h => generator_mem (hG := isScott_sumObs X Y) ((factors_sumObs X Y W).mpr h)⟩

variable {X Y}

/-- Copairing of effective maps. -/
def sumDesc {Z : ObservedDcpo ρ σ} (f : X ⟶ Z) (g : Y ⟶ Z) : sum X Y ⟶ Z where
  map := dcpoDesc f.map g.map
  preserves T V hV := (factors_sum_obs X Y _).mpr ⟨by
      rw [Category.assoc, ← comap_comp, dcpoDesc_f, OmegaCat.sumInl_desc]
      exact f.preserves V hV, by
      rw [Category.assoc, ← comap_comp, dcpoDesc_f, OmegaCat.sumInr_desc]
      exact g.preserves V hV⟩

@[simp] theorem sumDesc_arrow {Z : ObservedDcpo ρ σ} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (sumDesc f g).map.f.arrow = coprod.desc f.map.f.arrow g.map.f.arrow := rfl

variable (X Y) in
/-- **The disjoint sum is a coproduct of observed dcpos.** -/
def sumIsColimit : IsColimit (BinaryCofan.mk (sumInl X Y) (sumInr X Y)) :=
  BinaryCofan.IsColimit.mk _ (fun f g => sumDesc f g)
    (fun f g => hom_ext (OmegaCat.sumInl_desc f.map.f g.map.f))
    (fun f g => hom_ext (OmegaCat.sumInr_desc f.map.f g.map.f))
    (fun f g _ h₁ h₂ => hom_ext (OmegaCat.sum_hom_ext
      ((congrArg (fun k => k.map.f) h₁).trans (OmegaCat.sumInl_desc f.map.f g.map.f).symm)
      ((congrArg (fun k => k.map.f) h₂).trans (OmegaCat.sumInr_desc f.map.f g.map.f).symm)))

end ObservedDcpo

/-! ## Effective points of a sum -/

namespace Partial

open ObservedDcpo (pts pointsFunctor)

variable [HasFiniteCoproducts C] (X Y : ObservedDcpo ρ σ)

omit [HasFiniteCoproducts C] in
/-- An element of a summand is an effective point exactly when it is one in the sum. -/
theorem pts_of_summand {Z W : ObservedDcpo ρ σ} (k : Z ⟶ W)
    (hk : ∀ ⦃S : C⦄ (U : S ⟶ (Upper.obj Z.dcpo.A).carrier), Z.obs.Factors U →
      ∃ V : S ⟶ (Upper.obj W.dcpo.A).carrier, W.obs.Factors V ∧ V ≫ Upper.comap k.map.f = U)
    (z : T ⟶ Z.dcpo.A.carrier) : (pts W).Factors (z ≫ k.map.f.arrow) ↔ (pts Z).Factors z := by
  constructor
  · intro h
    refine (Points.factors_points_iff _).mpr fun S e U hU => ?_
    obtain ⟨V, hV, rfl⟩ := hk U hU
    rw [← Points.value_comap, Category.assoc]
    exact (Points.factors_points_iff _).mp h e V hV
  · intro h
    have e : z ≫ k.map.f.arrow = ((pts Z).factorThru z h ≫ pointsFunctor.map k) ≫
        (pts W).arrow := by
      rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, Subobject.factorThru_arrow_assoc]
    rw [e]
    exact Subobject.factors_comp_arrow _

theorem pts_inl (x : T ⟶ X.dcpo.A.carrier) :
    (pts (ObservedDcpo.sum X Y)).Factors (x ≫ (ObservedDcpo.sumInl X Y).map.f.arrow) ↔
      (pts X).Factors x :=
  pts_of_summand _ (fun S U hU => by
    obtain ⟨W, h₁, h₂⟩ := (OmegaCat.sum_isDisjointSum X.dcpo.A Y.dcpo.A).exists_upper U
      (toUnit S ≫ Upper.top Y.dcpo.A)
    exact ⟨W, (ObservedDcpo.factors_sum_obs X Y W).mpr
      ⟨by rwa [h₁], by rw [h₂]; exact ObservedDcpo.obs_top Y S⟩, h₁⟩) x

theorem pts_inr (y : T ⟶ Y.dcpo.A.carrier) :
    (pts (ObservedDcpo.sum X Y)).Factors (y ≫ (ObservedDcpo.sumInr X Y).map.f.arrow) ↔
      (pts Y).Factors y :=
  pts_of_summand _ (fun S U hU => by
    obtain ⟨W, h₁, h₂⟩ := (OmegaCat.sum_isDisjointSum X.dcpo.A Y.dcpo.A).exists_upper
      (toUnit S ≫ Upper.top X.dcpo.A) U
    exact ⟨W, (ObservedDcpo.factors_sum_obs X Y W).mpr
      ⟨by rw [h₁]; exact ObservedDcpo.obs_top X S, by rwa [h₂]⟩, h₂⟩) y

omit [HasFiniteCoproducts C] in
/-- The effective points of a summand are the points of the sum lying in it. -/
theorem pts_isPullback {Z W : ObservedDcpo ρ σ} (k : Z ⟶ W)
    (hk : ∀ ⦃T : C⦄ (z : T ⟶ Z.dcpo.A.carrier),
      (pts W).Factors (z ≫ k.map.f.arrow) → (pts Z).Factors z) :
    IsPullback (pointsFunctor.map k) (pts Z).arrow (pts W).arrow k.map.f.arrow :=
  ⟨⟨ObservedDcpo.pointsFunctor_map_arrow k⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (pts Z).factorThru s.snd (hk s.snd (by
      rw [← s.condition]
      exact Subobject.factors_comp_arrow _)))
    (fun s => (cancel_mono (pts W).arrow).mp (by
      rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow,
        Subobject.factorThru_arrow_assoc, s.condition]))
    (fun s => Subobject.factorThru_arrow _ _ _)
    (fun s m _ h₂ => (cancel_mono (pts Z).arrow).mp (by
      rw [h₂, Subobject.factorThru_arrow]))⟩⟩

variable (hD : IsDominance ρ σ)

/-- **`PtΣ(D + E)` is the disjoint sum of `PtΣ D` and `PtΣ E`.** -/
theorem points_isDisjointSum :
    OmegaCat.IsDisjointSum ((pointAlgebra hD).map (ObservedDcpo.sumInl X Y)).f
      ((pointAlgebra hD).map (ObservedDcpo.sumInr X Y)).f := by
  have hs := OmegaCat.sum_isDisjointSum X.dcpo.A Y.dcpo.A
  -- the underlying elements of images of points
  have e₁ : ∀ {T : C} (a : T ⟶ (pts X : C)),
      (a ≫ pointsFunctor.map (ObservedDcpo.sumInl X Y)) ≫
        (pts (ObservedDcpo.sum X Y)).arrow =
          (a ≫ (pts X).arrow) ≫ (OmegaCat.sumInl X.dcpo.A Y.dcpo.A).arrow := by
    intro T a
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, Category.assoc]
    rfl
  have e₂ : ∀ {T : C} (b : T ⟶ (pts Y : C)),
      (b ≫ pointsFunctor.map (ObservedDcpo.sumInr X Y)) ≫
        (pts (ObservedDcpo.sum X Y)).arrow =
          (b ≫ (pts Y).arrow) ≫ (OmegaCat.sumInr X.dcpo.A Y.dcpo.A).arrow := by
    intro T b
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, Category.assoc]
    rfl
  have r : ∀ {T : C} {a b : T ⟶ (pts (ObservedDcpo.sum X Y) : C)},
      ((pointAlgebra hD).obj (ObservedDcpo.sum X Y)).A.relates a b ↔
        (OmegaCat.sum X.dcpo.A Y.dcpo.A).relates
          (a ≫ (pts (ObservedDcpo.sum X Y)).arrow) (b ≫ (pts (ObservedDcpo.sum X Y)).arrow) :=
    OmegaCat.induced_relates _ _ _ _
  exact
    { union := hs.union.of_isPullback
        (pts_isPullback _ fun T z => (pts_inl X Y z).mp)
        (pts_isPullback _ fun T z => (pts_inr X Y z).mp)
      left_full := fun T a b h => by
        have h' := r.mp h
        refine (OmegaCat.induced_relates X.dcpo.A (pts X).arrow a b).mpr (hs.left_full ?_)
        exact (congrArg₂ (OmegaCat.sum X.dcpo.A Y.dcpo.A).relates (e₁ a) (e₁ b)).mp h'
      right_full := fun T a b h => by
        have h' := r.mp h
        refine (OmegaCat.induced_relates Y.dcpo.A (pts Y).arrow a b).mpr (hs.right_full ?_)
        exact (congrArg₂ (OmegaCat.sum X.dcpo.A Y.dcpo.A).relates (e₂ a) (e₂ b)).mp h'
      left_right := fun T a b h => hs.left_right
        ((congrArg₂ (OmegaCat.sum X.dcpo.A Y.dcpo.A).relates (e₁ a) (e₂ b)).mp (r.mp h))
      right_left := fun T b a h => hs.right_left
        ((congrArg₂ (OmegaCat.sum X.dcpo.A Y.dcpo.A).relates (e₂ b) (e₁ a)).mp (r.mp h)) }

section Algebras

variable [HasFiniteCoproducts (Admitted.monad ρ σ).Algebra] (hb : σ.Factors (Truth.bot ρ))

/-- The underlying isomorphism of posets. -/
def sumPointsOrderIso :
    ((pointAlgebra hD).obj X ⨿ (pointAlgebra hD).obj Y).A ≅
      ((pointAlgebra hD).obj (ObservedDcpo.sum X Y)).A :=
  (Admitted.isDisjointSum_of_isColimit hb _ _
    (coprodIsCoprod ((pointAlgebra hD).obj X) ((pointAlgebra hD).obj Y))).isColimit
      |>.coconePointUniqueUpToIso (points_isDisjointSum X Y hD).isColimit

/-- **The semantic comparison preserves the sum**: `K D + K E ≅ K(D + E)` in `AΣ`. -/
def sumPointsIso : (pointAlgebra hD).obj X ⨿ (pointAlgebra hD).obj Y ≅
    (pointAlgebra hD).obj (ObservedDcpo.sum X Y) :=
  (Admitted.submonad ρ σ).algebraIsoOfIso (sumPointsOrderIso X Y hD hb)

theorem inl_sumPointsIso : coprod.inl ≫ (sumPointsIso X Y hD hb).hom =
    (pointAlgebra hD).map (ObservedDcpo.sumInl X Y) :=
  Monad.Algebra.Hom.ext (IsColimit.comp_coconePointUniqueUpToIso_hom
    (Admitted.isDisjointSum_of_isColimit hb _ _
      (coprodIsCoprod ((pointAlgebra hD).obj X) ((pointAlgebra hD).obj Y))).isColimit
    (points_isDisjointSum X Y hD).isColimit ⟨WalkingPair.left⟩)

theorem inr_sumPointsIso : coprod.inr ≫ (sumPointsIso X Y hD hb).hom =
    (pointAlgebra hD).map (ObservedDcpo.sumInr X Y) :=
  Monad.Algebra.Hom.ext (IsColimit.comp_coconePointUniqueUpToIso_hom
    (Admitted.isDisjointSum_of_isColimit hb _ _
      (coprodIsCoprod ((pointAlgebra hD).obj X) ((pointAlgebra hD).obj Y))).isColimit
    (points_isDisjointSum X Y hD).isColimit ⟨WalkingPair.right⟩)

end Algebras

end Partial

end EffectiveDomainTheory
