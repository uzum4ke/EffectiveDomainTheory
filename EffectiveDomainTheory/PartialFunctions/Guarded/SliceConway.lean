import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedConway
import EffectiveDomainTheory.Semidecidability.PartialMapClassifier
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Guarded recursion in slices (Theorem 34.19)

Let `D` be a cartesian category with pullbacks and a pointed endofunctor `next : 1 → ▷`.

* **The delayed fibre** (`delayed`). Over `S` the shift of `q : A → S` is `S ×_{▷S} ▷A`, where the
  leg from `S` is `next_S`. The pointing `delayedNext` is induced by `q` and `next_A`.
* If `▷` has a left adjoint `P` and `p : P → 1` is the transpose of `next`, then
  `R_S F_S(q) ≅ S ×_{▷S} ▷A`, where `F_S = p_S*` and `R_S(H) = S ×_{▷PS} ▷H` (`delayedIso`).
* **Change of slice** (`delayedPullback`): `u* ▷_S(q) ≅ ▷_Y(u* q)` when `▷` preserves pullbacks. The
  comparisons are compatible with the pointing, and those for identities and composites agree by
  their projections (`delayedPullback_next`, `delayedPullback_id`, `delayedPullback_comp`).
* **Guarded fixed points in every slice** (`GuardedFixedPoints.over`). For `h : Z ×_S ▷_S A → A`
  there is a unique solution `h♯ : Z → A` over `S`. The equation is one between partial maps
  `Z × ▷(A_⊥) ⇀ A` in `D`, defined on the delayed fibre. Its solution is total by Löb induction
  (`LoebRule`).
* So the guarded Conway identities and the guarded trace hold in every slice
  (`GuardedFixedPoints.overTrace`), and solutions are preserved by pullback
  (`GuardedFixedPoints.pullback_dagger`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

variable {D : Type u} [Category.{v} D] [Regular D] {L : D ⥤ D} (p : 𝟭 D ⟶ L)

/-! ## The delayed fibres -/

section Delayed

/-- **The delayed fibre** `S ×_{▷S} ▷A` of `q : A → S`. -/
def delayed (S : D) : Over S ⥤ Over S := Over.post L ⋙ Over.pullback (pointing p S)

variable {S : D} (A : Over S)

/-- The projection of the delayed fibre to `▷A`. -/
abbrev delayedFst : ((delayed p S).obj A).left ⟶ L.obj A.left :=
  pullback.fst (L.map A.hom) (pointing p S)

theorem delayed_isPullback :
    IsPullback (delayedFst p A) ((delayed p S).obj A).hom (L.map A.hom) (pointing p S) :=
  IsPullback.of_hasPullback _ _

@[reassoc] theorem delayed_map_fst {A B : Over S} (f : A ⟶ B) :
    ((delayed p S).map f).left ≫ delayedFst p B = delayedFst p A ≫ L.map f.left :=
  pullback.lift_fst _ _ _

variable {p A} in
theorem delayed_hom_ext {Y : Over S} {f g : Y ⟶ (delayed p S).obj A}
    (h : f.left ≫ delayedFst p A = g.left ≫ delayedFst p A) : f = g :=
  Over.OverMorphism.ext
    ((delayed_isPullback p A).hom_ext h ((Over.w f).trans (Over.w g).symm))

/-- The arrow into a delayed fibre given by its component in `▷A`. -/
def delayedLift {Y : Over S} (a : Y.left ⟶ L.obj A.left)
    (h : a ≫ L.map A.hom = Y.hom ≫ pointing p S) : Y ⟶ (delayed p S).obj A :=
  Over.homMk ((delayed_isPullback p A).lift a Y.hom h) ((delayed_isPullback p A).lift_snd _ _ _)

@[reassoc] theorem delayedLift_fst {Y : Over S} (a : Y.left ⟶ L.obj A.left)
    (h : a ≫ L.map A.hom = Y.hom ≫ pointing p S) :
    (delayedLift p A a h).left ≫ delayedFst p A = a :=
  (delayed_isPullback p A).lift_fst _ _ _

/-- The map from `A` into its delayed fibre. -/
def delayedNextApp : A ⟶ (delayed p S).obj A :=
  delayedLift p A (pointing p A.left) (pointing_natural p A.hom).symm

@[reassoc] theorem delayedNextApp_fst :
    (delayedNextApp p A).left ≫ delayedFst p A = pointing p A.left := delayedLift_fst _ _ _ _

/-- **The pointing of the delayed fibre**, induced by `q` and `next_A`. -/
def delayedNext (S : D) : 𝟭 (Over S) ⟶ delayed p S where
  app A := delayedNextApp p A
  naturality A B f := by
    refine delayed_hom_ext ?_
    change (f.left ≫ (delayedNextApp p B).left) ≫ delayedFst p B =
      ((delayedNextApp p A).left ≫ ((delayed p S).map f).left) ≫ delayedFst p B
    rw [Category.assoc, delayedNextApp_fst, Category.assoc, delayed_map_fst,
      delayedNextApp_fst_assoc, pointing_natural]

theorem pointing_delayedNext : pointing (delayedNext p S) A = delayedNextApp p A := rfl

end Delayed

/-! ## The delayed fibres as `R_S F_S` -/

section Adjoint

variable {P : D ⥤ D} (adj : P ⊣ L) (π : P ⟶ 𝟭 D)

/-- `R_S(H) = S ×_{▷PS} ▷H`, along the unit. -/
abbrev priorRight (S : D) : Over (P.obj S) ⥤ Over S :=
  Over.post L ⋙ Over.pullback (adj.unit.app S)

/-- `F_S = p_S*`. -/
abbrev priorPullback (S : D) : Over S ⥤ Over (P.obj S) := Over.pullback (π.app S)

variable [PreservesLimitsOfShape WalkingCospan L]
variable (hp : ∀ S, pointing p S = adj.unit.app S ≫ L.map (π.app S))

include hp in
/-- Pasting the two pullbacks. -/
theorem priorRight_isPullback {S : D} (A : Over S) :
    IsPullback (pullback.fst (L.map (pullback.snd A.hom (π.app S))) (adj.unit.app S) ≫
      L.map (pullback.fst A.hom (π.app S)))
      ((priorPullback π S ⋙ priorRight adj S).obj A).hom (L.map A.hom) (pointing p S) := by
  rw [hp S]
  exact (IsPullback.of_hasPullback (L.map (pullback.snd A.hom (π.app S)))
    (adj.unit.app S)).paste_horiz ((IsPullback.of_hasPullback A.hom (π.app S)).map L)

/-- **`R_S F_S(q) ≅ S ×_{▷S} ▷A`**, naturally in `q`. -/
def delayedIso (S : D) : priorPullback π S ⋙ priorRight adj S ≅ delayed p S :=
  NatIso.ofComponents
    (fun A => Over.isoMk ((priorRight_isPullback p adj π hp A).isoIsPullback _ _
      (delayed_isPullback p A)) (IsPullback.isoIsPullback_hom_snd _ _ _ _))
    (fun {A B} f => by
      refine delayed_hom_ext ?_
      change (((priorPullback π S ⋙ priorRight adj S).map f).left ≫
        ((priorRight_isPullback p adj π hp B).isoIsPullback _ _ (delayed_isPullback p B)).hom) ≫
          delayedFst p B = (((priorRight_isPullback p adj π hp A).isoIsPullback _ _
            (delayed_isPullback p A)).hom ≫ ((delayed p S).map f).left) ≫ delayedFst p B
      rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, Category.assoc, delayed_map_fst,
        IsPullback.isoIsPullback_hom_fst_assoc, Category.assoc, ← L.map_comp]
      have e₁ : ((priorPullback π S ⋙ priorRight adj S).map f).left ≫
          pullback.fst (L.map (pullback.snd B.hom (π.app S))) (adj.unit.app S) =
          pullback.fst (L.map (pullback.snd A.hom (π.app S))) (adj.unit.app S) ≫
            L.map ((priorPullback π S).map f).left := pullback.lift_fst _ _ _
      have e₂ : ((priorPullback π S).map f).left ≫ pullback.fst B.hom (π.app S) =
          pullback.fst A.hom (π.app S) ≫ f.left := pullback.lift_fst _ _ _
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ L.map (pullback.fst B.hom (π.app S))) e₁).trans ?_)
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc, ← L.map_comp, e₂])

/-- The projection of the comparison to `▷A`. -/
theorem delayedIso_fst {S : D} (A : Over S) :
    ((delayedIso p adj π hp S).hom.app A).left ≫ delayedFst p A =
      pullback.fst (L.map (pullback.snd A.hom (π.app S))) (adj.unit.app S) ≫
        L.map (pullback.fst A.hom (π.app S)) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

end Adjoint

/-! ## Change of slice -/

section Change

variable [PreservesLimitsOfShape WalkingCospan L]
variable {S Y W : D} (u : Y ⟶ S) (w : W ⟶ Y) (A : Over S)

omit [PreservesLimitsOfShape WalkingCospan L] in
theorem delayedPullback_isPullback_left :
    IsPullback (pullback.fst ((delayed p S).obj A).hom u ≫ delayedFst p A)
      ((Over.pullback u).obj ((delayed p S).obj A)).hom (L.map A.hom) (u ≫ pointing p S) :=
  (IsPullback.of_hasPullback ((delayed p S).obj A).hom u).paste_horiz (delayed_isPullback p A)

theorem delayedPullback_isPullback_right :
    IsPullback (delayedFst p ((Over.pullback u).obj A) ≫ L.map (pullback.fst A.hom u))
      ((delayed p Y).obj ((Over.pullback u).obj A)).hom (L.map A.hom) (u ≫ pointing p S) := by
  rw [pointing_natural p u]
  exact (delayed_isPullback p ((Over.pullback u).obj A)).paste_horiz
    ((IsPullback.of_hasPullback A.hom u).map L)

variable {p u A} in
/-- Arrows into the delayed fibre of `u* q` are determined by their projection to `▷A`. -/
theorem delayedPullback_hom_ext {Z : Over Y}
    {f g : Z ⟶ (delayed p Y).obj ((Over.pullback u).obj A)}
    (h : f.left ≫ delayedFst p ((Over.pullback u).obj A) ≫ L.map (pullback.fst A.hom u) =
      g.left ≫ delayedFst p ((Over.pullback u).obj A) ≫ L.map (pullback.fst A.hom u)) : f = g :=
  Over.OverMorphism.ext ((delayedPullback_isPullback_right p u A).hom_ext h
    ((Over.w f).trans (Over.w g).symm))

/-- The comparison `u* ▷_S(q) ≅ ▷_Y(u* q)`. -/
def delayedPullbackIso : (Over.pullback u).obj ((delayed p S).obj A) ≅
    (delayed p Y).obj ((Over.pullback u).obj A) :=
  Over.isoMk ((delayedPullback_isPullback_left p u A).isoIsPullback _ _
    (delayedPullback_isPullback_right p u A)) (IsPullback.isoIsPullback_hom_snd _ _ _ _)

/-- The projection of the comparison to `▷A`. -/
@[reassoc] theorem delayedPullbackIso_fst : (delayedPullbackIso p u A).hom.left ≫
    delayedFst p ((Over.pullback u).obj A) ≫ L.map (pullback.fst A.hom u) =
      pullback.fst ((delayed p S).obj A).hom u ≫ delayedFst p A :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

variable {A} in
@[reassoc] theorem pullback_map_fst {B : Over S} (f : A ⟶ B) :
    ((Over.pullback u).map f).left ≫ pullback.fst B.hom u = pullback.fst A.hom u ≫ f.left :=
  pullback.lift_fst _ _ _

/-- **`u* ▷_S(q) ≅ ▷_Y(u* q)`**, naturally in `q`. -/
def delayedPullback : delayed p S ⋙ Over.pullback u ≅ Over.pullback u ⋙ delayed p Y :=
  NatIso.ofComponents (delayedPullbackIso p u) fun {A B} f => by
    refine delayedPullback_hom_ext ?_
    change (((Over.pullback u).map ((delayed p S).map f)).left ≫
      (delayedPullbackIso p u B).hom.left) ≫ _ = ((delayedPullbackIso p u A).hom.left ≫
        ((delayed p Y).map ((Over.pullback u).map f)).left) ≫ _
    rw [Category.assoc, delayedPullbackIso_fst, pullback_map_fst_assoc, delayed_map_fst,
      Category.assoc, delayed_map_fst_assoc, ← L.map_comp, pullback_map_fst, L.map_comp,
      delayedPullbackIso_fst_assoc]

/-- The comparison is compatible with the pointing. -/
theorem delayedPullback_next : (Over.pullback u).map (delayedNextApp p A) ≫
    (delayedPullbackIso p u A).hom = delayedNextApp p ((Over.pullback u).obj A) := by
  refine delayedPullback_hom_ext ?_
  change (((Over.pullback u).map (delayedNextApp p A)).left ≫
    (delayedPullbackIso p u A).hom.left) ≫ _ = _
  rw [Category.assoc, delayedPullbackIso_fst, pullback_map_fst_assoc, delayedNextApp_fst,
    delayedNextApp_fst_assoc]
  exact pointing_natural p _

/-- The canonical isomorphism `1* q ≅ q`. -/
def pullbackIdIso : (Over.pullback (𝟙 S)).obj A ≅ A :=
  Over.isoMk (asIso (pullback.fst A.hom (𝟙 S)))
    (pullback.condition.trans (Category.comp_id _))

/-- The canonical isomorphism `w* (u* q) ≅ (u w)* q`. -/
def pullbackCompIso : (Over.pullback w).obj ((Over.pullback u).obj A) ≅
    (Over.pullback (w ≫ u)).obj A :=
  Over.isoMk (((IsPullback.of_hasPullback (pullback.snd A.hom u) w).paste_horiz
    (IsPullback.of_hasPullback A.hom u)).isoIsPullback _ _
      (IsPullback.of_hasPullback A.hom (w ≫ u))) (IsPullback.isoIsPullback_hom_snd _ _ _ _)

@[reassoc] theorem pullbackCompIso_fst : (pullbackCompIso u w A).hom.left ≫
    pullback.fst A.hom (w ≫ u) = pullback.fst (pullback.snd A.hom u) w ≫ pullback.fst A.hom u :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- **The comparison for an identity** is the identity. -/
theorem delayedPullback_id :
    (delayedPullbackIso p (𝟙 S) A).hom ≫ (delayed p S).map (pullbackIdIso A).hom =
      (pullbackIdIso ((delayed p S).obj A)).hom := by
  refine delayed_hom_ext ?_
  change ((delayedPullbackIso p (𝟙 S) A).hom.left ≫
    ((delayed p S).map (pullbackIdIso A).hom).left) ≫ _ = _
  rw [Category.assoc, delayed_map_fst]
  exact delayedPullbackIso_fst p (𝟙 S) A

/-- **The comparison for a composite** is the composite of the comparisons. -/
theorem delayedPullback_comp :
    (Over.pullback w).map (delayedPullbackIso p u A).hom ≫
        (delayedPullbackIso p w ((Over.pullback u).obj A)).hom ≫
          (delayed p W).map (pullbackCompIso u w A).hom =
      (pullbackCompIso u w ((delayed p S).obj A)).hom ≫ (delayedPullbackIso p (w ≫ u) A).hom := by
  refine delayedPullback_hom_ext ?_
  change (((Over.pullback w).map (delayedPullbackIso p u A).hom).left ≫
    (delayedPullbackIso p w ((Over.pullback u).obj A)).hom.left ≫
      ((delayed p W).map (pullbackCompIso u w A).hom).left) ≫ _ =
    ((pullbackCompIso u w ((delayed p S).obj A)).hom.left ≫
      (delayedPullbackIso p (w ≫ u) A).hom.left) ≫ _
  rw [Category.assoc, Category.assoc, Category.assoc, delayedPullbackIso_fst,
    pullbackCompIso_fst_assoc, delayed_map_fst_assoc, ← L.map_comp, pullbackCompIso_fst,
    L.map_comp]
  have k := delayedPullbackIso_fst p w ((Over.pullback u).obj A)
  have k' := congrArg (· ≫ L.map (pullback.fst A.hom u)) k
  simp only [Category.assoc] at k'
  refine (congrArg (((Over.pullback w).map (delayedPullbackIso p u A).hom).left ≫ ·) k').trans ?_
  rw [← Category.assoc, pullback_map_fst, Category.assoc, delayedPullbackIso_fst]
  rfl

end Change

/-! ## Guarded fixed points in slices -/

/-- **Löb induction**: a predicate on `Z` which holds at `z` whenever it holds later at `next z`
holds everywhere. -/
def LoebRule : Prop :=
  ∀ ⦃Z : D⦄ (P : Subobject Z), (∀ ⦃T : D⦄ (z : T ⟶ Z) (w : T ⟶ L.obj (P : D)),
    w ≫ L.map P.arrow = z ≫ pointing p Z → P.Factors z) → P = ⊤

namespace GuardedFixedPoints

variable {p} [CartesianMonoidalCategory D] {Ω : D} {ρ : SubobjectRepresentableBy Ω}
variable (ℓ : ∀ Y : D, PartialMapClassifier ρ ⊤ Y) (K : GuardedFixedPoints L p)
variable [L.PreservesMonomorphisms] (hL : LoebRule p)

section Slice

variable {S : D} {Z A : Over S} (h : Z ⊗ (delayed p S).obj A ⟶ A)

variable (Z A) in
/-- The delayed fibre as a subobject of `Z × ▷(A_⊥)`. -/
def guardDomain : (Z ⊗ (delayed p S).obj A).left ⟶ Z.left ⊗ L.obj (ℓ A.left).obj :=
  lift (fst Z ((delayed p S).obj A)).left
    ((snd Z ((delayed p S).obj A)).left ≫ delayedFst p A ≫ L.map (ℓ A.left).defined)

instance mono_guardDomain : Mono (guardDomain (p := p) ℓ Z A) := by
  refine ⟨fun {T} x y e => ?_⟩
  have e₁ : x ≫ (fst Z ((delayed p S).obj A)).left = y ≫ (fst Z ((delayed p S).obj A)).left := by
    have k := congrArg (· ≫ fst _ _) e
    simpa only [guardDomain, Category.assoc, lift_fst] using k
  have e₂ : (x ≫ (snd Z ((delayed p S).obj A)).left) ≫ delayedFst p A =
      (y ≫ (snd Z ((delayed p S).obj A)).left) ≫ delayedFst p A := by
    have k := congrArg (· ≫ snd _ _) e
    simp only [guardDomain, Category.assoc, lift_snd] at k
    rw [← cancel_mono (L.map (ℓ A.left).defined)]
    simpa only [Category.assoc] using k
  refine pullback.hom_ext e₁ ((delayed_isPullback p A).hom_ext e₂ ?_)
  have c : (snd Z ((delayed p S).obj A)).left ≫ ((delayed p S).obj A).hom =
      (fst Z ((delayed p S).obj A)).left ≫ Z.hom :=
    (Over.w (snd Z ((delayed p S).obj A))).trans (Over.w (fst Z ((delayed p S).obj A))).symm
  change (x ≫ (snd Z ((delayed p S).obj A)).left) ≫ ((delayed p S).obj A).hom =
    (y ≫ (snd Z ((delayed p S).obj A)).left) ≫ ((delayed p S).obj A).hom
  rw [Category.assoc, Category.assoc, c, reassoc_of% e₁]

/-- The equation as a partial map `Z × ▷(A_⊥) ⇀ A`. -/
def partialEquation : Z.left ⊗ L.obj (ℓ A.left).obj ⟶ (ℓ A.left).obj :=
  (ℓ A.left).name (guardDomain ℓ Z A) h.left (admissible_all ρ _)

theorem partialEquation_isPullback :
    IsPullback h.left (guardDomain ℓ Z A) (ℓ A.left).defined (partialEquation ℓ h) :=
  (ℓ A.left).name_pullback _ _ _

/-- The partial equation on the delayed fibre. -/
theorem partialEquation_lift {Y : Over S} (x : Y ⟶ Z) (a : Y ⟶ (delayed p S).obj A) :
    lift x.left (a.left ≫ delayedFst p A ≫ L.map (ℓ A.left).defined) ≫ partialEquation ℓ h =
      (lift x a ≫ h).left ≫ (ℓ A.left).defined := by
  refine ((ℓ A.left).value_iff (partialEquation_isPullback ℓ h) _ _).mpr
    ⟨(lift x a).left, ?_, rfl⟩
  rw [guardDomain, comp_lift]
  have e₁ : (lift x a).left ≫ (fst Z ((delayed p S).obj A)).left = x.left :=
    congrArg CommaMorphism.left (lift_fst x a)
  have e₂ : (lift x a).left ≫ (snd Z ((delayed p S).obj A)).left = a.left :=
    congrArg CommaMorphism.left (lift_snd x a)
  rw [e₁, reassoc_of% e₂]

/-- A map over `S` solves the guarded equation exactly when it solves the partial one. -/
theorem solves_iff (g : Z ⟶ A) :
    lift (𝟙 Z) (g ≫ pointing (delayedNext p S) A) ≫ h = g ↔
      lift (𝟙 Z.left) ((g.left ≫ (ℓ A.left).defined) ≫ pointing p _) ≫ partialEquation ℓ h =
        g.left ≫ (ℓ A.left).defined := by
  have e : (g ≫ pointing (delayedNext p S) A).left ≫ delayedFst p A ≫ L.map (ℓ A.left).defined =
      (g.left ≫ (ℓ A.left).defined) ≫ pointing p _ := by
    change (g.left ≫ (delayedNextApp p A).left) ≫ _ = _
    rw [Category.assoc, delayedNextApp_fst_assoc, Category.assoc, pointing_natural]
  have k := partialEquation_lift ℓ h (𝟙 Z) (g ≫ pointing (delayedNext p S) A)
  rw [e] at k
  change lift (𝟙 Z.left) _ ≫ _ = _ at k
  rw [k, cancel_mono]
  exact ⟨fun h => congrArg CommaMorphism.left h, fun h => Over.OverMorphism.ext h⟩

/-- The partial solution at a generalized element. -/
theorem dagger_apply {T : D} (z : T ⟶ Z.left) : z ≫ K.dagger (partialEquation ℓ h) =
    lift z (z ≫ K.dagger (partialEquation ℓ h) ≫ pointing p _) ≫ partialEquation ℓ h := by
  have k := congrArg (z ≫ ·) (K.fixed (partialEquation ℓ h))
  rw [← Category.assoc, comp_lift, Category.comp_id] at k
  exact k.symm

/-- The values of the partial solution lie over `S`. -/
theorem dagger_base {T : D} (z : T ⟶ Z.left) (a : T ⟶ A.left)
    (e : z ≫ K.dagger (partialEquation ℓ h) = a ≫ (ℓ A.left).defined) :
    a ≫ A.hom = z ≫ Z.hom := by
  rw [dagger_apply] at e
  obtain ⟨w, hw, rfl⟩ :=
    ((ℓ A.left).value_iff (partialEquation_isPullback ℓ h) _ _).mp e
  have k := congrArg (· ≫ fst _ _) hw
  simp only [guardDomain, Category.assoc, lift_fst] at k
  rw [Category.assoc, Over.w h, ← k, Category.assoc, Over.w (fst Z ((delayed p S).obj A))]

include hL in
/-- **The partial solution is total**, by Löb induction. -/
theorem exists_dagger_value :
    ∃ a : Z.left ⟶ A.left, a ≫ (ℓ A.left).defined = K.dagger (partialEquation ℓ h) := by
  let k : Z.left ⟶ (ℓ A.left).obj := K.dagger (partialEquation ℓ h)
  let P : Subobject Z.left := (Subobject.pullback k).obj (Subobject.mk (ℓ A.left).defined)
  have hP : ∀ {T : D} (z : T ⟶ Z.left), P.Factors z ↔
      ∃ a : T ⟶ A.left, a ≫ (ℓ A.left).defined = z ≫ k := by
    intro T z
    rw [pullback_factors_iff, Subobject.mk_factors_iff]
    rfl
  have ht : P = ⊤ := hL P fun T z w hw => by
    obtain ⟨v, hv⟩ := (hP P.arrow).mp (Subobject.factors_self P)
    have hb := K.dagger_base ℓ h P.arrow v hv.symm
    have ha : (w ≫ L.map v) ≫ L.map A.hom = (z ≫ Z.hom) ≫ pointing p S := by
      rw [Category.assoc, ← L.map_comp, hb, L.map_comp, reassoc_of% hw, Category.assoc,
        pointing_natural]
    let Y : Over S := Over.mk (z ≫ Z.hom)
    let x : Y ⟶ Z := Over.homMk z rfl
    let a : Y ⟶ (delayed p S).obj A := delayedLift p A (w ≫ L.map v) ha
    refine (hP z).mpr ⟨(lift x a ≫ h).left, ?_⟩
    rw [← partialEquation_lift]
    have e : a.left ≫ delayedFst p A ≫ L.map (ℓ A.left).defined = z ≫ k ≫ pointing p _ := by
      rw [← Category.assoc, delayedLift_fst, Category.assoc, ← L.map_comp, hv, L.map_comp,
        reassoc_of% hw, ← pointing_natural]
    rw [e]
    exact (K.dagger_apply ℓ h z).symm
  obtain ⟨a, ha⟩ := (hP (𝟙 Z.left)).mp (by
    rw [ht, Subobject.top_eq_id, Subobject.mk_factors_iff]
    exact ⟨𝟙 _, Category.comp_id _⟩)
  exact ⟨a, ha.trans (Category.id_comp _)⟩

include ℓ K hL in
theorem exists_over_solution :
    ∃ g : Z ⟶ A, lift (𝟙 Z) (g ≫ pointing (delayedNext p S) A) ≫ h = g := by
  obtain ⟨a, ha⟩ := K.exists_dagger_value ℓ hL h
  refine ⟨Over.homMk a ?_, (solves_iff ℓ h _).mpr ?_⟩
  · have k := K.dagger_base ℓ h (𝟙 Z.left) a (by rw [Category.id_comp, ha])
    rwa [Category.id_comp] at k
  · change lift (𝟙 Z.left) ((a ≫ _) ≫ _) ≫ _ = a ≫ _
    rw [ha]
    exact K.fixed _

include ℓ K in
theorem over_unique {g g' : Z ⟶ A}
    (hg : lift (𝟙 Z) (g ≫ pointing (delayedNext p S) A) ≫ h = g)
    (hg' : lift (𝟙 Z) (g' ≫ pointing (delayedNext p S) A) ≫ h = g') : g = g' := by
  have k := K.unique _ _ ((solves_iff ℓ h g).mp hg)
  have k' := K.unique _ _ ((solves_iff ℓ h g').mp hg')
  exact Over.OverMorphism.ext ((cancel_mono (ℓ A.left).defined).mp (k.trans k'.symm))

end Slice

/-- **Unique guarded fixed points in the slice over `S`**, for the shift `S ×_{▷S} ▷A`. -/
def over (S : D) : GuardedFixedPoints (delayed p S) (delayedNext p S) where
  dagger h := (K.exists_over_solution ℓ hL h).choose
  fixed h := (K.exists_over_solution ℓ hL h).choose_spec
  unique h _ hg := K.over_unique ℓ h hg (K.exists_over_solution ℓ hL h).choose_spec

/-- **The guarded cartesian trace in the slice over `S`.** -/
def overTrace (S : D) : GuardedTrace (delayed p S) (delayedNext p S) :=
  (K.over ℓ hL S).trace

section Change

variable [PreservesLimitsOfShape WalkingCospan L] {S Y : D} (u : Y ⟶ S) {Z A : Over S}

/-- The pullback of a guarded equation along `u : Y → S`. -/
def pullbackEquation (h : Z ⊗ (delayed p S).obj A ⟶ A) :
    (Over.pullback u).obj Z ⊗ (delayed p Y).obj ((Over.pullback u).obj A) ⟶
      (Over.pullback u).obj A :=
  ((Over.pullback u).obj Z ◁ (delayedPullbackIso p u A).inv) ≫
    Functor.LaxMonoidal.μ (Over.pullback u) Z ((delayed p S).obj A) ≫ (Over.pullback u).map h

/-- **Solutions are preserved by pullback**, under the comparison `u* ▷_S A ≅ ▷_Y(u* A)`. -/
theorem pullback_dagger (h : Z ⊗ (delayed p S).obj A ⟶ A) :
    (Over.pullback u).map ((K.over ℓ hL S).dagger h) =
      (K.over ℓ hL Y).dagger (pullbackEquation u h) := by
  refine (K.over ℓ hL Y).unique _ _ ?_
  have hf := (K.over ℓ hL S).fixed h
  generalize (K.over ℓ hL S).dagger h = g at hf ⊢
  have e : ((Over.pullback u).map g ≫ pointing (delayedNext p Y) ((Over.pullback u).obj A)) ≫
      (delayedPullbackIso p u A).inv =
        (Over.pullback u).map (g ≫ pointing (delayedNext p S) A) := by
    rw [Functor.map_comp, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq]
    exact (delayedPullback_next p u A).symm
  rw [pullbackEquation, ← Category.assoc, lift_whiskerLeft, e, ← Category.assoc,
    ← CategoryTheory.Functor.map_id (Over.pullback u) Z]
  have m := Functor.Monoidal.lift_μ (Over.pullback u) (𝟙 Z) (g ≫ pointing (delayedNext p S) A)
  refine (congrArg (· ≫ (Over.pullback u).map h) m).trans ?_
  exact ((Over.pullback u).map_comp _ _).symm.trans (congrArg _ hf)

end Change

end GuardedFixedPoints

end EffectiveDomainTheory
