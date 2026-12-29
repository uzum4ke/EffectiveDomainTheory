import EffectiveDomainTheory.DomainTheory.ScottBases
import EffectiveDomainTheory.DomainTheory.RoundedPoints
import EffectiveDomainTheory.Realizers.ApproximationModels

/-!
# Continuous dcpos with an effective basis (Theorem B(3))

Theorem B(3) of the manuscript starts from a continuous dcpo `D` with a basis `κ : B → D` on which
approximation is semidecidable and over which existential quantification preserves
semidecidability. This is the structure `BasedDcpo`. The observations are the Scott opens whose
restriction to the basis is semidecidable (`BasedDcpo.effective`, with
`IsScottBasis.factors_obs_iff`).

By Theorem 19.12 such a `D` is the rounded completion of an effective basis with the same carrier
`B` (`BasedDcpo.toBasis`, `BasedDcpo.basisIso`). So the results of §§19–20 on rounded completions
can be read on `D` itself.

* **Points.** The effective points of `D` are the rounded ideals of `B` with semidecidable
  membership. The point `x` corresponds to `{b | κb ≪ x}` (`BasedDcpo.pointsIso`,
  `BasedDcpo.mem_pointsIso`), and `x` is effective exactly when this ideal is semidecidable
  (`BasedDcpo.factors_points_iff`).
* **Maps.** The maps of effective dcpos `f : D → E` are the semidecidable approximable relations
  between the bases (`BasedDcpo.mapEquiv`). The relation of `f` holds at `(b, c)` exactly when
  `κc ≪ f(κb)` (`BasedDcpo.holds_mapRelation`). Two maps are equal when they agree on effective
  points (`BasedDcpo.hom_ext_points`), since basic points are effective. Identities go to the
  approximation relation and composites to relational composites
  (`BasedDcpo.holds_mapRelation_id`, `BasedDcpo.holds_mapRelation_comp`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

variable (ρ σ) in
/-- A continuous dcpo with an effective basis `κ : B → D`: every Scott open is determined by the
basic points below its members, `κa ≪ κb` is semidecidable, and `B` is overt. -/
structure BasedDcpo where
  /-- The dcpo `D`. -/
  dcpo : Ideal.Algebra ρ
  /-- The object `B` of basic points. -/
  basis : C
  /-- The map `κ : B → D`. -/
  incl : basis ⟶ dcpo.A.carrier
  continuous : Ideal.IsContinuous dcpo
  isBasis : IsScottBasis dcpo incl
  /-- Existential quantification over `B` preserves semidecidability. -/
  overt : Overt ρ σ basis
  /-- Approximation is semidecidable on the basis. -/
  semidecidable : Admissible ρ σ (IsScottBasis.relation incl)

namespace BasedDcpo

variable (hD : IsDominance ρ σ) (X Y Z : BasedDcpo ρ σ)

/-- `D` with the Scott opens whose restriction to the basis is semidecidable. -/
abbrev effective : EffectiveDcpo ρ σ :=
  EffectiveDcpo.ofObservedDcpo.obj (IsScottBasis.observed X.dcpo X.incl hD)

/-- The basis with its order and approximation relation, `κa ≪ κb`. -/
abbrev presentation : AbstractBasis ρ := IsScottBasis.presentation X.continuous X.isBasis

theorem isEffective : X.presentation.IsEffective σ :=
  IsScottBasis.presentation_isEffective X.continuous X.isBasis X.overt X.semidecidable

/-- The effective basis of `D`. -/
abbrev toBasis : EffectiveBasis hD :=
  IsScottBasis.effectiveBasis X.continuous X.isBasis hD X.overt X.semidecidable

/-- **Theorem 19.12**: `D` is the rounded completion of its basis, by `x ↦ {b | κb ≪ x}`. -/
def basisIso : X.effective hD ≅ (EffectiveBasis.toEffective hD).obj (X.toBasis hD) :=
  IsScottBasis.effectiveBasisIso X.continuous X.isBasis hD X.overt X.semidecidable

theorem basisIso_hom_arrow : (X.basisIso hD).hom.f.map.arrow =
    (IsScottBasis.toRounded X.continuous X.isBasis).arrow := rfl

/-! ## Effective points -/

/-- The family `{(b, t) | κb ≪ x(t)}` of a family `x` of points of `D`. -/
def approximants (x : Γ ⟶ X.dcpo.A.carrier) : Subobject (X.basis ⊗ Γ) :=
  X.presentation.memberFamily (x ≫ (IsScottBasis.toRounded X.continuous X.isBasis).arrow)

theorem holds_approximants (x : Γ ⟶ X.dcpo.A.carrier) (b : Δ ⟶ X.basis) (t : Δ ⟶ Γ) :
    Family.Holds (X.approximants x) b t ↔
      (Ideal.wayBelow X.dcpo).Holds (b ≫ X.incl) (t ≫ x) := by
  refine (X.presentation.holds_memberFamily _ b t).trans ?_
  rw [← Category.assoc]
  exact IsScottBasis.mem_toRounded X.continuous X.isBasis b (t ≫ x)

/-- **Theorem B(3), points**: a point `x` of `D` is effective exactly when `{b | κb ≪ x}` is
semidecidable. This holds for families of points over every parameter object. -/
theorem factors_points_iff (x : Γ ⟶ X.dcpo.A.carrier) :
    (X.effective hD).A.points.Factors x ↔ Admissible ρ σ (X.approximants x) := by
  have key : (Points.points σ X.presentation.rounded (X.presentation.obs σ)).Factors
      (x ≫ (IsScottBasis.toRounded X.continuous X.isBasis).arrow) ↔
        Admissible ρ σ (X.approximants x) := by
    rw [AbstractBasis.points_eq hD X.isEffective]
    exact X.presentation.factors_sigmaRounded_iff _
  refine ⟨fun h => key.mp (points_map (X.basisIso hD).hom.f h), fun h => ?_⟩
  have h' := points_map (X.basisIso hD).inv.f (key.mpr h)
  have e : (x ≫ (IsScottBasis.toRounded X.continuous X.isBasis).arrow) ≫
      (X.basisIso hD).inv.f.map.arrow = x := by
    have e₀ := congrArg OmegaFunctor.arrow
      (IsScottBasis.toRounded_ofRounded X.continuous X.isBasis)
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e₀).trans (Category.comp_id x))
  rwa [e] at h'

/-- The effective points of `D` are those of its rounded completion. -/
def roundedPointsIso : ptCat (X.effective hD).A ≅ ptCat (X.presentation.effective hD).A :=
  ptFunctor.mapIso ((Monad.forget _).mapIso
    (IsScottBasis.effectiveIso X.continuous X.isBasis hD))

/-- **Theorem B(3), points**: the effective points of `D` are the rounded ideals of the basis with
semidecidable membership, with the inclusion order. -/
def pointsIso : ptCat (X.effective hD).A ≅
    X.presentation.rounded.induced (X.presentation.sigmaRounded σ).arrow :=
  X.roundedPointsIso hD ≪≫ AbstractBasis.pointsIso hD X.isEffective

/-- The rounded ideal of an effective point `x` is `{b | κb ≪ x}`. -/
theorem mem_pointsIso (x : Γ ⟶ (ptCat (X.effective hD).A).carrier) (b : Γ ⟶ X.basis) :
    X.presentation.Mem b
        (x ≫ (X.pointsIso hD).hom.arrow ≫ (X.presentation.sigmaRounded σ).arrow) ↔
      (Ideal.wayBelow X.dcpo).Holds (b ≫ X.incl) (x ≫ (ptIncl (X.effective hD).A).arrow) := by
  have e : (X.pointsIso hD).hom.arrow ≫ (X.presentation.sigmaRounded σ).arrow =
      (ptIncl (X.effective hD).A).arrow ≫
        (IsScottBasis.toRounded X.continuous X.isBasis).arrow := by
    have e₁ := AbstractBasis.pointsIso_hom_arrow hD X.isEffective
    have e₂ := congrArg OmegaFunctor.arrow (ptFunctor_map_ptIncl (X.basisIso hD).hom.f)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
    exact e₂
  rw [e, ← Category.assoc]
  exact IsScottBasis.mem_toRounded X.continuous X.isBasis b _

/-! ## Maps -/

variable {hD X Y Z}

/-- The arrow of effective bases of a map `f : D → E`. -/
def basisMap (f : X.effective hD ⟶ Y.effective hD) : X.toBasis hD ⟶ Y.toBasis hD :=
  EffectiveBasis.toEffectiveFullyFaithful.preimage
    ((X.basisIso hD).inv ≫ f ≫ (Y.basisIso hD).hom)

/-- The relation of a map `f : D → E` of effective dcpos, `{(c, b) | κc ≪ f(κb)}`. -/
def mapRelation (f : X.effective hD ⟶ Y.effective hD) : Subobject (Y.basis ⊗ X.basis) :=
  EffectiveBasis.relation (basisMap f)

theorem holds_mapRelation (f : X.effective hD ⟶ Y.effective hD) (c : Γ ⟶ Y.basis)
    (b : Γ ⟶ X.basis) :
    Family.Holds (mapRelation f) c b ↔
      (Ideal.wayBelow Y.dcpo).Holds (c ≫ Y.incl) (b ≫ X.incl ≫ f.f.map.arrow) := by
  let g := (X.basisIso hD).inv ≫ f ≫ (Y.basisIso hD).hom
  have h₁ : Family.Holds (mapRelation f) c b ↔
      Y.presentation.Mem c (b ≫ X.presentation.basic.arrow ≫ g.f.map.arrow) :=
    (Ideal.kleisliMatrix_holds (basisMap f).val c b).trans
      (X.presentation.mem_mapKleisli Y.presentation g.f.map b c)
  have e : b ≫ X.presentation.basic.arrow ≫ g.f.map.arrow =
      (b ≫ X.incl ≫ f.f.map.arrow) ≫
        (IsScottBasis.toRounded Y.continuous Y.isBasis).arrow := by
    have e₁ := IsScottBasis.ofRounded_basic X.continuous X.isBasis b
    have e₂ : b ≫ X.presentation.basic.arrow ≫ g.f.map.arrow =
        (b ≫ X.presentation.basic.arrow ≫
          (IsScottBasis.ofRounded X.continuous X.isBasis).arrow) ≫ f.f.map.arrow ≫
            (IsScottBasis.toRounded Y.continuous Y.isBasis).arrow := by
      simp only [Category.assoc]
      rfl
    rw [e₂, e₁]
    simp only [Category.assoc]
  rw [h₁, e]
  exact IsScottBasis.mem_toRounded Y.continuous Y.isBasis c _

theorem mapRelation_admissible (f : X.effective hD ⟶ Y.effective hD) :
    Admissible ρ σ (mapRelation f) := (basisMap f).property.right

theorem isApproximableRelation_mapRelation (f : X.effective hD ⟶ Y.effective hD) :
    X.presentation.IsApproximableRelation Y.presentation (mapRelation f) :=
  EffectiveBasis.isApproximableRelation_relation (basisMap f)

/-- The map of effective dcpos of an arrow of effective bases. -/
def ofBasisMap (m : X.toBasis hD ⟶ Y.toBasis hD) : X.effective hD ⟶ Y.effective hD :=
  (X.basisIso hD).hom ≫ (EffectiveBasis.toEffective hD).map m ≫ (Y.basisIso hD).inv

theorem ofBasisMap_basisMap (f : X.effective hD ⟶ Y.effective hD) :
    ofBasisMap (basisMap f) = f := by
  rw [ofBasisMap, basisMap, Functor.FullyFaithful.map_preimage]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem basisMap_ofBasisMap (m : X.toBasis hD ⟶ Y.toBasis hD) :
    basisMap (ofBasisMap m) = m := by
  rw [ofBasisMap, basisMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact EffectiveBasis.toEffectiveFullyFaithful.preimage_map m

variable (hD X Y) in
/-- **Theorem B(3), maps**: the maps of effective dcpos between two dcpos with effective bases are
the semidecidable approximable relations between the bases. -/
def mapEquiv : (X.effective hD ⟶ Y.effective hD) ≃
    {F : Subobject (Y.basis ⊗ X.basis) //
      X.presentation.IsApproximableRelation Y.presentation F ∧ Admissible ρ σ F} where
  toFun f := ⟨mapRelation f, isApproximableRelation_mapRelation f, mapRelation_admissible f⟩
  invFun F := ofBasisMap (EffectiveBasis.homOfRelation F.property.left F.property.right)
  left_inv f := by
    refine Eq.trans (congrArg ofBasisMap ?_) (ofBasisMap_basisMap f)
    exact EffectiveBasis.homOfRelation_relation (basisMap f)
  right_inv F := by
    apply Subtype.ext
    refine Eq.trans (congrArg EffectiveBasis.relation (basisMap_ofBasisMap _)) ?_
    exact EffectiveBasis.relation_homOfRelation F.property.left F.property.right

@[simp] theorem mapEquiv_apply (f : X.effective hD ⟶ Y.effective hD) :
    (mapEquiv hD X Y f).val = mapRelation f := rfl

/-- The basic points are effective. -/
theorem factors_points_incl : (X.effective hD).A.points.Factors X.incl := by
  rw [factors_points_iff]
  have e : X.approximants X.incl = IsScottBasis.relation X.incl :=
    Family.eq_of_holds_iff fun T b t => (X.holds_approximants X.incl b t).trans (by
      change _ ↔ (IsScottBasis.relation X.incl).Factors (lift b t)
      rw [IsScottBasis.relation, holds_pull]
      simp only [comp_lift, lift_fst_assoc, lift_snd_assoc])
  rw [e]
  exact X.semidecidable

/-- **Theorem C(3), last sentence**: two maps are equal when they agree on effective points. It is
enough that they agree on the basic points. -/
theorem hom_ext_points {f g : X.effective hD ⟶ Y.effective hD}
    (h : ∀ ⦃T : C⦄ (x : T ⟶ X.dcpo.A.carrier), (X.effective hD).A.points.Factors x →
      x ≫ f.f.map.arrow = x ≫ g.f.map.arrow) : f = g := by
  refine (mapEquiv hD X Y).injective (Subtype.ext (Family.eq_of_holds_iff fun T c b => ?_))
  refine (holds_mapRelation f c b).trans (Iff.trans ?_ (holds_mapRelation g c b).symm)
  rw [h X.incl X.factors_points_incl]

theorem basisMap_id : basisMap (𝟙 (X.effective hD)) = 𝟙 (X.toBasis hD) := by
  rw [basisMap, Category.id_comp, Iso.inv_hom_id]
  exact EffectiveBasis.toEffectiveFullyFaithful.preimage_id

theorem basisMap_comp (f : X.effective hD ⟶ Y.effective hD) (g : Y.effective hD ⟶ Z.effective hD) :
    basisMap (f ≫ g) = basisMap f ≫ basisMap g := by
  rw [basisMap, basisMap, basisMap, ← Functor.FullyFaithful.preimage_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The relation of the identity is approximation. -/
theorem holds_mapRelation_id (a b : Γ ⟶ X.basis) :
    Family.Holds (mapRelation (𝟙 (X.effective hD))) a b ↔
      (Ideal.wayBelow X.dcpo).Holds (a ≫ X.incl) (b ≫ X.incl) := by
  rw [holds_mapRelation]
  have e : b ≫ X.incl ≫ (𝟙 (X.effective hD) : _ ⟶ _).f.map.arrow = b ≫ X.incl :=
    congrArg (b ≫ ·) (Category.comp_id X.incl)
  rw [e]

/-- The relation of a composite is the relational composite. -/
theorem holds_mapRelation_comp (f : X.effective hD ⟶ Y.effective hD)
    (g : Y.effective hD ⟶ Z.effective hD) (d : Γ ⟶ Z.basis) (b : Γ ⟶ X.basis) :
    Family.Holds (mapRelation (f ≫ g)) d b ↔ Locally Γ (fun T x => ∃ c : T ⟶ Y.basis,
      Family.Holds (mapRelation f) c (x ≫ b) ∧ Family.Holds (mapRelation g) (x ≫ d) c) := by
  have e : mapRelation (f ≫ g) = EffectiveBasis.relation (basisMap f ≫ basisMap g) :=
    congrArg EffectiveBasis.relation (basisMap_comp f g)
  rw [e]
  exact EffectiveBasis.holds_relation_comp (basisMap f) (basisMap g) d b

end BasedDcpo

end EffectiveDomainTheory
