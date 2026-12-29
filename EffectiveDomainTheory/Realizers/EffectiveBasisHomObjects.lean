import EffectiveDomainTheory.Realizers.EffectiveBasisSquare
import EffectiveDomainTheory.DomainTheory.PointHomObjects

/-!
# The adequacy square on internal hom-objects (Theorem 29.1, parameters)

The proof of Theorem 29.1 says: "On free objects the comparison is the hom-isomorphism of
`FΣ ⊣ PtΣ`; on splittings it is its unique restriction." It also says: "All constructions
retain a parameter." This file proves the arrow part of that internally. The comparison is an
isomorphism of internal Ω-categories, so it holds for families of arrows over every parameter
`Γ` and commutes with substitution `Δ → Γ`.

Let `(B, r)` be an effective basis. By Proposition 19.9, `D_r` is an effective retract of `FΣ B`
through `j_r : D_r → FΣ B` and `q_r : FΣ B → D_r` (`inclEff`, `projEff`). For an effective
dcpo `D`:

* `matrixOf`, `F ↦ m_F` with `m_F(b) = F(r(b))`, is precomposition with `q_r` followed by the
  internal hom-isomorphism `EDcpoΣ(FΣ B, D) ≅ Pos(B, PtΣ D)` of Theorem 18.1
  (`ObservedDcpo.effectivePointHomIso`). This is the formula of Theorem 20.1
  (`functorValue_matrixOf`).
* `mapOfMatrix`, `m ↦ F_m = m♯ ∘ j_r`, is the inverse hom-isomorphism followed by
  precomposition with `j_r`. Its values are `F_m(I) = ⊔ {m(b) | b ∈ I}`
  (`valueAt_mapOfMatrix_le`).
* `matrixOf_mapOfMatrix`: `F_(m_F) = F`, since `q_r j_r = id`.
* `roundIdem = mapOfMatrix ≫ matrixOf` is `m ↦ m ⋆ r`, with
  `(m ⋆ r)(b) = ⊔ {m(a) | ρ(a, b)}` (`roundIdem_le`).

The object of approximable relations `approximableMapObject` is the sub-Ω-category of
`Pos(B, PtΣ D)` on the fixed points of `m ↦ m ⋆ r`. `factors_approximableMapLocus_iff` characterizes
it at the level of presentations. A family `m` lies in it exactly when `m(b) = ⊔ {m(a) | ρ(a, b)}`
in every context: these are the approximable relations of (20.1), source side.

`roundedHomIso : EDcpoΣ(D_r, D) ≅ Rnd_r(B, PtΣ D)` is an isomorphism of Ω-categories.

For an effective basis `(C, s)` and `D = D_s`, the effective points of `D_s` are the `Σ`-classified
rounded ideals of `C` (Theorem 20.1, item 3; `fixedAlgebraIso` identifies them with `A_s`).
So the rounded object is the object of semidecidable approximable matrices: the arrows of `Ap_Σ`. It
is also the hom-object of the Kleisli splittings `A_r → A_s`, as approximable relations `B → A_s`
(the right edge of the square).

* `EffectiveBasis.homObjectIso` is this isomorphism for the square,
  `EDcpoΣ(D_P, D_Q) ≅ Rnd_P(B, PtΣ D_Q)`.
* `EffectiveBasis.familyEquiv` is its action on families over a parameter `Γ`.
* `EffectiveBasis.familyEquiv_subst` says that it commutes with substitution.
* `matrixOf_naturality` says that it is natural in the target.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic OmegaCat Ideal ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Precomposition on hom-objects -/

namespace ObservedDcpo

variable {X X' Y Y' : ObservedDcpo ρ σ}

/-- Precomposition with a retraction and then with its section is the identity. -/
theorem homPre_retract {i : X' ⟶ X} {q : X ⟶ X'} (h : i ≫ q = 𝟙 X') :
    homPre Y q ≫ homPre Y i = 𝟙 _ := by
  have h' : i.map.f.arrow ≫ q.map.f.arrow = 𝟙 _ := congrArg (fun m => m.map.f.arrow) h
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp]
  refine homObject_ext fun T e x => ?_
  rw [← Category.assoc, valueAt_homPre, valueAt_homPre, Category.assoc, h', Category.comp_id,
    OmegaFunctor.arrow_id, Category.comp_id]

/-- Precomposition and postcomposition commute. -/
theorem homPre_homPost (m : X' ⟶ X) (k : Y ⟶ Y') :
    homPre Y m ≫ homPost X' k = homPost X k ≫ homPre Y' m := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine homObject_ext fun T e x => ?_
  rw [← Category.assoc, valueAt_homPost, valueAt_homPre, ← Category.assoc, valueAt_homPre,
    valueAt_homPost]

end ObservedDcpo

/-! ## Theorem 20.1 on hom-objects -/

namespace AbstractBasis

variable (hD : IsDominance ρ σ) (R : AbstractBasis ρ) (hR : R.IsEffective σ)
variable (D : ObservedDcpo ρ σ)

/-- `(D_r, O_r)` as an observed dcpo. -/
abbrev observedCompletion : ObservedDcpo ρ σ := EffectiveDcpo.toObservedDcpo.obj (R.effective hD)

/-- Proposition 19.9: the inclusion `j_r : D_r → FΣ B`. -/
abbrev inclObs : R.observedCompletion hD ⟶ freeObs (canonical (σ := σ) R.B) :=
  EffectiveDcpo.toObservedDcpo.map (R.inclEff hD hR)

/-- Proposition 19.9: the corestriction `q_r : FΣ B → D_r` of `r♯`. -/
abbrev projObs : freeObs (canonical (σ := σ) R.B) ⟶ R.observedCompletion hD :=
  EffectiveDcpo.toObservedDcpo.map (R.projEff hD)

theorem inclObs_projObs : R.inclObs hD hR ≫ R.projObs hD = 𝟙 _ := by
  rw [← Functor.map_comp, inclEff_projEff, CategoryTheory.Functor.map_id]

/-- Theorem 20.1 on hom-objects: `F ↦ m_F`, precomposition with `q_r` followed by the internal
hom-isomorphism of `FΣ ⊣ PtΣ`. -/
def matrixOf :
    ObservedDcpo.homObject (R.observedCompletion hD) D ⟶
      functorObject R.B (ptCat (underlying D)) :=
  ObservedDcpo.homPre D (R.projObs hD) ≫ (ObservedDcpo.effectivePointHomIso hD R.B D).hom

/-- Theorem 20.1 on hom-objects: `m ↦ F_m = m♯ ∘ j_r`. -/
def mapOfMatrix :
    functorObject R.B (ptCat (underlying D)) ⟶
      ObservedDcpo.homObject (R.observedCompletion hD) D :=
  (ObservedDcpo.effectivePointHomIso hD R.B D).inv ≫ ObservedDcpo.homPre D (R.inclObs hD hR)

/-- `F_(m_F) = F`. -/
theorem matrixOf_mapOfMatrix : R.matrixOf hD D ≫ R.mapOfMatrix hD hR D = 𝟙 _ := by
  rw [matrixOf, mapOfMatrix, Category.assoc, Iso.hom_inv_id_assoc,
    ObservedDcpo.homPre_retract (R.inclObs_projObs hD hR)]

variable {hD R hR D}

/-- Theorem 20.1: `m_F(b) = F(r(b))`, for every member of a family. -/
theorem functorValue_matrixOf
    (F : Γ ⟶ (ObservedDcpo.homObject (R.observedCompletion hD) D).carrier)
    (b : Γ ⟶ R.B.carrier) :
    functorValue (F ≫ (R.matrixOf hD D).arrow) b ≫ (underlying D).points.arrow =
      ObservedDcpo.valueAt _ D F (b ≫ R.basic.arrow) := by
  rw [matrixOf, OmegaFunctor.arrow_comp, ← Category.assoc,
    ObservedDcpo.functorValue_effectivePointHomIso, ObservedDcpo.valueAt_homPre, Category.assoc]
  congr 2
  exact congrArg OmegaFunctor.arrow R.yoneda_proj

/-- Theorem 20.1: `F_m(I) = ⊔ {m(b) | b ∈ I}`, for every member of a family. -/
theorem valueAt_mapOfMatrix_le
    (G : Γ ⟶ (functorObject R.B (ptCat (underlying D))).carrier)
    (I : Γ ⟶ (R.observedCompletion hD).dcpo.A.carrier) (z : Γ ⟶ D.dcpo.A.carrier) :
    D.dcpo.A.relates (ObservedDcpo.valueAt _ D (G ≫ (R.mapOfMatrix hD hR D).arrow) I) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier), R.Mem b (e ≫ I) →
        D.dcpo.A.relates (functorValue (e ≫ G) b ≫ (underlying D).points.arrow) (e ≫ z) := by
  rw [mapOfMatrix, OmegaFunctor.arrow_comp, ← Category.assoc, ObservedDcpo.valueAt_homPre,
    ObservedDcpo.valueAt_effectivePointHomIso_inv_le]
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun b => ?_
  change (Ideal.Mem R.B b (e ≫ I ≫ R.locus.arrow) → _) ↔
    (Ideal.Mem R.B b ((e ≫ I) ≫ R.locus.arrow) → _)
  rw [Category.assoc e I]

variable (hD R hR D)

/-- The idempotent `m ↦ m ⋆ r` on `Pos(B, PtΣ D)`. -/
def roundIdem :
    functorObject R.B (ptCat (underlying D)) ⟶ functorObject R.B (ptCat (underlying D)) :=
  R.mapOfMatrix hD hR D ≫ R.matrixOf hD D

variable {hD R hR D}

/-- `(m ⋆ r)(b) = ⊔ {m(a) | ρ(a, b)}`. -/
theorem roundIdem_le (G : Γ ⟶ (functorObject R.B (ptCat (underlying D))).carrier)
    (b : Γ ⟶ R.B.carrier) (z : Γ ⟶ D.dcpo.A.carrier) :
    D.dcpo.A.relates
        (functorValue (G ≫ (R.roundIdem hD hR D).arrow) b ≫ (underlying D).points.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ R.B.carrier), R.Approx a (e ≫ b) →
        D.dcpo.A.relates (functorValue (e ≫ G) a ≫ (underlying D).points.arrow) (e ≫ z) := by
  rw [roundIdem, OmegaFunctor.arrow_comp, ← Category.assoc, functorValue_matrixOf,
    valueAt_mapOfMatrix_le]
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun a => ?_
  rw [← Category.assoc, mem_basic]

variable (hD R hR D)

/-- The rounded locus: the fixed points of `m ↦ m ⋆ r`. -/
def approximableMapLocus : Subobject (functorObject R.B (ptCat (underlying D))).carrier :=
  equalizerSubobject (𝟙 _) (R.roundIdem hD hR D).arrow

/-- **The object of approximable relations** `Rnd_r(B, PtΣ D)`: monotone `m : B → PtΣ D` with
`m = m ⋆ r`, ordered pointwise. -/
abbrev approximableMapObject : OmegaCat ρ :=
  (functorObject R.B (ptCat (underlying D))).induced (R.approximableMapLocus hD hR D).arrow

variable {hD R hR D}

/-- Two points with the same upper bounds are equal. -/
private theorem eq_of_upper {x y : Γ ⟶ (ptCat (underlying D)).carrier}
    (h : ∀ z : Γ ⟶ D.dcpo.A.carrier, D.dcpo.A.relates (x ≫ (underlying D).points.arrow) z ↔
      D.dcpo.A.relates (y ≫ (underlying D).points.arrow) z) : x = y :=
  (cancel_mono (underlying D).points.arrow).mp
    (algebra_separated D.dcpo ((h _).mpr (D.dcpo.A.refl _)) ((h _).mp (D.dcpo.A.refl _)))

/-- **Theorem 20.1 (20.1), internally.** A family `m` of monotone maps `B → PtΣ D` is rounded
exactly when `m(b) = ⊔ {m(a) | ρ(a, b)}` in every context. -/
theorem factors_approximableMapLocus_iff
    (G : Γ ⟶ (functorObject R.B (ptCat (underlying D))).carrier) :
    (R.approximableMapLocus hD hR D).Factors G ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier) (z : T ⟶ D.dcpo.A.carrier),
        D.dcpo.A.relates (functorValue (e ≫ G) b ≫ (underlying D).points.arrow) z ↔
          ∀ ⦃T' : C⦄ (d : T' ⟶ T) (a : T' ⟶ R.B.carrier), R.Approx a (d ≫ b) →
            D.dcpo.A.relates (functorValue (d ≫ e ≫ G) a ≫ (underlying D).points.arrow)
              (d ≫ z) := by
  rw [approximableMapLocus, equalizerSubobject_factors_iff, Category.comp_id]
  constructor
  · intro h T e b z
    have k := roundIdem_le (hD := hD) (hR := hR) (e ≫ G) b z
    rw [Category.assoc e G, ← h] at k
    exact k
  · intro h
    refine functorObject_ext fun T e b => eq_of_upper fun z => ?_
    have k := roundIdem_le (hD := hD) (hR := hR) (e ≫ G) b z
    rw [Category.assoc e G] at k
    exact (h e b z).trans k.symm

variable (hD R hR D)

theorem matrixOf_factors : (R.approximableMapLocus hD hR D).Factors (R.matrixOf hD D).arrow := by
  rw [approximableMapLocus, equalizerSubobject_factors_iff, Category.comp_id, roundIdem,
    OmegaFunctor.arrow_comp, ← Category.assoc, ← OmegaFunctor.arrow_comp,
    matrixOf_mapOfMatrix, OmegaFunctor.arrow_id, Category.id_comp]

/-- `F ↦ m_F`, corestricted to the approximable relations. -/
def toApproximableMaps :
    ObservedDcpo.homObject (R.observedCompletion hD) D ⟶ R.approximableMapObject hD hR D :=
  OmegaFunctor.ofArrow ((R.approximableMapLocus hD hR D).factorThru _ (R.matrixOf_factors hD hR D))
    fun _ x y h => by
      rw [induced_relates, Category.assoc, Category.assoc, Subobject.factorThru_arrow]
      exact (R.matrixOf hD D).map_rel h

@[simp] theorem toApproximableMaps_arrow :
    (R.toApproximableMaps hD hR D).arrow ≫ (R.approximableMapLocus hD hR D).arrow =
      (R.matrixOf hD D).arrow :=
  Subobject.factorThru_arrow _ _ (R.matrixOf_factors hD hR D)

private theorem section_toApproximableMaps :
    ((R.approximableMapLocus hD hR D).arrow ≫ (R.mapOfMatrix hD hR D).arrow) ≫
      (R.toApproximableMaps hD hR D).arrow = 𝟙 _ := by
  refine (cancel_mono (R.approximableMapLocus hD hR D).arrow).mp ?_
  rw [Category.assoc, toApproximableMaps_arrow, Category.assoc, Category.id_comp,
    ← OmegaFunctor.arrow_comp]
  exact (equalizerSubobject_arrow_comp (𝟙 _) (R.roundIdem hD hR D).arrow).symm.trans
    (Category.comp_id _)

/-- **Theorem 20.1 on hom-objects.** `F ↦ m_F` is an isomorphism of Ω-categories
`EDcpoΣ(D_r, D) ≅ Rnd_r(B, PtΣ D)`. It is the hom-isomorphism of `FΣ ⊣ PtΣ` restricted to the
splitting `D_r` of `FΣ B`. Its inverse is `m ↦ m♯ ∘ j_r`. -/
def roundedHomIso :
    ObservedDcpo.homObject (R.observedCompletion hD) D ≅ R.approximableMapObject hD hR D :=
  isoOfSection (R.toApproximableMaps hD hR D) (ObservedDcpo.homObject_separated _ _)
    ((R.approximableMapLocus hD hR D).arrow ≫ (R.mapOfMatrix hD hR D).arrow)
    (R.section_toApproximableMaps hD hR D) fun _ x y h => by
      have h' := (R.mapOfMatrix hD hR D).map_rel ((induced_relates ..).mp h)
      simp only [Category.assoc, toApproximableMaps_arrow, ← OmegaFunctor.arrow_comp,
        matrixOf_mapOfMatrix, OmegaFunctor.arrow_id, Category.comp_id] at h'
      exact h'

@[simp] theorem roundedHomIso_hom :
    (R.roundedHomIso hD hR D).hom = R.toApproximableMaps hD hR D := rfl

variable {hD R hR D}

/-- Naturality in the target: `m_(k ∘ F) = PtΣ k ∘ m_F`. -/
theorem matrixOf_naturality {D' : ObservedDcpo ρ σ} (k : D ⟶ D') :
    ObservedDcpo.homPost _ k ≫ R.matrixOf hD D' =
      R.matrixOf hD D ≫ functorPost R.B (ptMap (ObservedDcpo.toObservedPreorder.map k)) := by
  rw [matrixOf, matrixOf, ← Category.assoc, ← ObservedDcpo.homPre_homPost, Category.assoc,
    ObservedDcpo.effectivePointHomIso_naturality, Category.assoc]

end AbstractBasis

/-! ## The square on hom-objects and parameters -/

namespace EffectiveBasis

variable {hD : IsDominance ρ σ} (P Q : EffectiveBasis hD)

/-- The completion `D_P` as an observed dcpo. -/
abbrev observedOf : ObservedDcpo ρ σ := P.pres.observedCompletion hD

/-- **Theorem 29.1 on hom-objects.** The comparison of the square on arrows is an isomorphism
of internal Ω-categories `EDcpoΣ(D_P, D_Q) ≅ Rnd_P(B, PtΣ D_Q)`, from effective maps to
semidecidable approximable matrices. -/
def homObjectIso :
    ObservedDcpo.homObject (observedOf P) (observedOf Q) ≅
      P.pres.approximableMapObject hD P.isEffective (observedOf Q) :=
  P.pres.roundedHomIso hD P.isEffective (observedOf Q)

/-- **Theorem 29.1, parameters.** Families of effective maps `D_P → D_Q` over a parameter `Γ`
are families of semidecidable approximable matrices over `Γ`. -/
def familyEquiv (Γ : C) :
    (Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier) ≃
      (Γ ⟶ (P.pres.approximableMapObject hD P.isEffective (observedOf Q)).carrier) where
  toFun φ := φ ≫ (homObjectIso P Q).hom.arrow
  invFun ψ := ψ ≫ (homObjectIso P Q).inv.arrow
  left_inv φ := by
    dsimp only
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.hom_inv_id, OmegaFunctor.arrow_id,
      Category.comp_id]
  right_inv ψ := by
    dsimp only
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.inv_hom_id, OmegaFunctor.arrow_id,
      Category.comp_id]

/-- **Theorem 29.1, parameters.** The family comparison commutes with substitution. -/
theorem familyEquiv_subst {Γ Δ : C} (s : Δ ⟶ Γ)
    (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier) :
    familyEquiv P Q Δ (s ≫ φ) = s ≫ familyEquiv P Q Γ φ :=
  Category.assoc s φ _

/-- **Theorem 29.1, parameters.** The family comparison preserves and reflects the pointwise
order of families. -/
theorem familyEquiv_le_iff {Γ : C}
    (φ ψ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier) :
    (P.pres.approximableMapObject hD P.isEffective (observedOf Q)).relates (familyEquiv P Q Γ φ)
        (familyEquiv P Q Γ ψ) ↔
      (ObservedDcpo.homObject (observedOf P) (observedOf Q)).relates φ ψ := by
  constructor
  · intro h
    have h' := (homObjectIso P Q).inv.map_rel h
    simpa only [familyEquiv, Equiv.coe_fn_mk, Category.assoc, ← OmegaFunctor.arrow_comp,
      Iso.hom_inv_id, OmegaFunctor.arrow_id, Category.comp_id] using h'
  · exact fun h => (homObjectIso P Q).hom.map_rel h

/-- On global elements the family comparison is the matrix of Theorem 20.1: the value of
`m_F` at `b` is `F(r(b))`. -/
theorem familyEquiv_value {Γ : C}
    (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier)
    (b : Γ ⟶ P.pres.B.carrier) :
    functorValue (familyEquiv P Q Γ φ ≫ (P.pres.approximableMapLocus hD P.isEffective _).arrow) b ≫
        (underlying (observedOf Q)).points.arrow =
      ObservedDcpo.valueAt _ _ φ (b ≫ P.pres.basic.arrow) := by
  have e : familyEquiv P Q Γ φ ≫ (P.pres.approximableMapLocus hD P.isEffective _).arrow =
      φ ≫ (P.pres.matrixOf hD _).arrow := by
    change (φ ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact congrArg (φ ≫ ·) (AbstractBasis.toApproximableMaps_arrow ..)
  rw [e]
  exact AbstractBasis.functorValue_matrixOf φ b

end EffectiveBasis

end EffectiveDomainTheory
