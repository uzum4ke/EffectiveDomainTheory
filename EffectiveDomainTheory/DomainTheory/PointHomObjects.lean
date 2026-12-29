import EffectiveDomainTheory.DomainTheory.FreeHomObjects
import EffectiveDomainTheory.DomainTheory.EffectivePointAdjunction

/-!
# The effective-point adjunction on hom-objects (Theorem 18.1)

Theorem 18.1 states that `FΣ ⊣ PtΣ` is internally enriched: replacing an arrow by a family
over a parameter gives the same two formulas, restriction to principal ideals and directed
supremum, so the adjunction identifies the internally represented hom-objects.

For a poset `P` and an observed preorder `Y`, a family of maps of observed preorders
`(P, clΣ(UΣ P)) → Y` takes values in effective points, and conversely a family of monotone
maps `P → PtΣ Y` pulls observations back to `Σ`-valued, hence semidecidable, upper predicates.
This is an isomorphism of Ω-categories

  `OPreΣ((P, clΣ(UΣ P)), Y) ≅ Pos(P, PtΣ Y)`,

natural in both variables. Composing it with the free extension on hom-objects
(Proposition 13.6, `FreeHomObjects`) gives

  `EDcpoΣ(FΣ P, D) ≅ Pos(P, PtΣ D)`.

The hom-isomorphism sends a family to its restriction to principal ideals. Its inverse sends a
family to its directed extension. Both maps are maps of Ω-categories, so they commute with
substitution in the parameter.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic OmegaCat Points

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace ObservedPreorder

/-! ## Values of families and effective points -/

/-- `PtΣ k : PtΣ Y → PtΣ Y'`, typed with the induced orders. -/
abbrev ptMap {Y Y' : ObservedPreorder ρ σ} (k : Y ⟶ Y') : ptCat Y ⟶ ptCat Y' := ptFunctor.map k

@[reassoc] theorem ptMap_arrow {Y Y' : ObservedPreorder ρ σ} (k : Y ⟶ Y') :
    (ptMap k).arrow ≫ Y'.points.arrow = Y.points.arrow ≫ k.map.arrow :=
  pointsFunctor_map_arrow k

/-- A monotone map as a map of canonical observed preorders. -/
abbrev canonicalMap {P P' : OmegaCat ρ} (m : P' ⟶ P) :
    canonical (σ := σ) P' ⟶ canonical (σ := σ) P :=
  canonicalFunctor.map m

@[simp] theorem canonicalMap_map {P P' : OmegaCat ρ} (m : P' ⟶ P) :
    (canonicalMap (σ := σ) m).map = m := rfl

theorem value_valueAt {X Y : ObservedPreorder ρ σ} (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X.carrier.carrier) (V : Γ ⟶ (Upper.obj Y.carrier).carrier) :
    value Y.carrier (valueAt X Y F x) V = value X.carrier x (comapAt F V) :=
  eq_of_holds fun _ k => by
    rw [factors_value, factors_value, comp_valueAt, comp_comapAt, mem_comapAt]

/-- Lemma 14.3 in context: every element of `P` is an effective point of `(P, clΣ(UΣ P))`. -/
theorem canonical_factors_points (hD : IsDominance ρ σ) {P : OmegaCat ρ} (x : Γ ⟶ P.carrier) :
    (canonical (σ := σ) P).points.Factors x := by
  simpa only [Category.comp_id] using Subobject.factors_of_factors_right x (canonical_points hD P)

/-- The values of a family of maps out of `(P, clΣ(UΣ P))` are effective points. -/
theorem valueAt_factors_points (hD : IsDominance ρ σ) {P : OmegaCat ρ}
    {Y : ObservedPreorder ρ σ} (F : Γ ⟶ (homObject (canonical (σ := σ) P) Y).carrier)
    (x : Γ ⟶ P.carrier) : Y.points.Factors (valueAt (canonical P) Y F x) := by
  rw [factors_points_iff]
  intro T e U hU
  rw [comp_valueAt, value_valueAt]
  have h := (factors_points_iff _).mp (canonical_factors_points hD (e ≫ x)) (𝟙 T) _
    (comapAt_mem (e ≫ F) hU)
  rwa [Category.id_comp] at h

/-! ## Corestriction to effective points -/

section Points

variable (hD : IsDominance ρ σ) (P : OmegaCat ρ) (Y : ObservedPreorder ρ σ)

private def pointsCode :
    (homObject (canonical (σ := σ) P) Y).carrier ⟶ FunctionSpace P (ptCat Y) :=
  MonoidalClosed.curry (Y.points.factorThru (valueAt (canonical P) Y (snd _ _) (fst _ _))
    (valueAt_factors_points hD _ _))

variable {hD P Y}

private theorem evalAt_pointsCode (e : T ⟶ (homObject (canonical (σ := σ) P) Y).carrier)
    (x : T ⟶ P.carrier) :
    evalAt (P := P) (Q := ptCat Y) x (e ≫ pointsCode hD P Y) ≫ Y.points.arrow =
      valueAt (canonical P) Y e x := by
  rw [pointsCode, evalAt_curry, Category.assoc, Subobject.factorThru_arrow, comp_valueAt,
    lift_fst, lift_snd]

variable (hD P Y)

private theorem pointsCode_monotone : (functorLocus P (ptCat Y)).Factors (pointsCode hD P Y) :=
  (functorLocus_holds _).mpr fun T e x y hxy => by
    rw [induced_relates, evalAt_pointsCode, evalAt_pointsCode]
    exact valueAt_monotone e hxy

private def pointsArrow :
    (homObject (canonical (σ := σ) P) Y).carrier ⟶ (functorObject P (ptCat Y)).carrier :=
  (functorLocus P (ptCat Y)).factorThru (pointsCode hD P Y) (pointsCode_monotone hD P Y)

variable {hD P Y}

private theorem functorValue_pointsArrow
    (F : Γ ⟶ (homObject (canonical (σ := σ) P) Y).carrier) (x : Γ ⟶ P.carrier) :
    functorValue (F ≫ pointsArrow hD P Y) x ≫ Y.points.arrow = valueAt (canonical P) Y F x := by
  have h : (F ≫ pointsArrow hD P Y) ≫ (functorLocus P (ptCat Y)).arrow = F ≫ pointsCode hD P Y := by
    rw [Category.assoc, pointsArrow, Subobject.factorThru_arrow]
  change evalAt x ((F ≫ pointsArrow hD P Y) ≫ (functorLocus P (ptCat Y)).arrow) ≫
    Y.points.arrow = _
  rw [h, evalAt_pointsCode]

variable (hD P Y)

/-- Corestriction of a family of maps out of `(P, clΣ(UΣ P))` to effective points. -/
def pointsRestrict : homObject (canonical (σ := σ) P) Y ⟶ functorObject P (ptCat Y) :=
  OmegaFunctor.ofArrow (pointsArrow hD P Y) fun T F G h =>
    (functorObject_relates ..).mpr fun U e x => by
      rw [induced_relates, ← Category.assoc, functorValue_pointsArrow, ← Category.assoc,
        functorValue_pointsArrow]
      exact (homObject_relates ..).mp h e x

variable {hD P Y}

@[simp] theorem functorValue_pointsRestrict
    (F : Γ ⟶ (homObject (canonical (σ := σ) P) Y).carrier) (x : Γ ⟶ P.carrier) :
    functorValue (F ≫ (pointsRestrict hD P Y).arrow) x ≫ Y.points.arrow =
      valueAt (canonical P) Y F x :=
  functorValue_pointsArrow F x

/-! ## Extension from effective points -/

variable (P Y)

private def extendCode : (functorObject P (ptCat Y)).carrier ⟶ FunctionSpace P Y.carrier :=
  (functorPost P (ptIncl Y)).arrow ≫ (functorLocus P Y.carrier).arrow

variable {P Y}

private theorem evalAt_extendCode (g : T ⟶ (functorObject P (ptCat Y)).carrier)
    (x : T ⟶ P.carrier) : evalAt x (g ≫ extendCode P Y) = functorValue g x ≫ Y.points.arrow := by
  rw [extendCode, ← Category.assoc]
  exact functorValue_post (ptIncl Y) g x

variable (P Y)

private def pointsExtendArrow :
    (functorObject P (ptCat Y)).carrier ⟶ (homObject (canonical (σ := σ) P) Y).carrier :=
  homLift (extendCode P Y) (by rw [extendCode]; exact Subobject.factors_comp_arrow _)
    fun T e V hV U hU => by
      apply Subobject.factors_of_le _ (le_generated _)
      apply SemidecidableUpper.factors_uppers_of_admissible
      have h := (factors_points_iff (σ := σ) (P := Y.carrier) (O := Y.obs)
        (functorValue (snd P.carrier T ≫ e) (fst P.carrier T) ≫ Y.points.arrow)).mp
        (Subobject.factors_comp_arrow _) (𝟙 _) (snd P.carrier T ≫ V) (holds_precomp hV _)
      rw [Category.id_comp] at h
      convert h using 1
      apply eq_of_holds
      intro S k
      rw [factors_value, factors_value, ← Category.assoc k (snd _ _) U, hU,
        ← Category.assoc (k ≫ snd _ _) e, evalAt_extendCode, ← Category.assoc k,
        comp_functorValue, ← Category.assoc k (snd _ _) e, Category.assoc k (snd _ _) V]

variable {P Y}

private theorem valueAt_pointsExtendArrow (G : Γ ⟶ (functorObject P (ptCat Y)).carrier)
    (x : Γ ⟶ P.carrier) :
    valueAt (canonical (σ := σ) P) Y (G ≫ pointsExtendArrow P Y) x =
      functorValue G x ≫ Y.points.arrow := by
  rw [pointsExtendArrow, valueAt_homLift, evalAt_extendCode]

variable (P Y)

/-- A family of monotone maps into effective points is a family of maps of observed
preorders out of `(P, clΣ(UΣ P))`. -/
def pointsExtend : functorObject P (ptCat Y) ⟶ homObject (canonical (σ := σ) P) Y :=
  OmegaFunctor.ofArrow (pointsExtendArrow P Y) fun T F G h =>
    (homObject_relates ..).mpr fun U e x => by
      rw [← Category.assoc, valueAt_pointsExtendArrow, ← Category.assoc,
        valueAt_pointsExtendArrow]
      exact (induced_relates ..).mp ((functorObject_relates ..).mp h e x)

variable {P Y}

@[simp] theorem valueAt_pointsExtend (G : Γ ⟶ (functorObject P (ptCat Y)).carrier)
    (x : Γ ⟶ P.carrier) :
    valueAt (canonical (σ := σ) P) Y (G ≫ (pointsExtend P Y).arrow) x =
      functorValue G x ≫ Y.points.arrow :=
  valueAt_pointsExtendArrow G x

variable (hD P Y)

/-- Theorem 18.1, first step, on hom-objects:
`OPreΣ((P, clΣ(UΣ P)), Y) ≅ Pos(P, PtΣ Y)` as Ω-categories. -/
def canonicalHomIso : homObject (canonical (σ := σ) P) Y ≅ functorObject P (ptCat Y) where
  hom := pointsRestrict hD P Y
  inv := pointsExtend P Y
  hom_inv_id := by
    apply OmegaFunctor.ext
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
    refine homObject_ext (X := canonical P) (Y := Y) fun T e x => ?_
    rw [← Category.assoc, valueAt_pointsExtend, functorValue_pointsRestrict, Category.comp_id]
  inv_hom_id := by
    apply OmegaFunctor.ext
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
    refine functorObject_ext fun T e x => (cancel_mono Y.points.arrow).mp ?_
    rw [← Category.assoc, functorValue_pointsRestrict, valueAt_pointsExtend, Category.comp_id]

@[simp] theorem canonicalHomIso_hom : (canonicalHomIso hD P Y).hom = pointsRestrict hD P Y := rfl

@[simp] theorem canonicalHomIso_inv : (canonicalHomIso hD P Y).inv = pointsExtend P Y := rfl

variable {hD P Y}

/-- Naturality in the observed preorder. -/
theorem canonicalHomIso_naturality {Y' : ObservedPreorder ρ σ} (k : Y ⟶ Y') :
    homPost (canonical P) k ≫ (canonicalHomIso hD P Y').hom =
      (canonicalHomIso hD P Y).hom ≫ functorPost P (ptMap k) := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine functorObject_ext fun T e x => (cancel_mono Y'.points.arrow).mp ?_
  rw [← Category.assoc, canonicalHomIso_hom, functorValue_pointsRestrict, ← Category.assoc,
    valueAt_homPost, functorValue_post, Category.assoc (functorValue _ _), ptMap_arrow,
    ← Category.assoc _ Y.points.arrow, canonicalHomIso_hom, functorValue_pointsRestrict]

/-- Naturality in the poset. -/
theorem canonicalHomIso_naturality_left {P' : OmegaCat ρ} (m : P' ⟶ P) :
    homPre Y (canonicalMap m) ≫ (canonicalHomIso hD P' Y).hom =
      (canonicalHomIso hD P Y).hom ≫ functorPre (ptCat Y) m := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine functorObject_ext fun T e x => (cancel_mono Y.points.arrow).mp ?_
  rw [← Category.assoc, canonicalHomIso_hom, functorValue_pointsRestrict, ← Category.assoc,
    valueAt_homPre, functorValue_pre, canonicalHomIso_hom, functorValue_pointsRestrict,
    canonicalMap_map]

end Points

end ObservedPreorder

/-! ## `FΣ ⊣ PtΣ` on hom-objects -/

namespace ObservedDcpo

open ObservedPreorder

variable (hD : IsDominance ρ σ) (P : OmegaCat ρ) (D : ObservedDcpo ρ σ)

/-- **Theorem 18.1 (effective-point adjunction), internally enriched.** Restriction to
principal ideals followed by corestriction to effective points is an isomorphism of
Ω-categories `EDcpoΣ(FΣ P, D) ≅ Pos(P, PtΣ D)`. -/
def effectivePointHomIso :
    homObject (freeObs (canonical (σ := σ) P)) D ≅ functorObject P (ptCat (underlying D)) :=
  freeHomIso (canonical P) D ≪≫ canonicalHomIso hD P (underlying D)

variable {hD P D}

/-- The hom-isomorphism is restriction to principal ideals: `f ↦ (p ↦ f(↓p))`. -/
theorem functorValue_effectivePointHomIso
    (F : Γ ⟶ (homObject (freeObs (canonical (σ := σ) P)) D).carrier) (x : Γ ⟶ P.carrier) :
    functorValue (F ≫ (effectivePointHomIso hD P D).hom.arrow) x ≫ (underlying D).points.arrow =
      valueAt (freeObs (canonical P)) D F (x ≫ unitArrow (canonical P)) := by
  rw [effectivePointHomIso, Iso.trans_hom, OmegaFunctor.arrow_comp, ← Category.assoc,
    canonicalHomIso_hom, functorValue_pointsRestrict, freeHomIso_hom, valueAt_restrict]

/-- The inverse is the directed extension: `g♯(I) = ⊔ {g(p) | p ∈ I}`. -/
theorem valueAt_effectivePointHomIso_inv_le
    (G : Γ ⟶ (functorObject P (ptCat (underlying D))).carrier)
    (I : Γ ⟶ (freeObs (canonical (σ := σ) P)).dcpo.A.carrier) (z : Γ ⟶ D.dcpo.A.carrier) :
    D.dcpo.A.relates
        (valueAt (freeObs (canonical P)) D (G ≫ (effectivePointHomIso hD P D).inv.arrow) I) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier), Ideal.Mem P p (e ≫ I) →
        D.dcpo.A.relates (functorValue (e ≫ G) p ≫ (underlying D).points.arrow) (e ≫ z) := by
  rw [effectivePointHomIso, Iso.trans_inv, OmegaFunctor.arrow_comp, ← Category.assoc,
    valueAt_freeHomIso_inv_le]
  simp only [← Category.assoc, valueAt_pointsExtend, canonicalHomIso_inv]

/-- Naturality in the effective dcpo. -/
theorem effectivePointHomIso_naturality {D' : ObservedDcpo ρ σ} (k : D ⟶ D') :
    homPost (freeObs (canonical P)) k ≫ (effectivePointHomIso hD P D').hom =
      (effectivePointHomIso hD P D).hom ≫
        functorPost P (ptMap (toObservedPreorder.map k)) := by
  rw [effectivePointHomIso, effectivePointHomIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, freeHomIso_naturality, Category.assoc, canonicalHomIso_naturality,
    Category.assoc]

/-- Naturality in the poset. -/
theorem effectivePointHomIso_naturality_left {P' : OmegaCat ρ} (m : P' ⟶ P) :
    homPre D (EffectiveDcpo.toObservedDcpo.map
        (ObservedPreorder.completionMonad.free.map (canonicalMap m))) ≫
        (effectivePointHomIso hD P' D).hom =
      (effectivePointHomIso hD P D).hom ≫ functorPre (ptCat (underlying D)) m := by
  rw [effectivePointHomIso, effectivePointHomIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, freeHomIso_naturality_left, Category.assoc,
    canonicalHomIso_naturality_left, Category.assoc]

end ObservedDcpo

end EffectiveDomainTheory
