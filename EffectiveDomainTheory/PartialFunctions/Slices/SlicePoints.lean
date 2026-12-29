import EffectiveDomainTheory.PartialFunctions.Slices.SliceObservations
import EffectiveDomainTheory.PartialFunctions.ChuRepresentation

/-!
# Effective points and observations under reindexing (§33.2, Proposition 33.3)

For `u : T → S` and an effective dcpo `D` over `S`, a generalized element `x` of `u* D` is an
effective point of `u* D` exactly when, read over `S`, it is an effective point of `D`: the
observations of `u* D` at a stage are those of `D` at its image under `Σ_u`, and the truth
value `⟦U(x)⟧` is the same subobject of the stage in both readings. Hence
`PtΣ(u* D) = u*(PtΣ D)` as subobjects of `u* D`, giving the Beck–Chevalley isomorphism

  `u* P_S D ≅ P_T (u* D)`,

natural in effective maps. In the same way `O_T(u* D) ≅ u* O_S(D)`, naturally in inverse
image, and the two comparisons commute with evaluation `Obs_D : O_D × P_D → Σ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace ObservedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

variable (ρ σ) in
/-- **The observation construction** `D ↦ O_D`, contravariant through inverse image. -/
@[simps] def obsFunctor : (ObservedDcpo ρ σ)ᵒᵖ ⥤ C where
  obj D := (D.unop.obs : C)
  map F := obsMap F.unop
  map_id D := obsMap_id D.unop
  map_comp F G := obsMap_comp G.unop F.unop

end ObservedDcpo

namespace Slice

variable {C : Type u} [Category.{v} C] [Regular C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

/-! ## Reindexing subobjects -/

section Sub

instance {X Y : Over S} (m : X ⟶ Y) [Mono m] : Mono ((reindex u).map m) := inferInstance

theorem factors_mk_reindex {X Y : Over S} (m : X ⟶ Y) [Mono m] {W : Over T}
    (y : W ⟶ (reindex u).obj Y) :
    (Subobject.mk ((reindex u).map m)).Factors y ↔ (Subobject.mk m).Factors (toS y) := by
  rw [mk_factors_iff', mk_factors_iff']
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨toS h, by rw [← toS_comp_map, hh]⟩
  · rintro ⟨h, hh⟩
    refine ⟨ofS h, toS_injective ?_⟩
    rw [toS_comp_map, toS_ofS, hh]

/-- The reindexed subobject is the image of the reindexed inclusion. -/
theorem pb_eq_mk {X : Over S} (Q : Subobject X) :
    pb u Q = Subobject.mk ((reindex u).map Q.arrow) :=
  eq_of_holds fun _ y => by rw [factors_pb, factors_mk_reindex, Subobject.mk_arrow]

omit [Regular C] in
/-- Subobjects of a stage over `T` agreeing at all stages, read over `S` through `Σ_u`, have
the same underlying subobject. -/
theorem lower_eq_of_push {W : Over T} {QS : Subobject ((push u).obj W)} {QT : Subobject W}
    (h : ∀ ⦃V : Over T⦄ (k : V ⟶ W), QT.Factors k ↔ QS.Factors ((push u).map k)) :
    lower QS = lower QT :=
  eq_of_holds fun _ c => by
    change _ ↔ (lower QT).Factors (c : _ ⟶ W.left)
    rw [factors_lower_iff QT c, h]
    exact factors_lower QS ((push u).map (over (X := W) c))

end Sub

variable [CartesianMonoidalCategory C]

section Truth

/-- Classified truth values agree when their underlying subobjects do. -/
theorem truthS_homEquiv_symm {W : Over T} (Q : Subobject W) (Q' : Subobject ((push u).obj W))
    (h : lower Q' = lower Q) :
    truthS u ((rho ρ T).homEquiv.symm Q) = (rho ρ S).homEquiv.symm Q' := by
  change (toOmegaEquiv ((push u).obj W)).symm (toOmegaEquiv W ((toOmegaEquiv W).symm
    (ρ.homEquiv.symm (lower Q)))) =
      (toOmegaEquiv ((push u).obj W)).symm (ρ.homEquiv.symm (lower Q'))
  rw [Equiv.apply_symm_apply, h]
  rfl

end Truth

instance {P Q : OmegaCat (rho ρ T)} (e : P ≅ Q) : IsIso e.inv.arrow :=
  inferInstanceAs (IsIso e.symm.hom.arrow)

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

open Points

/-! ## Effective points -/

section Points

variable {P : OmegaCat (rho ρ S)}

@[reassoc (attr := simp)] theorem upperIso_hom_inv_arrow :
    (upperIso u P).hom.arrow ≫ (upperIso u P).inv.arrow = 𝟙 _ :=
  congrArg OmegaFunctor.arrow (upperIso u P).hom_inv_id

@[reassoc (attr := simp)] theorem upperIso_inv_hom_arrow :
    (upperIso u P).inv.arrow ≫ (upperIso u P).hom.arrow = 𝟙 _ :=
  congrArg OmegaFunctor.arrow (upperIso u P).inv_hom_id

theorem forall_upS {W : Over T} {φ : ((push u).obj W ⟶ (Upper.obj P).carrier) → Prop} :
    (∀ U, φ U) ↔ ∀ V : W ⟶ (Upper.obj (omegaObj u P)).carrier, φ (upS u V) := by
  rw [forall_elt]
  exact ⟨fun h V => h (V ≫ (upperIso u P).inv.arrow),
    fun h U => by simpa only [upS_ofS] using h (U ≫ (upperIso u P).hom.arrow)⟩

/-- `⟦V(x)⟧` over `T` is `⟦V(x)⟧` over `S`. -/
theorem lower_value {W : Over T} (x : W ⟶ (reindex u).obj P.carrier)
    (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    lower (value P (toS x) (upS u V)) = lower (value (omegaObj u P) x V) :=
  lower_eq_of_push fun _ k => by
    rw [factors_value, factors_value, ← toS_comp, upS_comp, mem_upS]

/-- **A point of `u* D` is effective iff it is effective over `S`.** -/
theorem factors_points_obsT (O : Subobject (Upper.obj P).carrier) {W : Over T}
    (x : W ⟶ (reindex u).obj P.carrier) :
    (points (sigma σ T) (omegaObj u P) (obsT u O)).Factors x ↔
      (points (sigma σ S) P O).Factors (toS x) := by
  rw [factors_points_iff, factors_points_iff]
  refine Iff.trans ?_ (forall_push (Φ := fun _ e => ∀ U : _ ⟶ (Upper.obj P).carrier,
    O.Factors U → Admissible (rho ρ S) (sigma σ S) (value P (e ≫ toS x) U))).symm
  refine forall_congr' fun W' => forall_congr' fun k => ?_
  refine Iff.trans ?_ (forall_upS (φ := fun U => O.Factors U →
    Admissible (rho ρ S) (sigma σ S) (value P ((push u).map k ≫ toS x) U))).symm
  refine forall_congr' fun V => ?_
  rw [factors_obsT, admissible_iff, admissible_iff, ← toS_comp, lower_value]

theorem points_obsT (O : Subobject (Upper.obj P).carrier) :
    points (sigma σ T) (omegaObj u P) (obsT u O) = pb u (points (sigma σ S) P O) :=
  eq_of_holds fun _ x => by rw [factors_points_obsT, factors_pb]

variable (u P) in
/-- `u* PtΣ_S(P, O) ≅ PtΣ_T(u* P, u* O)`. -/
def pointsIso (O : Subobject (Upper.obj P).carrier) :
    (reindex u).obj (points (sigma σ S) P O : Over S) ≅
      (points (sigma σ T) (omegaObj u P) (obsT u O) : Over T) :=
  (Subobject.isoOfEqMk _ _ ((points_obsT O).trans (pb_eq_mk _))).symm

@[reassoc (attr := simp)] theorem pointsIso_hom_arrow (O : Subobject (Upper.obj P).carrier) :
    (pointsIso u P O).hom ≫ (points (sigma σ T) (omegaObj u P) (obsT u O)).arrow =
      (reindex u).map (points (sigma σ S) P O).arrow :=
  Subobject.ofMkLE_arrow ..

@[reassoc (attr := simp)] theorem pointsIso_inv_arrow (O : Subobject (Upper.obj P).carrier) :
    (pointsIso u P O).inv ≫ (reindex u).map (points (sigma σ S) P O).arrow =
      (points (sigma σ T) (omegaObj u P) (obsT u O)).arrow :=
  Subobject.ofLEMk_comp ..

end Points

/-! ## Observations -/

section Obs

variable {P : OmegaCat (rho ρ S)}

/-- Inverse image along `u* f` corresponds to inverse image along `f`. -/
@[reassoc] theorem upperIso_natural {Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    (reindex u).map (Upper.comap f) ≫ (upperIso u P).hom.arrow =
      (upperIso u Q).hom.arrow ≫ Upper.comap (omegaMap u f) := by
  have h : (reindex u).map (Upper.comap f) =
      ((upperIso u Q).hom.arrow ≫ Upper.comap (omegaMap u f)) ≫ (upperIso u P).inv.arrow := by
    apply toS_injective
    change _ = upS u _
    rw [upS_comap, ← Category.id_comp (upperIso u Q).hom.arrow, upS_ofS, ← toS_comp_map]
    exact congrArg toS (Category.id_comp _).symm
  rw [h, Category.assoc, upperIso_inv_hom_arrow, Category.comp_id]

theorem obsT_eq_mk (O : Subobject (Upper.obj P).carrier) :
    obsT u O = Subobject.mk ((reindex u).map O.arrow ≫ (upperIso u P).hom.arrow) :=
  eq_of_holds fun _ V => by
    rw [factors_obsT, upS, ← factors_pb, pb_eq_mk, mk_factors_iff', mk_factors_iff']
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [← Category.assoc, hy, Category.assoc, upperIso_inv_hom_arrow,
        Category.comp_id]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [← hy, Category.assoc, Category.assoc, upperIso_hom_inv_arrow]
      exact congrArg (y ≫ ·) (Category.comp_id _).symm

variable (u P) in
/-- `u* O_S ≅ O_T(u* D)`. -/
def obsIso (O : Subobject (Upper.obj P).carrier) :
    (reindex u).obj (O : Over S) ≅ (obsT u O : Over T) :=
  (Subobject.isoOfEqMk _ _ (obsT_eq_mk O)).symm

@[reassoc (attr := simp)] theorem obsIso_hom_arrow (O : Subobject (Upper.obj P).carrier) :
    (obsIso u P O).hom ≫ (obsT u O).arrow =
      (reindex u).map O.arrow ≫ (upperIso u P).hom.arrow :=
  Subobject.ofMkLE_arrow ..

end Obs

/-! ## The comparisons for effective dcpos -/

section Effective

open ObservedDcpo

variable (u) in
/-- **The effective-point comparison** `u* P_S D ≅ P_T (u* D)`. -/
def ptIso (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindex u).obj (pointsFunctor.obj X) ≅ pointsFunctor.obj (observedObj u X) :=
  pointsIso u X.dcpo.A X.obs

@[reassoc (attr := simp)] theorem ptIso_hom_arrow (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (ptIso u X).hom ≫ (ObservedPreorder.underlying (observedObj u X)).points.arrow =
      (reindex u).map (ObservedPreorder.underlying X).points.arrow :=
  pointsIso_hom_arrow _

@[reassoc] theorem ptIso_natural {X Y : ObservedDcpo (rho ρ S) (sigma σ S)} (F : X ⟶ Y) :
    (reindex u).map (pointsFunctor.map F) ≫ (ptIso u Y).hom =
      (ptIso u X).hom ≫ pointsFunctor.map (observedMap u F) := by
  rw [← cancel_mono (ObservedPreorder.underlying (observedObj u Y)).points.arrow, Category.assoc,
    ptIso_hom_arrow, ← CategoryTheory.Functor.map_comp, Category.assoc]
  change _ = _ ≫ ObservedPreorder.pointsFunctor.map _ ≫ _
  rw [ObservedPreorder.pointsFunctor_map_arrow, ptIso_hom_arrow_assoc]
  change (reindex u).map (ObservedPreorder.pointsFunctor.map _ ≫ _) = _
  rw [ObservedPreorder.pointsFunctor_map_arrow, CategoryTheory.Functor.map_comp]
  rfl

variable (ρ σ u) in
/-- **Proposition 33.3, the Beck–Chevalley square for effective points**:
`P_S ⋙ u* ≅ u* ⋙ P_T`. -/
def pointsComparison :
    pointsFunctor ⋙ reindex u ≅ observedFunctor ρ σ u ⋙ pointsFunctor :=
  NatIso.ofComponents (ptIso u) fun F => ptIso_natural F

variable (u) in
/-- **The observation comparison** `u* O_S D ≅ O_T (u* D)`. -/
def obsIsoD (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindex u).obj (X.obs : Over S) ≅ ((observedObj u X).obs : Over T) :=
  obsIso u X.dcpo.A X.obs

@[reassoc (attr := simp)] theorem obsIsoD_hom_arrow (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (obsIsoD u X).hom ≫ (observedObj u X).obs.arrow =
      (reindex u).map X.obs.arrow ≫ (upperIso u X.dcpo.A).hom.arrow :=
  obsIso_hom_arrow _

@[reassoc] theorem obsIsoD_natural {X Y : ObservedDcpo (rho ρ S) (sigma σ S)} (F : X ⟶ Y) :
    (reindex u).map (obsMap F) ≫ (obsIsoD u X).hom =
      (obsIsoD u Y).hom ≫ obsMap (observedMap u F) := by
  rw [← cancel_mono (observedObj u X).obs.arrow, Category.assoc, Category.assoc,
    obsMap_arrow, obsIsoD_hom_arrow_assoc, obsIsoD_hom_arrow,
    ← CategoryTheory.Functor.map_comp_assoc, obsMap_arrow, CategoryTheory.Functor.map_comp,
    Category.assoc, upperIso_natural, observedMap_map, dcpoMap_f]

variable (ρ σ u) in
/-- **Proposition 33.3 for observations**: `O_S ⋙ u* ≅ (u*)ᵒᵖ ⋙ O_T`. -/
def obsComparison :
    obsFunctor (rho ρ S) (sigma σ S) ⋙ reindex u ≅
      (observedFunctor ρ σ u).op ⋙ obsFunctor (rho ρ T) (sigma σ T) :=
  NatIso.ofComponents (fun X => obsIsoD u X.unop) fun F => obsIsoD_natural F.unop

/-- **The comparisons commute with evaluation**: `Obs_{u* D}` on transported arguments is
`Obs_D`, as a truth value over `S`. -/
theorem observe_comparison (X : ObservedDcpo (rho ρ S) (sigma σ S)) {W : Over T}
    (V : W ⟶ (reindex u).obj (X.obs : Over S))
    (x : W ⟶ (reindex u).obj (pointsFunctor.obj X)) :
    truthS u (lift (V ≫ (obsIsoD u X).hom) (x ≫ (ptIso u X).hom) ≫
        observe (sigma σ T) (observedObj u X).dcpo.A (observedObj u X).obs ≫
          (sigma σ T).arrow) =
      lift (toS V) (toS x) ≫ observe (sigma σ S) X.dcpo.A X.obs ≫ (sigma σ S).arrow := by
  rw [observe_value, observe_value]
  apply truthS_homEquiv_symm
  have hx : toS x ≫ (ObservedPreorder.underlying X).points.arrow =
      toS ((x ≫ (ptIso u X).hom) ≫
        (ObservedPreorder.underlying (observedObj u X)).points.arrow) := by
    rw [Category.assoc, ptIso_hom_arrow, toS_comp_map]
  have hV : toS V ≫ X.obs.arrow =
      upS u ((V ≫ (obsIsoD u X).hom) ≫ (observedObj u X).obs.arrow) := by
    rw [Category.assoc, obsIsoD_hom_arrow, ← Category.assoc, upS_ofS, toS_comp_map]
  rw [hx, hV]
  exact lower_value _ _

end Effective

end Slice

end EffectiveDomainTheory
