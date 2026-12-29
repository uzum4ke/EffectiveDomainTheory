import EffectiveDomainTheory.PartialFunctions.Slices.SliceIndexedFunctors

/-!
# Effective points and observations as indexed functors (§33.2, Proposition 33.3)

The effective-point functor `P : EDcpoΣ → E` and the observation functor `O : EDcpoΣᵒᵖ → E`
are indexed functors over `E`. Their comparisons are the Beck–Chevalley isomorphisms
`u* P_S D ≅ P_T(u* D)` and `u* O_S D ≅ O_T(u* D)` of `SlicePoints`; they are compatible with the
identity and composition constraints by `ptIso_id`, `ptIso_comp`, `obsIsoD_id` and
`obsIsoD_comp`.

The fibres of the indexed category of slices are the slices with their hom-types lifted
(`sliceIndexed`), so each comparison is the lift `isoU` of the comparison in `E/T`.

Checking these declarations requires the kernel to unfold the effective-point and observation
functors, at a cost of several tens of seconds each; the heartbeat bounds are raised for them
individually.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos.Partiality Partial PartialMapClassifier ObservedDcpo

/-! ## Simplification lemmas for the fibres -/

section SliceLemmas

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

@[simp] theorem sliceIndexed_comp_down {S : C} {X Y Z : (sliceIndexed.{u} C).Fib S}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).down = f.down ≫ g.down :=
  rfl

@[simp] theorem sliceIndexed_map_map_down {S T : C} (u : T ⟶ S)
    {X Y : (sliceIndexed.{u} C).Fib S} (f : X ⟶ Y) :
    (((sliceIndexed.{u} C).map u).map f).down = (Over.pullback u).map f.down :=
  rfl

@[simp] theorem sliceIndexed_mapId_inv_app_down (S : C) (X : (sliceIndexed.{u} C).Fib S) :
    (((sliceIndexed.{u} C).mapId S).inv.app X).down = (reindexId S).inv.app (X : Over S) :=
  rfl

@[simp] theorem sliceIndexed_mapComp_inv_app_down {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (X : (sliceIndexed.{u} C).Fib S) :
    (((sliceIndexed.{u} C).mapComp u v).inv.app X).down =
      (reindexComp u v).inv.app (X : Over S) :=
  rfl

@[simp] theorem comp_sliceMap_map_down {D : Type*} [Category D] {S T : C} (u : T ⟶ S)
    (F : D ⥤ (sliceIndexed.{u} C).Fib S) {X Y : D} (f : X ⟶ Y) :
    ((F ⋙ (sliceIndexed.{u} C).map u).map f).down = (Over.pullback u).map (F.map f).down :=
  rfl

end SliceLemmas

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)

/-! ## Simplification lemmas for effective dcpos -/

section ObservedLemmas

variable {ρ σ}

@[simp] theorem observedIndexed_map_map {S T : C} (u : T ⟶ S)
    {X Y : (observedIndexed ρ σ).Fib S} (f : X ⟶ Y) :
    ((observedIndexed ρ σ).map u).map f = observedMap u f :=
  rfl

@[simp] theorem observedIndexed_mapId_inv_app {S : C} (X : (observedIndexed ρ σ).Fib S) :
    ((observedIndexed ρ σ).mapId S).inv.app X = (observedIdIso X).inv :=
  rfl

@[simp] theorem observedIndexed_mapComp_inv_app {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (X : (observedIndexed ρ σ).Fib S) :
    ((observedIndexed ρ σ).mapComp u v).inv.app X = (observedCompIso u v X).inv :=
  rfl

end ObservedLemmas

/-! ## Effective points -/

/-- The effective points `P_S : EDcpoΣ(E/S) → E/S`. -/
def ptApp (S : C) : (observedIndexed ρ σ).Fib S ⥤ (sliceIndexed.{u} C).Fib S :=
  pointsFunctor ⋙ ULiftHom.up

@[simp] theorem ptApp_map_down {S : C} {X Y : (observedIndexed ρ σ).Fib S} (f : X ⟶ Y) :
    ((ptApp ρ σ S).map f).down = pointsFunctor.map f :=
  rfl

/-- The component `u* P_S D ≅ P_T(u* D)`. -/
def ptComp {S T : C} (u : T ⟶ S) (X : (observedIndexed ρ σ).Fib S) :
    (ptApp ρ σ S ⋙ (sliceIndexed.{u} C).map u).obj X ≅
      ((observedIndexed ρ σ).map u ⋙ ptApp ρ σ T).obj X :=
  isoU (ptIso u X)

@[simp] theorem ptComp_hom_down {S T : C} (u : T ⟶ S) (X : (observedIndexed ρ σ).Fib S) :
    (ptComp ρ σ u X).hom.down = (ptIso u X).hom :=
  rfl

section PointLemmas

variable {ρ σ}

@[simp] theorem comp_ptApp_map_down {D : Type*} [Category D] {S : C}
    (F : D ⥤ (observedIndexed ρ σ).Fib S) {X Y : D} (f : X ⟶ Y) :
    ((F ⋙ ptApp ρ σ S).map f).down = pointsFunctor.map (F.map f) :=
  rfl

theorem observedIndexed_map_map_arrow {S T : C} (u : T ⟶ S)
    {X Y : (observedIndexed ρ σ).Fib S} (f : X ⟶ Y) :
    (((observedIndexed ρ σ).map u).map f).map.f.arrow = (Over.pullback u).map f.map.f.arrow :=
  rfl

@[reassoc] theorem ptIso_hom_arrow_indexed {S T : C} (u : T ⟶ S)
    (X : (observedIndexed ρ σ).Fib S) :
    (ptIso u X).hom ≫ (pts (((observedIndexed ρ σ).map u).obj X)).arrow =
      (Over.pullback u).map (pts X).arrow :=
  ptIso_hom_arrow X

end PointLemmas

set_option maxHeartbeats 1000000 in
-- The kernel unfolds the effective-point or observation functor here (see the module doc).
theorem ptComp_natural {S T : C} (u : T ⟶ S) {X Y : (observedIndexed ρ σ).Fib S} (f : X ⟶ Y) :
    (ptApp ρ σ S ⋙ (sliceIndexed.{u} C).map u).map f ≫ (ptComp ρ σ u Y).hom =
      (ptComp ρ σ u X).hom ≫ ((observedIndexed ρ σ).map u ⋙ ptApp ρ σ T).map f := by
  apply ULift.ext
  rw [sliceIndexed_comp_down, sliceIndexed_comp_down, ptComp_hom_down, ptComp_hom_down,
    comp_sliceMap_map_down, comp_ptApp_map_down, ptApp_map_down]
  refine (cancel_mono (pts (((observedIndexed ρ σ).map u).obj Y)).arrow).mp ?_
  rw [Category.assoc, Category.assoc, pointsFunctor_map_arrow, ptIso_hom_arrow_indexed,
    ptIso_hom_arrow_indexed_assoc, observedIndexed_map_map_arrow, ← Functor.map_comp,
    ← Functor.map_comp, pointsFunctor_map_arrow]

/-- The comparison `u* P_S ≅ P_T u*`. -/
def ptCmp {S T : C} (u : T ⟶ S) :
    ptApp ρ σ S ⋙ (sliceIndexed.{u} C).map u ≅ (observedIndexed ρ σ).map u ⋙ ptApp ρ σ T :=
  NatIso.ofComponents (ptComp ρ σ u) (ptComp_natural ρ σ u)

@[simp] theorem ptCmp_hom_app {S T : C} (u : T ⟶ S) (X : (observedIndexed ρ σ).Fib S) :
    (ptCmp ρ σ u).hom.app X = (ptComp ρ σ u X).hom :=
  rfl

set_option maxHeartbeats 1000000 in
-- The kernel unfolds the effective-point or observation functor here (see the module doc).
theorem pt_cmpId : IndexedFunctor.CmpIdLaw (ptApp ρ σ) (@ptCmp _ _ _ _ _ _ ρ σ) := by
  intro S X
  apply ULift.ext
  rw [sliceIndexed_comp_down, sliceIndexed_mapId_inv_app_down, ptCmp_hom_app,
    ptComp_hom_down, ptApp_map_down, observedIndexed_mapId_inv_app]
  exact ptIso_id X

set_option maxHeartbeats 1000000 in
-- The kernel unfolds the effective-point or observation functor here (see the module doc).
theorem pt_cmpComp : IndexedFunctor.CmpCompLaw (ptApp ρ σ) (@ptCmp _ _ _ _ _ _ ρ σ) := by
  intro S T R u v X
  apply ULift.ext
  rw [sliceIndexed_comp_down, sliceIndexed_comp_down, sliceIndexed_comp_down,
    sliceIndexed_mapComp_inv_app_down, ptCmp_hom_app, ptComp_hom_down, sliceIndexed_map_map_down,
    ptCmp_hom_app, ptComp_hom_down, ptCmp_hom_app, ptComp_hom_down, ptApp_map_down,
    observedIndexed_mapComp_inv_app]
  exact ptIso_comp u v X

/-- **Proposition 33.3, effective points**: `P` is an indexed functor `EDcpoΣ → E` over `E`,
with comparison `u* P_S D ≅ P_T(u* D)`. -/
def pointsIndexed : IndexedFunctor (observedIndexed ρ σ) (sliceIndexed.{u} C) :=
  IndexedFunctor.ofComparison (ptApp ρ σ) (@ptCmp _ _ _ _ _ _ ρ σ)
    (@pt_cmpId _ _ _ _ _ _ ρ σ) (@pt_cmpComp _ _ _ _ _ _ ρ σ)

/-! ## Observations -/

/-- The observations `O_S : EDcpoΣ(E/S)ᵒᵖ → E/S`. -/
def obsApp (S : C) : ((observedIndexed ρ σ).op).Fib S ⥤ (sliceIndexed.{u} C).Fib S :=
  ObservedDcpo.obsFunctor (rho ρ S) (sigma σ S) ⋙ ULiftHom.up

/-- The component `u* O_S D ≅ O_T(u* D)`. -/
def obsComp {S T : C} (u : T ⟶ S) (X : ((observedIndexed ρ σ).op).Fib S) :
    (obsApp ρ σ S ⋙ (sliceIndexed.{u} C).map u).obj X ≅
      ((observedIndexed ρ σ).op.map u ⋙ obsApp ρ σ T).obj X :=
  isoU (obsIsoD u X.unop)

set_option maxHeartbeats 1000000 in
-- The kernel unfolds the effective-point or observation functor here (see the module doc).
theorem obsComp_natural {S T : C} (u : T ⟶ S) {X Y : ((observedIndexed ρ σ).op).Fib S}
    (f : X ⟶ Y) :
    (obsApp ρ σ S ⋙ (sliceIndexed.{u} C).map u).map f ≫ (obsComp ρ σ u Y).hom =
      (obsComp ρ σ u X).hom ≫ ((observedIndexed ρ σ).op.map u ⋙ obsApp ρ σ T).map f := by
  apply ULift.ext
  exact obsIsoD_natural f.unop

/-- The comparison `u* O_S ≅ O_T u*`. -/
def obsCmp {S T : C} (u : T ⟶ S) :
    obsApp ρ σ S ⋙ (sliceIndexed.{u} C).map u ≅ (observedIndexed ρ σ).op.map u ⋙ obsApp ρ σ T :=
  NatIso.ofComponents (obsComp ρ σ u) (obsComp_natural ρ σ u)

set_option maxHeartbeats 1000000 in
-- The kernel unfolds the effective-point or observation functor here (see the module doc).
theorem obs_cmpId : IndexedFunctor.CmpIdLaw (obsApp ρ σ) (@obsCmp _ _ _ _ _ _ ρ σ) := by
  intro S X
  apply ULift.ext
  exact obsIsoD_id X.unop

set_option maxHeartbeats 1000000 in
-- The kernel unfolds the effective-point or observation functor here (see the module doc).
theorem obs_cmpComp : IndexedFunctor.CmpCompLaw (obsApp ρ σ) (@obsCmp _ _ _ _ _ _ ρ σ) := by
  intro S T R u v X
  apply ULift.ext
  exact obsIsoD_comp u v X.unop

/-- **Proposition 33.3, observations**: `O` is an indexed functor `EDcpoΣᵒᵖ → E` over `E`,
with comparison `u* O_S D ≅ O_T(u* D)`. -/
def observationIndexed : IndexedFunctor (observedIndexed ρ σ).op (sliceIndexed.{u} C) :=
  IndexedFunctor.ofComparison (obsApp ρ σ) (@obsCmp _ _ _ _ _ _ ρ σ)
    (@obs_cmpId _ _ _ _ _ _ ρ σ) (@obs_cmpComp _ _ _ _ _ _ ρ σ)

end EffectiveDomainTheory.Slice
