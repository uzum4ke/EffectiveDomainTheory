import EffectiveDomainTheory.PartialFunctions.Slices.SliceAdmitted
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Indexed categories over `E` (§33.2, Proposition 33.3)

Slice pullback makes `S ↦ E/S` an indexed category: a pseudofunctor `Eᵒᵖ → Cat` whose identity
and composition constraints are the canonical isomorphisms `𝟙* ≅ id` and `(v u)* ≅ v* u*` of
pullbacks. The constructions of Chapter 6 are stable under reindexing, and their comparison
isomorphisms are assembled from these: the coherence of each indexed category below follows from
that of slice pullback, because each of its morphisms is determined by its underlying map in
`E`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w w' w₁ w₁' w₂ w₂' u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits

/-! ## Indexed categories and indexed functors -/

section Indexed

variable (C : Type u) [Category.{v} C]

/-- **An indexed category over `E`**: fibres `A^S`, reindexing functors `u* : A^S → A^T`, and
constraint isomorphisms `𝟙* ≅ id` and `(v ≫ u)* ≅ u* ⋙ v*` satisfying the coherence
conditions. It is a pseudofunctor `Eᵒᵖ → Cat` (`IndexedCat.toPseudofunctor`). -/
structure IndexedCat where
  /-- The fibre over `S`. -/
  Fib : C → Type w
  [cat : ∀ S, Category.{w'} (Fib S)]
  /-- Reindexing along `u : T → S`. -/
  map {S T : C} : (T ⟶ S) → (Fib S ⥤ Fib T)
  /-- The identity constraint. -/
  mapId (S : C) : map (𝟙 S) ≅ 𝟭 (Fib S)
  /-- The composition constraint. -/
  mapComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) : map (v ≫ u) ≅ map u ⋙ map v
  assoc {S T R Q : C} (u : T ⟶ S) (v : R ⟶ T) (x : Q ⟶ R) (X : Fib S) :
    (mapComp (v ≫ u) x).hom.app X ≫ (map x).map ((mapComp u v).hom.app X) ≫
      (mapComp v x).inv.app ((map u).obj X) ≫ (mapComp u (x ≫ v)).inv.app X =
        eqToHom (by simp)
  leftUnit {S T : C} (u : T ⟶ S) (X : Fib S) :
    (mapComp (𝟙 S) u).hom.app X ≫ (map u).map ((mapId S).hom.app X) = eqToHom (by simp)
  rightUnit {S T : C} (u : T ⟶ S) (X : Fib S) :
    (mapComp u (𝟙 T)).hom.app X ≫ (mapId T).hom.app ((map u).obj X) = eqToHom (by simp)

attribute [instance] IndexedCat.cat

variable {C}

/-- An indexed category as a pseudofunctor `Eᵒᵖ → Cat`. -/
def IndexedCat.toPseudofunctor (A : IndexedCat.{w, w'} C) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w', w} :=
  LocallyDiscrete.mkPseudofunctor (fun S => Cat.of (A.Fib S.unop))
    (fun f => (A.map f.unop).toCatHom)
    (fun S => Cat.Hom.isoMk (A.mapId S.unop))
    (fun f g => Cat.Hom.isoMk (A.mapComp f.unop g.unop))
    (fun f g h => by
      ext1; ext X
      simpa [Cat.associator_hom_app] using A.assoc f.unop g.unop h.unop X)
    (fun f => by
      ext1; ext X
      simpa [Cat.leftUnitor_hom_app] using A.leftUnit f.unop X)
    (fun f => by
      ext1; ext X
      simpa [Cat.rightUnitor_hom_app] using A.rightUnit f.unop X)

/-- **An indexed functor** `F : A → B` over `E`: functors `F^S : A^S → B^S` with natural
isomorphisms `u* F^S ≅ F^T u*` (the Beck–Chevalley isomorphisms) compatible with the identity and
composition constraints. It is a strong transformation of pseudofunctors
(`IndexedFunctor.toStrongTrans`). -/
structure IndexedFunctor (A : IndexedCat.{w₁, w₁'} C) (B : IndexedCat.{w₂, w₂'} C) where
  /-- The component over `S`. -/
  app (S : C) : A.Fib S ⥤ B.Fib S
  /-- The comparison `u* F^S ≅ F^T u*`. -/
  nat {S T : C} (u : T ⟶ S) : A.map u ⋙ app T ≅ app S ⋙ B.map u
  nat_id (S : C) (X : A.Fib S) :
    (nat (𝟙 S)).hom.app X ≫ (B.mapId S).hom.app ((app S).obj X) =
      (app S).map ((A.mapId S).hom.app X)
  nat_comp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : A.Fib S) :
    (nat (v ≫ u)).hom.app X ≫ (B.mapComp u v).hom.app ((app S).obj X) =
      (app R).map ((A.mapComp u v).hom.app X) ≫ (nat v).hom.app ((A.map u).obj X) ≫
        (B.map v).map ((nat u).hom.app X)

/-- An indexed functor as a strong transformation of pseudofunctors `Eᵒᵖ → Cat`. -/
def IndexedFunctor.toStrongTrans {A B : IndexedCat.{w, w'} C} (F : IndexedFunctor A B) :
    Pseudofunctor.StrongTrans A.toPseudofunctor B.toPseudofunctor where
  app S := (F.app S.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (F.nat f.as.unop)
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id S := by
    ext1; ext X
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Functor.comp_obj,
      Cat.Hom.id_toFunctor, Functor.id_obj, LocallyDiscrete.id_as, unop_id, Cat.Hom.isoMk_hom,
      Cat.Hom.toNatTrans_comp, NatTrans.toCatHom₂_toNatTrans, Cat.whiskerLeft_toNatTrans,
      NatTrans.comp_app, Functor.whiskerLeft_app, Cat.whiskerRight_toNatTrans,
      Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id]
    exact F.nat_id S.as.unop X
  naturality_comp f g := by
    ext1; ext X
    simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor, Functor.comp_obj,
      LocallyDiscrete.comp_as, unop_comp, Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
      NatTrans.toCatHom₂_toNatTrans, Cat.whiskerLeft_toNatTrans, NatTrans.comp_app,
      Functor.whiskerLeft_app, Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
      Cat.associator_inv_toNatTrans, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.comp_id, Category.id_comp]
    exact F.nat_comp f.as.unop g.as.unop X

end Indexed

/-! ## Coherence of slice pullback -/

section Slices

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

section Coherence

/-- A map into `u* X` is determined by its first projection, the second being the structure
map of its source. -/
theorem pullback_ext {S T : C} {u : T ⟶ S} {X : Over S} {Y : Over T}
    {f g : Y ⟶ (Over.pullback u).obj X}
    (h : f.left ≫ pullback.fst X.hom u = g.left ≫ pullback.fst X.hom u) : f = g :=
  Over.OverMorphism.ext (pullback.hom_ext h ((Over.w f).trans (Over.w g).symm))

variable (S : C)

/-- The identity constraint `𝟙* ≅ id` of slice pullback. -/
@[simps!]
def reindexId : Over.pullback (𝟙 S) ≅ 𝟭 (Over S) :=
  NatIso.ofComponents
    (fun X => {
      hom := Over.homMk (pullback.fst X.hom (𝟙 S)) (by simp [pullback.condition])
      inv := Over.homMk (pullback.lift (𝟙 X.left) X.hom (by simp)) (by simp)
      hom_inv_id := pullback_ext (by simp)
      inv_hom_id := by ext; simp })
    (fun f => by ext; simp)

variable {S} {T R : C} (u : T ⟶ S) (v : R ⟶ T)

/-- The composition constraint `(v ≫ u)* ≅ u* ⋙ v*` of slice pullback. -/
@[simps!]
def reindexComp : Over.pullback (v ≫ u) ≅ Over.pullback u ⋙ Over.pullback v :=
  NatIso.ofComponents
    (fun X => {
      hom := Over.homMk
        (pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ v)
          (by simp [pullback.condition])) (pullback.snd _ _) (by simp)) (by simp)
      inv := Over.homMk
        (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc]
              exact (pullback.condition (f := pullback.snd X.hom u) (g := v)) =≫ u |>.trans
                (Category.assoc _ _ _))) (by simp)
      hom_inv_id := pullback_ext (by simp)
      inv_hom_id := pullback_ext (pullback.hom_ext (by simp) (by simp [pullback.condition])) })
    (fun f => pullback_ext (pullback.hom_ext (by simp) (by simp)))

omit [HasPullbacks C] in
/-- Transport along an equality of maps: the first projections agree. -/
@[reassoc (attr := simp)]
theorem eqToHom_fst {S T Y : C} {x : Y ⟶ S} {a b : T ⟶ S} [HasPullback x a] [HasPullback x b]
    (h : a = b) (e : pullback x a = pullback x b) :
    eqToHom e ≫ pullback.fst x b = pullback.fst x a := by
  subst h
  simp

end Coherence

variable {S T R Q : C} (u : T ⟶ S) (v : R ⟶ T) (x : Q ⟶ R) (X : Over S)

/-- Associativity coherence of slice pullback. -/
theorem reindex_assoc :
    (reindexComp (v ≫ u) x).hom.app X ≫ (Over.pullback x).map ((reindexComp u v).hom.app X) ≫
      (reindexComp v x).inv.app ((Over.pullback u).obj X) ≫ (reindexComp u (x ≫ v)).inv.app X =
        eqToHom (by simp) :=
  pullback_ext (by simp)

/-- Left unit coherence of slice pullback. -/
theorem reindex_leftUnit :
    (reindexComp (𝟙 S) u).hom.app X ≫ (Over.pullback u).map ((reindexId S).hom.app X) =
      eqToHom (by simp) :=
  pullback_ext (by simp)

/-- Right unit coherence of slice pullback. -/
theorem reindex_rightUnit :
    (reindexComp u (𝟙 T)).hom.app X ≫ (reindexId T).hom.app ((Over.pullback u).obj X) =
      eqToHom (by simp) :=
  pullback_ext (by simp)

/-! ## The indexed category of slices -/

/-- Pullback on slices with morphisms lifted to a larger universe, so that the indexed
categories below share one bicategory `Cat`. -/
abbrev reindexU {S T : C} (u : T ⟶ S) : ULiftHom.{w} (Over S) ⥤ ULiftHom.{w} (Over T) where
  obj X := ((Over.pullback u).obj (X : Over S) : Over T)
  map f := ⟨(Over.pullback u).map f.down⟩
  map_id X := ULift.ext ((Over.pullback u).map_id (X : Over S))
  map_comp f g := ULift.ext ((Over.pullback u).map_comp f.down g.down)

omit [HasPullbacks C] in
/-- An isomorphism of `ULiftHom D` from one of `D`. -/
@[simps]
def isoU {D : Type*} [Category D] {X Y : ULiftHom.{w} D} (e : @Iso D _ X Y) : X ≅ Y where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := ULift.ext e.hom_inv_id
  inv_hom_id := ULift.ext e.inv_hom_id

omit [HasPullbacks C] in
@[simp] theorem uliftHom_comp_down {D : Type*} [Category D] {X Y Z : ULiftHom.{w} D}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).down = f.down ≫ g.down :=
  rfl

omit [HasPullbacks C] in
@[simp] theorem uliftHom_eqToHom_down {D : Type*} [Category D] {X Y : ULiftHom.{w} D}
    (e : X = Y) : (eqToHom e).down = eqToHom (congrArg ULiftHom.objDown e) := by
  subst e
  rfl

variable (C) in
/-- **The indexed category of slices** `S ↦ E/S`, `u ↦ u*`, a pseudofunctor `Eᵒᵖ → Cat` whose
constraints are the canonical isomorphisms of pullbacks. (Morphisms are lifted to the universe
`max v w`.) -/
def sliceIndexed : IndexedCat.{max u v, max v w} C where
  Fib S := ULiftHom.{w} (Over S)
  map := reindexU
  mapId S := NatIso.ofComponents (fun X => isoU ((reindexId S).app X))
    (fun f => ULift.ext ((reindexId S).hom.naturality f.down))
  mapComp u v := NatIso.ofComponents (fun X => isoU ((reindexComp u v).app X))
    (fun f => ULift.ext ((reindexComp u v).hom.naturality f.down))
  assoc u v x X := ULift.ext (by simpa using reindex_assoc u v x X)
  leftUnit u X := ULift.ext (by simpa using reindex_leftUnit u X)
  rightUnit u X := ULift.ext (by simpa using reindex_rightUnit u X)

end Slices

/-! ## Ω-categories -/

section Omega

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω)

/-- `Σ_𝟙 B ≅ B`, the identity on underlying objects. -/
def pushId {S : C} (B : Over S) : (push (𝟙 S)).obj B ≅ B :=
  Over.isoMk (Iso.refl _) (by simp)

/-- `Σ_u Σ_v B ≅ Σ_(v ≫ u) B`, the identity on underlying objects. -/
def pushComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (B : Over R) :
    (push u).obj ((push v).obj B) ≅ (push (v ≫ u)).obj B :=
  Over.isoMk (Iso.refl _) (by simp)

variable {ρ} in
/-- The order of an Ω-category is invariant under change of stage along an isomorphism. -/
theorem relates_stage {S : C} {P : OmegaCat (rho ρ S)} {B B' : Over S} (i : B ≅ B')
    {x y : B ⟶ P.carrier} {x' y' : B' ⟶ P.carrier} (hx : x = i.hom ≫ x')
    (hy : y = i.hom ≫ y') : P.relates x y ↔ P.relates x' y' := by
  subst hx hy
  exact ⟨fun h => by simpa using P.reindex i.inv h, fun h => P.reindex i.hom h⟩

omit [CartesianMonoidalCategory C] in
/-- Truth of a family is invariant under change of stage along an isomorphism. -/
theorem holds_stage {S : C} {A J : Over S} {F : Subobject (A ⊗ J)} {B B' : Over S}
    (i : B ≅ B') {a : B ⟶ A} {j : B ⟶ J} {a' : B' ⟶ A} {j' : B' ⟶ J} (ha : a = i.hom ≫ a')
    (hj : j = i.hom ≫ j') : Family.Holds F a j ↔ Family.Holds F a' j' := by
  subst ha hj
  exact ⟨fun h => by simpa using Family.reindex i.inv h, fun h => Family.reindex i.hom h⟩

variable {ρ} in
@[simp] theorem eqToHom_arrow' {S : C} {P Q : OmegaCat (rho ρ S)} (e : P = Q) :
    (eqToHom e).arrow = eqToHom (congrArg OmegaCat.carrier e) := by
  subst e
  rfl

variable {ρ} in
theorem relates_reindexId {S : C} (P : OmegaCat (rho ρ S)) {W : Over S}
    (x y : W ⟶ (Over.pullback (𝟙 S)).obj P.carrier) :
    P.relates (x ≫ ((reindexId S).app P.carrier).hom) (y ≫ ((reindexId S).app P.carrier).hom) ↔
      (omegaObj (𝟙 S) P).relates x y := by
  rw [relates_omegaObj]
  refine (relates_stage (pushId W) ?_ ?_).symm <;>
    exact Over.OverMorphism.ext (by simp [pushId])

variable {ρ} in
theorem relates_reindexComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S))
    {W : Over R} (x y : W ⟶ (Over.pullback (v ≫ u)).obj P.carrier) :
    (omegaObj v (omegaObj u P)).relates (x ≫ ((reindexComp u v).app P.carrier).hom)
        (y ≫ ((reindexComp u v).app P.carrier).hom) ↔
      (omegaObj (v ≫ u) P).relates x y := by
  rw [relates_omegaObj, relates_omegaObj, relates_omegaObj]
  refine relates_stage (pushComp u v W) ?_ ?_ <;>
    exact Over.OverMorphism.ext (by simp [pushComp])

variable {ρ} in
/-- The component `𝟙* P ≅ P` of the identity constraint on Ω-categories. -/
def omegaIdIso {S : C} (P : OmegaCat (rho ρ S)) : omegaObj (𝟙 S) P ≅ P :=
  omegaIso ((reindexId S).app P.carrier) fun _ x y => relates_reindexId P x y

variable {ρ} in
/-- The component `(v ≫ u)* P ≅ v* u* P` of the composition constraint on Ω-categories. -/
def omegaCompIso {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    omegaObj (v ≫ u) P ≅ omegaObj v (omegaObj u P) :=
  omegaIso ((reindexComp u v).app P.carrier) fun _ x y => relates_reindexComp u v P x y

variable {ρ} in
@[simp] theorem omegaIdIso_hom_arrow {S : C} (P : OmegaCat (rho ρ S)) :
    (omegaIdIso P).hom.arrow = (reindexId S).hom.app P.carrier :=
  rfl

variable {ρ} in
@[simp] theorem omegaIdIso_inv_arrow {S : C} (P : OmegaCat (rho ρ S)) :
    (omegaIdIso P).inv.arrow = (reindexId S).inv.app P.carrier :=
  rfl

variable {ρ} in
@[simp] theorem omegaCompIso_hom_arrow {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (P : OmegaCat (rho ρ S)) :
    (omegaCompIso u v P).hom.arrow = (reindexComp u v).hom.app P.carrier :=
  rfl

variable {ρ} in
@[simp] theorem omegaCompIso_inv_arrow {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (P : OmegaCat (rho ρ S)) :
    (omegaCompIso u v P).inv.arrow = (reindexComp u v).inv.app P.carrier :=
  rfl

/-- The identity constraint `𝟙* ≅ id` on Ω-categories. -/
def omegaId (S : C) : omegaFunctor ρ (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents omegaIdIso
    (fun f => OmegaFunctor.ext ((reindexId S).hom.naturality f.arrow))

@[simp] theorem omegaId_app (S : C) (P : OmegaCat (rho ρ S)) :
    (omegaId ρ S).app P = omegaIdIso P :=
  rfl

/-- The composition constraint `(v ≫ u)* ≅ u* ⋙ v*` on Ω-categories. -/
def omegaComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) :
    omegaFunctor ρ (v ≫ u) ≅ omegaFunctor ρ u ⋙ omegaFunctor ρ v :=
  NatIso.ofComponents (omegaCompIso u v)
    (fun f => OmegaFunctor.ext ((reindexComp u v).hom.naturality f.arrow))

@[simp] theorem omegaComp_app {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    (omegaComp ρ u v).app P = omegaCompIso u v P :=
  rfl

@[simp] theorem omegaId_hom_app_arrow (S : C) (P : OmegaCat (rho ρ S)) :
    ((omegaId ρ S).hom.app P).arrow = (reindexId S).hom.app P.carrier :=
  rfl

@[simp] theorem omegaId_inv_app_arrow (S : C) (P : OmegaCat (rho ρ S)) :
    ((omegaId ρ S).inv.app P).arrow = (reindexId S).inv.app P.carrier :=
  rfl

@[simp] theorem omegaComp_hom_app_arrow {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (P : OmegaCat (rho ρ S)) :
    ((omegaComp ρ u v).hom.app P).arrow = (reindexComp u v).hom.app P.carrier :=
  rfl

@[simp] theorem omegaComp_inv_app_arrow {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (P : OmegaCat (rho ρ S)) :
    ((omegaComp ρ u v).inv.app P).arrow = (reindexComp u v).inv.app P.carrier :=
  rfl

@[simp] theorem omegaFunctor_map {S T : C} (u : T ⟶ S) {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    (omegaFunctor ρ u).map f = omegaMap u f :=
  rfl

/-- **The indexed category of internal Ω-categories**, `S ↦ Ωcat(E/S)`. -/
def omegaIndexed : IndexedCat.{max u v, max u v} C where
  Fib S := OmegaCat (rho ρ S)
  map := omegaFunctor ρ
  mapId := omegaId ρ
  mapComp := omegaComp ρ
  assoc u v x P := OmegaFunctor.ext (by
    simp only [Functor.comp_obj, omegaFunctor_map, OmegaFunctor.arrow_comp,
      omegaComp_hom_app_arrow, omegaMap_arrow, omegaComp_inv_app_arrow, eqToHom_arrow']
    exact reindex_assoc u v x P.carrier)
  leftUnit u P := OmegaFunctor.ext (by
    simp only [Functor.id_obj, Functor.comp_obj, omegaFunctor_map, OmegaFunctor.arrow_comp,
      omegaComp_hom_app_arrow, omegaMap_arrow, omegaId_hom_app_arrow, eqToHom_arrow']
    exact reindex_leftUnit u P.carrier)
  rightUnit u P := OmegaFunctor.ext (by
    simp only [Functor.id_obj, Functor.comp_obj, OmegaFunctor.arrow_comp,
      omegaComp_hom_app_arrow, omegaId_hom_app_arrow, eqToHom_arrow']
    exact reindex_rightUnit u P.carrier)

end Omega

/-! ## Coherence of the comparison isomorphisms -/

section Comparison

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω}

/-- `u* Up_S(P) ≅ Up_T(u* P)` at the identity is the identity constraint. -/
theorem upperIso_id {S : C} (P : OmegaCat (rho ρ S)) :
    (upperIso (𝟙 S) P).hom.arrow =
      (reindexId S).hom.app (Upper.obj P).carrier ≫ Upper.comap (omegaIdIso P).hom :=
  Upper.ext _ fun W e a => by
    refine (mem_upperIso P a e).trans ?_
    rw [← Category.assoc, Upper.mem_comap]
    exact holds_stage (pushId W) (Over.OverMorphism.ext (by simp [pushId]))
      (Over.OverMorphism.ext (by simp [pushId]))

/-- `u* Up_S(P) ≅ Up_T(u* P)` is compatible with the composition constraints. -/
theorem upperIso_comp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    (upperIso (v ≫ u) P).hom.arrow ≫ Upper.comap (omegaCompIso u v P).inv =
      (reindexComp u v).hom.app (Upper.obj P).carrier ≫
        (Over.pullback v).map (upperIso u P).hom.arrow ≫
          (upperIso v (omegaObj u P)).hom.arrow :=
  Upper.ext _ fun W e a => by
    have h1 : Upper.Mem (omegaObj v (omegaObj u P)) a
        (e ≫ (upperIso (v ≫ u) P).hom.arrow ≫ Upper.comap (omegaCompIso u v P).inv) ↔
        Upper.Mem P (toS (a ≫ (omegaCompIso u v P).inv.arrow)) (toS e) := by
      rw [← Category.assoc, Upper.mem_comap]
      exact mem_upperIso P _ e
    have h2 : Upper.Mem (omegaObj v (omegaObj u P)) a
        (e ≫ (reindexComp u v).hom.app (Upper.obj P).carrier ≫
          (Over.pullback v).map (upperIso u P).hom.arrow ≫
            (upperIso v (omegaObj u P)).hom.arrow) ↔
        Upper.Mem P (toS (toS a)) (toS (toS (e ≫ (reindexComp u v).hom.app _))) := by
      rw [← Category.assoc, ← Category.assoc]
      refine (mem_upperIso (omegaObj u P) a _).trans ?_
      rw [toS_comp_map]
      exact mem_upperIso P _ _
    rw [h1, h2]
    exact holds_stage (pushComp u v W).symm (Over.OverMorphism.ext (by simp [pushComp]))
      (Over.OverMorphism.ext (by simp [pushComp]))

/-- The lower image along an isomorphism is inverse image along its inverse. -/
theorem mem_lowerImage_iso {S : C} {P Q : OmegaCat (rho ρ S)} (e : P ≅ Q) {W : Over S}
    (I : W ⟶ (Ideal.obj P).carrier) (q : W ⟶ Q.carrier) :
    Ideal.Mem Q q (I ≫ (Ideal.completionFunctor.map e.hom).arrow) ↔
      Ideal.Mem P (q ≫ e.inv.arrow) I := by
  constructor
  · intro h
    obtain ⟨V, k, hk, p, hp, hqp⟩ := (Ideal.mem_lowerImage e.hom I q).mp h
    refine Ideal.mem_reflect P k ?_
    refine Ideal.lower P ?_ hp
    have h' := e.inv.map_rel hqp
    simpa only [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.hom_inv_id,
      OmegaFunctor.arrow_id, Category.comp_id] using h'
  · intro h
    simpa only [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.inv_hom_id,
      OmegaFunctor.arrow_id, Category.comp_id] using Ideal.mem_lowerImage_of_mem e.hom h

/-- `u* Idl_S(P) ≅ Idl_T(u* P)` at the identity is the identity constraint. -/
theorem idealIso_id {S : C} (P : OmegaCat (rho ρ S)) :
    (idealIso (𝟙 S) P).hom.arrow =
      (reindexId S).hom.app (Ideal.obj P).carrier ≫
        (Ideal.completionFunctor.map (omegaIdIso P).inv).arrow :=
  Ideal.ext _ fun W e a => by
    refine (mem_idealIso P a e).trans ?_
    rw [← Category.assoc]
    refine Iff.trans ?_ (mem_lowerImage_iso (omegaIdIso P).symm _ a).symm
    exact holds_stage (pushId W) (Over.OverMorphism.ext (by simp [pushId]))
      (Over.OverMorphism.ext (by simp [pushId]))

/-- `u* Idl_S(P) ≅ Idl_T(u* P)` is compatible with the composition constraints. -/
theorem idealIso_comp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    (idealIso (v ≫ u) P).hom.arrow ≫
        (Ideal.completionFunctor.map (omegaCompIso u v P).hom).arrow =
      (reindexComp u v).hom.app (Ideal.obj P).carrier ≫
        (Over.pullback v).map (idealIso u P).hom.arrow ≫
          (idealIso v (omegaObj u P)).hom.arrow :=
  Ideal.ext _ fun W e a => by
    have h1 : Ideal.Mem (omegaObj v (omegaObj u P)) a
        (e ≫ (idealIso (v ≫ u) P).hom.arrow ≫
          (Ideal.completionFunctor.map (omegaCompIso u v P).hom).arrow) ↔
        Ideal.Mem P (toS (a ≫ (omegaCompIso u v P).inv.arrow)) (toS e) := by
      rw [← Category.assoc, mem_lowerImage_iso]
      exact mem_idealIso P _ e
    have h2 : Ideal.Mem (omegaObj v (omegaObj u P)) a
        (e ≫ (reindexComp u v).hom.app (Ideal.obj P).carrier ≫
          (Over.pullback v).map (idealIso u P).hom.arrow ≫
            (idealIso v (omegaObj u P)).hom.arrow) ↔
        Ideal.Mem P (toS (toS a)) (toS (toS (e ≫ (reindexComp u v).hom.app _))) := by
      rw [← Category.assoc, ← Category.assoc]
      refine (mem_idealIso (omegaObj u P) a _).trans ?_
      rw [toS_comp_map]
      exact mem_idealIso P _ _
    rw [h1, h2]
    exact holds_stage (pushComp u v W).symm (Over.OverMorphism.ext (by simp [pushComp]))
      (Over.OverMorphism.ext (by simp [pushComp]))

/-- The inverse of `u* Up_S(P) ≅ Up_T(u* P)` at the identity. -/
theorem upperIso_id_inv {S : C} (P : OmegaCat (rho ρ S)) :
    (upperIso (𝟙 S) P).inv.arrow =
      Upper.comap (omegaIdIso P).inv ≫ (reindexId S).inv.app (Upper.obj P).carrier := by
  rw [← cancel_epi (upperIso (𝟙 S) P).hom.arrow, upperIso_hom_inv_arrow, upperIso_id,
    Category.assoc, ← Category.assoc (Upper.comap _), ← Upper.comap_comp, Iso.inv_hom_id,
    Upper.comap_id, Category.id_comp, Iso.hom_inv_id_app]
  rfl

/-- The inverse of `u* Up_S(P) ≅ Up_T(u* P)` and the composition constraints. -/
theorem upperIso_comp_inv {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    Upper.comap (omegaCompIso u v P).hom ≫ (upperIso (v ≫ u) P).inv.arrow =
      (upperIso v (omegaObj u P)).inv.arrow ≫ (Over.pullback v).map (upperIso u P).inv.arrow ≫
        (reindexComp u v).inv.app (Upper.obj P).carrier := by
  rw [← cancel_epi ((reindexComp u v).hom.app (Upper.obj P).carrier ≫
    (Over.pullback v).map (upperIso u P).hom.arrow ≫ (upperIso v (omegaObj u P)).hom.arrow)]
  conv_lhs => rw [← upperIso_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (Upper.comap _) (Upper.comap _), ← Upper.comap_comp, Iso.hom_inv_id,
    Upper.comap_id, Category.id_comp, upperIso_hom_inv_arrow, upperIso_hom_inv_arrow_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, upperIso_hom_inv_arrow]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
  rfl

/-- `upS` at the identity is transport along the identity constraint. -/
theorem upS_id {S : C} {P : OmegaCat (rho ρ S)} {W : Over S}
    (V : W ⟶ (Upper.obj (omegaObj (𝟙 S) P)).carrier) :
    upS (𝟙 S) V = (pushId W).hom ≫ V ≫ Upper.comap (omegaIdIso P).inv := by
  rw [upS, upperIso_id_inv]
  exact Over.OverMorphism.ext (by simp [pushId])

/-- `upS` along a composite is `upS` twice, up to the composition constraint. -/
theorem upS_compIso {S T R : C} (u : T ⟶ S) (v : R ⟶ T) {P : OmegaCat (rho ρ S)} {W : Over R}
    (V : W ⟶ (Upper.obj (omegaObj v (omegaObj u P))).carrier) :
    upS (v ≫ u) (V ≫ Upper.comap (omegaCompIso u v P).hom) =
      (pushComp u v W).inv ≫ upS u (upS v V) := by
  rw [upS, Category.assoc, upperIso_comp_inv]
  exact Over.OverMorphism.ext (by simp [upS, pushComp])

/-- The inverse form of `upS_compIso`. -/
theorem upS_compIso_inv {S T R : C} (u : T ⟶ S) (v : R ⟶ T) {P : OmegaCat (rho ρ S)}
    {W : Over R} (V : W ⟶ (Upper.obj (omegaObj (v ≫ u) P)).carrier) :
    upS u (upS v (V ≫ Upper.comap (omegaCompIso u v P).inv)) =
      (pushComp u v W).hom ≫ upS (v ≫ u) V := by
  have h := upS_compIso u v (V ≫ Upper.comap (omegaCompIso u v P).inv)
  rw [Category.assoc, ← Upper.comap_comp, Iso.hom_inv_id, Upper.comap_id,
    Category.comp_id] at h
  rw [h, Iso.hom_inv_id_assoc]

end Comparison

/-! ## The indexed categories of dcpos and of effective dcpos -/

section Dcpos

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)

/-- The identity constraint on internal dcpos. -/
def dcpoId (S : C) : dcpoFunctor ρ (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun D => Ideal.isoOfIso (omegaIdIso D.A))
    (fun f => Monad.Algebra.Hom.ext (OmegaFunctor.ext ((reindexId S).hom.naturality f.f.arrow)))

/-- The composition constraint on internal dcpos. -/
def dcpoComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) :
    dcpoFunctor ρ (v ≫ u) ≅ dcpoFunctor ρ u ⋙ dcpoFunctor ρ v :=
  NatIso.ofComponents (fun D => Ideal.isoOfIso (omegaCompIso u v D.A))
    (fun f => Monad.Algebra.Hom.ext
      (OmegaFunctor.ext ((reindexComp u v).hom.naturality f.f.arrow)))

variable {ρ} in
@[simp] theorem algebra_eqToHom_arrow {S : C} {D E : Ideal.Algebra (rho ρ S)} (e : D = E) :
    (eqToHom e).f.arrow = eqToHom (congrArg (fun D => D.A.carrier) e) := by
  subst e
  rfl

@[simp] theorem dcpoFunctor_map_f {S T : C} (u : T ⟶ S) {D E : Ideal.Algebra (rho ρ S)}
    (f : D ⟶ E) : ((dcpoFunctor ρ u).map f).f = omegaMap u f.f :=
  rfl

@[simp] theorem dcpoId_hom_app_f (S : C) (D : Ideal.Algebra (rho ρ S)) :
    ((dcpoId ρ S).hom.app D).f = (omegaIdIso D.A).hom :=
  rfl

@[simp] theorem dcpoComp_hom_app_f {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (D : Ideal.Algebra (rho ρ S)) : ((dcpoComp ρ u v).hom.app D).f = (omegaCompIso u v D.A).hom :=
  rfl

@[simp] theorem dcpoComp_inv_app_f {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (D : Ideal.Algebra (rho ρ S)) : ((dcpoComp ρ u v).inv.app D).f = (omegaCompIso u v D.A).inv :=
  rfl

@[simp] theorem dcpoId_hom_app_f' (S : C) (D : Ideal.Algebra (rho ρ S)) :
    ((dcpoId ρ S).hom.app D).f.arrow = (reindexId S).hom.app D.A.carrier :=
  rfl

theorem dcpo_assoc {S T R Q : C} (u : T ⟶ S) (v : R ⟶ T) (x : Q ⟶ R)
    (D : Ideal.Algebra (rho ρ S)) :
    (dcpoComp ρ (v ≫ u) x).hom.app D ≫ (dcpoFunctor ρ x).map ((dcpoComp ρ u v).hom.app D) ≫
      (dcpoComp ρ v x).inv.app ((dcpoFunctor ρ u).obj D) ≫ (dcpoComp ρ u (x ≫ v)).inv.app D =
        eqToHom (by simp) :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [Functor.comp_obj, Monad.Algebra.comp_f, dcpoComp_hom_app_f, dcpoFunctor_map_f,
      dcpoComp_inv_app_f, OmegaFunctor.arrow_comp, omegaCompIso_hom_arrow, omegaMap_arrow,
      omegaCompIso_inv_arrow, algebra_eqToHom_arrow]
    exact reindex_assoc u v x D.A.carrier))

theorem dcpo_leftUnit {S T : C} (u : T ⟶ S) (D : Ideal.Algebra (rho ρ S)) :
    (dcpoComp ρ (𝟙 S) u).hom.app D ≫ (dcpoFunctor ρ u).map ((dcpoId ρ S).hom.app D) =
      eqToHom (by simp) :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [Functor.id_obj, Functor.comp_obj, Monad.Algebra.comp_f, dcpoComp_hom_app_f,
      dcpoFunctor_map_f, dcpoId_hom_app_f, OmegaFunctor.arrow_comp, omegaCompIso_hom_arrow,
      omegaMap_arrow, omegaIdIso_hom_arrow, algebra_eqToHom_arrow]
    exact reindex_leftUnit u D.A.carrier))

theorem dcpo_rightUnit {S T : C} (u : T ⟶ S) (D : Ideal.Algebra (rho ρ S)) :
    (dcpoComp ρ u (𝟙 T)).hom.app D ≫ (dcpoId ρ T).hom.app ((dcpoFunctor ρ u).obj D) =
      eqToHom (by simp) :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [Functor.id_obj, Functor.comp_obj, Monad.Algebra.comp_f, dcpoComp_hom_app_f,
      dcpoId_hom_app_f, OmegaFunctor.arrow_comp, omegaCompIso_hom_arrow, omegaIdIso_hom_arrow,
      algebra_eqToHom_arrow]
    exact reindex_rightUnit u D.A.carrier))

variable {ρ σ}

/-- The component `𝟙* X ≅ X` of the identity constraint on effective dcpos. -/
def observedIdIso {S : C} (X : ObservedDcpo (rho ρ S) (sigma σ S)) : observedObj (𝟙 S) X ≅ X where
  hom := ⟨(Ideal.isoOfIso (omegaIdIso X.dcpo.A)).hom, fun W V hV => by
    change (obsT (𝟙 S) X.obs).Factors (V ≫ Upper.comap (omegaIdIso X.dcpo.A).hom)
    rw [factors_obsT, upS_id, Category.assoc, ← Upper.comap_comp, Iso.inv_hom_id,
      Upper.comap_id, Category.comp_id]
    exact Subobject.factors_of_factors_right _ hV⟩
  inv := ⟨(Ideal.isoOfIso (omegaIdIso X.dcpo.A)).inv, fun W V hV => by
    change (obsT (𝟙 S) X.obs).Factors V at hV
    change X.obs.Factors (V ≫ Upper.comap (omegaIdIso X.dcpo.A).inv)
    rw [factors_obsT, upS_id] at hV
    simpa using Subobject.factors_of_factors_right (pushId W).inv hV⟩
  hom_inv_id := ObservedDcpo.hom_ext (by exact (omegaIdIso X.dcpo.A).hom_inv_id)
  inv_hom_id := ObservedDcpo.hom_ext (by exact (omegaIdIso X.dcpo.A).inv_hom_id)

/-- The component `(v ≫ u)* X ≅ v* u* X` of the composition constraint on effective dcpos. -/
def observedCompIso {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    observedObj (v ≫ u) X ≅ observedObj v (observedObj u X) where
  hom := ⟨(Ideal.isoOfIso (omegaCompIso u v X.dcpo.A)).hom, fun W V hV => by
    change (obsT v (obsT u X.obs)).Factors V at hV
    change (obsT (v ≫ u) X.obs).Factors (V ≫ Upper.comap (omegaCompIso u v X.dcpo.A).hom)
    rw [factors_obsT, factors_obsT] at hV
    rw [factors_obsT, upS_compIso]
    exact Subobject.factors_of_factors_right _ hV⟩
  inv := ⟨(Ideal.isoOfIso (omegaCompIso u v X.dcpo.A)).inv, fun W V hV => by
    change (obsT (v ≫ u) X.obs).Factors V at hV
    change (obsT v (obsT u X.obs)).Factors (V ≫ Upper.comap (omegaCompIso u v X.dcpo.A).inv)
    rw [factors_obsT] at hV
    rw [factors_obsT, factors_obsT, upS_compIso_inv (P := X.dcpo.A) u v V]
    exact Subobject.factors_of_factors_right _ hV⟩
  hom_inv_id := ObservedDcpo.hom_ext (by exact (omegaCompIso u v X.dcpo.A).hom_inv_id)
  inv_hom_id := ObservedDcpo.hom_ext (by exact (omegaCompIso u v X.dcpo.A).inv_hom_id)

@[simp] theorem observedIdIso_hom_map_f {S : C} (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedIdIso X).hom.map.f = (omegaIdIso X.dcpo.A).hom :=
  rfl

@[simp] theorem observedCompIso_hom_map_f {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedCompIso u v X).hom.map.f = (omegaCompIso u v X.dcpo.A).hom :=
  rfl

@[simp] theorem observedCompIso_inv_map_f {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedCompIso u v X).inv.map.f = (omegaCompIso u v X.dcpo.A).inv :=
  rfl

@[simp] theorem observed_eqToHom_arrow {S : C} {X Y : ObservedDcpo (rho ρ S) (sigma σ S)}
    (e : X = Y) : (eqToHom e).map.f.arrow = eqToHom (congrArg (fun X => X.dcpo.A.carrier) e) := by
  subst e
  rfl

@[simp] theorem observedFunctor_map_map_f {S T : C} (u : T ⟶ S)
    {X Y : ObservedDcpo (rho ρ S) (sigma σ S)} (f : X ⟶ Y) :
    ((observedFunctor ρ σ u).map f).map.f = omegaMap u f.map.f :=
  rfl

variable (ρ σ)

/-- The identity constraint on effective dcpos. -/
def observedId (S : C) : observedFunctor ρ σ (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents observedIdIso
    (fun f => ObservedDcpo.hom_ext (OmegaFunctor.ext ((reindexId S).hom.naturality f.map.f.arrow)))

/-- The composition constraint on effective dcpos. -/
def observedComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) :
    observedFunctor ρ σ (v ≫ u) ≅ observedFunctor ρ σ u ⋙ observedFunctor ρ σ v :=
  NatIso.ofComponents (observedCompIso u v)
    (fun f => ObservedDcpo.hom_ext
      (OmegaFunctor.ext ((reindexComp u v).hom.naturality f.map.f.arrow)))

@[simp] theorem observedId_app {S : C} (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedId ρ σ S).app X = observedIdIso X :=
  rfl

@[simp] theorem observedComp_app {S T R : C} (u : T ⟶ S) (v : R ⟶ T)
    (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedComp ρ σ u v).app X = observedCompIso u v X :=
  rfl

theorem observed_assoc {S T R Q : C} (u : T ⟶ S) (v : R ⟶ T) (x : Q ⟶ R)
    (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedComp ρ σ (v ≫ u) x).hom.app X ≫
      (observedFunctor ρ σ x).map ((observedComp ρ σ u v).hom.app X) ≫
        (observedComp ρ σ v x).inv.app ((observedFunctor ρ σ u).obj X) ≫
          (observedComp ρ σ u (x ≫ v)).inv.app X = eqToHom (by simp) :=
  ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [Functor.comp_obj, ObservedDcpo.comp_map, Monad.Algebra.comp_f,
      observedFunctor_map_map_f, OmegaFunctor.arrow_comp, omegaMap_arrow, observed_eqToHom_arrow]
    exact reindex_assoc u v x X.dcpo.A.carrier))

theorem observed_leftUnit {S T : C} (u : T ⟶ S) (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedComp ρ σ (𝟙 S) u).hom.app X ≫
      (observedFunctor ρ σ u).map ((observedId ρ σ S).hom.app X) = eqToHom (by simp) :=
  ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [Functor.id_obj, Functor.comp_obj, ObservedDcpo.comp_map, Monad.Algebra.comp_f,
      observedFunctor_map_map_f, OmegaFunctor.arrow_comp, omegaMap_arrow, observed_eqToHom_arrow]
    exact reindex_leftUnit u X.dcpo.A.carrier))

theorem observed_rightUnit {S T : C} (u : T ⟶ S) (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedComp ρ σ u (𝟙 T)).hom.app X ≫
      (observedId ρ σ T).hom.app ((observedFunctor ρ σ u).obj X) = eqToHom (by simp) :=
  ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [Functor.id_obj, Functor.comp_obj, ObservedDcpo.comp_map, Monad.Algebra.comp_f,
      OmegaFunctor.arrow_comp, observed_eqToHom_arrow]
    exact reindex_rightUnit u X.dcpo.A.carrier))

end Dcpos

end EffectiveDomainTheory.Slice
