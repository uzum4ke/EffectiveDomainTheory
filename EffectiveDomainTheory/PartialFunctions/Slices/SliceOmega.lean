import EffectiveDomainTheory.PartialFunctions.Slices.SlicePullback
import EffectiveDomainTheory.OrderTheory.Presheaves

/-!
# Internal Ω-categories under reindexing (§33.2)

Reindexing `u* : E/S → E/T` carries an internal Ω-category `P` over `S` to one over `T`: its
hom-matrix is the reindexed matrix, so `x ≤ y` in `u* P` exactly when the corresponding
elements over `S` are related in `P`. This gives a functor `u* : Ωcat(E/S) → Ωcat(E/T)` which
preserves separation, the local order and enriched adjunctions.

Families parametrized by `Σ_u B` correspond bijectively and order-isomorphically to families
parametrized by `B`, compatibly with change of parameter. Consequently an Ω-category of
families cut out of a power object by a locus, such as the upper sets or the ideals of `P`,
is carried by `u*` to the Ω-category cut out by the corresponding locus over `T`
(`restrictIso`). This is the mechanism of the comparison isomorphisms of Proposition 33.3.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {S T : C} (u : T ⟶ S)

/-! ## Ω-categories -/

/-- `u* P` for an internal Ω-category `P` over `S`. -/
def omegaObj (P : OmegaCat (rho ρ S)) : OmegaCat (rho ρ T) :=
  OmegaCat.ofMatrix (pbProd u P.matrix)
    (fun _ x => (factors_pbProd P.matrix x x).mpr (P.refl (toS x)))
    (fun _ _ _ _ h k => (factors_pbProd P.matrix _ _).mpr
      (P.trans ((factors_pbProd P.matrix _ _).mp h) ((factors_pbProd P.matrix _ _).mp k)))

@[simp] theorem omegaObj_carrier (P : OmegaCat (rho ρ S)) :
    (omegaObj u P).carrier = (reindex u).obj P.carrier := rfl

variable {u}

theorem relates_omegaObj (P : OmegaCat (rho ρ S)) {B : Over T}
    (x y : B ⟶ (reindex u).obj P.carrier) :
    (omegaObj u P).relates x y ↔ P.relates (toS x) (toS y) := by
  have hm : (omegaObj u P).matrix = pbProd u P.matrix := by
    unfold omegaObj; exact OmegaCat.matrix_ofMatrix ..
  unfold OmegaCat.relates
  rw [hm, factors_pbProd]

variable (u) in
/-- `u*` on internal Ω-functors. -/
def omegaMap {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) : omegaObj u P ⟶ omegaObj u Q :=
  OmegaFunctor.ofArrow ((reindex u).map f.arrow) (fun _ x y h => by
    rw [relates_omegaObj, toS_comp_map, toS_comp_map]
    exact f.map_rel ((relates_omegaObj P x y).mp h))

@[simp] theorem omegaMap_arrow {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    (omegaMap u f).arrow = (reindex u).map f.arrow := rfl

@[simp] theorem omegaMap_id (P : OmegaCat (rho ρ S)) : omegaMap u (𝟙 P) = 𝟙 (omegaObj u P) :=
  OmegaFunctor.ext ((reindex u).map_id P.carrier)

@[simp] theorem omegaMap_comp {P Q R : OmegaCat (rho ρ S)} (f : P ⟶ Q) (g : Q ⟶ R) :
    omegaMap u (f ≫ g) = omegaMap u f ≫ omegaMap u g :=
  OmegaFunctor.ext ((reindex u).map_comp f.arrow g.arrow)

variable (ρ u) in
/-- **Reindexing of internal Ω-categories**, `u* : Ωcat(E/S) → Ωcat(E/T)`. -/
def omegaFunctor : OmegaCat (rho ρ S) ⥤ OmegaCat (rho ρ T) where
  obj := omegaObj u
  map := omegaMap u
  map_id := omegaMap_id
  map_comp := omegaMap_comp

theorem separated_omegaObj {P : OmegaCat (rho ρ S)} (h : P.IsSeparated) :
    (omegaObj u P).IsSeparated := fun _ _ _ hxy hyx =>
  toS_injective (h ((relates_omegaObj P _ _).mp hxy) ((relates_omegaObj P _ _).mp hyx))

theorem omegaMap_mono {P Q : OmegaCat (rho ρ S)} {f g : P ⟶ Q} (h : f ≤ g) :
    omegaMap u f ≤ omegaMap u g := fun _ x => by
  change (omegaObj u Q).relates (x ≫ (reindex u).map f.arrow) (x ≫ (reindex u).map g.arrow)
  rw [relates_omegaObj, toS_comp_map, toS_comp_map]
  exact h (toS x)

theorem isAdjoint_omegaMap {P Q : OmegaCat (rho ρ S)} {l : P ⟶ Q} {r : Q ⟶ P}
    (h : OmegaFunctor.IsAdjoint l r) : OmegaFunctor.IsAdjoint (omegaMap u l) (omegaMap u r) := by
  rw [OmegaFunctor.isAdjoint_iff] at h ⊢
  intro B x y
  change (omegaObj u Q).relates (x ≫ (reindex u).map l.arrow) y ↔
    (omegaObj u P).relates x (y ≫ (reindex u).map r.arrow)
  rw [relates_omegaObj, relates_omegaObj, toS_comp_map, toS_comp_map]
  exact h (toS x) (toS y)

/-! ## Families -/

omit [CartesianMonoidalCategory C] in
theorem holds_pbFam' {X : Over S} {B V : Over T} (F : Subobject (X ⊗ (push u).obj B))
    (a : V ⟶ (reindex u).obj X) (j : V ⟶ B) :
    Family.Holds (pbFam u F) a j ↔ Family.Holds F (toS a) ((push u).map j) :=
  holds_pbFam F a j

omit [CartesianMonoidalCategory C] in
theorem pbFam_changeParam {X : Over S} {B V : Over T} (F : Subobject (X ⊗ (push u).obj B))
    (e : V ⟶ B) :
    pbFam u (Family.changeParam F ((push u).map e)) = Family.changeParam (pbFam u F) e := by
  apply eq_of_holds
  intro W w
  rw [← lift_comp_fst_snd w]
  change Family.Holds (pbFam u _) _ _ ↔ Family.Holds (Family.changeParam _ _) _ _
  rw [Family.holds_changeParam]
  change (pbFam u _).Factors (lift _ _) ↔ (pbFam u F).Factors (lift _ _)
  rw [holds_pbFam, holds_pbFam]
  change Family.Holds _ _ _ ↔ Family.Holds _ _ _
  rw [Family.holds_changeParam]
  simp only [Functor.map_comp, Category.assoc]

omit [CartesianMonoidalCategory C] in
theorem pbFam_le_iff {X : Over S} {B : Over T} {F G : Subobject (X ⊗ (push u).obj B)} :
    pbFam u F ≤ pbFam u G ↔ F ≤ G := by
  constructor
  · intro h
    rw [← unpbFam_pbFam (u := u) F, ← unpbFam_pbFam (u := u) G]
    exact (subobjectEquiv _).symm.monotone
      ((Subobject.pullback _).monotone ((subobjectEquiv _).monotone h))
  · intro h
    exact (subobjectEquiv _).symm.monotone
      ((Subobject.pullback _).monotone ((subobjectEquiv _).monotone h))

omit [Regular C] [CartesianMonoidalCategory C] in
theorem inclusion_relates_iff_le {D : Type*} [Category D] [Regular D]
    [CartesianMonoidalCategory D] [MonoidalClosed D] {Ω' : D}
    {ρ' : SubobjectRepresentableBy Ω'} {A J Γ : D} (F : Subobject (A ⊗ J)) (j k : Γ ⟶ J) :
    (Family.inclusionCategory ρ' F).relates j k ↔
      Family.changeParam F j ≤ Family.changeParam F k := by
  rw [Family.inclusion_relates, le_iff_holds]
  constructor
  · intro h V w hw
    rw [← lift_comp_fst_snd w] at hw ⊢
    change Family.Holds _ _ _ at hw
    change Family.Holds _ _ _
    rw [Family.holds_changeParam] at hw ⊢
    exact h _ _ hw
  · intro h V e a ha
    have := h (lift a e) (by
      change Family.Holds _ _ _
      rwa [Family.holds_changeParam])
    change Family.Holds _ _ _ at this
    rwa [Family.holds_changeParam] at this

/-! ## Loci of families -/

section Locus

variable (u)
variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]
variable {X : Over S}
variable (LS : Subobject (Power (Ω := omega Ω S) X))
variable (LT : Subobject (Power (Ω := omega Ω T) ((reindex u).obj X)))

variable (ρ) in
/-- A locus over `T` corresponds to a locus over `S` when a family over `S` lies in the
locus exactly when its reindexing does. -/
def LocusCorr : Prop :=
  ∀ ⦃B : Over T⦄ (F : Subobject (X ⊗ (push u).obj B)),
    LT.Factors (classify (rho ρ T) (pbFam u F)) ↔ LS.Factors (classify (rho ρ S) F)

variable {LS LT}

variable (ρ) in
/-- The family over `S` named by a generalized element of `u* LS`. -/
abbrev famS {B : Over T} (x : B ⟶ (reindex u).obj (LS : Over S)) :
    Subobject (X ⊗ (push u).obj B) :=
  Family.changeParam (Family.restrict (rho ρ S) LS) (toS x)

variable (h : LocusCorr ρ u LS LT)
include h

/-- The comparison `u* LS → LT`. -/
def locusHom : (reindex u).obj (LS : Over S) ⟶ (LT : Over T) :=
  Family.encode LT (pbFam u (famS ρ u (𝟙 _))) ((h _).mpr (by
    rw [Family.restrict_classify]
    exact Subobject.factors_comp_arrow _))

/-- The comparison `LT → u* LS`. -/
def locusInv : (LT : Over T) ⟶ (reindex u).obj (LS : Over S) :=
  ofS (Family.encode LS (unpbFam u (Family.changeParam (Family.restrict (rho ρ T) LT) (𝟙 _)))
    ((h _).mp (by
      rw [pbFam_unpbFam, Family.restrict_classify]
      exact Subobject.factors_comp_arrow _)))

theorem changeParam_locusHom {B : Over T} (x : B ⟶ (reindex u).obj (LS : Over S)) :
    Family.changeParam (Family.restrict (rho ρ T) LT) (x ≫ locusHom u h) =
      pbFam u (famS ρ u x) := by
  rw [← Family.changeParam_comp, locusHom, Family.restrict_encode, famS, famS,
    ← pbFam_changeParam, Family.changeParam_comp, ← toS_comp, Category.comp_id]

theorem famS_locusInv {B : Over T} (y : B ⟶ (LT : Over T)) :
    famS ρ u (y ≫ locusInv u h) =
      unpbFam u (Family.changeParam (Family.restrict (rho ρ T) LT) y) := by
  rw [famS, toS_comp, locusInv, toS_ofS, ← Family.changeParam_comp, Family.restrict_encode,
    ← unpbFam_pbFam (u := u) (Family.changeParam _ ((push u).map y)), pbFam_changeParam,
    pbFam_unpbFam, Family.changeParam_comp, Category.comp_id]

@[reassoc (attr := simp)] theorem locusHom_locusInv :
    locusHom u h ≫ locusInv u h = 𝟙 _ := by
  apply toS_injective
  apply Family.restrict_ext (ρ := rho ρ S)
  change famS ρ u (locusHom u h ≫ locusInv u h) = famS ρ u (𝟙 _)
  rw [famS_locusInv, ← Category.id_comp (locusHom u h), changeParam_locusHom, unpbFam_pbFam]

@[reassoc (attr := simp)] theorem locusInv_locusHom :
    locusInv u h ≫ locusHom u h = 𝟙 _ := by
  apply Family.restrict_ext (ρ := rho ρ T)
  rw [changeParam_locusHom, ← Category.id_comp (locusInv u h), famS_locusInv, pbFam_unpbFam]

theorem holds_locusHom {W : Over T} (a : W ⟶ (reindex u).obj X)
    (I : W ⟶ (reindex u).obj (LS : Over S)) :
    Family.Holds (Family.restrict (rho ρ T) LT) a (I ≫ locusHom u h) ↔
      Family.Holds (Family.restrict (rho ρ S) LS) (toS a) (toS I) := by
  rw [← Category.id_comp (I ≫ locusHom u h), ← Family.holds_changeParam, changeParam_locusHom,
    holds_pbFam', famS, Family.holds_changeParam, CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem holds_locusInv {W : Over T} (a : W ⟶ (reindex u).obj X) (J : W ⟶ (LT : Over T)) :
    Family.Holds (Family.restrict (rho ρ S) LS) (toS a) (toS (J ≫ locusInv u h)) ↔
      Family.Holds (Family.restrict (rho ρ T) LT) a J := by
  rw [← holds_locusHom u h, Category.assoc, locusInv_locusHom, Category.comp_id]

/-- **Reindexing of a locus Ω-category.** The Ω-category of families in a locus over `S`,
reindexed, is the Ω-category of families in the corresponding locus over `T`. -/
def restrictIso :
    omegaObj u (Family.inclusionCategory (rho ρ S) (Family.restrict (rho ρ S) LS)) ≅
      Family.inclusionCategory (rho ρ T) (Family.restrict (rho ρ T) LT) where
  hom := OmegaFunctor.ofArrow (locusHom u h) (fun _ x y hxy => by
    rw [relates_omegaObj, inclusion_relates_iff_le] at hxy
    rw [inclusion_relates_iff_le, changeParam_locusHom, changeParam_locusHom]
    exact (pbFam_le_iff (u := u)).mpr hxy)
  inv := OmegaFunctor.ofArrow (locusInv u h) (fun _ x y hxy => by
    rw [inclusion_relates_iff_le] at hxy
    rw [relates_omegaObj, inclusion_relates_iff_le]
    change famS ρ u _ ≤ famS ρ u _
    rw [famS_locusInv, famS_locusInv, ← pbFam_le_iff (u := u), pbFam_unpbFam, pbFam_unpbFam]
    exact hxy)
  hom_inv_id := OmegaFunctor.ext (locusHom_locusInv u h)
  inv_hom_id := OmegaFunctor.ext (locusInv_locusHom u h)

@[simp] theorem restrictIso_hom_arrow : (restrictIso u h).hom.arrow = locusHom u h := rfl

@[simp] theorem restrictIso_inv_arrow : (restrictIso u h).inv.arrow = locusInv u h := rfl

end Locus

end EffectiveDomainTheory.Slice
