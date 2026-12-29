import EffectiveDomainTheory.PartialFunctions.Slices.SliceIndexed

/-!
# Indexed functors over `E` (§33.2, Proposition 33.3)

The completion, effective-point, observation and lifting constructions of Chapter 6 are indexed
functors over `E`:

* `Idl : Ωcat → Dcpo`, the free dcpo, with comparison `u* Idl_S(P) ≅ Idl_T(u* P)`;
* `JΣ : Ωcat → Ωcat`, the Σ-admissible ideals, with comparison `u* JΣ,S(P) ≅ JΣ,T(u* P)`;
* `P : EDcpoΣ → E`, the effective points, with comparison `u* P_S D ≅ P_T(u* D)`;
* `O : EDcpoΣᵒᵖ → E`, the observations, with comparison `u* O_S D ≅ O_T(u* D)`;
* `L : EDcpoΣ → EDcpoΣ`, the lifting, with comparison `u* L_S D ≅ L_T(u* D)`.

The comparisons are compatible with the identity and composition constraints of the indexed
categories involved; as in the proof of Proposition 33.3, this follows from the coherence of
slice pullback, because each morphism involved is determined by its underlying map in `E`.

The coherence conditions are stated once, as propositions about the data of an indexed category
or functor (`IndexedCat.AssocLaw`, `IndexedFunctor.CmpCompLaw`, …). The indexed categories and
functors below are assembled from proofs of these propositions, so that the kernel compares each
law with its proof up to syntactic equality rather than by unfolding the constructions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w w' w₁ w₁' w₂ w₂' u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits

/-! ## Coherence laws -/

namespace IndexedCat

section Laws

variable {C : Type u} [Category.{v} C] {Fib : C → Type w} [∀ S, Category.{w'} (Fib S)]
variable (map : ∀ {S T : C}, (T ⟶ S) → (Fib S ⥤ Fib T))
variable (mapId : ∀ S : C, map (𝟙 S) ≅ 𝟭 (Fib S))
variable (mapComp : ∀ {S T R : C} (u : T ⟶ S) (v : R ⟶ T), map (v ≫ u) ≅ map u ⋙ map v)

/-- The associativity condition on the constraints of an indexed category. -/
def AssocLaw : Prop :=
  ∀ {S T R Q : C} (u : T ⟶ S) (v : R ⟶ T) (x : Q ⟶ R) (X : Fib S),
    (mapComp (v ≫ u) x).hom.app X ≫ (map x).map ((mapComp u v).hom.app X) ≫
      (mapComp v x).inv.app ((map u).obj X) ≫ (mapComp u (x ≫ v)).inv.app X =
        eqToHom (by simp)

/-- The left unit condition on the constraints of an indexed category. -/
def LeftUnitLaw : Prop :=
  ∀ {S T : C} (u : T ⟶ S) (X : Fib S),
    (mapComp (𝟙 S) u).hom.app X ≫ (map u).map ((mapId S).hom.app X) = eqToHom (by simp)

/-- The right unit condition on the constraints of an indexed category. -/
def RightUnitLaw : Prop :=
  ∀ {S T : C} (u : T ⟶ S) (X : Fib S),
    (mapComp u (𝟙 T)).hom.app X ≫ (mapId T).hom.app ((map u).obj X) = eqToHom (by simp)

/-- An indexed category from its reindexing functors, constraints and coherence laws. -/
def ofLaws (h₁ : AssocLaw map mapComp) (h₂ : LeftUnitLaw map mapId mapComp)
    (h₃ : RightUnitLaw map mapId mapComp) : IndexedCat.{w, w'} C where
  Fib := Fib
  map := map
  mapId := mapId
  mapComp := mapComp
  assoc := h₁
  leftUnit := h₂
  rightUnit := h₃

end Laws

/-! ## The opposite indexed category -/

section Op

variable {C : Type u} [Category.{v} C]

theorem inv_eq_eqToHom {D : Type*} [Category D] {X Y : D} {f : X ⟶ Y} {g : Y ⟶ X}
    (hfg : f ≫ g = 𝟙 X) (h : X = Y) (hf : f = eqToHom h) : g = eqToHom h.symm := by
  subst h hf
  simpa using hfg

/-- **The opposite indexed category** `S ↦ (A^S)ᵒᵖ`, with reindexing `(u*)ᵒᵖ`. -/
def op (A : IndexedCat.{w, w'} C) : IndexedCat.{w, w'} C where
  Fib S := (A.Fib S)ᵒᵖ
  map u := (A.map u).op
  mapId S := NatIso.ofComponents (fun X => ((A.mapId S).app X.unop).op.symm)
    (fun f => Quiver.Hom.unop_inj ((A.mapId S).inv.naturality f.unop).symm)
  mapComp u v := NatIso.ofComponents (fun X => ((A.mapComp u v).app X.unop).op.symm)
    (fun f => Quiver.Hom.unop_inj ((A.mapComp u v).inv.naturality f.unop).symm)
  assoc u v x X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.comp_obj, NatIso.ofComponents_hom_app, Iso.symm_hom,
      Iso.op_inv, Iso.app_inv, Functor.op_map, Quiver.Hom.unop_op, NatIso.ofComponents_inv_app,
      Iso.symm_inv, Iso.op_hom, Iso.app_hom, unop_comp, eqToHom_unop]
    refine inv_eq_eqToHom ?_ _ (A.assoc u v x X.unop)
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app]
    simp)
  leftUnit u X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.id_obj, Functor.comp_obj, NatIso.ofComponents_hom_app,
      Iso.symm_hom, Iso.op_inv, Iso.app_inv, Functor.op_map, Quiver.Hom.unop_op, unop_comp,
      eqToHom_unop]
    refine inv_eq_eqToHom ?_ _ (A.leftUnit u X.unop)
    simp [← Functor.map_comp_assoc])
  rightUnit u X := Quiver.Hom.unop_inj (by
    simp only [Functor.op_obj, Functor.comp_obj, Functor.id_obj, NatIso.ofComponents_hom_app,
      Iso.symm_hom, Iso.op_inv, Iso.app_inv, unop_comp, Quiver.Hom.unop_op, eqToHom_unop]
    exact inv_eq_eqToHom (by simp) _ (A.rightUnit u X.unop))

variable (A : IndexedCat.{w, w'} C)

@[simp] theorem op_map {S T : C} (u : T ⟶ S) : A.op.map u = (A.map u).op :=
  rfl

@[simp] theorem op_mapId_hom_app (S : C) (X : (A.Fib S)ᵒᵖ) :
    (A.op.mapId S).hom.app X = ((A.mapId S).inv.app X.unop).op :=
  rfl

@[simp] theorem op_mapId_inv_app (S : C) (X : (A.Fib S)ᵒᵖ) :
    (A.op.mapId S).inv.app X = ((A.mapId S).hom.app X.unop).op :=
  rfl

@[simp] theorem op_mapComp_hom_app {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : (A.Fib S)ᵒᵖ) :
    (A.op.mapComp u v).hom.app X = ((A.mapComp u v).inv.app X.unop).op :=
  rfl

@[simp] theorem op_mapComp_inv_app {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : (A.Fib S)ᵒᵖ) :
    (A.op.mapComp u v).inv.app X = ((A.mapComp u v).hom.app X.unop).op :=
  rfl

end Op

end IndexedCat

/-! ## Indexed functors from comparison isomorphisms -/

namespace IndexedFunctor

section Laws

variable {C : Type u} [Category.{v} C] {A : IndexedCat.{w₁, w₁'} C} {B : IndexedCat.{w₂, w₂'} C}
variable (app : ∀ S : C, A.Fib S ⥤ B.Fib S)
variable (cmp : ∀ {S T : C} (u : T ⟶ S), app S ⋙ B.map u ≅ A.map u ⋙ app T)

/-- Compatibility of comparisons `u* F^S ≅ F^T u*` with the identity constraints. -/
def CmpIdLaw : Prop :=
  ∀ (S : C) (X : A.Fib S), (B.mapId S).inv.app ((app S).obj X) ≫ (cmp (𝟙 S)).hom.app X =
    (app S).map ((A.mapId S).inv.app X)

/-- Compatibility of comparisons `u* F^S ≅ F^T u*` with the composition constraints. -/
def CmpCompLaw : Prop :=
  ∀ {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : A.Fib S),
    (B.mapComp u v).inv.app ((app S).obj X) ≫ (cmp (v ≫ u)).hom.app X =
      (B.map v).map ((cmp u).hom.app X) ≫ (cmp v).hom.app ((A.map u).obj X) ≫
        (app R).map ((A.mapComp u v).inv.app X)

/-- An indexed functor from its components and coherent comparisons `u* F^S ≅ F^T u*`. -/
def ofComparison (h₁ : CmpIdLaw app cmp) (h₂ : CmpCompLaw app cmp) : IndexedFunctor A B where
  app := app
  nat u := (cmp u).symm
  nat_id S X := by
    rw [Iso.symm_hom, ← cancel_epi ((app S).map ((A.mapId S).inv.app X)),
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, ← h₁ S X]
    simp
  nat_comp u v X := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, ← cancel_epi ((B.map v).map
      ((cmp u).hom.app X) ≫ (cmp v).hom.app ((A.map u).obj X) ≫
        (app _).map ((A.mapComp u v).inv.app X))]
    conv_lhs => rw [← h₂ u v X]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]

end Laws

end IndexedFunctor

/-! ## Dcpos and effective dcpos -/

section Dcpos

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)

/-- **The indexed category of internal dcpos**, `S ↦ Dcpo(E/S)`. -/
def dcpoIndexed : IndexedCat.{max u v, max u v} C where
  Fib S := Ideal.Algebra (rho ρ S)
  cat _ := inferInstance
  map := @fun _ _ u => dcpoFunctor ρ u
  mapId := dcpoId ρ
  mapComp := @fun _ _ _ u v => dcpoComp ρ u v
  assoc := @fun _ _ _ _ u v x D => dcpo_assoc ρ u v x D
  leftUnit := @fun _ _ u D => dcpo_leftUnit ρ u D
  rightUnit := @fun _ _ u D => dcpo_rightUnit ρ u D

/-- The fibre `EDcpoΣ(E/S)`: effective dcpos over `S`. -/
def EDcpo (S : C) : Type (max u v) := ObservedDcpo (rho ρ S) (sigma σ S)

instance EDcpo.category (S : C) : Category (EDcpo ρ σ S) := ObservedDcpo.instCategory

/-- Reindexing of effective dcpos. -/
def edcpoMap {S T : C} (u : T ⟶ S) : EDcpo ρ σ S ⥤ EDcpo ρ σ T :=
  observedFunctor ρ σ u

/-- The identity constraint on effective dcpos. -/
def edcpoId (S : C) : edcpoMap ρ σ (𝟙 S) ≅ 𝟭 (EDcpo ρ σ S) :=
  observedId ρ σ S

/-- The composition constraint on effective dcpos. -/
def edcpoComp {S T R : C} (u : T ⟶ S) (v : R ⟶ T) :
    edcpoMap ρ σ (v ≫ u) ≅ edcpoMap ρ σ u ⋙ edcpoMap ρ σ v :=
  observedComp ρ σ u v

section Lemmas

variable {ρ σ}

@[simp] theorem edcpo_comp_map {S : C} {X Y Z : EDcpo ρ σ S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ObservedDcpo.Hom.map (f ≫ g) = ObservedDcpo.Hom.map f ≫ ObservedDcpo.Hom.map g :=
  rfl

@[simp] theorem edcpoMap_obj {S T : C} (u : T ⟶ S) (X : EDcpo ρ σ S) :
    (edcpoMap ρ σ u).obj X = observedObj u X :=
  rfl

@[simp] theorem edcpoMap_map_map_f {S T : C} (u : T ⟶ S) {X Y : EDcpo ρ σ S} (f : X ⟶ Y) :
    (ObservedDcpo.Hom.map ((edcpoMap ρ σ u).map f)).f = omegaMap u (ObservedDcpo.Hom.map f).f :=
  rfl

@[simp] theorem edcpoId_hom_app_map_f {S : C} (X : EDcpo ρ σ S) :
    (ObservedDcpo.Hom.map ((edcpoId ρ σ S).hom.app X)).f =
      (omegaIdIso (ObservedDcpo.dcpo X).A).hom :=
  rfl

@[simp] theorem edcpoId_inv_app_map_f {S : C} (X : EDcpo ρ σ S) :
    (ObservedDcpo.Hom.map ((edcpoId ρ σ S).inv.app X)).f =
      (omegaIdIso (ObservedDcpo.dcpo X).A).inv :=
  rfl

@[simp] theorem edcpoComp_hom_app_map_f {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : EDcpo ρ σ S) :
    (ObservedDcpo.Hom.map ((edcpoComp ρ σ u v).hom.app X)).f =
      (omegaCompIso u v (ObservedDcpo.dcpo X).A).hom :=
  rfl

@[simp] theorem edcpoComp_inv_app_map_f {S T R : C} (u : T ⟶ S) (v : R ⟶ T) (X : EDcpo ρ σ S) :
    (ObservedDcpo.Hom.map ((edcpoComp ρ σ u v).inv.app X)).f =
      (omegaCompIso u v (ObservedDcpo.dcpo X).A).inv :=
  rfl

@[simp] theorem edcpo_eqToHom_map_f_arrow {S : C} {X Y : EDcpo ρ σ S} (e : X = Y) :
    (ObservedDcpo.Hom.map (eqToHom e)).f.arrow =
      eqToHom (congrArg (fun X : EDcpo ρ σ S => (ObservedDcpo.dcpo X).A.carrier) e) := by
  subst e
  rfl

end Lemmas

theorem edcpo_assoc :
    IndexedCat.AssocLaw (@edcpoMap _ _ _ _ _ _ ρ σ) (@edcpoComp _ _ _ _ _ _ ρ σ) := by
  intro S T R Q u v x X
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  simp only [edcpo_comp_map, Monad.Algebra.comp_f, OmegaFunctor.arrow_comp,
    edcpoMap_map_map_f, omegaMap_arrow, edcpoComp_hom_app_map_f, edcpoComp_inv_app_map_f,
    omegaCompIso_hom_arrow, omegaCompIso_inv_arrow, edcpo_eqToHom_map_f_arrow]
  exact reindex_assoc u v x (ObservedDcpo.dcpo X).A.carrier

theorem edcpo_leftUnit :
    IndexedCat.LeftUnitLaw (@edcpoMap _ _ _ _ _ _ ρ σ) (edcpoId ρ σ)
      (@edcpoComp _ _ _ _ _ _ ρ σ) := by
  intro S T u X
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  simp only [edcpo_comp_map, Monad.Algebra.comp_f, OmegaFunctor.arrow_comp,
    edcpoMap_map_map_f, omegaMap_arrow, edcpoComp_hom_app_map_f, edcpoId_hom_app_map_f,
    omegaCompIso_hom_arrow, omegaIdIso_hom_arrow, edcpo_eqToHom_map_f_arrow]
  exact reindex_leftUnit u (ObservedDcpo.dcpo X).A.carrier

theorem edcpo_rightUnit :
    IndexedCat.RightUnitLaw (@edcpoMap _ _ _ _ _ _ ρ σ) (edcpoId ρ σ)
      (@edcpoComp _ _ _ _ _ _ ρ σ) := by
  intro S T u X
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  simp only [edcpo_comp_map, Monad.Algebra.comp_f, OmegaFunctor.arrow_comp,
    edcpoComp_hom_app_map_f, edcpoId_hom_app_map_f, omegaCompIso_hom_arrow,
    omegaIdIso_hom_arrow, edcpo_eqToHom_map_f_arrow]
  exact reindex_rightUnit u (ObservedDcpo.dcpo X).A.carrier

/-- **The indexed category of effective dcpos**, `S ↦ EDcpoΣ(E/S)`, with reindexing `u*` of
§33.2. -/
def observedIndexed : IndexedCat C :=
  IndexedCat.ofLaws (@edcpoMap _ _ _ _ _ _ ρ σ) (edcpoId ρ σ) (@edcpoComp _ _ _ _ _ _ ρ σ)
    (@edcpo_assoc _ _ _ _ _ _ ρ σ) (@edcpo_leftUnit _ _ _ _ _ _ ρ σ)
    (@edcpo_rightUnit _ _ _ _ _ _ ρ σ)

end Dcpos

/-! ## Coherence of the comparison isomorphisms -/

section Coherence

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality Partial PartialMapClassifier ObservedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T R : C}

/-- `u* Idl_S(P) ≅ Idl_T(u* P)` at the identity, as Ω-functors. -/
theorem idealIso_id_omega (P : OmegaCat (rho ρ S)) :
    (omegaIdIso (Ideal.obj P)).inv ≫ (idealIso (𝟙 S) P).hom =
      Ideal.completionFunctor.map (omegaIdIso P).inv :=
  OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, idealIso_id, omegaIdIso_inv_arrow, Iso.inv_hom_id_app_assoc])

/-- `u* Idl_S(P) ≅ Idl_T(u* P)` along a composite, as Ω-functors. -/
theorem idealIso_comp_omega (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    (omegaCompIso u v (Ideal.obj P)).inv ≫ (idealIso (v ≫ u) P).hom =
      omegaMap v (idealIso u P).hom ≫ (idealIso v (omegaObj u P)).hom ≫
        Ideal.completionFunctor.map (omegaCompIso u v P).inv := by
  have h : (idealIso (v ≫ u) P).hom ≫ Ideal.completionFunctor.map (omegaCompIso u v P).hom =
      (omegaCompIso u v (Ideal.obj P)).hom ≫ omegaMap v (idealIso u P).hom ≫
        (idealIso v (omegaObj u P)).hom :=
    OmegaFunctor.ext (by
      simpa only [OmegaFunctor.arrow_comp, omegaCompIso_hom_arrow, omegaMap_arrow] using
        idealIso_comp u v P)
  rw [Iso.inv_comp_eq, ← Functor.mapIso_inv, ← Category.assoc, ← Category.assoc,
    Iso.eq_comp_inv, Functor.mapIso_hom, h, Category.assoc]

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- Naturality of the identity constraint on Ω-categories, in the inverse direction. -/
theorem omegaIdIso_inv_natural {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    f ≫ (omegaIdIso Q).inv = (omegaIdIso P).inv ≫ omegaMap (𝟙 S) f :=
  OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp, omegaIdIso_inv_arrow,
      omegaIdIso_inv_arrow, omegaMap_arrow]
    exact (reindexId S).inv.naturality f.arrow)

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- Naturality of the composition constraint on Ω-categories, in the inverse direction. -/
theorem omegaCompIso_inv_natural (u : T ⟶ S) (v : R ⟶ T) {P Q : OmegaCat (rho ρ S)}
    (f : P ⟶ Q) :
    omegaMap v (omegaMap u f) ≫ (omegaCompIso u v Q).inv =
      (omegaCompIso u v P).inv ≫ omegaMap (v ≫ u) f :=
  OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp, omegaCompIso_inv_arrow,
      omegaCompIso_inv_arrow, omegaMap_arrow, omegaMap_arrow, omegaMap_arrow]
    exact (reindexComp u v).inv.naturality f.arrow)

/-- `u* JΣ,S(P) ≅ JΣ,T(u* P)` at the identity. -/
theorem admittedOmegaIso_id (P : OmegaCat (rho ρ S)) :
    (omegaIdIso ((Admitted.submonad (rho ρ S) (sigma σ S)).obj P)).inv ≫
        (admittedOmegaIso σ (𝟙 S) P).hom =
      (Admitted.submonad (rho ρ S) (sigma σ S)).map (omegaIdIso P).inv := by
  apply (Admitted.submonad (rho ρ S) (sigma σ S)).hom_ext
  rw [Category.assoc, admittedOmegaIso_incl, IdealSubmonad.map_incl, ← Category.assoc,
    ← omegaIdIso_inv_natural, Category.assoc, idealIso_id_omega]

/-- `u* JΣ,S(P) ≅ JΣ,T(u* P)` along a composite. -/
theorem admittedOmegaIso_comp (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    (omegaCompIso u v ((Admitted.submonad (rho ρ S) (sigma σ S)).obj P)).inv ≫
        (admittedOmegaIso σ (v ≫ u) P).hom =
      omegaMap v (admittedOmegaIso σ u P).hom ≫ (admittedOmegaIso σ v (omegaObj u P)).hom ≫
        (Admitted.submonad (rho ρ R) (sigma σ R)).map (omegaCompIso u v P).inv := by
  apply (Admitted.submonad (rho ρ R) (sigma σ R)).hom_ext
  rw [Category.assoc, admittedOmegaIso_incl, Category.assoc, Category.assoc,
    IdealSubmonad.map_incl, admittedOmegaIso_incl_assoc, ← omegaMap_comp_assoc,
    admittedOmegaIso_incl, omegaMap_comp_assoc, ← idealIso_comp_omega, ← Category.assoc,
    ← Category.assoc, ← omegaCompIso_inv_natural, Category.assoc]

/-- The effective-point comparison at the identity. -/
theorem ptIso_id (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindexId S).inv.app (pointsFunctor.obj X) ≫ (ptIso (𝟙 S) X).hom =
      pointsFunctor.map (observedIdIso X).inv := by
  rw [← cancel_mono (pts (observedObj (𝟙 S) X)).arrow, Category.assoc, ptIso_hom_arrow,
    pointsFunctor_map_arrow]
  exact ((reindexId S).inv.naturality (pts X).arrow).symm

/-- The effective-point comparison along a composite. -/
theorem ptIso_comp (u : T ⟶ S) (v : R ⟶ T) (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindexComp u v).inv.app (pointsFunctor.obj X) ≫ (ptIso (v ≫ u) X).hom =
      (Over.pullback v).map (ptIso u X).hom ≫ (ptIso v (observedObj u X)).hom ≫
        pointsFunctor.map (observedCompIso u v X).inv := by
  rw [← cancel_mono (pts (observedObj (v ≫ u) X)).arrow, Category.assoc, ptIso_hom_arrow,
    Category.assoc, Category.assoc, pointsFunctor_map_arrow, ptIso_hom_arrow_assoc,
    ← Functor.map_comp_assoc, ptIso_hom_arrow]
  exact ((reindexComp u v).inv.naturality (pts X).arrow).symm

/-- The observation comparison at the identity. -/
theorem obsIsoD_id (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindexId S).inv.app (X.obs : Over S) ≫ (obsIsoD (𝟙 S) X).hom =
      obsMap (observedIdIso X).hom := by
  rw [← cancel_mono (observedObj (𝟙 S) X).obs.arrow, Category.assoc, obsIsoD_hom_arrow,
    obsMap_arrow, upperIso_id, ← Category.assoc, ← (reindexId S).inv.naturality,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

/-- `u* Up_S(P) ≅ Up_T(u* P)` along a composite, in the direction of the comparisons. -/
theorem reindexComp_inv_upperIso (u : T ⟶ S) (v : R ⟶ T) (P : OmegaCat (rho ρ S)) :
    (reindexComp u v).inv.app (Upper.obj P).carrier ≫ (upperIso (v ≫ u) P).hom.arrow =
      (Over.pullback v).map (upperIso u P).hom.arrow ≫ (upperIso v (omegaObj u P)).hom.arrow ≫
        Upper.comap (omegaCompIso u v P).hom := by
  rw [← Category.comp_id (upperIso (v ≫ u) P).hom.arrow, ← Upper.comap_id, ← Iso.hom_inv_id,
    Upper.comap_comp, ← Category.assoc (upperIso (v ≫ u) P).hom.arrow, upperIso_comp]
  simp

/-- The observation comparison along a composite. -/
theorem obsIsoD_comp (u : T ⟶ S) (v : R ⟶ T) (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindexComp u v).inv.app (X.obs : Over S) ≫ (obsIsoD (v ≫ u) X).hom =
      (Over.pullback v).map (obsIsoD u X).hom ≫ (obsIsoD v (observedObj u X)).hom ≫
        obsMap (observedCompIso u v X).hom := by
  rw [← cancel_mono (observedObj (v ≫ u) X).obs.arrow]
  have h1 : ((reindexComp u v).inv.app (X.obs : Over S) ≫ (obsIsoD (v ≫ u) X).hom) ≫
      (observedObj (v ≫ u) X).obs.arrow =
      (Over.pullback v).map ((Over.pullback u).map X.obs.arrow) ≫
        (reindexComp u v).inv.app (Upper.obj X.dcpo.A).carrier ≫
          (upperIso (v ≫ u) X.dcpo.A).hom.arrow := by
    rw [Category.assoc, obsIsoD_hom_arrow]
    exact ((reindexComp u v).inv.naturality_assoc X.obs.arrow _).symm
  have h2 : ((Over.pullback v).map (obsIsoD u X).hom ≫ (obsIsoD v (observedObj u X)).hom ≫
        obsMap (observedCompIso u v X).hom) ≫ (observedObj (v ≫ u) X).obs.arrow =
      (Over.pullback v).map ((Over.pullback u).map X.obs.arrow) ≫
        (Over.pullback v).map (upperIso u X.dcpo.A).hom.arrow ≫
          (upperIso v (omegaObj u X.dcpo.A)).hom.arrow ≫
            Upper.comap (omegaCompIso u v X.dcpo.A).hom := by
    rw [Category.assoc, Category.assoc, obsMap_arrow, obsIsoD_hom_arrow_assoc,
      ← Functor.map_comp_assoc, obsIsoD_hom_arrow, Functor.map_comp_assoc]
    rfl
  rw [h1, h2, reindexComp_inv_upperIso]

omit [CartesianMonoidalCategory C] [∀ S : C, MonoidalClosed (Over S)] in
theorem toS_reindexId_inv {W X : Over S} (x : W ⟶ X) :
    toS (x ≫ (reindexId S).inv.app X) = (pushId W).hom ≫ x :=
  Over.OverMorphism.ext (by simp [pushId])

omit [CartesianMonoidalCategory C] [∀ S : C, MonoidalClosed (Over S)] in
theorem toS_reindexId {W X : Over S} (y : W ⟶ (reindex (𝟙 S)).obj X) :
    toS y = (pushId W).hom ≫ y ≫ (reindexId S).hom.app X :=
  Over.OverMorphism.ext (by simp [pushId])

omit [CartesianMonoidalCategory C] [∀ S : C, MonoidalClosed (Over S)] in
/-- Reading a generalized element over `S` in two steps is reading it along the composite. -/
theorem toS_toS (u : T ⟶ S) (v : R ⟶ T) {W : Over R} {X : Over S}
    (z : W ⟶ (reindex v).obj ((reindex u).obj X)) :
    toS (toS z) = (pushComp u v W).hom ≫ toS (z ≫ (reindexComp u v).inv.app X) :=
  Over.OverMorphism.ext (by simp [pushComp])

/-- The lifting comparison at the identity. -/
theorem partialIso_id (A : Over S) :
    (reindexId S).inv.app (omegaLift (rho ρ S) A).obj ≫ (partialIso (𝟙 S) A).hom =
      (liftingFunctor isDominance_top (omegaLift (rho ρ S))).map ((reindexId S).inv.app A) := by
  apply (omegaLift (rho ρ S) ((reindex (𝟙 S)).obj A)).hom_ext
  intro W x y
  rw [← Category.assoc, partialIso_eq_iff, map_value, toS_reindexId_inv, toS_reindexId,
    Category.assoc, cancel_epi]
  constructor
  · intro h
    exact ⟨y ≫ (reindexId S).hom.app A, by rw [h, Category.assoc], by simp⟩
  · rintro ⟨a, rfl, rfl⟩
    simp

/-- The lifting comparison along a composite. -/
theorem partialIso_comp (u : T ⟶ S) (v : R ⟶ T) (A : Over S) :
    (reindexComp u v).inv.app (omegaLift (rho ρ S) A).obj ≫ (partialIso (v ≫ u) A).hom =
      (Over.pullback v).map (partialIso u A).hom ≫ (partialIso v ((reindex u).obj A)).hom ≫
        (liftingFunctor isDominance_top (omegaLift (rho ρ R))).map
          ((reindexComp u v).inv.app A) := by
  apply (omegaLift (rho ρ R) ((reindex (v ≫ u)).obj A)).hom_ext
  intro W x y
  rw [← Category.assoc, partialIso_eq_iff, ← Category.assoc, ← Category.assoc, map_value]
  constructor
  · intro h
    refine ⟨y ≫ (reindexComp u v).hom.app A, ?_, by simp⟩
    rw [partialIso_eq_iff, toS_comp_map, partialIso_eq_iff, toS_toS, toS_toS, Category.assoc,
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id, h]
  · rintro ⟨b, h, rfl⟩
    rw [partialIso_eq_iff, toS_comp_map, partialIso_eq_iff, toS_toS, toS_toS, Category.assoc,
      cancel_epi] at h
    exact h

end Coherence

/-! ## The completions as indexed functors -/

section Completions

open EffectiveTopos.Partiality Partial PartialMapClassifier

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)

/-- The free dcpo `Idl_S : Ωcat(E/S) → Dcpo(E/S)` over each slice. -/
def idlApp (S : C) : (omegaIndexed ρ).Fib S ⥤ (dcpoIndexed ρ).Fib S :=
  (Ideal.completionMonad (ρ := rho ρ S)).free

/-- The comparison `u* Idl_S(P) ≅ Idl_T(u* P)`, natural in `P`. -/
def idlCmp {S T : C} (u : T ⟶ S) :
    idlApp ρ S ⋙ (dcpoIndexed ρ).map u ≅ (omegaIndexed ρ).map u ⋙ idlApp ρ T :=
  NatIso.ofComponents (fun P => freeIso u P) (fun f => freeIso_natural f)

theorem idl_cmpId : IndexedFunctor.CmpIdLaw (idlApp ρ) (@idlCmp _ _ _ _ _ _ ρ) := by
  intro S P
  exact Monad.Algebra.Hom.ext (idealIso_id_omega P)

theorem idl_cmpComp : IndexedFunctor.CmpCompLaw (idlApp ρ) (@idlCmp _ _ _ _ _ _ ρ) := by
  intro S T R u v P
  exact Monad.Algebra.Hom.ext (idealIso_comp_omega u v P)

/-- **Proposition 33.3, the ideal completion**: `Idl` is an indexed functor
`Ωcat → Dcpo` over `E`. -/
def idealIndexed : IndexedFunctor (omegaIndexed ρ) (dcpoIndexed ρ) :=
  IndexedFunctor.ofComparison (idlApp ρ) (@idlCmp _ _ _ _ _ _ ρ)
    (@idl_cmpId _ _ _ _ _ _ ρ) (@idl_cmpComp _ _ _ _ _ _ ρ)

/-- The Σ-admissible ideals `JΣ,S : Ωcat(E/S) → Ωcat(E/S)` over each slice. -/
def admApp (S : C) : (omegaIndexed ρ).Fib S ⥤ (omegaIndexed ρ).Fib S :=
  (Admitted.submonad (rho ρ S) (sigma σ S)).functor

/-- The comparison `u* JΣ,S(P) ≅ JΣ,T(u* P)`, natural in `P`. -/
def admCmp {S T : C} (u : T ⟶ S) :
    admApp ρ σ S ⋙ (omegaIndexed ρ).map u ≅ (omegaIndexed ρ).map u ⋙ admApp ρ σ T :=
  NatIso.ofComponents (fun P => admittedOmegaIso σ u P) (fun f => admittedOmegaIso_natural f)

theorem adm_cmpId : IndexedFunctor.CmpIdLaw (admApp ρ σ) (@admCmp _ _ _ _ _ _ ρ σ) := by
  intro S P
  exact admittedOmegaIso_id P

theorem adm_cmpComp : IndexedFunctor.CmpCompLaw (admApp ρ σ) (@admCmp _ _ _ _ _ _ ρ σ) := by
  intro S T R u v P
  exact admittedOmegaIso_comp u v P

/-- **Proposition 33.3, the Σ-completion**: `JΣ` is an indexed endofunctor of `Ωcat` over
`E`. -/
def admittedIndexed : IndexedFunctor (omegaIndexed ρ) (omegaIndexed ρ) :=
  IndexedFunctor.ofComparison (admApp ρ σ) (@admCmp _ _ _ _ _ _ ρ σ)
    (@adm_cmpId _ _ _ _ _ _ ρ σ) (@adm_cmpComp _ _ _ _ _ _ ρ σ)

end Completions

end EffectiveDomainTheory.Slice
