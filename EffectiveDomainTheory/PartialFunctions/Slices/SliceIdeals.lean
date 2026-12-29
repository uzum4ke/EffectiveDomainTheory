import EffectiveDomainTheory.PartialFunctions.Slices.SliceOmega
import EffectiveDomainTheory.OrderTheory.Dcpo
import EffectiveDomainTheory.OrderTheory.UpperPredicates

/-!
# Ideals, upper sets and dcpos under reindexing (§33.2, Proposition 33.3)

The ideals of an internal Ω-category are cut out of its power object by the bounded formula
"lower, inhabited and directed", and the upper sets by "upper". A family over `S`
parametrized by `Σ_u B` satisfies such a formula exactly when its reindexing over `T` does:
each quantifier over stages over `S` above `Σ_u B` is a quantifier over stages over `T`
above `B`, each local witness over `S` is a local witness over `T`, and generalized
elements correspond. By `restrictIso` this gives the comparison isomorphisms

  `u* Idl_S(P) ≅ Idl_T(u* P)`,   `u* Up_S(P) ≅ Up_T(u* P)`,

which preserve membership, the principal ideals, and the lower images along Ω-functors.

Since the ideal suprema of an internal dcpo are the left adjoint of its principal ideals,
`u*` carries internal dcpos over `S` to internal dcpos over `T` and Scott-continuous maps
to Scott-continuous maps. The free dcpo `Idl_S(P)` is carried to the free dcpo
`Idl_T(u* P)`: every isomorphism of underlying Ω-categories between dcpos preserves suprema.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

namespace Ideal

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {P Q : OmegaCat ρ}

omit [MonoidalClosed C] in
/-- An isomorphism of internal Ω-categories is an adjunction. -/
theorem isAdjoint_iso (e : P ≅ Q) : OmegaFunctor.IsAdjoint e.hom e.inv := by
  have h₁ : e.hom.arrow ≫ e.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow e.hom_inv_id
  have h₂ : e.inv.arrow ≫ e.hom.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow e.inv_hom_id
  rw [OmegaFunctor.isAdjoint_iff]
  intro T x y
  constructor
  · intro h
    simpa only [Category.assoc, h₁, Category.comp_id] using e.inv.map_rel h
  · intro h
    simpa only [Category.assoc, h₂, Category.comp_id] using e.hom.map_rel h

/-- Every isomorphism of underlying Ω-categories between internal dcpos preserves ideal
suprema: suprema are left adjoint to the principal ideals. -/
theorem preservesSup_of_iso {D E : Algebra ρ} (e : D.A ≅ E.A) :
    completionFunctor.map e.hom ≫ E.a = D.a ≫ e.hom := by
  have h := adjoint_comp (adjoint_map (isAdjoint_iso e.symm))
    (adjoint_comp (algebra_sup_adjoint D) (isAdjoint_iso e))
  have hn : e.hom ≫ yoneda E.A = yoneda D.A ≫ completionFunctor.map e.hom :=
    (completionMonad (ρ := ρ)).η.naturality e.hom
  have hy : (e.inv ≫ yoneda D.A) ≫ completionFunctor.map e.hom = yoneda E.A := by
    rw [Category.assoc, ← hn, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  change OmegaFunctor.IsAdjoint (completionFunctor.map e.inv ≫ D.a ≫ e.hom)
    ((e.inv ≫ yoneda D.A) ≫ completionFunctor.map e.hom) at h
  rw [hy] at h
  have h₂ := leftAdjoint_unique (algebra_separated E) h (algebra_sup_adjoint E)
  rw [← h₂, ← Category.assoc, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- An isomorphism of underlying Ω-categories is an isomorphism of dcpos. -/
def isoOfIso {D E : Algebra ρ} (e : D.A ≅ E.A) : D ≅ E :=
  Monad.Algebra.isoMk e (preservesSup_of_iso e)

@[simp] theorem isoOfIso_hom_f {D E : Algebra ρ} (e : D.A ≅ E.A) : (isoOfIso e).hom.f = e.hom :=
  rfl

end Ideal

namespace Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {S T : C} {u : T ⟶ S}

/-! ## Transfer of the defining conditions -/

section Conditions

variable {X : Over S} {B : Over T} (F : Subobject (X ⊗ (push u).obj B))

omit [CartesianMonoidalCategory C] in
/-- Lower closure, for relations which correspond along `u`. -/
theorem lower_pbFam_iff
    (RT : ∀ ⦃W : Over T⦄, (W ⟶ (reindex u).obj X) → (W ⟶ (reindex u).obj X) → Prop)
    (RS : ∀ ⦃V : Over S⦄, (V ⟶ X) → (V ⟶ X) → Prop)
    (hR : ∀ ⦃W : Over T⦄ (a b : W ⟶ (reindex u).obj X), RT a b ↔ RS (toS a) (toS b)) :
    (∀ ⦃W : Over T⦄ (j : W ⟶ B) (a b : W ⟶ (reindex u).obj X),
        RT a b → Family.Holds (pbFam u F) b j → Family.Holds (pbFam u F) a j) ↔
      ∀ ⦃V : Over S⦄ (j : V ⟶ (push u).obj B) (a b : V ⟶ X),
        RS a b → Family.Holds F b j → Family.Holds F a j := by
  refine Iff.trans ?_ forall_push.symm
  refine forall_congr' fun W => forall_congr' fun j => ?_
  rw [forall_elt]
  refine forall_congr' fun a => ?_
  rw [forall_elt]
  refine forall_congr' fun b => ?_
  rw [hR, holds_pbFam', holds_pbFam']

omit [CartesianMonoidalCategory C] in
/-- Local inhabitation. -/
theorem inhabited_pbFam_iff :
    (∀ ⦃W : Over T⦄ (j : W ⟶ B), Locally W (fun V e =>
        ∃ a : V ⟶ (reindex u).obj X, Family.Holds (pbFam u F) a (e ≫ j))) ↔
      ∀ ⦃V : Over S⦄ (j : V ⟶ (push u).obj B), Locally V (fun V' e =>
        ∃ a : V' ⟶ X, Family.Holds F a (e ≫ j)) := by
  refine Iff.trans ?_ forall_push.symm
  refine forall_congr' fun W => forall_congr' fun j => ?_
  apply locally_push_iff
  intro V e
  rw [exists_elt]
  simp only [holds_pbFam', CategoryTheory.Functor.map_comp]

omit [CartesianMonoidalCategory C] in
/-- Local directedness, for relations which correspond along `u`. -/
theorem directed_pbFam_iff
    (RT : ∀ ⦃W : Over T⦄, (W ⟶ (reindex u).obj X) → (W ⟶ (reindex u).obj X) → Prop)
    (RS : ∀ ⦃V : Over S⦄, (V ⟶ X) → (V ⟶ X) → Prop)
    (hR : ∀ ⦃W : Over T⦄ (a b : W ⟶ (reindex u).obj X), RT a b ↔ RS (toS a) (toS b)) :
    (∀ ⦃W : Over T⦄ (j : W ⟶ B) (a b : W ⟶ (reindex u).obj X),
        Family.Holds (pbFam u F) a j → Family.Holds (pbFam u F) b j →
        Locally W (fun V e => ∃ z : V ⟶ (reindex u).obj X,
          Family.Holds (pbFam u F) z (e ≫ j) ∧ RT (e ≫ a) z ∧ RT (e ≫ b) z)) ↔
      ∀ ⦃V : Over S⦄ (j : V ⟶ (push u).obj B) (a b : V ⟶ X),
        Family.Holds F a j → Family.Holds F b j →
        Locally V (fun V' e => ∃ z : V' ⟶ X,
          Family.Holds F z (e ≫ j) ∧ RS (e ≫ a) z ∧ RS (e ≫ b) z) := by
  refine Iff.trans ?_ forall_push.symm
  refine forall_congr' fun W => forall_congr' fun j => ?_
  rw [forall_elt]
  refine forall_congr' fun a => ?_
  rw [forall_elt]
  refine forall_congr' fun b => ?_
  rw [holds_pbFam', holds_pbFam']
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply locally_push_iff
  intro V e
  rw [exists_elt]
  simp only [holds_pbFam', CategoryTheory.Functor.map_comp, hR, toS_comp]

end Conditions

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

omit [MonoidalClosed (Over S)] [MonoidalClosed (Over T)] in
/-- A family over `S` is an ideal exactly when its reindexing is. -/
theorem isIdeal_pbFam_iff (P : OmegaCat (rho ρ S)) {B : Over T}
    (F : Subobject (P.carrier ⊗ (push u).obj B)) :
    Ideal.IsIdeal (omegaObj u P) (pbFam u F) ↔ Ideal.IsIdeal P F := by
  have hR : ∀ ⦃W : Over T⦄ (a b : W ⟶ (reindex u).obj P.carrier),
      (omegaObj u P).relates a b ↔ P.relates (toS a) (toS b) := fun _ a b =>
    relates_omegaObj P a b
  have hl := lower_pbFam_iff F (fun _ a b => (omegaObj u P).relates a b)
    (fun _ a b => P.relates a b) hR
  have hi := inhabited_pbFam_iff (u := u) F
  have hd := directed_pbFam_iff F (fun _ a b => (omegaObj u P).relates a b)
    (fun _ a b => P.relates a b) hR
  constructor
  · intro h
    exact ⟨fun j _ _ => hl.mp (fun _ j _ _ => h.lower j) j _ _,
      fun j => hi.mp (fun _ j => h.inhabited j) j,
      fun j _ _ => hd.mp (fun _ j _ _ => h.directed j) j _ _⟩
  · intro h
    exact ⟨fun j _ _ => hl.mpr (fun _ j _ _ => h.lower j) j _ _,
      fun j => hi.mpr (fun _ j => h.inhabited j) j,
      fun j _ _ => hd.mpr (fun _ j _ _ => h.directed j) j _ _⟩

variable (u) in
theorem idealCorr (P : OmegaCat (rho ρ S)) :
    LocusCorr ρ u (Ideal.locus P) (Ideal.locus (omegaObj u P)) := fun _ F => by
  rw [Ideal.classify_iff, Ideal.classify_iff, isIdeal_pbFam_iff]

variable (u) in
theorem upperCorr (P : OmegaCat (rho ρ S)) :
    LocusCorr ρ u (Presheaf.lowerLocus P.opposite)
      (Presheaf.lowerLocus (omegaObj u P).opposite) := fun _ F => by
  rw [Presheaf.lower_classify_iff, Presheaf.lower_classify_iff]
  exact lower_pbFam_iff F _ _ (fun _ a b => by
    rw [OmegaCat.opposite_relates, OmegaCat.opposite_relates, relates_omegaObj])

/-! ## The comparison isomorphisms -/

variable (u) in
/-- **`u* Idl_S(P) ≅ Idl_T(u* P)`.** -/
def idealIso (P : OmegaCat (rho ρ S)) : omegaObj u (Ideal.obj P) ≅ Ideal.obj (omegaObj u P) :=
  restrictIso u (idealCorr u P)

variable (u) in
/-- **`u* Up_S(P) ≅ Up_T(u* P)`.** -/
def upperIso (P : OmegaCat (rho ρ S)) : omegaObj u (Upper.obj P) ≅ Upper.obj (omegaObj u P) :=
  restrictIso u (upperCorr u P)

theorem mem_idealIso (P : OmegaCat (rho ρ S)) {W : Over T}
    (a : W ⟶ (reindex u).obj P.carrier) (I : W ⟶ (reindex u).obj (Ideal.obj P).carrier) :
    Ideal.Mem (omegaObj u P) a (I ≫ (idealIso u P).hom.arrow) ↔ Ideal.Mem P (toS a) (toS I) :=
  holds_locusHom u (idealCorr u P) a I

theorem mem_idealIso_inv (P : OmegaCat (rho ρ S)) {W : Over T}
    (a : W ⟶ (reindex u).obj P.carrier) (J : W ⟶ (Ideal.obj (omegaObj u P)).carrier) :
    Ideal.Mem P (toS a) (toS (J ≫ (idealIso u P).inv.arrow)) ↔
      Ideal.Mem (omegaObj u P) a J :=
  holds_locusInv u (idealCorr u P) a J

theorem mem_upperIso (P : OmegaCat (rho ρ S)) {W : Over T}
    (a : W ⟶ (reindex u).obj P.carrier) (U : W ⟶ (reindex u).obj (Upper.obj P).carrier) :
    Upper.Mem (omegaObj u P) a (U ≫ (upperIso u P).hom.arrow) ↔ Upper.Mem P (toS a) (toS U) :=
  holds_locusHom u (upperCorr u P) a U

theorem mem_upperIso_inv (P : OmegaCat (rho ρ S)) {W : Over T}
    (a : W ⟶ (reindex u).obj P.carrier) (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    Upper.Mem P (toS a) (toS (V ≫ (upperIso u P).inv.arrow)) ↔
      Upper.Mem (omegaObj u P) a V :=
  holds_locusInv u (upperCorr u P) a V

/-- The comparison carries principal ideals to principal ideals. -/
@[reassoc] theorem yoneda_idealIso (P : OmegaCat (rho ρ S)) :
    omegaMap u (Ideal.yoneda P) ≫ (idealIso u P).hom = Ideal.yoneda (omegaObj u P) := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro W e a
  simp only [OmegaFunctor.arrow_comp, omegaMap_arrow, ← Category.assoc]
  rw [mem_idealIso, toS_comp_map, Ideal.mem_yoneda, Ideal.mem_yoneda, relates_omegaObj]

/-- The comparison is natural: it carries lower images to lower images. -/
@[reassoc] theorem idealIso_natural {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    omegaMap u (Ideal.completionFunctor.map f) ≫ (idealIso u Q).hom =
      (idealIso u P).hom ≫ Ideal.completionFunctor.map (omegaMap u f) := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro W e q
  simp only [OmegaFunctor.arrow_comp, omegaMap_arrow, ← Category.assoc]
  rw [mem_idealIso, toS_comp_map, Ideal.mem_lowerImage, Ideal.mem_lowerImage]
  symm
  apply locally_push_iff
  intro V d
  rw [exists_elt]
  refine exists_congr fun p => ?_
  rw [← Category.assoc, mem_idealIso, relates_omegaObj, toS_comp, toS_comp, omegaMap_arrow,
    toS_comp_map]

/-! ## Internal dcpos -/

variable (u) in
/-- `u* D` for an internal dcpo `D` over `S`: its suprema are the reindexed suprema, which
are left adjoint to the principal ideals of `u* D`. -/
def dcpoObj (D : Ideal.Algebra (rho ρ S)) : Ideal.Algebra (rho ρ T) :=
  Ideal.algebraOfSup ((idealIso u D.A).inv ≫ omegaMap u D.a)
    (separated_omegaObj (Ideal.algebra_separated D)) (by
      have h := Ideal.adjoint_comp (Ideal.isAdjoint_iso (idealIso u D.A).symm)
        (isAdjoint_omegaMap (u := u) (Ideal.algebra_sup_adjoint D))
      rw [Iso.symm_hom, Iso.symm_inv, yoneda_idealIso] at h
      exact h)

@[simp] theorem dcpoObj_A (D : Ideal.Algebra (rho ρ S)) : (dcpoObj u D).A = omegaObj u D.A :=
  rfl

theorem dcpoObj_a (D : Ideal.Algebra (rho ρ S)) :
    (dcpoObj u D).a = (idealIso u D.A).inv ≫ omegaMap u D.a := rfl

@[reassoc] theorem lowerImage_idealIso_inv {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    Ideal.completionFunctor.map (omegaMap u f) ≫ (idealIso u Q).inv =
      (idealIso u P).inv ≫ omegaMap u (Ideal.completionFunctor.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, idealIso_natural, Iso.inv_hom_id_assoc]

variable (u) in
/-- `u*` on Scott-continuous maps. -/
def dcpoMap {D E : Ideal.Algebra (rho ρ S)} (f : D ⟶ E) : dcpoObj u D ⟶ dcpoObj u E where
  f := omegaMap u f.f
  h := by
    change Ideal.completionFunctor.map (omegaMap u f.f) ≫ (idealIso u E.A).inv ≫
        omegaMap u E.a = ((idealIso u D.A).inv ≫ omegaMap u D.a) ≫ omegaMap u f.f
    rw [lowerImage_idealIso_inv_assoc, Category.assoc, ← omegaMap_comp, ← omegaMap_comp]
    exact congrArg (fun g => (idealIso u D.A).inv ≫ omegaMap u g) f.h

@[simp] theorem dcpoMap_f {D E : Ideal.Algebra (rho ρ S)} (f : D ⟶ E) :
    (dcpoMap u f).f = omegaMap u f.f := rfl

variable (ρ u) in
/-- **Reindexing of internal dcpos**, `u* : Dcpo(E/S) → Dcpo(E/T)`. -/
def dcpoFunctor : Ideal.Algebra (rho ρ S) ⥤ Ideal.Algebra (rho ρ T) where
  obj := dcpoObj u
  map := dcpoMap u
  map_id D := Monad.Algebra.Hom.ext (omegaMap_id D.A)
  map_comp f g := Monad.Algebra.Hom.ext (omegaMap_comp f.f g.f)

variable (u) in
/-- **`u* Idl_S(P) ≅ Idl_T(u* P)` as dcpos**: the free dcpo on `P` is carried to the free
dcpo on `u* P`. -/
def freeIso (P : OmegaCat (rho ρ S)) :
    dcpoObj u ((Ideal.completionMonad (ρ := rho ρ S)).free.obj P) ≅
      (Ideal.completionMonad (ρ := rho ρ T)).free.obj (omegaObj u P) :=
  Ideal.isoOfIso (idealIso u P)

theorem freeIso_natural {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    dcpoMap u ((Ideal.completionMonad (ρ := rho ρ S)).free.map f) ≫ (freeIso u Q).hom =
      (freeIso u P).hom ≫ (Ideal.completionMonad (ρ := rho ρ T)).free.map (omegaMap u f) :=
  Monad.Algebra.Hom.ext (idealIso_natural f)

end Slice

end EffectiveDomainTheory
