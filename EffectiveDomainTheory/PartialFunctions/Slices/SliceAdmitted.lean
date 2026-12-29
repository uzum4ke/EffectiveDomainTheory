import EffectiveDomainTheory.PartialFunctions.Slices.SliceLift
import EffectiveDomainTheory.DomainTheory.AdmittedIdeals

/-!
# Σ-admissible ideals under reindexing (§33.2, Proposition 33.3)

A semidecidable upper predicate of `u* P` at a stage `W` over `T` is a semidecidable upper predicate
of `P` at `Σ_u W`: both are `Σ`-valued families, monotone in the point, and the two kinds of
family correspond through the comparison `u*(X) × W ≅ X × Σ_u W` of underlying objects.
The pairing `χ_I(v) = ∃p [I(p) ∧ v(p)]` is preserved, so an ideal of `u* P` is Σ-admissible
exactly when, read over `S`, it is Σ-admissible. This gives

  `u* JΣ,S(P) ≅ JΣ,T(u* P)`,

an isomorphism of Ω-categories, natural in `P` and compatible with the units and
multiplications of the two monads. The comparison `u* Idl_S ≅ Idl_T u*` is likewise
compatible with flattening.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

/-! ## Truth-valued families -/

section Families

variable (u) in
/-- A truth-valued family over `S` on `X × Σ_u B`, as one over `T` on `u* X × B`. -/
def truthT {X : Over S} {B : Over T} (F : X ⊗ (push u).obj B ⟶ omega Ω S) :
    (reindex u).obj X ⊗ B ⟶ omega Ω T :=
  (toOmegaEquiv _).symm (famLeft u X B ≫ toOmegaEquiv _ F)

variable (u) in
/-- A truth-valued family over `T` on `u* X × B`, as one over `S` on `X × Σ_u B`. -/
def truthU {X : Over S} {B : Over T} (G : (reindex u).obj X ⊗ B ⟶ omega Ω T) :
    X ⊗ (push u).obj B ⟶ omega Ω S :=
  (toOmegaEquiv _).symm (famInv u X B ≫ toOmegaEquiv _ G)

theorem truthS_lift_truthT {X : Over S} {B V : Over T} (F : X ⊗ (push u).obj B ⟶ omega Ω S)
    (p : V ⟶ (reindex u).obj X) (k : V ⟶ B) :
    truthS u (lift p k ≫ truthT u F) = lift (toS p) ((push u).map k) ≫ F := by
  apply (toOmegaEquiv _).injective
  rw [toOmegaEquiv_truthS, toOmegaEquiv_comp, toOmegaEquiv_comp, truthT, Equiv.apply_symm_apply,
    ← Category.assoc, lift_left_famLeft]

theorem lift_truthU {X : Over S} {B V : Over T} (G : (reindex u).obj X ⊗ B ⟶ omega Ω T)
    (p : V ⟶ (reindex u).obj X) (k : V ⟶ B) :
    lift (toS p) ((push u).map k) ≫ truthU u G = truthS u (lift p k ≫ G) := by
  apply (toOmegaEquiv _).injective
  rw [toOmegaEquiv_truthS, toOmegaEquiv_comp, toOmegaEquiv_comp, truthU, Equiv.apply_symm_apply,
    ← lift_left_famLeft, Category.assoc, famLeft_famInv_assoc]

theorem factors_sigma_truthT {X : Over S} {B : Over T} {F : X ⊗ (push u).obj B ⟶ omega Ω S}
    (h : (sigma σ S).Factors F) : (sigma σ T).Factors (truthT u F) := by
  rw [factors_sigma] at h ⊢
  change σ.Factors (toOmegaEquiv _ (truthT u F))
  rw [truthT, Equiv.apply_symm_apply]
  exact holds_precomp h _

theorem factors_sigma_truthU {X : Over S} {B : Over T}
    {G : (reindex u).obj X ⊗ B ⟶ omega Ω T}
    (h : (sigma σ T).Factors G) : (sigma σ S).Factors (truthU u G) := by
  rw [factors_sigma] at h ⊢
  change σ.Factors (toOmegaEquiv _ (truthU u G))
  rw [truthU, Equiv.apply_symm_apply]
  exact holds_precomp h _

end Families

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

omit [MonoidalClosed (Over T)] in
/-- Truth values over `S` at `Σ_u W` are determined at the stages `Σ_u V`. -/
theorem truth_ext_push {W : Over T} {a b : (push u).obj W ⟶ omega Ω S}
    (h : ∀ ⦃V : Over T⦄ (k : V ⟶ W), Truth.Holds (rho ρ S) ((push u).map k ≫ a) ↔
      Truth.Holds (rho ρ S) ((push u).map k ≫ b)) : a = b :=
  Truth.ext (ρ := rho ρ S) ((forall_push (Φ := fun _ e =>
    Truth.Holds (rho ρ S) (e ≫ a) ↔ Truth.Holds (rho ρ S) (e ≫ b))).mpr h)

/-! ## Semidecidable upper predicates -/

section Semidecidable

variable {P : OmegaCat (rho ρ S)}

omit [MonoidalClosed (Over T)] in
theorem truthS_lift_truthT_value {W V : Over T}
    (v : (push u).obj W ⟶ (SemidecidableUpper.obj (sigma σ S) P).carrier)
    (p : V ⟶ (reindex u).obj P.carrier) (k : V ⟶ W) :
    truthS u (lift p k ≫ truthT u (SemidecidableUpper.value (sigma σ S) (snd _ _ ≫ v) (fst _ _))) =
      SemidecidableUpper.value (sigma σ S) ((push u).map k ≫ v) (toS p) := by
  rw [truthS_lift_truthT, SemidecidableUpper.comp_value, lift_snd_assoc, lift_fst]

variable (u) in
/-- A semidecidable upper predicate of `P` at `Σ_u W`, as one of `u* P` at `W`. -/
def posT {W : Over T} (v : (push u).obj W ⟶ (SemidecidableUpper.obj (sigma σ S) P).carrier) :
    W ⟶ (SemidecidableUpper.obj (sigma σ T) (omegaObj u P)).carrier :=
  SemidecidableUpper.encode (sigma σ T) (omegaObj u P)
    ((sigma σ T).factorThru
      (truthT u (SemidecidableUpper.value (sigma σ S) (snd _ _ ≫ v) (fst _ _)))
      (factors_sigma_truthT (Subobject.factors_comp_arrow _)))
    (by
      intro V e p q hpq
      rw [Subobject.factorThru_arrow, Truth.relates_iff]
      intro V' d hp
      rw [← Category.assoc, comp_lift, ← holds_truthS (u := u),
        truthS_lift_truthT_value] at hp ⊢
      exact SemidecidableUpper.upper (sigma σ S) _ ((relates_omegaObj P _ _).mp
        ((omegaObj u P).reindex d hpq)) hp)

theorem value_posT {W V : Over T}
    (v : (push u).obj W ⟶ (SemidecidableUpper.obj (sigma σ S) P).carrier)
    (k : V ⟶ W) (p : V ⟶ (reindex u).obj P.carrier) :
    truthS u (SemidecidableUpper.value (sigma σ T) (k ≫ posT u v) p) =
      SemidecidableUpper.value (sigma σ S) ((push u).map k ≫ v) (toS p) := by
  rw [posT, SemidecidableUpper.value_encode, Subobject.factorThru_arrow, truthS_lift_truthT_value]

omit [MonoidalClosed (Over S)] in
theorem lift_truthU_value {W V : Over T}
    (v : W ⟶ (SemidecidableUpper.obj (sigma σ T) (omegaObj u P)).carrier)
    (p : V ⟶ (reindex u).obj P.carrier) (k : V ⟶ W) :
    lift (toS p) ((push u).map k) ≫
        truthU u (SemidecidableUpper.value (sigma σ T) (snd _ _ ≫ v) (fst _ _)) =
      truthS u (SemidecidableUpper.value (sigma σ T) (k ≫ v) p) := by
  rw [lift_truthU, SemidecidableUpper.comp_value, lift_snd_assoc]
  erw [lift_fst]

variable (u) in
/-- A semidecidable upper predicate of `u* P` at `W`, as one of `P` at `Σ_u W`. -/
def posS {W : Over T} (v : W ⟶ (SemidecidableUpper.obj (sigma σ T) (omegaObj u P)).carrier) :
    (push u).obj W ⟶ (SemidecidableUpper.obj (sigma σ S) P).carrier :=
  SemidecidableUpper.encode (sigma σ S) P
    ((sigma σ S).factorThru
      (truthU u (SemidecidableUpper.value (sigma σ T) (snd _ _ ≫ v) (fst _ _)))
      (factors_sigma_truthU (Subobject.factors_comp_arrow _)))
    (by
      have key := (forall_push (Φ := fun _ e => ∀ p q : _ ⟶ P.carrier, P.relates p q →
          Truth.Holds (rho ρ S) (lift p e ≫
            truthU u (SemidecidableUpper.value (sigma σ T) (snd _ _ ≫ v) (fst _ _))) →
          Truth.Holds (rho ρ S) (lift q e ≫
            truthU u (SemidecidableUpper.value (sigma σ T) (snd _ _ ≫ v) (fst _ _))))).mpr
        (fun V k p q hpq hp => by
          obtain ⟨p, rfl⟩ : ∃ p', toS p' = p := ⟨ofS p, toS_ofS p⟩
          obtain ⟨q, rfl⟩ : ∃ q', toS q' = q := ⟨ofS q, toS_ofS q⟩
          rw [lift_truthU_value, holds_truthS] at hp ⊢
          exact SemidecidableUpper.upper (sigma σ T) _ ((relates_omegaObj P _ _).mpr hpq) hp)
      intro Z e p q hpq
      rw [Subobject.factorThru_arrow, Truth.relates_iff]
      intro Z' d hp
      rw [← Category.assoc, comp_lift] at hp ⊢
      exact key _ _ _ (P.reindex d hpq) hp)

theorem value_posS {W V : Over T}
    (v : W ⟶ (SemidecidableUpper.obj (sigma σ T) (omegaObj u P)).carrier)
    (k : V ⟶ W) (p : V ⟶ (reindex u).obj P.carrier) :
    SemidecidableUpper.value (sigma σ S) ((push u).map k ≫ posS u v) (toS p) =
      truthS u (SemidecidableUpper.value (sigma σ T) (k ≫ v) p) := by
  rw [posS, SemidecidableUpper.value_encode, Subobject.factorThru_arrow, lift_truthU_value]

end Semidecidable

/-! ## The pairing and the admitted locus -/

section Admitted

variable {P : OmegaCat (rho ρ S)}

@[reassoc (attr := simp)] theorem idealIso_hom_inv_arrow :
    (idealIso u P).hom.arrow ≫ (idealIso u P).inv.arrow = 𝟙 _ :=
  congrArg OmegaFunctor.arrow (idealIso u P).hom_inv_id

@[reassoc (attr := simp)] theorem idealIso_inv_hom_arrow :
    (idealIso u P).inv.arrow ≫ (idealIso u P).hom.arrow = 𝟙 _ :=
  congrArg OmegaFunctor.arrow (idealIso u P).inv_hom_id

variable (u) in
/-- An ideal of `u* P` at `W`, as an ideal of `P` at `Σ_u W`. -/
def idlS {W : Over T} (I : W ⟶ (Ideal.obj (omegaObj u P)).carrier) :
    (push u).obj W ⟶ (Ideal.obj P).carrier :=
  toS (I ≫ (idealIso u P).inv.arrow)

theorem idlS_comp {V W : Over T} (k : V ⟶ W) (I : W ⟶ (Ideal.obj (omegaObj u P)).carrier) :
    (push u).map k ≫ idlS u I = idlS u (k ≫ I) := by
  rw [idlS, idlS, ← toS_comp, Category.assoc]

/-- **The pairing `χ_I(v)` is preserved by reindexing.** -/
theorem truthS_pairing {W : Over T}
    (vT : W ⟶ (SemidecidableUpper.obj (sigma σ T) (omegaObj u P)).carrier)
    (vS : (push u).obj W ⟶ (SemidecidableUpper.obj (sigma σ S) P).carrier)
    (hv : ∀ ⦃V : Over T⦄ (k : V ⟶ W) (p : V ⟶ (reindex u).obj P.carrier),
      truthS u (SemidecidableUpper.value (sigma σ T) (k ≫ vT) p) =
        SemidecidableUpper.value (sigma σ S) ((push u).map k ≫ vS) (toS p))
    (I : W ⟶ (Ideal.obj (omegaObj u P)).carrier) :
    truthS u (lift vT I ≫ SemidecidableUpper.pairing (sigma σ T) (omegaObj u P)) =
      lift vS (idlS u I) ≫ SemidecidableUpper.pairing (sigma σ S) P := by
  apply truth_ext_push (ρ := ρ)
  intro V k
  rw [truthS_comp, holds_truthS, SemidecidableUpper.comp_lift_pairing,
    SemidecidableUpper.comp_lift_pairing,
    SemidecidableUpper.holds_pairing, SemidecidableUpper.holds_pairing, idlS_comp]
  apply locally_push_iff
  intro V' e
  rw [exists_elt]
  refine exists_congr fun p => and_congr ?_ ?_
  · rw [idlS_comp, idlS, mem_idealIso_inv]
  · have h := hv (e ≫ k) p
    rw [Category.assoc] at h
    rw [← holds_truthS (u := u), h, CategoryTheory.Functor.map_comp, Category.assoc]

/-- **An ideal of `u* P` is Σ-admissible iff it is so over `S`.** -/
theorem factors_locus_iff {W : Over T} (I : W ⟶ (Ideal.obj (omegaObj u P)).carrier) :
    (Admitted.locus (sigma σ T) (omegaObj u P)).Factors I ↔
      (Admitted.locus (sigma σ S) P).Factors (idlS u I) := by
  rw [Admitted.factors_iff, Admitted.factors_iff]
  constructor
  · intro h
    refine (forall_push (Φ := fun _ e => ∀ v : _ ⟶ (SemidecidableUpper.obj (sigma σ S) P).carrier,
      (sigma σ S).Factors (lift v (e ≫ idlS u I) ≫ SemidecidableUpper.pairing (sigma σ S) P))).mpr
        ?_
    intro W' k v
    have hp := truthS_pairing (posT u v) v (fun _ k' p => value_posT v k' p) (k ≫ I)
    rw [idlS_comp, ← hp, factors_sigma_truthS]
    exact h k (posT u v)
  · intro h W' e v
    have hp := truthS_pairing v (posS u v) (fun _ k' p => (value_posS v k' p).symm) (e ≫ I)
    rw [← factors_sigma_truthS (u := u), hp, ← idlS_comp]
    exact h ((push u).map e) (posS u v)

theorem locus_eq_mk (P : OmegaCat (rho ρ S)) :
    Admitted.locus (sigma σ T) (omegaObj u P) =
      Subobject.mk ((reindex u).map (Admitted.locus (sigma σ S) P).arrow ≫
        (idealIso u P).hom.arrow) :=
  eq_of_holds fun _ I => by
    rw [factors_locus_iff, idlS, ← factors_pb, pb_eq_mk, mk_factors_iff', mk_factors_iff']
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [← Category.assoc, hy, Category.assoc, idealIso_inv_hom_arrow,
        Category.comp_id]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [← hy, Category.assoc, Category.assoc, idealIso_hom_inv_arrow]
      exact congrArg (y ≫ ·) (Category.comp_id _).symm

variable (σ u) in
/-- `u*` of the object of Σ-admissible ideals is the object of Σ-admissible ideals. -/
def admittedIso (P : OmegaCat (rho ρ S)) :
    (reindex u).obj (Admitted.locus (sigma σ S) P : Over S) ≅
      (Admitted.locus (sigma σ T) (omegaObj u P) : Over T) :=
  (Subobject.isoOfEqMk _ _ (locus_eq_mk P)).symm

@[reassoc (attr := simp)] theorem admittedIso_hom_arrow (P : OmegaCat (rho ρ S)) :
    (admittedIso σ u P).hom ≫ (Admitted.locus (sigma σ T) (omegaObj u P)).arrow =
      (reindex u).map (Admitted.locus (sigma σ S) P).arrow ≫ (idealIso u P).hom.arrow :=
  Subobject.ofMkLE_arrow ..

end Admitted

/-! ## The comparison of `JΣ` -/

section Monad

omit [MonoidalClosed (Over T)] in
/-- The order of an Ω-category is preserved and reflected by an isomorphism. -/
theorem relates_iso_iff {P Q : OmegaCat (rho ρ T)} (e : P ≅ Q) {W : Over T}
    (x y : W ⟶ P.carrier) : Q.relates (x ≫ e.hom.arrow) (y ≫ e.hom.arrow) ↔ P.relates x y :=
  ⟨fun h => by
    have h' := e.inv.map_rel h
    rwa [Category.assoc, Category.assoc, ← OmegaFunctor.arrow_comp, Iso.hom_inv_id,
      OmegaFunctor.arrow_id, Category.comp_id, Category.comp_id] at h',
   fun h => e.hom.map_rel h⟩

/-- The flattening of ideals of ideals commutes with reindexing. -/
theorem idealIso_flatten (P : OmegaCat (rho ρ S)) :
    omegaMap u (Ideal.flatten P) ≫ (idealIso u P).hom =
      (idealIso u (Ideal.obj P)).hom ≫ Ideal.completionFunctor.map (idealIso u P).hom ≫
        Ideal.flatten (omegaObj u P) := by
  have h := (freeIso u P).hom.h
  change Ideal.completionFunctor.map (idealIso u P).hom ≫ Ideal.flatten (omegaObj u P) =
    ((idealIso u (Ideal.obj P)).inv ≫ omegaMap u (Ideal.flatten P)) ≫ (idealIso u P).hom at h
  rw [Category.assoc, Iso.eq_inv_comp] at h
  exact h.symm

omit [MonoidalClosed (Over S)] [MonoidalClosed (Over T)] in
theorem omegaMap_comp_assoc {P Q R : OmegaCat (rho ρ S)} (f : P ⟶ Q) (g : Q ⟶ R)
    {Z : OmegaCat (rho ρ T)} (h : omegaObj u R ⟶ Z) :
    omegaMap u (f ≫ g) ≫ h = omegaMap u f ≫ omegaMap u g ≫ h := by
  rw [omegaMap_comp, Category.assoc]

theorem admitted_relates_iff (P : OmegaCat (rho ρ S)) {W : Over T}
    (x y : W ⟶ (reindex u).obj (Admitted.locus (sigma σ S) P : Over S)) :
    ((Ideal.obj (omegaObj u P)).induced (Admitted.locus (sigma σ T) (omegaObj u P)).arrow).relates
        (x ≫ (admittedIso σ u P).hom) (y ≫ (admittedIso σ u P).hom) ↔
      ((Ideal.obj P).induced (Admitted.locus (sigma σ S) P).arrow).relates (toS x) (toS y) := by
  refine (OmegaCat.induced_relates _ _ _ _).trans
    (Iff.trans ?_ (OmegaCat.induced_relates _ _ _ _).symm)
  rw [Category.assoc, Category.assoc, admittedIso_hom_arrow, ← Category.assoc, ← Category.assoc,
    ← toS_comp_map, ← toS_comp_map]
  exact (relates_iso_iff (idealIso u P) _ _).trans (relates_omegaObj _ _ _)

variable (σ u) in
/-- **Proposition 33.3 for the Σ-completion**: `u* JΣ,S(P) ≅ JΣ,T(u* P)`. -/
def admittedOmegaIso (P : OmegaCat (rho ρ S)) :
    omegaObj u ((Admitted.submonad (rho ρ S) (sigma σ S)).obj P) ≅
      (Admitted.submonad (rho ρ T) (sigma σ T)).obj (omegaObj u P) :=
  omegaIso (admittedIso σ u P) fun _ x y =>
    (admitted_relates_iff P x y).trans
      (relates_omegaObj ((Admitted.submonad (rho ρ S) (sigma σ S)).obj P) x y).symm

/-- The comparison lies over `u* Idl_S ≅ Idl_T u*`. -/
@[reassoc] theorem admittedOmegaIso_incl (P : OmegaCat (rho ρ S)) :
    (admittedOmegaIso σ u P).hom ≫
        (Admitted.submonad (rho ρ T) (sigma σ T)).incl (omegaObj u P) =
      omegaMap u ((Admitted.submonad (rho ρ S) (sigma σ S)).incl P) ≫ (idealIso u P).hom :=
  OmegaFunctor.ext (admittedIso_hom_arrow P)

/-- Naturality of the comparison. -/
@[reassoc] theorem admittedOmegaIso_natural {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) :
    omegaMap u ((Admitted.submonad (rho ρ S) (sigma σ S)).map f) ≫
        (admittedOmegaIso σ u Q).hom =
      (admittedOmegaIso σ u P).hom ≫
        (Admitted.submonad (rho ρ T) (sigma σ T)).map (omegaMap u f) := by
  apply (Admitted.submonad (rho ρ T) (sigma σ T)).hom_ext
  rw [Category.assoc, admittedOmegaIso_incl, ← omegaMap_comp_assoc, IdealSubmonad.map_incl,
    omegaMap_comp_assoc, idealIso_natural, Category.assoc, IdealSubmonad.map_incl,
    admittedOmegaIso_incl_assoc]

/-- The comparison commutes with the units. -/
theorem admittedOmegaIso_unit (P : OmegaCat (rho ρ S)) :
    omegaMap u ((Admitted.submonad (rho ρ S) (sigma σ S)).unit P) ≫
        (admittedOmegaIso σ u P).hom =
      (Admitted.submonad (rho ρ T) (sigma σ T)).unit (omegaObj u P) := by
  apply (Admitted.submonad (rho ρ T) (sigma σ T)).hom_ext
  rw [Category.assoc, admittedOmegaIso_incl, ← omegaMap_comp_assoc, IdealSubmonad.unit_incl,
    IdealSubmonad.unit_incl, yoneda_idealIso]

/-- The comparison commutes with the multiplications. -/
theorem admittedOmegaIso_mult (P : OmegaCat (rho ρ S)) :
    omegaMap u ((Admitted.submonad (rho ρ S) (sigma σ S)).mult P) ≫
        (admittedOmegaIso σ u P).hom =
      (admittedOmegaIso σ u ((Admitted.submonad (rho ρ S) (sigma σ S)).obj P)).hom ≫
        (Admitted.submonad (rho ρ T) (sigma σ T)).map (admittedOmegaIso σ u P).hom ≫
          (Admitted.submonad (rho ρ T) (sigma σ T)).mult (omegaObj u P) := by
  apply (Admitted.submonad (rho ρ T) (sigma σ T)).hom_ext
  rw [Category.assoc, admittedOmegaIso_incl, ← omegaMap_comp_assoc, IdealSubmonad.mult_incl,
    omegaMap_comp, omegaMap_comp, Category.assoc, Category.assoc, idealIso_flatten,
    idealIso_natural_assoc, Category.assoc, Category.assoc, IdealSubmonad.mult_incl,
    IdealSubmonad.map_incl_assoc, admittedOmegaIso_incl_assoc,
    ← CategoryTheory.Functor.map_comp_assoc Ideal.completionFunctor, ← admittedOmegaIso_incl,
    CategoryTheory.Functor.map_comp_assoc]

end Monad

end EffectiveDomainTheory.Slice
