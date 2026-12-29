import EffectiveDomainTheory.PartialFunctions.Slices.SliceAdmitted
import EffectiveDomainTheory.DomainTheory.SubmonadProducts

/-!
# Computational algebras in slices: reindexing and dependent products (§33.2, §34.6)

The submonad `JΣ` is constructed in every slice `E/S`, and `u* JΣ,S(P) ≅ JΣ,T(u* P)` for
`u : T ⟶ S` (`Slice.admittedOmegaIso`). An algebra of the submonad of `E/S` is an internal family
of computational algebras indexed by `S`.

* **Reindexing** (`Slice.algebraFunctor`). `u* : AΣ(E/S) → AΣ(E/T)` has the reindexed suprema.
* **Dependent products** (`Slice.productAlgebra`). Let `K` over `S` be a dependent product `Π_u A`
  of the carrier `A` of an algebra `X` over `T` (`Slice.IsDependentProduct`). An element of
  `K` at `W` is a family of elements of `A` on `u* W`. With the componentwise order
  (`Slice.relates_productOrder`) and the componentwise suprema (`Slice.value_productSup`), `K` is an
  algebra over `S`.
* Evaluation `u* (Π_u X) → X` is a morphism of algebras (`Slice.productEval`), and it is universal:
  a morphism `u* B → X` is a unique morphism `B → Π_u X` (`Slice.productTranspose`,
  `Slice.productTranspose_eval`, `Slice.product_hom_ext`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic IdealSubmonad

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

variable (ρ σ S) in
/-- The submonad `JΣ` of the slice `E/S`. -/
abbrev JSigma [MonoidalClosed (Over S)] : IdealSubmonad (rho ρ S) :=
  Admitted.submonad (rho ρ S) (sigma σ S)

section Reindex

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

/-- The comparison `u* JΣ,S(P) ≅ JΣ,T(u* P)` preserves membership. -/
theorem mem_admittedOmegaIso (P : OmegaCat (rho ρ S)) {W : Over T}
    (p : W ⟶ (reindex u).obj P.carrier)
    (I : W ⟶ (reindex u).obj ((JSigma ρ σ S).obj P).carrier) :
    (JSigma ρ σ T).Mem (omegaObj u P) p (I ≫ (admittedOmegaIso σ u P).hom.arrow) ↔
      (JSigma ρ σ S).Mem P (toS p) (toS I) := by
  have h : (admittedOmegaIso σ u P).hom.arrow ≫ ((JSigma ρ σ T).locus (omegaObj u P)).arrow =
      (reindex u).map ((JSigma ρ σ S).locus P).arrow ≫ (idealIso u P).hom.arrow :=
    admittedIso_hom_arrow P
  unfold IdealSubmonad.Mem
  rw [Category.assoc, h, ← Category.assoc, mem_idealIso, toS_comp_map]

/-- Functoriality of the submonad on a composable pair, with a further arrow. -/
theorem map_map_assoc {P Q R Z : OmegaCat (rho ρ T)} (f : P ⟶ Q) (g : Q ⟶ R)
    (h : (JSigma ρ σ T).obj R ⟶ Z) :
    (JSigma ρ σ T).map f ≫ (JSigma ρ σ T).map g ≫ h = (JSigma ρ σ T).map (f ≫ g) ≫ h := by
  rw [IdealSubmonad.map_comp, Category.assoc]

variable (u) in
/-- `u* X` for a computational algebra `X` over `S`: its suprema are the reindexed suprema. -/
def algebraObj (X : (JSigma ρ σ S).Algebra) : (JSigma ρ σ T).Algebra :=
  (JSigma ρ σ T).algebraOfSup ((admittedOmegaIso σ u X.A).inv ≫ omegaMap u X.a)
    (separated_omegaObj ((JSigma ρ σ S).algebra_separated X)) (by
      have h := Ideal.adjoint_comp (Ideal.isAdjoint_iso (admittedOmegaIso σ u X.A).symm)
        (isAdjoint_omegaMap (u := u) ((JSigma ρ σ S).algebra_sup_adjoint X))
      rw [Iso.symm_hom, Iso.symm_inv, admittedOmegaIso_unit] at h
      exact h)

@[simp] theorem algebraObj_A (X : (JSigma ρ σ S).Algebra) :
    (algebraObj u X).A = omegaObj u X.A := rfl

theorem algebraObj_a (X : (JSigma ρ σ S).Algebra) :
    (algebraObj u X).a = (admittedOmegaIso σ u X.A).inv ≫ omegaMap u X.a := rfl

@[reassoc] theorem admittedOmegaIso_sup (X : (JSigma ρ σ S).Algebra) :
    (admittedOmegaIso σ u X.A).hom ≫ (algebraObj u X).a = omegaMap u X.a := by
  rw [algebraObj_a, Iso.hom_inv_id_assoc]

variable (u) in
/-- `u*` on morphisms of computational algebras. -/
def algebraMap {X Y : (JSigma ρ σ S).Algebra} (f : X ⟶ Y) : algebraObj u X ⟶ algebraObj u Y where
  f := omegaMap u f.f
  h := by
    change (JSigma ρ σ T).map (omegaMap u f.f) ≫ (algebraObj u Y).a =
      (algebraObj u X).a ≫ omegaMap u f.f
    rw [← cancel_epi (admittedOmegaIso σ u X.A).hom, ← admittedOmegaIso_natural_assoc,
      admittedOmegaIso_sup, admittedOmegaIso_sup_assoc, ← omegaMap_comp, ← omegaMap_comp]
    exact congrArg (omegaMap u) f.h

@[simp] theorem algebraMap_f {X Y : (JSigma ρ σ S).Algebra} (f : X ⟶ Y) :
    (algebraMap u f).f = omegaMap u f.f := rfl

variable (ρ σ u) in
/-- **Reindexing of computational algebras**, `u* : AΣ(E/S) → AΣ(E/T)`. -/
def algebraFunctor : (JSigma ρ σ S).Algebra ⥤ (JSigma ρ σ T).Algebra where
  obj := algebraObj u
  map := algebraMap u
  map_id X := Monad.Algebra.Hom.ext (omegaMap_id X.A)
  map_comp f g := Monad.Algebra.Hom.ext (omegaMap_comp f.f g.f)

end Reindex

/-! ## Dependent products of objects -/

section Objects

omit [CartesianMonoidalCategory C]

theorem ofS_comp_map {V : Over T} {X Y : Over S} (x : (push u).obj V ⟶ X) (f : X ⟶ Y) :
    ofS x ≫ (reindex u).map f = ofS (x ≫ f) :=
  toS_injective (by rw [toS_comp_map, toS_ofS, toS_ofS])

/-- `K` with `ε : u* K → A` is a dependent product `Π_u A`: elements of `K` at `W` are the families
of elements of `A` on `u* W`. -/
structure IsDependentProduct {K : Over S} {A : Over T} (ε : (reindex u).obj K ⟶ A) : Prop where
  ex : ∀ ⦃W : Over S⦄ (h : (reindex u).obj W ⟶ A), ∃ x : W ⟶ K, (reindex u).map x ≫ ε = h
  uniq : ∀ ⦃W : Over S⦄ {x y : W ⟶ K}, (reindex u).map x ≫ ε = (reindex u).map y ≫ ε → x = y

variable {K : Over S} {A : Over T} (ε : (reindex u).obj K ⟶ A)

/-- The component in `A` of an element of `K` over `S`, at a stage `V` over `T`. -/
def value {V : Over T} (x : (push u).obj V ⟶ K) : V ⟶ A := ofS x ≫ ε

theorem value_comp {V V' : Over T} (d : V' ⟶ V) (x : (push u).obj V ⟶ K) :
    value ε ((push u).map d ≫ x) = d ≫ value ε x := by
  rw [value, ofS_comp, Category.assoc]
  rfl

theorem value_map {V : Over T} {W : Over S} (g : (push u).obj V ⟶ W) (x : W ⟶ K) :
    value ε (g ≫ x) = ofS g ≫ (reindex u).map x ≫ ε := by
  rw [value, ← ofS_comp_map, Category.assoc]

theorem value_toS {V : Over T} (x : V ⟶ (reindex u).obj K) : value ε (toS x) = x ≫ ε := by
  rw [value, ofS_toS]

variable {ε}

/-- Elements of a dependent product are equal when their components are equal. -/
theorem IsDependentProduct.ext (h : IsDependentProduct ε) {W : Over S} {x y : W ⟶ K}
    (hxy : ∀ ⦃V : Over T⦄ (g : (push u).obj V ⟶ W), value ε (g ≫ x) = value ε (g ≫ y)) :
    x = y := by
  apply h.uniq
  have k := hxy (toS (𝟙 ((reindex u).obj W)))
  rwa [value_map, value_map, ofS_toS, Category.id_comp, Category.id_comp] at k

end Objects

/-! ## Universal quantification along `u` -/

section Forall

variable [MonoidalClosed (Over S)]

variable (ρ) in
/-- `∀_u G` for a subobject `G` of `u* Z`. -/
def forallPush {Z : Over S} (G : Subobject ((reindex u).obj Z)) : Subobject Z :=
  forallAlong (rho ρ S) (toS (𝟙 ((reindex u).obj Z)))
    (raise (X := (push u).obj ((reindex u).obj Z)) (lower (X := (reindex u).obj Z) G))

omit [CartesianMonoidalCategory C] in
omit [MonoidalClosed (Over S)] in
theorem toS_eq_map {V : Over T} {Z : Over S} (z : V ⟶ (reindex u).obj Z) :
    (push u).map z ≫ toS (𝟙 ((reindex u).obj Z)) = toS z := by
  rw [← toS_comp, Category.comp_id]

theorem holds_forallPush {Z W : Over S} (G : Subobject ((reindex u).obj Z)) (z : W ⟶ Z) :
    (forallPush ρ G).Factors z ↔
      ∀ ⦃V : Over T⦄ (g : (push u).obj V ⟶ W), G.Factors (ofS (g ≫ z)) := by
  rw [forallPush, holds_forall]
  constructor
  · intro h V g
    have k := h g ((push u).map (ofS (g ≫ z))) (by rw [toS_eq_map, toS_ofS])
    rw [factors_raise] at k
    exact (factors_lower G (ofS (g ≫ z))).mp k
  · intro h V e a ha
    rw [factors_raise]
    refine (factors_lower G (liftMap a)).mpr ?_
    have k := h ((liftIso a).hom ≫ e)
    have e₁ : ((liftIso a).hom ≫ e) ≫ z = toS (liftMap a) := by
      rw [Category.assoc, ← ha, ← Category.assoc, liftIso_hom_comp, toS_eq_map]
    rwa [e₁, ofS_toS] at k

end Forall

/-! ## Dependent products of Ω-categories -/

section Order

variable [MonoidalClosed (Over S)] {K : Over S} {Q : OmegaCat (rho ρ T)}
variable (ε : (reindex u).obj K ⟶ Q.carrier)

/-- The pairs of elements of `u* K` whose components are related. -/
def productMatrix : Subobject ((reindex u).obj (K ⊗ K)) :=
  pull (lift ((reindex u).map (fst K K) ≫ ε) ((reindex u).map (snd K K) ≫ ε)) Q.matrix

theorem holds_productMatrix {W : Over S} (x y : W ⟶ K) :
    (forallPush ρ (productMatrix ε)).Factors (lift x y) ↔
      ∀ ⦃V : Over T⦄ (g : (push u).obj V ⟶ W), Q.relates (value ε (g ≫ x)) (value ε (g ≫ y)) := by
  rw [holds_forallPush]
  refine forall₂_congr fun V g => ?_
  rw [productMatrix, holds_pull, comp_lift, ← Category.assoc, ← Category.assoc, ofS_comp_map,
    ofS_comp_map, Category.assoc, Category.assoc, lift_fst, lift_snd]
  rfl

/-- **The componentwise order** on a dependent product. -/
def productOrder : OmegaCat (rho ρ S) :=
  OmegaCat.ofMatrix (forallPush ρ (productMatrix ε))
    (fun _ x => (holds_productMatrix ε x x).mpr fun _ _ => Q.refl _)
    (fun _ _ _ _ h k => (holds_productMatrix ε _ _).mpr fun _ g =>
      Q.trans ((holds_productMatrix ε _ _).mp h g) ((holds_productMatrix ε _ _).mp k g))

theorem relates_productOrder {W : Over S} (x y : W ⟶ K) : (productOrder ε).relates x y ↔
    ∀ ⦃V : Over T⦄ (g : (push u).obj V ⟶ W), Q.relates (value ε (g ≫ x)) (value ε (g ≫ y)) := by
  have hm : (productOrder ε).matrix = forallPush ρ (productMatrix ε) := by
    unfold productOrder; exact OmegaCat.matrix_ofMatrix ..
  unfold OmegaCat.relates
  rw [hm]
  exact holds_productMatrix ε x y

theorem productOrder_separated (hε : IsDependentProduct ε) (hQ : Q.IsSeparated) :
    (productOrder ε).IsSeparated := fun _ _ _ hxy hyx =>
  hε.ext fun _ g => hQ ((relates_productOrder ε _ _).mp hxy g)
    ((relates_productOrder ε _ _).mp hyx g)

/-- Evaluation is monotone. -/
def evalFunctor : omegaObj u (productOrder ε) ⟶ Q :=
  OmegaFunctor.ofArrow ε fun _ x y h => by
    have k := (relates_productOrder ε _ _).mp ((relates_omegaObj (productOrder ε) x y).mp h) (𝟙 _)
    rwa [Category.id_comp, Category.id_comp, value_toS, value_toS] at k

@[simp] theorem evalFunctor_arrow : (evalFunctor ε).arrow = ε := rfl

end Order

/-! ## Dependent products of computational algebras -/

section Algebra

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]
variable {K : Over S} {X : (JSigma ρ σ T).Algebra} {ε : (reindex u).obj K ⟶ X.A.carrier}
variable (hε : IsDependentProduct ε)

variable (ε) in
/-- The suprema in `X` of the components of a selected ideal of `Π_u X`. -/
def componentSup : omegaObj u ((JSigma ρ σ S).obj (productOrder ε)) ⟶ X.A :=
  (admittedOmegaIso σ u (productOrder ε)).hom ≫ (JSigma ρ σ T).map (evalFunctor ε) ≫ X.a

/-- The least upper bound property of the supremum of the components. -/
theorem componentSup_le {V : Over T}
    (I : V ⟶ (reindex u).obj ((JSigma ρ σ S).obj (productOrder ε)).carrier)
    (z : V ⟶ X.A.carrier) : X.A.relates (I ≫ (componentSup ε).arrow) z ↔
      ∀ ⦃V' : Over T⦄ (d : V' ⟶ V) (p : (push u).obj V' ⟶ K),
        (JSigma ρ σ S).Mem (productOrder ε) p ((push u).map d ≫ toS I) →
          X.A.relates (value ε p) (d ≫ z) := by
  have e : I ≫ (componentSup ε).arrow = (I ≫ (admittedOmegaIso σ u (productOrder ε)).hom.arrow) ≫
      ((JSigma ρ σ T).map (evalFunctor ε)).arrow ≫ X.a.arrow := by
    simp only [componentSup, OmegaFunctor.arrow_comp, Category.assoc]
  rw [e, (JSigma ρ σ T).push_sup_le X (evalFunctor ε)]
  refine forall₂_congr fun V' d => ?_
  constructor
  · intro h p hp
    refine h (ofS p) ?_
    rw [← Category.assoc, mem_admittedOmegaIso, toS_ofS, toS_comp]
    exact hp
  · intro h p hp
    rw [← Category.assoc, mem_admittedOmegaIso, toS_comp] at hp
    have k := h (toS p) hp
    rwa [value_toS] at k

include hε in
theorem exists_productSup : ∃ a : ((JSigma ρ σ S).obj (productOrder ε)).carrier ⟶ K,
    (reindex u).map a ≫ ε = (componentSup ε).arrow := hε.ex _

/-- The supremum of a selected ideal of a dependent product. -/
def productSup : ((JSigma ρ σ S).obj (productOrder ε)).carrier ⟶ K := (exists_productSup hε).choose

theorem productSup_spec : (reindex u).map (productSup hε) ≫ ε = (componentSup ε).arrow :=
  (exists_productSup hε).choose_spec

/-- **Suprema are componentwise.** -/
theorem value_productSup {V : Over T} {W : Over S} (g : (push u).obj V ⟶ W)
    (I : W ⟶ ((JSigma ρ σ S).obj (productOrder ε)).carrier) :
    value ε (g ≫ I ≫ productSup hε) = ofS (g ≫ I) ≫ (componentSup ε).arrow := by
  rw [← Category.assoc, value_map, productSup_spec]

theorem productSup_le {W : Over S} (I : W ⟶ ((JSigma ρ σ S).obj (productOrder ε)).carrier)
    (y : W ⟶ K) : (productOrder ε).relates (I ≫ productSup hε) y ↔
      ∀ ⦃W' : Over S⦄ (e : W' ⟶ W) (p : W' ⟶ K),
        (JSigma ρ σ S).Mem (productOrder ε) p (e ≫ I) → (productOrder ε).relates p (e ≫ y) := by
  rw [relates_productOrder]
  constructor
  · intro h W' e p hp
    rw [relates_productOrder]
    intro V g
    have k := h (g ≫ e)
    rw [value_productSup, componentSup_le] at k
    have k' := k (𝟙 V) (g ≫ p) (by
      rw [toS_ofS, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
      exact (JSigma ρ σ S).mem_reindex hp g)
    rwa [Category.id_comp, Category.assoc] at k'
  · intro h V g
    rw [value_productSup, componentSup_le]
    intro V' d p hp
    rw [toS_ofS] at hp
    have k := (relates_productOrder ε _ _).mp
      (h ((push u).map d ≫ g) p (by rwa [Category.assoc])) (𝟙 _)
    rwa [Category.id_comp, Category.id_comp, Category.assoc, value_comp] at k

theorem productSup_mono : ∀ ⦃W : Over S⦄ (I J : W ⟶ ((JSigma ρ σ S).obj (productOrder ε)).carrier),
    ((JSigma ρ σ S).obj (productOrder ε)).relates I J →
      (productOrder ε).relates (I ≫ productSup hε) (J ≫ productSup hε) := fun _ I J h => by
  rw [productSup_le]
  intro W' e p hp
  have k := (productSup_le hε J (J ≫ productSup hε)).mp ((productOrder ε).refl _) e p
  exact k ((JSigma ρ σ S).mem_mono (((JSigma ρ σ S).obj _).reindex e h) hp)

/-- **The dependent product `Π_u X` of a computational algebra**, with the componentwise order and
the componentwise suprema. -/
def productAlgebra : (JSigma ρ σ S).Algebra :=
  (JSigma ρ σ S).algebraOfSup (P := productOrder ε)
    (OmegaFunctor.ofArrow (productSup hε) (productSup_mono hε))
    (productOrder_separated ε hε ((JSigma ρ σ T).algebra_separated X)) (by
      apply (OmegaFunctor.isAdjoint_iff ..).mpr
      intro W I x
      refine (productSup_le hε I x).trans ?_
      rw [(JSigma ρ σ S).relates_iff]
      simp only [← Category.assoc, (JSigma ρ σ S).mem_unit]
      exact Iff.rfl)

@[simp] theorem productAlgebra_A : (productAlgebra hε).A = productOrder ε := rfl

@[simp] theorem productAlgebra_a_arrow : (productAlgebra hε).a.arrow = productSup hε := rfl

/-- **Evaluation** `u* (Π_u X) → X` is a morphism of computational algebras. -/
def productEval : algebraObj u (productAlgebra hε) ⟶ X where
  f := evalFunctor ε
  h := by
    change (JSigma ρ σ T).map (evalFunctor ε) ≫ X.a =
      (algebraObj u (productAlgebra hε)).a ≫ evalFunctor ε
    rw [← cancel_epi (admittedOmegaIso σ u (productOrder ε)).hom]
    refine Eq.trans ?_ ((admittedOmegaIso_sup_assoc (productAlgebra hε) (evalFunctor ε)).symm)
    exact OmegaFunctor.ext (productSup_spec hε).symm

@[simp] theorem productEval_f : (productEval hε).f = evalFunctor ε := rfl

/-- Morphisms into a dependent product are determined by their components. -/
theorem product_hom_ext {B : (JSigma ρ σ S).Algebra} {f g : B ⟶ productAlgebra hε}
    (h : algebraMap u f ≫ productEval hε = algebraMap u g ≫ productEval hε) : f = g := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  apply hε.uniq
  exact congrArg (fun k => k.f.arrow) h

variable {B : (JSigma ρ σ S).Algebra}

/-- The monotone map `B → Π_u X` with the components of `φ : u* B → X`. -/
def transposeFunctor (φ : omegaObj u B.A ⟶ X.A) : B.A ⟶ productOrder ε :=
  OmegaFunctor.ofArrow (hε.ex φ.arrow).choose fun W x y hxy => by
    have hs := (hε.ex φ.arrow).choose_spec
    rw [relates_productOrder]
    intro V g
    rw [← Category.assoc, ← Category.assoc, value_map, value_map, hs]
    refine φ.map_rel ?_
    rw [relates_omegaObj, toS_ofS, toS_ofS]
    exact B.A.reindex g hxy

@[reassoc] theorem transposeFunctor_eval (φ : omegaObj u B.A ⟶ X.A) :
    omegaMap u (transposeFunctor hε φ) ≫ evalFunctor ε = φ :=
  OmegaFunctor.ext (hε.ex φ.arrow).choose_spec

/-- **The universal property of the dependent product**: a morphism `u* B → X` is a morphism
`B → Π_u X`. -/
def productTranspose (φ : algebraObj u B ⟶ X) : B ⟶ productAlgebra hε where
  f := transposeFunctor hε φ.f
  h := by
    apply OmegaFunctor.ext
    apply hε.uniq
    have h₁ : omegaMap u ((JSigma ρ σ S).map (transposeFunctor hε φ.f) ≫
        (productAlgebra hε).a) ≫ evalFunctor ε =
          omegaMap u (B.a ≫ transposeFunctor hε φ.f) ≫ evalFunctor ε := by
      rw [omegaMap_comp, omegaMap_comp, Category.assoc, Category.assoc, transposeFunctor_eval]
      have e₁ : omegaMap u (productAlgebra hε).a ≫ evalFunctor ε = componentSup ε :=
        OmegaFunctor.ext (productSup_spec hε)
      have e₂ : (JSigma ρ σ T).map φ.f ≫ X.a = (algebraObj u B).a ≫ φ.f := φ.h
      rw [e₁, componentSup, admittedOmegaIso_natural_assoc, map_map_assoc,
        transposeFunctor_eval, e₂, admittedOmegaIso_sup_assoc]
    exact congrArg OmegaFunctor.arrow h₁

@[simp] theorem productTranspose_eval (φ : algebraObj u B ⟶ X) :
    algebraMap u (productTranspose hε φ) ≫ productEval hε = φ :=
  Monad.Algebra.Hom.ext (transposeFunctor_eval hε φ.f)

/-- **`Π_u` is right adjoint to `u*` on computational algebras**, at each algebra whose dependent
product exists. -/
def productHomEquiv : (algebraObj u B ⟶ X) ≃ (B ⟶ productAlgebra hε) where
  toFun := productTranspose hε
  invFun f := algebraMap u f ≫ productEval hε
  left_inv := productTranspose_eval hε
  right_inv _ := product_hom_ext hε (productTranspose_eval hε _)

end Algebra

end EffectiveDomainTheory.Slice
