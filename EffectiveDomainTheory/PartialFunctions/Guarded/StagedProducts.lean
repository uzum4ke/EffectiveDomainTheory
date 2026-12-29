import EffectiveDomainTheory.PartialFunctions.Guarded.StagedShift

/-!
# Componentwise operations on staged algebras: products (§34.6)

§34.6: "Domain algebras stage componentwise". For internal sequences of computational algebras
`𝔸` and `𝔹` on the inverse diagrams `A` and `B` over `X`:

* **The product** (`StagedAlgebra.prod`) is carried by `A × B`. Its algebra is the product of the
  families of algebras in the slice over `N × X`, so at every stage it is the product of the
  algebras `𝔸ₙ` and `𝔹ₙ`, with restrictions acting on each component (`StagedAlgebra.restr_prod`).
* The projections and the pairing are stagewise morphisms of algebras
  (`StagedAlgebra.isAlgebraHom_fst`, `StagedAlgebra.isAlgebraHom_snd`,
  `StagedAlgebra.IsAlgebraHom.lift`), so this is the product of staged algebras.
* The terminal diagram carries the terminal algebra at every stage (`StagedAlgebra.terminal`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {X : C} {𝒩 : NumeralObject C}

namespace StagedAlgebra

variable {A B D : InverseDiagram 𝒩 X}

section Product

variable (𝔸 : StagedAlgebra ρ σ A) (𝔹 : StagedAlgebra ρ σ B)

/-- The pair of an element of `A` and an element of `B` at the same stage. -/
def prodHom : 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier ⟶ family (A ⊗ B) :=
  toFamily (InverseDiagram.pair (fst _ _ ≫ 𝔸.iso.hom).left (snd _ _ ≫ 𝔹.iso.hom).left
      (by rw [family_stage, family_stage]) (by rw [family_base, family_base]))
    (by rw [pair_stage, family_stage]) (by rw [pair_base, family_base])

theorem prodHom_fst : 𝔸.prodHom 𝔹 ≫ familyMap (fst A B) = fst _ _ ≫ 𝔸.iso.hom :=
  Over.OverMorphism.ext (pair_fst _ _ (by rw [family_stage, family_stage])
    (by rw [family_base, family_base]))

theorem prodHom_snd : 𝔸.prodHom 𝔹 ≫ familyMap (snd A B) = snd _ _ ≫ 𝔹.iso.hom :=
  Over.OverMorphism.ext (pair_snd _ _ (by rw [family_stage, family_stage])
    (by rw [family_base, family_base]))

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem family_prod_ext {W : Over (𝒩.N ⊗ X)} {x y : W ⟶ family (A ⊗ B)}
    (h₁ : x ≫ familyMap (fst A B) = y ≫ familyMap (fst A B))
    (h₂ : x ≫ familyMap (snd A B) = y ≫ familyMap (snd A B)) : x = y :=
  Over.OverMorphism.ext (prod_hom_ext (congrArg CommaMorphism.left h₁)
    (congrArg CommaMorphism.left h₂))

/-- The stages of `A × B` are the products of the stages. -/
def prodCarrier : 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier ≅ family (A ⊗ B) where
  hom := 𝔸.prodHom 𝔹
  inv := lift (familyMap (fst A B) ≫ 𝔸.iso.inv) (familyMap (snd A B) ≫ 𝔹.iso.inv)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, prodHom_fst, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← Category.assoc, prodHom_snd, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply family_prod_ext
    · rw [Category.assoc, prodHom_fst, ← Category.assoc, lift_fst, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, prodHom_snd, ← Category.assoc, lift_snd, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]

variable {𝔸 𝔹}

/-- **Restriction in a product acts on each component.** -/
theorem restr_prod {W₁ W₂ : Over (𝒩.N ⊗ X)} {c : W₂.left ⟶ W₁.left}
    {x : W₁ ⟶ 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier}
    {y : W₂ ⟶ 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier} :
    Restr (A ⊗ B) (𝔸.prodCarrier 𝔹) x c y ↔
      Restr A 𝔸.iso (x ≫ fst _ _) c (y ≫ fst _ _) ∧
        Restr B 𝔹.iso (x ≫ snd _ _) c (y ≫ snd _ _) := by
  have h₁ : ∀ {W : Over (𝒩.N ⊗ X)} (w : W ⟶ 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier),
      (w ≫ (𝔸.prodCarrier 𝔹).hom).left ≫ (fst A B).arrow =
        ((w ≫ fst _ _) ≫ 𝔸.iso.hom).left := fun w => by
    have k := congrArg (fun z => (w ≫ z).left) (𝔸.prodHom_fst 𝔹)
    rw [Category.assoc, ← k]
    exact (Category.assoc _ _ _)
  have h₂ : ∀ {W : Over (𝒩.N ⊗ X)} (w : W ⟶ 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier),
      (w ≫ (𝔸.prodCarrier 𝔹).hom).left ≫ (snd A B).arrow =
        ((w ≫ snd _ _) ≫ 𝔹.iso.hom).left := fun w => by
    have k := congrArg (fun z => (w ≫ z).left) (𝔸.prodHom_snd 𝔹)
    rw [Category.assoc, ← k]
    exact (Category.assoc _ _ _)
  unfold Restr
  rw [prod_res, Category.assoc, Category.assoc, h₁, h₂, h₁, h₂]

variable (𝔸 𝔹)

/-- **The product of two internal sequences of computational algebras**, formed stagewise. -/
def prod : StagedAlgebra ρ σ (A ⊗ B) :=
  ofElements ((JSigma ρ σ _).productAlgebra 𝔸.algebra 𝔹.algebra) (𝔸.prodCarrier 𝔹)
    (fun W₁ W₂ c x x' y y' h h' hx => by
      have k := (OmegaCat.product_relates _ _).mp hx
      have hr := restr_prod.mp h
      have hr' := restr_prod.mp h'
      exact (OmegaCat.product_relates _ _).mpr
        ⟨𝔸.mono hr.1 hr'.1 k.1, 𝔹.mono hr.2 hr'.2 k.2⟩)
    (fun W₁ W₂ c I y z h hz => by
      have hr := restr_prod.mp h
      have e₁ : (I ≫ ((JSigma ρ σ _).productAlgebra 𝔸.algebra 𝔹.algebra).a.arrow) ≫
          fst 𝔸.algebra.A.carrier 𝔹.algebra.A.carrier =
            (I ≫ ((JSigma ρ σ _).map (𝔸.algebra.A.first 𝔹.algebra.A)).arrow) ≫
              𝔸.algebra.a.arrow := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (I ≫ ·) (lift_fst _ _)
      have e₂ : (I ≫ ((JSigma ρ σ _).productAlgebra 𝔸.algebra 𝔹.algebra).a.arrow) ≫
          snd 𝔸.algebra.A.carrier 𝔹.algebra.A.carrier =
            (I ≫ ((JSigma ρ σ _).map (𝔸.algebra.A.second 𝔹.algebra.A)).arrow) ≫
              𝔹.algebra.a.arrow := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (I ≫ ·) (lift_snd _ _)
      rw [e₁, e₂] at hr
      -- an element of the ideal restricts to a pair of restrictions
      have key : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W₂) ⦃V' : Over (𝒩.N ⊗ X)⦄ (d : V' ⟶ W₁)
          (c' : V.left ⟶ V'.left) (p : V' ⟶ 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier),
          c' ≫ d.left = e.left ≫ c →
          (JSigma ρ σ _).Mem (𝔸.algebra.A.product 𝔹.algebra.A) p (d ≫ I) →
          𝒩.le.Factors (lift (V.hom ≫ fst _ _) (c' ≫ V'.hom ≫ fst _ _)) →
          c' ≫ V'.hom ≫ snd _ _ = V.hom ≫ snd _ _ →
          ∃ r : V ⟶ 𝔸.algebra.A.carrier ⊗ 𝔹.algebra.A.carrier,
            Restr A 𝔸.iso (p ≫ fst _ _) c' (r ≫ fst _ _) ∧
            Restr B 𝔹.iso (p ≫ snd _ _) c' (r ≫ snd _ _) ∧
            (𝔸.algebra.A.product 𝔹.algebra.A).relates r (e ≫ z) :=
        fun V e V' d c' p hc hp hle hb => by
          obtain ⟨r, hr⟩ := exists_restr (A := A ⊗ B) (i := 𝔸.prodCarrier 𝔹) p c' hle hb
          have k := restr_prod.mp hr
          exact ⟨r, k.1, k.2, hz e d c' p r hc hp hr⟩
      refine (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩
      · refine 𝔸.sup_image _ hr.1 fun V e V' d c' p q hc hp hpq => ?_
        obtain ⟨r, h₁, -, h₃⟩ := key e d c' p hc hp hpq.le hpq.base
        obtain rfl := hpq.unique h₁
        have k := ((OmegaCat.product_relates _ _).mp h₃).1
        rwa [Category.assoc] at k
      · refine 𝔹.sup_image _ hr.2 fun V e V' d c' p q hc hp hpq => ?_
        obtain ⟨r, -, h₂, h₃⟩ := key e d c' p hc hp hpq.le hpq.base
        obtain rfl := hpq.unique h₂
        have k := ((OmegaCat.product_relates _ _).mp h₃).2
        rwa [Category.assoc] at k)

@[simp] theorem prod_algebra : (𝔸.prod 𝔹).algebra =
    (JSigma ρ σ _).productAlgebra 𝔸.algebra 𝔹.algebra := rfl

/-- The first projection is stagewise a morphism of algebras. -/
theorem isAlgebraHom_fst : (𝔸.prod 𝔹).IsAlgebraHom 𝔸 (fst A B) := by
  refine ⟨(JSigma ρ σ _).productFirst 𝔸.algebra 𝔹.algebra, ?_⟩
  change fst _ _ = 𝔸.prodHom 𝔹 ≫ familyMap (fst A B) ≫ 𝔸.iso.inv
  rw [← Category.assoc, prodHom_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The second projection is stagewise a morphism of algebras. -/
theorem isAlgebraHom_snd : (𝔸.prod 𝔹).IsAlgebraHom 𝔹 (snd A B) := by
  refine ⟨(JSigma ρ σ _).productSecond 𝔸.algebra 𝔹.algebra, ?_⟩
  change snd _ _ = 𝔸.prodHom 𝔹 ≫ familyMap (snd A B) ≫ 𝔹.iso.inv
  rw [← Category.assoc, prodHom_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {𝔸 𝔹}

/-- The pairing of stagewise morphisms of algebras is one. -/
theorem IsAlgebraHom.lift {𝔻 : StagedAlgebra ρ σ D} {f : D ⟶ A} {g : D ⟶ B}
    (hf : 𝔻.IsAlgebraHom 𝔸 f) (hg : 𝔻.IsAlgebraHom 𝔹 g) :
    𝔻.IsAlgebraHom (𝔸.prod 𝔹) (CartesianMonoidalCategory.lift f g) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨(JSigma ρ σ _).productLift h k, ?_⟩
  change CartesianMonoidalCategory.lift h.f.arrow k.f.arrow = 𝔻.iso.hom ≫ familyMap _ ≫
    CartesianMonoidalCategory.lift (familyMap (fst A B) ≫ 𝔸.iso.inv)
      (familyMap (snd A B) ≫ 𝔹.iso.inv)
  have e₁ : familyMap (CartesianMonoidalCategory.lift f g) ≫ familyMap (fst A B) = familyMap f :=
    Over.OverMorphism.ext (congrArg Hom.arrow (lift_fst f g))
  have e₂ : familyMap (CartesianMonoidalCategory.lift f g) ≫ familyMap (snd A B) = familyMap g :=
    Over.OverMorphism.ext (congrArg Hom.arrow (lift_snd f g))
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, Category.assoc, lift_fst, ← Category.assoc (familyMap _), e₁, hh]
  · rw [lift_snd, Category.assoc, Category.assoc, lift_snd, ← Category.assoc (familyMap _), e₂, hk]

end Product

/-! ## The terminal sequence -/

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- The terminal diagram has one element at every stage and base point. -/
theorem family_top_ext {W : Over (𝒩.N ⊗ X)} (x y : W ⟶ family (top X 𝒩)) : x = y := by
  have h : ∀ z : W ⟶ family (top X 𝒩), z.left = W.hom := fun z => by
    have e : (family (top X 𝒩)).hom = 𝟙 (𝒩.N ⊗ X) := by
      change lift (fst 𝒩.N X) (snd 𝒩.N X ≫ 𝟙 X) = _
      rw [Category.comp_id, lift_fst_snd]
    have k := Over.w z
    rw [e] at k
    exact (Category.comp_id _).symm.trans k
  exact Over.OverMorphism.ext ((h x).trans (h y).symm)

variable (ρ σ 𝒩 X) in
/-- **The terminal internal sequence of computational algebras**: the terminal algebra at every
stage, on the terminal diagram. -/
def terminal : StagedAlgebra ρ σ (top X 𝒩) :=
  ofElements (JSigma ρ σ (𝒩.N ⊗ X)).terminalAlgebra
    { hom := toFamily (𝟙 (𝒩.N ⊗ X)) rfl
        ((Category.id_comp _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
      inv := toUnit _
      hom_inv_id := toUnit_unique _ _
      inv_hom_id := family_top_ext _ _ }
    (fun _ _ _ _ _ _ _ _ _ _ => OmegaCat.unitCategory_relates ..)
    (fun _ _ _ _ _ _ _ _ => OmegaCat.unitCategory_relates ..)

end StagedAlgebra

end EffectiveDomainTheory
