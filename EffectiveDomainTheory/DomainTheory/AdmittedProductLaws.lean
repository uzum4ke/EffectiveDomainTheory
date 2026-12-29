import EffectiveDomainTheory.DomainTheory.SubmonadProducts

/-!
# The product formulas of Lemma 12.1 are natural and compatible with the monad

The proof of Lemma 12.1 says: "The formulas are natural and compatible with unit and
multiplication." For a submonad closed under products of selected ideals (`JΣ` by Lemma 12.1),
the comparison `φ : D(P × Q) ≅ D P × D Q`, `K ↦ (D π₁ K, D π₂ K)`, satisfies:

* `IdealSubmonad.productIso_natural`: `φ ∘ D(f × g) = (D f × D g) ∘ φ`;
* `IdealSubmonad.unit_productIso` (in `AdmittedProducts`): `φ ∘ η = η × η`;
* `IdealSubmonad.mult_productIso`: `φ ∘ μ = (μ × μ) ∘ φ ∘ D φ`.

Together with `unitIso` (`D 1 ≅ 1`), these make `D` a monad with cartesian structure maps
on finite products.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}

namespace IdealSubmonad

variable {D : IdealSubmonad ρ}

@[reassoc] theorem productIso_hom_first (h : D.HasProducts) (P Q : OmegaCat ρ) :
    (productIso h P Q).hom ≫ (D.obj P).first (D.obj Q) = D.map (P.first Q) :=
  OmegaCat.pair_first _ _

@[reassoc] theorem productIso_hom_second (h : D.HasProducts) (P Q : OmegaCat ρ) :
    (productIso h P Q).hom ≫ (D.obj P).second (D.obj Q) = D.map (P.second Q) :=
  OmegaCat.pair_second _ _

/-- **Lemma 12.1, naturality**: `φ ∘ D(f × g) = (D f × D g) ∘ φ`. -/
theorem productIso_natural (h : D.HasProducts) {P P' Q Q' : OmegaCat ρ} (f : P ⟶ P')
    (g : Q ⟶ Q') :
    D.map (OmegaCat.pair (P.first Q ≫ f) (P.second Q ≫ g)) ≫ (productIso h P' Q').hom =
      (productIso h P Q).hom ≫
        OmegaCat.pair ((D.obj P).first (D.obj Q) ≫ D.map f)
          ((D.obj P).second (D.obj Q) ≫ D.map g) := by
  have mc : ∀ {X Y Z : OmegaCat ρ} (a : X ⟶ Y) (b : Y ⟶ Z), D.map a ≫ D.map b = D.map (a ≫ b) :=
    fun a b => (D.functor.map_comp a b).symm
  apply OmegaCat.product_hom_ext
  · rw [Category.assoc, productIso_hom_first, Category.assoc, OmegaCat.pair_first,
      productIso_hom_first_assoc, mc, mc, OmegaCat.pair_first]
  · rw [Category.assoc, productIso_hom_second, Category.assoc, OmegaCat.pair_second,
      productIso_hom_second_assoc, mc, mc, OmegaCat.pair_second]

/-- **Lemma 12.1, compatibility with multiplication**: `φ ∘ μ = (μ × μ) ∘ φ ∘ D φ`. -/
theorem mult_productIso (h : D.HasProducts) (P Q : OmegaCat ρ) :
    D.mult (P.product Q) ≫ (productIso h P Q).hom =
      D.map (productIso h P Q).hom ≫ (productIso h (D.obj P) (D.obj Q)).hom ≫
        OmegaCat.pair ((D.obj (D.obj P)).first (D.obj (D.obj Q)) ≫ D.mult P)
          ((D.obj (D.obj P)).second (D.obj (D.obj Q)) ≫ D.mult Q) := by
  have n₁ : D.mult (P.product Q) ≫ D.map (P.first Q) = D.map (D.map (P.first Q)) ≫ D.mult P :=
    (D.monad.μ.naturality (P.first Q)).symm
  have n₂ : D.mult (P.product Q) ≫ D.map (P.second Q) =
      D.map (D.map (P.second Q)) ≫ D.mult Q :=
    (D.monad.μ.naturality (P.second Q)).symm
  have mc : ∀ {X Y Z W : OmegaCat ρ} (a : X ⟶ Y) (b : Y ⟶ Z) (c : D.obj Z ⟶ W),
      D.map a ≫ D.map b ≫ c = D.map (a ≫ b) ≫ c := fun a b c => by
    rw [← Category.assoc]
    exact congrArg (· ≫ c) (D.functor.map_comp a b).symm
  apply OmegaCat.product_hom_ext
  · rw [Category.assoc, productIso_hom_first, n₁, Category.assoc, Category.assoc,
      OmegaCat.pair_first, productIso_hom_first_assoc, mc, productIso_hom_first]
  · rw [Category.assoc, productIso_hom_second, n₂, Category.assoc, Category.assoc,
      OmegaCat.pair_second, productIso_hom_second_assoc, mc, productIso_hom_second]

end IdealSubmonad

end EffectiveDomainTheory
