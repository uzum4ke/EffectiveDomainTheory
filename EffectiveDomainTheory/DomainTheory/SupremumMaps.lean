import EffectiveDomainTheory.DomainTheory.SubmonadAlgebras

/-!
# Algebra maps are maps preserving suprema (§11)

For the monad of admitted ideals, an algebra is a separated internal preorder with suprema of
its admitted ideals (`algebra_separated`, `algebra_sup_adjoint` and `algebraOfSup`). Here we
prove the corresponding statement for morphisms: an algebra morphism is exactly a monotone
map that sends the supremum of every admitted ideal to a supremum of the image, tested in
every context.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ)

/-- `f (⋁ I)` is the least upper bound of the values of `f` on `I`, for every admitted ideal
`I` in every context. -/
def PreservesSuprema {X Y : D.Algebra} (f : X.A ⟶ Y.A) : Prop :=
  ∀ ⦃Γ : C⦄ (I : Γ ⟶ (D.obj X.A).carrier) (y : Γ ⟶ Y.A.carrier),
    Y.A.relates ((I ≫ X.a.arrow) ≫ f.arrow) y ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier),
      D.Mem X.A p (e ≫ I) → Y.A.relates (p ≫ f.arrow) (e ≫ y)

private theorem map_sup_le_iff {X Y : D.Algebra} (f : X.A ⟶ Y.A)
    (I : Γ ⟶ (D.obj X.A).carrier) (y : Γ ⟶ Y.A.carrier) :
    Y.A.relates ((I ≫ (D.map f).arrow) ≫ Y.a.arrow) y ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier),
        D.Mem X.A p (e ≫ I) → Y.A.relates (p ≫ f.arrow) (e ≫ y) := by
  rw [D.algebra_sup_le]
  constructor
  · intro h T e p hp
    refine h e _ ?_
    rw [← Category.assoc]
    exact D.mem_map_of_mem f hp
  · intro h T e q hq
    rw [← Category.assoc, D.mem_map] at hq
    obtain ⟨S, d, hd, p, hp, hqp⟩ := hq
    have hpy := h (d ≫ e) p (by simpa only [Category.assoc] using hp)
    exact holds_of_cover d (by
      simpa only [OmegaCat.relates, Family.Holds, comp_lift, Category.assoc] using
        Y.A.trans hqp hpy)

/-- The algebra-map equation holds exactly when the map preserves the suprema of admitted
ideals. -/
theorem preservesSup_iff_preservesSuprema {X Y : D.Algebra} (f : X.A ⟶ Y.A) :
    D.PreservesSup f ↔ D.PreservesSuprema f := by
  constructor
  · intro h Γ I y
    have e : (I ≫ X.a.arrow) ≫ f.arrow = (I ≫ (D.map f).arrow) ≫ Y.a.arrow := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (I ≫ ·) (congrArg OmegaFunctor.arrow h).symm
    rw [e]
    exact D.map_sup_le_iff f I y
  · intro h
    apply OmegaFunctor.ext
    change (D.map f).arrow ≫ Y.a.arrow = X.a.arrow ≫ f.arrow
    have hy (y : (D.obj X.A).carrier ⟶ Y.A.carrier) :
        Y.A.relates ((D.map f).arrow ≫ Y.a.arrow) y ↔ Y.A.relates (X.a.arrow ≫ f.arrow) y := by
      have h₁ := D.map_sup_le_iff f (𝟙 _) y
      have h₂ := h (𝟙 _) y
      rw [Category.id_comp] at h₁ h₂
      exact h₁.trans h₂.symm
    exact D.algebra_separated Y ((hy _).mpr (Y.A.refl _)) ((hy _).mp (Y.A.refl _))

/-- §11: algebra morphisms are exactly the monotone maps preserving the suprema of admitted
ideals. -/
def algebraHomEquiv (X Y : D.Algebra) :
    (X ⟶ Y) ≃ {f : X.A ⟶ Y.A // D.PreservesSuprema f} where
  toFun f := ⟨f.f, (D.preservesSup_iff_preservesSuprema f.f).mp f.h⟩
  invFun f := ⟨f.val, (D.preservesSup_iff_preservesSuprema f.val).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end EffectiveDomainTheory.IdealSubmonad
