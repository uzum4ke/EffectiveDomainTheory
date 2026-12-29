import EffectiveDomainTheory.DomainTheory.PartialDistributive
import EffectiveDomainTheory.DomainTheory.PreorderPresentations

/-!
# The distributive law on internal posets (Theorem 23.1)

Theorem 23.1 is about monads on the category `Pos(E)` of internal posets. `Partial.distributiveLaw`
constructs the law `λ : JΣ LΣ ⇒ LΣ JΣ` on all internal preorders. The partial elements of a poset
form a poset, as do its admitted ideals, so both monads restrict to `Pos(E)`:

* `Partial.posMonad` is the lifting monad `LΣ` on `Pos(E)`;
* `Partial.posDistributiveLaw` is the law on `Pos(E)`. Its component at a poset is the component of
  the law on preorders (`Partial.posDistributiveLaw_app`), so the formulas for its extent and value
  are the same.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Partial

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality
open IndexedLogic InternalLogic OmegaCat
open IdealSubmonad (Pos)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- **The lifting monad `LΣ` on internal posets.** The partial elements of a poset form a poset. -/
def posMonad : Monad (Pos ρ) where
  toFunctor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ functor hD L)
    (fun P => separated P.property)
  η :=
    { app := fun P => ObjectProperty.homMk ((monad hD L).η.app P.obj)
      naturality := fun _ _ f => by ext : 1; exact (monad hD L).η.naturality f.hom }
  μ :=
    { app := fun P => ObjectProperty.homMk ((monad hD L).μ.app P.obj)
      naturality := fun _ _ f => by ext : 1; exact (monad hD L).μ.naturality f.hom }
  assoc P := by ext : 1; exact (monad hD L).assoc P.obj
  left_unit P := by ext : 1; exact (monad hD L).left_unit P.obj
  right_unit P := by ext : 1; exact (monad hD L).right_unit P.obj

/-- **Theorem 23.1 on internal posets**: the distributive law `λ : JΣ LΣ ⇒ LΣ JΣ` between the
monads on `Pos(E)`. -/
def posDistributiveLaw :
    MonadDistributiveLaw (Admitted.submonad ρ σ).posMonad (posMonad hD L) where
  app :=
    { app := fun P => ObjectProperty.homMk (idealLambda hD L P.obj)
      naturality := fun _ _ f => by ext : 1; exact idealLambda_natural hD f.hom }
  unit_left P := by ext : 1; exact idealLambda_unit_left hD P.obj
  unit_right P := by ext : 1; exact idealLambda_unit_right hD P.obj
  mult_left P := by ext : 1; exact idealLambda_mult_left hD P.obj
  mult_right P := by ext : 1; exact idealLambda_mult_right hD P.obj

/-- The law on posets has the components of the law on preorders. -/
@[simp] theorem posDistributiveLaw_app (P : Pos ρ) :
    ((posDistributiveLaw hD L).app.app P).hom = (distributiveLaw hD L).app.app P.obj := rfl

end EffectiveDomainTheory.Partial
