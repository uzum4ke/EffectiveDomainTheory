import EffectiveDomainTheory.PartialFunctions.Recursion.ExecutionTrace
import EffectiveDomainTheory.PartialFunctions.Recursion.InteractionCategory

/-!
# The interaction category `IΣ` (§34.8)

`IΣ = Int(KΣ)`, for the execution trace on the Kleisli category `KΣ` of the lifted monad on the
computational algebras `AΣ`.

* `AlgebraInteraction.homEquiv` is (34.13):
  `IΣ((A⁺, A⁻), (B⁺, B⁻)) = AΣ(A⁺ + B⁻, L_Σ(B⁺ + A⁻))`.
* `AlgebraInteraction.comp_eq_trace`: composition traces out the shared interface `B⁻ + B⁺` by the
  execution trace of Theorem 34.13, hence performs the finite-return execution.
* Corollary 34.27: `IΣ` is compact closed with `(A⁺, A⁻)* = (A⁻, A⁺)`
  (`AlgebraInteraction.compactClosed`), and `A ↦ (A, 0)` embeds `KΣ` fully faithfully and preserves
  its symmetric monoidal trace (`AlgebraInteraction.embedding`, `.embeddingFullyFaithful`,
  `.embeddingBraided`, `.embedding_executionTrace`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace AlgebraInteraction

open Admitted IdealSubmonad
open Partial (algebraMonad)

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]

/-- The iteration operator on `KΣ`. -/
abbrev iteration : IterationOperator (kleisliCoproducts (algebraMonad hD L)) :=
  (AlgebraIteration.completeElgot L hD hb hN).iteration

/-- **The interaction category `IΣ = Int(KΣ)`.** -/
abbrev InteractionAlgebra := Interaction (iteration L hD hb hN)

variable {L hD hb hN}

/-- The object `(A⁺, A⁻)` of `IΣ`. -/
abbrev pair (P N : (submonad ρ σ).Algebra) : InteractionAlgebra L hD hb hN :=
  ⟨.mk _ P, .mk _ N⟩

/-- **(34.13)**: `IΣ((A⁺, A⁻), (B⁺, B⁻)) = AΣ(A⁺ + B⁻, L_Σ(B⁺ + A⁻))`. -/
def homEquiv (A A' B B' : (submonad ρ σ).Algebra) :
    ((pair A A' : InteractionAlgebra L hD hb hN) ⟶ pair B B') ≃
      (A ⨿ B' ⟶ (algebraMonad hD L).obj (B ⨿ A')) where
  toFun f := Kleisli.Hom.of f
  invFun g := Kleisli.Hom.mk g
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Composition traces out the shared interface** by the execution trace of Theorem 34.13. -/
theorem comp_eq_trace {A B D : InteractionAlgebra L hD hb hN} (f : A ⟶ B) (g : B ⟶ D) :
    let S := kleisliCoproducts (algebraMonad hD L)
    f ≫ g = (letI := S.monoidal; letI := S.symmetric;
      (AlgebraTrace.executionTrace L hD hb hN).trace (X := S.sum A.pos D.neg)
        (Y := S.sum D.pos A.neg) (S.sum B.neg B.pos)
        (S.plug A.pos D.neg B.neg B.pos ≫
          S.map (X := S.sum A.pos B.neg) (Y := S.sum B.pos D.neg) f g ≫
            S.unplug B.pos A.neg D.pos B.neg)) :=
  ((iteration L hD hb hN).trace_eq_tr _).symm

variable (L hD hb hN)

/-- **Corollary 34.27: `IΣ` is compact closed**, as a symmetric monoidal category in which every
object has a dual. -/
abbrev compactClosed : RigidCategory (InteractionAlgebra L hD hb hN) := Interaction.rigid

variable {L hD hb hN} in
/-- The dual is `(A⁺, A⁻)* = (A⁻, A⁺)`. -/
theorem dual_pair (P N : (submonad ρ σ).Algebra) :
    ((pair P N : InteractionAlgebra L hD hb hN)ᘁ) = pair N P := rfl

variable {L hD hb hN} in
/-- The tensor is the coproduct on both components. -/
theorem tensor_pair (P N P' N' : (submonad ρ σ).Algebra) :
    (pair P N : InteractionAlgebra L hD hb hN) ⊗ pair P' N' = pair (P ⨿ P') (N ⨿ N') := rfl

variable {L hD hb hN} in
/-- The unit is `(0, 0)`. -/
theorem unit_pair : 𝟙_ (InteractionAlgebra L hD hb hN) =
    pair (⊥_ (submonad ρ σ).Algebra) (⊥_ (submonad ρ σ).Algebra) := rfl

/-- **The functor `A ↦ (A, 0)`.** -/
abbrev embedding : Kleisli (algebraMonad hD L) ⥤ InteractionAlgebra L hD hb hN :=
  Interaction.embedding (iteration L hD hb hN)

/-- **It is fully faithful.** -/
abbrev embeddingFullyFaithful : (embedding L hD hb hN).FullyFaithful :=
  Interaction.embeddingFullyFaithful (iteration L hD hb hN)

/-- **It is symmetric monoidal.** -/
abbrev embeddingBraided : letI := (kleisliCoproducts (algebraMonad hD L)).monoidal
    letI := (kleisliCoproducts (algebraMonad hD L)).symmetric
    (embedding L hD hb hN).Braided :=
  Interaction.embeddingBraided (iteration L hD hb hN)

/-- **It preserves the trace.** -/
theorem embedding_executionTrace {X Y U : Kleisli (algebraMonad hD L)}
    (f : (kleisliCoproducts (algebraMonad hD L)).sum X U ⟶
      (kleisliCoproducts (algebraMonad hD L)).sum Y U) :
    (Interaction.trace (I := iteration L hD hb hN)).trace ((embedding L hD hb hN).obj U)
      ((Interaction.embeddingTensor (iteration L hD hb hN) X U).hom ≫
        (embedding L hD hb hN).map f ≫
          (Interaction.embeddingTensor (iteration L hD hb hN) Y U).inv) =
      (embedding L hD hb hN).map (letI := (kleisliCoproducts (algebraMonad hD L)).monoidal;
        letI := (kleisliCoproducts (algebraMonad hD L)).symmetric;
        (AlgebraTrace.executionTrace L hD hb hN).trace (X := X) (Y := Y) U f) :=
  (Interaction.embedding_trace f).trans
    (congrArg (embedding L hD hb hN).map ((iteration L hD hb hN).trace_eq_tr f).symm)

end AlgebraInteraction

end EffectiveDomainTheory
