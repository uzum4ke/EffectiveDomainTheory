import EffectiveDomainTheory.DomainTheory.DiscreteAlgebras
import EffectiveDomainTheory.PartialFunctions.Recursion.ExecutionTrace

/-!
# The discrete embedding (Lemma 34.14)

"The equality order makes `disc X` an algebra. Every map out of it into an algebra is an algebra
morphism. The induced embedding of the partial maps in `E` into `KΣ` is fully faithful and
preserves coproducts and the finite-return trace."

The first two sentences are `IdealSubmonad.discreteAlgebra` and `IdealSubmonad.discreteDesc`. Here
they are assembled into the left adjoint `disc` of the carrier functor
(`IdealSubmonad.discreteFunctor`, `IdealSubmonad.discreteAdj`), and the embedding is constructed.

* `DiscreteFeedback.embedding : Kl(L_Σ on E) ⥤ KΣ` sends `X` to `disc X` and `f : X → L_Σ Y` to the
  algebra morphism `disc X → L_Σ(disc Y)` with the underlying arrow `f`. The carrier of
  `L_Σ(disc Y)` is `L_Σ Y`, with the extension order (`DiscreteFeedback.relates_iff_extLE`).
* It is **fully faithful** (`DiscreteFeedback.fullyFaithful`):
  `KΣ(disc X, disc Y) = AΣ(disc X, L_Σ(disc Y)) ≅ E(X, L_Σ Y)` (`DiscreteFeedback.homEquiv`).
* It **preserves finite coproducts** (`DiscreteFeedback.preservesFiniteCoproducts`), and
  `disc X + disc U ≅ disc(X + U)` compares the chosen ones (`DiscreteFeedback.sumComparison`).
* It **preserves the trace** (`DiscreteFeedback.traceHom_discrete` for the finite-return
  construction and `DiscreteFeedback.embedding_trace` for the two symmetric monoidal traces).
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

/-! ## The discrete algebra functor -/

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-- The carrier of an algebra. -/
def carrierFunctor : D.Algebra ⥤ C where
  obj X := X.A.carrier
  map f := f.f.arrow

/-- `disc : E ⥤ Alg(D)`. -/
def discreteFunctor : C ⥤ D.Algebra where
  obj N := D.discreteAlgebra N
  map {_ N'} g := D.discreteDesc (X := D.discreteAlgebra N') g
  map_id _ := Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl)
  map_comp _ _ := Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl)

/-- The maps `disc N → X` of algebras are the arrows `N → |X|` of `E`. -/
def discreteHomEquiv (N : C) (X : D.Algebra) : (D.discreteAlgebra N ⟶ X) ≃ (N ⟶ X.A.carrier) where
  toFun f := f.f.arrow
  invFun g := D.discreteDesc g
  left_inv _ := Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl)
  right_inv _ := rfl

/-- **`disc` is left adjoint to the carrier functor**, because every map out of a discrete algebra
is a morphism of algebras. -/
def discreteAdj : D.discreteFunctor ⊣ D.carrierFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := D.discreteHomEquiv
      homEquiv_naturality_left_symm := fun _ _ =>
        Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

end IdealSubmonad

/-! ## The embedding of the partial maps -/

namespace DiscreteFeedback

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion AlgebraIteration FiniteReturns
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor liftingMonad)

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)

variable (ρ σ) in
/-- `disc X` as an algebra for `JΣ`. -/
abbrev disc (X : C) : (submonad ρ σ).Algebra := (submonad ρ σ).discreteAlgebra X

/-- The algebra morphism `disc X → L_Σ(disc Y)` with the underlying arrow `f : X → L_Σ Y`. -/
def lifted {X Y : C} (f : X ⟶ (L Y).obj) : disc ρ σ X ⟶ (algebraMonad hD L).obj (disc ρ σ Y) :=
  (submonad ρ σ).discreteDesc (X := (algebraMonad hD L).obj (disc ρ σ Y)) f

variable {L}

@[simp] theorem lifted_arrow {X Y : C} (f : X ⟶ (L Y).obj) : (lifted L hD f).f.arrow = f := rfl

/-- **`KΣ(disc X, disc Y) = AΣ(disc X, L_Σ(disc Y)) ≅ E(X, L_Σ Y)`.** -/
def homEquiv (X Y : C) : (disc ρ σ X ⟶ (algebraMonad hD L).obj (disc ρ σ Y)) ≃ (X ⟶ (L Y).obj) :=
  (submonad ρ σ).discreteHomEquiv X ((algebraMonad hD L).obj (disc ρ σ Y))

/-- The object `L_Σ(disc Y)` carries the extension order. -/
theorem relates_iff_extLE {X Y : C} (a b : X ⟶ (L Y).obj) :
    ((algebraMonad hD L).obj (disc ρ σ Y)).A.relates a b ↔ ExtLE a b :=
  (extLE_iff_relates a b).symm

variable (L)

/-- **The embedding of the partial maps of `E` into `KΣ`.** -/
def embedding : Kleisli (liftingMonad hD L) ⥤ Kleisli (algebraMonad hD L) where
  obj X := .mk _ (disc ρ σ X.of)
  map f := .mk (lifted L hD f.of)
  map_id _ := Kleisli.hom_ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl))
  map_comp {X Y Z} f g := Kleisli.hom_ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    change f.of ≫ kleisliExt (liftingMonad hD L) g.of =
      (lifted L hD f.of ≫ kleisliExt (algebraMonad hD L) (lifted L hD g.of)).f.arrow
    rw [comp_f_arrow, kleisliExt_arrow, kleisliExt_lifting]
    rfl)))

/-- **The embedding is fully faithful.** -/
def fullyFaithful : (embedding L hD).FullyFaithful where
  preimage g := .mk g.of.f.arrow
  map_preimage _ := Kleisli.hom_ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl))
  preimage_map _ := Kleisli.hom_ext rfl

instance : (embedding L hD).Full := (fullyFaithful L hD).full

instance : (embedding L hD).Faithful := (fullyFaithful L hD).faithful

/-- On total maps the embedding is `disc`. -/
def toKleisliCompEmbedding :
    (submonad ρ σ).discreteFunctor ⋙ Kleisli.Adjunction.toKleisli (algebraMonad hD L) ≅
      Kleisli.Adjunction.toKleisli (liftingMonad hD L) ⋙ embedding L hD :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact Kleisli.hom_ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl)))

section Coproducts

variable [HasFiniteCoproducts C]

/-- The embedding preserves the coproducts of finite families. -/
instance preservesColimitsOfShape_embedding (J : Type) [Finite J] :
    PreservesColimitsOfShape (Discrete J) (embedding L hD) := by
  refine ⟨fun {K} => ?_⟩
  let F := Kleisli.Adjunction.toKleisli (liftingMonad hD L)
  let K' : Discrete J ⥤ C := Discrete.functor fun j => (K.obj ⟨j⟩).of
  let i : K' ⋙ F ≅ K := Discrete.natIso fun _ => Iso.refl _
  have : PreservesColimit K' F :=
    (Kleisli.Adjunction.adj (liftingMonad hD L)).leftAdjoint_preservesColimits.1.1
  have h₁ : PreservesColimit K' (submonad ρ σ).discreteFunctor :=
    (submonad ρ σ).discreteAdj.leftAdjoint_preservesColimits.1.1
  have h₂ : PreservesColimit (K' ⋙ (submonad ρ σ).discreteFunctor)
      (Kleisli.Adjunction.toKleisli (algebraMonad hD L)) :=
    (Kleisli.Adjunction.adj (algebraMonad hD L)).leftAdjoint_preservesColimits.1.1
  have : PreservesColimit K' (F ⋙ embedding L hD) :=
    preservesColimit_of_natIso K' (toKleisliCompEmbedding L hD)
  have : PreservesColimit (K' ⋙ F) (embedding L hD) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves F (colimit.isColimit K'))
      (isColimitOfPreserves (F ⋙ embedding L hD) (colimit.isColimit K'))
  exact preservesColimit_of_iso_diagram (embedding L hD) i

/-- **The embedding preserves finite coproducts.** -/
instance preservesFiniteCoproducts : PreservesFiniteCoproducts (embedding L hD) :=
  ⟨fun _ => inferInstance⟩

end Coproducts

section Trace

variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable (hb : σ.Factors (Truth.bot ρ))

/-- "Disjoint sums of discrete orders are discrete": `disc X + disc U ≅ disc(X + U)`. -/
def discSumIso (X U : C) : disc ρ σ X ⨿ disc ρ σ U ≅
    disc ρ σ (X ⨿ U) where
  hom := coprod.desc ((submonad ρ σ).discreteFunctor.map coprod.inl)
    ((submonad ρ σ).discreteFunctor.map coprod.inr)
  inv := (submonad ρ σ).discreteDesc (splitIso hb (disc ρ σ X) (disc ρ σ U)).inv
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.comp_id]
      exact Monad.Algebra.Hom.ext (OmegaFunctor.ext (coprod.inl_desc _ _))
    · rw [← Category.assoc, coprod.inr_desc, Category.comp_id]
      exact Monad.Algebra.Hom.ext (OmegaFunctor.ext (coprod.inr_desc _ _))
  inv_hom_id := by
    refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
    refine coprod.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (coprod.inl_desc _ _))).trans ?_
      have h := congrArg (fun m : disc ρ σ X ⟶ disc ρ σ (X ⨿ U) => m.f.arrow)
        (coprod.inl_desc ((submonad ρ σ).discreteFunctor.map (coprod.inl : X ⟶ X ⨿ U))
          ((submonad ρ σ).discreteFunctor.map (coprod.inr : U ⟶ X ⨿ U)))
      exact h.trans (Category.comp_id _).symm
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (coprod.inr_desc _ _))).trans ?_
      have h := congrArg (fun m : disc ρ σ U ⟶ disc ρ σ (X ⨿ U) => m.f.arrow)
        (coprod.inr_desc ((submonad ρ σ).discreteFunctor.map (coprod.inl : X ⟶ X ⨿ U))
          ((submonad ρ σ).discreteFunctor.map (coprod.inr : U ⟶ X ⨿ U)))
      exact h.trans (Category.comp_id _).symm

theorem discSumIso_inv_arrow (X U : C) :
    (discSumIso hb X U).inv.f.arrow = (splitIso hb (disc ρ σ X) (disc ρ σ U)).inv := rfl

theorem discSumIso_hom_arrow (X U : C) :
    (discSumIso hb X U).hom.f.arrow = (splitIso hb (disc ρ σ X) (disc ρ σ U)).hom := by
  have h : (discSumIso hb X U).inv.f.arrow ≫ (discSumIso hb X U).hom.f.arrow = 𝟙 _ :=
    congrArg (fun m => m.f.arrow) (discSumIso hb X U).inv_hom_id
  rw [discSumIso_inv_arrow] at h
  rw [← cancel_epi (splitIso hb (disc ρ σ X) (disc ρ σ U)).inv, h, Iso.inv_hom_id]
  rfl

variable {X Y U : C}

/-- A step `X + U → L_Σ(Y + U)` of `E`, as a step between sums of discrete algebras. -/
def discStep (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    disc ρ σ X ⨿ disc ρ σ U ⟶
      (algebraMonad hD L).obj (disc ρ σ Y ⨿ disc ρ σ U) :=
  (discSumIso hb X U).hom ≫ lifted L hD f ≫ (algebraMonad hD L).map (discSumIso hb Y U).inv

/-- The underlying partial map of the step is the given one. -/
theorem carrierMap_discStep (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    AlgebraTrace.carrierMap hD hb (discStep L hD hb f) = f := by
  have h : (discStep L hD hb f).f.arrow = (splitIso hb (disc ρ σ X) (disc ρ σ U)).hom ≫ f ≫
      (liftingFunctor hD L).map (splitIso hb (disc ρ σ Y) (disc ρ σ U)).inv := by
    rw [discStep, comp_f_arrow, comp_f_arrow, map_f_arrow, discSumIso_hom_arrow,
      discSumIso_inv_arrow]
    rfl
  rw [AlgebraTrace.carrierMap, h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  refine (congrArg (f ≫ ·) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (splitIso hb (disc ρ σ Y) (disc ρ σ U)).inv_hom_id).trans
      (CategoryTheory.Functor.map_id _ _)))).trans (Category.comp_id _)

variable {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)

/-- **The finite-return trace restricts to the discrete algebras**: the trace in `KΣ` of a step of
`E` is the trace of the step in `E`. -/
theorem traceHom_discrete (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    AlgebraTrace.traceHom hD hb hN (discStep L hD hb f) = lifted L hD (traceMap hD hb hN f) := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [AlgebraTrace.traceHom_arrow, carrierMap_discStep, lifted_arrow]

/-- The comparison `disc X + disc U ≅ disc(X + U)` of the chosen coproducts of the two Kleisli
categories. -/
def sumComparison (X U : Kleisli (liftingMonad hD L)) :
    (kleisliCoproducts (algebraMonad hD L)).sum ((embedding L hD).obj X) ((embedding L hD).obj U) ≅
      (embedding L hD).obj ((kleisliCoproducts (liftingMonad hD L)).sum X U) :=
  (Kleisli.Adjunction.toKleisli (algebraMonad hD L)).mapIso (discSumIso hb X.of U.of)

/-- The comparison carries the injections to the images of the injections. -/
theorem inl_sumComparison (X U : Kleisli (liftingMonad hD L)) :
    (kleisliCoproducts (algebraMonad hD L)).inl _ _ ≫ (sumComparison L hD hb X U).hom =
      (embedding L hD).map ((kleisliCoproducts (liftingMonad hD L)).inl X U) := by
  refine ((Kleisli.Adjunction.toKleisli (algebraMonad hD L)).map_comp _ _).symm.trans ?_
  refine (congrArg _ (coprod.inl_desc _ _)).trans ?_
  exact Kleisli.hom_ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl))

theorem inr_sumComparison (X U : Kleisli (liftingMonad hD L)) :
    (kleisliCoproducts (algebraMonad hD L)).inr _ _ ≫ (sumComparison L hD hb X U).hom =
      (embedding L hD).map ((kleisliCoproducts (liftingMonad hD L)).inr X U) := by
  refine ((Kleisli.Adjunction.toKleisli (algebraMonad hD L)).map_comp _ _).symm.trans ?_
  refine (congrArg _ (coprod.inr_desc _ _)).trans ?_
  exact Kleisli.hom_ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext rfl))

/-- **The embedding preserves the trace** of the symmetric monoidal categories `(Kl(L_Σ), +, 0)`
and `(KΣ, +, 0)`. -/
theorem embedding_trace {X Y U : Kleisli (liftingMonad hD L)}
    (f : (kleisliCoproducts (liftingMonad hD L)).sum X U ⟶
      (kleisliCoproducts (liftingMonad hD L)).sum Y U) :
    (letI := (kleisliCoproducts (algebraMonad hD L)).monoidal;
      letI := (kleisliCoproducts (algebraMonad hD L)).symmetric;
      (AlgebraTrace.executionTrace L hD hb hN).trace ((embedding L hD).obj U)
        ((sumComparison L hD hb X U).hom ≫ (embedding L hD).map f ≫
          (sumComparison L hD hb Y U).inv)) =
      (embedding L hD).map
        (letI := (kleisliCoproducts (liftingMonad hD L)).monoidal;
          letI := (kleisliCoproducts (liftingMonad hD L)).symmetric;
          (ambientTrace (L := L) hD hb hN).trace U f) := by
  have e : (sumComparison L hD hb X U).hom ≫ (embedding L hD).map f ≫
      (sumComparison L hD hb Y U).inv = .mk (discStep L hD hb f.of) := by
    refine Kleisli.hom_ext ?_
    change ((discSumIso hb X.of U.of).hom ≫ (algebraMonad hD L).η.app _) ≫
      kleisliExt (algebraMonad hD L) (lifted L hD f.of ≫ kleisliExt (algebraMonad hD L)
        ((discSumIso hb Y.of U.of).inv ≫ (algebraMonad hD L).η.app _)) = _
    rw [Category.assoc, unit_kleisliExt, ← map_eq_kleisliExt]
    rfl
  rw [e]
  refine Kleisli.hom_ext
    ((AlgebraTrace.executionTrace_of hD hb hN (discStep L hD hb f.of)).trans ?_)
  rw [traceHom_discrete]
  exact (congrArg (lifted L hD) (ambientTrace_of hD hb hN f.of)).symm

end Trace

end DiscreteFeedback

end EffectiveDomainTheory
