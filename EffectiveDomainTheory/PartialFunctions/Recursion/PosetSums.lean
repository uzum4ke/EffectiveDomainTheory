import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraSums
import EffectiveDomainTheory.DomainTheory.PreorderPresentations

/-!
# Disjoint sums of algebras over internal posets (Lemma 34.7)

Lemma 34.7 is about the category `Pos(E)` of internal posets. AlgebraSums proves it on all internal
preorders. The disjoint sum of two posets and the empty preorder are posets, so `Pos(E)` is closed
under finite coproducts, and the lemma restricts:

* `J 0 ≅ 0` and `J (P + Q) ≅ J P + J Q` in `Pos(E)` (`Admitted.posEmptyIso`,
  `Admitted.posSumIso`), naturally and compatibly with the unit and the multiplication;
* the forgetful functor `AΣ → Pos(E)` creates finite coproducts
  (`Admitted.posCreatesBinaryCoproducts`, `Admitted.posCreatesInitial`), and `AΣ` has them
  (`Admitted.posAlgebra_hasFiniteCoproducts`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality
open IndexedLogic InternalLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

omit [MonoidalClosed C] in
/-- A preorder isomorphic to a poset is a poset. -/
theorem OmegaCat.IsSeparated.of_iso {P Q : OmegaCat ρ} (h : P.IsSeparated) (e : P ≅ Q) :
    Q.IsSeparated := fun T x y hxy hyx => by
  have k := congrArg (· ≫ e.hom.arrow) (h (e.inv.map_rel hxy) (e.inv.map_rel hyx))
  have he : e.inv.arrow ≫ e.hom.arrow = 𝟙 Q.carrier :=
    congrArg OmegaFunctor.arrow e.inv_hom_id
  simpa only [Category.assoc, he, Category.comp_id] using k

namespace IdealSubmonad.Pos

variable [HasFiniteCoproducts C]

/-- **The disjoint sum of two posets.** -/
abbrev sum (P Q : Pos ρ) : Pos ρ :=
  ⟨OmegaCat.sum P.obj Q.obj, (sum_isDisjointSum P.obj Q.obj).separated P.property Q.property⟩

/-- The sum of two monotone maps of posets. -/
abbrev sumMap {P Q P' Q' : Pos ρ} (f : P ⟶ P') (g : Q ⟶ Q') : sum P Q ⟶ sum P' Q' :=
  ObjectProperty.homMk (OmegaCat.sumMap f.hom g.hom)

variable (ρ) in
/-- **The empty poset.** -/
abbrev empty : Pos ρ :=
  ⟨OmegaCat.empty ρ, fun {_ _ _} h _ => (OmegaCat.discrete_relates ..).mp h⟩

/-- Posets are closed under binary coproducts of preorders. -/
instance closedUnderBinaryCoproducts :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (fun P : OmegaCat ρ => P.IsSeparated) (Discrete WalkingPair) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    exact ((sum_isDisjointSum _ _).separated (h.prop_diag_obj ⟨.left⟩)
      (h.prop_diag_obj ⟨.right⟩)).of_iso
        (IsColimit.coconePointsIsoOfNatIso (sum_isDisjointSum _ _).isColimit h.isColimit
          (diagramIsoPair h.diag).symm)

/-- Posets contain the initial preorder. -/
instance closedUnderInitial :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (fun P : OmegaCat ρ => P.IsSeparated) (Discrete PEmpty.{1}) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    exact (empty ρ).property.of_iso (IsColimit.coconePointsIsoOfNatIso
      (emptyIsInitial ρ) h.isColimit (Functor.emptyExt _ _))

end IdealSubmonad.Pos

namespace Admitted

open IdealSubmonad (Pos)
open IdealSubmonad.Pos (closedUnderBinaryCoproducts closedUnderInitial)

variable [HasFiniteCoproducts C] (hb : σ.Factors (Truth.bot ρ))

/-- **Lemma 34.7 on posets**: `J (P + Q) ≅ J P + J Q`. -/
def posSumIso (P Q : Pos ρ) : (submonad ρ σ).posMonad.obj (Pos.sum P Q) ≅
    Pos.sum ((submonad ρ σ).posMonad.obj P) ((submonad ρ σ).posMonad.obj Q) :=
  ObjectProperty.isoMk _ (sumIso hb P.obj Q.obj)

theorem posSumIso_natural {P Q P' Q' : Pos ρ} (f : P ⟶ P') (g : Q ⟶ Q') :
    (submonad ρ σ).posMonad.map (Pos.sumMap f g) ≫ (posSumIso hb P' Q').hom =
      (posSumIso hb P Q).hom ≫
        Pos.sumMap ((submonad ρ σ).posMonad.map f) ((submonad ρ σ).posMonad.map g) := by
  ext : 1; exact sumIso_natural hb f.hom g.hom

theorem posSumIso_unit (P Q : Pos ρ) :
    (submonad ρ σ).posMonad.η.app (Pos.sum P Q) ≫ (posSumIso hb P Q).hom =
      Pos.sumMap ((submonad ρ σ).posMonad.η.app P) ((submonad ρ σ).posMonad.η.app Q) := by
  ext : 1; exact sumIso_unit hb P.obj Q.obj

theorem posSumIso_mult (P Q : Pos ρ) :
    (submonad ρ σ).posMonad.μ.app (Pos.sum P Q) ≫ (posSumIso hb P Q).hom =
      (submonad ρ σ).posMonad.map (posSumIso hb P Q).hom ≫
        (posSumIso hb ((submonad ρ σ).posMonad.obj P) ((submonad ρ σ).posMonad.obj Q)).hom ≫
          Pos.sumMap ((submonad ρ σ).posMonad.μ.app P) ((submonad ρ σ).posMonad.μ.app Q) := by
  ext : 1; exact sumIso_mult hb P.obj Q.obj

variable (ρ σ) in
/-- **Lemma 34.7 on posets**: `J 0 ≅ 0`. -/
def posEmptyIso : (submonad ρ σ).posMonad.obj (Pos.empty ρ) ≅ Pos.empty ρ :=
  ObjectProperty.isoMk _ (emptyIso ρ σ)

theorem posEmptyIso_unit :
    (submonad ρ σ).posMonad.η.app (Pos.empty ρ) ≫ (posEmptyIso ρ σ).hom = 𝟙 _ := by
  ext : 1; exact emptyIso_unit

theorem posEmptyIso_mult :
    (submonad ρ σ).posMonad.μ.app (Pos.empty ρ) ≫ (posEmptyIso ρ σ).hom =
      (submonad ρ σ).posMonad.map (posEmptyIso ρ σ).hom ≫ (posEmptyIso ρ σ).hom := by
  ext : 1; exact emptyIso_mult

/-- Internal preorders have binary coproducts. -/
theorem hasBinaryCoproducts : HasBinaryCoproducts (OmegaCat ρ) :=
  have : ∀ P Q : OmegaCat ρ, HasColimit (pair P Q) := fun P Q =>
    ⟨_, (sum_isDisjointSum P Q).isColimit⟩
  hasBinaryCoproducts_of_hasColimit_pair _

/-- Internal preorders have an initial object. -/
theorem hasInitial : HasInitial (OmegaCat ρ) := (emptyIsInitial ρ).hasInitial

include hb in
/-- `J` preserves binary coproducts of internal posets. -/
theorem posPreservesBinaryCoproducts : PreservesColimitsOfShape (Discrete WalkingPair)
    (submonad ρ σ).posMonad.toFunctor := by
  have := hasBinaryCoproducts (ρ := ρ)
  have := preservesBinaryCoproducts (ρ := ρ) hb
  have : PreservesColimitsOfShape (Discrete WalkingPair)
      ((submonad ρ σ).posMonad.toFunctor ⋙ ObjectProperty.ι _) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete WalkingPair)
      (ObjectProperty.ι (fun P : OmegaCat ρ => P.IsSeparated) ⋙ (monad ρ σ).toFunctor))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- `J` preserves the empty poset. -/
theorem posPreservesInitial : PreservesColimitsOfShape (Discrete PEmpty.{1})
    (submonad ρ σ).posMonad.toFunctor := by
  have := hasInitial (ρ := ρ)
  have := preservesInitial (ρ := ρ) (σ := σ)
  have : PreservesColimitsOfShape (Discrete PEmpty.{1})
      ((submonad ρ σ).posMonad.toFunctor ⋙ ObjectProperty.ι _) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete PEmpty.{1})
      (ObjectProperty.ι (fun P : OmegaCat ρ => P.IsSeparated) ⋙ (monad ρ σ).toFunctor))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- **Lemma 34.7: the forgetful functor `AΣ → Pos(E)` creates binary coproducts.** -/
@[instance_reducible] def posCreatesBinaryCoproducts :
    CreatesColimitsOfShape (Discrete WalkingPair) (submonad ρ σ).posMonad.forget :=
  have := posPreservesBinaryCoproducts (ρ := ρ) hb
  Monad.forgetCreatesColimitsOfShape

variable (ρ σ) in
/-- **Lemma 34.7: the forgetful functor `AΣ → Pos(E)` creates the initial object.** -/
@[instance_reducible] def posCreatesInitial :
    CreatesColimitsOfShape (Discrete PEmpty.{1}) (submonad ρ σ).posMonad.forget :=
  have := posPreservesInitial (ρ := ρ) (σ := σ)
  Monad.forgetCreatesColimitsOfShape

include hb in
/-- **`AΣ` has finite coproducts**, for the algebras over internal posets. -/
theorem posAlgebra_hasFiniteCoproducts :
    HasFiniteCoproducts (submonad ρ σ).posMonad.Algebra := by
  have := algebra_hasFiniteCoproducts (ρ := ρ) hb
  exact ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence
    (submonad ρ σ).posAlgebraEquiv.functor⟩

end Admitted

end EffectiveDomainTheory
