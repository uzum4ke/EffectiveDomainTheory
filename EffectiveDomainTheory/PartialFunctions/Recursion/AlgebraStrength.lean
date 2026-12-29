import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraSums
import EffectiveDomainTheory.PartialFunctions.Recursion.ElgotIteration
import EffectiveDomainTheory.DomainTheory.LiftedStrengthLaws
import EffectiveDomainTheory.DomainTheory.LiftedAlgebras
import EffectiveDomainTheory.DomainTheory.SubmonadExponentials

/-!
# Strength and parameterized copairing in computational algebras (§34.4)

The proof of Theorem 34.11 forms `Φ(f, a) = [η_Y, a]⋆ f` as an algebra morphism from Cartesian
closure, the lifted monad and the copairing of Lemma 34.7. This file supplies the ingredients.

* **Kleisli extension** in `AΣ` has the underlying arrow of Kleisli extension in `E`
  (`AlgebraLift.kleisliExt_arrow`).
* **Strength.** The strength `X × L_Σ Y → L_Σ(X × Y)` is an algebra morphism
  (`AlgebraLift.strength`). Let `I` be an admitted ideal of `X × L_Σ Y` whose supremum has a
  defined second coordinate. Then some member of `I` has a defined second coordinate, and by
  directedness such members are cofinal, so every upper bound of `st[I]` is defined and lies above
  the supremum (`AlgebraLift.strength_sup_le`). It is a tensorial strength of the lifted monad
  (`AlgebraLift.tensorialStrength`).
* **Copairing with a parameter.** Maps `P × Y → Z` and `P × X → Z` give `P × (Y + X) → Z`, by
  transposing, copairing and transposing back (`AlgebraLift.cases`, `AlgebraLift.lift_inl_cases`,
  `AlgebraLift.lift_inr_cases`).
* **The carrier of a sum** is the sum of the carriers (`AlgebraLift.split`,
  `AlgebraLift.desc_arrow`, `AlgebraLift.map_split`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ : C} {L : ∀ A : C, PartialMapClassifier ρ σ A}

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-- Two members of a selected ideal have an upper bound in it. -/
theorem mem_directed {P : OmegaCat ρ} {I : Γ ⟶ (D.obj P).carrier} {a b : Γ ⟶ P.carrier}
    (ha : D.Mem P a I) (hb : D.Mem P b I) : Locally Γ (fun T e => ∃ z : T ⟶ P.carrier,
      D.Mem P z (e ≫ I) ∧ P.relates (e ≫ a) z ∧ P.relates (e ≫ b) z) :=
  (Ideal.directed P ha hb).map fun _ _ ⟨z, hz, h⟩ =>
    ⟨z, by simpa only [Mem, Category.assoc] using hz, h⟩

end IdealSubmonad

namespace AlgebraLift

open Admitted IdealSubmonad Partial PartialMapClassifier
open PartialMapClassifier (bind bind_value unit_bind bind_unit)

variable (hD : IsDominance ρ σ) {X Y Z P X' Y' : (submonad ρ σ).Algebra}

/-! ## Kleisli extension -/

/-- Kleisli extension for the lifted monad is Kleisli extension of the underlying arrow. -/
theorem kleisliExt_arrow (g : X ⟶ (algebraMonad hD L).obj Y) :
    (kleisliExt (algebraMonad hD L) g).f.arrow = bind hD L g.f.arrow := by
  change (liftingFunctor hD L).map g.f.arrow ≫ bind hD L (𝟙 _) = _
  rw [FiniteReturns.map_bind, Category.comp_id]

theorem map_f_arrow (g : X ⟶ Y) :
    ((algebraMonad hD L).map g).f.arrow = (liftingFunctor hD L).map g.f.arrow := rfl

theorem eta_f_arrow (X : (submonad ρ σ).Algebra) :
    ((algebraMonad hD L).η.app X).f.arrow = (L X.A.carrier).defined := rfl

theorem comp_f_arrow (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).f.arrow = f.f.arrow ≫ g.f.arrow := rfl

/-! ## Strength -/

variable (L) in
/-- Strength is monotone for the order on partial elements. -/
def strengthFunctor (P Q : OmegaCat ρ) :
    P.product (Partial.obj L Q) ⟶ Partial.obj L (P.product Q) :=
  OmegaFunctor.ofArrow (PartialMapClassifier.strength L P.carrier Q.carrier) (by
    intro T u v h
    obtain ⟨h₁, h₂⟩ := (OmegaCat.product_relates _ _).mp h
    refine (Partial.relates_iff _ _).mpr fun S e w hw => ?_
    rw [← Category.assoc, strength_value] at hw
    obtain ⟨hw₁, hw₂⟩ := hw
    obtain ⟨y', hy', hyy⟩ := (Partial.relates_iff _ _).mp h₂ e (w ≫ snd _ _) (by
      rw [← Category.assoc]
      exact hw₂)
    refine ⟨lift ((e ≫ v) ≫ fst _ _) y', ?_, ?_⟩
    · rw [← Category.assoc, strength_value, lift_fst, lift_snd]
      exact ⟨rfl, by rw [Category.assoc]; exact hy'⟩
    · rw [OmegaCat.product_relates, lift_fst, lift_snd]
      refine ⟨?_, hyy⟩
      rw [← hw₁]
      simpa only [Category.assoc] using P.reindex e h₁)

@[simp] theorem strengthFunctor_arrow (P Q : OmegaCat ρ) :
    (strengthFunctor L P Q).arrow = PartialMapClassifier.strength L P.carrier Q.carrier := rfl

/-- Let the supremum of `I` have coordinates `w₁` and `η(w₂)`. Every upper bound of `st[I]` is
defined, with a value above `w`. -/
theorem strength_sup_le {I : Γ ⟶ ((submonad ρ σ).obj (X.A.product (Partial.obj L Y.A))).carrier}
    {w : Γ ⟶ X.A.carrier ⊗ Y.A.carrier} {z : Γ ⟶ (L (X.A.carrier ⊗ Y.A.carrier)).obj}
    (h₁ : (I ≫ ((submonad ρ σ).map (X.A.first (Partial.obj L Y.A))).arrow) ≫ X.a.arrow =
      w ≫ fst _ _)
    (h₂ : (I ≫ ((submonad ρ σ).map (X.A.second (Partial.obj L Y.A))).arrow) ≫
      ((algebraMonad hD L).obj Y).a.arrow = (w ≫ snd _ _) ≫ (L Y.A.carrier).defined)
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier ⊗ (L Y.A.carrier).obj),
      (submonad ρ σ).Mem (X.A.product (Partial.obj L Y.A)) p (e ≫ I) →
        (Partial.obj L (X.A.product Y.A)).relates
          (p ≫ PartialMapClassifier.strength L X.A.carrier Y.A.carrier) (e ≫ z)) :
    ∃ v : Γ ⟶ X.A.carrier ⊗ Y.A.carrier,
      z = v ≫ (L (X.A.carrier ⊗ Y.A.carrier)).defined ∧ (X.A.product Y.A).relates w v := by
  obtain ⟨hdef, K, hK, hwK⟩ := (algebraMonad_a_value hD L Y _ _).mp h₂
  -- the strength of a defined member is a value below `z`
  have val : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier ⊗ (L Y.A.carrier).obj)
      (y' : T ⟶ Y.A.carrier), (submonad ρ σ).Mem (X.A.product (Partial.obj L Y.A)) p (e ≫ I) →
      p ≫ snd _ _ = y' ≫ (L Y.A.carrier).defined →
      ∃ v : T ⟶ X.A.carrier ⊗ Y.A.carrier,
        e ≫ z = v ≫ (L (X.A.carrier ⊗ Y.A.carrier)).defined ∧
          (X.A.product Y.A).relates (lift (p ≫ fst _ _) y') v := by
    intro T e p y' hp hy
    have k := h e p hp
    have hst : p ≫ PartialMapClassifier.strength L X.A.carrier Y.A.carrier =
        lift (p ≫ fst _ _) y' ≫ (L (X.A.carrier ⊗ Y.A.carrier)).defined := by
      rw [strength_value, lift_fst, lift_snd]
      exact ⟨rfl, hy⟩
    rw [hst] at k
    exact (eta_relates_iff (L := L) (P := X.A.product Y.A) _ _).mp k
  -- a defined value below a second coordinate is below the value of a defined member
  have key : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (y : T ⟶ Y.A.carrier),
      (submonad ρ σ).Mem (Partial.obj L Y.A) (y ≫ (L Y.A.carrier).defined)
        (e ≫ I ≫ ((submonad ρ σ).map (X.A.second (Partial.obj L Y.A))).arrow) →
      Locally T (fun S d => ∃ (p : S ⟶ X.A.carrier ⊗ (L Y.A.carrier).obj)
        (y' : S ⟶ Y.A.carrier),
        (submonad ρ σ).Mem (X.A.product (Partial.obj L Y.A)) p ((d ≫ e) ≫ I) ∧
          p ≫ snd _ _ = y' ≫ (L Y.A.carrier).defined ∧ Y.A.relates (d ≫ y) y') := by
    intro T e y hy
    rw [← Category.assoc, (submonad ρ σ).mem_map] at hy
    refine hy.map fun S d ⟨p, hp, hyp⟩ => ?_
    have hyp' : (Partial.obj L Y.A).relates ((d ≫ y) ≫ (L Y.A.carrier).defined)
        (p ≫ snd X.A.carrier (L Y.A.carrier).obj) := by
      rw [Category.assoc]
      exact hyp
    obtain ⟨y', hy', hyy'⟩ := (eta_relates_iff _ _).mp hyp'
    exact ⟨p, y', by rw [Category.assoc]; exact hp, hy', hyy'⟩
  have hdef' : Locally Γ (fun S d => ∃ (p : S ⟶ X.A.carrier ⊗ (L Y.A.carrier).obj)
      (y' : S ⟶ Y.A.carrier),
      (submonad ρ σ).Mem (X.A.product (Partial.obj L Y.A)) p (d ≫ I) ∧
        p ≫ snd _ _ = y' ≫ (L Y.A.carrier).defined) := by
    refine hdef.bind fun T e ⟨y, hy⟩ => ?_
    exact (key e y hy).map fun S d ⟨p, y', hp, hpy, _⟩ => ⟨p, y', hp, hpy⟩
  obtain ⟨v, hv⟩ : ∃ v : Γ ⟶ X.A.carrier ⊗ Y.A.carrier,
      z = v ≫ (L (X.A.carrier ⊗ Y.A.carrier)).defined :=
    exists_value_of_locally (hdef'.map fun S d ⟨p, y', hp, hpy⟩ => by
      obtain ⟨v, hv, _⟩ := val d p y' hp hpy
      exact ⟨v, hv⟩)
  have below : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier ⊗ (L Y.A.carrier).obj)
      (y' : T ⟶ Y.A.carrier), (submonad ρ σ).Mem (X.A.product (Partial.obj L Y.A)) p (e ≫ I) →
      p ≫ snd _ _ = y' ≫ (L Y.A.carrier).defined →
      X.A.relates (p ≫ fst _ _) (e ≫ v ≫ fst _ _) ∧
        Y.A.relates y' (e ≫ v ≫ snd _ _) := by
    intro T e p y' hp hy
    obtain ⟨v', hv', hr⟩ := val e p y' hp hy
    have e' : v' = e ≫ v := value_unique (L := L) hv' (by rw [hv, Category.assoc])
    rw [e', OmegaCat.product_relates, lift_fst, lift_snd, Category.assoc, Category.assoc] at hr
    exact hr
  refine ⟨v, hv, (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩⟩
  · -- over a cover there is a defined member, and the members above it are cofinal
    obtain ⟨Γ', c, hc, q, y₀, hq, hqy⟩ := hdef'
    have := hc
    apply X.A.reflect c
    rw [← h₁, ← Category.assoc c, (submonad ρ σ).algebra_sup_le]
    intro T e p₁ hp₁
    rw [← Category.assoc c, ← Category.assoc e, (submonad ρ σ).mem_map] at hp₁
    obtain ⟨S, d, hd, p, hp, hp₁p⟩ := hp₁
    have := hd
    apply X.A.reflect d
    have hq' := (submonad ρ σ).mem_reindex hq (d ≫ e)
    obtain ⟨S', d', hd', r, hr, hpr, hqr⟩ := (submonad ρ σ).mem_directed
      (I := (d ≫ e) ≫ c ≫ I) (by simpa only [Category.assoc] using hp) hq'
    have := hd'
    apply X.A.reflect d'
    have hqr₂ := ((OmegaCat.product_relates _ _).mp hqr).2
    have e₂ : (d' ≫ (d ≫ e) ≫ q) ≫ snd X.A.carrier (L Y.A.carrier).obj =
        (d' ≫ (d ≫ e) ≫ y₀) ≫ (L Y.A.carrier).defined := by
      simp only [Category.assoc, hqy]
    rw [e₂] at hqr₂
    obtain ⟨y'', hy'', -⟩ := (eta_relates_iff _ _).mp hqr₂
    have k := (below (d' ≫ (d ≫ e) ≫ c) r y''
      (by simpa only [Category.assoc] using hr) hy'').1
    have k₀ := ((OmegaCat.product_relates _ _).mp hpr).1
    have k₁ : X.A.relates (d' ≫ d ≫ p₁) (d' ≫ p ≫ fst X.A.carrier (L Y.A.carrier).obj) :=
      X.A.reindex d' hp₁p
    have k₂ : X.A.relates (d' ≫ p ≫ fst X.A.carrier (L Y.A.carrier).obj) (r ≫ fst _ _) := by
      simpa only [Category.assoc] using k₀
    exact X.A.trans k₁ (X.A.trans k₂ (by simpa only [Category.assoc] using k))
  · rw [hwK, (submonad ρ σ).algebra_sup_le]
    intro T e a ha
    obtain ⟨S, d, hd, p, y', hp, hpy, hay⟩ := key e a ((hK e a).mp ha)
    have := hd
    apply Y.A.reflect d
    have k := (below (d ≫ e) p y' hp hpy).2
    exact Y.A.trans hay (by simpa only [Category.assoc] using k)

/-- Strength preserves the admitted suprema. -/
theorem strength_preservesSup (X Y : (submonad ρ σ).Algebra) :
    (submonad ρ σ).map (strengthFunctor L X.A Y.A) ≫
        ((algebraMonad hD L).obj ((submonad ρ σ).productAlgebra X Y)).a =
      ((submonad ρ σ).productAlgebra X ((algebraMonad hD L).obj Y)).a ≫
        strengthFunctor L X.A Y.A := by
  refine ((submonad ρ σ).preservesSup_iff
    (X := (submonad ρ σ).productAlgebra X ((algebraMonad hD L).obj Y))
    (Y := (algebraMonad hD L).obj ((submonad ρ σ).productAlgebra X Y))
    (strengthFunctor L X.A Y.A)).mpr fun T I z => ⟨fun h U e p hp => ?_, fun h => ?_⟩
  · have k := (strengthFunctor L X.A Y.A).map_rel ((submonad ρ σ).le_sup
      ((submonad ρ σ).productAlgebra X ((algebraMonad hD L).obj Y)) hp)
    refine ((algebraMonad hD L).obj ((submonad ρ σ).productAlgebra X Y)).A.trans k ?_
    have h' := ((algebraMonad hD L).obj ((submonad ρ σ).productAlgebra X Y)).A.reindex e h
    simpa only [Category.assoc] using h'
  · refine (Partial.relates_iff (L := L) (P := X.A.product Y.A) _ _).mpr fun S e w hw => ?_
    have hw' : ((e ≫ I) ≫ ((submonad ρ σ).productSup X ((algebraMonad hD L).obj Y)).arrow) ≫
        PartialMapClassifier.strength L X.A.carrier Y.A.carrier =
          w ≫ (L (X.A.carrier ⊗ Y.A.carrier)).defined := by
      simp only [Category.assoc]
      exact hw
    obtain ⟨hw₁, hw₂⟩ := (strength_value L _ _).mp hw'
    have e₁ := (submonad ρ σ).productSup_arrow_fst X ((algebraMonad hD L).obj Y)
    have e₂ := (submonad ρ σ).productSup_arrow_snd X ((algebraMonad hD L).obj Y)
    refine strength_sup_le hD (I := e ≫ I) (w := w) (z := e ≫ z) ?_ ?_ fun T d p hp => ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (fun t => (e ≫ I) ≫ t) e₁).symm.trans ?_)
      exact (Category.assoc _ _ _).symm.trans hw₁
    · refine (Category.assoc _ _ _).trans ((congrArg (fun t => (e ≫ I) ≫ t) e₂).symm.trans ?_)
      exact (Category.assoc _ _ _).symm.trans hw₂
    · have k := h (d ≫ e) p (by rw [Category.assoc]; exact hp)
      rw [Category.assoc] at k
      exact k

variable (L) in
/-- **The strength `X × L_Σ Y → L_Σ(X × Y)` is an algebra morphism.** -/
def strength (X Y : (submonad ρ σ).Algebra) :
    (submonad ρ σ).productAlgebra X ((algebraMonad hD L).obj Y) ⟶
      (algebraMonad hD L).obj ((submonad ρ σ).productAlgebra X Y) where
  f := strengthFunctor L X.A Y.A
  h := strength_preservesSup hD X Y

@[simp] theorem strength_f_arrow (X Y : (submonad ρ σ).Algebra) :
    (strength L hD X Y).f.arrow =
      PartialMapClassifier.strength L X.A.carrier Y.A.carrier := rfl

section Tensor

/-- The finite products of `AΣ`, chosen (Theorem 12.2). -/
local instance : CartesianMonoidalCategory (submonad ρ σ).Algebra := algebraCartesian ρ σ

/-- A morphism into a product is determined on carriers by its projections. -/
theorem tensor_arrow_ext {k : P ⟶ X ⊗ Y} {m : P.A.carrier ⟶ X.A.carrier ⊗ Y.A.carrier}
    (h₁ : (k ≫ fst X Y).f.arrow = m ≫ fst _ _) (h₂ : (k ≫ snd X Y).f.arrow = m ≫ snd _ _) :
    k.f.arrow = m :=
  CartesianMonoidalCategory.hom_ext (X := X.A.carrier) (Y := Y.A.carrier) k.f.arrow m h₁ h₂

theorem whiskerLeft_f_arrow (X : (submonad ρ σ).Algebra) (g : Y ⟶ Z) :
    (X ◁ g).f.arrow = X.A.carrier ◁ g.f.arrow :=
  tensor_arrow_ext (by rw [whiskerLeft_fst, whiskerLeft_fst]; rfl)
    (by rw [whiskerLeft_snd, whiskerLeft_snd]; rfl)

theorem tensorHom_f_arrow (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).f.arrow = f.f.arrow ⊗ₘ g.f.arrow :=
  tensor_arrow_ext (by rw [tensorHom_fst, tensorHom_fst]; rfl)
    (by rw [tensorHom_snd, tensorHom_snd]; rfl)

theorem associator_hom_f_arrow (X Y Z : (submonad ρ σ).Algebra) :
    (α_ X Y Z).hom.f.arrow = (α_ X.A.carrier Y.A.carrier Z.A.carrier).hom :=
  tensor_arrow_ext (by
      rw [associator_hom_fst]
      exact (associator_hom_fst X.A.carrier Y.A.carrier Z.A.carrier).symm)
    (tensor_arrow_ext (k := (α_ X Y Z).hom ≫ snd _ _)
      (by
        rw [Category.assoc (α_ X Y Z).hom, associator_hom_snd_fst]
        exact ((Category.assoc _ _ _).trans
          (associator_hom_snd_fst X.A.carrier Y.A.carrier Z.A.carrier)).symm)
      (by
        rw [Category.assoc (α_ X Y Z).hom, associator_hom_snd_snd]
        exact ((Category.assoc _ _ _).trans
          (associator_hom_snd_snd X.A.carrier Y.A.carrier Z.A.carrier)).symm))

variable (L) in
/-- **The lifted monad on `AΣ` is strong**, with the strength of `L_Σ`. -/
def tensorialStrength : TensorialStrength (algebraMonad hD L) where
  app X Y := strength L hD X Y
  natural f g := Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [comp_f_arrow, map_f_arrow, tensorHom_f_arrow]
    exact (liftingStrength hD L).natural f.f.arrow g.f.arrow))
  unitor Y := Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    rw [leftUnitor_hom, leftUnitor_hom]
    exact strength_map_snd hD L (𝟙_ C) Y.A.carrier))
  associator X Y Z := Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [comp_f_arrow, map_f_arrow, associator_hom_f_arrow, whiskerLeft_f_arrow]
    exact (liftingStrength hD L).associator X.A.carrier Y.A.carrier Z.A.carrier))
  unit X Y := Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [comp_f_arrow, whiskerLeft_f_arrow]
    exact (liftingStrength hD L).unit X.A.carrier Y.A.carrier))
  multiplication X Y := Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    simp only [comp_f_arrow, map_f_arrow, whiskerLeft_f_arrow]
    exact (liftingStrength hD L).multiplication X.A.carrier Y.A.carrier))

end Tensor

/-! ## Copairing with a parameter -/

section Cases

variable [HasBinaryCoproducts (submonad ρ σ).Algebra]

/-- The symmetry `X × Y → Y × X`. -/
def swap (X Y : (submonad ρ σ).Algebra) :
    (submonad ρ σ).productAlgebra X Y ⟶ (submonad ρ σ).productAlgebra Y X :=
  (submonad ρ σ).productLift ((submonad ρ σ).productSecond X Y)
    ((submonad ρ σ).productFirst X Y)

omit [HasBinaryCoproducts (submonad ρ σ).Algebra] in
theorem lift_swap (x : T ⟶ X.A.carrier) (y : T ⟶ Y.A.carrier) :
    lift x y ≫ (swap X Y).f.arrow = lift y x := by
  change lift x y ≫ lift (snd _ _) (fst _ _) = _
  rw [comp_lift, lift_fst, lift_snd]

/-- **Copairing with a parameter**: `a : P × Y → Z` and `b : P × X → Z` give
`P × (Y + X) → Z`, because `AΣ` is Cartesian closed. -/
def cases (a : (submonad ρ σ).productAlgebra P Y ⟶ Z)
    (b : (submonad ρ σ).productAlgebra P X ⟶ Z) :
    (submonad ρ σ).productAlgebra P (Y ⨿ X) ⟶ Z :=
  swap P (Y ⨿ X) ≫ uncurry (coprod.desc (curry (hasProducts σ) (swap Y P ≫ a))
    (curry (hasProducts σ) (swap X P ≫ b)))

variable (a : (submonad ρ σ).productAlgebra P Y ⟶ Z)
  (b : (submonad ρ σ).productAlgebra P X ⟶ Z)

theorem lift_cases (p : T ⟶ P.A.carrier) (s : T ⟶ (Y ⨿ X).A.carrier) :
    lift p s ≫ (cases a b).f.arrow = (submonad ρ σ).valueAt P Z
      (s ≫ (coprod.desc (curry (hasProducts σ) (swap Y P ≫ a))
        (curry (hasProducts σ) (swap X P ≫ b))).f.arrow) p := by
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (value_uncurry _ s p)
  exact congrArg (fun t => t ≫ (uncurry (coprod.desc (curry (hasProducts σ) (swap Y P ≫ a))
    (curry (hasProducts σ) (swap X P ≫ b)))).f.arrow) (lift_swap p s)

/-- The copairing on the left summand. -/
theorem lift_inl_cases (p : T ⟶ P.A.carrier) (y : T ⟶ Y.A.carrier) :
    lift p (y ≫ (coprod.inl : Y ⟶ Y ⨿ X).f.arrow) ≫ (cases a b).f.arrow =
      lift p y ≫ a.f.arrow := by
  have h := congrArg (fun m => y ≫ m.f.arrow) (coprod.inl_desc
    (curry (hasProducts σ) (swap Y P ≫ a)) (curry (hasProducts σ) (swap X P ≫ b)))
  rw [lift_cases, Category.assoc]
  refine (congrArg (fun t => (submonad ρ σ).valueAt P Z t p) h).trans ?_
  rw [value_curry]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun t => t ≫ a.f.arrow) (lift_swap y p)

/-- The copairing on the right summand. -/
theorem lift_inr_cases (p : T ⟶ P.A.carrier) (x : T ⟶ X.A.carrier) :
    lift p (x ≫ (coprod.inr : X ⟶ Y ⨿ X).f.arrow) ≫ (cases a b).f.arrow =
      lift p x ≫ b.f.arrow := by
  have h := congrArg (fun m => x ≫ m.f.arrow) (coprod.inr_desc
    (curry (hasProducts σ) (swap Y P ≫ a)) (curry (hasProducts σ) (swap X P ≫ b)))
  rw [lift_cases, Category.assoc]
  refine (congrArg (fun t => (submonad ρ σ).valueAt P Z t p) h).trans ?_
  rw [value_curry]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun t => t ≫ b.f.arrow) (lift_swap x p)

end Cases

/-! ## The carrier of a sum -/

section Split

variable [HasFiniteCoproducts C] [HasBinaryCoproducts (submonad ρ σ).Algebra]
variable (hb : σ.Factors (Truth.bot ρ))

include hb in
/-- The injections of a sum of algebras exhibit its carrier as a disjoint union (Lemma 34.7). -/
theorem coprod_isDisjointUnion (Y X : (submonad ρ σ).Algebra) : FiniteSums.IsDisjointUnion ρ
    (coprod.inl : Y ⟶ Y ⨿ X).f.arrow (coprod.inr : X ⟶ Y ⨿ X).f.arrow :=
  (isDisjointSum_of_isColimit hb Y X (coprodIsCoprod Y X)).union

/-- The carrier of `Y + X` is the sum of the carriers. -/
def split (Y X : (submonad ρ σ).Algebra) :
    (Y ⨿ X).A.carrier ⟶ Y.A.carrier ⨿ X.A.carrier :=
  ((coprod_isDisjointUnion hb Y X).exists_desc coprod.inl coprod.inr).choose

theorem inl_split (Y X : (submonad ρ σ).Algebra) :
    (coprod.inl : Y ⟶ Y ⨿ X).f.arrow ≫ split hb Y X = coprod.inl :=
  ((coprod_isDisjointUnion hb Y X).exists_desc coprod.inl coprod.inr).choose_spec.1

theorem inr_split (Y X : (submonad ρ σ).Algebra) :
    (coprod.inr : X ⟶ Y ⨿ X).f.arrow ≫ split hb Y X = coprod.inr :=
  ((coprod_isDisjointUnion hb Y X).exists_desc coprod.inl coprod.inr).choose_spec.2

/-- The isomorphism `|Y + X| ≅ |Y| + |X|`. -/
def splitIso (Y X : (submonad ρ σ).Algebra) :
    (Y ⨿ X).A.carrier ≅ Y.A.carrier ⨿ X.A.carrier where
  hom := split hb Y X
  inv := coprod.desc (coprod.inl : Y ⟶ Y ⨿ X).f.arrow (coprod.inr : X ⟶ Y ⨿ X).f.arrow
  hom_inv_id := (coprod_isDisjointUnion hb Y X).hom_ext
    (by rw [← Category.assoc, inl_split, coprod.inl_desc, Category.comp_id])
    (by rw [← Category.assoc, inr_split, coprod.inr_desc, Category.comp_id])
  inv_hom_id := coprod.hom_ext
    (by rw [← Category.assoc, coprod.inl_desc, inl_split, Category.comp_id])
    (by rw [← Category.assoc, coprod.inr_desc, inr_split, Category.comp_id])

@[simp] theorem splitIso_hom (Y X : (submonad ρ σ).Algebra) :
    (splitIso hb Y X).hom = split hb Y X := rfl

/-- The underlying arrow of a copairing. -/
theorem desc_arrow (a : Y ⟶ Z) (b : X ⟶ Z) :
    (coprod.desc a b).f.arrow = split hb Y X ≫ coprod.desc a.f.arrow b.f.arrow := by
  refine (coprod_isDisjointUnion hb Y X).hom_ext ?_ ?_
  · rw [← Category.assoc, inl_split, coprod.inl_desc, ← comp_f_arrow, coprod.inl_desc]
  · rw [← Category.assoc, inr_split, coprod.inr_desc, ← comp_f_arrow, coprod.inr_desc]

/-- The underlying arrow of a sum of morphisms. -/
theorem map_split (a : Y ⟶ Y') (b : X ⟶ X') :
    (coprod.map a b).f.arrow ≫ split hb Y' X' =
      split hb Y X ≫ coprod.map a.f.arrow b.f.arrow := by
  refine (coprod_isDisjointUnion hb Y X).hom_ext ?_ ?_
  · rw [← Category.assoc, ← comp_f_arrow, coprod.inl_map, comp_f_arrow, Category.assoc, inl_split,
      ← Category.assoc, inl_split, coprod.inl_map]
  · rw [← Category.assoc, ← comp_f_arrow, coprod.inr_map, comp_f_arrow, Category.assoc, inr_split,
      ← Category.assoc, inr_split, coprod.inr_map]

end Split

end AlgebraLift

end EffectiveDomainTheory
