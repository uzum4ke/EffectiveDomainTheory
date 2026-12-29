import EffectiveDomainTheory.DomainTheory.AdmittedProducts
import EffectiveDomainTheory.DomainTheory.SubmonadAlgebras

/-!
# Finite products of submonad algebras (§12)

For an ideal submonad `D`, the product of two algebras is the product Ω-category, with the
supremum of a selected ideal `K` of `A × B` computed by its two lower-image projections,
`(a (D π₁ K), b (D π₂ K))`. The one-point Ω-category is the terminal algebra. These are the
cartesian products of `Alg(D)`; for `JΣ` they are the products of `AΣ` used in
Theorem 12.2.

When the submonad is closed under products of selected ideals (Lemma 12.1 for `JΣ`), the
supremum of `I × J` is `(a I, b J)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

namespace OmegaCat

variable {P Q R : OmegaCat ρ}

@[reassoc (attr := simp)] theorem pair_first (f : R ⟶ P) (g : R ⟶ Q) :
    pair f g ≫ P.first Q = f :=
  OmegaFunctor.ext (lift_fst _ _)

@[reassoc (attr := simp)] theorem pair_second (f : R ⟶ P) (g : R ⟶ Q) :
    pair f g ≫ P.second Q = g :=
  OmegaFunctor.ext (lift_snd _ _)

theorem product_hom_ext {f g : R ⟶ P.product Q} (h₁ : f ≫ P.first Q = g ≫ P.first Q)
    (h₂ : f ≫ P.second Q = g ≫ P.second Q) : f = g :=
  OmegaFunctor.ext (CartesianMonoidalCategory.hom_ext _ _
    (congrArg OmegaFunctor.arrow h₁) (congrArg OmegaFunctor.arrow h₂))

end OmegaCat

variable [MonoidalClosed C]

namespace IdealSubmonad

variable (D : IdealSubmonad ρ) {P Q : OmegaCat ρ}

/-! ## Suprema of lower images -/

/-- The lower image `D f (I)` has the same upper bounds as the family `f(p)`, `p ∈ I`. -/
theorem push_sup_le (X : D.Algebra) (f : P ⟶ X.A) (I : Γ ⟶ (D.obj P).carrier)
    (x : Γ ⟶ X.A.carrier) :
    X.A.relates (I ≫ (D.map f).arrow ≫ X.a.arrow) x ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
        D.Mem P p (e ≫ I) → X.A.relates (p ≫ f.arrow) (e ≫ x) := by
  rw [← Category.assoc I, D.algebra_sup_le]
  constructor
  · intro h T e p hp
    apply h e (p ≫ f.arrow)
    rw [← Category.assoc e]
    exact D.mem_map_of_mem f hp
  · intro h T e q hq
    rw [← Category.assoc e, D.mem_map] at hq
    obtain ⟨U, d, hd, p, hp, hqp⟩ := hq
    have := hd
    apply X.A.reflect d
    exact X.A.trans hqp (by
      simpa only [Category.assoc] using h (d ≫ e) p (by simpa only [Category.assoc] using hp))

/-- Preservation of the selected suprema, as an equality of upper bounds. -/
theorem preservesSup_iff {X Y : D.Algebra} (f : X.A ⟶ Y.A) :
    D.map f ≫ Y.a = X.a ≫ f ↔ ∀ ⦃T : C⦄ (I : T ⟶ (D.obj X.A).carrier) (z : T ⟶ Y.A.carrier),
      Y.A.relates (I ≫ X.a.arrow ≫ f.arrow) z ↔
        ∀ ⦃U : C⦄ (e : U ⟶ T) (p : U ⟶ X.A.carrier),
          D.Mem X.A p (e ≫ I) → Y.A.relates (p ≫ f.arrow) (e ≫ z) := by
  constructor
  · intro h T I z
    have he := congrArg (fun g : D.obj X.A ⟶ Y.A => I ≫ g.arrow) h
    simp only [arrow_comp] at he
    rw [← he]
    exact D.push_sup_le Y f I z
  · intro h
    apply OmegaFunctor.ext
    let l := (D.map f).arrow ≫ Y.a.arrow
    let r := X.a.arrow ≫ f.arrow
    change l = r
    have hr (z : (D.obj X.A).carrier ⟶ Y.A.carrier) : Y.A.relates r z ↔ Y.A.relates l z := by
      simpa only [Category.id_comp, Category.assoc] using
        (h (𝟙 (D.obj X.A).carrier) z).trans (D.push_sup_le Y f (𝟙 _) z).symm
    exact D.algebra_separated Y ((hr r).mp (Y.A.refl r)) ((hr l).mpr (Y.A.refl l))

/-! ## Binary products -/

/-- The supremum `K ↦ (a (D π₁ K), b (D π₂ K))`. -/
def productSup (X Y : D.Algebra) : D.obj (X.A.product Y.A) ⟶ X.A.product Y.A :=
  OmegaCat.pair (D.map (X.A.first Y.A) ≫ X.a) (D.map (X.A.second Y.A) ≫ Y.a)

theorem productSup_adj (X Y : D.Algebra) :
    IsAdjoint (D.productSup X Y) (D.unit (X.A.product Y.A)) := by
  apply (isAdjoint_iff ..).mpr
  intro T I x
  rw [OmegaCat.product_relates, D.relates_iff]
  have hp : (I ≫ (D.productSup X Y).arrow) ≫ fst X.A.carrier Y.A.carrier =
      I ≫ (D.map (X.A.first Y.A)).arrow ≫ X.a.arrow := by
    simp only [productSup, OmegaCat.pair, OmegaFunctor.ofArrow, Category.assoc, lift_fst,
      arrow_comp]
  have hq : (I ≫ (D.productSup X Y).arrow) ≫ snd X.A.carrier Y.A.carrier =
      I ≫ (D.map (X.A.second Y.A)).arrow ≫ Y.a.arrow := by
    simp only [productSup, OmegaCat.pair, OmegaFunctor.ofArrow, Category.assoc, lift_snd,
      arrow_comp]
  rw [hp, hq, D.push_sup_le, D.push_sup_le]
  constructor
  · rintro ⟨hl, hr⟩ U e p hp
    rw [← Category.assoc e, D.mem_unit, OmegaCat.product_relates]
    exact ⟨by simpa only [OmegaCat.first, OmegaFunctor.ofArrow, Category.assoc] using hl e p hp,
      by simpa only [OmegaCat.second, OmegaFunctor.ofArrow, Category.assoc] using hr e p hp⟩
  · intro h
    have hh {U : C} (e : U ⟶ T) (p : U ⟶ (X.A.product Y.A).carrier)
        (hp : D.Mem _ p (e ≫ I)) : (X.A.product Y.A).relates p (e ≫ x) :=
      (D.mem_unit _ p (e ≫ x)).mp (by simpa only [Category.assoc] using h e p hp)
    exact ⟨fun _ e p hp => by
      simpa only [OmegaCat.first, OmegaFunctor.ofArrow, Category.assoc] using
        ((OmegaCat.product_relates ..).mp (hh e p hp)).1,
      fun _ e p hp => by
        simpa only [OmegaCat.second, OmegaFunctor.ofArrow, Category.assoc] using
          ((OmegaCat.product_relates ..).mp (hh e p hp)).2⟩

/-- The product algebra. -/
def productAlgebra (X Y : D.Algebra) : D.Algebra :=
  D.algebraOfSup (D.productSup X Y)
    (OmegaCat.product_separated (D.algebra_separated X) (D.algebra_separated Y))
    (D.productSup_adj X Y)

@[simp] theorem productAlgebra_A (X Y : D.Algebra) :
    (D.productAlgebra X Y).A = X.A.product Y.A := rfl

@[simp] theorem productAlgebra_a (X Y : D.Algebra) :
    (D.productAlgebra X Y).a = D.productSup X Y := rfl

@[reassoc (attr := simp)] theorem productSup_first (X Y : D.Algebra) :
    D.productSup X Y ≫ X.A.first Y.A = D.map (X.A.first Y.A) ≫ X.a :=
  OmegaCat.pair_first ..

@[reassoc (attr := simp)] theorem productSup_second (X Y : D.Algebra) :
    D.productSup X Y ≫ X.A.second Y.A = D.map (X.A.second Y.A) ≫ Y.a :=
  OmegaCat.pair_second ..

def productFirst (X Y : D.Algebra) : D.productAlgebra X Y ⟶ X where
  f := X.A.first Y.A
  h := (D.productSup_first X Y).symm

def productSecond (X Y : D.Algebra) : D.productAlgebra X Y ⟶ Y where
  f := X.A.second Y.A
  h := (D.productSup_second X Y).symm

@[simp] theorem productFirst_f (X Y : D.Algebra) : (D.productFirst X Y).f = X.A.first Y.A := rfl

@[simp] theorem productSecond_f (X Y : D.Algebra) :
    (D.productSecond X Y).f = X.A.second Y.A := rfl

/-- The pairing of two algebra maps preserves the selected suprema. -/
def productLift {B X Y : D.Algebra} (f : B ⟶ X) (g : B ⟶ Y) : B ⟶ D.productAlgebra X Y where
  f := OmegaCat.pair f.f g.f
  h := by
    have hf : D.map f.f ≫ X.a = B.a ≫ f.f := f.h
    have hg : D.map g.f ≫ Y.a = B.a ≫ g.f := g.h
    change D.map (OmegaCat.pair f.f g.f) ≫ D.productSup X Y = B.a ≫ OmegaCat.pair f.f g.f
    apply OmegaCat.product_hom_ext
    · rw [Category.assoc, productSup_first, ← Category.assoc, ← D.map_comp,
        OmegaCat.pair_first, hf, Category.assoc, OmegaCat.pair_first]
    · rw [Category.assoc, productSup_second, ← Category.assoc, ← D.map_comp,
        OmegaCat.pair_second, hg, Category.assoc, OmegaCat.pair_second]

@[simp] theorem productLift_f {B X Y : D.Algebra} (f : B ⟶ X) (g : B ⟶ Y) :
    (D.productLift f g).f = OmegaCat.pair f.f g.f := rfl

@[reassoc (attr := simp)] theorem productLift_first {B X Y : D.Algebra} (f : B ⟶ X)
    (g : B ⟶ Y) : D.productLift f g ≫ D.productFirst X Y = f :=
  Monad.Algebra.Hom.ext (OmegaCat.pair_first ..)

@[reassoc (attr := simp)] theorem productLift_second {B X Y : D.Algebra} (f : B ⟶ X)
    (g : B ⟶ Y) : D.productLift f g ≫ D.productSecond X Y = g :=
  Monad.Algebra.Hom.ext (OmegaCat.pair_second ..)

theorem product_hom_ext {B X Y : D.Algebra} {f g : B ⟶ D.productAlgebra X Y}
    (h₁ : f ≫ D.productFirst X Y = g ≫ D.productFirst X Y)
    (h₂ : f ≫ D.productSecond X Y = g ≫ D.productSecond X Y) : f = g :=
  Monad.Algebra.Hom.ext (OmegaCat.product_hom_ext
    (congrArg Monad.Algebra.Hom.f h₁) (congrArg Monad.Algebra.Hom.f h₂))

def productIsLimit (X Y : D.Algebra) :
    IsLimit (BinaryFan.mk (D.productFirst X Y) (D.productSecond X Y)) :=
  BinaryFan.isLimitMk (fun s => D.productLift s.fst s.snd)
    (fun s => D.productLift_first s.fst s.snd) (fun s => D.productLift_second s.fst s.snd)
    (fun s _ hl hr => D.product_hom_ext (hl.trans (D.productLift_first s.fst s.snd).symm)
      (hr.trans (D.productLift_second s.fst s.snd).symm))

/-! ## The terminal algebra -/

/-- The one-point algebra. -/
def terminalAlgebra : D.Algebra :=
  D.algebraOfSup
    (OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => OmegaCat.unitCategory_relates ..))
    (fun _ x y _ _ => isTerminalTensorUnit.hom_ext x y) (by
      apply (isAdjoint_iff ..).mpr
      intro T I x
      rw [D.relates_iff]
      simp only [← Category.assoc, D.mem_unit]
      exact ⟨fun _ _ _ _ _ => OmegaCat.unitCategory_relates .., fun _ =>
        OmegaCat.unitCategory_relates ..⟩)

def terminalIsTerminal : IsTerminal D.terminalAlgebra :=
  IsTerminal.ofUniqueHom
    (fun _ => { f := OmegaFunctor.ofArrow (toUnit _)
                  (fun _ _ _ _ => OmegaCat.unitCategory_relates ..)
                h := OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _) })
    (fun _ _ => Monad.Algebra.Hom.ext (OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)))

/-- The chosen finite products of `Alg(D)`. -/
abbrev algebraCartesian : CartesianMonoidalCategory D.Algebra :=
  .ofChosenFiniteProducts ⟨asEmptyCone D.terminalAlgebra, D.terminalIsTerminal⟩
    (fun X Y => ⟨BinaryFan.mk (D.productFirst X Y) (D.productSecond X Y),
      D.productIsLimit X Y⟩)

/-! ## Suprema of product ideals -/

variable {D}

@[reassoc (attr := simp)] theorem productArrow_map_first (h : D.HasProducts) (P Q : OmegaCat ρ) :
    productArrow h P Q ≫ (D.map (P.first Q)).arrow = fst _ _ := by
  have hh := congrArg OmegaFunctor.arrow (productIso h P Q).inv_hom_id
  have hh' := congrArg (· ≫ fst (D.obj P).carrier (D.obj Q).carrier) hh
  simpa only [productIso, productFunctor, OmegaCat.pair, OmegaFunctor.ofArrow, arrow_comp,
    Category.assoc, lift_fst, arrow_id, Category.id_comp] using hh'

@[reassoc (attr := simp)] theorem productArrow_map_second (h : D.HasProducts)
    (P Q : OmegaCat ρ) : productArrow h P Q ≫ (D.map (P.second Q)).arrow = snd _ _ := by
  have hh := congrArg OmegaFunctor.arrow (productIso h P Q).inv_hom_id
  have hh' := congrArg (· ≫ snd (D.obj P).carrier (D.obj Q).carrier) hh
  simpa only [productIso, productFunctor, OmegaCat.pair, OmegaFunctor.ofArrow, arrow_comp,
    Category.assoc, lift_snd, arrow_id, Category.id_comp] using hh'

/-- The supremum of `I × J` is `(a I, b J)`. -/
theorem productIdeal_sup (h : D.HasProducts) (X Y : D.Algebra) (I : Γ ⟶ (D.obj X.A).carrier)
    (J : Γ ⟶ (D.obj Y.A).carrier) :
    (lift I J ≫ productArrow h X.A Y.A) ≫ (D.productAlgebra X Y).a.arrow =
      lift (I ≫ X.a.arrow) (J ≫ Y.a.arrow) := by
  apply CartesianMonoidalCategory.hom_ext
  · have hf : (D.productSup X Y).arrow ≫ fst X.A.carrier Y.A.carrier =
        (D.map (X.A.first Y.A)).arrow ≫ X.a.arrow :=
      congrArg OmegaFunctor.arrow (D.productSup_first X Y)
    rw [productAlgebra_a, Category.assoc, hf]
    simp only [Category.assoc, productArrow_map_first_assoc, lift_fst_assoc, lift_fst]
  · have hf : (D.productSup X Y).arrow ≫ snd X.A.carrier Y.A.carrier =
        (D.map (X.A.second Y.A)).arrow ≫ Y.a.arrow :=
      congrArg OmegaFunctor.arrow (D.productSup_second X Y)
    rw [productAlgebra_a, Category.assoc, hf]
    simp only [Category.assoc, productArrow_map_second_assoc, lift_snd_assoc, lift_snd]

end IdealSubmonad

end EffectiveDomainTheory
