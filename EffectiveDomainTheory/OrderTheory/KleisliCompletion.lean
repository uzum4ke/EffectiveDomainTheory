import EffectiveDomainTheory.OrderTheory.Dcpo
import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# The free embedding of the ideal Kleisli category

A Kleisli map extends to the unique Scott map between free completions.
Its matrix composes by distributor convolution, with the variance
fixed in §7.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {P Q : OmegaCat ρ}

theorem map_mul_eq_extend (f : P ⟶ obj Q) :
    (completionMonad (ρ := ρ)).map (X := P) (Y := obj Q) f ≫
      (completionMonad (ρ := ρ)).μ.app Q = extend f := by
  change extend (f ≫ yoneda (obj Q)) ≫ extend (𝟙 (obj Q)) = extend f
  rw [extend_assoc, Category.assoc, yoneda_extend, Category.comp_id]

private theorem freeRestrict_eq {D : Algebra ρ} (g : completionMonad.free.obj P ⟶ D) :
    freeHomOrderIso P D g = yoneda P ≫ g.f := by
  change (completionMonad (ρ := ρ)).adj.homEquiv P D g = _
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private theorem freeExtend_eq {D : Algebra ρ} (f : P ⟶ D.A) :
    ((freeHomOrderIso P D).symm f).f = (completionMonad (ρ := ρ)).map f ≫ D.a := by
  change (((completionMonad (ρ := ρ)).adj.homEquiv P D).symm f).f = _
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

def extendScott (f : P ⟶ obj Q) :
    completionMonad.free.obj P ⟶ completionMonad.free.obj Q :=
  (freeHomOrderIso P (completionMonad.free.obj Q)).symm f

@[simp] theorem extendScott_f (f : P ⟶ obj Q) : (extendScott f).f = extend f :=
  (freeExtend_eq (D := completionMonad.free.obj Q) f).trans (map_mul_eq_extend f)

abbrev KleisliCategory (ρ : SubobjectRepresentableBy Ω) :=
  Kleisli (completionMonad (ρ := ρ))

theorem kleisli_comp {A B D : KleisliCategory ρ} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).of = f.of ≫ extend g.of := by
  change f.of ≫ ((completionMonad (ρ := ρ)).map (X := B.of) (Y := obj D.of) g.of ≫
    (completionMonad (ρ := ρ)).μ.app D.of) = _
  exact congrArg (f.of ≫ ·) (map_mul_eq_extend g.of)

theorem kleisli_convolution {A B D : KleisliCategory ρ} (f : A ⟶ B) (g : B ⟶ D) :
    kleisliMatrix (f ≫ g).of = (kleisliMatrix f.of).comp (kleisliMatrix g.of) := by
  rw [kleisli_comp, kleisliMatrix_comp]

def kleisliToFree : KleisliCategory ρ ⥤ Algebra ρ where
  obj A := completionMonad.free.obj A.of
  map f := extendScott f.of
  map_id P := by
    apply Monad.Algebra.Hom.ext
    change (extendScott (yoneda P.of)).f = 𝟙 _
    rw [extendScott_f, extend_yoneda]
    rfl
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    change (extendScott (f ≫ g).of).f = (extendScott f.of).f ≫ (extendScott g.of).f
    rw [kleisli_comp, extendScott_f, extendScott_f, extendScott_f, extend_assoc]

theorem extend_restrict (g : completionMonad.free.obj P ⟶ completionMonad.free.obj Q) :
    extend (yoneda P ≫ g.f) = g.f := by
  have h := (freeHomOrderIso P (completionMonad.free.obj Q)).symm_apply_apply g
  rw [freeRestrict_eq] at h
  exact (extendScott_f _).symm.trans (congrArg Monad.Algebra.Hom.f h)

def kleisliToFree_fullyFaithful : (kleisliToFree (ρ := ρ)).FullyFaithful where
  preimage g := ⟨yoneda _ ≫ g.f⟩
  map_preimage g := Monad.Algebra.Hom.ext ((extendScott_f _).trans (extend_restrict g))
  preimage_map f := by
    apply Kleisli.hom_ext
    change yoneda _ ≫ (extendScott f.of).f = f.of
    rw [extendScott_f, yoneda_extend]

instance {A B : KleisliCategory ρ} : Preorder (A ⟶ B) where
  le f g := f.of ≤ g.of
  le_refl f := le_rfl (a := f.of)
  le_trans _ _ _ h k := le_trans h k

theorem kleisliToFree_order {A B : KleisliCategory ρ} (f g : A ⟶ B) :
    kleisliToFree.map f ≤ kleisliToFree.map g ↔ f ≤ g := by
  change (extendScott f.of).f ≤ (extendScott g.of).f ↔ f.of ≤ g.of
  simp only [extendScott_f]
  refine ⟨fun h => ?_, extend_mono⟩
  have h' := OmegaFunctor.comp_mono (le_rfl (a := yoneda A.of)) h
  change yoneda A.of ≫ extend f.of ≤ yoneda A.of ≫ extend g.of at h'
  simpa only [yoneda_extend] using h'

end EffectiveDomainTheory.Ideal
