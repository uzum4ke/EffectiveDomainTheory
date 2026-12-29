import EffectiveDomainTheory.OrderTheory.Dcpo
import EffectiveDomainTheory.OrderTheory.OmegaObjects
import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Splitting a Scott idempotent by its fixed subobject -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}

structure AlgebraSplitting {D : Algebra ρ} (e : D ⟶ D) where
  obj : Algebra ρ
  inclusion : obj ⟶ D
  project : D ⟶ obj
  split : inclusion ≫ project = 𝟙 obj
  idempotent : project ≫ inclusion = e

attribute [reassoc] AlgebraSplitting.split AlgebraSplitting.idempotent

/-- The fixed carrier inherits its Ω-hom matrix, while its supremum is
included supremum followed by the idempotent's projection. -/
def splitFixed {D : Algebra ρ} (e : D ⟶ D) (he : e ≫ e = e) : AlgebraSplitting e := by
  let F := equalizerSubobject e.f.arrow (𝟙 D.A.carrier)
  let E := D.A.induced F.arrow
  let j : E ⟶ D.A := D.A.inductionMap F.arrow
  have he' : e.f.arrow ≫ e.f.arrow = e.f.arrow := by
    simpa only [Monad.Algebra.comp_f, OmegaFunctor.arrow_comp] using
      congrArg (fun a : D ⟶ D => a.f.arrow) he
  have hf : F.Factors e.f.arrow := by
    change (equalizerSubobject e.f.arrow (𝟙 D.A.carrier)).Factors e.f.arrow
    rw [equalizerSubobject_factors_iff, Category.comp_id]
    exact he'
  let q0 := F.factorThru e.f.arrow hf
  have hq : q0 ≫ F.arrow = e.f.arrow := Subobject.factorThru_arrow _ _ _
  let q : D.A ⟶ E := OmegaFunctor.ofArrow q0 (by
    intro T x y h
    apply (OmegaCat.induced_relates ..).mpr
    simpa only [Category.assoc, hq] using e.f.map_rel h)
  have hqe : q ≫ j = e.f := OmegaFunctor.ext hq
  have hfixed : F.arrow ≫ e.f.arrow = F.arrow := by
    have hs : F.Factors F.arrow := Subobject.factors_self F
    change (equalizerSubobject e.f.arrow (𝟙 D.A.carrier)).Factors F.arrow at hs
    rwa [equalizerSubobject_factors_iff, Category.comp_id] at hs
  have hje : j ≫ e.f = j := OmegaFunctor.ext hfixed
  have hjq : j ≫ q = 𝟙 E := by
    apply OmegaFunctor.ext
    apply (cancel_mono F.arrow).mp
    change (F.arrow ≫ q0) ≫ F.arrow = (𝟙 _) ≫ F.arrow
    rw [Category.assoc, hq, hfixed, Category.id_comp]
  let T := completionMonad (ρ := ρ)
  let a : obj E ⟶ E := T.map j ≫ D.a ≫ q
  have ha : yoneda E ≫ a = 𝟙 E := by
    have nat := (completionMonad (ρ := ρ)).η.naturality j
    change j ≫ yoneda D.A = yoneda E ≫ completionFunctor.map j at nat
    dsimp only [a]
    rw [← Category.assoc, ← nat, Category.assoc, D.unit_assoc, hjq]
  let S := algebraOfSup a (retract_yoneda_recognition a ha).1 (retract_yoneda_recognition a ha).2
  have hj : T.map j ≫ D.a = a ≫ j := by
    have hm : T.map j ≫ T.map e.f = T.map j := by
      rw [← CategoryTheory.Functor.map_comp, hje]
    change T.map j ≫ D.a = (T.map j ≫ D.a ≫ q) ≫ j
    rw [Category.assoc, Category.assoc, hqe, ← e.h, ← Category.assoc, hm]
  have hq' : T.map q ≫ a = D.a ≫ q := by
    have hm : T.map q ≫ T.map j = T.map e.f := by
      rw [← CategoryTheory.Functor.map_comp, hqe]
    have heq : e.f ≫ q = q := by rw [← hqe, Category.assoc, hjq, Category.comp_id]
    change T.map q ≫ T.map j ≫ D.a ≫ q = D.a ≫ q
    rw [← Category.assoc (T.map q), hm, ← Category.assoc (T.map e.f), e.h, Category.assoc, heq]
  exact ⟨S, ⟨j, hj⟩, ⟨q, hq'⟩, Monad.Algebra.Hom.ext hjq, Monad.Algebra.Hom.ext hqe⟩

instance : IsIdempotentComplete (Algebra ρ) where
  idempotents_split _ e he :=
    let s := splitFixed e he
    ⟨s.obj, s.inclusion, s.project, s.split, s.idempotent⟩

end EffectiveDomainTheory.Ideal
