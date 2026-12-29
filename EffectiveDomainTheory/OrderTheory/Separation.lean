import EffectiveDomainTheory.OrderTheory.Ideals
import EffectiveDomainTheory.OrderTheory.OmegaObjects

/-!
# Separated reflection of an Ω-category

The image of enriched Yoneda gives the effective quotient by mutually
true homs. Its order is induced by the hom-object of weights. This
construction works already with stable regular images.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.OmegaCat

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]
variable [CartesianMonoidalCategory C] [MonoidalClosed C] {Ω Γ : C}
variable {ρ : SubobjectRepresentableBy Ω} {P Q : OmegaCat ρ}

abbrev separatedImage (P : OmegaCat ρ) := imageSubobject (Ideal.yoneda P).arrow

/-- Separation is a subobject of the ideal Ω-category, not a quotient of
the externally visible preorder of global points. -/
abbrev separation (P : OmegaCat ρ) : OmegaCat ρ :=
  (Ideal.obj P).induced (separatedImage P).arrow

abbrev separationArrow (P : OmegaCat ρ) :
    P.carrier ⟶ (separation P).carrier := factorThruImageSubobject (Ideal.yoneda P).arrow

instance (P : OmegaCat ρ) : IsRegularEpi (separationArrow P) := by
  unfold separationArrow factorThruImageSubobject
  infer_instance

theorem separation_relates (P : OmegaCat ρ) (x y : Γ ⟶ P.carrier) :
    (separation P).relates (x ≫ separationArrow P) (y ≫ separationArrow P) ↔ P.relates x y := by
  rw [induced_relates]
  simp only [Category.assoc, separationArrow, imageSubobject_arrow_comp]
  exact Ideal.yoneda_fullyFaithful P x y

def separationFunctor (P : OmegaCat ρ) : P ⟶ separation P :=
  OmegaFunctor.ofArrow (separationArrow P) (by
    intro T x y h
    exact (separation_relates ..).mpr h)

theorem separation_separated (P : OmegaCat ρ) : (separation P).IsSeparated :=
  induced_separated (Ideal.separated P) (separatedImage P).arrow

theorem separation_kernel (P : OmegaCat ρ) (x y : Γ ⟶ P.carrier) :
    x ≫ separationArrow P = y ≫ separationArrow P ↔ P.relates x y ∧ P.relates y x := by
  constructor
  · intro h
    constructor
    · apply (separation_relates ..).mp
      rw [h]
      exact (separation P).refl _
    · apply (separation_relates ..).mp
      rw [h]
      exact (separation P).refl _
  · intro h
    exact separation_separated P ((separation_relates ..).mpr h.1) ((separation_relates ..).mpr h.2)

private theorem cover_on_pairs {X Y : C} (q : X ⟶ Y) [IsRegularEpi q] :
    IsRegularEpi (q ⊗ₘ q) := by
  have h₁ : IsRegularEpi (q ▷ X) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (firstProjection_pullback X q).flip (show IsRegularEpi q from inferInstance)
  have h₂ : IsRegularEpi (Y ◁ q) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (projection_pullback Y q).flip (show IsRegularEpi q from inferInstance)
  rw [tensorHom_def]
  infer_instance

/-- The separated reflection has the full universal property on Ω-functors. -/
theorem separation_universal (f : P ⟶ Q) (sep : Q.IsSeparated) :
    ∃! g : separation P ⟶ Q, separationFunctor P ≫ g = f := by
  let π := separationArrow P
  have h : pullback.fst π π ≫ f.arrow = pullback.snd π π ≫ f.arrow := by
    have he := (separation_kernel P (pullback.fst π π) (pullback.snd π π)).mp pullback.condition
    exact sep (f.map_rel he.1) (f.map_rel he.2)
  obtain ⟨g, hg, _⟩ := (descends_iff π f.arrow).mpr h
  let fn := OmegaFunctor.ofArrow g (by
    intro T x y hxy
    let := cover_on_pairs π
    let rep := localRepresentative (π ⊗ₘ π) (lift x y)
    let := rep.isRegularEpi
    let l := rep.representative ≫ fst P.carrier P.carrier
    let r := rep.representative ≫ snd P.carrier P.carrier
    have hl : l ≫ π = rep.cover ≫ x := by
      simpa only [l, Category.assoc, tensorHom_fst, lift_fst] using
        congrArg (· ≫ fst _ _) rep.comm
    have hr : r ≫ π = rep.cover ≫ y := by
      simpa only [r, Category.assoc, tensorHom_snd, lift_snd] using
        congrArg (· ≫ snd _ _) rep.comm
    have hp := (separation_relates P l r).mp
      (show (separation P).relates (l ≫ π) (r ≫ π) from hl.symm ▸ hr.symm ▸
        (separation P).reindex rep.cover hxy)
    apply Q.reflect rep.cover
    rw [← Category.assoc rep.cover x g, ← Category.assoc rep.cover y g, ← hl, ← hr,
      Category.assoc l π g, Category.assoc r π g, hg]
    exact f.map_rel hp)
  refine ⟨fn, OmegaFunctor.ext hg, ?_⟩
  intro g' hg'
  apply OmegaFunctor.ext
  apply (cancel_epi π).mp
  exact (congrArg OmegaFunctor.arrow hg').trans hg.symm

end EffectiveDomainTheory.OmegaCat
