import EffectiveDomainTheory.PartialFunctions.Slices.SliceSubobjects

/-!
# The slice subobject classifier and slice dominance (§33.2)

In `E/S` the subobject classifier is the projection `S × Ω → S`: a map over `S` into it is a
map into `Ω`, which classifies a subobject of the underlying object, hence a subobject over
`S`. The slice dominance is `S × Σ ↪ S × Ω`. A subobject over `S` is `Σ_S`-admissible exactly
when its underlying subobject is `Σ`-admissible, so `Σ_S` is again a dominance.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C] {S : C}
variable {Ω : C}

variable (Ω) in
/-- The slice classifier `S × Ω → S`. -/
abbrev omega (S : C) : Over S := Over.mk (fst S Ω)

/-- Maps over `S` into `S × Ω` are maps into `Ω`. -/
def toOmegaEquiv (X : Over S) : (X ⟶ omega Ω S) ≃ (X.left ⟶ Ω) where
  toFun g := g.left ≫ snd S Ω
  invFun h := Over.homMk (lift X.hom h) (lift_fst _ _)
  left_inv g := Over.OverMorphism.ext (CartesianMonoidalCategory.hom_ext _ _
    (by change lift X.hom (g.left ≫ snd S Ω) ≫ fst S Ω = g.left ≫ fst S Ω
        rw [lift_fst]; exact (Over.w g).symm)
    (by change lift X.hom (g.left ≫ snd S Ω) ≫ snd S Ω = g.left ≫ snd S Ω
        rw [lift_snd]))
  right_inv h := lift_snd _ _

omit [Regular C] in
@[simp] theorem toOmegaEquiv_apply {X : Over S} (g : X ⟶ omega Ω S) :
    toOmegaEquiv X g = g.left ≫ snd S Ω := rfl

omit [Regular C] in
@[simp] theorem toOmegaEquiv_symm_left {X : Over S} (h : X.left ⟶ Ω) :
    ((toOmegaEquiv X).symm h).left = lift X.hom h := rfl

omit [Regular C] in
theorem toOmegaEquiv_comp {X Y : Over S} (f : X ⟶ Y) (g : Y ⟶ omega Ω S) :
    toOmegaEquiv X (f ≫ g) = f.left ≫ toOmegaEquiv Y g := by
  simp only [toOmegaEquiv_apply, Over.comp_left, Category.assoc]

variable (ρ : SubobjectRepresentableBy Ω)

/-- The subobject classifier of `E/S`. -/
def rho (S : C) : SubobjectRepresentableBy (omega Ω S) where
  homEquiv {X} := (toOmegaEquiv X).trans (ρ.homEquiv.trans (subobjectEquiv X).symm.toEquiv)
  homEquiv_comp {X Y} f g := by
    change raise (ρ.homEquiv (toOmegaEquiv X (f ≫ g))) =
      pull f (raise (ρ.homEquiv (toOmegaEquiv Y g)))
    rw [toOmegaEquiv_comp, classified_comp]
    exact raise_pull f _

variable {ρ}

theorem rho_homEquiv {X : Over S} (g : X ⟶ omega Ω S) :
    (rho ρ S).homEquiv g = raise (ρ.homEquiv (g.left ≫ snd S Ω)) := rfl

theorem lower_rho_homEquiv {X : Over S} (g : X ⟶ omega Ω S) :
    lower ((rho ρ S).homEquiv g) = ρ.homEquiv (g.left ≫ snd S Ω) := by
  rw [rho_homEquiv, lower_raise]

theorem rho_homEquiv_symm_left {X : Over S} (D : Subobject X) :
    ((rho ρ S).homEquiv.symm D).left ≫ snd S Ω = ρ.homEquiv.symm (lower D) := by
  change toOmegaEquiv X ((toOmegaEquiv X).symm (ρ.homEquiv.symm (lower D))) = _
  rw [Equiv.apply_symm_apply]

theorem factors_rho_homEquiv {X Y : Over S} (g : X ⟶ omega Ω S) (f : Y ⟶ X) :
    ((rho ρ S).homEquiv g).Factors f ↔ (ρ.homEquiv (g.left ≫ snd S Ω)).Factors f.left := by
  rw [rho_homEquiv, factors_raise]

/-! ## Admissibility and the slice dominance -/

omit [Regular C] [CartesianMonoidalCategory C] in
/-- A subobject is admissible when its classifying map factors through the dominance. -/
theorem admissible_iff_factors [HasPullbacks C] (ρ : SubobjectRepresentableBy Ω)
    (σ : Subobject Ω) {X : C} (D : Subobject X) :
    Admissible ρ σ D ↔ σ.Factors (ρ.homEquiv.symm D) := by
  rw [admissible_iff_factor, factors_iff_arrow]

/-- The slice dominance `S × Σ ↪ S × Ω`. -/
def sigma (σ : Subobject Ω) (S : C) : Subobject (omega Ω S) :=
  raise (pull (snd S Ω) σ)

variable {σ : Subobject Ω}

theorem factors_sigma {X : Over S} (g : X ⟶ omega Ω S) :
    (sigma σ S).Factors g ↔ σ.Factors (g.left ≫ snd S Ω) := by
  rw [sigma, factors_raise, holds_pull]

/-- Admissibility over `S` is admissibility of the underlying subobject. -/
theorem admissible_iff {X : Over S} (D : Subobject X) :
    Admissible (rho ρ S) (sigma σ S) D ↔ Admissible ρ σ (lower D) := by
  rw [admissible_iff_factors, admissible_iff_factors, factors_sigma, rho_homEquiv_symm_left]

/-- The slice dominance is a dominance. -/
theorem isDominance (hD : IsDominance ρ σ) (S : C) :
    IsDominance (rho ρ S) (sigma σ S) where
  total X := by
    rw [admissible_iff, lower_top]
    exact hD.total X.left
  comp {U V X} m n _ _ hm hn := by
    rw [admissible_iff, lower_mk] at hm hn ⊢
    simpa only [Over.comp_left] using hD.comp m.left n.left hm hn

end EffectiveDomainTheory.Slice
