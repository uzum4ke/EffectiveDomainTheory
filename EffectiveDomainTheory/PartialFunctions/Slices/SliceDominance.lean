import EffectiveDomainTheory.PartialFunctions.Slices.SliceClosed
import EffectiveDomainTheory.PartialFunctions.Slices.SliceNumerals
import EffectiveDomainTheory.PartialFunctions.Slices.SliceObservations
import EffectiveDomainTheory.Semidecidability.Rosolini

/-!
# The Rosolini dominance of a slice (Definition 3.5)

Definition 3.5 says that the Rosolini dominance of a slice is the pullback of `Σ`, since its
defining image factorization is stable under pullback. The slice `E/S` has the numerals `N × S`,
the bits `Bit × S` and its own exponentials, so it has its own finite-hit map
`h_S : (2ᴺ)_S → Ω_S`. A stream of the slice in the context `U → S` is a stream of `E` in the
context `U`, and both have the same hits (`Slice.lower_finiteHit`). Hence the image of `h_S` is
the pullback `S × Σ ↪ S × Ω` of the image `Σ` of `h` (`Slice.sigma_rosoliniImage`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Bit : C} (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C)

/-- The bits `Bit × S → S` of a slice. -/
abbrev bits (Bit S : C) : Over S := Over.mk (snd Bit S)

/-- The true bit of a slice: the pullback of the true bit. -/
def sliceTrue (T : Subobject Bit) (S : C) : Subobject (bits Bit S) := raise (pull (fst Bit S) T)

variable {S : C}

/-- Pairs of a numeral of `E/S` and an element of `U → S` are pairs of a numeral and an element
of `U`. -/
def numeralsTensorIso (U : Over S) : 𝒩.N ⊗ U.left ≅ ((numerals 𝒩 S).N ⊗ U).left where
  hom := pullback.lift (𝒩.N ◁ U.hom) (snd _ _) (whiskerLeft_snd _ _)
  inv := lift (pullback.fst (snd 𝒩.N S) U.hom ≫ fst _ _) (pullback.snd (snd 𝒩.N S) U.hom)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      rw [whiskerLeft_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      exact pullback.lift_snd _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
        exact congrArg (· ≫ fst 𝒩.N S) (Category.id_comp _).symm
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, ← pullback.condition]
        exact congrArg (· ≫ snd 𝒩.N S) (Category.id_comp _).symm
    · rw [Category.assoc, pullback.lift_snd, lift_snd]
      exact (Category.id_comp _).symm

theorem numeralsTensorIso_hom_snd (U : Over S) :
    (numeralsTensorIso 𝒩 U).hom ≫ (snd (numerals 𝒩 S).N U).left = snd 𝒩.N U.left :=
  pullback.lift_snd _ _ _

/-- **A stream of the slice and the stream it is in `E` have the same hits.** -/
theorem lower_finiteHit (T : Subobject Bit) (U : Over S)
    (b : (numerals 𝒩 S).N ⊗ U ⟶ bits Bit S) :
    letI := monoidalClosed ρ S
    lower ((rho ρ S).homEquiv (MonoidalClosed.curry b ≫
        finiteHit (rho ρ S) (numerals 𝒩 S).N (sliceTrue T S))) =
      ρ.homEquiv (MonoidalClosed.curry ((numeralsTensorIso 𝒩 U).hom ≫ b.left ≫ fst Bit S) ≫
        finiteHit ρ 𝒩.N T) := by
  let := monoidalClosed ρ S
  have h₁ : lower ((Subobject.pullback b).obj (sliceTrue T S)) = pull (b.left ≫ fst Bit S) T := by
    change lower (pull b (sliceTrue T S)) = _
    rw [lower_pull, sliceTrue, lower_raise]
    exact (Subobject.pullback_comp _ _ _).symm
  rw [finiteHit_in_context, MonoidalClosed.uncurry_curry, finiteHit_in_context,
    MonoidalClosed.uncurry_curry, lower_exists, h₁, ← numeralsTensorIso_hom_snd 𝒩 U,
    Subobject.exists_comp]
  congr 1
  change _ = (Subobject.«exists» (numeralsTensorIso 𝒩 U).hom).obj
    ((Subobject.pullback ((numeralsTensorIso 𝒩 U).hom ≫ b.left ≫ fst Bit S)).obj T)
  rw [Subobject.pullback_comp, exists_pullback_cover]

/-- **Definition 3.5, slices.** The Rosolini dominance of the slice `E/S`, which is the image of
its own finite-hit map, is the pullback `S × Σ ↪ S × Ω` of the Rosolini dominance of `E`. -/
theorem sigma_rosoliniImage (T : Subobject Bit) (S : C) :
    letI := monoidalClosed ρ S
    rosoliniImage (finiteHit (rho ρ S) (numerals 𝒩 S).N (sliceTrue T S)) =
      sigma (rosoliniImage (finiteHit ρ 𝒩.N T)) S := by
  let := monoidalClosed ρ S
  refine eq_of_holds fun X g => ?_
  have h₁ := admissible_iff_factors (rho ρ S)
    (rosoliniImage (finiteHit (rho ρ S) (numerals 𝒩 S).N (sliceTrue T S))) ((rho ρ S).homEquiv g)
  have h₂ := admissible_iff (ρ := ρ) (σ := rosoliniImage (finiteHit ρ 𝒩.N T)) ((rho ρ S).homEquiv g)
  rw [admissible_iff_factors, Equiv.symm_apply_apply] at h₂
  rw [Equiv.symm_apply_apply] at h₁
  rw [← h₁, h₂, admissible_iff_local_hit, admissible_iff_local_hit]
  constructor
  · rintro ⟨U, q, hq, a, ha⟩
    refine ⟨U.left, q.left, isRegularEpi_left q, _,
      (lower_finiteHit ρ 𝒩 T U (MonoidalClosed.uncurry a)).symm.trans ?_⟩
    rw [MonoidalClosed.curry_uncurry, ha]
    exact lower_pull q _
  · rintro ⟨U, q, hq, a, ha⟩
    let U' : Over S := Over.mk (q ≫ X.hom)
    let q' : U' ⟶ X := Over.homMk q
    have : IsRegularEpi q'.left := hq
    let b : (numerals 𝒩 S).N ⊗ U' ⟶ bits Bit S :=
      Over.homMk (lift ((numeralsTensorIso 𝒩 U').inv ≫ MonoidalClosed.uncurry a)
        ((numerals 𝒩 S).N ⊗ U').hom) (lift_snd _ _)
    have hb : (numeralsTensorIso 𝒩 U').hom ≫ b.left ≫ fst Bit S = MonoidalClosed.uncurry a := by
      change (numeralsTensorIso 𝒩 U').hom ≫ lift ((numeralsTensorIso 𝒩 U').inv ≫
        MonoidalClosed.uncurry a) ((numerals 𝒩 S).N ⊗ U').hom ≫ fst Bit S = _
      rw [lift_fst, Iso.hom_inv_id_assoc]
    refine ⟨U', q', isRegularEpi_of_left q', MonoidalClosed.curry b, ?_⟩
    apply (subobjectEquiv U').injective
    change lower _ = lower _
    rw [lower_finiteHit, hb, MonoidalClosed.curry_uncurry]
    exact ha.trans (lower_pull q' _).symm

end EffectiveDomainTheory.Slice
