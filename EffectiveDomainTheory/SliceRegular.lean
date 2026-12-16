import Mathlib.CategoryTheory.RegularCategory.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Slices of a regular category (§6.4.1)

The slice `E/S` of a regular category is regular. Finite limits are computed fibrewise, and a
map over `S` is a regular epimorphism exactly when its underlying map is one: the forgetful
functor `E/S → E` is a left adjoint and creates connected colimits. This is the first part of
the statement in §6.4.1 that the slices are again models of the ambient structure.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section

variable [HasFiniteLimits C] {S : C}

/-- A regular epimorphism over `S` has a regular epimorphic underlying map. -/
theorem isRegularEpi_left {X Y : Over S} (f : X ⟶ Y) [IsRegularEpi f] : IsRegularEpi f.left := by
  let h := IsRegularEpi.getStruct f
  exact ⟨⟨Cofork.IsColimit.regularEpi
    (isColimitCoforkMapOfIsColimit (Over.forget S) h.w h.isColimit)⟩⟩

omit [HasFiniteLimits C] in
/-- A map over `S` whose underlying map is a regular epimorphism is one over `S`. -/
theorem isRegularEpi_of_left {X Y : Over S} (f : X ⟶ Y) [IsRegularEpi f.left] :
    IsRegularEpi f := by
  let h := IsRegularEpi.getStruct f.left
  have hw : h.right ≫ X.hom = h.left ≫ X.hom := by
    rw [← Over.w f, reassoc_of% h.w]
  let W : Over S := Over.mk (h.left ≫ X.hom)
  let l : W ⟶ X := Over.homMk h.left
  let r : W ⟶ X := Over.homMk h.right hw
  have w : l ≫ f = r ≫ f := Over.OverMorphism.ext h.w
  exact ⟨⟨⟨W, l, r, w, isColimitOfIsColimitCoforkMap (Over.forget S) w h.isColimit⟩⟩⟩

theorem isRegularEpi_iff_left {X Y : Over S} (f : X ⟶ Y) :
    IsRegularEpi f ↔ IsRegularEpi f.left :=
  ⟨fun _ => isRegularEpi_left f, fun _ => isRegularEpi_of_left f⟩

end

variable [Regular C] {S : C}

/-- The slice of a regular category is regular. -/
instance regular : Regular (Over S) where
  hasCoequalizer_of_isKernelPair {X Y Z} {f} {g₁ g₂} h := by
    have hC : IsKernelPair f.left g₁.left g₂.left := (Over.forget S).map_isPullback h
    have : HasColimit (parallelPair ((parallelPair g₁ g₂ ⋙ Over.forget S).map
        WalkingParallelPairHom.left) ((parallelPair g₁ g₂ ⋙ Over.forget S).map
        WalkingParallelPairHom.right)) := Regular.hasCoequalizer_of_isKernelPair hC
    have : HasColimit (parallelPair g₁ g₂ ⋙ Over.forget S) :=
      hasColimit_of_iso (diagramIsoParallelPair (parallelPair g₁ g₂ ⋙ Over.forget S))
    exact hasColimit_of_created (parallelPair g₁ g₂) (Over.forget S)
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _} {_} {g} {_} {g'} sq hg => by
    have : IsRegularEpi g := hg
    have : IsRegularEpi g.left := isRegularEpi_left g
    have hC := (Over.forget S).map_isPullback sq
    have : IsRegularEpi g'.left :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback hC this
    exact isRegularEpi_of_left g'⟩

end EffectiveDomainTheory.Slice
