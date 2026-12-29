import EffectiveDomainTheory.DomainTheory.SigmaConstants
import EffectiveDomainTheory.PartialFunctions.PointsObservations

/-!
# The observation structure is genuine input (Example 31.1)

*Example 31.1.* "The same underlying dcpo `Ω` carries different observation structures, and the
naturality square of Proposition 14.2 is not generally cartesian."

(i) On `Ω` take only the constant predicates with values in `Σ`. Finite meets and overt unions
remain constant, with values given by the corresponding operations in `Σ`, so this already is an
observation structure. Call the resulting effective dcpo `D₀`. Its evaluation is everywhere
`Σ`-valued, hence `Pt D₀ = Ω`. In contrast, the structure on `S` contains the identity predicate
and has `Pt S = Σ`. The identity predicate is not constant, as evaluation at bottom and top
shows. Thus the two selected structures are distinct.

(ii) For the terminal map `S → 1`, the lower pullback in the naturality square is
`Ω ×₁ Pt 1 ≅ Ω`, whereas its upper-left object is `Σ`. The inclusion `Σ ↪ Ω` is not an
isomorphism in `Eff` … Therefore the naturality square is not a pullback.

This file proves both parts for any dominance in a regular cartesian closed category, from a
nondegenerate global context (part (i)) and from `Σ ↪ Ω` not being invertible (part (ii)).
`ObservationExamplesEff` supplies both hypotheses in `Eff`.

* `ObservedDcpo.truthConstant`: `D₀`, the truth-value dcpo `Ω` with the `Σ`-constant
  observations; `ObservedDcpo.truthConstant_points`: `Pt D₀ = Ω`.
* `Truth.holdsPredicate_not_const`: the identity predicate `p ↦ p` is not constant.
* `ObservedDcpo.truthConstant_obs_ne`: the observation structures of `D₀` and `S` differ;
  `ObservedDcpo.truthConstant_points_ne`: so do their effective points once `Σ ≠ Ω`.
* `ObservedDcpo.not_isPullback_sierpinski`: the naturality square of `PtΣ` at `S → 1` is not a
  pullback.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Truth

/-- **Example 31.1(i)**: the identity predicate `p ↦ p` on `Ω` is not constant, as evaluation at
bottom and top shows. -/
theorem holdsPredicate_not_const (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ (Upper.constLocus σ (Truth.obj ρ)).Factors (holdsPredicate ρ) := by
  intro h
  have hc := ((Upper.factors_constLocus_iff (P := Truth.obj ρ) (Truth.bot ρ) _).mp h).2
    (𝟙 _) (Truth.top ρ)
  rw [mem_holdsPredicate, mem_holdsPredicate] at hc
  apply hnd
  refine (Truth.holds_bot (toUnit (𝟙_ C))).mp (hc.mp ?_)
  simpa only [Category.id_comp] using holds_top (ρ := ρ) (𝟙 _)

end Truth

namespace ObservedDcpo

open ObservedPreorder

variable (σ) in
/-- **Example 31.1(i)**: `D₀`, the truth-value dcpo `Ω` with only the `Σ`-constant predicates as
observations. -/
abbrev truthConstant (hD : IsDominance ρ σ) : ObservedDcpo ρ σ :=
  sigmaConstant σ hD (Truth.dcpo ρ) (Truth.bot ρ)

/-- **Example 31.1(i)**: evaluation on `D₀` is everywhere `Σ`-valued, hence `Pt D₀ = Ω`. -/
theorem truthConstant_points (hD : IsDominance ρ σ) :
    (underlying (truthConstant σ hD)).points = ⊤ :=
  sigmaConstant_points hD _ _

/-- **Example 31.1(i)**: the structure on `S` contains the identity predicate, the structure of
`D₀` does not, so the two selected structures are distinct. -/
theorem truthConstant_obs_ne (hD : IsDominance ρ σ) (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    (truthConstant σ hD).obs ≠ (sierpinski ρ σ).obs := by
  intro h
  have hm := holdsPredicate_mem (ρ := ρ) (σ := σ) (𝟙_ C)
  rw [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp, ← h] at hm
  exact Truth.holdsPredicate_not_const hnd hm

/-- **Example 31.1(i)**: `Pt D₀ = Ω` against `Pt S = Σ`: when `Σ ≠ Ω` the two structures also
have different effective points. -/
theorem truthConstant_points_ne (hD : IsDominance ρ σ) (hσ : σ ≠ ⊤) :
    (underlying (truthConstant σ hD)).points ≠ (underlying (sierpinski ρ σ)).points := by
  rw [truthConstant_points hD, sierpinski_points hD]
  exact fun h => hσ h.symm

/-- **Example 31.1(ii)**: if `Σ ↪ Ω` is not invertible, the naturality square
`PtΣ(S) → PtΣ(1)` over `S → 1` of Proposition 14.2 is not a pullback. The effective points of
`1` are all of `1`, so a pullback would make `Σ = PtΣ(S) ↪ Ω` invertible. -/
theorem not_isPullback_sierpinski (hD : IsDominance ρ σ) (hσ : ¬ IsIso σ.arrow) :
    ¬ IsPullback (pointsFunctor.map (toTerminal (sierpinski ρ σ))) (pts (sierpinski ρ σ)).arrow
      (pts (terminal (ρ := ρ) (σ := σ))).arrow (toTerminal (sierpinski ρ σ)).map.f.arrow := by
  intro h
  have : IsIso (pts (terminal (ρ := ρ) (σ := σ))).arrow :=
    isIso_of_isTerminal (pointsTerminalIsTerminal hD) isTerminalTensorUnit _
  have hs : IsIso (pts (sierpinski ρ σ)).arrow := h.isIso_snd_of_isIso
  rw [Subobject.isIso_arrow_iff_eq_top] at hs
  change (underlying (sierpinski ρ σ)).points = ⊤ at hs
  rw [sierpinski_points hD] at hs
  exact hσ ((Subobject.isIso_arrow_iff_eq_top σ).mpr hs)

end ObservedDcpo

end EffectiveDomainTheory
