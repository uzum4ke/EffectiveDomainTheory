import EffectiveDomainTheory.Foundations.NumeralSearch
import EffectiveDomainTheory.PartialFunctions.DiscreteDecisions
import EffectiveDomainTheory.DomainTheory.LiftedObservations
import EffectiveDomainTheory.DomainTheory.LiftedDcpo

/-!
# Definedness has no effective decision (§32)

On a lifted domain `D⊥`, definedness is an observation (`Partial.top_plus_mem_observed`). When `D`
has a global element it has no complementary observation, and there is no effective map
`D⊥ → 2` deciding it: definedness distinguishes the bottom of `D⊥` from the total lift of the
element. Both statements are proved in every topos, with the conclusion that the context is
degenerate, and hold outright in `Eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Partial

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Upper

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : ObservedDcpo ρ σ)

/-- **§32**: a complement `V` of definedness on `D⊥` exists only in a degenerate context, when
`D` has a global element. -/
theorem degenerate_of_defined_complement (x : 𝟙_ C ⟶ D.dcpo.A.carrier)
    {V : Γ ⟶ (Upper.obj (observed D).dcpo.A).carrier}
    (hdisj : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (s : T ⟶ (observed D).dcpo.A.carrier),
      Upper.Mem (observed D).dcpo.A s ((toUnit T ≫ Upper.top D.dcpo.A) ≫ plus D.dcpo.A) →
        Upper.Mem (observed D).dcpo.A s (e ≫ V) → Truth.Degenerate ρ T)
    (hcover : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (s : T ⟶ (observed D).dcpo.A.carrier),
      Locally T (fun S d =>
        Upper.Mem (observed D).dcpo.A (d ≫ s)
            ((toUnit S ≫ Upper.top D.dcpo.A) ≫ plus D.dcpo.A) ∨
          Upper.Mem (observed D).dcpo.A (d ≫ s) (d ≫ e ≫ V))) :
    Truth.Degenerate ρ Γ := by
  refine Truth.Degenerate.of_locally
    ((hcover (𝟙 Γ) (toUnit Γ ≫ bot ρ D.dcpo.A.carrier)).map fun S d h => ?_)
  rcases h with h | h
  · obtain ⟨y, hy⟩ := (mem_top_plus (P := D.dcpo.A) _).mp h
    rw [← Category.assoc] at hy
    exact (bot_value _ y).mp hy
  · have hle := bot_relates D.dcpo.A
      ((toUnit S ≫ x) ≫ (omegaLift ρ D.dcpo.A.carrier).defined)
    have hV : Upper.Mem (observed D).dcpo.A
        ((toUnit S ≫ x) ≫ (omegaLift ρ D.dcpo.A.carrier).defined) (d ≫ V) := by
      rw [← Category.assoc, comp_toUnit, Category.id_comp] at h
      exact Upper.upper _ hle h
    exact hdisj d _ ((mem_top_plus (P := D.dcpo.A) _).mpr ⟨_, rfl⟩) hV

/-- **§32**: an effective decision `D⊥ → 2` of definedness exists only over a degenerate topos,
when `D` has a global element. -/
theorem degenerate_of_defined_decision (hD : IsDominance ρ σ) (x : 𝟙_ C ⟶ D.dcpo.A.carrier)
    (d : observed D ⟶ DiscreteDcpo.two σ hD)
    (hd : ∀ ⦃T : C⦄ (s : T ⟶ (observed D).dcpo.A.carrier),
      Truth.Holds ρ (s ≫ d.map.f.arrow ≫ (Truth.decidable ρ).arrow) ↔
        ∃ y : T ⟶ D.dcpo.A.carrier, s = y ≫ (omegaLift ρ D.dcpo.A.carrier).defined) :
    Truth.Degenerate ρ (𝟙_ C) := by
  have hle := bot_relates D.dcpo.A (x ≫ (omegaLift ρ D.dcpo.A.carrier).defined)
  have h : (toUnit (𝟙_ C) ≫ bot ρ D.dcpo.A.carrier) ≫ d.map.f.arrow =
      (x ≫ (omegaLift ρ D.dcpo.A.carrier).defined) ≫ d.map.f.arrow :=
    DiscreteDcpo.observed_isDiscrete hD (d.map.f.map_rel hle)
  have hx := (hd (x ≫ (omegaLift ρ D.dcpo.A.carrier).defined)).mpr ⟨x, rfl⟩
  rw [← Category.assoc, ← h, Category.assoc] at hx
  obtain ⟨y, hy⟩ := (hd _).mp hx
  exact (bot_value _ y).mp hy

end EffectiveDomainTheory.Partial
