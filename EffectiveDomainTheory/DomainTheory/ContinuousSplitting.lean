import EffectiveDomainTheory.DomainTheory.ObservedContinuous

/-!
# Continuous effective dcpos as splittings (Theorem 15.5(3))

`EffectiveDcpo.continuous_tfae` states condition (3) of Theorem 15.5 through a retraction
`D ⇄ T̂P` with deflationary composite. Here it is stated as in the manuscript: `D` is effectively
isomorphic to the splitting of a deflationary idempotent endomorphism of a free `T̂`-algebra.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.EffectiveDcpo

open CategoryTheory CategoryTheory.Limits
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : EffectiveDcpo ρ σ)

/-- `D` is effectively isomorphic to the splitting of a deflationary idempotent endomorphism of a
free `T̂`-algebra. -/
def IsDeflationarySplitting : Prop :=
  ∃ (P : ObservedPreorder ρ σ) (e : ObservedPreorder.completionMonad.free.obj P ⟶
      ObservedPreorder.completionMonad.free.obj P),
    e ≫ e = e ∧ e ≤ 𝟙 _ ∧ ∃ S : Splitting e, Nonempty (D ≅ S.obj)

/-- A continuous effective dcpo splits `⇓_D ∘ sup_D` on `T̂D`. -/
def approximationSplitting (h : Ideal.IsContinuous (dcpo D)) :
    Splitting (supremumMap D ≫ approximationMap D h) where
  obj := D
  inclusion := approximationMap D h
  project := supremumMap D
  split := approximation_retract D h
  idempotent := rfl

/-- **Theorem 15.5, (1) ⇔ (3)**. -/
theorem isContinuous_iff_isDeflationarySplitting :
    Ideal.IsContinuous (dcpo D) ↔ IsDeflationarySplitting D := by
  constructor
  · intro h
    refine ⟨D.A, supremumMap D ≫ approximationMap D h, ?_, approximation_deflationary D h,
      approximationSplitting D h, ⟨Iso.refl D⟩⟩
    rw [Category.assoc, ← Category.assoc (approximationMap D h), approximation_retract,
      Category.id_comp]
  · rintro ⟨P, e, _, _, S, ⟨i⟩⟩
    refine continuous_of_retract D (s := i.hom ≫ S.inclusion) (q := S.project ≫ i.inv) ?_
    rw [Category.assoc, S.split_assoc, i.hom_inv_id]

/-- **Theorem 15.5** (characterization of continuous effective dcpos), with (3) as the splitting of
a deflationary idempotent endomorphism of a free `T̂`-algebra. -/
theorem continuous_tfae_splitting : List.TFAE
    [Ideal.IsContinuous (dcpo D),
      ∃ t : D.A ⟶ (ObservedPreorder.completionMonad.free.obj D.A).A, IsAdjoint t.map D.a.map,
      IsDeflationarySplitting D] := by
  tfae_have 1 ↔ 2 := (continuous_tfae D).out 1 2
  tfae_have 1 ↔ 3 := isContinuous_iff_isDeflationarySplitting D
  tfae_finish

end EffectiveDomainTheory.EffectiveDcpo
