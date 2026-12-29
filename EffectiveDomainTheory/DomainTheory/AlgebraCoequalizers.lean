import EffectiveDomainTheory.DomainTheory.ObservedAlgebraic
import EffectiveDomainTheory.DomainTheory.AdmittedIdeals
import Mathlib.CategoryTheory.Monad.Coequalizer

/-!
# The canonical algebraic coequalizer (Proposition 16.5)

Every `T̂`-algebra `(D, a)` is the reflexive coequalizer in `EDcpo_Σ` of
`µ_D, T̂a : T̂T̂D ⇉ T̂D`, by `a : T̂D → D`. The common section is `T̂ y_D`, and both source
objects are free, hence algebraic (Theorem 15.1). Every `JΣ`-algebra likewise has the
canonical reflexive coequalizer `JΣJΣA ⇉ JΣA → A` in `A_Σ`.

The proof is the same for either monad `M` with unit `η`. Let `h : M D → (E, b)` be an
algebra map with `h µ_D = h M a`, and put `f = h η_D`. Naturality and the monad laws give
`f a = h M a η_{MD} = h µ_D η_{MD} = h` and `b M f = b M h M η_D = h µ_D M η_D = h`, so `f` is
an algebra map, and it is the unique factorization since `a η_D = id`. Both arrows compose
with `M η_D` to the identity. This argument is Beck's coequalizer of free algebras, which we
use from Mathlib as categorical metalanguage; `beckCoequalizer_desc_f` records that its
factorization is the manuscript's `f = h η_D`.

The section `y_D` of `a` is only a map of observed preorders and need not be Scott continuous.
So the coequalizer neither forces a domain to be continuous nor describes a directed-cover
completion as a quotient of the ideal completion of its generators.
-/

noncomputable section

universe u v w₁ w₂

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits

section Generic

variable {𝒞 : Type w₁} [Category.{w₂} 𝒞] {T : Monad 𝒞} (X : T.Algebra)

/-- The factorization through the canonical coequalizer is `f = h η_D`. -/
theorem beckCoequalizer_desc_f
    (s : Cofork (Monad.FreeCoequalizer.topMap X) (Monad.FreeCoequalizer.bottomMap X)) :
    ((Monad.beckAlgebraCoequalizer X).desc s).f = T.η.app X.A ≫ s.π.f :=
  rfl

/-- `M η_D` is a section of `M a`. -/
theorem commonSection_topMap :
    (Monad.free T).map (T.η.app X.A) ≫ Monad.FreeCoequalizer.topMap X = 𝟙 _ := by
  rw [Monad.FreeCoequalizer.topMap, ← Functor.map_comp, X.unit]
  exact (Monad.free T).map_id _

/-- `M η_D` is a section of `µ_D`. -/
theorem commonSection_bottomMap :
    (Monad.free T).map (T.η.app X.A) ≫ Monad.FreeCoequalizer.bottomMap X = 𝟙 _ :=
  Monad.Algebra.Hom.ext (T.right_unit X.A)

end Generic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace EffectiveDcpo

variable (D : EffectiveDcpo ρ σ)

/-- **Proposition 16.5.** Every effective dcpo `(D, a)` is the coequalizer in `EDcpo_Σ` of
`µ_D, T̂a : T̂T̂D ⇉ T̂D`, by `a`. -/
def canonicalCoequalizer : IsColimit (Monad.beckAlgebraCofork D) :=
  Monad.beckAlgebraCoequalizer D

@[simp] theorem canonicalCoequalizer_π : (Monad.beckAlgebraCofork D).π.f = D.a := rfl

/-- Proposition 16.5: the pair is reflexive, with common section `T̂ y_D`. -/
instance : IsReflexivePair (Monad.FreeCoequalizer.topMap D) (Monad.FreeCoequalizer.bottomMap D) :=
  inferInstance

/-- Proposition 16.5: both source objects are algebraic. -/
theorem canonicalCoequalizer_algebraic :
    Ideal.IsAlgebraic (dcpo (ObservedPreorder.completionMonad.free.obj
        (ObservedPreorder.completionMonad.obj D.A))) ∧
      Ideal.IsAlgebraic (dcpo (ObservedPreorder.completionMonad.free.obj D.A)) :=
  ⟨isAlgebraic_free _, isAlgebraic_free _⟩

end EffectiveDcpo

namespace Admitted

variable (A : (Admitted.monad ρ σ).Algebra)

/-- **Proposition 16.5** for `JΣ`: every `JΣ`-algebra is the reflexive coequalizer
`JΣJΣA ⇉ JΣA → A` in `A_Σ`. -/
def canonicalCoequalizer : IsColimit (Monad.beckAlgebraCofork A) :=
  Monad.beckAlgebraCoequalizer A

instance : IsReflexivePair (Monad.FreeCoequalizer.topMap A) (Monad.FreeCoequalizer.bottomMap A) :=
  inferInstance

end Admitted

end EffectiveDomainTheory
