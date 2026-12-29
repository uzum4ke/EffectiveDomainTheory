import EffectiveDomainTheory.DomainTheory.AdmittedUniversal
import EffectiveDomainTheory.DomainTheory.DiscreteObservations

/-!
# Discrete algebras of an ideal submonad

A selected ideal of a discrete poset is principal, so every object `N` with the discrete order
carries exactly one algebra structure (`IdealSubmonad.discreteAlgebra`,
`IdealSubmonad.discrete_structure_unique`), and every arrow out of `N` is an algebra map
(`IdealSubmonad.discreteDesc`). Computational algebras use these for the types of names and tokens
(Section 38), and the feedback of Section 34 uses them for discrete channels.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}

namespace IdealSubmonad

open OmegaCat

variable (D : IdealSubmonad ρ) (N : C) {Γ T : C}

/-- The supremum of a selected ideal of a discrete poset is its unique member. -/
def discreteSup : D.obj (discrete ρ N) ⟶ discrete ρ N :=
  D.incl (discrete ρ N) ≫ DiscreteDcpo.supHom ρ N

/-- The member of a selected ideal of a discrete poset. -/
theorem mem_discreteSup (I : Γ ⟶ (D.obj (discrete ρ N)).carrier) :
    D.Mem (discrete ρ N) (I ≫ (D.discreteSup N).arrow) I := by
  have h := DiscreteDcpo.sup_mem (I ≫ (D.locus (discrete ρ N)).arrow)
  rwa [Category.assoc] at h

theorem discreteSup_adjoint :
    OmegaFunctor.IsAdjoint (D.discreteSup N) (D.unit (discrete ρ N)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I y
  refine (discrete_relates ..).trans ((D.relates_iff ..).trans ?_).symm
  constructor
  · intro h
    have k := h (𝟙 T) (I ≫ (D.discreteSup N).arrow) (by
      rw [Category.id_comp]; exact D.mem_discreteSup N I)
    rw [Category.id_comp, D.mem_unit, discrete_relates] at k
    exact k
  · intro h U e a ha
    rw [← Category.assoc, D.mem_unit, discrete_relates, ← h, ← Category.assoc]
    exact DiscreteDcpo.eq_of_mem ha (D.mem_discreteSup N (e ≫ I))

/-- **A name object as a discrete algebra.** -/
def discreteAlgebra : D.Algebra :=
  D.algebraOfSup (D.discreteSup N) (DiscreteDcpo.discrete_separated ρ N) (D.discreteSup_adjoint N)

@[simp] theorem discreteAlgebra_A : (D.discreteAlgebra N).A = discrete ρ N := rfl

/-- **Every selected ideal of a discrete poset is principal.** -/
theorem discrete_principal (I : Γ ⟶ (D.obj (discrete ρ N)).carrier) :
    (I ≫ (D.discreteSup N).arrow) ≫ (D.unit (discrete ρ N)).arrow = I := by
  refine D.ext fun U e a => ?_
  rw [← Category.assoc, D.mem_unit, discrete_relates, ← Category.assoc]
  have h := D.mem_discreteSup N (e ≫ I)
  exact ⟨fun k => k ▸ h, fun k => DiscreteDcpo.eq_of_mem k h⟩

theorem discreteSup_unit : D.discreteSup N ≫ D.unit (discrete ρ N) = 𝟙 _ := by
  refine OmegaFunctor.ext ?_
  have h := D.discrete_principal N (𝟙 _)
  rwa [Category.id_comp] at h

/-- The algebra structure on a discrete poset is canonical. -/
theorem discrete_structure_unique (a : D.obj (discrete ρ N) ⟶ discrete ρ N)
    (h : D.unit (discrete ρ N) ≫ a = 𝟙 _) : a = D.discreteSup N := by
  rw [← Category.id_comp a, ← D.discreteSup_unit N, Category.assoc, h, Category.comp_id]

variable {N}

/-- Every arrow out of a name object is an algebra map from the discrete algebra. -/
def discreteDesc {X : D.Algebra} (g : N ⟶ X.A.carrier) : D.discreteAlgebra N ⟶ X where
  f := OmegaFunctor.ofArrow g fun T x y h => by
    rw [(discrete_relates ..).mp h]
    exact X.A.refl _
  h := by
    let f : discrete ρ N ⟶ X.A := OmegaFunctor.ofArrow g fun T x y h => by
      rw [(discrete_relates ..).mp h]
      exact X.A.refl _
    change D.map f ≫ X.a = D.discreteSup N ≫ f
    have hn : f ≫ D.unit X.A = D.unit (discrete ρ N) ≫ D.map f := D.monad.η.naturality f
    have hu : D.unit X.A ≫ X.a = 𝟙 _ := X.unit
    rw [← Category.id_comp (D.map f), ← D.discreteSup_unit N, Category.assoc, Category.assoc,
      ← Category.assoc (D.unit _), ← hn, Category.assoc, hu, Category.comp_id]

@[simp] theorem discreteDesc_arrow {X : D.Algebra} (g : N ⟶ X.A.carrier) :
    (D.discreteDesc g).f.arrow = g := rfl

end IdealSubmonad

end EffectiveDomainTheory
