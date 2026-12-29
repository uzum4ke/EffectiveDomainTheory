import EffectiveDomainTheory.EffectiveToposModel
import EffectiveDomainTheory.CompactAlgebras
import EffectiveDomainTheory.DoctrineExponentials
import EffectiveDomainTheory.AdmittedUniversal

/-!
# Computational algebras in the effective topos (Part III, the instance)

The constructions of Part III need only a subobject `Σ ↪ Ω`. In the effective topos `Σ` is
the object of semidecidable truth values, so `JΣ` is the monad of admitted ideals and
`AΣ = Alg(JΣ)` is the category of computational domains. Its cartesian closed structure
is the one of Theorem 12.2, discharged by Lemma 12.1.
-/

noncomputable section

universe u

namespace EffectiveDomainTheory.EffectiveToposModel

open EffectiveTopos EffectiveTopos.Partiality EffectiveTopos.RealizabilityObject
open CategoryTheory

/-- The admitted-ideal doctrine of the effective topos. -/
abbrev admittedDoctrine :=
  Admitted.doctrine truthRepresentation semidecidableTruth.{u}

/-- `JΣ` in the effective topos (Theorem 10.3). -/
abbrev admittedMonad := admittedDoctrine.{u}.monad

/-- `AΣ`, the computational domains of the effective topos (Definition 11.1). -/
abbrev ComputationalAlgebra := admittedDoctrine.{u}.Algebra

/-- The finite products of `AΣ` (Lemma 12.1). -/
instance : CartesianMonoidalCategory ComputationalAlgebra.{u} :=
  Admitted.algebraCartesian truthRepresentation semidecidableTruth.{u}

/-- `AΣ` is cartesian closed (Theorem 12.2). -/
instance : MonoidalClosed ComputationalAlgebra.{u} :=
  Admitted.algebraMonoidalClosed truthRepresentation semidecidableTruth.{u}

/-- The semidecidable truth values form a computational algebra (Proposition 10.5). -/
abbrev sigmaAlgebra : ComputationalAlgebra.{u} :=
  Admitted.sigmaAlgebra semidecidableTruth.{u} truthRepresentation

end EffectiveDomainTheory.EffectiveToposModel
