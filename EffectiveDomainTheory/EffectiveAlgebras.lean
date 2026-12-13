import EffectiveDomainTheory.EffectiveToposModel
import EffectiveDomainTheory.CompactAlgebras
import EffectiveDomainTheory.DoctrineExponentials
import EffectiveDomainTheory.AdmittedUniversal

/-!
# Computational algebras in the effective topos (§4, the instance)

The constructions of §4 need only a subobject `Σ ↪ Ω`. In the effective topos `Σ` is
the object of semidecidable truth values, so `JΣ` is the monad of admitted ideals and
`AΣ = Alg(JΣ)` is the category of computational domains. Its cartesian closed structure
is the one of Theorem 4.9, discharged by Lemma 4.8.
-/

noncomputable section

universe u

namespace EffectiveDomainTheory.EffectiveToposModel

open EffectiveTopos EffectiveTopos.Partiality EffectiveTopos.RealizabilityObject
open CategoryTheory

/-- The admitted-ideal doctrine of the effective topos. -/
abbrev admittedDoctrine :=
  Admitted.doctrine truthRepresentation semidecidableTruth.{u}

/-- `JΣ` in the effective topos (Theorem 4.2). -/
abbrev admittedMonad := admittedDoctrine.{u}.monad

/-- `AΣ`, the computational domains of the effective topos (Definition 4.5). -/
abbrev ComputationalAlgebra := admittedDoctrine.{u}.Algebra

/-- The finite products of `AΣ` (Lemma 4.8). -/
instance : CartesianMonoidalCategory ComputationalAlgebra.{u} :=
  Admitted.algebraCartesian truthRepresentation semidecidableTruth.{u}

/-- `AΣ` is cartesian closed (Theorem 4.9). -/
instance : MonoidalClosed ComputationalAlgebra.{u} :=
  Admitted.algebraMonoidalClosed truthRepresentation semidecidableTruth.{u}

/-- The semidecidable truth values form a computational algebra (Proposition 4.4). -/
abbrev sigmaAlgebra : ComputationalAlgebra.{u} :=
  Admitted.sigmaAlgebra semidecidableTruth.{u} truthRepresentation

end EffectiveDomainTheory.EffectiveToposModel
