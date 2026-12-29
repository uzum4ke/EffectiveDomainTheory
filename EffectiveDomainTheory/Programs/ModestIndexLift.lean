import EffectiveDomainTheory.Realizers.ModestProofCovers
import EffectiveDomainTheory.Programs.NumericalOperators

/-!
# Index lifts through the modest program-name cover (Theorem 44.2)

The proof of Theorem 44.2 lifts a map of effective points through the program-name cover
`q : N ↠ PC` by Lemma 4.6. The numeral assembly is partitioned, and modest since distinct numbers
have distinct numerals. So `ChoiceFree.exists_index_lift` constructs the lift by uniqueness,
without the projectivity of the numeral object used by `Relative.exists_index_lift`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs
open Oracle (TotalIn)

variable {p : RelativePCA ℕ} {o : Registers.Syntax}
variable (R : RegisterRealization p o)

namespace ChoiceFree

variable {P : RealizabilityObject.{0, v} p} (q : (modelNumerals.{0, v} p).N ⟶ P)

include R in
/-- **Theorem 44.2**, the index lift. An arrow `P → P` lifts along a cover `q : N ↠ P` to a total
recursive `t : N → N`, through the modest numeral names by Lemma 4.6. -/
theorem exists_index_lift [IsRegularEpi q] (f : P ⟶ P) :
    ∃ (t : ℕ → ℕ) (ht : Tracked p t), TotalIn o.oracle t ∧
      numQ (numeralsMap.{v} t ht) ≫ q = q ≫ f := by
  obtain ⟨α, hα⟩ := exists_modest_lift (C := numerals.{0, v} p) (D := numerals.{0, v} p) q
    (q ≫ f)
  have ht := tracked_numeralsHom α
  refine ⟨_, ht, R.totalIn_of_tracked ht, ?_⟩
  have e : numeralsMap.{v} (fun n => (α (ULift.up n)).down) ht = α :=
    Assembly.Hom.ext fun _ => rfl
  rw [e]
  exact hα

end ChoiceFree

end EffectiveDomainTheory.Relative
