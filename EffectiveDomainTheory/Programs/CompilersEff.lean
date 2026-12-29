import EffectiveDomainTheory.Programs.RelativeCompilers
import EffectiveTopos.Computability.TuringMachine.Examples

/-!
# Remark 40.9 in `K₁`

Remark 40.9 says that the recursion theorem (Theorem 40.8) proves an equality of one-argument
behaviors, but not the raw-name equation `r = t r`, and that `r` need not belong to a given name
presentation. The library proves both for relative PCAs:

* `Compilers.exists_not_mem_app_recAt`: in an algebra with an undefined application there is `t`
  such that `t r` is undefined, where `r = recAt t`. So `r = t r` fails.
* `Compilers.recAt_succ_ne_numeral`: in a nontrivial algebra the recursion of the successor
  program names no numeral.

This module states both in `K₁ = TuringMachine.nativeAlgebra.absolute`, the algebra that presents
`Eff`. Its application is the universal machine (upstream `nativeAlgebra_app`). The code of the
looping machine `TuringMachine.Examples.loop` gives an undefined application
(`nativeAlgebra_app_loop`, by upstream `loop_eval`), and the carrier `ℕ` is nontrivial.
-/

namespace EffectiveDomainTheory.Compilers

open EffectiveTopos.Computability

/-- In `K₁` the application of the looping machine is undefined on every input. -/
theorem nativeAlgebra_app_loop (n : ℕ) :
    TuringMachine.nativeAlgebra.absolute.app TuringMachine.Examples.loop.code n = Part.none := by
  change TuringMachine.nativeAlgebra.app _ _ = _
  rw [TuringMachine.nativeAlgebra_app, TuringMachine.universal_code,
    TuringMachine.Examples.loop_eval]

/-- **Remark 40.9** in `K₁`: the recursion theorem does not give the raw-name equation `r = t r`.
For some `t`, `t r` is undefined, and so is every application of `r`. -/
theorem exists_not_mem_app_recAt_native :
    ∃ t, TuringMachine.nativeAlgebra.absolute.app t
        (recAt TuringMachine.nativeAlgebra.absolute t) = Part.none ∧
      ∀ x, TuringMachine.nativeAlgebra.absolute.app
        (recAt TuringMachine.nativeAlgebra.absolute t) x = Part.none :=
  exists_not_mem_app_recAt _ (nativeAlgebra_app_loop 0)

/-- **Remark 40.9** in `K₁`: the recursion `r` of the successor program belongs to no numeral
presentation: it names no numeral. -/
theorem recAt_succ_ne_numeral_native (n : ℕ) :
    recAt TuringMachine.nativeAlgebra.absolute
        (Programs.succCode TuringMachine.nativeAlgebra.absolute) ≠
      Programs.numeral TuringMachine.nativeAlgebra.absolute n :=
  recAt_succ_ne_numeral _ n

end EffectiveDomainTheory.Compilers
