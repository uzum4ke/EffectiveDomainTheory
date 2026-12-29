import EffectiveDomainTheory.Semidecidability.ChoiceFreeTruth
import EffectiveDomainTheory.Semidecidability.ChoiceFreeCovers
import EffectiveDomainTheory.Semidecidability.ChoiceFreeFoundation
import EffectiveDomainTheory.Realizers.ModestProofCovers
import EffectiveDomainTheory.Realizers.ModestSearch
import EffectiveDomainTheory.Realizers.ModestPartialMaps
import EffectiveDomainTheory.Realizers.ModestPresentation
import EffectiveDomainTheory.Programs.ModestIndexLift

/-!
# The choice-free dependency walk (milestone S4)

Run with `lake env lean scripts/ChoiceWalk.lean`. The axiom audit cannot separate external choice
from the `Classical.choice` that Mathlib uses everywhere. This walk does. Its **roots** are the
declarations of the S4 modules, except `exists_section_of_partitioned_projectivity`, which
derives a section from upstream projectivity on purpose (the converse in Remark 4.5). It
follows every constant used in a root's type or value, transitively.

* **Substitutions.** Some general lemmas have proofs through `exists_lift_of_partitioned`. The
  walk follows the choice-free proof of the same proposition instead. Each pair is checked
  below by `rfl`, which is proof irrelevance. The last three pairs hold at a nontrivial algebra.
* **Frontier.** Upstream's exponentials have carriers of set functions, so their universal
  property (`uncurry_surjective`, `exists_functionFamily`) selects functions by a projective
  lift. The manuscript uses the cartesian closed structure of `Eff` as background (§2). The walk
  records these two constants and does not enter them.
* **Conditional substitutions.** For each of the last three pairs the walk lists the roots that
  reach the substitute and reports those whose statement does not assume `Nontrivial`.
* **Report.** The walk reports any path to `Assembly.realizer` or `exists_lift_of_partitioned`,
  the frontier constants reached with the number of roots that reach them, and every local
  constant whose own term uses a choice operator.
-/

open Lean Meta Elab Command

universe u v

namespace ChoiceWalk

open EffectiveDomainTheory Relative

/-! ### Substitutions, checked by proof irrelevance -/

example : @EffectiveTopos.RealizabilityObject.exists_truthFunction.{u, v} =
    @ChoiceFree.exists_truthFunction.{u, v} := rfl
example : @Relative.numeral_recursion_exists.{u, v} =
    @ChoiceFree.numeral_recursion_exists.{u, v} := rfl
example : @Relative.exists_bitCases.{u, v} = @ChoiceFree.exists_bitCases.{u, v} := rfl
example : @Relative.sup_imageSubobject_sum.{u, v} =
    @ChoiceFree.sup_imageSubobject_sum.{u, v} := rfl
example : @Relative.imageSubobject_eq_of_transport.{u, v} =
    @ChoiceFree.imageSubobject_eq_of_transport.{u, v} := rfl
example : @Relative.ExtPartialMap.exists_perLift.{u, v} = @ChoiceFree.exists_perLift.{u, v} :=
  rfl
example : @Relative.PartialPresentation.test_transfer.{u, v} =
    @ChoiceFree.PartialPresentation.test_transfer.{u, v} := rfl
set_option linter.auxLemma false in
example {A : Type u} (p : EffectiveTopos.Computability.RelativePCA A)
    (T : CoherentSignature.Theory) (M : ExtModel.{u, v} p T) (a : T.Axiom) :
    Relative.ExtModel.toModel._proof_3 p T M a = ChoiceFree.ExtModel.toModel_valid M a := rfl
example {A : Type u} (p : EffectiveTopos.Computability.RelativePCA A) [Nontrivial A] :
    @Relative.semidecidable_denoteRaw_iff.{u, v} A p =
      @ChoiceFree.semidecidable_denoteRaw_iff.{u, v} A p _ := rfl
example {A : Type u} (p : EffectiveTopos.Computability.RelativePCA A) [Nontrivial A]
    (ρ : PER A) :
    @Relative.instIsRegularEpiRealizabilityObjectEvaluator.{u, v} A p ρ =
      ChoiceFree.isRegularEpi_evaluator.{u, v} (p := p) ρ := rfl
example {A : Type u} (p : EffectiveTopos.Computability.RelativePCA A) [Nontrivial A]
    (ρ : PER A) :
    @Relative.overt_iff_splitSearchPresentation.{u, v} A p ρ =
      ChoiceFree.overt_iff_splitSearchPresentation.{u, v} (p := p) ρ := rfl

end ChoiceWalk

/-! ### The walk -/

namespace ChoiceWalk

/-- Fixed-carrier projectivity and the realizer selection behind it. -/
def forbidden : List Name :=
  [`EffectiveTopos.Assembly.realizer, `EffectiveTopos.Assembly.exists_lift_of_partitioned,
   `EffectiveTopos.RealizabilityObject.exists_lift_of_partitioned]

/-- Primitive choice operators. -/
def choiceOps : List Name :=
  [`Classical.choice, `Classical.choose, `Exists.choose, `Classical.epsilon,
   `Classical.indefiniteDescription, `Quotient.out, `Nonempty.some, `Classical.arbitrary]

/-- The substitutions checked above. -/
def substTable : List (Name × Name) := [
  (`EffectiveTopos.RealizabilityObject.exists_truthFunction,
   `EffectiveDomainTheory.Relative.ChoiceFree.exists_truthFunction),
  (`EffectiveDomainTheory.Relative.numeral_recursion_exists,
   `EffectiveDomainTheory.Relative.ChoiceFree.numeral_recursion_exists),
  (`EffectiveDomainTheory.Relative.exists_bitCases,
   `EffectiveDomainTheory.Relative.ChoiceFree.exists_bitCases),
  (`EffectiveDomainTheory.Relative.sup_imageSubobject_sum,
   `EffectiveDomainTheory.Relative.ChoiceFree.sup_imageSubobject_sum),
  (`EffectiveDomainTheory.Relative.imageSubobject_eq_of_transport,
   `EffectiveDomainTheory.Relative.ChoiceFree.imageSubobject_eq_of_transport),
  (`EffectiveDomainTheory.Relative.ExtPartialMap.exists_perLift,
   `EffectiveDomainTheory.Relative.ChoiceFree.exists_perLift),
  (`EffectiveDomainTheory.Relative.PartialPresentation.test_transfer,
   `EffectiveDomainTheory.Relative.ChoiceFree.PartialPresentation.test_transfer),
  (`EffectiveDomainTheory.Relative.ExtModel.toModel._proof_3,
   `EffectiveDomainTheory.Relative.ChoiceFree.ExtModel.toModel_valid),
  (`EffectiveDomainTheory.Relative.semidecidable_denoteRaw_iff,
   `EffectiveDomainTheory.Relative.ChoiceFree.semidecidable_denoteRaw_iff),
  (`EffectiveDomainTheory.Relative.instIsRegularEpiRealizabilityObjectEvaluator,
   `EffectiveDomainTheory.Relative.ChoiceFree.isRegularEpi_evaluator),
  (`EffectiveDomainTheory.Relative.overt_iff_splitSearchPresentation,
   `EffectiveDomainTheory.Relative.ChoiceFree.overt_iff_splitSearchPresentation)]

/-- Substitutes whose statements assume `[Nontrivial A]`. Every root reaching one of them must
assume it too; the walk checks this. -/
def conditional : List Name :=
  [`EffectiveDomainTheory.Relative.ChoiceFree.semidecidable_denoteRaw_iff,
   `EffectiveDomainTheory.Relative.ChoiceFree.isRegularEpi_evaluator,
   `EffectiveDomainTheory.Relative.ChoiceFree.overt_iff_splitSearchPresentation]

/-- Upstream's exponential universal property: recorded, not entered. -/
def frontier : List Name :=
  [`EffectiveTopos.Assembly.InternalEquivalence.uncurry_surjective,
   `EffectiveTopos.Assembly.InternalEquivalence.exists_functionFamily]

def s4Modules : List Name :=
  [`EffectiveDomainTheory.Semidecidability.ModestLift,
   `EffectiveDomainTheory.Semidecidability.ChoiceFreeTruth,
   `EffectiveDomainTheory.Semidecidability.ChoiceFreeCovers,
   `EffectiveDomainTheory.Semidecidability.ChoiceFreeFoundation,
   `EffectiveDomainTheory.Realizers.ModestProofCovers,
   `EffectiveDomainTheory.Realizers.ModestSearch,
   `EffectiveDomainTheory.Realizers.ModestPartialMaps,
   `EffectiveDomainTheory.Realizers.ModestPresentation,
   `EffectiveDomainTheory.Programs.ModestIndexLift]

/-- Declarations of the S4 modules that are not roots. -/
def excluded : List Name :=
  [`EffectiveDomainTheory.Relative.exists_section_of_partitioned_projectivity]

def localPrefix (n : Name) : Bool :=
  (`EffectiveDomainTheory).isPrefixOf n || (`EffectiveTopos).isPrefixOf n

def usedConsts (env : Environment) (subst : Std.HashMap Name Name) (n : Name) : List Name :=
  match env.find? n with
  | some ci => ci.getUsedConstantsAsSet.toList.map fun m => subst.getD m m
  | none => []

def walk (env : Environment) (subst : Std.HashMap Name Name) (roots : List Name) :
    Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut stack := roots
  for r in roots do parent := parent.insert r r
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if frontier.contains n then continue
    for m in usedConsts env subst n do
      if !parent.contains m then
        parent := parent.insert m n
        stack := m :: stack
  return parent

def pathTo (parent : Std.HashMap Name Name) (n : Name) : List Name := Id.run do
  let mut out := [n]
  let mut cur := n
  for _ in [0:80] do
    let q := parent.getD cur cur
    if q == cur then break
    out := q :: out
    cur := q
  return out

/-- The constants of the closure from which `targets` are reachable. -/
def reaching (env : Environment) (subst : Std.HashMap Name Name) (closure : List Name)
    (targets : List Name) : Std.HashSet Name := Id.run do
  let mut bad : Std.HashSet Name := {}
  for t in targets do bad := bad.insert t
  let mut changed := true
  while changed do
    changed := false
    for n in closure do
      if !bad.contains n && !frontier.contains n then
        if (usedConsts env subst n).any bad.contains then
          bad := bad.insert n
          changed := true
  return bad

elab "#choiceWalk" : command => do
  let env ← getEnv
  let subst : Std.HashMap Name Name := Std.HashMap.ofList substTable
  let idxs := s4Modules.filterMap env.getModuleIdx?
  let mut roots : List Name := []
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if idxs.contains i && !excluded.contains n then roots := n :: roots
  logInfo m!"roots: {roots.length}"
  let parent := walk env subst roots
  let closure := parent.toList.map (·.1)
  logInfo m!"closure: {closure.length} constants"
  let mut hits : Array String := #[]
  for f in forbidden do
    if parent.contains f then hits := hits.push s!"{f}\n  via {pathTo parent f}"
  logInfo m!"forbidden constants reached: {hits.size}\n{"\n".intercalate hits.toList}"
  for f in frontier do
    if parent.contains f then
      let r := reaching env subst closure [f]
      let rs := roots.filter r.contains
      logInfo m!"frontier {f}: reached by {rs.length} roots:\n{rs.toArray.qsort (·.lt ·)}"
  for c in conditional do
    let r := reaching env subst closure [c]
    let rs := roots.filter r.contains
    let bad := rs.filter fun n => match env.find? n with
      | some ci => !ci.type.getUsedConstants.contains ``Nontrivial
      | none => true
    logInfo m!"conditional {c}: reached by {rs.length} roots, {bad.length} without Nontrivial \
      {bad.toArray}"
  let mut users : Array String := #[]
  for n in closure do
    if localPrefix n then
      if let some ci := env.find? n then
        let used := ci.getUsedConstantsAsSet
        let ops := choiceOps.filter used.contains
        if !ops.isEmpty then
          let kind := match ci with
            | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
            | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | _ => "other"
          users := users.push s!"{n} [{kind}] {ops}"
  logInfo m!"local choice users ({users.size}):\n{"\n".intercalate (users.qsort (· < ·)).toList}"

end ChoiceWalk

#choiceWalk
