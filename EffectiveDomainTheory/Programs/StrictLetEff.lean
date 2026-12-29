import EffectiveDomainTheory.Programs.StrictLet
import EffectiveDomainTheory.Programs.TermsEff
import EffectiveDomainTheory.DomainTheory.ObservationExamplesEff

/-!
# Substitution and the strict `let` in the effective topos (§40)

`StrictLet` compares `t[u/x]` with `let x = u in t` for every signature. This module gives the
example of the text for the trees of `Eff` (`SyntaxEff`) and the Rosolini dominance.

* `Relative.numeralSignature`: one sort, whose literals are the natural numbers, and no operations.
  `Relative.numeralSemantics`: a numeral has itself as value.
* `Relative.subst_divergent_eff`, `Relative.let_divergent_eff`: let `u` be a variable `y` whose
  partial value is undefined. Then `0[u/x]` returns `0` and `let x = u in 0` is undefined.
  `Relative.subst_ne_let_eff`: these partial values are distinct.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open Programs StrictLet FiniteReturns

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)

/-- One sort, one family of literals and no operations. -/
abbrev numeralSignature : TreeSignature (Fin 1) (ULift.{v} (Fin 0)) where
  Srt := Unit
  dom r := r.down.elim0
  cod r := r.down.elim0
  litSort _ := ()

/-- The literals are the natural numbers. -/
abbrev numeralLit : Fin 1 → Type v := fun _ => ULift.{v} ℕ

variable (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y)

/-- The value of a numeral is the number. -/
abbrev numeralSemantics :
    PartialSemantics L numeralSignature.{v} (fun i => Names.{0, v} K₁ (numeralLit.{v} i)) :=
  .ofTotal L (fun _ => Names.{0, v} K₁ (ULift.{v} ℕ)) (fun r => r.down.elim0) fun _ => 𝟙 _

/-- The trees over the numerals. -/
abbrev numeralTrees :
    TermAlgebra numeralSignature.{v} fun i => Names.{0, v} K₁ (numeralLit.{v} i) :=
  termAlgebra (p := K₁) numeralSignature.{v} numeralLit.{v}

/-- There is one variable `y`. -/
abbrev oneVariable : numeralSignature.{v}.Srt → Effₑ := fun _ => 𝟙_ Effₑ

/-- The partial value of `y` is undefined. -/
def divergent (s : numeralSignature.{v}.Srt) :
    𝟙_ Effₑ ⊗ oneVariable s ⟶ (L ((numeralSemantics L).X s)).obj :=
  toUnit _ ≫ undefined L hDₑ bot_mem_sigma _

/-- The term `u`: the variable `y`. -/
def divergentTerm : 𝟙_ Effₑ ⟶ numeralTrees.obj oneVariable.{v} () :=
  numeralTrees.var oneVariable.{v} ()

/-- The body of the `let`: the literal `n`, in which `x` does not occur. -/
def literalBody (n : 𝟙_ Effₑ ⟶ Names.{0, v} K₁ (ULift.{v} ℕ)) :
    𝟙_ Effₑ ⟶ numeralTrees.obj (adjoin oneVariable.{v} ()) () :=
  n ≫ numeralTrees.lit _ (0 : Fin 1)

/-- The value of `u` is undefined. -/
theorem valueOf_divergentTerm : valueOf hDₑ (numeralSemantics L) numeralTrees (divergent L)
    divergentTerm = toUnit _ ≫ undefined L hDₑ bot_mem_sigma _ := by
  have h := valueOf_var (s₀ := ()) hDₑ (numeralSemantics L) numeralTrees (divergent L)
    (𝟙 (𝟙_ Effₑ) : 𝟙_ Effₑ ⟶ oneVariable ())
  rw [Category.id_comp] at h
  refine h.trans ?_
  rw [divergent, ← Category.assoc, comp_toUnit]

/-- **`n[u/x]` returns `n`**, although `u` diverges. -/
theorem subst_divergent_eff (n : 𝟙_ Effₑ ⟶ Names.{0, v} K₁ (ULift.{v} ℕ)) :
    lift (𝟙 _) (lift (𝟙 _) (literalBody n) ≫ subst numeralTrees divergentTerm ()) ≫
      (numeralSemantics L).peval hDₑ numeralTrees (divergent L) () = n ≫ (L _).defined := by
  have h₁ : lift (𝟙 _) (lift (𝟙 _) (literalBody n) ≫ subst numeralTrees divergentTerm ()) =
      lift (𝟙 _) (literalBody n) ≫ lift (fst _ _) (subst numeralTrees divergentTerm ()) := by
    rw [comp_lift, lift_fst]
  rw [h₁, Category.assoc, peval_subst hDₑ (numeralSemantics L) numeralTrees (divergent L),
    valueOf_divergentTerm]
  have h₂ := lit_subst_divergent (s₀ := ()) hDₑ (numeralSemantics L) numeralTrees (divergent L)
    bot_mem_sigma (i := (0 : Fin 1)) (z := 𝟙 _) rfl (𝟙 (𝟙_ Effₑ)) n
  exact h₂.trans (congrArg (· ≫ (L _).defined) (Category.comp_id n))

/-- **`let x = u in n` is undefined.** -/
theorem let_divergent_eff (n : 𝟙_ Effₑ ⟶ Names.{0, v} K₁ (ULift.{v} ℕ)) :
    lift (𝟙 _) (literalBody n) ≫ letIn hDₑ (numeralSemantics L) numeralTrees (divergent L)
      (valueOf hDₑ (numeralSemantics L) numeralTrees (divergent L) divergentTerm) () =
        undefined L hDₑ bot_mem_sigma _ := by
  rw [valueOf_divergentTerm]
  refine (letIn_divergent hDₑ (numeralSemantics L) numeralTrees (divergent L)
    bot_mem_sigma () (𝟙 (𝟙_ Effₑ)) (literalBody n)).trans ?_
  rw [toUnit_unique (toUnit (𝟙_ Effₑ)) (𝟙 _), Category.id_comp]

/-- The two values are distinct. -/
theorem subst_ne_let_eff (n : 𝟙_ Effₑ ⟶ Names.{0, v} K₁ (ULift.{v} ℕ)) :
    n ≫ (L _).defined ≠ undefined L hDₑ bot_mem_sigma (Names.{0, v} K₁ (ULift.{v} ℕ)) :=
  fun h => not_degenerate_eff ((undefined_value hDₑ bot_mem_sigma (𝟙 _) n).mp
    (by rw [Category.id_comp, h]))

end EffectiveDomainTheory.Relative
