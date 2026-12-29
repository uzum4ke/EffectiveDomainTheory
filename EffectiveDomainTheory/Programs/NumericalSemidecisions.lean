import EffectiveDomainTheory.Programs.NumericalWitnesses

/-!
# Staged semidecisions of `Σ`-predicates on program indices (§43.1)

Proposition 43.4 (§43.1): "Let `P` be partitioned, with naming map `ε`, and let `θ(ε(p), e, s)` be
a tracked total stream for the pullback of `u : P × PC → Σ`. [...]" Its proof: "For each valid
parameter name, the index support is extensional."

Here the parameter names are numerals. For a parameter name `a`, `W_a` is the index support: the
hit support of `θ(a, e, -)` as a predicate of `e`.

* **Every `Σ`-predicate on indices and parameters has a total recursive staged semidecision**
  (`exists_stagedSemidecision`): a `Σ`-classified subobject of `N × N`, pulled back to the
  partitioned assembly of pairs of numerals, is the hit support of a family of streams; its bits
  are tracked jointly in the names and the stage, and the bridge to register programs makes them
  total recursive in the oracle.
* **`W_a` is extensional** when the predicate is saturated along `q`, i.e. defined on denotations
  (`extensional_of_saturated`); this is the case for the pullback of `u : PC × N → Σ`
  (`saturated_pull`).
* **(43.1) for the predicate, with uniform witnesses** (`CodeData.factors_iff_exists_code`): the
  predicate holds at `(e, a)` exactly when it holds at `(j(g), a)` for a finite subgraph `g ⊆ φ_e`.
  The transformations of semidecidable witnesses are freezing and switching with the parameter name
  `a` (`CodeData.freezeWitness_spec`, `CodeData.extendWitness_spec`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn)
open Descent

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-- The name of a numeral in the assembly of numerals is the numeral. -/
theorem realizer_numerals (n : ℕ) :
    Assembly.realizer (numerals.{0, v} p) (ULift.up n) = numeral p n :=
  (Assembly.realizer_eq (X := numerals.{0, v} p) (a := numeral p n) rfl).symm

/-- A pair of numerals as a global element of the assembly of pairs. -/
abbrev pairPt (a e : ℕ) :
    Assembly.partitionedUnit p ⟶ Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) :=
  Assembly.pairLift (Assembly.constPoint _ (numeralPoint p a))
    (Assembly.constPoint _ (numeralPoint p e))

theorem quotientMap_pairPt (a e : ℕ) :
    Assembly.quotientMap (pairPt.{v} (p := p) a e) ≫
        lift (numQ (Assembly.snd (numerals.{0, v} p) (numerals.{0, v} p)))
          (numQ (Assembly.fst (numerals.{0, v} p) (numerals.{0, v} p))) =
      lift (numPt.{v} p e) (numPt p a) := by
  have h₁ : pairPt.{v} (p := p) a e ≫ Assembly.snd _ _ =
      Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p e) :=
    Assembly.Hom.ext fun _ => rfl
  have h₂ : pairPt.{v} (p := p) a e ≫ Assembly.fst _ _ =
      Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p a) :=
    Assembly.Hom.ext fun _ => rfl
  rw [comp_lift, ← numQ_comp, ← numQ_comp, h₁, h₂]
  rfl

variable (R : RegisterRealization p o)

include R in
/-- **A `Σ`-predicate on indices and numerical parameters has a total recursive staged
semidecision** `θ(a, e, s)`, whose hit support at the parameter name `a` is the predicate at
`(e, a)`. -/
theorem exists_stagedSemidecision
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K) :
    ∃ θ : ℕ → ℕ, TotalIn o.oracle θ ∧
      ∀ a e, Accepts θ a e ↔ K.Factors (lift (numPt.{v} p e) (numPt p a)) := by
  let κ : Assembly.quotientObject (Assembly.product (numerals.{0, v} p) (numerals.{0, v} p)) ⟶
      (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N :=
    lift (numQ (Assembly.snd _ _)) (numQ (Assembly.fst _ _))
  obtain ⟨η, hη⟩ := exists_stream_of_semidecidable (pull κ K) (semidecidable_pullback κ hK)
  -- The bits, tracked on numerals.
  have hb : Tracked p (fun z : (ℕ × ℕ) × ℕ =>
      streamBits p (η (ULift.up z.1.1, ULift.up z.1.2)) z.2) := by
    let _inst : Named p (numerals.{0, v} p).Carrier := Programs.namedOf (numerals.{0, v} p)
    obtain ⟨t, ht, k⟩ := tracked_streamBits (V := numerals.{0, v} p) η
    refine ⟨t, ht, fun z => ?_⟩
    have k' := k ((ULift.up z.1.1, z.1.2), z.2)
    change p.app t (p.pair (p.pair (Assembly.realizer (numerals.{0, v} p) (ULift.up z.1.1))
      (numeral p z.1.2)) (numeral p z.2)) = _ at k'
    rw [realizer_numerals] at k'
    exact k'
  have hc : Tracked p (fun y : ℕ => ((fstN y, fstN (sndN y)), sndN (sndN y))) :=
    ((R.tracked_primrec PrimrecIn.id.fst).pair (R.tracked_primrec PrimrecIn.id.snd.fst)).pair
      (R.tracked_primrec PrimrecIn.id.snd.snd)
  have ht : Tracked p (fun y : ℕ => if streamBits p (η (ULift.up (fstN y),
      ULift.up (fstN (sndN y)))) (sndN (sndN y)) then 0 else 1) :=
    Tracked.ite (hb.comp hc) (Tracked.const (numeral_mem p 0)) (Tracked.const (numeral_mem p 1))
  refine ⟨_, R.totalIn_of_tracked ht, fun a e => ?_⟩
  have k := (factors_streamClassifier_iff η (pairPt.{v} (p := p) a e)).symm
  rw [hη, holds_pull, quotientMap_pairPt] at k
  rw [← k]
  have hx : ∀ w, pairPt.{v} (p := p) a e w = (ULift.up a, ULift.up e) := fun _ => rfl
  simp only [hx, forall_const, Accepts, StageHit, Hit, Oracle.fstN_pair, Oracle.sndN_pair,
    Set.mem_ofPred_eq]
  refine exists_congr fun s => ?_
  split_ifs with h <;> simp [h]

include R in
/-- **`W_a` is extensional because the predicate is defined on denotations**: a predicate saturated
along `q` has an extensional hit support at every parameter name. -/
theorem extensional_of_saturated {θ : ℕ → ℕ}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)}
    (hs : Saturated (programCover.{v} R) K)
    (hθ : ∀ a e, Accepts θ a e ↔ K.Factors (lift (numPt.{v} p e) (numPt p a))) (a : ℕ) :
    Extensional o θ a := by
  intro e d hed he
  rw [hθ] at he ⊢
  refine hs _ _ _ ?_ he
  exact (programCover_eq_iff_eval R _ _).mpr fun _ n m => hed n m

namespace CodeData

variable {R} (D : CodeData.{v} R)

/-- **(43.1) for a `Σ`-predicate saturated along `q`, on global indices and parameter names**: it
holds at `(e, a)` exactly when it holds at `(j(g), a)` for a finite subgraph `g ⊆ φ_e`. -/
theorem factors_iff_exists_code
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hs : Saturated (programCover.{v} R) K) (a e : ℕ) :
    K.Factors (lift (numPt.{v} p e) (numPt p a)) ↔
      ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval o e n m) ∧
        K.Factors (lift (numPt.{v} p (D.code l)) (numPt p a)) := by
  obtain ⟨θ, hθ, hθK⟩ := exists_stagedSemidecision R hK
  rw [← hθK, D.accepts_iff_exists_code hθ (extensional_of_saturated R hs hθK a)]
  simp only [hθK]

end CodeData

end EffectiveDomainTheory.Relative
