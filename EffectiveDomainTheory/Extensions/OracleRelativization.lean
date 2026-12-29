import EffectiveDomainTheory.Programs.NumericalOperatorExamples
import EffectiveDomainTheory.Programs.NumericalOrder
import EffectiveDomainTheory.Programs.NumericalApproximations

/-!
# Oracle relativization (Proposition 7.31)

This file is an extension: the manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

Proposition 7.31 (Oracle relativization): "In `RT(K₁^Z)`, the numerical presentation, halting,
recursion, finite-information, Rice, and Myhill–Shepherdson results hold with recursive and c.e.
replaced throughout by recursive and c.e. relative to `Z`. *Proof.* Use register programs with an
oracle-query instruction. One-step simulation is decidable relative to `Z`, finite syntax
compilation remains recursive, and bounded computation witnesses are decidable relative to `Z`.
The specialization and recursion constructions use the same wrappers. Switching and freezing
dovetail oracle computations and the oracle semidecision. Their correctness depends on
extensionality and finite stages, which are unchanged. The presentation, partial-map, and
observation comparisons therefore give the stated relative versions."

The results of §7.4–§7.7 are proved for every register realization `R : RegisterRealization p o`
of a numerical algebra `p` by a register syntax `o`: register programs, their Kleene predicate,
the compilers `s` and `c`, the recursion theorem, and the switching and freezing programs are
built once, for the syntax `o`, and every recursive or c.e. notion in them is relative to the
oracle `o.oracle`. The syntax `some Z` has the oracle-query instruction, and `K₁^Z` realizes it
(`realization Z`, from `Oracle.registerRealization`). So each result holds in `RT(K₁^Z)` with no
further hypothesis, and its recursive and c.e. notions are those relative to `Z`.

## Recursive and c.e. relative to `Z`

* `RecursiveIn Z A`: a total function recursive in `Z` decides `A`. `CEIn Z A`: `A` is the domain
  of a partial function recursive in `Z`. The partial functions recursive in `Z` are
  `Oracle.PartrecIn Z`: the least class containing the basic functions and the characteristic
  function of `Z`, closed under pairing, composition, primitive recursion and minimization.
* **Register programs with the oracle-query instruction compute exactly the partial functions
  recursive in `Z`** (`partrecIn_iff_exists_index`), so c.e. relative to `Z` is the domain of an
  oracle register program (`ceIn_iff_exists_index`).
* **The tracked functions of `RT(K₁^Z)` are the total functions recursive in `Z`**
  (`tracked_iff_totalIn`).
* **Bounded computation witnesses are decidable relative to `Z`**: the halting test of an oracle
  register program at a stage is primitive recursive in `Z` (`Registers.primrec_haltsC`), so the
  sets c.e. relative to `Z` are the hit supports of the total `Z`-recursive staged semidecisions,
  uniformly in a parameter name (`ceIn_iff_stages`).

## The results in `RT(K₁^Z)`

* **Numerical presentation** (Propositions 7.17, 7.18): `q : N ↠ PC` and `e ↦ W_e` are regular
  epimorphisms whose kernel pairs are extensional equality of oracle programs and equality of
  their domains; `PC` is the modest quotient of program indices; the finite approximations
  `g_{e,s}` of the oracle programs, primitive recursive in `(e, s)` relative to `Z`
  (`finiteApproximations`); the evaluation, specialization and composition squares; the compilers
  `s` and `c` with (7.7), (7.8), primitive recursive in `Z`; the exact code `j` of a finite
  graph.
* **Halting** (Theorem 7.19, Corollary 7.20): the halting set `K^Z` of the oracle programs is c.e.
  relative to `Z` and not recursive relative to `Z`; internally `K` is not decidable and no
  decision `N → 2` classifies it, its complement and the completed order of `F` are not
  `Σ`-classified.
* **Recursion** ((7.10), Theorem 7.21), with `k` primitive recursive in `Z`.
* **Finite information** (Theorem 7.24, Lemmas 7.22, 7.23, Corollary 7.25): `O_F ≅ Σ^PC`,
  `O_W ≅ Σ^{PtΣ(W)}`, the internal finite-information formula, the staged semidecisions recursive
  in `Z`; **an extensional index set c.e. relative to `Z` is determined by the finite subgraphs**
  (`finiteInformation`, `finiteInformation_dom`), with the switching, freezing and extension
  witness transformations partial recursive in `Z`; conversely a family of finite graphs c.e.
  relative to `Z` pulls back to an extensional index set c.e. relative to `Z` (`ceIn_pullback`).
* **Rice** (Theorem 7.26): an extensional index set recursive relative to `Z` is trivial, for
  oracle programs and for the sets c.e. relative to `Z`; internally, decidable saturated predicates
  do not depend on the index.
* **Myhill–Shepherdson** (Theorem 7.27, Corollary 7.28): every extensional total `t` recursive in
  `Z` has a unique effective Scott-continuous extension, every effective operator is induced by one
  (`exists_index_lift`), and the matrix formula (7.15).
-/

universe v

namespace EffectiveDomainTheory.Relative.OracleModel

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic PartialMapClassifier
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn Decided Least partrecIn_least exists_least)
open ObservedDcpo (ptMap')
open FunctionObject
open Descent

variable (Z : Set ℕ)

/-- The numerical algebra `K₁^Z` of the relative realizability topos `RT(K₁^Z)`. -/
noncomputable abbrev KZ : RelativePCA ℕ := (Oracle.algebra Z).absolute

/-- **`K₁^Z` realizes the register syntax with the oracle-query instruction for `Z`.** -/
theorem realization : RegisterRealization (KZ Z) (some Z) := Oracle.registerRealization Z

/-! ## Recursive and c.e. relative to `Z` -/

/-- **Recursive relative to `Z`**: membership is decided by a total function recursive in `Z`. -/
def RecursiveIn (A : Set ℕ) : Prop := ∃ d, TotalIn Z d ∧ ∀ e, d e = 0 ↔ e ∈ A

/-- **C.e. relative to `Z`**: the domain of a partial function recursive in `Z`. -/
def CEIn (A : Set ℕ) : Prop := ∃ F, PartrecIn Z F ∧ ∀ e, e ∈ A ↔ ∃ m, F e m

/-- **Register programs with the oracle-query instruction compute exactly the partial functions
recursive in `Z`**: one-step simulation and the universal interpreter are recursive in `Z`, and
every partial `Z`-recursive function compiles to an oracle register program. -/
theorem partrecIn_iff_exists_index {F : ℕ → ℕ → Prop} :
    PartrecIn Z F ↔ ∃ e, ∀ n m, F n m ↔ Registers.Eval (some Z) e n m := by
  refine ⟨Registers.exists_index (o := some Z), ?_⟩
  rintro ⟨e, he⟩
  exact (PartrecIn.comp (Registers.partrecIn_eval (some Z))
    (TotalIn.mkPair (TotalIn.const e) TotalIn.id)).congr fun n m => by simp [he]

/-- C.e. relative to `Z` is the domain of an oracle register program. -/
theorem ceIn_iff_exists_index {A : Set ℕ} :
    CEIn Z A ↔ ∃ w, ∀ e, e ∈ A ↔ ∃ m, Registers.Eval (some Z) w e m := by
  constructor
  · rintro ⟨F, hF, hA⟩
    obtain ⟨w, hw⟩ := (partrecIn_iff_exists_index Z).mp hF
    exact ⟨w, fun e => (hA e).trans (exists_congr fun m => hw e m)⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (partrecIn_iff_exists_index Z).mpr ⟨w, fun _ _ => Iff.rfl⟩, hw⟩

/-- **The tracked functions of `RT(K₁^Z)` are the total functions recursive in `Z`.** -/
theorem tracked_iff_totalIn {f : ℕ → ℕ} : Tracked (KZ Z) f ↔ TotalIn Z f :=
  ⟨(realization Z).totalIn_of_tracked, (realization Z).tracked⟩

/-- **Bounded computation witnesses are decidable relative to `Z`**: the sets c.e. relative to
`Z` are the hit supports of the total `Z`-recursive staged semidecisions, uniformly in a parameter
name. Stage `s` of an oracle program `w` tests whether `w` has halted on `e` after `s` steps. -/
theorem ceIn_iff_stages {A : Set ℕ} :
    CEIn Z A ↔ ∃ θ, TotalIn Z θ ∧ ∀ a e, e ∈ A ↔ Accepts θ a e := by
  constructor
  · intro hA
    obtain ⟨w, hw⟩ := (ceIn_iff_exists_index Z).mp hA
    have hθ : PrimrecIn Z fun y => Registers.haltsC (some Z) w (fstN (sndN y)) (sndN (sndN y)) :=
      ((Registers.primrec_haltsC (some Z)).comp (PrimrecIn.pair (.const w) .right)).of_eq
        fun y => by simp
    refine ⟨_, hθ.totalIn, fun a e => (hw e).trans ?_⟩
    simp only [Accepts, StageHit, Oracle.fstN_pair, Oracle.sndN_pair, Registers.Eval,
      Registers.T_iff]
    exact ⟨fun ⟨_, s, h, _⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨_, s, h, rfl⟩⟩
  · rintro ⟨θ, hθ, hA⟩
    refine ⟨_, partrecIn_least (Decided.zero (hθ.comp (TotalIn.mkPair (TotalIn.const 0)
      TotalIn.id))), fun e => (hA 0 e).trans ⟨fun ⟨s, hs⟩ => exists_least ⟨s, hs⟩,
        fun ⟨j, hj⟩ => ⟨j, hj.1⟩⟩⟩

/-! ## The numerical presentation (Propositions 7.17 and 7.18) -/

/-- **Proposition 7.17 in `RT(K₁^Z)`**: the numbering `q : N ↠ PC` of the partial functions
recursive in `Z` is a regular epimorphism. -/
theorem isRegularEpi_programCover : IsRegularEpi (programCover.{v} (realization Z)) :=
  Relative.isRegularEpi_programCover (realization Z)

/-- **The kernel pair of `q` in `RT(K₁^Z)`** is extensional equality of oracle programs. -/
theorem kernelPair_programCover :
    KernelPair (programCover.{v} (realization Z)) (ProgEq (some Z)) :=
  Relative.kernelPair_programCover (realization Z)

/-- **`PC` is the modest quotient of oracle program indices by extensional equality.** -/
theorem exists_programNamesIso :
    ∃ e : Assembly.quotientObject
        (perAssembly.{0, v} (p := KZ Z) (programPER (KZ Z) (some Z))) ≅ PC.{v} (realization Z),
      Assembly.quotientMap (perQuotient (programPER (KZ Z) (some Z))) ≫ e.hom =
        numQ (programIndex.{v} (KZ Z) (some Z)) ≫ programCover (realization Z) :=
  Relative.exists_programNamesIso (realization Z)

theorem isModestObject_PC : IsModestObject (PC.{v} (realization Z)) :=
  Relative.isModestObject_PC (realization Z)

/-- **The evaluation square in `RT(K₁^Z)`**: universal evaluation of oracle programs is the
pullback of semantic evaluation, including divergence. -/
theorem usem_programCover (L : ∀ A : RealizabilityObject.{0, v} (KZ Z),
      PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} (KZ Z)) A)
    {T : RealizabilityObject.{0, v} (KZ Z)} (z n m : T ⟶ (modelNumerals.{0, v} (KZ Z)).N) :
    lift (z ≫ programCover (realization Z)) n ≫ usem (sigmaTruth.{0, v} (KZ Z))
        (modelNumerals.{0, v} (KZ Z))
        (realization Z).numerical.modelPrinciples.dominance
        (realization Z).numerical.modelPrinciples.bot_mem
        (realization Z).numerical.modelPrinciples.overt L = m ≫ (L _).defined ↔
      (universalFamily (realization Z)).Factors (lift (lift n m) z) :=
  Relative.usem_programCover (realization Z) L z n m

/-- **The specialization square in `RT(K₁^Z)`**: `q ∘ s = paramPt ∘ (q × id_N)`. -/
theorem spec_square (L : ∀ A : RealizabilityObject.{0, v} (KZ Z),
      PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} (KZ Z)) A) :
    specHom (realization Z) ≫ programCover.{v} (realization Z) =
      lift (fst _ _ ≫ programCover.{v} (realization Z)) (snd _ _) ≫ paramPt (realization Z) L :=
  Relative.spec_square (realization Z) L

/-- **The composition square in `RT(K₁^Z)`**: `q ∘ c = PtΣ(Comp) ∘ (q × q)`. -/
theorem comp_square :
    compHom (realization Z) ≫ programCover.{v} (realization Z) =
      pcComp (realization Z) (fst _ _ ≫ programCover.{v} (realization Z))
        (snd _ _ ≫ programCover.{v} (realization Z)) :=
  Relative.comp_square (realization Z)

/-- **The finite approximations `g_{e,s}` of the oracle programs** (§7.4): primitive recursive in
`(e, s)` relative to `Z`, increasing, with union `graph(φ_e)`. -/
theorem finiteApproximations :
    (PrimrecIn Z fun y => if (fstN (sndN y), sndN (sndN y)) ∈
        Registers.approx (some Z) (fstN (fstN y)) (sndN (fstN y)) then 0 else 1) ∧
      (∀ e s t, s ≤ t → Registers.approx (some Z) e s ⊆ Registers.approx (some Z) e t) ∧
      ∀ e n m, Registers.Eval (some Z) e n m ↔ ∃ s, (n, m) ∈ Registers.approx (some Z) e s :=
  ⟨Registers.primrec_approx (some Z), fun _ _ _ h => Registers.approx_mono h,
    fun _ _ _ => Registers.eval_iff_exists_approx⟩

/-- **The compilers `s` and `c` of the oracle syntax**, (7.7) and (7.8), primitive recursive
in `Z`: the specialization and recursion constructions use the same wrappers. -/
theorem compilers :
    (PrimrecIn Z fun y => Registers.spec (some Z) (fstN y) (sndN y)) ∧
      (PrimrecIn Z fun y => Registers.comp (some Z) (fstN y) (sndN y)) ∧
      (∀ e a x m, Registers.Eval (some Z) (Registers.spec (some Z) e a) x m ↔
        Registers.Eval (some Z) e (Nat.pair a x) m) ∧
      ∀ e d x m, Registers.Eval (some Z) (Registers.comp (some Z) e d) x m ↔
        ∃ y, Registers.Eval (some Z) d x y ∧ Registers.Eval (some Z) e y m :=
  ⟨Registers.primrec_spec (some Z), Registers.primrec_comp (some Z), Registers.eval_spec (some Z),
    Registers.eval_comp (some Z)⟩

/-- **The exact code `j : G → N` in `RT(K₁^Z)`**: `j(ν(l))` is an oracle program whose graph is
`ν(l)`, and `j` is recursive in `Z`. -/
theorem graphCode (D : CodeData.{v} (realization Z)) :
    TotalIn Z D.code ∧
      ∀ l x m, Registers.Eval (some Z) (D.code l) x m ↔ D.δ ((x, m), l) = true :=
  ⟨D.totalIn_code, D.eval_code⟩

/-- **The enumeration `e ↦ W_e` of the sets c.e. relative to `Z`** is a regular epimorphism of
`RT(K₁^Z)`, with kernel pair equality of domains. -/
theorem isRegularEpi_subsetsCover : IsRegularEpi (subsetsCover.{v} (realization Z)) :=
  Relative.isRegularEpi_subsetsCover (realization Z)

theorem kernelPair_subsetsCover :
    KernelPair (subsetsCover.{v} (realization Z)) (DomEq (some Z)) :=
  Relative.kernelPair_subsetsCover (realization Z)

/-! ## Halting (Theorem 7.19, Corollary 7.20) -/

/-- **The halting set of the oracle programs is c.e. relative to `Z`.** -/
theorem halting_ceIn : CEIn Z {e | ∃ m, Registers.Eval (some Z) e e m} := by
  obtain ⟨w, hw⟩ := Relative.diagonal_ce (o := some Z)
  exact (ceIn_iff_exists_index Z).mpr ⟨w, fun e => (hw e).symm⟩

/-- **Theorem 7.19 relative to `Z`**: the halting set of the oracle programs is not recursive
relative to `Z`. -/
theorem halting_not_recursiveIn : ¬ RecursiveIn Z {e | ∃ m, Registers.Eval (some Z) e e m} := by
  rintro ⟨d, hd, h⟩
  refine Relative.diagonal_not_recursive (o := some Z)
    ⟨fun e => if d e = 0 then 1 else 0, TotalIn.cond hd (TotalIn.const 1) (TotalIn.const 0),
      fun e => ?_⟩
  have he : d e = 0 ↔ ∃ m, Registers.Eval (some Z) e e m := h e
  change (if d e = 0 then 1 else 0) = 1 ↔ _
  rw [← he]
  split_ifs with h0 <;> simp [h0]

/-- **Theorem 7.19 in `RT(K₁^Z)`, internally**: `K` is not decidable. -/
theorem not_isDecidable_diagonalHalting :
    ¬ Truth.IsDecidable truthRepresentation (diagonalHalting.{v} (realization Z)) :=
  Relative.not_isDecidable_diagonalHalting (realization Z)

/-- No decision morphism `N → 2` of `RT(K₁^Z)` classifies `K`. -/
theorem no_decision_diagonalHalting
    (d : (modelNumerals.{0, v} (KZ Z)).N ⟶ (Two.obj truthRepresentation).carrier) :
    ¬ ∀ ⦃T : RealizabilityObject.{0, v} (KZ Z)⦄ (e : T ⟶ (modelNumerals.{0, v} (KZ Z)).N),
      e ≫ d = toUnit T ≫ Two.one truthRepresentation ↔
        (diagonalHalting.{v} (realization Z)).Factors e :=
  Relative.no_decision_diagonalHalting (realization Z) d

/-- **Corollary 7.20 in `RT(K₁^Z)`**: the complement of `K` is not `Σ`-classified. -/
theorem neg_diagonalHalting_not_admissible :
    ¬ Admissible truthRepresentation (sigmaTruth.{0, v} (KZ Z))
      (Truth.neg truthRepresentation (diagonalHalting.{v} (realization Z))) :=
  Relative.neg_diagonalHalting_not_admissible (realization Z)

/-- **Corollary 7.20 in `RT(K₁^Z)`**: the order of the completed function domain is not
`Σ`-classified. -/
theorem order_not_admissible :
    ¬ Admissible truthRepresentation (sigmaTruth.{0, v} (KZ Z))
      (observed (sigmaTruth.{0, v} (KZ Z)) (modelNumerals.{0, v} (KZ Z))
        (realization Z).numerical.modelPrinciples.dominance).dcpo.A.matrix :=
  Relative.order_not_admissible (realization Z)

/-! ## Recursion ((7.10), Theorem 7.21) -/

/-- **(7.10) relative to `Z`**: for `h` partial recursive in `Z` there is `k` primitive recursive
in `Z` with `φ_{k(z)}(x) ≃ h(k(z), z, x)`. -/
theorem exists_recursion {H : ℕ → ℕ → Prop} (hH : PartrecIn Z H) :
    ∃ k, PrimrecIn Z k ∧
      ∀ z x m, Registers.Eval (some Z) (k z) x m ↔ H (Nat.pair (k z) (Nat.pair z x)) m :=
  Relative.exists_recursion (o := some Z) hH

/-- **Theorem 7.21 relative to `Z`**, uniformly in a program `z` for a total `t`. -/
theorem exists_fixedPoint_index :
    ∃ k, PrimrecIn Z k ∧ ∀ z y, Registers.Eval (some Z) z (k z) y →
      ∀ x m, Registers.Eval (some Z) (k z) x m ↔ Registers.Eval (some Z) y x m :=
  Relative.exists_fixedPoint_index (o := some Z)

/-- **Theorem 7.21 in `RT(K₁^Z)`**: every `t : N → N` has a numeral `e` with `q(e) = q(t(e))`. -/
theorem exists_fixedPoint (t : (modelNumerals.{0, v} (KZ Z)).N ⟶ (modelNumerals.{0, v} (KZ Z)).N) :
    ∃ e : ℕ, numPt (KZ Z) e ≫ programCover (realization Z) =
      numPt (KZ Z) e ≫ t ≫ programCover (realization Z) :=
  Relative.exists_fixedPoint (realization Z) t

/-! ## Finite information (Theorem 7.24, Lemmas 7.22 and 7.23, Corollary 7.25) -/

/-- **(7.12) in `RT(K₁^Z)`**: `O_F ≅ Σ^PC`. -/
noncomputable def observationIso :
    ((observed (sigmaTruth.{0, v} (KZ Z)) (modelNumerals.{0, v} (KZ Z))
        (realization Z).numerical.modelPrinciples.dominance).obs :
          RealizabilityObject.{0, v} (KZ Z)) ≅
      (ihom (PC.{v} (realization Z))).obj
        (sigmaTruth.{0, v} (KZ Z) : RealizabilityObject.{0, v} (KZ Z)) :=
  observationIso_programCover (realization Z)

/-- **Saturated `Σ`-predicates on oracle program indices are the observations of `F`**, naturally
in the parameter. -/
noncomputable def indexObservationEquiv (Γ : RealizabilityObject.{0, v} (KZ Z)) :
    {u : (modelNumerals.{0, v} (KZ Z)).N ⊗ Γ ⟶
        (sigmaTruth.{0, v} (KZ Z) : RealizabilityObject.{0, v} (KZ Z)) //
        Respects (programCover.{v} (realization Z)) u} ≃
      (Γ ⟶ ((observed (sigmaTruth.{0, v} (KZ Z)) (modelNumerals.{0, v} (KZ Z))
        (realization Z).numerical.modelPrinciples.dominance).obs :
          RealizabilityObject.{0, v} (KZ Z))) :=
  indexObservationEquiv_programCover (realization Z) Γ

/-- **Corollary 7.25 in `RT(K₁^Z)`**: `O_W ≅ Σ^{PtΣ(W)}`. -/
noncomputable def observationIso_subsets :
    ((EnumerableSubsets.observed (sigmaTruth.{0, v} (KZ Z)) (modelNumerals.{0, v} (KZ Z))
        (realization Z).numerical.modelPrinciples.dominance).obs :
          RealizabilityObject.{0, v} (KZ Z)) ≅
      (ihom (PW.{v} (realization Z))).obj
        (sigmaTruth.{0, v} (KZ Z) : RealizabilityObject.{0, v} (KZ Z)) :=
  observationIso_subsetsCover (realization Z)

/-- **§7.6.1 in `RT(K₁^Z)`**: every `Σ`-predicate on indices and parameters has a staged
semidecision that is total recursive in `Z`. -/
theorem exists_stagedSemidecision
    {K : Subobject ((modelNumerals.{0, v} (KZ Z)).N ⊗ (modelNumerals.{0, v} (KZ Z)).N)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} (KZ Z)) K) :
    ∃ θ : ℕ → ℕ, TotalIn Z θ ∧
      ∀ a e, Accepts θ a e ↔ K.Factors (lift (numPt.{v} (KZ Z) e) (numPt (KZ Z) a)) :=
  Relative.exists_stagedSemidecision (realization Z) hK

/-- **(7.11) in `RT(K₁^Z)`, internally to the predicate**: a saturated `Σ`-predicate holds at
`(e, a)` exactly when it holds at `(j(g), a)` for a finite subgraph `g ⊆ φ_e`. -/
theorem factors_iff_exists_code (D : CodeData.{v} (realization Z))
    {K : Subobject ((modelNumerals.{0, v} (KZ Z)).N ⊗ (modelNumerals.{0, v} (KZ Z)).N)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} (KZ Z)) K)
    (hs : Saturated (programCover.{v} (realization Z)) K) (a e : ℕ) :
    K.Factors (lift (numPt.{v} (KZ Z) e) (numPt (KZ Z) a)) ↔
      ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval (some Z) e n m) ∧
        K.Factors (lift (numPt.{v} (KZ Z) (D.code l)) (numPt (KZ Z) a)) :=
  D.factors_iff_exists_code hK hs a e

/-- **Theorem 7.24 relative to `Z`**: an extensional index set `W` c.e. relative to `Z` is
determined by finite information, `e ∈ W ⇔ ∃g ⊆fin φ_e (j(g) ∈ W)` (7.11). -/
theorem finiteInformation (D : CodeData.{v} (realization Z)) {W : Set ℕ} (hW : CEIn Z W)
    (hext : ∀ e d, ProgEq (some Z) e d → e ∈ W → d ∈ W) (e : ℕ) :
    e ∈ W ↔ ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval (some Z) e n m) ∧
      D.code l ∈ W := by
  obtain ⟨θ, hθ, hA⟩ := (ceIn_iff_stages Z).mp hW
  have hx : Extensional (some Z) θ 0 := fun e d hed he =>
    (hA 0 d).mp (hext e d hed ((hA 0 e).mpr he))
  rw [hA 0 e, D.accepts_iff_exists_code hθ hx]
  simp only [← hA 0]

/-- **Theorem 7.24 relative to `Z`, the converse**: a family `S` of finite graphs c.e. relative to
`Z` pulls back along `q` to an extensional index set c.e. relative to `Z`, by joint search for a
graph in `S` and the computation witnesses of its containment in `φ_e`. -/
theorem ceIn_pullback (D : CodeData.{v} (realization Z)) {S : Set ℕ} (hS : CEIn Z S) :
    CEIn Z {e | ∃ c ∈ S, ∀ n m, D.δ ((n, m), c) = true → Registers.Eval (some Z) e n m} ∧
      ∀ e d, ProgEq (some Z) e d →
        (∃ c ∈ S, ∀ n m, D.δ ((n, m), c) = true → Registers.Eval (some Z) e n m) →
          ∃ c ∈ S, ∀ n m, D.δ ((n, m), c) = true → Registers.Eval (some Z) d n m := by
  refine ⟨?_, fun e d hed ⟨c, hc, hce⟩ => ⟨c, hc, fun n m h => (hed n m).mp (hce n m h)⟩⟩
  obtain ⟨σ, hσ, hS⟩ := (ceIn_iff_stages Z).mp hS
  obtain ⟨θ, hθ, h⟩ := D.exists_traceStages hσ
  refine (ceIn_iff_stages Z).mpr ⟨θ, hθ, fun a e => ?_⟩
  rw [h]
  change (∃ c ∈ S, _) ↔ _
  simp only [hS a]

/-- **Corollary 7.25 relative to `Z`**: an index set of sets c.e. relative to `Z` that is c.e.
relative to `Z` and respects `W_e = W_d` has the form `W_e ∈ A ⇔ ∃F ⊆fin W_e (F ∈ S)`. -/
theorem finiteInformation_dom (D : CodeData.{v} (realization Z)) {W : Set ℕ} (hW : CEIn Z W)
    (hext : ∀ e d, DomEq (some Z) e d → e ∈ W → d ∈ W) (e : ℕ) :
    e ∈ W ↔ ∃ l, DomSub (some Z) (D.code l) e ∧ D.code l ∈ W := by
  obtain ⟨θ, hθ, hA⟩ := (ceIn_iff_stages Z).mp hW
  have hx : ExtensionalDom (some Z) θ 0 := fun e d hed he =>
    (hA 0 d).mp (hext e d hed ((hA 0 e).mpr he))
  rw [hA 0 e, D.accepts_iff_exists_code_dom hθ hx]
  simp only [← hA 0]

/-- **Lemma 7.22 relative to `Z`, switching**: the witness transformation is partial recursive in
`Z`, and terminates with the required hits on every input satisfying the premises. -/
theorem switchWitness {θ : ℕ → ℕ} (hθ : TotalIn Z θ) :
    PartrecIn Z (SwitchWitness (o := some Z) hθ) ∧
      ∀ {a f g s : ℕ}, Extensional (some Z) θ a → ProgSub (some Z) f g → StageHit θ a f s →
        (∃ y, SwitchWitness (o := some Z) hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y) ∧
          ∀ y, SwitchWitness (o := some Z) hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y →
            StageHit θ a (switchProgram (o := some Z) hθ (Nat.pair a (Nat.pair f g))) (fstN y) ∧
              StageHit θ a g (sndN y) :=
  ⟨partrecIn_switchWitness (o := some Z) hθ,
    fun hext hfg hs => switchWitness_spec (o := some Z) hθ hext hfg hs⟩

/-- **Lemma 7.23 relative to `Z`, freezing**: the witness transformation is partial recursive in
`Z`, and returns a finite subgraph of `φ_f` with a hit at its code. -/
theorem freezeWitness (D : CodeData.{v} (realization Z)) {θ : ℕ → ℕ} (hθ : TotalIn Z θ) :
    PartrecIn Z (D.FreezeWitness hθ) ∧
      ∀ {a f s : ℕ}, Extensional (some Z) θ a → StageHit θ a f s →
        (∃ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y) ∧
          ∀ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y →
            (∀ n m, D.δ ((n, m), fstN y) = true → Registers.Eval (some Z) f n m) ∧
              StageHit θ a (D.code (fstN y)) (fstN (sndN y)) ∧
                D.Θ ((f, fstN y), sndN (sndN y)) = true :=
  ⟨D.partrecIn_freezeWitness hθ, fun hext hs => D.freezeWitness_spec hθ hext hs⟩

/-- **(7.11) relative to `Z`, the reverse transformation**: switching from `j(g)` to `e` is
partial recursive in `Z` and returns a hit at `e`. -/
theorem extendWitness (D : CodeData.{v} (realization Z)) {θ : ℕ → ℕ} (hθ : TotalIn Z θ) :
    PartrecIn Z (D.ExtendWitness hθ) ∧
      ∀ {a l e t : ℕ}, Extensional (some Z) θ a →
        (∀ n m, D.δ ((n, m), l) = true → Registers.Eval (some Z) e n m) →
          StageHit θ a (D.code l) t →
          (∃ y, D.ExtendWitness hθ (Nat.pair (Nat.pair a (Nat.pair l e)) t) y) ∧
            ∀ y, D.ExtendWitness hθ (Nat.pair (Nat.pair a (Nat.pair l e)) t) y →
              StageHit θ a e (sndN y) :=
  ⟨D.partrecIn_extendWitness hθ, fun hext hl ht => D.extendWitness_spec hθ hext hl ht⟩

/-- **Corollary 7.25 relative to `Z`, the witness transformations**: switching is correct for
`W_f ⊆ W_g`, and freezing returns the required finite subset. -/
theorem subsetWitnesses (D : CodeData.{v} (realization Z)) {θ : ℕ → ℕ} (hθ : TotalIn Z θ)
    {a f g s : ℕ} (hext : ExtensionalDom (some Z) θ a) (hs : StageHit θ a f s) :
    (DomSub (some Z) f g →
      (∃ y, SwitchWitness (o := some Z) hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y) ∧
        ∀ y, SwitchWitness (o := some Z) hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y →
          StageHit θ a (switchProgram (o := some Z) hθ (Nat.pair a (Nat.pair f g))) (fstN y) ∧
            StageHit θ a g (sndN y)) ∧
      (∃ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y) ∧
        ∀ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y →
          DomSub (some Z) (D.code (fstN y)) f ∧
            StageHit θ a (D.code (fstN y)) (fstN (sndN y)) ∧
              D.Θ ((f, fstN y), sndN (sndN y)) = true :=
  ⟨fun hfg => switchWitness_spec_dom (o := some Z) hθ hext hfg hs,
    D.freezeWitness_spec_dom hθ hext hs⟩

/-! ## Rice (Theorem 7.26) -/

/-- **Theorem 7.26 relative to `Z`**: an extensional index set of oracle programs that is
recursive relative to `Z` is trivial. -/
theorem rice {A : Set ℕ} (hA : RecursiveIn Z A)
    (hext : ∀ e e', ProgEq (some Z) e e' → e ∈ A → e' ∈ A) (e e' : ℕ) : e ∈ A ↔ e' ∈ A :=
  Relative.rice (realization Z) hA hext e e'

/-- **Theorem 7.26 relative to `Z`**: the index set of a nontrivial extensional property of the
partial functions recursive in `Z` is not recursive relative to `Z`. -/
theorem not_recursiveIn_of_nontrivial {A : Set ℕ}
    (hext : ∀ e e', ProgEq (some Z) e e' → e ∈ A → e' ∈ A) {e₁ e₂ : ℕ} (h₁ : e₁ ∈ A)
    (h₂ : e₂ ∉ A) : ¬ RecursiveIn Z A :=
  Relative.not_recursive_of_nontrivial (realization Z) hext h₁ h₂

/-- **Theorem 7.26 relative to `Z` for the sets c.e. relative to `Z`.** -/
theorem rice_subsets {A : Set ℕ} (hA : RecursiveIn Z A)
    (hext : ∀ e e', DomEq (some Z) e e' → e ∈ A → e' ∈ A) (e e' : ℕ) : e ∈ A ↔ e' ∈ A :=
  Relative.rice_subsets (realization Z) hA hext e e'

theorem not_recursiveIn_of_nontrivial_subsets {A : Set ℕ}
    (hext : ∀ e e', DomEq (some Z) e e' → e ∈ A → e' ∈ A) {e₁ e₂ : ℕ} (h₁ : e₁ ∈ A)
    (h₂ : e₂ ∉ A) : ¬ RecursiveIn Z A :=
  Relative.not_recursive_of_nontrivial_subsets (realization Z) hext h₁ h₂

/-- **Theorem 7.26 in `RT(K₁^Z)`, internally**: a decidable predicate on indices and parameters,
saturated along `q`, does not depend on the index. -/
theorem rice_programCover {Γ : RealizabilityObject.{0, v} (KZ Z)}
    {K : Subobject ((modelNumerals.{0, v} (KZ Z)).N ⊗ Γ)}
    (hK : Truth.IsDecidable truthRepresentation K)
    (hs : Saturated (programCover.{v} (realization Z)) K) :
    ∃ D : Subobject Γ, K = pull (snd _ Γ) D :=
  Relative.rice_programCover (realization Z) hK hs

theorem rice_subsetsCover {Γ : RealizabilityObject.{0, v} (KZ Z)}
    {K : Subobject ((modelNumerals.{0, v} (KZ Z)).N ⊗ Γ)}
    (hK : Truth.IsDecidable truthRepresentation K)
    (hs : Saturated (subsetsCover.{v} (realization Z)) K) :
    ∃ D : Subobject Γ, K = pull (snd _ Γ) D :=
  Relative.rice_subsetsCover (realization Z) hK hs

/-! ## Myhill–Shepherdson (Theorem 7.27, Corollary 7.28) -/

/-- **Theorem 7.27 relative to `Z`**: an extensional total `t` recursive in `Z` extends uniquely to
an effective Scott-continuous operation `F → F` of `RT(K₁^Z)`, with `F(q(e)) = q(t(e))`. -/
theorem myhillShepherdson {t : ℕ → ℕ} (ht : TotalIn Z t)
    (hext : ∀ e d, ProgEq (some Z) e d → ProgEq (some Z) (t e) (t d)) :
    ∃! F : FObs.{v} (realization Z) ⟶ FObs.{v} (realization Z),
      programCover (realization Z) ≫ ptMap' F =
        numQ (numeralsMap.{v} t ((tracked_iff_totalIn Z).mpr ht)) ≫
          programCover (realization Z) :=
  Relative.myhillShepherdson (realization Z) _ hext

/-- **Corollary 7.28 relative to `Z`.** -/
theorem myhillShepherdson_subsets {t : ℕ → ℕ} (ht : TotalIn Z t)
    (hext : ∀ e d, DomEq (some Z) e d → DomEq (some Z) (t e) (t d)) :
    ∃! F : WObs.{v} (realization Z) ⟶ WObs.{v} (realization Z),
      subsetsCover (realization Z) ≫ ptMap' F =
        numQ (numeralsMap.{v} t ((tracked_iff_totalIn Z).mpr ht)) ≫
          subsetsCover (realization Z) :=
  Relative.myhillShepherdson_subsets (realization Z) _ hext

/-- **(7.13) relative to `Z`, the converse**: every effective Scott-continuous operation `F → F`
of `RT(K₁^Z)` is induced by an extensional total function recursive in `Z`. -/
theorem exists_index_lift (F : FObs.{v} (realization Z) ⟶ FObs.{v} (realization Z)) :
    ∃ (t : ℕ → ℕ) (ht : Tracked (KZ Z) t), TotalIn Z t ∧
      (∀ e d, ProgEq (some Z) e d → ProgEq (some Z) (t e) (t d)) ∧
      programCover (realization Z) ≫ ptMap' F =
        numQ (numeralsMap.{v} t ht) ≫ programCover (realization Z) := by
  have := isRegularEpi_programCover.{v} Z
  obtain ⟨t, ht, htZ, h⟩ := Relative.exists_index_lift (realization Z)
    (programCover.{v} (realization Z)) (restrictEquiv (realization Z) F)
  exact ⟨t, ht, htZ, fun e d hed => ext_of_index_lift _ (kernelPair_programCover.{v} Z) ht h hed,
    h.symm⟩

/-- **(7.13) for `W` relative to `Z`, the converse.** -/
theorem exists_index_lift_subsets (F : WObs.{v} (realization Z) ⟶ WObs.{v} (realization Z)) :
    ∃ (t : ℕ → ℕ) (ht : Tracked (KZ Z) t), TotalIn Z t ∧
      (∀ e d, DomEq (some Z) e d → DomEq (some Z) (t e) (t d)) ∧
      subsetsCover (realization Z) ≫ ptMap' F =
        numQ (numeralsMap.{v} t ht) ≫ subsetsCover (realization Z) := by
  have := isRegularEpi_subsetsCover.{v} Z
  obtain ⟨t, ht, htZ, h⟩ := Relative.exists_index_lift (realization Z)
    (subsetsCover.{v} (realization Z)) (restrictEquiv_subsets (realization Z) F)
  exact ⟨t, ht, htZ, fun e d hed => ext_of_index_lift _ (kernelPair_subsetsCover.{v} Z) ht h hed,
    h.symm⟩

/-- **(7.15) relative to `Z`**: for an extensional total `t` recursive in `Z`,
`c ⊆ F(φ_e) ⇔ ∃b ⊆fin φ_e (c ⊆ F(b))`. -/
theorem matrix_iff (D : CodeData.{v} (realization Z)) {t : ℕ → ℕ} (ht : TotalIn Z t)
    (hext : ∀ e d, ProgEq (some Z) e d → ProgEq (some Z) (t e) (t d)) (c e : ℕ) :
    (∀ n m, D.δ ((n, m), c) = true → Registers.Eval (some Z) (t e) n m) ↔
      ∃ b, (∀ n m, D.δ ((n, m), b) = true → Registers.Eval (some Z) e n m) ∧ D.Matrix t b c :=
  D.matrix_iff ht hext c e

end EffectiveDomainTheory.Relative.OracleModel
