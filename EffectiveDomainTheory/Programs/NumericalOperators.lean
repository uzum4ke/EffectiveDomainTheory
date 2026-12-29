import EffectiveDomainTheory.Programs.NumericalRice

/-!
# Effective continuous operators: Myhill–Shepherdson (Theorem 44.2, Corollary 44.3)

Theorem 44.2 (Myhill–Shepherdson): "Let `t : N → N` be total computable and extensional in the
sense that `φ_e = φ_d ⇒ φ_{t(e)} = φ_{t(d)}`. The induced operation on partial computable functions
extends uniquely to an effective Scott-continuous operation on the dcpo of all partial functions
`N ⇀ N`. Categorically, restriction induces a bijection `EDcpoΣ(Eff)(F, F) ≅ Eff(PC, PC)` (44.1)."

## The bijection (44.1)

* `restrictEquiv`: **restriction to effective points is a bijection** `EDcpoΣ(F, F) ≅ (PC → PC)`,
  by Corollary 36.4 (`IntrinsicTheory.extension`); `restrictEquiv_subsets` for `W`.
* Theorem 44.2, proof: The extensional map `qt` descends through the kernel pair of `q` to
  `f : PC → PC`; conversely a map of effective points lifts through the modest program-name cover
  by Lemma 4.6: `exists_unique_descent_index`, and conversely `exists_index_lift`, a lift to a
  total `t : N → N` which is extensional (`ext_of_index_lift`), for every cover with a given
  kernel pair (`programCover`, and `subsetsCover` for Corollary 44.3). The lift here uses
  projectivity of the program cover, not the choice-free lift of Lemma 4.6.
* `myhillShepherdson`: **Theorem 44.2**, the unique effective Scott-continuous extension of the
  operation induced by `t`; `myhillShepherdson_subsets`: **Corollary 44.3**.

## The finite-information matrix (44.2)–(44.3)

For an extensional total recursive `t` (`CodeData`, finite graphs by list codes `ν(l)`):

* `matrixStages`: **`c ⊆ F(φ_e)` is c.e. uniformly in `(e, c)`** (a staged semidecision of
  `ν(c) ⊆ φ_{t(e)}`), and **extensional in `e`** (`extensional_matrix`).
* `progSub_apply`: **`F` is monotone on partial recursive functions** (Lemma 43.1 for the
  matrix predicates).
* **(44.2)** `M(b, c) ⇔ c ⊆ F(b)` at `j(b)`: rows are ideals of finite subgraphs (`matrix_lower`,
  `matrix_empty`, `matrix_directed`) and the family is monotone in `b` (`matrix_mono`).
* **(44.3) on effective programs** (`matrix_iff`): `c ⊆ F(f) ⇔ ∃b ⊆fin f (c ⊆ F(b))`, by
  Theorem 43.3, with **the matrix witness transformations** (`matrixFreezeWitness_spec`,
  `matrixExtendWitness_spec`): freezing and switching for the matrix predicates, uniform in `c`.
* **(44.3) on ideals of finite graphs** (`extIdeal`): `F(I)(c) ⇔ ∃b [I(b) ∧ M(b, c)]` preserves
  unions (`extIdeal_iUnion`), sends ideals to ideals (`isIdeal_extIdeal`), agrees with `F` on
  effective programs (`extIdeal_eval`, the ideal of finite subgraphs of `φ_e`: `isIdeal_idealOf`,
  where finite unions of compatible finite input subgraphs supply directedness), and is the
  unique such operation determined by its values on finite principal ideals (`extIdeal_unique`).
* **The external formula** `F(f) = ⋃_{b ⊆fin f} F(b)` (`extOp`), the union of the ideal (44.3)
  (`extOp_iff_extIdeal`): it agrees with `φ_{t(e)}` on
  `φ_e` (`extOp_eval`), is monotone (`extOp_mono`), and **its values are functional even for
  noncomputable `f`** (`extOp_functional`): two finite input subgraphs have a finite compatible
  union `b`, and monotonicity places both output pieces in `F(b)`.
* **Corollary 44.3**, externally (`extOpSubsets`): `F(A) = ⋃{T(F) | F ⊆fin A}` agrees with
  `W_{t(e)}` on `W_e` (`extOpSubsets_eval`), by Corollary 43.5 applied to the finite output
  observations `n ∈ T(−)` (`memberStages`); it is monotone (`extOpSubsets_mono`) and unique
  by finite subset density (`extOpSubsets_unique`).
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
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn Decided Least partrecIn_least)
open ObservedDcpo (pts ptMap')
open Descent

variable {p : RelativePCA ℕ} {o : Registers.Syntax}
variable (R : RegisterRealization p o)

/-! ## (44.1): effective maps are point maps -/

/-- `F` of `RT(p)` as an observed dcpo. -/
abbrev FObs : ObservedDcpo truthRepresentation (sigmaTruth.{0, v} p) :=
  FunctionObject.observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance

/-- `W` of `RT(p)` as an observed dcpo. -/
abbrev WObs : ObservedDcpo truthRepresentation (sigmaTruth.{0, v} p) :=
  EnumerableSubsets.observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance

/-- **(44.1)**: restriction to effective points is a bijection `EDcpoΣ(F, F) ≅ Eff(PC, PC)`
(Corollary 36.4). -/
def restrictEquiv : (FObs.{v} R ⟶ FObs.{v} R) ≃ (PC.{v} R ⟶ PC.{v} R) where
  toFun F := ptMap' F
  invFun f :=
    ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension f).exists.choose
  left_inv F := ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension
    (ptMap' F)).unique
      ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension
        (ptMap' F)).exists.choose_spec rfl
  right_inv f :=
    ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension f).exists.choose_spec

/-- **(44.1) for `W`**: `EDcpoΣ(W, W) ≅ Eff(PtΣ W, PtΣ W)`. -/
def restrictEquiv_subsets : (WObs.{v} R ⟶ WObs.{v} R) ≃ (PW.{v} R ⟶ PW.{v} R) where
  toFun F := ptMap' F
  invFun f := ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension_subsets
    f).exists.choose
  left_inv F := ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension_subsets
    (ptMap' F)).unique
      ((R.numerical.modelPrinciples.intrinsicTheory (partialMaps R)).extension_subsets
        (ptMap' F)).exists.choose_spec rfl
  right_inv f := ((R.numerical.modelPrinciples.intrinsicTheory
    (partialMaps R)).extension_subsets f).exists.choose_spec

/-! ## Lifting and descending index maps -/

section Index

/-- A cover of `P` by numerals whose kernel pair is the relation `E` on codes. -/
def KernelPair {P : RealizabilityObject.{0, v} p} (q : (modelNumerals.{0, v} p).N ⟶ P)
    (E : ℕ → ℕ → Prop) : Prop :=
  ∀ {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p),
    numQ α ≫ q = numQ β ≫ q ↔ ∀ x, E (α x).down (β x).down

theorem kernelPair_programCover : KernelPair (programCover.{v} R) (ProgEq o) :=
  fun α β => programCover_eq_iff_eval R α β

theorem kernelPair_subsetsCover : KernelPair (subsetsCover.{v} R) (DomEq o) :=
  fun α β => subsetsCover_eq_iff R α β

variable {P : RealizabilityObject.{0, v} p} (q : (modelNumerals.{0, v} p).N ⟶ P)
  {E : ℕ → ℕ → Prop}

include R in
/-- **An arrow `P → P` lifts along a cover `q : N ↠ P` to a total recursive `t : N → N`**: `N` is
projective, and a map of numerals is tracked. -/
theorem exists_index_lift [IsRegularEpi q] (f : P ⟶ P) :
    ∃ (t : ℕ → ℕ) (ht : Tracked p t), TotalIn o.oracle t ∧
      numQ (numeralsMap.{v} t ht) ≫ q = q ≫ f := by
  obtain ⟨l, hl⟩ := regularProjective_quotientObject (numerals.{0, v} p) q (q ≫ f)
  obtain ⟨α, hα⟩ := exists_numerals_lift (V := numerals.{0, v} p) l
  have ht := tracked_numeralsHom α
  refine ⟨_, ht, R.totalIn_of_tracked ht, ?_⟩
  have e : numeralsMap.{v} (fun n => (α (ULift.up n)).down) ht = α :=
    Assembly.Hom.ext fun _ => rfl
  rw [e, hα, hl]

/-- **Equality after `q` is the extensionality of the lift**: a lift of an arrow `P → P`
preserves the kernel pair. -/
theorem ext_of_index_lift (hker : KernelPair q E) {t : ℕ → ℕ} (ht : Tracked p t) {f : P ⟶ P}
    (hf : numQ (numeralsMap.{v} t ht) ≫ q = q ≫ f) {e d : ℕ} (hed : E e d) : E (t e) (t d) := by
  have h₁ : numPt.{v} p e ≫ q = numPt p d ≫ q := (hker _ _).mpr fun _ => hed
  have h₂ : numPt.{v} p (t e) ≫ q = numPt p (t d) ≫ q := by
    have k₁ := numPt_comp_numQ (p := p) e (numeralsMap.{v} t ht)
    have k₂ := numPt_comp_numQ (p := p) d (numeralsMap.{v} t ht)
    change _ = numPt.{v} p (t e) at k₁
    change _ = numPt.{v} p (t d) at k₂
    rw [← k₁, ← k₂, Category.assoc, Category.assoc, hf, reassoc_of% h₁]
  exact (hker _ _).mp h₂ PUnit.unit

/-- **An extensional total recursive `t` descends uniquely to an arrow `P → P`** (Proposition
39.3, with the trivial parameter). -/
theorem exists_unique_descent_index [IsRegularEpi q] (hker : KernelPair q E) {t : ℕ → ℕ}
    (ht : Tracked p t) (hext : ∀ e d, E e d → E (t e) (t d)) :
    ∃! f : P ⟶ P, q ≫ f = numQ (numeralsMap.{v} t ht) ≫ q := by
  have hu : Respects q (fst (modelNumerals.{0, v} p).N (𝟙_ (RealizabilityObject.{0, v} p)) ≫
      numQ (numeralsMap.{v} t ht) ≫ q) := by
    intro T b b' γ hbb
    simp only [← Category.assoc, lift_fst]
    obtain ⟨W, _, d, hd⟩ := exists_partitioned_cover T
    obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ b)
    obtain ⟨α', hα'⟩ := exists_numerals_lift (d ≫ b')
    have h₁ : numQ α ≫ q = numQ α' ≫ q := by
      rw [hα, hα', Category.assoc, Category.assoc, hbb]
    have h₂ : numQ (α ≫ numeralsMap.{v} t ht) ≫ q = numQ (α' ≫ numeralsMap.{v} t ht) ≫ q :=
      (hker _ _).mpr fun w => hext _ _ ((hker _ _).mp h₁ w)
    rw [numQ_comp, numQ_comp] at h₂
    change (numQ α ≫ _) ≫ q = (numQ α' ≫ _) ≫ q at h₂
    rw [hα, hα'] at h₂
    refine (cancel_epi d).mp ?_
    simpa only [Category.assoc] using h₂
  have hmain : q ≫ lift (𝟙 P) (toUnit P) ≫ descend q _ hu =
      numQ (numeralsMap.{v} t ht) ≫ q := by
    have k := lift_descend q _ hu (𝟙 _) (toUnit _)
    rw [Category.id_comp] at k
    rw [← Category.assoc, comp_lift, Category.comp_id, comp_toUnit, k, ← Category.assoc,
      lift_fst, Category.id_comp]
  exact ⟨_, hmain, fun f' hf' => (cancel_epi q).mp (hf'.trans hmain.symm)⟩

end Index

/-! ## Theorem 44.2 and Corollary 44.3, internally -/

/-- **Theorem 44.2 (Myhill–Shepherdson).** For a total recursive `t` that is extensional,
`φ_e = φ_d ⇒ φ_{t(e)} = φ_{t(d)}`, the induced operation on partial recursive functions extends
uniquely to an effective Scott-continuous operation `F → F`: its restriction to effective points
satisfies `F(q(e)) = q(t(e))`. -/
theorem myhillShepherdson {t : ℕ → ℕ} (ht : Tracked p t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) :
    ∃! F : FObs.{v} R ⟶ FObs.{v} R,
      programCover R ≫ ptMap' F = numQ (numeralsMap.{v} t ht) ≫ programCover R := by
  have := isRegularEpi_programCover R
  obtain ⟨f, hf, hfu⟩ := exists_unique_descent_index (programCover R) (kernelPair_programCover R)
    ht hext
  refine ⟨(restrictEquiv R).symm f, ?_, fun F hF => ?_⟩
  · change programCover R ≫ restrictEquiv R ((restrictEquiv R).symm f) = _
    rw [Equiv.apply_symm_apply]
    exact hf
  · rw [Equiv.eq_symm_apply]
    exact hfu _ hF

/-- **Corollary 44.3.** Every tracked operation on indices of c.e. sets that respects `W_e = W_d`
has a unique effective Scott-continuous extension `W → W`. -/
theorem myhillShepherdson_subsets {t : ℕ → ℕ} (ht : Tracked p t)
    (hext : ∀ e d, DomEq o e d → DomEq o (t e) (t d)) :
    ∃! F : WObs.{v} R ⟶ WObs.{v} R,
      subsetsCover R ≫ ptMap' F = numQ (numeralsMap.{v} t ht) ≫ subsetsCover R := by
  have := isRegularEpi_subsetsCover R
  obtain ⟨f, hf, hfu⟩ := exists_unique_descent_index (subsetsCover R) (kernelPair_subsetsCover R)
    ht hext
  refine ⟨(restrictEquiv_subsets R).symm f, ?_, fun F hF => ?_⟩
  · change subsetsCover R ≫ restrictEquiv_subsets R ((restrictEquiv_subsets R).symm f) = _
    rw [Equiv.apply_symm_apply]
    exact hf
  · rw [Equiv.eq_symm_apply]
    exact hfu _ hF

/-! ## The finite-information matrix -/

namespace CodeData

variable {R} (D : CodeData.{v} R) {t : ℕ → ℕ}

theorem exists_matrixStages (ht : TotalIn o.oracle t) :
    ∃ θ : ℕ → ℕ, TotalIn o.oracle θ ∧
      ∀ c e s, StageHit θ c e s ↔ D.Θ ((t e, c), s) = true := by
  obtain ⟨θ, hθ, k⟩ := R.decided_bits₃ D.tracked_Θ (f := fun y => t (fstN (sndN y)))
    (g := fun y => fstN y) (h := fun y => sndN (sndN y)) (ht.comp (by totalIn_proj))
    (by totalIn_proj) (by totalIn_proj)
  refine ⟨θ, hθ, fun c e s => ?_⟩
  have := k (Nat.pair c (Nat.pair e s))
  simp only [Oracle.fstN_pair, Oracle.sndN_pair] at this
  exact this

/-- **The matrix predicates `c ⊆ F(φ_e)` as one staged semidecision**, with parameter `c` and index
`e`: stage `s` verifies `ν(c) ⊆ φ_{t(e)}`. -/
def matrixStages (ht : TotalIn o.oracle t) : ℕ → ℕ := (D.exists_matrixStages ht).choose

theorem totalIn_matrixStages (ht : TotalIn o.oracle t) : TotalIn o.oracle (D.matrixStages ht) :=
  (D.exists_matrixStages ht).choose_spec.1

theorem stageHit_matrixStages (ht : TotalIn o.oracle t) (c e s : ℕ) :
    StageHit (D.matrixStages ht) c e s ↔ D.Θ ((t e, c), s) = true :=
  (D.exists_matrixStages ht).choose_spec.2 c e s

/-- **`c ⊆ F(φ_e)` is c.e., uniformly in `(e, c)`.** -/
theorem accepts_matrixStages (ht : TotalIn o.oracle t) (c e : ℕ) :
    Accepts (D.matrixStages ht) c e ↔
      ∀ n m, D.δ ((n, m), c) = true → Registers.Eval o (t e) n m := by
  unfold Accepts
  simp only [D.stageHit_matrixStages ht]
  exact D.exists_Θ_iff (t e) c

/-- **`c ⊆ F(φ_e)` is extensional in `e`.** -/
theorem extensional_matrix (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) (c : ℕ) :
    Extensional o (D.matrixStages ht) c := by
  intro e d hed he
  rw [D.accepts_matrixStages] at he ⊢
  exact fun n m h => (hext e d hed n m).mp (he n m h)

include D in
/-- **`F` is monotone on partial recursive functions**: every finite piece of `F(f)` is a finite
semidecidable observation and persists under `f ⊆ g` (Lemma 43.1 for the matrix predicates). -/
theorem progSub_apply (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) {e e' : ℕ}
    (hee : ProgSub o e e') : ProgSub o (t e) (t e') := by
  intro n m h
  obtain ⟨c, hc, hnm⟩ := exists_code_of_eval R D.graphDecision h
  have k := accepts_of_progSub (D.totalIn_matrixStages ht) (D.extensional_matrix ht hext c) hee
    ((D.accepts_matrixStages ht c e).mpr hc)
  exact (D.accepts_matrixStages ht c e').mp k n m hnm

/-! ### (44.2): `M(b, c) ⇔ c ⊆ F(b)` -/

variable (t) in
/-- **The matrix (44.2)** on codes of finite graphs, `b` read through its canonical index
`j(b)`. -/
def Matrix (b c : ℕ) : Prop :=
  ∀ n m, D.δ ((n, m), c) = true → Registers.Eval o (t (D.code b)) n m

theorem matrix_iff_accepts (ht : TotalIn o.oracle t) (b c : ℕ) :
    D.Matrix t b c ↔ Accepts (D.matrixStages ht) c (D.code b) :=
  (D.accepts_matrixStages ht c (D.code b)).symm

/-- Rows are lower sets of finite graphs. -/
theorem matrix_lower {b c c' : ℕ} (hcc : ∀ n m, D.δ ((n, m), c') = true → D.δ ((n, m), c) = true)
    (h : D.Matrix t b c) : D.Matrix t b c' :=
  fun n m hnm => h n m (hcc n m hnm)

/-- Rows contain the empty graph. -/
theorem matrix_empty (b : ℕ) : D.Matrix t b D.c₀ := fun n m h => by
  rw [D.empty] at h
  cases h

/-- **Rows are directed**: two finite pieces of `F(b)` lie in a common finite piece. -/
theorem matrix_directed {b c₁ c₂ : ℕ} (h₁ : D.Matrix t b c₁) (h₂ : D.Matrix t b c₂) :
    ∃ c₃, D.Matrix t b c₃ ∧ (∀ n m, D.δ ((n, m), c₁) = true → D.δ ((n, m), c₃) = true) ∧
      ∀ n m, D.δ ((n, m), c₂) = true → D.δ ((n, m), c₃) = true :=
  exists_upperCode R D.graphDecision h₁ h₂

/-- **The family is monotone in `b`.** -/
theorem matrix_mono (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) {b b' c : ℕ}
    (hbb : ∀ n m, D.δ ((n, m), b) = true → D.δ ((n, m), b') = true) (h : D.Matrix t b c) :
    D.Matrix t b' c := fun n m hnm =>
  D.progSub_apply ht hext (fun x y hxy => (D.eval_code b' x y).mpr
    (hbb x y ((D.eval_code b x y).mp hxy))) n m (h n m hnm)

/-- **(44.3) on effective programs**: `c ⊆ F(f) ⇔ ∃b ⊆fin f (c ⊆ F(b))`, by Theorem 43.3 for the
matrix predicate. -/
theorem matrix_iff (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) (c e : ℕ) :
    (∀ n m, D.δ ((n, m), c) = true → Registers.Eval o (t e) n m) ↔
      ∃ b, (∀ n m, D.δ ((n, m), b) = true → Registers.Eval o e n m) ∧ D.Matrix t b c := by
  rw [← D.accepts_matrixStages ht,
    D.accepts_iff_exists_code (D.totalIn_matrixStages ht) (D.extensional_matrix ht hext c)]
  simp only [D.matrix_iff_accepts ht]

/-- **The matrix witness transformation, freezing**: from a hit `s` of `c ⊆ F(φ_e)`, the freezing
witness transformation with parameter `c` terminates and returns a finite subgraph `ν(b) ⊆ φ_e`
with a hit of `M(b, c)`. -/
theorem matrixFreezeWitness_spec (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d))
    {c e s : ℕ} (hs : StageHit (D.matrixStages ht) c e s) :
    (∃ y, D.FreezeWitness (D.totalIn_matrixStages ht) (Nat.pair (Nat.pair c e) s) y) ∧
      ∀ y, D.FreezeWitness (D.totalIn_matrixStages ht) (Nat.pair (Nat.pair c e) s) y →
        (∀ n m, D.δ ((n, m), fstN y) = true → Registers.Eval o e n m) ∧
          D.Θ ((t (D.code (fstN y)), c), fstN (sndN y)) = true ∧
            D.Θ ((e, fstN y), sndN (sndN y)) = true := by
  obtain ⟨h₁, h₂⟩ := D.freezeWitness_spec (D.totalIn_matrixStages ht)
    (D.extensional_matrix ht hext c) hs
  refine ⟨h₁, fun y hy => ?_⟩
  obtain ⟨hl, hh, hv⟩ := h₂ y hy
  exact ⟨hl, (D.stageHit_matrixStages ht _ _ _).mp hh, hv⟩

/-- **The matrix witness transformation, extension**: from `ν(b) ⊆ φ_e` and a hit of `M(b, c)`,
the extension witness transformation terminates and returns a hit of `c ⊆ F(φ_e)`. -/
theorem matrixExtendWitness_spec (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d))
    {b c e s : ℕ} (hb : ∀ n m, D.δ ((n, m), b) = true → Registers.Eval o e n m)
    (hs : D.Θ ((t (D.code b), c), s) = true) :
    (∃ y, D.ExtendWitness (D.totalIn_matrixStages ht) (Nat.pair (Nat.pair c (Nat.pair b e)) s) y) ∧
      ∀ y, D.ExtendWitness (D.totalIn_matrixStages ht) (Nat.pair (Nat.pair c (Nat.pair b e)) s) y →
        D.Θ ((t e, c), sndN y) = true := by
  obtain ⟨h₁, h₂⟩ := D.extendWitness_spec (D.totalIn_matrixStages ht)
    (D.extensional_matrix ht hext c) hb ((D.stageHit_matrixStages ht _ _ _).mpr hs)
  exact ⟨h₁, fun y hy => (D.stageHit_matrixStages ht _ _ _).mp (h₂ y hy)⟩

/-! ### The external formula -/

variable (t) in
/-- **The extension of the operation to all partial functions**, `F(f) = ⋃_{b ⊆fin f} F(b)`. -/
def extOp (f : ℕ → ℕ → Prop) (n m : ℕ) : Prop :=
  ∃ b, (∀ x y, D.δ ((x, y), b) = true → f x y) ∧ Registers.Eval o (t (D.code b)) n m

/-- **The extension agrees with `F` on effective programs**: `F(φ_e) = φ_{t(e)}`. -/
theorem extOp_eval (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) (e n m : ℕ) :
    D.extOp t (Registers.Eval o e) n m ↔ Registers.Eval o (t e) n m := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact D.progSub_apply ht hext (fun x y hxy => hb x y ((D.eval_code b x y).mp hxy)) n m h
  · intro h
    obtain ⟨c, hc, hnm⟩ := exists_code_of_eval R D.graphDecision h
    obtain ⟨b, hb, hbc⟩ := (D.matrix_iff ht hext c e).mp hc
    exact ⟨b, hb, hbc n m hnm⟩

theorem extOp_mono {f g : ℕ → ℕ → Prop} (hfg : ∀ x y, f x y → g x y) {n m : ℕ}
    (h : D.extOp t f n m) : D.extOp t g n m := by
  obtain ⟨b, hb, hbm⟩ := h
  exact ⟨b, fun x y hxy => hfg x y (hb x y hxy), hbm⟩

/-- A program for the union of two compatible finite graphs. -/
theorem exists_unionProgram {b₁ b₂ : ℕ}
    (hc : ∀ x y y', D.δ ((x, y), b₁) = true → D.δ ((x, y'), b₂) = true → y = y') :
    ∃ w, ∀ n m, Registers.Eval o w n m ↔ D.δ ((n, m), b₁) = true ∨ D.δ ((n, m), b₂) = true := by
  have hP : Decided o.oracle fun u =>
      D.δ ((fstN u, sndN u), b₁) = true ∨ D.δ ((fstN u, sndN u), b₂) = true :=
    Decided.or (R.decided_bits₃ D.tracked_δ (by totalIn_proj) (by totalIn_proj)
        (Oracle.TotalIn.const b₁))
      (R.decided_bits₃ D.tracked_δ (by totalIn_proj) (by totalIn_proj) (Oracle.TotalIn.const b₂))
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o) (partrecIn_least hP)
  refine ⟨w, fun n m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have k := ((hw n m).mpr h).1
    simpa only [Oracle.fstN_pair, Oracle.sndN_pair] using k
  · refine (hw n m).mp ⟨by simpa only [Oracle.fstN_pair, Oracle.sndN_pair] using h,
      fun i hi hPi => ?_⟩
    simp only [Oracle.fstN_pair, Oracle.sndN_pair] at hPi
    have him : i = m := by
      rcases hPi with h₁ | h₂ <;> rcases h with h₁' | h₂'
      · exact graphDecision_functional D.graphDecision h₁ h₁'
      · exact hc _ _ _ h₁ h₂'
      · exact (hc _ _ _ h₁' h₂).symm
      · exact graphDecision_functional D.graphDecision h₂ h₂'
    omega

/-- `ν(b) ⊆ ν(b')`. -/
def Sub (b b' : ℕ) : Prop := ∀ n m, D.δ ((n, m), b) = true → D.δ ((n, m), b') = true

/-- **Finite unions of compatible finite input subgraphs**: two compatible finite graphs have a
finite union. -/
theorem exists_unionCode {b₁ b₂ : ℕ}
    (hc : ∀ x y y', D.δ ((x, y), b₁) = true → D.δ ((x, y'), b₂) = true → y = y') :
    ∃ b₃, (∀ n m, D.δ ((n, m), b₃) = true → D.δ ((n, m), b₁) = true ∨ D.δ ((n, m), b₂) = true) ∧
      D.Sub b₁ b₃ ∧ D.Sub b₂ b₃ := by
  obtain ⟨w, hw⟩ := D.exists_unionProgram hc
  obtain ⟨b₃, h₃, h₁₃, h₂₃⟩ := exists_upperCode R D.graphDecision (e := w)
    (fun n m h => (hw n m).mpr (Or.inl h)) (fun n m h => (hw n m).mpr (Or.inr h))
  exact ⟨b₃, fun n m h => (hw n m).mp (h₃ n m h), h₁₃, h₂₃⟩

theorem progSub_code {b b' : ℕ} (h : D.Sub b b') : ProgSub o (D.code b) (D.code b') :=
  fun x y hxy => (D.eval_code _ x y).mpr (h x y ((D.eval_code _ x y).mp hxy))

/-- **The values of the extension are functional even for noncomputable `f`**: two finite input
subgraphs have a finite compatible union `b`, and monotonicity places both corresponding output
pieces in `F(b)`. -/
theorem extOp_functional (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d))
    {f : ℕ → ℕ → Prop} (hf : ∀ x y y', f x y → f x y' → y = y') {n m m' : ℕ}
    (h : D.extOp t f n m) (h' : D.extOp t f n m') : m = m' := by
  obtain ⟨b₁, hb₁, k₁⟩ := h
  obtain ⟨b₂, hb₂, k₂⟩ := h'
  obtain ⟨b₃, -, h₁₃, h₂₃⟩ := D.exists_unionCode
    (fun x y y' hy hy' => hf x y y' (hb₁ x y hy) (hb₂ x y' hy'))
  exact (D.progSub_apply ht hext (D.progSub_code h₁₃) n m k₁).det
    (D.progSub_apply ht hext (D.progSub_code h₂₃) n m' k₂)

/-! ### (44.3) on ideals of finite graphs -/

/-- **An ideal of finite partial graphs**, as a predicate on list codes. -/
structure IsIdeal (I : ℕ → Prop) : Prop where
  lower : ∀ {b b'}, D.Sub b' b → I b → I b'
  nonempty : ∃ b, I b
  directed : ∀ {b₁ b₂}, I b₁ → I b₂ → ∃ b₃, I b₃ ∧ D.Sub b₁ b₃ ∧ D.Sub b₂ b₃

/-- The ideal of finite subgraphs of a partial function `f`. -/
def idealOf (f : ℕ → ℕ → Prop) (b : ℕ) : Prop := ∀ x y, D.δ ((x, y), b) = true → f x y

/-- The finite principal ideal `↓b`. -/
def principal (b : ℕ) (b' : ℕ) : Prop := D.Sub b' b

/-- **The finite subgraphs of a partial function form an ideal**: finite unions of finite input
subgraphs supply directedness. -/
theorem isIdeal_idealOf {f : ℕ → ℕ → Prop} (hf : ∀ x y y', f x y → f x y' → y = y') :
    D.IsIdeal (D.idealOf f) where
  lower hbb hb x y h := hb x y (hbb x y h)
  nonempty := ⟨D.c₀, fun x y h => by rw [D.empty] at h; cases h⟩
  directed {b₁ b₂} h₁ h₂ := by
    obtain ⟨b₃, h₃, h₁₃, h₂₃⟩ := D.exists_unionCode
      (fun x y y' hy hy' => hf x y y' (h₁ x y hy) (h₂ x y' hy'))
    refine ⟨b₃, fun x y h => ?_, h₁₃, h₂₃⟩
    rcases h₃ x y h with h | h
    · exact h₁ x y h
    · exact h₂ x y h

/-- **The principal ideal of `b` is the ideal of the effective point `j(b)`.** -/
theorem principal_eq_idealOf (b : ℕ) : D.principal b = D.idealOf (Registers.Eval o (D.code b)) :=
  funext fun _ => propext ⟨fun h x y hxy => (D.eval_code b x y).mpr (h x y hxy),
    fun h x y hxy => (D.eval_code b x y).mp (h x y hxy)⟩

variable (t) in
/-- **(44.3)**: the extension of the matrix to ideals, `F(I)(c) ⇔ ∃b [I(b) ∧ M(b, c)]`. -/
def extIdeal (I : ℕ → Prop) (c : ℕ) : Prop := ∃ b, I b ∧ D.Matrix t b c

/-- **(44.3) agrees with `F` on effective programs**: `F(q(e))(c) ⇔ c ⊆ φ_{t(e)}`. -/
theorem extIdeal_eval (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) (e c : ℕ) :
    D.extIdeal t (D.idealOf (Registers.Eval o e)) c ↔
      ∀ n m, D.δ ((n, m), c) = true → Registers.Eval o (t e) n m :=
  (D.matrix_iff ht hext c e).symm

theorem extIdeal_mono {I I' : ℕ → Prop} (hII : ∀ b, I b → I' b) {c : ℕ} (h : D.extIdeal t I c) :
    D.extIdeal t I' c :=
  let ⟨b, hb, hbc⟩ := h
  ⟨b, hII b hb, hbc⟩

/-- **(44.3) preserves unions**, in particular directed unions of ideals. -/
theorem extIdeal_iUnion {ι : Sort*} (I : ι → ℕ → Prop) (c : ℕ) :
    D.extIdeal t (fun b => ∃ k, I k b) c ↔ ∃ k, D.extIdeal t (I k) c :=
  ⟨fun ⟨b, ⟨k, hk⟩, hbc⟩ => ⟨k, b, hk, hbc⟩, fun ⟨k, b, hk, hbc⟩ => ⟨b, ⟨k, hk⟩, hbc⟩⟩

/-- **The values of (44.3) are ideals**: rows of the matrix are ideals and the family is monotone,
so directedness of the input ideal gives directedness of the output. -/
theorem isIdeal_extIdeal (ht : TotalIn o.oracle t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) {I : ℕ → Prop} (hI : D.IsIdeal I) :
    D.IsIdeal (D.extIdeal t I) where
  lower hcc := fun ⟨b, hb, hbc⟩ => ⟨b, hb, D.matrix_lower hcc hbc⟩
  nonempty := let ⟨b, hb⟩ := hI.nonempty; ⟨D.c₀, b, hb, D.matrix_empty b⟩
  directed {c₁ c₂} h₁ h₂ := by
    obtain ⟨b₁, hb₁, k₁⟩ := h₁
    obtain ⟨b₂, hb₂, k₂⟩ := h₂
    obtain ⟨b₃, hb₃, h₁₃, h₂₃⟩ := hI.directed hb₁ hb₂
    obtain ⟨c₃, k₃, hc₁, hc₂⟩ := D.matrix_directed (D.matrix_mono ht hext h₁₃ k₁)
      (D.matrix_mono ht hext h₂₃ k₂)
    exact ⟨c₃, ⟨b₃, hb₃, k₃⟩, hc₁, hc₂⟩

/-- **Uniqueness of the extension**: an operation on ideals that is determined by its values on
finite principal ideals (every ideal is the directed union of its finite principal ideals, and
the operation preserves directed unions) and agrees with `F` on effective programs is (44.3). -/
theorem extIdeal_unique {G : (ℕ → Prop) → ℕ → Prop}
    (hcont : ∀ I, D.IsIdeal I → ∀ c, G I c ↔ ∃ b, I b ∧ G (D.principal b) c)
    (hpts : ∀ e c, G (D.idealOf (Registers.Eval o e)) c ↔
      ∀ n m, D.δ ((n, m), c) = true → Registers.Eval o (t e) n m)
    {I : ℕ → Prop} (hI : D.IsIdeal I) (c : ℕ) : G I c ↔ D.extIdeal t I c := by
  rw [hcont I hI]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [D.principal_eq_idealOf, hpts]
  rfl

/-- **The external formula** `F(f) = ⋃_{b ⊆fin f} F(b)` is the union of the ideal (44.3). -/
theorem extOp_iff_extIdeal (f : ℕ → ℕ → Prop) (n m : ℕ) :
    D.extOp t f n m ↔ ∃ c, D.δ ((n, m), c) = true ∧ D.extIdeal t (D.idealOf f) c := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨c, hc, hnm⟩ := exists_code_of_eval R D.graphDecision h
    exact ⟨c, hnm, b, hb, hc⟩
  · rintro ⟨c, hnm, b, hb, hbc⟩
    exact ⟨b, hb, hbc n m hnm⟩

end CodeData

/-! ### Corollary 44.3, externally -/

section Members

variable {t : ℕ → ℕ}

theorem exists_memberStages (ht : TotalIn o.oracle t) :
    ∃ θ : ℕ → ℕ, TotalIn o.oracle θ ∧
      ∀ n e s, StageHit θ n e s ↔ Registers.T o (t e) n (fstN s) (sndN s) := by
  obtain ⟨θ, hθ, k⟩ := Registers.decided_T o (f := fun y => t (fstN (sndN y)))
    (g := fun y => fstN y) (h := fun y => fstN (sndN (sndN y)))
    (k := fun y => sndN (sndN (sndN y))) (ht.comp (by totalIn_proj)) (by totalIn_proj)
    (by totalIn_proj) (by totalIn_proj)
  refine ⟨θ, hθ, fun n e s => ?_⟩
  have := k (Nat.pair n (Nat.pair e s))
  simp only [Oracle.fstN_pair, Oracle.sndN_pair] at this
  exact this

/-- **The finite output observations `n ∈ T(W_e)` as one staged semidecision**, with parameter
`n`. -/
def memberStages (ht : TotalIn o.oracle t) : ℕ → ℕ := (exists_memberStages ht).choose

theorem totalIn_memberStages (ht : TotalIn o.oracle t) : TotalIn o.oracle (memberStages ht) :=
  (exists_memberStages ht).choose_spec.1

theorem stageHit_memberStages (ht : TotalIn o.oracle t) (n e s : ℕ) :
    StageHit (memberStages ht) n e s ↔ Registers.T o (t e) n (fstN s) (sndN s) :=
  (exists_memberStages ht).choose_spec.2 n e s

theorem accepts_memberStages (ht : TotalIn o.oracle t) (n e : ℕ) :
    Accepts (memberStages ht) n e ↔ ∃ m, Registers.Eval o (t e) n m := by
  unfold Accepts
  simp only [stageHit_memberStages ht]
  exact ⟨fun ⟨s, hs⟩ => ⟨_, _, hs⟩, fun ⟨m, s, hs⟩ => ⟨Nat.pair s m, by simpa using hs⟩⟩

theorem extensionalDom_member (ht : TotalIn o.oracle t)
    (hext : ∀ e d, DomEq o e d → DomEq o (t e) (t d)) (n : ℕ) :
    ExtensionalDom o (memberStages ht) n := by
  intro e d hed he
  rw [accepts_memberStages] at he ⊢
  exact (hext e d hed n).mp he

end Members

namespace CodeData

variable {R} (D : CodeData.{v} R) {t : ℕ → ℕ}

variable (t) in
/-- **The extension of a tracked extensional operation on c.e. sets to all subsets of `N`**: the
union of its values on the finite subsets `dom ν(b)` of the argument. -/
def extOpSubsets (A : Set ℕ) : Set ℕ :=
  {n | ∃ b, (∀ x y, D.δ ((x, y), b) = true → x ∈ A) ∧ ∃ m, Registers.Eval o (t (D.code b)) n m}

/-- **Corollary 44.3: the extension agrees with `T` on c.e. sets**, `T̂(W_e) = W_{t(e)}`, by
Corollary 43.5 for each finite output observation. -/
theorem extOpSubsets_eval (ht : TotalIn o.oracle t)
    (hext : ∀ e d, DomEq o e d → DomEq o (t e) (t d)) (e n : ℕ) :
    n ∈ D.extOpSubsets t {x | ∃ m, Registers.Eval o e x m} ↔ ∃ m, Registers.Eval o (t e) n m := by
  rw [← accepts_memberStages ht, D.accepts_iff_exists_code_dom (totalIn_memberStages ht)
    (extensionalDom_member ht hext n)]
  simp only [extOpSubsets, Set.mem_ofPred_eq, accepts_memberStages ht, D.domSub_code_iff]

/-- **Uniqueness of the extension to `P(N)`** (finite subset density): an operation determined by
its values on the finite subsets `dom ν(b)` of the argument that agrees with `T` on c.e. sets is
the union of its values on finite subsets. -/
theorem extOpSubsets_unique {G : Set ℕ → Set ℕ}
    (hcont : ∀ A n, n ∈ G A ↔ ∃ b, (∀ x y, D.δ ((x, y), b) = true → x ∈ A) ∧
      n ∈ G {x | ∃ m, D.δ ((x, m), b) = true})
    (hpts : ∀ e, G {x | ∃ m, Registers.Eval o e x m} = {n | ∃ m, Registers.Eval o (t e) n m})
    (A : Set ℕ) : G A = D.extOpSubsets t A := by
  ext n
  rw [hcont]
  simp only [extOpSubsets, Set.mem_ofPred_eq]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  have e : {x | ∃ m, D.δ ((x, m), b) = true} = {x | ∃ m, Registers.Eval o (D.code b) x m} :=
    Set.ext fun x => (D.dom_code b x).symm
  rw [e, hpts]
  rfl

theorem extOpSubsets_mono {A B : Set ℕ} (hAB : A ⊆ B) : D.extOpSubsets t A ⊆ D.extOpSubsets t B :=
  fun _ ⟨b, hb, hm⟩ => ⟨b, fun x y h => hAB (hb x y h), hm⟩

end CodeData

end EffectiveDomainTheory.Relative
