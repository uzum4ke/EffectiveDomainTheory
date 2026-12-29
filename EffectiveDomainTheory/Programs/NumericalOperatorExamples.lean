import EffectiveDomainTheory.Programs.NumericalObservations

/-!
# Example 44.4: a direct-image operator and a finite trigger

Example 44.4: Let `R ⊆ N × N` be c.e., and define on arbitrary subsets
`T_R(A) = {m | ∃n [n ∈ A ∧ R(n, m)]}`. This is monotone and preserves directed unions by
interchange of existential quantifiers. Its finite trace matrix is
`M_R(F, G) ⇔ ∀m ∈ G ∃n ∈ F R(n, m)`. Both quantifiers displayed here range over finite sets, so
this is a c.e. predicate of finite codes. Its rows are ideals of finite subsets of `T_R(F)`, and
its dependence on `F` is monotone. Hence it is an effective map by the algebraic instance of
Theorem 20.1. On a name enumerating `A`, a program dovetails that enumeration with the enumeration
of `R`, outputting `m` when a matching pair is discovered. The resulting compiler is an
implementation of `PtΣ(T_R)` over the enumeration cover of `PtΣ(W)`. Its adequacy follows from the
same existential formula.

§44.1, after the example: Finite-information operators need not preserve arbitrary unions. For
example, define `T(A) = {n ∈ N | n = 0 ∧ 0 ∈ A ∧ 1 ∈ A}`. This positive formula defines an
effective operator. It preserves directed unions [...]. It does not preserve the union of `{0}` and
`{1}` [...]. Its single nontrivial finite input trigger is `{0, 1}`.

The c.e. relation is `R(n, m) ⇔ ⟨n, m⟩ ∈ W_r` for an index `r`; finite subsets are presented as
`dom ν(b)` (§43.2).

## The direct image

* `directImage`: `T_R(A)`; monotone (`directImage_mono`) and union preserving
  (`directImage_iUnion`), in particular directed continuous.
* `directCompiler`: **the compiler** `e ↦ t_R(e)`, dovetailing the enumeration `W_e` with the
  enumeration of `R`; **adequacy** `W_{t_R(e)} = T_R(W_e)` (`dom_directCompiler`), hence
  extensionality, and `myhillShepherdson_directImage`: **the compiler implements the unique
  effective Scott-continuous operator** over the enumeration cover of `PtΣ(W)` (Corollary 44.3).
* `DirectMatrix`: **the finite trace matrix** `M_R(F, G)`; it is **c.e.** as the basic test
  `G ⊆ W_{t_R(j(F))}` (`directMatrix_iff_accepts`); **rows are ideals** of finite subsets of
  `T_R(F)` (`directMatrix_lower`, `directMatrix_empty`, `directMatrix_directed`, using finite
  unions of finite subsets, `exists_unionDomCode`), and **monotone in `F`** (`directMatrix_mono`).
* `directImage_eq_extOpSubsets`: **`T_R` is the union of its values on finite subsets**, the
  extension formula of Corollary 44.3.

## The finite trigger

* `finiteTrigger`: `T(A)`; `triggerCompiler` with `dom_triggerCompiler`: **an effective operator**
  (`myhillShepherdson_finiteTrigger`); **directed continuity** (`finiteTrigger_iUnion`); **not
  union preserving** (`finiteTrigger_union`); **its single nontrivial finite trigger is `{0, 1}`**
  (`finiteTrigger_nonempty_iff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn Decided Least partrecIn_least
  partrecIn_leastOut exists_least exists_least_iff)
open ObservedDcpo (ptMap')

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Search programs -/

/-- **A dovetailed search**: an index which on `y` returns `0` once a witness `j` of `Q⟨y, j⟩` is
found. -/
theorem exists_searchIndex {Q : ℕ → Prop} (hQ : Decided o.oracle Q) :
    ∃ w, ∀ y m, Registers.Eval o w y m ↔ m = 0 ∧ ∃ j, Q (Nat.pair y j) := by
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o)
    (partrecIn_leastOut hQ (u := fun _ => 0) (TotalIn.const 0))
  refine ⟨w, fun y m => (hw y m).symm.trans ?_⟩
  rw [exists_least_iff (u := fun _ => 0) fun _ _ _ _ => rfl]
  exact ⟨fun ⟨j, hj, hm⟩ => ⟨hm, j, hj⟩, fun ⟨hm, j, hj⟩ => ⟨j, hj, hm⟩⟩

/-- **The finite set `{n}`** has a code. -/
theorem exists_singletonCode {R : RegisterRealization p o} (D : CodeData.{v} R) (n : ℕ) :
    ∃ b, ∀ x, (∃ y, D.δ ((x, y), b) = true) ↔ x = n := by
  obtain ⟨w, hw⟩ := exists_searchIndex (o := o) (Q := fun u => fstN u = n)
    (Decided.eq (by totalIn_proj) (TotalIn.const n))
  have hw' : ∀ x m, Registers.Eval o w x m ↔ m = 0 ∧ x = n := fun x m => by
    rw [hw]
    simp only [Oracle.fstN_pair, exists_const]
  obtain ⟨b, hb, hnb⟩ := exists_code_of_eval R D.graphDecision ((hw' n 0).mpr ⟨rfl, rfl⟩)
  exact ⟨b, fun x => ⟨fun ⟨y, h⟩ => ((hw' x y).mp (hb x y h)).2, fun h => ⟨0, h ▸ hnb⟩⟩⟩

/-! ## The direct image -/

/-- **The direct image** `T_R(A) = {m | ∃n [n ∈ A ∧ R(n, m)]}`. -/
def directImage (R : ℕ → ℕ → Prop) (A : Set ℕ) : Set ℕ := {m | ∃ n ∈ A, R n m}

theorem directImage_mono (R : ℕ → ℕ → Prop) {A B : Set ℕ} (h : A ⊆ B) :
    directImage R A ⊆ directImage R B :=
  fun _ ⟨n, hn, hr⟩ => ⟨n, h hn, hr⟩

/-- **`T_R` preserves unions**, in particular directed unions, by interchange of existential
quantifiers. -/
theorem directImage_iUnion (R : ℕ → ℕ → Prop) {ι : Sort*} (A : ι → Set ℕ) :
    directImage R (⋃ i, A i) = ⋃ i, directImage R (A i) := by
  ext m
  simp only [directImage, Set.mem_iUnion]
  exact ⟨fun ⟨n, ⟨i, hi⟩, hr⟩ => ⟨i, n, hi, hr⟩, fun ⟨i, n, hi, hr⟩ => ⟨n, ⟨i, hi⟩, hr⟩⟩

variable (o) in
/-- `R(n, m) ⇔ ⟨n, m⟩ ∈ W_r`. -/
def ceRel (r n m : ℕ) : Prop := ∃ z, Registers.Eval o r (Nat.pair n m) z

variable (o) in
theorem exists_directIndex (r : ℕ) : ∃ w, ∀ e m z, Registers.Eval o w (Nat.pair e m) z ↔
    z = 0 ∧ ∃ n, (∃ m₀, Registers.Eval o e n m₀) ∧ ceRel o r n m := by
  -- `u = ⟨⟨e, m⟩, ⟨⟨n, ⟨s₀, m₀⟩⟩, ⟨s₁, m₁⟩⟩⟩`.
  obtain ⟨w, hw⟩ := exists_searchIndex (o := o) (Q := fun u =>
      Registers.T o (fstN (fstN u)) (fstN (fstN (sndN u))) (fstN (sndN (fstN (sndN u))))
          (sndN (sndN (fstN (sndN u)))) ∧
        Registers.T o r (Nat.pair (fstN (fstN (sndN u))) (sndN (fstN u)))
          (fstN (sndN (sndN u))) (sndN (sndN (sndN u))))
    (Decided.and (Registers.decided_T o (by totalIn_proj) (by totalIn_proj) (by totalIn_proj)
        (by totalIn_proj))
      (Registers.decided_T o (TotalIn.const r)
        (TotalIn.mkPair (by totalIn_proj) (by totalIn_proj)) (by totalIn_proj)
        (by totalIn_proj)))
  refine ⟨w, fun e m z => ?_⟩
  rw [hw]
  simp only [Oracle.fstN_pair, Oracle.sndN_pair, ceRel, Registers.Eval]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, h₀, h₁⟩
    exact ⟨_, ⟨_, _, h₀⟩, _, _, h₁⟩
  · rintro ⟨n, ⟨m₀, s₀, h₀⟩, m₁, s₁, h₁⟩
    exact ⟨Nat.pair (Nat.pair n (Nat.pair s₀ m₀)) (Nat.pair s₁ m₁), by
      simp only [Oracle.fstN_pair, Oracle.sndN_pair]
      exact ⟨h₀, h₁⟩⟩

variable (o) in
/-- **The compiler of `T_R`**: `t_R(e)` dovetails the enumeration `W_e` with the enumeration of
`R`, and halts at `m` when a matching pair is discovered. -/
def directCompiler (r e : ℕ) : ℕ := Registers.spec o (exists_directIndex o r).choose e

/-- **Adequacy of the compiler**: `W_{t_R(e)} = T_R(W_e)`. -/
theorem dom_directCompiler (r e m : ℕ) :
    (∃ z, Registers.Eval o (directCompiler o r e) m z) ↔
      m ∈ directImage (ceRel o r) {n | ∃ m₀, Registers.Eval o e n m₀} := by
  simp only [directCompiler, Registers.eval_spec, (exists_directIndex o r).choose_spec,
    exists_eq_left]
  rfl

theorem totalIn_directCompiler (r : ℕ) : TotalIn o.oracle (directCompiler o r) :=
  ((Registers.primrec_spec o).totalIn.comp
    (TotalIn.mkPair (TotalIn.const (exists_directIndex o r).choose) TotalIn.id)).congr
      fun y m => by simp [directCompiler]

theorem domEq_directCompiler (r : ℕ) {e d : ℕ} (h : DomEq o e d) :
    DomEq o (directCompiler o r e) (directCompiler o r d) := fun m => by
  rw [dom_directCompiler, dom_directCompiler]
  have : {n | ∃ m₀, Registers.Eval o e n m₀} = {n | ∃ m₀, Registers.Eval o d n m₀} :=
    Set.ext fun n => h n
  rw [this]

/-- **The compiler implements `PtΣ(T_R)` over the enumeration cover of `PtΣ(W)`**: it induces the
unique effective Scott-continuous operator `W → W` with `T_R(W_e) = W_{t_R(e)}` (Corollary 44.3). -/
theorem myhillShepherdson_directImage (R : RegisterRealization p o) (r : ℕ) :
    ∃! F : WObs.{v} R ⟶ WObs.{v} R, subsetsCover R ≫ ptMap' F =
      numQ (numeralsMap.{v} (directCompiler o r) (R.tracked (totalIn_directCompiler r))) ≫
        subsetsCover R :=
  myhillShepherdson_subsets R _ fun _ _ => domEq_directCompiler r

namespace CodeData

variable {R : RegisterRealization p o} (D : CodeData.{v} R)

/-- **`T_R` is the union of its values on finite subsets** of the argument, the extension formula
of Corollary 44.3: the singleton `{n}` is a finite subset. -/
theorem directImage_eq_extOpSubsets (r : ℕ) (A : Set ℕ) :
    directImage (ceRel o r) A = D.extOpSubsets (directCompiler o r) A := by
  ext m
  constructor
  · rintro ⟨n, hn, hr⟩
    obtain ⟨b, hb⟩ := exists_singletonCode D n
    refine ⟨b, fun x y h => (hb x).mp ⟨y, h⟩ ▸ hn, (dom_directCompiler r _ m).mpr ⟨n, ?_, hr⟩⟩
    obtain ⟨y, hy⟩ := (hb n).mpr rfl
    exact ⟨y, (D.eval_code b n y).mpr hy⟩
  · rintro ⟨b, hb, hm⟩
    obtain ⟨n, ⟨y, hy⟩, hr⟩ := (dom_directCompiler r _ m).mp hm
    exact ⟨n, hb n y ((D.eval_code b n y).mp hy), hr⟩

/-- **The finite trace matrix** `M_R(F, G) ⇔ ∀m ∈ G ∃n ∈ F R(n, m)` at `F = dom ν(b)`,
`G = dom ν(c)`. -/
def DirectMatrix (r b c : ℕ) : Prop :=
  ∀ m y, D.δ ((m, y), c) = true → ∃ n x, D.δ ((n, x), b) = true ∧ ceRel o r n m

/-- **`M_R` is a c.e. predicate of finite codes**: it is the basic test `G ⊆ W_{t_R(j(F))}`. -/
theorem directMatrix_iff_accepts (r b c : ℕ) :
    D.DirectMatrix r b c ↔ Accepts D.subsetStages c (directCompiler o r (D.code b)) := by
  rw [D.accepts_subsetStages, D.domSub_code_iff]
  refine forall₂_congr fun m y => imp_congr_right fun _ => ?_
  rw [dom_directCompiler]
  simp only [directImage, Set.mem_ofPred_eq, D.dom_code]
  exact ⟨fun ⟨n, x, hx, hr⟩ => ⟨n, ⟨x, hx⟩, hr⟩, fun ⟨n, ⟨x, hx⟩, hr⟩ => ⟨n, x, hx, hr⟩⟩

/-- `dom ν(c) ⊆ dom ν(c')`. -/
def DomSubCode (c c' : ℕ) : Prop :=
  ∀ m y, D.δ ((m, y), c) = true → ∃ y', D.δ ((m, y'), c') = true

/-- **Rows of `M_R` are lower.** -/
theorem directMatrix_lower {r b c c' : ℕ} (hcc : D.DomSubCode c' c) (h : D.DirectMatrix r b c) :
    D.DirectMatrix r b c' := fun m y hy =>
  let ⟨_, hy'⟩ := hcc m y hy
  h m _ hy'

/-- **Rows of `M_R` contain the empty subset.** -/
theorem directMatrix_empty (r b : ℕ) : D.DirectMatrix r b D.c₀ := fun m y h => by
  rw [D.empty] at h
  cases h

/-- **The dependence of `M_R` on `F` is monotone.** -/
theorem directMatrix_mono {r b b' c : ℕ} (hbb : D.DomSubCode b b') (h : D.DirectMatrix r b c) :
    D.DirectMatrix r b' c := fun m y hy =>
  let ⟨n, x, hx, hr⟩ := h m y hy
  let ⟨x', hx'⟩ := hbb n x hx
  ⟨n, x', hx', hr⟩

/-- **A finite subset of the domain of a program lies in the domain of one finite subgraph.** -/
theorem exists_code_of_finite {w : ℕ} {F : Set ℕ} (hF : F.Finite)
    (h : ∀ n ∈ F, ∃ m, Registers.Eval o w n m) :
    ∃ c, (∀ n m, D.δ ((n, m), c) = true → Registers.Eval o w n m) ∧
      ∀ n ∈ F, ∃ m, D.δ ((n, m), c) = true := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨D.c₀, fun n m h => (by rw [D.empty] at h; cases h), fun _ h => h.elim⟩
  | @insert n F _ _ ih =>
    obtain ⟨c, hc, hcF⟩ := ih fun x hx => h x (Set.mem_insert_of_mem n hx)
    obtain ⟨m, hm⟩ := h n (Set.mem_insert n F)
    obtain ⟨c', hc', hnc'⟩ := exists_code_of_eval R D.graphDecision hm
    obtain ⟨c₃, h₃, h₁₃, h₂₃⟩ := exists_upperCode R D.graphDecision hc hc'
    refine ⟨c₃, h₃, fun x hx => ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨m, h₂₃ x m hnc'⟩
    · obtain ⟨y, hy⟩ := hcF x hx
      exact ⟨y, h₁₃ x y hy⟩

/-- **Finite unions of finite subsets**: `dom ν(c₁) ∪ dom ν(c₂)` is the domain of a finite
graph. -/
theorem exists_unionDomCode (c₁ c₂ : ℕ) : ∃ c₃, ∀ n,
    (∃ m, D.δ ((n, m), c₃) = true) ↔ (∃ m, D.δ ((n, m), c₁) = true) ∨
      ∃ m, D.δ ((n, m), c₂) = true := by
  obtain ⟨w, hw⟩ := exists_searchIndex (o := o) (Q := fun u =>
      D.δ ((fstN u, fstN (sndN u)), c₁) = true ∨ D.δ ((fstN u, sndN (sndN u)), c₂) = true)
    (Decided.or (R.decided_bits₃ D.tracked_δ (by totalIn_proj) (by totalIn_proj)
        (TotalIn.const c₁))
      (R.decided_bits₃ D.tracked_δ (by totalIn_proj) (by totalIn_proj) (TotalIn.const c₂)))
  have hdom : ∀ n, (∃ m, Registers.Eval o w n m) ↔
      (∃ m, D.δ ((n, m), c₁) = true) ∨ ∃ m, D.δ ((n, m), c₂) = true := fun n => by
    simp only [hw, Oracle.fstN_pair, Oracle.sndN_pair, exists_eq_left]
    constructor
    · rintro ⟨j, h | h⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
    · rintro (⟨m, h⟩ | ⟨m, h⟩)
      · exact ⟨Nat.pair m 0, by simp only [Oracle.fstN_pair]; exact Or.inl h⟩
      · exact ⟨Nat.pair 0 m, by simp only [Oracle.sndN_pair]; exact Or.inr h⟩
  have hF : {n | (∃ m, D.δ ((n, m), c₁) = true) ∨ ∃ m, D.δ ((n, m), c₂) = true}.Finite :=
    (finite_dom D.graphDecision c₁).union (finite_dom D.graphDecision c₂)
  obtain ⟨c₃, h₃, hF₃⟩ := D.exists_code_of_finite hF fun n hn => (hdom n).mpr hn
  exact ⟨c₃, fun n => ⟨fun ⟨m, hm⟩ => (hdom n).mp ⟨m, h₃ n m hm⟩, fun hn => hF₃ n hn⟩⟩

/-- **Rows of `M_R` are directed**: finite unions of finite subsets supply directedness. -/
theorem directMatrix_directed {r b c₁ c₂ : ℕ} (h₁ : D.DirectMatrix r b c₁)
    (h₂ : D.DirectMatrix r b c₂) :
    ∃ c₃, D.DirectMatrix r b c₃ ∧ D.DomSubCode c₁ c₃ ∧ D.DomSubCode c₂ c₃ := by
  obtain ⟨c₃, h₃⟩ := D.exists_unionDomCode c₁ c₂
  refine ⟨c₃, fun m y hy => ?_, fun m y hy => (h₃ m).mpr (Or.inl ⟨y, hy⟩),
    fun m y hy => (h₃ m).mpr (Or.inr ⟨y, hy⟩)⟩
  rcases (h₃ m).mp ⟨y, hy⟩ with ⟨y', hy'⟩ | ⟨y', hy'⟩
  · exact h₁ m y' hy'
  · exact h₂ m y' hy'

end CodeData

/-! ## The finite trigger -/

/-- **The finite trigger** `T(A) = {n | n = 0 ∧ 0 ∈ A ∧ 1 ∈ A}`. -/
def finiteTrigger (A : Set ℕ) : Set ℕ := {n | n = 0 ∧ 0 ∈ A ∧ 1 ∈ A}

theorem finiteTrigger_mono {A B : Set ℕ} (h : A ⊆ B) : finiteTrigger A ⊆ finiteTrigger B :=
  fun _ ⟨hn, h₀, h₁⟩ => ⟨hn, h h₀, h h₁⟩

/-- **`T` preserves directed unions**: two membership witnesses in a directed union occur
together in one member. -/
theorem finiteTrigger_iUnion {ι : Type*} [Nonempty ι] {A : ι → Set ℕ}
    (hA : Directed (· ⊆ ·) A) : finiteTrigger (⋃ i, A i) = ⋃ i, finiteTrigger (A i) := by
  ext n
  simp only [finiteTrigger, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, ⟨i, hi⟩, ⟨j, hj⟩⟩
    obtain ⟨k, hik, hjk⟩ := hA i j
    exact ⟨k, hn, hik hi, hjk hj⟩
  · rintro ⟨i, hn, hi, hj⟩
    exact ⟨hn, ⟨i, hi⟩, ⟨i, hj⟩⟩

/-- **`T` does not preserve the union of `{0}` and `{1}`**: each separate output is empty, while
the output at their union contains `0`. -/
theorem finiteTrigger_union :
    finiteTrigger ({0} ∪ {1}) ≠ finiteTrigger {0} ∪ finiteTrigger {1} := by
  intro h
  have h₀ : (0 : ℕ) ∈ finiteTrigger ({0} ∪ {1}) := ⟨rfl, Or.inl rfl, Or.inr rfl⟩
  rw [h] at h₀
  rcases h₀ with ⟨-, -, h₁⟩ | ⟨-, h₀, -⟩
  · exact absurd (Set.mem_singleton_iff.mp h₁) (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h₀) (by decide)

/-- **The single nontrivial finite input trigger of `T` is `{0, 1}`.** -/
theorem finiteTrigger_nonempty_iff (A : Set ℕ) : (finiteTrigger A).Nonempty ↔ {0, 1} ⊆ A := by
  constructor
  · rintro ⟨_, -, h₀, h₁⟩
    exact Set.insert_subset h₀ (Set.singleton_subset_iff.mpr h₁)
  · intro h
    exact ⟨0, rfl, h (Set.mem_insert 0 _), h (Set.mem_insert_of_mem 0 rfl)⟩

variable (o) in
theorem exists_triggerIndex : ∃ w, ∀ e n z, Registers.Eval o w (Nat.pair e n) z ↔
    z = 0 ∧ n ∈ finiteTrigger {x | ∃ m, Registers.Eval o e x m} := by
  -- `u = ⟨⟨e, n⟩, ⟨⟨s₀, m₀⟩, ⟨s₁, m₁⟩⟩⟩`.
  obtain ⟨w, hw⟩ := exists_searchIndex (o := o) (Q := fun u =>
      sndN (fstN u) = 0 ∧
        Registers.T o (fstN (fstN u)) 0 (fstN (fstN (sndN u))) (sndN (fstN (sndN u))) ∧
        Registers.T o (fstN (fstN u)) 1 (fstN (sndN (sndN u))) (sndN (sndN (sndN u))))
    (Decided.and (Decided.eq (by totalIn_proj) (TotalIn.const 0))
      (Decided.and (Registers.decided_T o (by totalIn_proj) (TotalIn.const 0) (by totalIn_proj)
          (by totalIn_proj))
        (Registers.decided_T o (by totalIn_proj) (TotalIn.const 1) (by totalIn_proj)
          (by totalIn_proj))))
  refine ⟨w, fun e n z => ?_⟩
  rw [hw]
  simp only [Oracle.fstN_pair, Oracle.sndN_pair, finiteTrigger, Set.mem_ofPred_eq, Registers.Eval]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, hn, h₀, h₁⟩
    exact ⟨hn, ⟨_, _, h₀⟩, ⟨_, _, h₁⟩⟩
  · rintro ⟨hn, ⟨m₀, s₀, h₀⟩, ⟨m₁, s₁, h₁⟩⟩
    exact ⟨Nat.pair (Nat.pair s₀ m₀) (Nat.pair s₁ m₁), by
      simp only [Oracle.fstN_pair, Oracle.sndN_pair]
      exact ⟨hn, h₀, h₁⟩⟩

variable (o) in
/-- **The compiler of the finite trigger.** -/
def triggerCompiler (e : ℕ) : ℕ := Registers.spec o (exists_triggerIndex o).choose e

/-- **The positive formula defines an effective operator**: `W_{t(e)} = T(W_e)`. -/
theorem dom_triggerCompiler (e n : ℕ) :
    (∃ z, Registers.Eval o (triggerCompiler o e) n z) ↔
      n ∈ finiteTrigger {x | ∃ m, Registers.Eval o e x m} := by
  simp only [triggerCompiler, Registers.eval_spec, (exists_triggerIndex o).choose_spec,
    exists_eq_left]

theorem totalIn_triggerCompiler : TotalIn o.oracle (triggerCompiler o) :=
  ((Registers.primrec_spec o).totalIn.comp
    (TotalIn.mkPair (TotalIn.const (exists_triggerIndex o).choose) TotalIn.id)).congr
      fun y m => by simp [triggerCompiler]

theorem domEq_triggerCompiler {e d : ℕ} (h : DomEq o e d) :
    DomEq o (triggerCompiler o e) (triggerCompiler o d) := fun n => by
  rw [dom_triggerCompiler, dom_triggerCompiler]
  have : {x | ∃ m, Registers.Eval o e x m} = {x | ∃ m, Registers.Eval o d x m} :=
    Set.ext fun x => h x
  rw [this]

/-- **The finite trigger is an effective Scott-continuous operator** on `W`. -/
theorem myhillShepherdson_finiteTrigger (R : RegisterRealization p o) :
    ∃! F : WObs.{v} R ⟶ WObs.{v} R, subsetsCover R ≫ ptMap' F =
      numQ (numeralsMap.{v} (triggerCompiler o) (R.tracked totalIn_triggerCompiler)) ≫
        subsetsCover R :=
  myhillShepherdson_subsets R _ fun _ _ => domEq_triggerCompiler

end EffectiveDomainTheory.Relative
