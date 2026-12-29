import EffectiveDomainTheory.Programs.NumericalOperators
import EffectiveDomainTheory.Programs.FiniteBounds

/-!
# Worked observations (§44.1)

§44.1: Begin with the test that a partial function takes the value `m` at `n`. For fixed
numerals `n, m`, the corresponding observation `V_{n,m}(I) = I({(n, m)})` asks for a finite
witness consisting of just one pair. Its code predicate is the c.e. set of indices for which that
computation terminates with that value. Its upper finite trace is the decidable family of graphs
containing `(n, m)`. The observation of being defined at `n` is `⋁_{m:N} V_{n,m}`; overtness of `N`
supplies its semidecision. A conjunction of finitely many such tests records one finite graph,
provided their outputs are consistent. Undefinedness at a fixed input fails upper closure: the
empty function satisfies it, while its extension defined at that input does not. Consequently the
predicate is not upward closed. Nor is totality an extensional c.e. property. If it were,
Lemma 43.2 applied to any total computable function would produce a finite partial function that
was total, which is impossible on `N`. [...] On the subset domain `W`, the basic test at a finite
set `F` is `F ⊆ A`. A semidecision runs the finitely many membership searches in parallel until
each has a hit. A general observation searches for one finite `F` in its c.e. trace and
simultaneously verifies `F ⊆ A`. The witness is the finite set together with its membership hits,
exactly as predicted by Corollary 43.5.

## Finite graphs are finite

* `numPt_succ`, `numPt_zero`, `numPt_add`: the numerals compute successor, zero and addition of
  `N` at global points.
* `exists_dom_bound`: **the domain of a finite graph `ν(l)` is bounded**, from the internal bound
  of finite subsets of `N × N` (`FinitePower.exists_firstBound`), read at the global point `l` over
  an inhabited partitioned cover; hence `exists_undefined`: **a finite partial function is not
  total**, and `finite_dom`: the domain is an external finite set.

## The observations

* `pointStages`: **the code predicate of `V_{n,m}`**, `φ_e(n) = m`, as one staged semidecision
  with parameter `⟨n, m⟩`, extensional (`extensional_pointStages`); its **trace** at `j(ν(l))` is
  the decidable family `(n, m) ∈ ν(l)` (`accepts_pointStages_code`), upper in `l`.
* `definedStages`: **definedness at `n`**, `⋁_m V_{n,m}`, by dovetailing the output (overtness of
  `N`): `accepts_definedStages`.
* `accepts_graphStages`: **a finite conjunction records one finite graph**: the conjunction of the
  tests `V_{n,m}` over `(n, m) ∈ ν(c)` is the staged semidecision of `ν(c) ⊆ φ_e`; inconsistent
  outputs are never jointly observed (`not_pointStages_inconsistent`).
* `not_undefined_observation`: **undefinedness at `n` is not an effective Scott observation**: it
  is not upward closed (Lemma 43.1, from the empty function to a function defined at `n`).
* `not_totality_observation`: **totality is not an extensional c.e. property** (Lemma 43.2 and
  `exists_undefined`).
* `subsetStages`: **the basic test `F ⊆ A` of `W`** at `F = dom ν(l)`, a staged semidecision with
  parameter `l` whose stages verify the finitely many membership searches of the program
  `sharp(e, l)` (`eval_sharp`: it returns `ν(l)(n)` once `e` halts at `n`);
  `accepts_iff_exists_subsetStages`: **a general extensional observation of `W` searches for one
  finite `F` in its trace and verifies `F ⊆ A`**, with the witnesses of Corollary 43.5
  (`freezeWitness_spec_dom`, `extendWitness_spec_dom`).
* `extOpSubsets_iUnion`, `extOp_iUnion`: the external formulas of Corollary 44.3 and Theorem 44.2
  preserve directed unions, since finite input subsets meet a directed union in one member.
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
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn Decided Least partrecIn_least
  partrecIn_leastOut exists_least)
open FunctionObject FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Numerals at global points -/

theorem numPt_succ (n : ℕ) : numPt.{v} p n ≫ (modelNumerals.{0, v} p).succ = numPt p (n + 1) :=
  numPt_comp_numQ n (succHom.{0, v} p)

theorem numPt_zero : numPt.{v} p 0 = (modelNumerals.{0, v} p).zeroAt (globalOne.{0, v} p) := by
  change numPt.{v} p 0 = toUnit _ ≫ globalOneIsTerminal.from _ ≫ numeralZero p
  rw [← Category.assoc, globalOneIsTerminal.hom_ext (toUnit _ ≫ globalOneIsTerminal.from _) (𝟙 _),
    Category.id_comp]
  rfl

/-- **Addition of numerals**: `n + m` computes `N`'s addition at global points. -/
theorem numPt_add (a b : ℕ) :
    lift (numPt.{v} p a) (numPt p b) ≫ (modelNumerals.{0, v} p).add = numPt p (a + b) := by
  induction b with
  | zero => rw [Nat.add_zero, numPt_zero, NumeralObject.add_zero]
  | succ b ih =>
    change _ = numPt.{v} p (a + b + 1)
    rw [← numPt_succ b, NumeralObject.add_succ, ih]
    exact numPt_succ (a + b)

/-- A constant family of numerals factors through the global point. -/
theorem numQ_cstN (V : Assembly.{0, v} p) (g : V ⟶ Assembly.partitionedUnit p) (a : ℕ) :
    numQ (cstN V a) = Assembly.quotientMap g ≫ numPt.{v} p a :=
  (congrArg numQ (Assembly.Hom.ext fun _ => rfl :
    cstN V a = g ≫ Assembly.constPoint _ (numeralPoint p a))).trans (numQ_comp g _)

/-! ## Finite graphs are finite -/

section Finite

variable {δ : (ℕ × ℕ) × ℕ → Bool} (hδ : GraphDecision.{v} p δ)

include hδ in
/-- **The domain of a finite graph is bounded**: internally every finite subset of `N × N` has a
bound on its first coordinates; read at the global point `l`, over an inhabited partitioned cover,
the bound is a numeral `k`, and `n ≥ k` would give `k + j < k` over the fibre of the cover at
`k`. -/
theorem exists_dom_bound (l : ℕ) : ∃ k, ∀ n m, δ ((n, m), l) = true → n < k := by
  have hA : (finite truthRepresentation ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)
      (modelNumerals.{0, v} p)).Factors (numPt.{v} p l ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p)) := by
    simpa only [Category.assoc] using
      FiniteGraph.code_finite (modelNumerals.{0, v} p) (numPt.{v} p l ≫ graphEnum.{v} p)
  obtain ⟨S, e, he, k, hk⟩ := FinitePower.exists_firstBound (modelNumerals.{0, v} p) hA
  obtain ⟨V, _, c, hc⟩ := exists_partitioned_cover S
  obtain ⟨κ, hκ⟩ := exists_numerals_lift (c ≫ k)
  obtain ⟨g, hg⟩ := Assembly.embedding_full (c ≫ e)
  have : IsRegularEpi (Assembly.quotientMap g) := by rw [hg]; exact isRegularEpi_comp _ _
  obtain ⟨v₀⟩ := nonempty_of_globalCover (Assembly.quotientMap g)
  refine ⟨(κ v₀).down, fun n m hnm => ?_⟩
  by_contra hlt
  obtain ⟨j, rfl⟩ : ∃ j, n = (κ v₀).down + j := ⟨n - (κ v₀).down, by omega⟩
  -- The fibre of the cover over the bound `k₀`.
  let P : V → Prop := fun w => (κ w).down = (κ v₀).down
  let W := Assembly.restrict V P
  let ι := Assembly.inclusion V P
  have hne : Nonempty W := ⟨⟨v₀, rfl⟩⟩
  have hκ' : ι ≫ κ = cstN W (κ v₀).down := Assembly.Hom.ext fun w => ULift.ext w.property
  have hk' : (Assembly.quotientMap ι ≫ c) ≫ k = Assembly.quotientMap (ι ≫ g) ≫
      numPt.{v} p (κ v₀).down := by
    rw [Category.assoc, ← hκ, ← numQ_comp, hκ', numQ_cstN]
  have he' : (Assembly.quotientMap ι ≫ c) ≫ e ≫ numPt.{v} p l = numQ (cstN W l) := by
    rw [numQ_cstN W (ι ≫ g), quotientMap_comp, hg]
    simp only [Category.assoc]
  have hmem : Mem truthRepresentation (lift (numQ (cstN W ((κ v₀).down + j))) (numQ (cstN W m)))
      ((Assembly.quotientMap ι ≫ c) ≫ e ≫ numPt.{v} p l ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p)) := by
    rw [show (Assembly.quotientMap ι ≫ c) ≫ e ≫ numPt.{v} p l ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p) = numQ (cstN W l) ≫
          graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p) by
      rw [← he']
      simp only [Category.assoc]]
    exact (hδ _ _ _).mpr fun _ => hnm
  have hlt' := hk (Assembly.quotientMap ι ≫ c) _ hmem
  rw [lift_fst, hk', numQ_cstN W (ι ≫ g), ← numPt_add, comp_lift_assoc] at hlt'
  exact (degenerate_quotientObject_iff.mp
    ((modelNumerals.{0, v} p).degenerate_of_add_lt truthRepresentation hlt')).false
      hne.some

include hδ in
/-- **A finite partial function is not total**: `ν(l)` is undefined at its bound. -/
theorem exists_undefined (l : ℕ) : ∃ n, ∀ m, δ ((n, m), l) = false := by
  obtain ⟨k, hk⟩ := exists_dom_bound hδ l
  exact ⟨k, fun m => Bool.eq_false_iff.mpr fun h => lt_irrefl k (hk k m h)⟩

include hδ in
/-- **The domain of `ν(l)` is an external finite set.** -/
theorem finite_dom (l : ℕ) : {n | ∃ m, δ ((n, m), l) = true}.Finite := by
  obtain ⟨k, hk⟩ := exists_dom_bound hδ l
  exact (Set.finite_lt_nat k).subset fun n ⟨m, h⟩ => hk n m h

include hδ in
/-- **A finite graph is a finite set of pairs**: its domain is bounded and it is functional. -/
theorem finite_graph (l : ℕ) : {q : ℕ × ℕ | δ (q, l) = true}.Finite := by
  classical
  obtain ⟨k, hk⟩ := exists_dom_bound hδ l
  let g : ℕ → ℕ × ℕ := fun x => if h : ∃ y, δ ((x, y), l) = true then (x, h.choose) else (x, 0)
  refine ((Set.finite_lt_nat k).image g).subset fun q hq => ?_
  obtain ⟨x, y⟩ := q
  have h : ∃ y, δ ((x, y), l) = true := ⟨y, hq⟩
  refine ⟨x, hk x y hq, ?_⟩
  simp only [g, h, dite_true, Prod.mk.injEq, true_and]
  exact graphDecision_functional hδ h.choose_spec hq

end Finite

/-- A finite subset of a directed union lies in one member. -/
theorem exists_subset_of_finite {β ι : Type*} [Nonempty ι] {A : ι → Set β}
    (hA : Directed (· ⊆ ·) A) {F : Set β} (hF : F.Finite) (h : F ⊆ ⋃ i, A i) :
    ∃ i, F ⊆ A i := by
  classical
  have h' : ∀ x ∈ F, ∃ i, x ∈ A i := fun x hx => Set.mem_iUnion.mp (h hx)
  choose! f hf using h'
  obtain ⟨z, hz⟩ := hA.finset_le (hF.toFinset.image f)
  exact ⟨z, fun x hx => hz (f x) (Finset.mem_image_of_mem f (hF.mem_toFinset.mpr hx)) (hf x hx)⟩

/-! ## The observations `V_{n,m}` -/

variable (o) in
theorem exists_pointStages : ∃ θ : ℕ → ℕ, TotalIn o.oracle θ ∧
    ∀ a e s, StageHit θ a e s ↔ Registers.T o e (fstN a) s (sndN a) := by
  obtain ⟨θ, hθ, k⟩ := Registers.decided_T o (f := fun y => fstN (sndN y))
    (g := fun y => fstN (fstN y)) (h := fun y => sndN (sndN y)) (k := fun y => sndN (fstN y))
    (by totalIn_proj) (by totalIn_proj) (by totalIn_proj) (by totalIn_proj)
  refine ⟨θ, hθ, fun a e s => ?_⟩
  have := k (Nat.pair a (Nat.pair e s))
  simp only [Oracle.fstN_pair, Oracle.sndN_pair] at this
  exact this

variable (o) in
/-- **The code predicate of `V_{n,m}`**, with parameter `⟨n, m⟩`: stage `s` checks that `e` returns
`m` at `n` within `s` steps. -/
def pointStages : ℕ → ℕ := (exists_pointStages o).choose

theorem totalIn_pointStages : TotalIn o.oracle (pointStages o) :=
  (exists_pointStages o).choose_spec.1

theorem stageHit_pointStages (a e s : ℕ) :
    StageHit (pointStages o) a e s ↔ Registers.T o e (fstN a) s (sndN a) :=
  (exists_pointStages o).choose_spec.2 a e s

/-- **The code predicate of `V_{n,m}` is the c.e. set of indices whose computation at `n`
terminates with the value `m`.** -/
theorem accepts_pointStages (n m e : ℕ) :
    Accepts (pointStages o) (Nat.pair n m) e ↔ Registers.Eval o e n m := by
  unfold Accepts
  simp only [stageHit_pointStages, Oracle.fstN_pair, Oracle.sndN_pair]
  exact Iff.rfl

theorem extensional_pointStages (n m : ℕ) : Extensional o (pointStages o) (Nat.pair n m) :=
  fun e d hed he =>
    (accepts_pointStages n m d).mpr ((hed n m).mp ((accepts_pointStages n m e).mp he))

/-- **The upper finite trace of `V_{n,m}`** is the decidable family of finite graphs containing
`(n, m)`. -/
theorem accepts_pointStages_code {R : RegisterRealization p o} (D : CodeData.{v} R) (n m l : ℕ) :
    Accepts (pointStages o) (Nat.pair n m) (D.code l) ↔ D.δ ((n, m), l) = true :=
  (accepts_pointStages n m _).trans (D.eval_code l n m)

variable (o) in
/-- **Definedness at `n`**, `⋁_m V_{n,m}`: stage `⟨s, m⟩` checks `V_{n,m}` at stage `s`, the
dovetailed search over outputs supplied by overtness of `N`. -/
abbrev definedStages : ℕ → ℕ := memberStages (o := o) (t := fun e => e) TotalIn.id

theorem accepts_definedStages (n e : ℕ) :
    Accepts (definedStages o) n e ↔ ∃ m, Accepts (pointStages o) (Nat.pair n m) e := by
  rw [accepts_memberStages]
  simp only [accepts_pointStages]

/-- **A conjunction of finitely many tests `V_{n,m}` records one finite graph**: over
`(n, m) ∈ ν(c)` it is the staged semidecision of `ν(c) ⊆ φ_e`. -/
theorem accepts_graphStages {R : RegisterRealization p o} (D : CodeData.{v} R) (c e : ℕ) :
    Accepts (D.matrixStages (t := fun e => e) TotalIn.id) c e ↔
      ∀ n m, D.δ ((n, m), c) = true → Accepts (pointStages o) (Nat.pair n m) e := by
  rw [D.accepts_matrixStages]
  simp only [accepts_pointStages]

/-- **Inconsistent outputs are never observed together.** -/
theorem not_pointStages_inconsistent {n m m' e : ℕ} (hm : m ≠ m')
    (h : Accepts (pointStages o) (Nat.pair n m) e)
    (h' : Accepts (pointStages o) (Nat.pair n m') e) : False :=
  hm (((accepts_pointStages n m e).mp h).det ((accepts_pointStages n m' e).mp h'))

/-! ## Two non-observations -/

/-- **Being undefined at `n` is not an effective Scott observation**: the empty function has the
property, but a function defined at `n` extends it, so the property is not upward closed and no
extensional semidecision accepts it (Lemma 43.1). -/
theorem not_undefined_observation (n : ℕ) {θ : ℕ → ℕ} (hθ : TotalIn o.oracle θ) {a : ℕ}
    (hext : Extensional o θ a) : ¬ ∀ e, Accepts θ a e ↔ ∀ m, ¬ Registers.Eval o e n m := by
  intro h
  obtain ⟨c, hc⟩ := Registers.exists_index (o := o) (TotalIn.const 0 : TotalIn o.oracle fun _ => 0)
  have h₀ : Accepts θ a (emptyIndex o) := (h _).mpr fun m => not_eval_emptyIndex n m
  have h₁ := accepts_of_progSub (g := c) hθ hext
    (fun x y hxy => absurd hxy (not_eval_emptyIndex x y)) h₀
  exact (h c).mp h₁ 0 ((hc n 0).mp rfl)

/-- **Totality is not an extensional c.e. property**: Lemma 43.2 applied to a total recursive
function would produce a finite partial function that was total. -/
theorem not_totality_observation (R : RegisterRealization p o) {θ : ℕ → ℕ}
    (hθ : TotalIn o.oracle θ) {a : ℕ} (hext : Extensional o θ a) :
    ¬ ∀ e, Accepts θ a e ↔ ∀ n, ∃ m, Registers.Eval o e n m := by
  intro h
  obtain ⟨D⟩ := nonempty_codeData.{0} R
  obtain ⟨c, hc⟩ := Registers.exists_index (o := o) (TotalIn.const 0 : TotalIn o.oracle fun _ => 0)
  have hacc : Accepts θ a c := (h c).mpr fun n => ⟨0, (hc n 0).mp rfl⟩
  obtain ⟨l, -, hl⟩ := D.exists_finite_of_accepts hθ hext hacc
  obtain ⟨n, hn⟩ := exists_undefined D.graphDecision l
  obtain ⟨m, hm⟩ := (h _).mp hl n
  rw [D.eval_code, hn m] at hm
  exact Bool.false_ne_true hm

/-! ## The basic tests of `W` -/

namespace CodeData

variable {R : RegisterRealization p o} (D : CodeData.{v} R)

/-- A program which on `⟨⟨e, l⟩, n⟩` searches for an output `m` of `ν(l)` at `n` together with a
halting computation of `e` at `n`. -/
theorem exists_sharpIndex : ∃ w, ∀ e l n m, Registers.Eval o w (Nat.pair (Nat.pair e l) n) m ↔
    D.δ ((n, m), l) = true ∧ ∃ m', Registers.Eval o e n m' := by
  -- `u = ⟨y, j⟩` with `y = ⟨⟨e, l⟩, n⟩` and `j = ⟨m, ⟨s, m'⟩⟩`.
  have hP : Decided o.oracle fun u =>
      D.δ ((sndN (fstN u), fstN (sndN u)), sndN (fstN (fstN u))) = true ∧
        Registers.T o (fstN (fstN (fstN u))) (sndN (fstN u)) (fstN (sndN (sndN u)))
          (sndN (sndN (sndN u))) :=
    Decided.and (R.decided_bits₃ D.tracked_δ (by totalIn_proj) (by totalIn_proj) (by totalIn_proj))
      (Registers.decided_T o (by totalIn_proj) (by totalIn_proj) (by totalIn_proj)
        (by totalIn_proj))
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o)
    (partrecIn_leastOut hP (u := fun z => fstN (sndN z)) (by totalIn_proj))
  refine ⟨w, fun e l n m => ?_⟩
  rw [← hw]
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  constructor
  · rintro ⟨j, ⟨⟨hδj, hT⟩, -⟩, rfl⟩
    exact ⟨hδj, _, _, hT⟩
  · rintro ⟨hδm, m', s, hT⟩
    obtain ⟨j, hj⟩ := exists_least (P := fun j => D.δ ((n, fstN j), l) = true ∧
      Registers.T o e n (fstN (sndN j)) (sndN (sndN j)))
      ⟨Nat.pair m (Nat.pair s m'), by
        simp only [Oracle.fstN_pair, Oracle.sndN_pair]
        exact ⟨hδm, hT⟩⟩
    exact ⟨j, hj, graphDecision_functional D.graphDecision hδm hj.1.1⟩

/-- **The program `sharp(e, l)`**: it returns `ν(l)(n)` once `e` halts at `n`. -/
def sharp (e l : ℕ) : ℕ := Registers.spec o D.exists_sharpIndex.choose (Nat.pair e l)

theorem eval_sharp (e l n m : ℕ) : Registers.Eval o (D.sharp e l) n m ↔
    D.δ ((n, m), l) = true ∧ ∃ m', Registers.Eval o e n m' := by
  rw [sharp, Registers.eval_spec]
  exact D.exists_sharpIndex.choose_spec e l n m

theorem totalIn_sharp {f g : ℕ → ℕ} (hf : TotalIn o.oracle f) (hg : TotalIn o.oracle g) :
    TotalIn o.oracle fun y => D.sharp (f y) (g y) :=
  ((Registers.primrec_spec o).totalIn.comp
    (TotalIn.mkPair (TotalIn.const D.exists_sharpIndex.choose)
      (TotalIn.mkPair hf hg))).congr fun y m => by simp [sharp]

/-- `ν(l) ⊆ φ_{sharp(e, l)}` exactly when `dom ν(l) ⊆ W_e`. -/
theorem graph_sub_sharp_iff (e l : ℕ) :
    (∀ n m, D.δ ((n, m), l) = true → Registers.Eval o (D.sharp e l) n m) ↔
      DomSub o (D.code l) e := by
  rw [D.domSub_code_iff]
  exact ⟨fun h n m hnm => ((D.eval_sharp e l n m).mp (h n m hnm)).2,
    fun h n m hnm => (D.eval_sharp e l n m).mpr ⟨hnm, h n m hnm⟩⟩

theorem exists_subsetStages : ∃ θ : ℕ → ℕ, TotalIn o.oracle θ ∧
    ∀ l e s, StageHit θ l e s ↔ D.Θ ((D.sharp e l, l), s) = true := by
  obtain ⟨θ, hθ, k⟩ := R.decided_bits₃ D.tracked_Θ
    (f := fun y => D.sharp (fstN (sndN y)) (fstN y)) (g := fun y => fstN y)
    (h := fun y => sndN (sndN y)) (D.totalIn_sharp (by totalIn_proj) (by totalIn_proj))
    (by totalIn_proj) (by totalIn_proj)
  refine ⟨θ, hθ, fun l e s => ?_⟩
  have := k (Nat.pair l (Nat.pair e s))
  simp only [Oracle.fstN_pair, Oracle.sndN_pair] at this
  exact this

/-- **The basic test `F ⊆ A` of `W`** at the finite set `F = dom ν(l)`, as one staged
semidecision with parameter `l`: stage `s` verifies the finitely many membership searches of
`sharp(e, l)`. -/
def subsetStages : ℕ → ℕ := D.exists_subsetStages.choose

theorem totalIn_subsetStages : TotalIn o.oracle D.subsetStages :=
  D.exists_subsetStages.choose_spec.1

theorem stageHit_subsetStages (l e s : ℕ) :
    StageHit D.subsetStages l e s ↔ D.Θ ((D.sharp e l, l), s) = true :=
  D.exists_subsetStages.choose_spec.2 l e s

/-- **A semidecision of `F ⊆ A`**: the membership searches run in parallel until each has a hit. -/
theorem accepts_subsetStages (l e : ℕ) : Accepts D.subsetStages l e ↔ DomSub o (D.code l) e := by
  unfold Accepts
  simp only [D.stageHit_subsetStages]
  rw [D.exists_Θ_iff, D.graph_sub_sharp_iff]

theorem extensionalDom_subsetStages (l : ℕ) : ExtensionalDom o D.subsetStages l :=
  fun e d hed he => (D.accepts_subsetStages l d).mpr fun x hx =>
    (hed x).mp ((D.accepts_subsetStages l e).mp he x hx)

/-- **A general observation of `W` searches for one finite `F` in its c.e. trace and verifies
`F ⊆ A`** (Corollary 43.5, with the basic tests); the witnesses are the freezing and extension
witness transformations `freezeWitness_spec_dom`, `extendWitness_spec_dom`. -/
theorem accepts_iff_exists_subsetStages {θ : ℕ → ℕ} (hθ : TotalIn o.oracle θ) {a : ℕ}
    (hext : ExtensionalDom o θ a) (e : ℕ) :
    Accepts θ a e ↔ ∃ l, Accepts D.subsetStages l e ∧ Accepts θ a (D.code l) := by
  rw [D.accepts_iff_exists_code_dom hθ hext]
  simp only [D.accepts_subsetStages]

/-! ## Directed continuity of the external formulas -/

/-- **The external formula of Corollary 44.3 preserves directed unions**: a finite input subset of
a directed union lies in one member. -/
theorem extOpSubsets_iUnion (t : ℕ → ℕ) {ι : Type*} [Nonempty ι] {A : ι → Set ℕ}
    (hA : Directed (· ⊆ ·) A) : D.extOpSubsets t (⋃ i, A i) = ⋃ i, D.extOpSubsets t (A i) := by
  ext n
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨b, hb, hm⟩
    obtain ⟨i, hi⟩ := exists_subset_of_finite hA
      (F := {x | ∃ y, D.δ ((x, y), b) = true})
      ((finite_dom D.graphDecision b)) fun x ⟨y, h⟩ => hb x y h
    exact ⟨i, b, fun x y h => hi ⟨y, h⟩, hm⟩
  · rintro ⟨i, b, hb, hm⟩
    exact ⟨b, fun x y h => Set.mem_iUnion.mpr ⟨i, hb x y h⟩, hm⟩

/-- **The external formula of Theorem 44.2 preserves directed unions of graphs.** -/
theorem extOp_iUnion (t : ℕ → ℕ) {ι : Type*} [Nonempty ι] {f : ι → ℕ → ℕ → Prop}
    (hf : Directed (· ≤ ·) f) (n m : ℕ) :
    D.extOp t (fun x y => ∃ i, f i x y) n m ↔ ∃ i, D.extOp t (f i) n m := by
  constructor
  · rintro ⟨b, hb, hm⟩
    have hA : Directed (· ⊆ ·) fun i => {q : ℕ × ℕ | f i q.1 q.2} := fun i j => by
      obtain ⟨k, hik, hjk⟩ := hf i j
      exact ⟨k, fun q hq => hik q.1 q.2 hq, fun q hq => hjk q.1 q.2 hq⟩
    obtain ⟨i, hi⟩ := exists_subset_of_finite hA (finite_graph D.graphDecision b)
      fun q hq => Set.mem_iUnion.mpr (hb q.1 q.2 hq)
    exact ⟨i, b, fun x y h => hi (show (x, y) ∈ {q : ℕ × ℕ | D.δ (q, b) = true} from h), hm⟩
  · rintro ⟨i, b, hb, hm⟩
    exact ⟨b, fun x y h => ⟨i, hb x y h⟩, hm⟩

end CodeData

end EffectiveDomainTheory.Relative
