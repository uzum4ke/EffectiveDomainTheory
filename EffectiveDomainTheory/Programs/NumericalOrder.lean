import EffectiveDomainTheory.Programs.NumericalHalting

/-!
# The completed order of `F` is not `Σ`-classified (Corollary 42.2)

Corollary 42.2, second assertion: "Uniformly in `e`, compile the partial function `f_e` which is
defined with value `0` at input `0` exactly when the computation `φ_e(e)` halts, and is undefined
at every other input. Its finite graph ideal is an effective point of `F`, uniformly in `e`. If the
completed order were `Σ`-classified, pulling it back along `(f_e, ⊥)` would classify
`f_e ≤ ⊥ ⇔ ¬H(e, e)`, contradicting the first assertion."

* `exists_valueHom`: over a partitioned context, the value of a convergent computation is a
  tracked family, computed by the universal evaluation of `p`. So `K` holds at a family of indices
  whose diagonal computations converge (`factors_diagonalHalting_of_halts`).
* `zeroIndex o e`: the index of `f_e`, primitive recursive in `e` (`eval_zeroIndex`).
  `emptyIndex o`: an index of the empty function, whose point is `⊥`.
* **`order_not_admissible`**: the order of `F` is not `Σ`-classified. Its pullback along
  `(q ∘ f, ⊥)` is `¬K` (`pull_order_eq_neg`), which is not `Σ`-classified by the first assertion
  (`neg_diagonalHalting_not_admissible`).

The finite graph basis has decidable inclusion. The obstruction concerns the completed order.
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
open ObservedDcpo (pts)
open FunctionObject FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Tracked families over partitioned contexts -/

/-- The values of a map into the numerals, over a partitioned context. -/
theorem tracked_numerals_of_hom {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]
    (γ : V ⟶ numerals.{0, v} p) :
    letI := Programs.namedOf V
    Tracked p (fun w : V.Carrier => (γ w).down) := by
  let _ : Named p V.Carrier := Programs.namedOf V
  obtain ⟨t, ht, k⟩ := γ.tracked
  refine ⟨t, ht, fun w => ?_⟩
  obtain ⟨b, hb, e⟩ := k (Assembly.realizer V w) w (Assembly.realizer_spec V w)
  subst e
  exact Part.eq_some_iff.mpr hb

/-- A tracked function on a partitioned context is a map into the numerals. -/
def numeralsHomOf {V : Assembly.{0, v} p} [Assembly.IsPartitioned V] (f : V.Carrier → ℕ)
    (hf : letI := Programs.namedOf V; Tracked p f) : V ⟶ numerals.{0, v} p where
  toFun w := ULift.up (f w)
  tracked := by
    let _ : Named p V.Carrier := Programs.namedOf V
    obtain ⟨t, ht, k⟩ := hf
    refine ⟨t, ht, fun a w ha => ⟨numeral p (f w), ?_, rfl⟩⟩
    rw [Assembly.realizer_eq ha]
    exact Part.eq_some_iff.mp (k w)

/-- A tracked function of numerals is a map of numerals. -/
def numeralsMap (f : ℕ → ℕ) (hf : Tracked p f) : numerals.{0, v} p ⟶ numerals.{0, v} p where
  toFun n := ULift.up (f n.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := hf
    refine ⟨t, ht, fun a n ha => ⟨numeral p (f n.down), ?_, rfl⟩⟩
    subst ha
    exact Part.eq_some_iff.mp (k n.down)

variable (R : RegisterRealization p o)

include R in
/-- **The value of a convergent computation is tracked** over a partitioned context: the
universal evaluation of `p` computes it. -/
theorem exists_valueHom {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]
    (γ δ : V ⟶ numerals.{0, v} p) (h : ∀ w, ∃ m, Registers.Eval o (γ w).down (δ w).down m) :
    ∃ β : V ⟶ numerals.{0, v} p, ∀ w, Registers.Eval o (γ w).down (δ w).down (β w).down := by
  let _ : Named p V.Carrier := Programs.namedOf V
  obtain ⟨a, ha, hU⟩ := R.realize_eval
  have tγ : Tracked p (fun w : V.Carrier => (γ w).down) := tracked_numerals_of_hom γ
  have tδ : Tracked p (fun w : V.Carrier => (δ w).down) := tracked_numerals_of_hom δ
  have tpair : Tracked p (fun w : V.Carrier => Nat.pair (γ w).down (δ w).down) :=
    (Tracked.natPair.comp (tγ.pair tδ)).congr fun _ => rfl
  have tβ : Tracked p (fun w : V.Carrier => Classical.choose (h w)) :=
    (Realized.call (f := fun _ : V.Carrier => (a : Raw p)) (Tracked.const (Y := Raw p) ha)
      tpair).congr fun w => Part.eq_some_iff.mpr ((hU _ _).mpr
        ⟨_, by simpa using Classical.choose_spec (h w), rfl⟩)
  exact ⟨numeralsHomOf _ tβ, fun w => Classical.choose_spec (h w)⟩

/-- `K` holds at a family of indices whose diagonal computations all converge. -/
theorem factors_diagonalHalting_of_halts {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]
    (γ : V ⟶ numerals.{0, v} p) (h : ∀ w, ∃ m, Registers.Eval o (γ w).down (γ w).down m) :
    (diagonalHalting.{v} R).Factors (numQ γ) := by
  obtain ⟨β, hβ⟩ := exists_valueHom R γ γ h
  exact factors_diagonalHalting_of_eval R γ β hβ

/-! ## The indices of `f_e` and of `⊥` -/

/-- `y ↦ 0` where `t(y) = 0`, undefined elsewhere. -/
theorem partrecIn_guard {Z : Set ℕ} {t : ℕ → ℕ} (ht : PrimrecIn Z t) :
    PartrecIn Z fun y m => t y = 0 ∧ m = 0 := by
  have hu : PrimrecIn Z fun z => if t (fstN z) = 0 then 0 else 1 :=
    PrimrecIn.cond (ht.comp PrimrecIn.id.fst) (PrimrecIn.const 0) (PrimrecIn.const 1)
  refine (PartrecIn.rfind hu.totalIn).congr fun y m => ?_
  simp only [Oracle.fstN_pair]
  constructor
  · rintro ⟨h0, hj⟩
    have hy : t y = 0 := by
      by_contra hy
      simp [hy] at h0
    refine ⟨hy, ?_⟩
    by_contra hm
    obtain ⟨i, hi⟩ := hj 0 (Nat.pos_of_ne_zero hm)
    simp [hy] at hi
  · rintro ⟨hy, rfl⟩
    exact ⟨by simp [hy], fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem exists_zeroIndex : ∃ g : ℕ → ℕ, PrimrecIn o.oracle g ∧ ∀ e x m,
    Registers.Eval o (g e) x m ↔ (∃ k, Registers.Eval o e e k) ∧ x = 0 ∧ m = 0 := by
  have hA : PartrecIn o.oracle fun y k => Registers.Eval o (fstN y) (fstN y) k :=
    (PartrecIn.comp (Registers.partrecIn_eval o)
      (TotalIn.mkPair PrimrecIn.id.fst.totalIn PrimrecIn.id.fst.totalIn)).congr fun y k => by simp
  have hB : PartrecIn o.oracle fun y m => sndN y = 0 ∧ m = 0 := partrecIn_guard PrimrecIn.id.snd
  obtain ⟨h₀, hh₀⟩ := Registers.exists_index (o := o) (PartrecIn.comp PartrecIn.zero
    (PartrecIn.pair hA hB))
  refine ⟨fun e => Registers.spec o h₀ e, primrec_spec₂ (PrimrecIn.const h₀) PrimrecIn.id,
    fun e x m => ?_⟩
  rw [Registers.eval_spec, ← hh₀]
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  constructor
  · rintro ⟨_, ⟨a, b, ha, ⟨hx, -⟩, -⟩, hm⟩
    exact ⟨⟨a, ha⟩, hx, hm⟩
  · rintro ⟨⟨a, ha⟩, hx, hm⟩
    exact ⟨_, ⟨a, 0, ha, ⟨hx, rfl⟩, rfl⟩, hm⟩

theorem exists_emptyIndex : ∃ z, ∀ x m, ¬ Registers.Eval o z x m := by
  obtain ⟨z, hz⟩ := Registers.exists_index (o := o)
    (partrecIn_guard (Z := o.oracle) (PrimrecIn.const 1))
  exact ⟨z, fun x m h => by simpa using (hz x m).mpr h⟩

variable (o) in
/-- **The index of `f_e`**: defined with value `0` at `0` exactly when `φ_e(e)` halts. -/
def zeroIndex : ℕ → ℕ := (exists_zeroIndex (o := o)).choose

theorem primrec_zeroIndex : PrimrecIn o.oracle (zeroIndex o) :=
  (exists_zeroIndex (o := o)).choose_spec.1

theorem eval_zeroIndex (e x m : ℕ) : Registers.Eval o (zeroIndex o e) x m ↔
    (∃ k, Registers.Eval o e e k) ∧ x = 0 ∧ m = 0 :=
  (exists_zeroIndex (o := o)).choose_spec.2 e x m

variable (o) in
/-- An index of the empty partial function. -/
def emptyIndex : ℕ := (exists_emptyIndex (o := o)).choose

theorem not_eval_emptyIndex (x m : ℕ) : ¬ Registers.Eval o (emptyIndex o) x m :=
  (exists_emptyIndex (o := o)).choose_spec x m

/-- `e ↦ f_e` on program indices. -/
def zeroIndexHom : numerals.{0, v} p ⟶ numerals.{0, v} p :=
  numeralsMap (zeroIndex o) (R.tracked_primrec primrec_zeroIndex)

/-! ## The pullback of the order -/

variable (p) in
/-- The inclusion `PC ↪ F`. -/
abbrev pcArrow (R : RegisterRealization p o) :
    PC.{v} R ⟶ FunctionObject.carrier truthRepresentation (modelNumerals.{0, v} p) :=
  (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance)).arrow

theorem mem_graph_cover {S : RealizabilityObject.{0, v} p} (z : S ⟶ (modelNumerals.{0, v} p).N)
    (n m : S ⟶ (modelNumerals.{0, v} p).N) :
    Mem truthRepresentation (lift n m) ((z ≫ programCover.{v} R ≫ pcArrow p R) ≫
      graph truthRepresentation _) ↔ (universalFamily R).Factors (lift (lift n m) z) :=
  mem_graph_programCover R z n m

/-- The graph of `⊥ = q(emptyIndex)` is empty. -/
theorem degenerate_of_factors_empty {S : RealizabilityObject.{0, v} p} (y : S ⟶ globalOne.{0, v} p)
    (n m : S ⟶ (modelNumerals.{0, v} p).N)
    (h : (universalFamily R).Factors (lift (lift n m) (y ≫ numPt p (emptyIndex o)))) :
    Truth.Degenerate truthRepresentation S := by
  obtain ⟨V, _, c, _⟩ := exists_partitioned_cover S
  refine Truth.Degenerate.of_locally ⟨_, c, inferInstance,
    degenerate_quotientObject_iff.mpr ⟨fun w => ?_⟩⟩
  obtain ⟨α, hα⟩ := exists_numerals_lift (c ≫ n)
  obtain ⟨β, hβ⟩ := exists_numerals_lift (c ≫ m)
  have k := holds_precomp h c
  have hy : c ≫ y ≫ numPt p (emptyIndex o) = numQ (Assembly.partitionedUnitIsTerminal.from V ≫
      Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p (emptyIndex o))) := by
    rw [numQ_comp, ← Category.assoc]
    congr 1
    exact globalOneIsTerminal.hom_ext _ _
  rw [comp_lift, comp_lift, ← hα, ← hβ, hy, factors_universalFamily] at k
  exact not_eval_emptyIndex _ _ (k w)

/-- **The pullback of the order of `F` along `(q ∘ f, ⊥)` is `¬K`**: `f_e ≤ ⊥ ⇔ ¬H(e, e)`. -/
theorem pull_order_eq_neg :
    pull (lift (numQ (zeroIndexHom.{v} R) ≫ programCover.{v} R ≫ pcArrow p R)
        (globalOneIsTerminal.from _ ≫ numPt p (emptyIndex o) ≫ programCover.{v} R ≫ pcArrow p R))
      (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance).dcpo.A.matrix =
    Truth.neg truthRepresentation (diagonalHalting.{v} R) := by
  refine eq_of_holds fun T x => ?_
  rw [holds_pull, Truth.holds_neg, comp_lift]
  change (pres truthRepresentation (modelNumerals.{0, v} p)).rounded.relates _ _ ↔ _
  rw [rounded_relates_iff_graph]
  constructor
  · -- A diagonal computation which halts gives `(0, 0)` in `f_e`, hence in `⊥`.
    intro hrel S e hK
    rw [factors_diagonalHalting] at hK
    refine Truth.Degenerate.of_locally (hK.map fun S' c ⟨m, hm⟩ => ?_)
    obtain ⟨V, _, d, _⟩ := exists_partitioned_cover S'
    refine Truth.Degenerate.of_locally ⟨_, d, inferInstance, ?_⟩
    obtain ⟨γ, hγ⟩ := exists_numerals_lift (d ≫ c ≫ e ≫ x)
    obtain ⟨β, hβ⟩ := exists_numerals_lift (d ≫ m)
    have k := holds_precomp hm d
    rw [comp_lift, comp_lift, ← hβ, show d ≫ c ≫ e ≫ x = numQ γ from hγ.symm,
      factors_universalFamily] at k
    let z : V ⟶ numerals.{0, v} p :=
      Assembly.constPoint V (numeralPoint p 0)
    have e1 : (d ≫ c ≫ e) ≫ x ≫ numQ (zeroIndexHom.{v} R) = numQ (γ ≫ zeroIndexHom.{v} R) := by
      simp only [Category.assoc]
      rw [reassoc_of% hγ.symm]
      exact (numQ_comp γ _).symm
    have k0 : (universalFamily R).Factors (lift (lift (numQ z) (numQ z))
        ((d ≫ c ≫ e) ≫ x ≫ numQ (zeroIndexHom.{v} R))) := by
      rw [e1, factors_universalFamily]
      exact fun w => (eval_zeroIndex _ _ _).mpr ⟨⟨_, k w⟩, rfl, rfl⟩
    have k1 := hrel (d ≫ c ≫ e) (lift (numQ z) (numQ z))
      (by have := (mem_graph_cover R _ _ _).mpr k0; simpa only [Category.assoc] using this)
    have k2 := (mem_graph_cover R
      ((d ≫ c ≫ e) ≫ x ≫ globalOneIsTerminal.from _ ≫ numPt p (emptyIndex o)) _ _).mp
      (by simpa only [Category.assoc] using k1)
    exact degenerate_of_factors_empty R ((d ≫ c ≫ e) ≫ x ≫ globalOneIsTerminal.from _) _ _
      (by simpa only [Category.assoc] using k2)
  · -- A pair in `f_e` needs a halting diagonal computation.
    intro hneg S e pr hpr
    refine Truth.Degenerate.factors (ρ := truthRepresentation) ?_ _ _
    obtain ⟨V, _, d, _⟩ := exists_partitioned_cover S
    refine Truth.Degenerate.of_locally ⟨_, d, inferInstance, hneg (d ≫ e) ?_⟩
    obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ pr ≫ fst _ _)
    obtain ⟨β, hβ⟩ := exists_numerals_lift (d ≫ pr ≫ snd _ _)
    obtain ⟨γ, hγ⟩ := exists_numerals_lift (d ≫ e ≫ x)
    rw [← lift_comp_fst_snd pr] at hpr
    have k := (mem_graph_cover R (e ≫ x ≫ numQ (zeroIndexHom.{v} R)) _ _).mp
      (by simpa only [Category.assoc] using hpr)
    have e1 : d ≫ e ≫ x ≫ numQ (zeroIndexHom.{v} R) = numQ (γ ≫ zeroIndexHom.{v} R) := by
      rw [reassoc_of% hγ.symm]
      exact (numQ_comp γ _).symm
    have k' := holds_precomp k d
    rw [comp_lift, comp_lift, ← hα, ← hβ, e1, factors_universalFamily] at k'
    rw [Category.assoc, ← hγ]
    exact factors_diagonalHalting_of_halts R γ fun w =>
      ((eval_zeroIndex _ _ _).mp (k' w)).1

/-- **Corollary 42.2**: the order relation on the completed function domain `F` is not
`Σ`-classified. -/
theorem order_not_admissible :
    ¬ Admissible truthRepresentation (sigmaTruth.{0, v} p)
      (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance).dcpo.A.matrix := fun h =>
  neg_diagonalHalting_not_admissible R (pull_order_eq_neg R ▸ semidecidable_pullback _ h)

end EffectiveDomainTheory.Relative
