import EffectiveDomainTheory.Programs.FamilyPoints
import EffectiveDomainTheory.Semidecidability.RegisterRealization
import EffectiveDomainTheory.Programs.ExtensionalDecisions
import EffectiveDomainTheory.Programs.RelativeIdealNames

/-!
# The numerical presentation of partial functions (§41, (3.1)–(41.1), Proposition 41.1)

Fix a register realization `R : RegisterRealization p o`: the numerical algebra `p` and the register
syntax `o` present the same computations. In `RT(p)`:

* `universalStreams R`: the tracked stream family on triples of numerals with bits
  `T(e, n, s, m)` (3.1). Its hit support is `φ_e(n) = m`.
* `universalFamily R ⊆ (N × N) × N`: the `Σ`-classified family `{((n, m), e) | φ_e(n) = m}`. It is
  single valued (`singleValued_universalFamily`).
* **(41.1)** `programCover R : N ⟶ PC`, `q(e) = {g ∈ G | g ⊆ graph(φ_e)}`. Finite graph
  containment is a finite conjunction of convergence tests, so `q(e)` is an effective point,
  uniformly in `e` (`FunctionObject.ofFamily_points`).
* `usem_programCover`: **universal numerical evaluation is the pullback of semantic evaluation**,
  `U = U_sem(q × id)`, with divergence: `U_sem(q(e), n) = η m ⇔ φ_e(n) = m`.
* `programCover_eq_iff`, `programCover_eq_iff_eval`: **the kernel pair of `q`** is extensional
  equality of the denoted partial functions, internally and on tracked families.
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
open Oracle (fstN sndN)
open ObservedDcpo (pts)
open FunctionObject FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Comparisons -/

theorem lift_quotientMap_comparison {V X Y : Assembly.{0, v} p} (f : V ⟶ X) (g : V ⟶ Y) :
    lift (Assembly.quotientMap f) (Assembly.quotientMap g) ≫
        (Assembly.productComparisonIso X Y).inv =
      Assembly.quotientMap (Assembly.pairLift f g) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, quotientMap_fst_eq, ← quotientMap_comp]
    rfl
  · rw [lift_snd, Category.assoc, quotientMap_snd_eq, ← quotientMap_comp]
    rfl

variable (p) in
/-- Triples `((n, m), e)` of numerals. -/
abbrev triples : Assembly.{0, v} p :=
  Assembly.product (Assembly.product (numerals.{0, v} p) (numerals p)) (numerals p)

/-- A tracked family of numerals as a generalized element of `N`. -/
def numQ {V : Assembly.{0, v} p} (α : V ⟶ numerals.{0, v} p) :
    Assembly.quotientObject V ⟶ (modelNumerals.{0, v} p).N :=
  Assembly.quotientMap α

theorem numQ_comp {V W : Assembly.{0, v} p} (f : V ⟶ W) (α : W ⟶ numerals.{0, v} p) :
    numQ (f ≫ α) = Assembly.quotientMap f ≫ numQ α :=
  quotientMap_comp f α

variable (p) in
/-- The comparison `N × N ⟶ Q(numerals × numerals)`. -/
def numPair : (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N ⟶
    Assembly.quotientObject (Assembly.product (numerals.{0, v} p) (numerals p)) :=
  (Assembly.productComparisonIso (numerals.{0, v} p) (numerals p)).inv

theorem lift_numPair {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p) :
    lift (numQ α) (numQ β) ≫ numPair.{v} p = Assembly.quotientMap (Assembly.pairLift α β) :=
  lift_quotientMap_comparison α β

/-- The comparison `Q(X) × N ⟶ Q(X × numerals)`. -/
def numRight (X : Assembly.{0, v} p) :
    Assembly.quotientObject X ⊗ (modelNumerals.{0, v} p).N ⟶
      Assembly.quotientObject (Assembly.product X (numerals.{0, v} p)) :=
  (Assembly.productComparisonIso X (numerals.{0, v} p)).inv

theorem lift_numRight {V X : Assembly.{0, v} p} (f : V ⟶ X) (γ : V ⟶ numerals.{0, v} p) :
    lift (Assembly.quotientMap f) (numQ γ) ≫ numRight X =
      Assembly.quotientMap (Assembly.pairLift f γ) :=
  lift_quotientMap_comparison f γ

variable (p) in
/-- The comparison `(N × N) × N ⟶ Q(triples)`. -/
def tripleMap : ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    (modelNumerals.{0, v} p).N ⟶ Assembly.quotientObject (triples.{v} p) :=
  lift (fst _ _ ≫ numPair.{v} p) (snd _ _) ≫ numRight _

theorem lift_tripleMap {V : Assembly.{0, v} p} (α β γ : V ⟶ numerals.{0, v} p) :
    lift (lift (numQ α) (numQ β)) (numQ γ) ≫ tripleMap.{v} p =
      Assembly.quotientMap (Assembly.pairLift (Assembly.pairLift α β) γ) := by
  rw [tripleMap, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, lift_numPair,
    lift_numRight]

/-! ## The universal stream family (3.1) -/

theorem _root_.EffectiveDomainTheory.Programs.Tracked.beqNat :
    Tracked p (fun z : ℕ × ℕ => z.1 == z.2) := by
  refine (Tracked.ltPair.ite (Tracked.const (y := false) (bit_mem p false))
    (Tracked.lt.ite (Tracked.const (y := false) (bit_mem p false))
      (Tracked.const (y := true) (bit_mem p true)))).congr ?_
  rintro ⟨a, b⟩
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, Nat.ne_of_lt h]
  · simp
  · simp [h, Nat.not_lt.mpr h.le, Nat.ne_of_gt h]

variable (o) in
/-- The bits of the universal stream: `T(e, n, s, m)` at the stage `s`, for `x = ((n, m), e)`. -/
def universalBits (x : (ℕ × ℕ) × ℕ) (s : ℕ) : Bool :=
  (Registers.haltsC o x.2 x.1.1 s == 0) && (Registers.outC o x.2 x.1.1 s == x.1.2)

theorem exists_universalBits_iff (x : (ℕ × ℕ) × ℕ) :
    (∃ s, universalBits o x s = true) ↔ Registers.Eval o x.2 x.1.1 x.1.2 := by
  simp [universalBits, Registers.Eval, Registers.T_iff]

theorem tracked_universalBits (R : RegisterRealization p o) :
    Tracked p (fun w : ((ℕ × ℕ) × ℕ) × ℕ => universalBits o w.1 w.2) := by
  have hy : Tracked p (fun w : ((ℕ × ℕ) × ℕ) × ℕ => Nat.pair w.1.2 (Nat.pair w.1.1.1 w.2)) :=
    Tracked.natPair.comp ((Tracked.snd.comp Tracked.fst).pair (Tracked.natPair.comp
      ((Tracked.fst.comp (Tracked.fst.comp Tracked.fst)).pair Tracked.snd)))
  have hh := (R.tracked_primrec (Registers.primrec_haltsC o)).comp hy
  have ho := (R.tracked_primrec (Registers.primrec_outC o)).comp hy
  have hm : Tracked p (fun w : ((ℕ × ℕ) × ℕ) × ℕ => w.1.1.2) :=
    Tracked.snd.comp (Tracked.fst.comp Tracked.fst)
  refine ((tracked_isZero.comp hh).ite (Tracked.beqNat.comp (ho.pair hm))
    (Tracked.const (y := false) (bit_mem p false))).congr ?_
  rintro ⟨⟨⟨n, m⟩, e⟩, s⟩
  simp only [Oracle.fstN_pair, Oracle.sndN_pair, universalBits]
  cases Registers.haltsC o e n s == 0 <;> rfl

/-- The underlying numbers of a triple. -/
def tripleDown (x : triples.{v} p) : (ℕ × ℕ) × ℕ := ((x.1.1.down, x.1.2.down), x.2.down)

theorem exists_universalStreams (R : RegisterRealization p o) :
    ∃ θ : triples.{v} p ⟶ streams.{0, v} p, ∀ x, x ∈ Hit θ ↔
      Registers.Eval o x.2.down x.1.1.down x.1.2.down := by
  obtain ⟨t, ht, k⟩ := tracked_universalBits R
  have hs : ∀ x : triples.{v} p, StreamName p (p.curryPairAt t (name p (tripleDown x)))
      (universalBits o (tripleDown x)) := fun x s => by
    rw [p.app_curryPairAt]
    exact k (tripleDown x, s)
  refine ⟨{ toFun := fun x => mkStream (universalBits o (tripleDown x)) ⟨_, hs x⟩
            tracked := ⟨p.curryPair t, RelativePCA.curryPair_mem ht, ?_⟩ }, fun x => ?_⟩
  · rintro _ x ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨_, by rw [p.app_curryPair]; exact Part.mem_some _,
      (streams_realizes_iff _ _).mpr (hs x)⟩
  · exact exists_universalBits_iff (tripleDown x)

/-- **The universal stream family**: bits `T(e, n, s, m)` on `((n, m), e)`. -/
def universalStreams (R : RegisterRealization p o) : triples.{v} p ⟶ streams.{0, v} p :=
  (exists_universalStreams R).choose

theorem mem_hit_universalStreams (R : RegisterRealization p o) (x : triples.{v} p) :
    x ∈ Hit (universalStreams R) ↔ Registers.Eval o x.2.down x.1.1.down x.1.2.down :=
  (exists_universalStreams R).choose_spec x

/-! ## The universal family -/

/-- **The universal family** `{((n, m), e) | φ_e(n) = m} ⊆ (N × N) × N`. -/
def universalFamily (R : RegisterRealization p o) :
    Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
      (modelNumerals.{0, v} p).N) :=
  pull (tripleMap.{v} p) (streamClassifier (universalStreams R))

variable (R : RegisterRealization p o)

theorem factors_universalFamily {V : Assembly.{0, v} p} (α β γ : V ⟶ numerals.{0, v} p) :
    (universalFamily R).Factors (lift (lift (numQ α) (numQ β)) (numQ γ)) ↔
      ∀ x, Registers.Eval o (γ x).down (α x).down (β x).down := by
  rw [universalFamily, holds_pull, lift_tripleMap, factors_streamClassifier_iff]
  exact forall_congr' fun x => mem_hit_universalStreams R _

theorem admissible_universalFamily :
    Admissible truthRepresentation (sigmaTruth.{0, v} p) (universalFamily R) :=
  semidecidable_pullback _ (streamClassifier_semidecidable _)

/-- Generalized elements of `N` are, on a cover, tracked families of numerals. -/
theorem exists_numerals_lift {V : Assembly.{0, v} p}
    (x : Assembly.quotientObject V ⟶ (modelNumerals.{0, v} p).N) :
    ∃ α : V ⟶ numerals.{0, v} p, numQ α = x :=
  Assembly.embedding_full x

theorem singleValued_universalFamily :
    SingleValued (modelNumerals.{0, v} p) (universalFamily R) := by
  intro T n m m' z h h'
  obtain ⟨V, _, c, hc⟩ := exists_partitioned_cover T
  obtain ⟨α, hα⟩ := exists_numerals_lift (c ≫ n)
  obtain ⟨β, hβ⟩ := exists_numerals_lift (c ≫ m)
  obtain ⟨β', hβ'⟩ := exists_numerals_lift (c ≫ m')
  obtain ⟨γ, hγ⟩ := exists_numerals_lift (c ≫ z)
  have k := holds_precomp h c
  have k' := holds_precomp h' c
  rw [comp_lift, comp_lift, ← hα, ← hβ, ← hγ, factors_universalFamily] at k
  rw [comp_lift, comp_lift, ← hα, ← hβ', ← hγ, factors_universalFamily] at k'
  have e : β = β' := Assembly.Hom.ext fun x => ULift.ext (Registers.Eval.det (k x) (k' x))
  refine (cancel_epi c).mp ?_
  rw [← hβ, ← hβ', e]

/-! ## The numerical presentation (41.1) -/

/-- The object `PC = PtΣ(F)` of `RT(p)`. -/
abbrev PC : RealizabilityObject.{0, v} p :=
  (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance) : RealizabilityObject.{0, v} p)

/-- **The numerical presentation (41.1)**: `q(e) = {g ∈ G | g ⊆ graph(φ_e)}`. -/
def programCover : (modelNumerals.{0, v} p).N ⟶ PC.{v} R :=
  ofFamilyPt (sigmaTruth.{0, v} p) R.numerical.modelPrinciples.dominance
    R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt (universalFamily R)
    (singleValued_universalFamily R) (admissible_universalFamily R)

/-- **`q(e)` has the graph of `φ_e`.** -/
theorem mem_graph_programCover {T : RealizabilityObject.{0, v} p}
    (z : T ⟶ (modelNumerals.{0, v} p).N) (n m : T ⟶ (modelNumerals.{0, v} p).N) :
    Mem truthRepresentation (lift n m) ((z ≫ programCover R ≫
      (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance)).arrow) ≫ graph truthRepresentation _) ↔
      (universalFamily R).Factors (lift (lift n m) z) :=
  mem_graph_ofFamilyPt _ _ _ _ _ z n m

theorem mem_graph_programCover_numQ {V : Assembly.{0, v} p} (α β γ : V ⟶ numerals.{0, v} p) :
    Mem truthRepresentation (lift (numQ α) (numQ β)) ((numQ γ ≫ programCover R ≫
      (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance)).arrow) ≫ graph truthRepresentation _) ↔
      ∀ x, Registers.Eval o (γ x).down (α x).down (β x).down :=
  (mem_graph_programCover R _ _ _).trans (factors_universalFamily R α β γ)

/-! ## The evaluation square -/

/-- **Universal numerical evaluation is the pullback of semantic evaluation**, `U = U_sem(q × id)`
in `ParΣ`: `U_sem(q(e), n)` is defined with value `m` exactly when `φ_e(n) = m`. -/
theorem usem_programCover (L : ∀ A : RealizabilityObject.{0, v} p,
      PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} p) A)
    {T : RealizabilityObject.{0, v} p} (z n m : T ⟶ (modelNumerals.{0, v} p).N) :
    lift (z ≫ programCover R) n ≫ usem (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance R.numerical.modelPrinciples.bot_mem
        R.numerical.modelPrinciples.overt L = m ≫ (L _).defined ↔
      (universalFamily R).Factors (lift (lift n m) z) := by
  rw [usem_value]
  have k := mem_graph_programCover R z n m
  simp only [Category.assoc] at k ⊢
  exact k

/-- The evaluation square on tracked families: divergence included. -/
theorem usem_programCover_numQ (L : ∀ A : RealizabilityObject.{0, v} p,
      PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} p) A)
    {V : Assembly.{0, v} p} (α β γ : V ⟶ numerals.{0, v} p) :
    lift (numQ γ ≫ programCover R) (numQ α) ≫ usem (sigmaTruth.{0, v} p)
        (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance
        R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt L =
        numQ β ≫ (L _).defined ↔
      ∀ x, Registers.Eval o (γ x).down (α x).down (β x).down :=
  (usem_programCover R L _ _ _).trans (factors_universalFamily R α β γ)

/-! ## The kernel pair -/

/-- **The kernel pair of `q`**: two families of codes have equal denotations exactly when their
graph predicates agree. -/
theorem programCover_eq_iff {T : RealizabilityObject.{0, v} p}
    (a b : T ⟶ (modelNumerals.{0, v} p).N) :
    a ≫ programCover R = b ≫ programCover R ↔
      ∀ ⦃S : RealizabilityObject.{0, v} p⦄ (c : S ⟶ T) (n m : S ⟶ (modelNumerals.{0, v} p).N),
        (universalFamily R).Factors (lift (lift n m) (c ≫ a)) ↔
          (universalFamily R).Factors (lift (lift n m) (c ≫ b)) := by
  constructor
  · intro h S c n m
    have ka := mem_graph_programCover R (c ≫ a) n m
    have kb := mem_graph_programCover R (c ≫ b) n m
    simp only [Category.assoc] at ka kb
    rw [← ka, ← kb, reassoc_of% h]
  · intro h
    apply (cancel_mono (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
      R.numerical.modelPrinciples.dominance)).arrow).mp
    apply carrier_ext
    intro S e n m
    have ka := mem_graph_programCover R (e ≫ a) n m
    have kb := mem_graph_programCover R (e ≫ b) n m
    simp only [Category.assoc] at ka kb ⊢
    rw [ka, kb]
    exact h e n m

/-- **The kernel pair of `q` is extensional equality** `φ_e = φ_d`, on tracked families of codes
over a partitioned context. -/
theorem programCover_eq_iff_eval {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p) :
    numQ α ≫ programCover R = numQ β ≫ programCover R ↔
      ∀ x n m, Registers.Eval o (α x).down n m ↔ Registers.Eval o (β x).down n m := by
  rw [programCover_eq_iff]
  constructor
  · intro h x n m
    let ι := Assembly.inclusion V (· = x)
    let cn := Assembly.const (Assembly.restrict V (· = x)) (Y := numerals.{0, v} p) (ULift.up n)
      ⟨_, numeral_mem p n, rfl⟩
    let cm := Assembly.const (Assembly.restrict V (· = x)) (Y := numerals.{0, v} p) (ULift.up m)
      ⟨_, numeral_mem p m, rfl⟩
    have k := h (Assembly.quotientMap ι) (numQ cn) (numQ cm)
    rw [← numQ_comp, ← numQ_comp, factors_universalFamily, factors_universalFamily] at k
    constructor
    · intro hα
      exact (k.mp fun w => by obtain ⟨_, rfl⟩ := w; exact hα) ⟨x, rfl⟩
    · intro hβ
      exact (k.mpr fun w => by obtain ⟨_, rfl⟩ := w; exact hβ) ⟨x, rfl⟩
  · intro h S c n m
    obtain ⟨W, _, d, hd⟩ := exists_partitioned_cover S
    obtain ⟨c', hc'⟩ := Assembly.embedding_full (d ≫ c)
    obtain ⟨ν, hν⟩ := exists_numerals_lift (d ≫ n)
    obtain ⟨μ, hμ⟩ := exists_numerals_lift (d ≫ m)
    have e : ∀ γ : V ⟶ numerals.{0, v} p, d ≫ lift (lift n m) (c ≫ numQ γ) =
        lift (lift (numQ ν) (numQ μ)) (numQ (c' ≫ γ)) := fun γ => by
      rw [comp_lift, comp_lift, hν, hμ, numQ_comp, hc', Category.assoc]
    constructor
    · intro k
      refine holds_of_cover d ?_
      rw [e, factors_universalFamily]
      have k' := holds_precomp k d
      rw [e, factors_universalFamily] at k'
      exact fun w => (h _ _ _).mp (k' w)
    · intro k
      refine holds_of_cover d ?_
      rw [e, factors_universalFamily]
      have k' := holds_precomp k d
      rw [e, factors_universalFamily] at k'
      exact fun w => (h _ _ _).mpr (k' w)

end EffectiveDomainTheory.Relative
