import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.Realizers.RelativeCountable
import EffectiveDomainTheory.Realizers.RelativeEvaluator

/-!
# The Enumeration axiom in numerical realizability toposes (§35.2)

The Enumeration axiom asks for a regular epimorphism `N ↠ Σᴺ`. It holds when programs are
numbers and halting is semidecidable. `Relative.IsNumerical p` states this for a relative partial
combinatory algebra on `ℕ`, with all programs permitted:

* `quote`, `unquote` translate between a number and its Curry numeral;
* `accept` turns a program `e` and an input `x` into a binary stream which has a hit exactly when
  `e · x` is defined;
* `halt` is a program which is defined on a stream name exactly when the stream has a hit.

`IsNumerical.indexed` is the numbering `e ↦ W_e = {n | e · n̄ is defined}`, and
`IsNumerical.enumerationAxiom` proves that it is a regular epimorphism: over a partitioned cover
of `Σᴺ` the generic `Σ`-subset is the support of a stream family, and a program that searches the
stream is computed from the name of the parameter.

`NativeComparison.isNumerical_native` is the case of Kleene's first algebra `K₁`, so the model
principles hold in the effective topos (`NativeComparison.modelPrinciples`). The oracle algebras
are in `OracleEnumeration`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs
open PartialCombinatoryAlgebra (Term)

namespace Relative

/-- A relative partial combinatory algebra on `ℕ` in which numerals and elements are
interchangeable and halting is semidecidable, by permitted programs. -/
structure IsNumerical (p : RelativePCA ℕ) : Prop where
  /-- `a ↦ ā`. -/
  quote : ∃ q ∈ p.permitted, ∀ a, p.app q a = Part.some (numeral p a)
  /-- `n̄ ↦ n`. -/
  unquote : ∃ u ∈ p.permitted, ∀ n, p.app u (numeral p n) = Part.some n
  /-- Halting is semidecidable, uniformly. -/
  accept : ∃ c ∈ p.permitted, ∀ e x, ∃ (d : ℕ) (s : ℕ → Bool), d ∈ app₂ p c e x ∧
    StreamName p d s ∧ ((∃ j, s j = true) ↔ (p.app e x).Dom)
  /-- A hit of a stream can be made to halt, and its absence to diverge. -/
  halt : ∃ h ∈ p.permitted, ∀ (a : ℕ) (s : ℕ → Bool), StreamName p a s →
    ((p.app h a).Dom ↔ ∃ j, s j = true)

namespace IsNumerical

variable {p : RelativePCA ℕ}

/-! ## The programs -/

variable (p) in
/-- `⟨n, e⟩ ↦ c · (u · e) · n`. -/
def runCode (c u : ℕ) : ℕ :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.app (.atom c) (.app (.atom u) (.app (.atom p.second) (.var 0))))
      (.app (.atom p.first) (.var 0)))

theorem runCode_mem {c u : ℕ} (hc : c ∈ p.permitted) (hu : u ∈ p.permitted) :
    runCode p c u ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨⟨hc, hu, RelativePCA.second_mem, trivial⟩, RelativePCA.first_mem, trivial⟩

theorem app_runCode {c u e : ℕ} (hu : p.app u (numeral p e) = Part.some e) (n : ℕ) :
    p.app (runCode p c u) (p.pair n (numeral p e)) = app₂ p c e n := by
  simp [runCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, hu, app₂]

/-- `h · (t · ⟨n, a⟩)`, with `a` the variable `0` and `n` the variable `1`. -/
def indexTerm (p : RelativePCA ℕ) (t h : ℕ) : Term ℕ (Fin 2) :=
  .app (.atom h) (.app (.atom t) (Term.pair p.toPartialCombinatoryAlgebra (.var 1) (.var 0)))

variable (p) in
/-- `a ↦ (n ↦ h · (t · ⟨n, a⟩))`. -/
def indexCode (t h : ℕ) : ℕ :=
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (indexTerm p t h))

variable (p) in
/-- The value of `indexCode` at `a`. -/
def indexAt (t h a : ℕ) : ℕ :=
  p.abstract 1 (Function.update (fun _ => p.k) 0 a) (indexTerm p t h)

theorem app_indexCode (t h a : ℕ) :
    p.app (indexCode p t h) a = Part.some (indexAt p t h a) := by
  simp [indexCode, indexAt, p.app_abstract]

theorem app_indexAt {t h a n b : ℕ} (hb : p.app t (p.pair n a) = Part.some b) :
    p.app (indexAt p t h a) n = p.app h b := by
  simp [indexAt, indexTerm, p.app_abstract, PartialCombinatoryAlgebra.evaluate, hb]

theorem indexCode_mem {t h : ℕ} (ht : t ∈ p.permitted) (hh : h ∈ p.permitted) :
    indexCode p t h ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem) (RelativePCA_abstractTerm_atoms p _
    ⟨hh, ht, RelativePCA.AtomsIn.pair trivial trivial⟩)

/-! ## The numbering of the `Σ`-subsets of `N` -/

/-- The stream family `(n, e) ↦ "e · n̄ halts"`. -/
theorem exists_halting_streams (h : IsNumerical p) :
    ∃ ω : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶ streams.{0, v} p,
      ∀ x, x ∈ Hit ω ↔ (p.app x.2.down (numeral p x.1.down)).Dom := by
  obtain ⟨u, huB, hu⟩ := h.unquote
  obtain ⟨c, hcB, hc⟩ := h.accept
  choose d s hd hs hit using hc
  refine ⟨{
    toFun := fun x => mkStream (s x.2.down (numeral p x.1.down)) ⟨_, hs _ _⟩
    tracked := ⟨runCode p c u, runCode_mem hcB huB, ?_⟩ }, fun x => hit _ _⟩
  rintro _ ⟨n, e⟩ ⟨_, _, rfl, rfl, rfl⟩
  refine ⟨d e.down (numeral p n.down), ?_, (streams_realizes_iff _ _).mpr (hs _ _)⟩
  rw [app_runCode (hu _)]
  exact hd _ _

variable (h : IsNumerical p)

/-- The stream family `(n, e) ↦ "e · n̄ halts"`. -/
def haltingStreams : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶
    streams.{0, v} p := h.exists_halting_streams.choose

theorem mem_hit_haltingStreams (x : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p)) :
    x ∈ Hit h.haltingStreams.{v} ↔ (p.app x.2.down (numeral p x.1.down)).Dom :=
  h.exists_halting_streams.choose_spec x

/-- **The numbering `e ↦ W_e = {n | e · n̄ is defined}`** of the `Σ`-subsets of `N`. -/
def indexed : (modelNumerals.{0, v} p).N ⟶
    (ihom (modelNumerals.{0, v} p).N).obj (sigmaObject.{0, v} p) :=
  MonoidalClosed.curry ((Assembly.productComparisonIso (numerals.{0, v} p) (numerals p)).inv ≫
    Assembly.quotientMap h.haltingStreams ≫ presentStream p)

include h in
/-- Over a partitioned assembly, an index of the support of a stream family is computed from the
name of the parameter. -/
theorem exists_index_map {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]
    (θ : Assembly.product (numerals.{0, v} p) V ⟶ streams.{0, v} p) :
    ∃ f : V ⟶ numerals.{0, v} p, ∀ (n : numerals.{0, v} p) (v : V),
      (p.app (f v).down (numeral p n.down)).Dom ↔ ((n, v) : Assembly.product _ V) ∈ Hit θ := by
  obtain ⟨q, hqB, hq⟩ := h.quote
  obtain ⟨e, heB, he⟩ := h.halt
  obtain ⟨t, htB, ht⟩ := stream_family_name θ
  refine ⟨{
    toFun := fun v => ULift.up (indexAt p t e (V.inhabited v).choose)
    tracked := ⟨p.compose q (indexCode p t e),
      by have := indexCode_mem htB heB; permitted, fun a v ha => ?_⟩ }, fun n v => ?_⟩
  · have hv := Assembly.IsPartitioned.unique_realizer v _ _ (V.inhabited v).choose_spec ha
    refine ⟨numeral p (indexAt p t e a), ?_,
      congrArg (fun a => numeral p (indexAt p t e a)) hv.symm⟩
    rw [p.app_compose, app_indexCode, Part.bind_some, hq]
    exact Part.mem_some _
  · obtain ⟨c, hc, hs⟩ := ht (p.pair (numeral p n.down) (V.inhabited v).choose) (n, v)
      ⟨_, _, rfl, rfl, (V.inhabited v).choose_spec⟩
    change (p.app (indexAt p t e _) _).Dom ↔ _
    rw [app_indexAt (Part.eq_some_iff.mpr hc)]
    exact he c _ hs

/-- **The Enumeration axiom holds over a numerical algebra**: `e ↦ W_e` is a regular
epimorphism `N ↠ Σᴺ`. -/
theorem isRegularEpi_indexed : IsRegularEpi h.indexed.{v} := by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover
    ((ihom (modelNumerals.{0, v} p).N).obj (sigmaObject.{0, v} p))
  let i := Assembly.productComparisonIso (numerals.{0, v} p) V
  let P : Subobject (Assembly.quotientObject (Assembly.product (numerals.{0, v} p) V)) :=
    truthRepresentation.homEquiv ((i.hom ≫ MonoidalClosed.uncurry q) ≫ (sigmaTruth p).arrow)
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable P ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := h.exists_index_map θ
  have hit : streamClassifier (prodMap (𝟙 (numerals.{0, v} p)) f ≫ h.haltingStreams) =
      streamClassifier θ :=
    (streamClassifier_eq_iff _ _).mpr (Set.ext fun x =>
      (h.mem_hit_haltingStreams (x.1, f x.2)).trans (hf x.1 x.2))
  have key : Assembly.quotientMap f ≫ h.indexed = q := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, indexed, MonoidalClosed.uncurry_curry]
    apply (cancel_epi i.hom).mp
    apply (cancel_mono (sigmaTruth.{0, v} p).arrow).mp
    apply truthRepresentation.homEquiv.injective
    have e : i.hom ≫ ((modelNumerals.{0, v} p).N ◁ Assembly.quotientMap f) ≫
        (Assembly.productComparisonIso (numerals.{0, v} p) (numerals p)).inv =
          Assembly.quotientMap (prodMap (𝟙 (numerals.{0, v} p)) f) := by
      rw [← Category.assoc, Iso.comp_inv_eq]
      exact (prodMap_comparison_left _ f).symm
    have e' : (i.hom ≫ ((modelNumerals.{0, v} p).N ◁ Assembly.quotientMap f) ≫
        (Assembly.productComparisonIso (numerals.{0, v} p) (numerals p)).inv ≫
          Assembly.quotientMap h.haltingStreams ≫ presentStream p) ≫ (sigmaTruth p).arrow =
        Assembly.quotientMap (prodMap (𝟙 (numerals.{0, v} p)) f ≫ h.haltingStreams) ≫
          streamObservation p := by
      rw [quotientMap_comp, ← e]
      simp only [Category.assoc, presentStream_arrow]
    rw [e']
    exact hit.trans hθ
  have : IsRegularEpi (Assembly.quotientMap f ≫ h.indexed.{v}) := by rwa [key]
  exact isRegularEpi_of_comp (Assembly.quotientMap f) _

include h

/-- **The Enumeration axiom** for a numerical algebra. -/
theorem enumerationAxiom :
    EnumerationAxiom (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p) :=
  ⟨h.indexed, h.isRegularEpi_indexed⟩

/-- **The model principles of §35.2 hold in `RT(B, A)` for a numerical algebra.** -/
theorem modelPrinciples :
    ModelPrinciples truthRepresentation (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p) :=
  Relative.modelPrinciples h.enumerationAxiom

end IsNumerical

end Relative

/-! ## Kleene's first algebra -/

namespace NativeComparison

open EffectiveTopos.Partiality Relative

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- `⟨e, x⟩ ↦ e · x`. -/
private def applyCode : ℕ :=
  (K₁).abstract (0 : Fin 1) (fun _ => (K₁).k)
    (.app (.app (.atom (K₁).first) (.var 0)) (.app (.atom (K₁).second) (.var 0)))

private theorem app_applyCode (e x : ℕ) : (K₁).app applyCode ((K₁).pair e x) = (K₁).app e x := by
  rw [applyCode, TuringMachine.nativeAlgebra.app_abstract]
  simp only [PartialCombinatoryAlgebra.evaluate, Part.bind_some, Function.update_self,
    TuringMachine.nativeAlgebra.first_pair, TuringMachine.nativeAlgebra.second_pair]

/-- Halting of `e · x`, as a predicate on pairs of numbers. -/
private def haltPred : Predicate (A := ℕ) (Assembly.product Assembly.naturalNumbers.{v}
    Assembly.naturalNumbers.{v}) := fun b x => b ∈ (K₁).app x.1.down x.2.down

private theorem recognizes_haltPred : Recognizes applyCode haltPred.{v} := by
  rintro _ ⟨e, x⟩ ⟨_, _, rfl, rfl, rfl⟩
  rw [app_applyCode]
  exact ⟨fun ⟨b, hb⟩ => Part.dom_iff_mem.mpr ⟨b, hb⟩, fun b hb => hb⟩

private theorem native_accept : ∃ c, ∀ e x, ∃ (d : ℕ) (s : ℕ → Bool), d ∈ app₂ K₁ c e x ∧
    StreamName K₁ d s ∧ ((∃ j, s j = true) ↔ ((K₁).app e x).Dom) := by
  have h := (semidecidable_native_iff _).mpr (semidecidable_of_recognizes recognizes_haltPred.{0})
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ h
  obtain ⟨t, -, ht⟩ := stream_family_name θ
  refine ⟨(K₁).curryPair t, fun e x => ?_⟩
  obtain ⟨d, hd, hs⟩ := ht ((K₁).pair e x) (ULift.up e, ULift.up x) ⟨_, _, rfl, rfl, rfl⟩
  refine ⟨d, _, ?_, hs, ?_⟩
  · rw [app₂, TuringMachine.nativeAlgebra.app_curryPair, Part.bind_some,
      TuringMachine.nativeAlgebra.app_curryPairAt]
    exact hd
  · exact (hit_iff_of_streamClassifier_eq θ (𝟙 _) haltPred hθ _).trans
      ⟨fun ⟨b, hb⟩ => Part.dom_iff_mem.mpr ⟨b, hb⟩, fun h => Part.dom_iff_mem.mp h⟩

private theorem native_halt : ∃ h, ∀ (a : ℕ) (s : ℕ → Bool), StreamName K₁ a s →
    (((K₁).app h a).Dom ↔ ∃ j, s j = true) := by
  have h : Partiality.Semidecidable (denoteRaw (hitPred (𝟙 (Relative.streams.{0, 0} K₁)))) := by
    rw [← semidecidable_native_iff, ← streamClassifier_eq]
    exact streamClassifier_semidecidable _
  obtain ⟨r, hr⟩ := recognizes_of_semidecidable _ h
  refine ⟨r, fun a s ha => ?_⟩
  obtain ⟨h₁, h₂⟩ := hr a (mkStream s ⟨a, ha⟩) ((streams_realizes_iff _ _).mpr ha)
  constructor
  · intro hd
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨j, -, hj⟩ := h₂ b hb
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact h₁ ⟨_, j, rfl, hj⟩

/-- **Kleene's first algebra is numerical.** -/
theorem isNumerical_native : IsNumerical K₁ where
  quote := by
    obtain ⟨g, -, hg⟩ := exists_numeral_inv.{0}
    obtain ⟨r, -, hr⟩ := g.tracked
    refine ⟨r, trivial, fun a => Part.eq_some_iff.mpr ?_⟩
    obtain ⟨b, hb, e⟩ := hr a (ULift.up a) rfl
    rw [show b = numeral K₁ a from e.trans (congrArg (numeral K₁) (hg _))] at hb
    exact hb
  unquote := by
    obtain ⟨f, -, hf⟩ := exists_numeral_hom.{0}
    obtain ⟨r, -, hr⟩ := f.tracked
    refine ⟨r, trivial, fun n => Part.eq_some_iff.mpr ?_⟩
    obtain ⟨b, hb, e⟩ := hr (numeral K₁ n) (ULift.up n) rfl
    rw [show b = n from e.trans (hf _)] at hb
    exact hb
  accept := by
    obtain ⟨c, hc⟩ := native_accept
    exact ⟨c, trivial, hc⟩
  halt := by
    obtain ⟨h, hh⟩ := native_halt
    exact ⟨h, trivial, hh⟩

/-- **The model principles hold in the effective topos.** -/
theorem modelPrinciples : ModelPrinciples truthRepresentation semidecidableTruth.{v}
    (modelNumerals.{0, v} K₁) := by
  rw [← sigmaTruth_native]
  exact isNumerical_native.modelPrinciples

end NativeComparison

end EffectiveDomainTheory
