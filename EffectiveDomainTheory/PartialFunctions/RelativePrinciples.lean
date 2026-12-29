import EffectiveDomainTheory.PartialFunctions.ModelPrinciples
import EffectiveDomainTheory.PartialFunctions.Recursion.RecursionWitnesses
import EffectiveDomainTheory.Realizers.RelativeSearch

/-!
# Choice, Markov's principle and the Rosolini description in `RT(B, A)` (§35.2)

§35.2 says where the model principles hold. Here four of them are proved in **every** relative
realizability topos `RT(B, A)`, with no hypothesis on the algebra:

* `Relative.rosoliniDominance`, `Relative.modelNumerals_overt` (Theorem 4.15): `Σ` is a dominance
  and `N` is overt.
* `Relative.isRosolini`: the members of `Σ` are the countable disjunctions of decidable truth
  values. The categorical part is `isRosolini_of_bits`: it holds for the finite-hit image of any
  object of bits with a true and a false point.
* `Relative.countableChoice`: Countable Choice, because `N × P` is partitioned, hence projective,
  when `P` is partitioned.
* `Relative.neg_neg_le`, `Relative.markovPrinciple`: the members of `Σ` are `¬¬`-stable, by
  first-hit search on names.

Consequently `⊥ ∈ Σ` (`Relative.bot_mem_sigma`) and the two-element chain is overt
(`Relative.two_overt`) in every `RT(B, A)`: the hypotheses that §34 and Theorem 29.1 ask of the
base topos are theorems there. The Enumeration axiom is different: it needs programs which are
numbers, and is the subject of `RelativeEnumeration`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w w'

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

/-! ## The Rosolini description for an object of bits -/

section Bits

variable {C : Type w} [Category.{w'} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {Bit X : C} {T : Subobject Bit} {t f : 𝟙_ C ⟶ Bit}

/-- A decidable predicate is the pullback of the true bit. -/
theorem exists_pull_bit (ht : T.Factors t) (hf : (Truth.neg ρ T).Factors f) {D : Subobject X}
    (hD : Truth.IsDecidable ρ D) : ∃ b : X ⟶ Bit, pull b T = D := by
  refine ⟨Truth.cond hD (toUnit X ≫ t) (toUnit X ≫ f), eq_of_holds fun S x => ?_⟩
  rw [holds_pull]
  constructor
  · intro h
    have k := hD.by_cases x (R := D) (w := x) (fun _ _ he => he) fun V e he => by
      have k₁ := holds_precomp h e
      rw [← Category.assoc, Truth.cond_neg hD _ _ he] at k₁
      have k₂ : (Truth.neg ρ T).Factors ((e ≫ x) ≫ toUnit X ≫ f) := by
        rw [← Category.assoc]
        exact holds_precomp hf _
      exact (Truth.degenerate_of_neg k₂ k₁).factors D _
    exact k
  · intro h
    rw [Truth.cond_pos hD _ _ h, ← Category.assoc]
    exact holds_precomp ht _

/-- **The finite-hit image of a decidable bit consists of the countable disjunctions of decidable
truth values.** -/
theorem isRosolini_of_bits (𝒩 : NumeralObject C) (hT : Truth.IsDecidable ρ T) (ht : T.Factors t)
    (hf : (Truth.neg ρ T).Factors f) :
    IsRosolini ρ (rosoliniImage (finiteHit ρ 𝒩.N T)) 𝒩 := by
  intro Γ P
  refine (admissible_iff_local_hit _ P).trans ⟨?_, ?_⟩
  · rintro ⟨S, q, hq, a, ha⟩
    refine ⟨S, q, hq, pull (MonoidalClosed.uncurry a) T, hT.pull _, ?_⟩
    rw [finiteHit_in_context] at ha
    exact ha.symm
  · rintro ⟨S, q, hq, D, hD, h⟩
    obtain ⟨b, rfl⟩ := exists_pull_bit ht hf hD
    refine ⟨S, q, hq, MonoidalClosed.curry b, ?_⟩
    rw [finiteHit_in_context, MonoidalClosed.uncurry_curry]
    exact h.symm

end Bits

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

variable {A : Type u} {p : RelativePCA A}

/-! ## Covers and empty assemblies -/

/-- Every object is covered by a partitioned assembly. -/
theorem exists_partitioned_cover (X : RealizabilityObject.{u, max u v} p) :
    ∃ (V : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned V)
      (q : Assembly.quotientObject V ⟶ X), IsRegularEpi q :=
  let P := partitionedPresentation X
  ⟨P.base, P.partitioned, P.quotient, P.regularEpi⟩

/-- Over an assembly without elements every subobject contains every other. -/
theorem le_of_isEmpty {X : Assembly.{u, max u v} p} [IsEmpty X]
    (S S' : Subobject (Assembly.quotientObject X)) : S ≤ S' := by
  obtain ⟨Q, _, rfl⟩ := rawPresentation S
  obtain ⟨Q', _, rfl⟩ := rawPresentation S'
  change denoteRaw Q ≤ denoteRaw Q'
  exact (denoteRaw_le_iff _ _).mpr ⟨p.k, p.k_mem, fun _ x => isEmptyElim x⟩

/-- A finite-hit predicate without hits is contained in every subobject. -/
theorem streamClassifier_le_of_no_hit {X : Assembly.{u, max u v} p}
    (θ : X ⟶ streams.{u, v} p) (h : ∀ x, x ∉ Hit θ)
    (S : Subobject (Assembly.quotientObject X)) : streamClassifier θ ≤ S := by
  obtain ⟨Q, _, rfl⟩ := rawPresentation S
  rw [streamClassifier_eq]
  change denoteRaw (hitPred θ) ≤ denoteRaw Q
  refine (denoteRaw_le_iff _ _).mpr ⟨p.k, p.k_mem, ?_⟩
  rintro _ x ⟨_, _, -, -, n, -, hn⟩
  exact (h x ⟨n, hn⟩).elim

/-- An assembly presents a degenerate object exactly when it has no elements. -/
theorem degenerate_quotientObject_iff {X : Assembly.{u, max u v} p} :
    Truth.Degenerate truthRepresentation.{u, v} (Assembly.quotientObject X) ↔ IsEmpty X := by
  constructor
  · intro h
    have hle : denoteRaw (fun _ _ => True : Predicate (A := A) X) ≤
        denoteRaw (fun _ _ => False) :=
      le_iff_holds.mpr fun T x _ => (h.comp x).factors _ x
    obtain ⟨r, -, hr⟩ := (denoteRaw_le_iff _ _).mp hle
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨_, -, hc⟩ := hr _ x ⟨a, a, rfl, ha, trivial⟩
    exact hc
  · intro hX S e r
    obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover S
    obtain ⟨f, -⟩ := Assembly.embedding_full (q ≫ e)
    have : IsEmpty V := ⟨fun x => isEmptyElim (f x)⟩
    refine holds_of_cover q ?_
    have k : (pull (q ≫ r) (Truth.value truthRepresentation.{u, v})).Factors (𝟙 _) :=
      le_iff_holds.mp (le_of_isEmpty ⊤ _) _ (Subobject.top_factors _)
    rwa [holds_pull, Category.id_comp] at k

/-! ## The object of bits -/

variable (p) in
/-- A point of the bits, out of the monoidal unit. -/
def bitAt (b : Bool) : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ bitObject.{u, v} p :=
  globalOneIsTerminal.from _ ≫ bitPoint p b

/-- A context in which the two bits agree is degenerate. -/
theorem degenerate_of_bitPoint_eq {S : RealizabilityObject.{u, max u v} p}
    {g h : S ⟶ globalOne.{u, v} p} (e : g ≫ bitPoint.{u, v} p true = h ≫ bitPoint p false) :
    Truth.Degenerate truthRepresentation.{u, v} S := by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover S
  refine Truth.Degenerate.of_cover q (degenerate_quotientObject_iff.mpr ⟨fun x => ?_⟩)
  obtain ⟨l, hl⟩ := Assembly.embedding_full (q ≫ g)
  obtain ⟨m, hm⟩ := Assembly.embedding_full (q ≫ h)
  have k : Assembly.quotientMap (l ≫ Assembly.constPoint _ (bitAssemblyPoint.{u, v} p true)) =
      Assembly.quotientMap (m ≫ Assembly.constPoint _ (bitAssemblyPoint.{u, v} p false)) := by
    refine (Assembly.embedding.map_comp l _).trans (Eq.trans ?_
      (Assembly.embedding.map_comp m _).symm)
    change Assembly.quotientMap l ≫ bitPoint p true = Assembly.quotientMap m ≫ bitPoint p false
    rw [hl, hm, Category.assoc, Category.assoc, e]
  have k' := Assembly.embedding.map_injective k
  have k'' := congrArg (fun (j : V ⟶ bits.{u, v} p) => (j x).down) k'
  exact Bool.noConfusion k''

theorem trueBit_true : (trueBit.{u, v} p).Factors (bitAt p true) :=
  (Subobject.mk_factors_iff _ _).mpr ⟨_, rfl⟩

theorem trueBit_false :
    (Truth.neg truthRepresentation.{u, v} (trueBit.{u, v} p)).Factors (bitAt p false) := by
  refine (Truth.holds_neg _ _).mpr fun S e he => ?_
  obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp he
  rw [bitAt, ← Category.assoc] at hg
  exact degenerate_of_bitPoint_eq hg

/-- A subobject of the bits which contains both points is everything. -/
theorem eq_top_of_bitPoint {P : Subobject (bitObject.{u, v} p)}
    (h : ∀ b, P.Factors (bitPoint p b)) : P = ⊤ := by
  obtain ⟨k, hk⟩ := exists_bitCases p fun b => P.factorThru _ (h b)
  have e : k ≫ P.arrow = 𝟙 _ := bit_hom_ext p _ _ fun b => by
    rw [← Category.assoc, hk, Subobject.factorThru_arrow, Category.comp_id]
  refine eq_top_iff.mpr (le_iff_holds.mpr fun T x _ => ?_)
  rw [← Category.comp_id x, ← e, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

theorem isDecidable_trueBit :
    Truth.IsDecidable truthRepresentation.{u, v} (trueBit.{u, v} p) := by
  have h : pull (Truth.name truthRepresentation.{u, v} (trueBit.{u, v} p))
      (Truth.decidable truthRepresentation.{u, v}) = ⊤ := by
    refine eq_top_of_bitPoint fun b => ?_
    rw [holds_pull, Truth.decidable_iff_isDecidable, classified_comp, Truth.homEquiv_name]
    cases b with
    | true =>
      refine Truth.isDecidable_top.of_eq (Eq.symm (eq_top_iff.mpr (le_iff_holds.mpr
        fun T x _ => ?_)))
      change (pull (bitPoint p true) (trueBit p)).Factors x
      rw [holds_pull]
      exact (Subobject.mk_factors_iff _ _).mpr ⟨x, rfl⟩
    | false =>
      refine Truth.isDecidable_falsum.of_eq (eq_of_holds fun T x => ?_)
      change _ ↔ (pull (bitPoint p false) (trueBit p)).Factors x
      rw [Truth.holds_falsum, holds_pull]
      refine ⟨fun h => h.factors _ _, fun h => ?_⟩
      obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp h
      exact degenerate_of_bitPoint_eq hg
  have k : (pull (Truth.name truthRepresentation.{u, v} (trueBit.{u, v} p))
      (Truth.decidable truthRepresentation.{u, v})).Factors (𝟙 _) := by
    rw [h]
    exact Subobject.top_factors _
  rwa [holds_pull, Category.id_comp] at k

/-- **The members of `Σ` in `RT(B, A)`** are the countable disjunctions of decidable truth
values. -/
theorem isRosolini :
    IsRosolini truthRepresentation (sigmaTruth.{u, v} p) (modelNumerals.{u, v} p) := by
  have h := isRosolini_of_bits (ρ := truthRepresentation) (modelNumerals.{u, v} p)
    isDecidable_trueBit trueBit_true trueBit_false
  rw [← rosoliniImage_finiteHit]
  exact h

theorem semidecidable_of_decidable {X : RealizabilityObject.{u, max u v} p} {P : Subobject X}
    (h : Truth.IsDecidable truthRepresentation.{u, v} P) : Semidecidable p P :=
  (isRosolini P).mpr (Locally.here ⟨pull (snd _ _) P, h.pull _, by
    rw [NumeralObject.existsOn_pull_snd]
    exact Subobject.pullback_id P⟩)

/-! ## Countable Choice -/

/-- A product with the numerals is projective over a partitioned assembly. -/
theorem regularProjective_numerals_tensor (V : Assembly.{u, max u v} p)
    [Assembly.IsPartitioned V] :
    RegularProjective ((modelNumerals.{u, v} p).N ⊗ Assembly.quotientObject V) :=
  RegularProjective.of_iso (Assembly.productComparisonIso (numerals.{u, v} p) V).symm
    (regularProjective_quotientObject (Assembly.product (numerals.{u, v} p) V))

/-- **Countable Choice holds in every `RT(B, A)`**: over a partitioned cover `P` of the context,
`N × P` is projective, so the total relation has a section. -/
theorem countableChoice : CountableChoice (modelNumerals.{u, v} p) := by
  intro Y Γ R hR
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover Γ
  let N : RealizabilityObject.{u, max u v} p := (modelNumerals.{u, v} p).N
  have hπ : IsRegularEpi (R.arrow ≫ snd Y (N ⊗ Γ)) := by
    obtain ⟨S, e, he, y, hy⟩ := hR (fst N Γ) (snd N Γ)
    have h : R.factorThru _ hy ≫ R.arrow ≫ snd Y (N ⊗ Γ) = e := by
      rw [← Category.assoc, Subobject.factorThru_arrow, lift_snd, lift_fst_snd, Category.comp_id]
    have : IsRegularEpi (R.factorThru _ hy ≫ R.arrow ≫ snd Y (N ⊗ Γ)) := by rwa [h]
    exact isRegularEpi_of_comp (R.factorThru _ hy) _
  obtain ⟨g, hg⟩ := regularProjective_numerals_tensor V (R.arrow ≫ snd Y (N ⊗ Γ)) (N ◁ q)
  refine ⟨_, q, hq, (g ≫ R.arrow) ≫ fst _ _, ?_⟩
  have e : lift ((g ≫ R.arrow) ≫ fst _ _) (N ◁ q) = g ≫ R.arrow := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd, ← hg, Category.assoc]
  rw [e]
  exact Subobject.factors_comp_arrow _

/-! ## Markov's principle -/

/-- **The members of `Σ` are `¬¬`-stable in every `RT(B, A)`.** Over a partitioned cover of the
context the predicate is the support of a stream family. The elements without a hit form an
assembly on which the double negation is refuted, so there are none; first-hit search then names
the hits. -/
theorem neg_neg_le {X : RealizabilityObject.{u, max u v} p} {S : Subobject X}
    (hS : Semidecidable p S) :
    Truth.neg truthRepresentation.{u, v} (Truth.neg truthRepresentation.{u, v} S) ≤ S := by
  refine le_iff_holds.mpr fun T x hx => ?_
  obtain ⟨W, _, q, hq⟩ := exists_partitioned_cover T
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable (pull (q ≫ x) S)
    (semidecidable_pullback (q ≫ x) hS)
  have hit : ∀ w, w ∈ Hit θ := by
    by_contra hw
    push Not at hw
    obtain ⟨w, hw⟩ := hw
    let i := Assembly.inclusion W (fun w => w ∉ Hit θ)
    have hn : (Truth.neg truthRepresentation.{u, v} S).Factors
        (Assembly.quotientMap i ≫ q ≫ x) := by
      refine (Truth.holds_neg _ _).mpr fun V e he => ?_
      have k : (streamClassifier (i ≫ θ)).Factors e := by
        have e₁ : streamClassifier (i ≫ θ) = pull (Assembly.quotientMap i)
            (streamClassifier θ) := by
          rw [streamClassifier, quotientMap_comp, Category.assoc, classifiedSubobject_comp]
        rw [e₁, hθ, holds_pull, holds_pull, Category.assoc]
        exact he
      have k' := le_iff_holds.mp (streamClassifier_le_of_no_hit (i ≫ θ) (fun w h => w.property h)
        (Truth.falsum truthRepresentation.{u, v} _)) e k
      exact (Truth.holds_falsum _ _).mp k'
    have hnn := holds_precomp hx (Assembly.quotientMap i ≫ q)
    rw [Category.assoc] at hnn
    exact (degenerate_quotientObject_iff.mp (Truth.degenerate_of_neg hnn hn)).false ⟨w, hw⟩
  obtain ⟨η, hη⟩ := exists_stream_of_semidecidable (⊤ : Subobject (Assembly.quotientObject W))
    (assembly_top W)
  have k := (support_order η θ).mpr fun w _ => hit w
  rw [hη, hθ] at k
  refine holds_of_cover q ?_
  have k' := le_iff_holds.mp k (𝟙 _) (Subobject.top_factors _)
  rwa [holds_pull, Category.id_comp] at k'

/-- **Markov's principle holds in every `RT(B, A)`.** -/
theorem markovPrinciple : MarkovPrinciple truthRepresentation (modelNumerals.{u, v} p) :=
  fun _ _ hP => neg_neg_le (modelNumerals_overt.admissible_existsOn
    (semidecidable_of_decidable hP))

/-- **The model principles of `RT(B, A)`, given the Enumeration axiom.** -/
theorem modelPrinciples (h : EnumerationAxiom (sigmaTruth.{u, v} p) (modelNumerals.{u, v} p)) :
    ModelPrinciples truthRepresentation (sigmaTruth.{u, v} p) (modelNumerals.{u, v} p) where
  dominance := rosoliniDominance
  overt := modelNumerals_overt
  rosolini := isRosolini
  choice := countableChoice
  markov := markovPrinciple
  enumeration := h

/-! ## The hypotheses on the base topos -/

/-- **`⊥ ∈ Σ` in every `RT(B, A)`**: the constantly false stream has no hit. -/
theorem bot_mem_sigma : (sigmaTruth.{u, v} p).Factors (Truth.bot truthRepresentation.{u, v}) := by
  rw [← SemidecidableUpper.admissible_homEquiv_iff (ρ := truthRepresentation.{u, v})]
  have h : truthRepresentation.{u, v}.homEquiv (Truth.bot truthRepresentation.{u, v}) =
      Truth.falsum truthRepresentation.{u, v} (𝟙_ (RealizabilityObject.{u, max u v} p)) :=
    eq_of_holds fun T x => by rw [← Truth.holds_comp, Truth.holds_bot, Truth.holds_falsum]
  rw [h]
  exact semidecidable_of_decidable Truth.isDecidable_falsum

/-- **The two-element chain is overt in every `RT(B, A)`.** -/
theorem two_overt : Overt truthRepresentation (sigmaTruth.{u, v} p)
    (Two.obj truthRepresentation.{u, v}).carrier :=
  Overt.of_cover ((modelNumerals.{u, v} p).isZero truthRepresentation) modelNumerals_overt

end Relative

end EffectiveDomainTheory
