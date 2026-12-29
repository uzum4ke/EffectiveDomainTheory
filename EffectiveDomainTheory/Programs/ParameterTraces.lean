import EffectiveDomainTheory.Programs.NumericalSemidecisions

/-!
# Uniform implementation of the trace isomorphism (Proposition 43.4)

Proposition 43.4: "Let `P` be partitioned, with naming map `ε`, and let `θ(ε(p), e, s)` be a
tracked total stream for the pullback of `u : P × PC → Σ`. The trace
`S_p(g) ⇔ ∃s θ(ε(p), j(g), s) = 1` and its extension implement the parameterized instance of
Theorem 36.3. Their semidecidable witnesses are transformed uniformly, and the construction descends
along parameter covers."

By Proposition 39.3 a map `u : Γ × PC → Σ` is a `Σ`-predicate `K` on `N × Γ` saturated along the
program cover `q : N ↠ PC`. A partitioned parameter object is `Q(V)` for a partitioned assembly
`V`; its naming map `ε` is `Assembly.realizer V`. A hit of a staged semidecision is recorded as
`θ = 0` (`StageHit`), the convention of the witness transformations of §43.1.

* **The tracked total stream on names** (`NamedStages`, `exists_namedStages`). The pullback of a
  `Σ`-predicate `K` on `N × Q(V)` to `numerals × V` has a stream family. The index of its support
  at `(n, x)` is computed from the name `ε(x)` by a total recursive map (`exists_nameIndex`).
  Composing with the bounded stage test of application `b · ē↓` (`appDomain`) gives one total
  recursive `θ` on all numbers. Its hits at `(ε(x), e)` are exactly `K(e, x)`, at every stage of
  `Q(V)`.
* **(i) Uniform implementation.** For each valid parameter name the index support is extensional
  (`NamedStages.extensional`). The trace at a name is `S_x(g) ⇔ ∃s θ(ε(x), j(g), s)`
  (`CodeData.ParamTrace`). Switching proves its upperness (`CodeData.paramTrace_mono`) with a
  uniform witness transformation (`CodeData.switchWitness_name`). Freezing returns a finite
  `g ⊆ φ_e` and a hit at `j(g)` (`CodeData.freezeWitness_name`).
* **(ii) Converse construction.** From those witnesses switching finds a hit at `e`
  (`CodeData.extendWitness_name`). Together, `K(e, x) ⇔ ∃g ⊆ φ_e. S_x(g)` at every name
  (`CodeData.factors_iff_exists_paramTrace`). The transformations are single partial recursive
  relations applied to inputs containing the name `ε(x)`, so they are uniform in the name.
* **The trace in `Eff`** is `S(g, γ) = K(j(g), γ)` (`CodeData.trace`). On enumerated graphs and
  parameter names it is implemented by `θ` (`CodeData.factors_trace_enum`). Its extension recovers
  `K` (`CodeData.factors_iff_trace`, the parameterized instance of Theorem 36.3), so a saturated
  predicate is determined by its trace (`CodeData.trace_injective`).
* **(iii) Inverse comparison and descent.** The trace is compatible with reindexing
  (`CodeData.trace_pull`). Equal parameter denotations give equal predicates and equal traces
  (`accepts_kernelPair`, `CodeData.trace_kernelPair`, `CodeData.paramTrace_kernelPair`).
  Kernel-pair descent (`pull_exists_of_kernelPair`, `existsUnique_descent_param`) then gives the
  construction on every parameter object (`CodeData.exists_parameterImplementation`). The inverse
  identities are those of the intrinsic trace isomorphism `observationIso_programCover`.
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
open Descent FunctionObject

/-! ## Kernel-pair descent of predicates -/

section KernelPair

variable {C : Type*} [Category C] [Regular C]

/-- **Kernel-pair descent of a predicate**: a predicate whose truth is constant on the kernel pair
of `d` is the pullback of its image along `d`. -/
theorem pull_exists_of_kernelPair {X Y : C} (d : X ⟶ Y) (K : Subobject X)
    (h : ∀ ⦃T : C⦄ (a b : T ⟶ X), a ≫ d = b ≫ d → K.Factors a → K.Factors b) :
    pull d ((Subobject.«exists» d).obj K) = K := by
  refine eq_of_holds fun T x => ?_
  rw [holds_pull, holds_exists]
  constructor
  · rintro ⟨S, e, he, y, hy, hK⟩
    exact holds_of_cover e (h y (e ≫ x) (by rw [hy, Category.assoc]) hK)
  · exact fun hx => Locally.here ⟨x, (Category.id_comp _).symm, hx⟩

variable [CartesianMonoidalCategory C]

/-- Saturation along `q` survives reindexing of the parameter. -/
theorem saturated_pull_param {B P Γ Δ : C} {q : B ⟶ P} {K : Subobject (B ⊗ Γ)}
    (hs : Saturated q K) (h : Δ ⟶ Γ) : Saturated q (pull (B ◁ h) K) :=
  fun _ b b' γ hb hK => by
    rw [holds_pull, lift_whiskerLeft] at hK ⊢
    exact hs b b' (γ ≫ h) hb hK

/-- **Kernel-pair descent along a parameter cover**: a predicate on `N × B` whose truth at
`(n, a)` depends only on the denotation `c(a)` is the pullback along `N × c` of a unique predicate
on `N × Γ`, its image. -/
theorem existsUnique_descent_param {N B Γ : C} (c : B ⟶ Γ) [IsRegularEpi c]
    (K : Subobject (N ⊗ B))
    (h : ∀ ⦃T : C⦄ (n : T ⟶ N) (a b : T ⟶ B), a ≫ c = b ≫ c → K.Factors (lift n a) →
      K.Factors (lift n b)) :
    ∃! K' : Subobject (N ⊗ Γ), pull (N ◁ c) K' = K := by
  refine ⟨(Subobject.«exists» (N ◁ c)).obj K,
    pull_exists_of_kernelPair _ K fun T a b hab hK => ?_, fun K' hK' => ?_⟩
  · have h₁ : a ≫ fst N B = b ≫ fst N B := by
      simpa using congrArg (· ≫ fst N Γ) hab
    have h₂ : (a ≫ snd N B) ≫ c = (b ≫ snd N B) ≫ c := by
      simpa using congrArg (· ≫ snd N Γ) hab
    rw [← lift_comp_fst_snd a] at hK
    rw [← lift_comp_fst_snd b, ← h₁]
    exact h _ _ _ h₂ hK
  · rw [← hK', exists_pullback_cover]

end KernelPair

variable {p : RelativePCA ℕ} {o : Registers.Syntax}
variable (R : RegisterRealization p o)

/-! ## The bounded stage test of application -/

/-- **The application domain** `{(e, b) | b · ē↓}`, a `Σ`-subset of `N × N`. -/
def appDomain : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  pull (numPair.{v} p) (streamClassifier (IsNumerical.haltingStreams.{v} R.numerical))

theorem admissible_appDomain :
    Admissible truthRepresentation (sigmaTruth.{0, v} p) (appDomain.{v} R) :=
  semidecidable_pullback _ (streamClassifier_semidecidable _)

theorem factors_appDomain (e b : ℕ) :
    (appDomain.{v} R).Factors (lift (numPt.{v} p e) (numPt p b)) ↔
      (p.app b (numeral p e)).Dom := by
  rw [appDomain, holds_pull, numPt, numPt, lift_numPair, factors_streamClassifier_iff]
  exact ⟨fun h => (R.numerical.mem_hit_haltingStreams _).mp (h PUnit.unit),
    fun h _ => (R.numerical.mem_hit_haltingStreams _).mpr h⟩

/-! ## The tracked total stream on parameter names -/

section Names

variable {V : Assembly.{0, v} p}

include R in
/-- **The index of the support, from a parameter name.** For a stream family on
`numerals × V`, a program whose domain at `n̄` is the support of the family at `(n, x)` is
computed from the name `ε(x)` by a total recursive map. -/
theorem exists_nameIndex [V.IsPartitioned]
    (η : Assembly.product (numerals.{0, v} p) V ⟶ streams.{0, v} p) :
    ∃ g : ℕ → ℕ, TotalIn o.oracle g ∧ ∀ (n : ℕ) (x : V),
      (p.app (g (Assembly.realizer V x)) (numeral p n)).Dom ↔
        ((ULift.up n, x) : Assembly.product (numerals.{0, v} p) V) ∈ Hit η := by
  obtain ⟨h₀, -, hh⟩ := R.numerical.halt
  obtain ⟨t, -, ht⟩ := stream_family_name η
  obtain ⟨w, hw⟩ := R.simulate
  refine ⟨IsNumerical.indexAt p t h₀, ?_, fun n x => ?_⟩
  · refine (PartrecIn.comp (Registers.partrecIn_eval o) (TotalIn.mkPair (TotalIn.const w)
      (TotalIn.mkPair (TotalIn.const (IsNumerical.indexCode p t h₀)) TotalIn.id))).congr
      fun a c => ?_
    simp [hw, IsNumerical.app_indexCode]
  · obtain ⟨c, hc, hs⟩ := ht (p.pair (numeral p n) (Assembly.realizer V x)) (ULift.up n, x)
      ⟨_, _, rfl, rfl, Assembly.realizer_spec V x⟩
    rw [IsNumerical.app_indexAt (Part.eq_some_iff.mpr hc)]
    exact hh c _ hs

/-- **`θ(ε(x), e, s)` is a tracked total stream for `K` on parameter names**: at every stage
`Q(W)` of numerals `α` and parameters `ξ`, `K` holds at `(α, ξ)` exactly when every `w` has a hit
of `θ` at the name `ε(ξ w)` and the index `α w`. -/
def NamedStages (K : Subobject ((modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V))
    (θ : ℕ → ℕ) : Prop :=
  ∀ ⦃W : Assembly.{0, v} p⦄ (α : W ⟶ numerals.{0, v} p) (ξ : W ⟶ V),
    K.Factors (lift (numQ α) (Assembly.quotientMap ξ)) ↔
      ∀ w, Accepts θ (Assembly.realizer V (ξ w)) (α w).down

variable (V) in
/-- The comparison `Q(numerals × V) ⟶ N × Q(V)`. -/
def paramPair : Assembly.quotientObject (Assembly.product (numerals.{0, v} p) V) ⟶
    (modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V :=
  lift (numQ (Assembly.fst (numerals.{0, v} p) V))
    (Assembly.quotientMap (Assembly.snd (numerals.{0, v} p) V))

theorem quotientMap_pairLift_paramPair {W : Assembly.{0, v} p} (α : W ⟶ numerals.{0, v} p)
    (ξ : W ⟶ V) :
    Assembly.quotientMap (Assembly.pairLift α ξ) ≫ paramPair V =
      lift (numQ α) (Assembly.quotientMap ξ) := by
  have h₁ : Assembly.pairLift α ξ ≫ Assembly.fst (numerals.{0, v} p) V = α :=
    Assembly.Hom.ext fun _ => rfl
  have h₂ : Assembly.pairLift α ξ ≫ Assembly.snd (numerals.{0, v} p) V = ξ :=
    Assembly.Hom.ext fun _ => rfl
  rw [paramPair, comp_lift, ← numQ_comp, ← quotientMap_comp, h₁, h₂]

include R in
/-- **Proposition 43.4, the stream on names.** A `Σ`-predicate on indices and a partitioned
parameter object has a single total recursive staged semidecision `θ(ε(x), e, s)` on parameter
names. -/
theorem exists_namedStages [V.IsPartitioned]
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K) :
    ∃ θ : ℕ → ℕ, TotalIn o.oracle θ ∧ NamedStages K θ := by
  obtain ⟨η, hη⟩ := exists_stream_of_semidecidable (pull (paramPair V) K)
    (semidecidable_pullback (paramPair V) hK)
  obtain ⟨g, hg, hgη⟩ := exists_nameIndex R η
  obtain ⟨θ₀, hθ₀, hθ₀K⟩ := exists_stagedSemidecision R (admissible_appDomain.{v} R)
  refine ⟨fun z => θ₀ (Nat.pair (g (fstN z)) (sndN z)),
    hθ₀.comp (TotalIn.mkPair (hg.comp (by totalIn_proj)) (by totalIn_proj)), fun W α ξ => ?_⟩
  have k := factors_streamClassifier_iff η (Assembly.pairLift α ξ)
  rw [hη, holds_pull, quotientMap_pairLift_paramPair] at k
  rw [k]
  refine forall_congr' fun w => (hgη (α w).down (ξ w)).symm.trans ?_
  rw [← factors_appDomain.{v} R, ← hθ₀K]
  simp only [Accepts, StageHit, Oracle.fstN_pair, Oracle.sndN_pair]

include R in
/-- **For each valid parameter name the index support is extensional** (43.4(i)): the predicate
is saturated along `q`, so its hits at the name `ε(x)` respect equality of programs. -/
theorem NamedStages.extensional
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V)} {θ : ℕ → ℕ}
    (hθK : NamedStages K θ) (hs : Saturated (programCover.{v} R) K) (x : V) :
    Extensional o θ (Assembly.realizer V x) := by
  intro e d hed he
  let ι := Assembly.inclusion V (· = x)
  let α : Assembly.restrict V (· = x) ⟶ numerals.{0, v} p :=
    Assembly.const _ (ULift.up e) ⟨_, numeral_mem p e, rfl⟩
  let β : Assembly.restrict V (· = x) ⟶ numerals.{0, v} p :=
    Assembly.const _ (ULift.up d) ⟨_, numeral_mem p d, rfl⟩
  have h₁ : K.Factors (lift (numQ α) (Assembly.quotientMap ι)) :=
    (hθK α ι).mpr fun w => by obtain ⟨_, rfl⟩ := w; exact he
  have h₂ := hs (numQ α) (numQ β) (Assembly.quotientMap ι)
    ((programCover_eq_iff_eval R α β).mpr fun _ n m => hed n m) h₁
  exact (hθK β ι).mp h₂ ⟨x, rfl⟩

/-- **Equal parameter denotations give equal predicates** (43.4(iii)): along a parameter cover
`c`, the hits of `θ` at names of equal denotation agree. -/
theorem accepts_kernelPair {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)} {c : Assembly.quotientObject V ⟶ Γ}
    {θ : ℕ → ℕ} (hθK : NamedStages (pull ((modelNumerals.{0, v} p).N ◁ c) K) θ)
    {W : Assembly.{0, v} p} (ξ ξ' : W ⟶ V)
    (h : Assembly.quotientMap ξ ≫ c = Assembly.quotientMap ξ' ≫ c)
    (α : W ⟶ numerals.{0, v} p) :
    (∀ w, Accepts θ (Assembly.realizer V (ξ w)) (α w).down) ↔
      ∀ w, Accepts θ (Assembly.realizer V (ξ' w)) (α w).down := by
  refine (hθK α ξ).symm.trans (Iff.trans ?_ (hθK α ξ'))
  rw [holds_pull, holds_pull, lift_whiskerLeft, lift_whiskerLeft, h]

end Names

/-! ## The trace, its extension and the uniform witnesses -/

namespace CodeData

variable {R} (D : CodeData.{v} R)

/-- **The semidecidable trace** `S(g, γ) = K(j(g), γ)` in `Eff`: restriction along `j × Γ`. -/
def trace {Γ : RealizabilityObject.{0, v} p} (K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)) :
    Subobject (Gr.{v} p ⊗ Γ) :=
  pull (graphCode R D.tracked_δ D.enumEqDecision D.tracked_E ▷ Γ) K

theorem factors_trace_iff {Γ T : RealizabilityObject.{0, v} p}
    (K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)) (g : T ⟶ Gr.{v} p) (γ : T ⟶ Γ) :
    (D.trace K).Factors (lift g γ) ↔
      K.Factors (lift (g ≫ graphCode R D.tracked_δ D.enumEqDecision D.tracked_E) γ) := by
  rw [trace, holds_pull, lift_whiskerRight]

/-- **The extension of the trace recovers the predicate**: the parameterized instance of
Theorem 36.3, `K(c, γ) ⇔ ∃g. g ∈ q(c) ∧ S(g, γ)`. -/
theorem factors_iff_trace {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hs : Saturated (programCover.{v} R) K) {T : RealizabilityObject.{0, v} p}
    (c : T ⟶ (modelNumerals.{0, v} p).N) (γ : T ⟶ Γ) :
    K.Factors (lift c γ) ↔ Locally T (fun S e => ∃ g : S ⟶ Gr.{v} p,
      (pres truthRepresentation (modelNumerals.{0, v} p)).Mem g
        ((e ≫ c ≫ programCover.{v} R) ≫ pcArrow p R) ∧
      (D.trace K).Factors (lift g (e ≫ γ))) := by
  rw [factors_iff_graphCode R D.graphDecision D.tracked_δ D.enumEqDecision D.tracked_E hK hs c γ]
  simp only [factors_trace_iff]

/-- **Directed reconstruction**: a saturated `Σ`-predicate is determined by its trace. -/
theorem trace_injective {Γ : RealizabilityObject.{0, v} p}
    {K K' : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hK' : Admissible truthRepresentation (sigmaTruth.{0, v} p) K')
    (hs : Saturated (programCover.{v} R) K) (hs' : Saturated (programCover.{v} R) K')
    (h : D.trace K = D.trace K') : K = K' := by
  refine eq_of_holds fun T x => ?_
  rw [← lift_comp_fst_snd x, D.factors_iff_trace hK hs, D.factors_iff_trace hK' hs', h]

/-- **Compatibility with reindexing**: the trace of a reindexed predicate is the reindexed
trace. -/
theorem trace_pull {Γ Δ : RealizabilityObject.{0, v} p}
    (K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)) (h : Δ ⟶ Γ) :
    D.trace (pull ((modelNumerals.{0, v} p).N ◁ h) K) = pull (Gr.{v} p ◁ h) (D.trace K) := by
  refine eq_of_holds fun T x => ?_
  rw [← lift_comp_fst_snd x, D.factors_trace_iff, holds_pull, holds_pull, lift_whiskerLeft,
    lift_whiskerLeft, D.factors_trace_iff]

/-- **Equal parameter denotations give equal traces** (43.4(iii)), by restriction along `q j`. -/
theorem trace_kernelPair {B Γ : RealizabilityObject.{0, v} p}
    (K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)) (c : B ⟶ Γ)
    {T : RealizabilityObject.{0, v} p} (g : T ⟶ Gr.{v} p) (a b : T ⟶ B) (hab : a ≫ c = b ≫ c) :
    (D.trace (pull ((modelNumerals.{0, v} p).N ◁ c) K)).Factors (lift g a) ↔
      (D.trace (pull ((modelNumerals.{0, v} p).N ◁ c) K)).Factors (lift g b) := by
  rw [trace_pull, holds_pull, holds_pull, lift_whiskerLeft, lift_whiskerLeft, hab]

/-- **The trace descends along a parameter cover**: it is the image of the trace on the cover. -/
theorem trace_descend {B Γ : RealizabilityObject.{0, v} p}
    (K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)) (c : B ⟶ Γ) [IsRegularEpi c] :
    D.trace K = (Subobject.«exists» (Gr.{v} p ◁ c)).obj
      (D.trace (pull ((modelNumerals.{0, v} p).N ◁ c) K)) := by
  rw [trace_pull, exists_pullback_cover]

section Names

variable {V : Assembly.{0, v} p}

/-- **The trace at a parameter name**, on list codes `l` of finite graphs:
`S_x(ν(l)) ⇔ ∃s θ(ε(x), j(ν(l)), s)`. -/
def ParamTrace (θ : ℕ → ℕ) (x : V) (l : ℕ) : Prop :=
  Accepts θ (Assembly.realizer V x) (D.code l)

/-- **The trace is implemented by `θ`** on enumerated graphs and parameter names. -/
theorem factors_trace_enum
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V)} {θ : ℕ → ℕ}
    (hθK : NamedStages K θ) {W : Assembly.{0, v} p} (ℓ : W ⟶ numerals.{0, v} p) (ξ : W ⟶ V) :
    (D.trace K).Factors (lift (numQ ℓ ≫ graphEnum.{v} p) (Assembly.quotientMap ξ)) ↔
      ∀ w, D.ParamTrace θ (ξ w) (ℓ w).down := by
  have hc : numQ ℓ ≫ numQ (listCodeHom R D.tracked_δ D.enumEqDecision D.tracked_E) =
      numQ (ℓ ≫ listCodeHom R D.tracked_δ D.enumEqDecision D.tracked_E) :=
    (numQ_comp _ _).symm
  rw [factors_trace_iff, Category.assoc, graphEnum_graphCode, hc]
  exact hθK _ ξ

/-- **Equal parameter denotations give equal traces on names** (43.4(iii)). -/
theorem paramTrace_kernelPair {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)} {c : Assembly.quotientObject V ⟶ Γ}
    {θ : ℕ → ℕ} (hθK : NamedStages (pull ((modelNumerals.{0, v} p).N ◁ c) K) θ)
    {W : Assembly.{0, v} p} (ξ ξ' : W ⟶ V)
    (h : Assembly.quotientMap ξ ≫ c = Assembly.quotientMap ξ' ≫ c)
    (ℓ : W ⟶ numerals.{0, v} p) :
    (∀ w, D.ParamTrace θ (ξ w) (ℓ w).down) ↔ ∀ w, D.ParamTrace θ (ξ' w) (ℓ w).down :=
  (D.factors_trace_enum hθK ℓ ξ).symm.trans
    ((D.trace_kernelPair K c _ _ _ h).trans (D.factors_trace_enum hθK ℓ ξ'))

variable {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V)} {θ : ℕ → ℕ}

/-- **The trace at a name is upper** (43.4(i)): switching transforms a hit at `j(g)` along
`g ⊆ h`. -/
theorem paramTrace_mono (hθ : TotalIn o.oracle θ) (hθK : NamedStages K θ)
    (hs : Saturated (programCover.{v} R) K) (x : V) {l l' : ℕ}
    (hll : ∀ n m, D.δ ((n, m), l) = true → D.δ ((n, m), l') = true)
    (h : D.ParamTrace θ x l) : D.ParamTrace θ x l' :=
  D.accepts_code_mono hθ (hθK.extensional R hs x) hll h

/-- **Switching, uniformly in the parameter name**: from `g ⊆ h` and a hit at `j(g)` at the name
`ε(x)`, the switching witness transformation terminates, and its outputs end in a hit at
`j(h)`. -/
theorem switchWitness_name (hθ : TotalIn o.oracle θ) (hθK : NamedStages K θ)
    (hs : Saturated (programCover.{v} R) K) (x : V) {l l' s : ℕ}
    (hll : ∀ n m, D.δ ((n, m), l) = true → D.δ ((n, m), l') = true)
    (ht : StageHit θ (Assembly.realizer V x) (D.code l) s) :
    (∃ y, SwitchWitness hθ
        (Nat.pair (Nat.pair (Assembly.realizer V x) (Nat.pair (D.code l) (D.code l'))) s) y) ∧
      ∀ y, SwitchWitness hθ
          (Nat.pair (Nat.pair (Assembly.realizer V x) (Nat.pair (D.code l) (D.code l'))) s) y →
        StageHit θ (Assembly.realizer V x) (D.code l') (sndN y) := by
  have k := switchWitness_spec hθ (hθK.extensional R hs x)
    (fun n m h => (D.eval_code _ n m).mpr (hll n m ((D.eval_code _ n m).mp h))) ht
  exact ⟨k.1, fun y hy => (k.2 y hy).2⟩

/-- **Freezing, uniformly in the parameter name** (43.4(i)): from a hit at an input index `f`
at the name `ε(x)`, the freezing witness transformation terminates. Each output gives a finite
`g ⊆ φ_f`, a hit at `j(g)`, and the finite simulation witnessing the containment. -/
theorem freezeWitness_name (hθ : TotalIn o.oracle θ) (hθK : NamedStages K θ)
    (hs : Saturated (programCover.{v} R) K) (x : V) {f s : ℕ}
    (hf : StageHit θ (Assembly.realizer V x) f s) :
    (∃ y, D.FreezeWitness hθ (Nat.pair (Nat.pair (Assembly.realizer V x) f) s) y) ∧
      ∀ y, D.FreezeWitness hθ (Nat.pair (Nat.pair (Assembly.realizer V x) f) s) y →
        (∀ n m, D.δ ((n, m), fstN y) = true → Registers.Eval o f n m) ∧
          StageHit θ (Assembly.realizer V x) (D.code (fstN y)) (fstN (sndN y)) ∧
            D.Θ ((f, fstN y), sndN (sndN y)) = true :=
  D.freezeWitness_spec hθ (hθK.extensional R hs x) hf

/-- **The converse construction, uniformly in the parameter name** (43.4(ii)): from a finite
`g ⊆ φ_e` and a hit at `j(g)` at the name `ε(x)`, switching finds a hit at `e`. -/
theorem extendWitness_name (hθ : TotalIn o.oracle θ) (hθK : NamedStages K θ)
    (hs : Saturated (programCover.{v} R) K) (x : V) {l e t : ℕ}
    (hl : ∀ n m, D.δ ((n, m), l) = true → Registers.Eval o e n m)
    (ht : StageHit θ (Assembly.realizer V x) (D.code l) t) :
    (∃ y, D.ExtendWitness hθ (Nat.pair (Nat.pair (Assembly.realizer V x) (Nat.pair l e)) t) y) ∧
      ∀ y, D.ExtendWitness hθ (Nat.pair (Nat.pair (Assembly.realizer V x) (Nat.pair l e)) t) y →
        StageHit θ (Assembly.realizer V x) e (sndN y) :=
  D.extendWitness_spec hθ (hθK.extensional R hs x) hl ht

/-- **The extension formula at parameter names**: `K(e, x) ⇔ ∃g ⊆ φ_e. S_x(g)`, at every stage
of `Q(V)`. Freezing gives the forward direction and switching the reverse. -/
theorem factors_iff_exists_paramTrace (hθ : TotalIn o.oracle θ) (hθK : NamedStages K θ)
    (hs : Saturated (programCover.{v} R) K) {W : Assembly.{0, v} p}
    (α : W ⟶ numerals.{0, v} p) (ξ : W ⟶ V) :
    K.Factors (lift (numQ α) (Assembly.quotientMap ξ)) ↔
      ∀ w, ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval o (α w).down n m) ∧
        D.ParamTrace θ (ξ w) l :=
  (hθK α ξ).trans (forall_congr' fun w =>
    D.accepts_iff_exists_code hθ (hθK.extensional R hs (ξ w)))

end Names

/-- **Proposition 43.4 on every parameter object.** A `Σ`-predicate `K` on `N × Γ`, saturated
along `q`, has a partitioned parameter cover `c : Q(V) ↠ Γ` and a single total recursive stream
`θ(ε(x), e, s)` on the names of `V` for the pullback of `K`. Every name has an extensional index
support. The trace of the pullback is the pullback of the trace. The predicate and its trace are
the images of their pullbacks along the cover. -/
theorem exists_parameterImplementation {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hs : Saturated (programCover.{v} R) K) :
    ∃ (V : Assembly.{0, v} p) (_ : V.IsPartitioned) (c : Assembly.quotientObject V ⟶ Γ)
      (_ : IsRegularEpi c) (θ : ℕ → ℕ), TotalIn o.oracle θ ∧
        NamedStages (pull ((modelNumerals.{0, v} p).N ◁ c) K) θ ∧
        (∀ x : V, Extensional o θ (Assembly.realizer V x)) ∧
        D.trace (pull ((modelNumerals.{0, v} p).N ◁ c) K) = pull (Gr.{v} p ◁ c) (D.trace K) ∧
        K = (Subobject.«exists» ((modelNumerals.{0, v} p).N ◁ c)).obj
          (pull ((modelNumerals.{0, v} p).N ◁ c) K) ∧
        D.trace K = (Subobject.«exists» (Gr.{v} p ◁ c)).obj
          (D.trace (pull ((modelNumerals.{0, v} p).N ◁ c) K)) := by
  obtain ⟨V, hV, c, hc⟩ := exists_partitioned_cover Γ
  obtain ⟨θ, hθ, hθK⟩ := exists_namedStages R (K := pull ((modelNumerals.{0, v} p).N ◁ c) K)
    (semidecidable_pullback _ hK)
  exact ⟨V, hV, c, hc, θ, hθ, hθK,
    fun x => hθK.extensional R (saturated_pull_param hs c) x, D.trace_pull K c,
    (exists_pullback_cover _ K).symm, D.trace_descend K c⟩

end CodeData

end EffectiveDomainTheory.Relative
