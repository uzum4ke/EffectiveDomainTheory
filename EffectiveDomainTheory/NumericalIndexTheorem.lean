import EffectiveDomainTheory.NumericalGraphCode

/-!
# The finite-information theorem on program indices (Theorem 43.3, by descent)

Theorem 43.3: "For an extensional c.e. index set `W`, define the c.e. set of finite graphs
`S_W = {g ∈ G | j(g) ∈ W}`. For every partial computable `f`, `f ∈ A ⇔ ∃g ∈ S_W (g ⊆ f)` (43.1).
[...] Consequently restriction to effective points gives an isomorphism in `Eff`
`O_F ≅ Σ^PC` (43.2). *Proof.* By Proposition 39.3, the saturated classifier `N → Σ` descends to a
map `u : PC → Σ`. Apply Theorem 36.3. Its finite trace is `S_u(g) = u(↓g) = u(q(j(g)))`, which is
exactly the predicate `j(g) ∈ W`. The trace-extension formula gives (43.1), and (43.2) is the
intrinsic isomorphism already proved there."

* **`q ∘ j` is the principal ideal map** `G → PC`, `g ↦ ↓g` (`graphCode_principal`).
* **(43.1), internally and in a parameter** (`factors_iff_graphCode`): a `Σ`-predicate `K` on
  `N × Γ` that is saturated along `q` holds at `(c, γ)` exactly when, locally, some finite graph
  `g` of the ideal `q(c)` has `K(j(g), γ)`. The parameter `Γ` is arbitrary, so this is the
  object-level statement of §43.1.
* **(43.2)** is `ModelPrinciples.computationObsIso` (Theorem 36.3) at the program cover
  (`observationIso_programCover`), and the correspondence of `Σ`-predicates on indices with
  observations of `F` is `indexObservationEquiv` at `q` (`indexObservationEquiv_programCover`).

For the explicit witness transformations (Lemmas 43.1 and 43.2) the internal statements are read on
numerals:

* inclusion of enumerated graphs is decided by a tracked `I(l, l')` (`exists_inclDecision`);
* `ν(l) ⊆ φ_e` is `∀x ∈ ν(l). U(x, e)` (`mem_programCover_iff_forallMem`);
* **directedness** of the ideal `q(e)` gives, for two codes of finite subgraphs of `φ_e`, a code of
  a common finite extension inside `φ_e` (`exists_upperCode`);
* **the graph is the union of the ideal**: every pair of `φ_e` lies in the code of a finite
  subgraph (`exists_code_of_eval`), and the empty graph has a code (`exists_emptyCode`).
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
open FunctionObject FinitePower Descent

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## `q ∘ j` is the principal ideal map -/

section Principal

variable (R : RegisterRealization p o)
variable {δ : (ℕ × ℕ) × ℕ → Bool} (hδ : GraphDecision.{v} p δ) (hδt : Tracked p δ)
variable {E : ℕ × ℕ → Bool} (hE : EnumEqDecision.{v} p E) (hEt : Tracked p E)

include hδ in
/-- **`q(j(g)) = ↓g`**: the program point of the code of a finite graph is its principal ideal. -/
theorem graphCode_principal :
    graphCode R hδt hE hEt ≫ programCover.{v} R =
      R.numerical.modelPrinciples.principal (modelNumerals.{0, v} p).isFiniteData_graphs := by
  have h₂ := ModelPrinciples.principal_arrow R.numerical.modelPrinciples
    (modelNumerals.{0, v} p).isFiniteData_graphs
  apply (cancel_mono (pcArrow p R)).mp
  refine Eq.trans ?_ h₂.symm
  apply (cancel_mono (pres truthRepresentation (modelNumerals.{0, v} p)).locus.arrow).mp
  apply Ideal.ext
  intro T e a
  have k := mem_graphCode_iff R hδ hδt hE hEt e a
  have k₂ := ApproximationPresentation.mem_basic (R := pres truthRepresentation
    (modelNumerals.{0, v} p)) a e
  have e₁ : e ≫ ((graphCode R hδt hE hEt ≫ programCover.{v} R) ≫ pcArrow p R) ≫
      (pres truthRepresentation (modelNumerals.{0, v} p)).locus.arrow =
      (e ≫ graphCode R hδt hE hEt ≫ programCover.{v} R ≫ pcArrow p R) ≫
        (pres truthRepresentation (modelNumerals.{0, v} p)).locus.arrow := by
    simp only [Category.assoc]
  rw [e₁]
  exact k.trans ((k₂.trans (Ideal.mem_yoneda _ a e)).symm.trans
    (Iff.of_eq (congrArg (Ideal.Mem _ a) (Category.assoc _ _ _))))

/-! ## (43.1) and (43.2) -/

include hδ in
/-- **(43.1), internally and uniformly in a parameter.** A `Σ`-predicate on indices and
parameters that is saturated along `q` holds at `(c, γ)` exactly when, locally, a finite graph `g`
of the ideal `q(c)` has `K(j(g), γ)`: its finite trace is `S(g) ⇔ K(j(g), γ)`. -/
theorem factors_iff_graphCode {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hs : Saturated (programCover.{v} R) K) {T : RealizabilityObject.{0, v} p}
    (c : T ⟶ (modelNumerals.{0, v} p).N) (γ : T ⟶ Γ) :
    K.Factors (lift c γ) ↔ Locally T (fun S e => ∃ g : S ⟶ Gr.{v} p,
      (pres truthRepresentation (modelNumerals.{0, v} p)).Mem g
        ((e ≫ c ≫ programCover.{v} R) ≫ pcArrow p R) ∧
      K.Factors (lift (g ≫ graphCode R hδt hE hEt) (e ≫ γ))) := by
  have := isRegularEpi_programCover R
  rw [R.numerical.modelPrinciples.factors_iff_finite_index (programCover.{v} R) hK hs c γ]
  constructor
  · refine fun h => h.map fun S e ⟨g, c', hg, hc, hK'⟩ => ⟨g, hg, ?_⟩
    refine hs c' (g ≫ graphCode R hδt hE hEt) (e ≫ γ) ?_ hK'
    rw [hc, Category.assoc, graphCode_principal R hδ hδt hE hEt]
  · refine fun h => h.map fun S e ⟨g, hg, hK'⟩ => ⟨g, g ≫ graphCode R hδt hE hEt, hg, ?_, hK'⟩
    rw [Category.assoc, graphCode_principal R hδ hδt hE hEt]

end Principal

variable (R : RegisterRealization p o)

/-- **(43.2)**: restriction to effective points is an isomorphism `O_F ≅ Σ^PC`. -/
def observationIso_programCover :
    ((observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance).obs : RealizabilityObject.{0, v} p) ≅
      (ihom (PC.{v} R)).obj (sigmaTruth.{0, v} p : RealizabilityObject.{0, v} p) :=
  R.numerical.modelPrinciples.computationObsIso

/-- **Saturated `Σ`-predicates on indices are the observations of `F`**, naturally in the
parameter `Γ` (Proposition 39.3 with (43.2)). -/
def indexObservationEquiv_programCover (Γ : RealizabilityObject.{0, v} p) :
    {u : (modelNumerals.{0, v} p).N ⊗ Γ ⟶ (sigmaTruth.{0, v} p : RealizabilityObject.{0, v} p) //
        Respects (programCover.{v} R) u} ≃
      (Γ ⟶ ((observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance).obs : RealizabilityObject.{0, v} p)) :=
  have := isRegularEpi_programCover R
  R.numerical.modelPrinciples.indexObservationEquiv (programCover.{v} R) Γ

/-! ## Inclusion of enumerated graphs -/

variable (p) in
/-- `ν(l) ⊆ ν(l')`. -/
def enumIncl : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  pull (lift (fst _ _ ≫ graphEnum.{v} p) (snd _ _ ≫ graphEnum.{v} p))
    (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).matrix

theorem isDecidable_enumIncl : Truth.IsDecidable truthRepresentation (enumIncl.{v} p) :=
  (FiniteGraph.isDecidable_matrix _).pull _

theorem factors_enumIncl {T : RealizabilityObject.{0, v} p}
    (a b : T ⟶ (modelNumerals.{0, v} p).N) :
    (enumIncl.{v} p).Factors (lift a b) ↔
      (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates
        (a ≫ graphEnum.{v} p) (b ≫ graphEnum.{v} p) := by
  rw [enumIncl, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

variable (p) in
/-- `I(l, l') ⇔ ν(l) ⊆ ν(l')`, on tracked families of list codes. -/
def InclDecision (I : ℕ × ℕ → Bool) : Prop :=
  ∀ ⦃W : Assembly.{0, v} p⦄ (α β : W ⟶ numerals.{0, v} p),
    (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates
        (numQ α ≫ graphEnum.{v} p) (numQ β ≫ graphEnum.{v} p) ↔
      ∀ w, I ((α w).down, (β w).down) = true

variable (p) in
/-- **Inclusion of enumerated finite graphs is decided by a total recursive function.** -/
theorem exists_inclDecision : ∃ I : ℕ × ℕ → Bool, Tracked p I ∧ InclDecision.{v} p I := by
  obtain ⟨d, hd⟩ := exists_decision (X := Assembly.product (numerals.{0, v} p) (numerals p))
    ((isDecidable_enumIncl.{v} (p := p)).pull (pairOut.{v} p))
  refine ⟨fun z => (d (ULift.up z.1, ULift.up z.2)).down, ?_, fun W α β => ?_⟩
  · obtain ⟨t, ht, k⟩ := d.tracked
    refine ⟨t, ht, fun z => ?_⟩
    obtain ⟨b, hb, hbz⟩ := k (Programs.name p z) (ULift.up z.1, ULift.up z.2) ⟨_, _, rfl, rfl, rfl⟩
    rw [show b = _ from hbz] at hb
    exact Part.eq_some_iff.mpr hb
  · rw [← factors_enumIncl, ← quotientMap_pairOut, ← holds_pull, hd]
    rfl

/-! ## Reading the ideal `q(e)` on numerals -/

/-- `g ∈ q(c) ⇔ ∀x ∈ g. U(x, c)`: a finite graph is a member of the ideal of a program exactly
when the program computes each of its pairs. -/
theorem mem_programCover_iff_forallMem {T : RealizabilityObject.{0, v} p} (g : T ⟶ Gr.{v} p)
    (c : T ⟶ (modelNumerals.{0, v} p).N) :
    (pres truthRepresentation (modelNumerals.{0, v} p)).Mem g (c ≫ programCover.{v} R ≫
        pcArrow p R) ↔
      (forallMem truthRepresentation (universalFamily R)).Factors
        (lift (g ≫ FiniteGraph.code truthRepresentation _) c) := by
  rw [mem_iff_le_graph, holds_forallMem]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun x => ?_
  have k := mem_graph_programCover R (e ≫ c) (x ≫ fst _ _) (x ≫ snd _ _)
  rw [lift_comp_fst_snd] at k
  simp only [Category.assoc] at k ⊢
  rw [k]

variable {δ : (ℕ × ℕ) × ℕ → Bool} (hδ : GraphDecision.{v} p δ)

/-- A constant family of numerals. -/
abbrev cstN (W : Assembly.{0, v} p) (j : ℕ) : W ⟶ numerals.{0, v} p :=
  Assembly.const W (Y := numerals.{0, v} p) (ULift.up j) ⟨_, numeral_mem p j, rfl⟩

include hδ in
/-- `ν(l) ⊆ φ_e` for families: membership of the code family in the ideal family. -/
theorem mem_programCover_numQ_iff {W : Assembly.{0, v} p} (l c : W ⟶ numerals.{0, v} p) :
    (pres truthRepresentation (modelNumerals.{0, v} p)).Mem (numQ l ≫ graphEnum.{v} p)
        (numQ c ≫ programCover.{v} R ≫ pcArrow p R) ↔
      ∀ w n m, δ ((n, m), (l w).down) = true → Registers.Eval o (c w).down n m := by
  rw [mem_programCover_iff_forallMem, Category.assoc]
  exact factors_forallMem_universal_iff R hδ c l

include hδ in
/-- Inclusion of enumerated graphs, pointwise. -/
theorem relates_enum_iff {W : Assembly.{0, v} p} (α β : W ⟶ numerals.{0, v} p) :
    (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates
        (numQ α ≫ graphEnum.{v} p) (numQ β ≫ graphEnum.{v} p) ↔
      ∀ w n m, δ ((n, m), (α w).down) = true → δ ((n, m), (β w).down) = true := by
  have key : (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates
        (numQ α ≫ graphEnum.{v} p) (numQ β ≫ graphEnum.{v} p) ↔
      (forallMem truthRepresentation (enumMem.{v} p)).Factors
        (lift (numQ α ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) (numQ β)) := by
    rw [FiniteGraph.relates_iff, holds_forallMem]
    refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun x => ?_
    rw [factors_enumMem]
    simp only [Category.assoc]
  rw [key]
  exact factors_forallMem_enum_iff hδ (enumMem.{v} p) α (numQ β)
    (fun w n m => δ ((n, m), (β w).down) = true) fun V g a b => by
      rw [← numQ_comp, factors_enumMem]
      exact hδ a b (g ≫ β)

/-! ## Codes from the ideal `q(e)` -/

/-- A cover of the terminal object by a partitioned assembly is inhabited. -/
theorem nonempty_of_globalCover {V : Assembly.{0, v} p} (d : Assembly.quotientObject V ⟶
    globalOne.{0, v} p) [IsRegularEpi d] : Nonempty V :=
  nonempty_of_cover (W := Assembly.partitionedUnit p) d PUnit.unit

/-- **Reading a local finite graph over the point on codes**: over an inhabited partitioned cover,
a finite graph is the enumeration of a tracked family of list codes. -/
theorem exists_codeCover {S : RealizabilityObject.{0, v} p} (d : S ⟶ globalOne.{0, v} p)
    [IsRegularEpi d] (z : S ⟶ Gr.{v} p) :
    ∃ (V : Assembly.{0, v} p) (π : Assembly.quotientObject V ⟶ S) (ζ : V ⟶ numerals.{0, v} p)
      (g : V ⟶ Assembly.partitionedUnit p), numQ ζ ≫ graphEnum.{v} p = π ≫ z ∧
        Assembly.quotientMap g = π ≫ d ∧ Nonempty V := by
  have top := IsPullback.of_hasPullback (graphEnum.{v} p) z
  have : IsRegularEpi (pullback.snd (graphEnum.{v} p) z) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback top
      (show IsRegularEpi (graphEnum.{v} p) from inferInstance)
  obtain ⟨V, _, c, _⟩ := exists_partitioned_cover (pullback (graphEnum.{v} p) z)
  obtain ⟨ζ, hζ⟩ := exists_numerals_lift (c ≫ pullback.fst (graphEnum.{v} p) z)
  obtain ⟨g, hg⟩ := Assembly.embedding_full ((c ≫ pullback.snd (graphEnum.{v} p) z) ≫ d)
  have : IsRegularEpi ((c ≫ pullback.snd (graphEnum.{v} p) z) ≫ d) := isRegularEpi_comp _ _
  refine ⟨V, c ≫ pullback.snd (graphEnum.{v} p) z, ζ, g, ?_, hg, ?_⟩
  · rw [hζ, Category.assoc, pullback.condition, Category.assoc]
  · rw [← hg] at this
    exact nonempty_of_globalCover (Assembly.quotientMap g)

theorem numQ_cstN_comp {V : Assembly.{0, v} p} {S : RealizabilityObject.{0, v} p}
    (g : V ⟶ Assembly.partitionedUnit p) (π : Assembly.quotientObject V ⟶ S)
    (d : S ⟶ globalOne.{0, v} p) (hg : Assembly.quotientMap g = π ≫ d) (j : ℕ) :
    numQ (g ≫ cstN (Assembly.partitionedUnit p) j) =
      π ≫ d ≫ numQ (cstN (Assembly.partitionedUnit p) j) := by
  rw [numQ_comp, hg, Category.assoc]

include R hδ in
/-- **Directedness of `q(e)` on codes**: two codes of finite subgraphs of `φ_e` have a common
extension by the code of a finite subgraph of `φ_e`. -/
theorem exists_upperCode {e l₁ l₂ : ℕ}
    (h₁ : ∀ n m, δ ((n, m), l₁) = true → Registers.Eval o e n m)
    (h₂ : ∀ n m, δ ((n, m), l₂) = true → Registers.Eval o e n m) :
    ∃ l₃, (∀ n m, δ ((n, m), l₃) = true → Registers.Eval o e n m) ∧
      (∀ n m, δ ((n, m), l₁) = true → δ ((n, m), l₃) = true) ∧
      (∀ n m, δ ((n, m), l₂) = true → δ ((n, m), l₃) = true) := by
  let U := Assembly.partitionedUnit p
  have m₁ := (mem_programCover_numQ_iff R hδ (cstN U l₁) (cstN U e)).mpr fun _ => h₁
  have m₂ := (mem_programCover_numQ_iff R hδ (cstN U l₂) (cstN U e)).mpr fun _ => h₂
  obtain ⟨S, d, _, z, hz, hz₁, hz₂⟩ := Ideal.directed _ m₁ m₂
  obtain ⟨V, π, ζ, g, hπ, hg, ⟨v₀⟩⟩ := exists_codeCover d z
  have k := Ideal.mem_reindex _ hz π
  have k₁ := OmegaCat.reindex _ π hz₁
  have k₂ := OmegaCat.reindex _ π hz₂
  rw [← hπ] at k k₁ k₂
  have k' : (pres truthRepresentation (modelNumerals.{0, v} p)).Mem (numQ ζ ≫ graphEnum.{v} p)
      (numQ (g ≫ cstN U e) ≫ programCover.{v} R ≫ pcArrow p R) := by
    rw [numQ_cstN_comp g π d hg]
    change Ideal.Mem _ _ _
    simpa only [Category.assoc] using k
  have k₁' : (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates
      (numQ (g ≫ cstN U l₁) ≫ graphEnum.{v} p) (numQ ζ ≫ graphEnum.{v} p) := by
    rw [numQ_cstN_comp g π d hg]
    simpa only [Category.assoc] using k₁
  have k₂' : (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates
      (numQ (g ≫ cstN U l₂) ≫ graphEnum.{v} p) (numQ ζ ≫ graphEnum.{v} p) := by
    rw [numQ_cstN_comp g π d hg]
    simpa only [Category.assoc] using k₂
  rw [mem_programCover_numQ_iff R hδ] at k'
  rw [relates_enum_iff hδ] at k₁' k₂'
  exact ⟨(ζ v₀).down, k' v₀, k₁' v₀, k₂' v₀⟩

include R hδ in
/-- **The graph is the union of the ideal, on codes**: a pair computed by `e` lies in the code of
a finite subgraph of `φ_e`. -/
theorem exists_code_of_eval {e n m : ℕ} (h : Registers.Eval o e n m) :
    ∃ l, (∀ n' m', δ ((n', m'), l) = true → Registers.Eval o e n' m') ∧
      δ ((n, m), l) = true := by
  let U := Assembly.partitionedUnit p
  have hm : Mem truthRepresentation (lift (numQ (cstN U n)) (numQ (cstN U m)))
      ((numQ (cstN U e) ≫ programCover.{v} R ≫ pcArrow p R) ≫ graph truthRepresentation _) := by
    rw [mem_graph_programCover_numQ]
    exact fun _ => h
  rw [mem_graph] at hm
  obtain ⟨S, d, _, z, hz, hzp⟩ := hm
  obtain ⟨V, π, ζ, g, hπ, hg, ⟨v₀⟩⟩ := exists_codeCover d z
  have k := ApproximationPresentation.Mem.reindex hz π
  have kp := FinitePower.Mem.reindex hzp π
  rw [← hπ] at k
  rw [← Category.assoc π z, ← hπ] at kp
  have k' : (pres truthRepresentation (modelNumerals.{0, v} p)).Mem (numQ ζ ≫ graphEnum.{v} p)
      (numQ (g ≫ cstN U e) ≫ programCover.{v} R ≫ pcArrow p R) := by
    rw [numQ_cstN_comp g π d hg]
    simpa only [Category.assoc] using k
  have kp' : Mem truthRepresentation (lift (numQ (g ≫ cstN U n)) (numQ (g ≫ cstN U m)))
      (numQ ζ ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) := by
    rw [numQ_cstN_comp g π d hg, numQ_cstN_comp g π d hg]
    simpa only [comp_lift, Category.assoc] using kp
  rw [mem_programCover_numQ_iff R hδ] at k'
  rw [hδ] at kp'
  exact ⟨(ζ v₀).down, k' v₀, kp' v₀⟩

include R hδ in
/-- **The empty graph has a code**: a member of the inhabited ideal of the empty function. -/
theorem exists_emptyCode : ∃ l₀, ∀ n m, δ ((n, m), l₀) = false := by
  let U := Assembly.partitionedUnit p
  obtain ⟨S, d, _, z, hz⟩ := Ideal.inhabited _ ((numQ (cstN U (emptyIndex o)) ≫
    programCover.{v} R ≫ pcArrow p R) ≫
      (pres truthRepresentation (modelNumerals.{0, v} p)).locus.arrow)
  obtain ⟨V, π, ζ, g, hπ, hg, ⟨v₀⟩⟩ := exists_codeCover d z
  have k := Ideal.mem_reindex _ hz π
  rw [← hπ] at k
  have k' : (pres truthRepresentation (modelNumerals.{0, v} p)).Mem (numQ ζ ≫ graphEnum.{v} p)
      (numQ (g ≫ cstN U (emptyIndex o)) ≫ programCover.{v} R ≫ pcArrow p R) := by
    rw [numQ_cstN_comp g π d hg]
    change Ideal.Mem _ _ _
    simpa only [Category.assoc] using k
  rw [mem_programCover_numQ_iff R hδ] at k'
  refine ⟨(ζ v₀).down, fun n m => ?_⟩
  by_contra h
  exact not_eval_emptyIndex _ _ (k' v₀ n m (Bool.not_eq_false _ ▸ h))

end EffectiveDomainTheory.Relative
