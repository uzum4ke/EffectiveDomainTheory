import EffectiveDomainTheory.Programs.NumericalCover
import EffectiveDomainTheory.PartialFunctions.FiniteEnumerations
import EffectiveDomainTheory.Realizers.ProjectiveExtraction
import EffectiveDomainTheory.PartialFunctions.Recursion.RecursionWitnesses

/-!
# The numerical cover is a regular epimorphism (Proposition 41.1, §41.1)

Proposition 41.1: "The map `q` is a regular epimorphism." The proof in the manuscript: Cover `PC`
by a partitioned assembly `P`. Its point-membership predicate on `P × G` is `Σ`-classified. Lift it
through the stream cover on this projective source, obtaining a total computable stream evaluator
on names. Given a parameter name `a` and input `n`, search the enumerated finite graphs and their
hit stages until a graph containing a pair `(n, m)` is found, then return `m`. The ideal properties
ensure functionality; the resulting function has exactly the graph represented by the parameter
point. This search is compiled uniformly from `a`, giving a tracked map `P → N` whose composite with
`q` is the cover `P ↠ PC`.

§41.1 spells out the witnesses with a computable enumeration `ν : N ↠ G`: the program produced from
a point name `a` checks pairs `(l, k)` and returns `m` when `θ(a, ν(l), k) = 1` and
`(n, m) ∈ ν(l)`. This file makes each step:

* Generic tools on partitioned assemblies:
  * `streamClassifier_eq_of_hit`: a `Σ`-classified predicate is classified by a stream exactly when
    the hits are its points.
  * `exists_decision`: a decidable predicate is decided by a tracked bit function.
  * `IsNumerical.exists_search`: first-hit search with output, with its exact domain (the
    `IsNumerical.halt` guard makes the absence of a hit diverge).
* `graphEnum = ν : N ↠ G` (the list enumeration of §30), and `exists_graphDecision`: the
  recursive test `(n, m) ∈ ν(l)`.
* `exists_memberStream`: **the stream evaluator on names**, `θ(v, l)` with hits exactly
  `ν(l) ∈ c(v)`.
* `found_iff_mem_graph`: the search finds `(n, m)` exactly when `(n, m) ∈ R_{c(v)}`, and
  `found_functional`: **the ideal properties give functionality**.
* `exists_programFamily`: **the search compiled uniformly from the name**, a tracked map
  `f : P → N` with `q ∘ f = c`.
* `isRegularEpi_programCover`: **Proposition 41.1**, `q : N ↠ PC`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open Programs
open PartialCombinatoryAlgebra (Term)
open Oracle (fstN sndN)
open ObservedDcpo (pts)
open FunctionObject FinitePower

/-! ## Streams, decisions and searches on partitioned assemblies -/

section Generic

variable {A : Type u} {p : RelativePCA A}

/-- **A `Σ`-classified predicate on a partitioned assembly is classified by a stream exactly when
the hits of the stream are its points.** Points are tested on the one-point restrictions. -/
theorem streamClassifier_eq_of_hit {X : Assembly.{u, max u v} p} [Assembly.IsPartitioned X]
    {S : Subobject (Assembly.quotientObject X)} (hS : Semidecidable p S)
    (η : X ⟶ streams.{u, v} p)
    (h : ∀ x, x ∈ Hit η ↔ S.Factors (Assembly.quotientMap (Assembly.inclusion X (· = x)))) :
    streamClassifier η = S := by
  obtain ⟨μ, hμ⟩ := exists_stream_of_semidecidable S hS
  rw [← hμ, streamClassifier_eq_iff]
  ext x
  rw [h x, ← hμ, factors_streamClassifier_iff]
  constructor
  · intro k
    exact k ⟨x, rfl⟩
  · rintro hx ⟨_, rfl⟩
    exact hx

/-- The constant bit as a map out of an assembly. -/
theorem toUnit_bitAt (W : Assembly.{u, max u v} p) (b : Bool) :
    toUnit (Assembly.quotientObject W) ≫ bitAt p b =
      Assembly.quotientMap (Assembly.constPoint W (bitAssemblyPoint p b)) := by
  have e : toUnit (Assembly.quotientObject W) ≫ globalOneIsTerminal.from (𝟙_ _) =
      Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W) :=
    globalOneIsTerminal.hom_ext _ _
  rw [bitAt, ← Category.assoc, e, bitPoint, assemblyPoint, ← quotientMap_comp]
  exact congrArg Assembly.quotientMap (Assembly.Hom.ext fun _ => rfl)

/-- **A decidable predicate on an assembly is decided by a tracked bit function**: its
characteristic map into `2 = 1 + 1` comes from a map of assemblies. -/
theorem exists_decision {X : Assembly.{u, max u v} p} {D : Subobject (Assembly.quotientObject X)}
    (hD : Truth.IsDecidable truthRepresentation.{u, v} D) :
    ∃ δ : X ⟶ bits.{u, v} p, ∀ {W : Assembly.{u, max u v} p} (x : W ⟶ X),
      D.Factors (Assembly.quotientMap x) ↔ ∀ w, (δ (x w)).down = true := by
  let χ := Truth.cond hD (toUnit _ ≫ bitAt p true) (toUnit _ ≫ bitAt p false)
  obtain ⟨δ, hδ⟩ := Assembly.embedding_full χ
  have key : ∀ {T : RealizabilityObject.{u, max u v} p} (y : T ⟶ Assembly.quotientObject X),
      D.Factors y ↔ y ≫ χ = toUnit T ≫ bitAt p true := by
    intro T y
    constructor
    · intro h
      rw [Truth.cond_pos hD _ _ h, comp_toUnit_assoc]
    · intro h
      refine hD.by_cases y (R := D) (w := y) (fun S e he => he) (fun S e he => ?_)
      have k := Truth.cond_neg hD (toUnit _ ≫ bitAt p true) (toUnit _ ≫ bitAt p false) he
      rw [Category.assoc, h, comp_toUnit_assoc, comp_toUnit_assoc] at k
      have k' : (toUnit S ≫ globalOneIsTerminal.from _) ≫ bitPoint p true =
          (toUnit S ≫ globalOneIsTerminal.from _) ≫ bitPoint p false := by
        simpa only [bitAt, Category.assoc] using k
      exact (degenerate_of_bitPoint_eq k').factors _ _
  refine ⟨δ, fun x => ?_⟩
  rw [key, ← hδ, ← quotientMap_comp, toUnit_bitAt]
  constructor
  · intro h w
    exact congrArg (fun f : _ ⟶ bits.{u, v} p => (f w).down) (Assembly.embedding.map_injective h)
  · intro h
    exact congrArg Assembly.quotientMap (Assembly.Hom.ext fun w => ULift.ext (h w))

/-- A map out of a degenerate-free regular epimorphic image: a regular epimorphism onto the
quotient of an inhabited assembly has an inhabited partitioned cover. -/
theorem nonempty_of_cover {W W' : Assembly.{u, max u v} p} (E : Assembly.quotientObject W' ⟶
    Assembly.quotientObject W) [IsRegularEpi E] (w : W) : Nonempty W' := by
  by_contra h
  have : IsEmpty W' := not_nonempty_iff.mp h
  have hd : Truth.Degenerate truthRepresentation.{u, v} (Assembly.quotientObject W) :=
    Truth.Degenerate.of_locally ⟨_, E, inferInstance, degenerate_quotientObject_iff.mpr this⟩
  exact (degenerate_quotientObject_iff.mp hd).elim w

/-- A tracked family of total binary streams on a named carrier is a map into the streams. -/
theorem exists_streams_of_tracked {Y : Assembly.{u, max u v} p} {Z : Type w} [Named p Z]
    (e : Y → Z) (he : ∀ a y, Y.realizes a y → a = Programs.name p (e y)) {s : Z × ℕ → Bool}
    (hs : Tracked p s) : ∃ θ : Y ⟶ streams.{u, v} p, ∀ y k, streamBits p (θ y) k = s (e y, k) := by
  obtain ⟨t, ht, k⟩ := hs
  have hn : ∀ z : Z, StreamName p (p.curryPairAt t (Programs.name p z)) (fun j => s (z, j)) :=
    fun z j => by
      rw [p.app_curryPairAt]
      exact k (z, j)
  refine ⟨{ toFun := fun y => mkStream (fun j => s (e y, j)) ⟨_, hn (e y)⟩
            tracked := ⟨p.curryPair t, RelativePCA.curryPair_mem ht, ?_⟩ }, fun _ _ => rfl⟩
  intro a y ha
  rw [he a y ha]
  exact ⟨_, by rw [p.app_curryPair]; exact Part.mem_some _,
    (streams_realizes_iff _ _).mpr (hn (e y))⟩

/-- On a partitioned assembly the stream family of a map into the streams is tracked jointly in
the name, the parameter and the stage. -/
theorem tracked_streamBits {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (θ : Assembly.product V (numerals.{u, v} p) ⟶ streams.{u, v} p) :
    letI := Programs.namedOf V
    Tracked p (fun z : (V.Carrier × ℕ) × ℕ => streamBits p (θ (z.1.1, ULift.up z.1.2)) z.2) := by
  let _inst : Named p V.Carrier := Programs.namedOf V
  obtain ⟨t, ht, k⟩ := stream_family_name θ
  refine (Realized.app (Realized.call (f := fun _ => (t : Raw p)) (Realized.const ht)
    (Tracked.fst (X := V.Carrier × ℕ) (Y := ℕ))) Tracked.snd).congr fun z => ?_
  obtain ⟨c, hc, hcs⟩ := k (Programs.name p z.1) (z.1.1, ULift.up z.1.2)
    ⟨_, _, rfl, Assembly.realizer_spec V z.1.1, rfl⟩
  have hc' : p.app t (Programs.name p z.1) = Part.some c := Part.eq_some_iff.mpr hc
  simp only [hc', Part.bind_some, name_nat]
  exact hcs z.2

end Generic

/-! ## First-hit search with output -/

namespace IsNumerical

variable {p : RelativePCA ℕ}

/-- `x ↦ K (t_out ⟨x, S(d_x)⟩) (h d_x)` with `d_x = c x` a name of the stream of `x`. -/
private def searchOutTerm (c h t : ℕ) : Term ℕ (Fin 1) :=
  .app (.app (.atom p.k)
      (.app (.atom t) (Term.pair p.toPartialCombinatoryAlgebra (.var 0)
        (.app (.atom (searchCode p)) (.app (.atom c) (.var 0))))))
    (.app (.atom h) (.app (.atom c) (.var 0)))

/-- **First-hit search with output, with its exact domain**: one program returns the output at the
first hit of a tracked family of streams, and diverges when there is no hit. -/
theorem exists_search (hp : IsNumerical p) {X : Type w} [Named p X] {b : X × ℕ → Bool}
    {g : X × ℕ → ℕ} (hb : Tracked p b) (hg : Tracked p g) :
    ∃ r ∈ p.permitted, ∀ x c, c ∈ p.app r (Programs.name p x) ↔
      ∃ h : ∃ j, b (x, j) = true, c = numeral p (g (x, Nat.find h)) := by
  obtain ⟨tb, htb, kb⟩ := hb
  obtain ⟨tout, hto, ko⟩ := hg
  obtain ⟨h, hh, hhalt⟩ := hp.halt
  have hd : ∀ x, StreamName p (p.curryPairAt tb (Programs.name p x)) (fun j => b (x, j)) :=
    fun x j => by
      rw [p.app_curryPairAt]
      exact kb (x, j)
  refine ⟨p.abstract (0 : Fin 1) (fun _ => p.k) (searchOutTerm (p := p) (p.curryPair tb) h tout),
    RelativePCA.abstract_mem _ (fun _ => p.k_mem) ⟨⟨p.k_mem, hto,
      ⟨RelativePCA.curryPair_mem RelativePCA.identity_mem, trivial⟩, searchCode_mem p,
        RelativePCA.curryPair_mem htb, trivial⟩, hh, RelativePCA.curryPair_mem htb, trivial⟩,
    fun x c => ?_⟩
  simp only [searchOutTerm, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    PartialCombinatoryAlgebra.evaluate_pair, Part.bind_some, Function.update_self,
    p.app_curryPair]
  by_cases hx : ∃ j, b (x, j) = true
  · obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp ((hhalt _ _ (hd x)).mpr hx)
    have ho' : p.app tout (p.pair (Programs.name p x) (numeral p (Nat.find hx))) =
        Part.some (numeral p (g (x, Nat.find hx))) := ko (x, Nat.find hx)
    rw [search_spec p (hd x) hx, Part.eq_some_iff.mpr hu]
    simp only [Part.map_some, Part.bind_some, ho', p.app_kApply, p.kApply_spec]
    constructor
    · intro hc
      exact ⟨hx, Part.mem_some_iff.mp hc⟩
    · rintro ⟨_, rfl⟩
      exact Part.mem_some _
  · have hn : ¬ (p.app h (p.curryPairAt tb (Programs.name p x))).Dom := fun k =>
      hx ((hhalt _ _ (hd x)).mp k)
    constructor
    · intro hc
      obtain ⟨f, -, hf⟩ := Part.mem_bind_iff.mp hc
      obtain ⟨u, hu, -⟩ := Part.mem_bind_iff.mp hf
      exact absurd (Part.dom_iff_mem.mpr ⟨u, hu⟩) hn
    · rintro ⟨hx', -⟩
      exact absurd hx' hx

end IsNumerical


/-! ## The enumeration of the finite graphs and its membership test -/

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

variable (p) in
/-- **The enumeration `ν : N ↠ G`** of the finite partial graphs by lists (§30). -/
def graphEnum : (modelNumerals.{0, v} p).N ⟶
    (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).carrier :=
  FiniteGraph.enumerate truthRepresentation _

instance : IsRegularEpi (graphEnum.{v} p) := FiniteGraph.isRegularEpi_enumerate _

variable (p) in
/-- `{((n, m), l) | (n, m) ∈ ν(l)}`. -/
def enumMem : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    (modelNumerals.{0, v} p).N) :=
  pull (lift (fst _ _) (snd _ _ ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _))
    (Family.universal truthRepresentation _)

theorem factors_enumMem {T : RealizabilityObject.{0, v} p}
    (x : T ⟶ (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)
    (l : T ⟶ (modelNumerals.{0, v} p).N) :
    (enumMem.{v} p).Factors (lift x l) ↔
      Mem truthRepresentation x (l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) := by
  rw [enumMem, holds_pull, comp_lift, lift_fst, lift_snd_assoc]

/-- Membership in a finite graph is decidable. -/
theorem isDecidable_enumMem : Truth.IsDecidable truthRepresentation (enumMem.{v} p) := by
  unfold Truth.IsDecidable enumMem
  rw [Truth.name_pull]
  have := FinitePower.decidable_mem (modelNumerals.{0, v} p) (FiniteGraph.decidable_eqPair _)
    (FiniteGraph.code_finite (modelNumerals.{0, v} p) (snd _ _ ≫ graphEnum.{v} p)) (fst _ _)
  simpa only [Category.assoc] using this

variable (p) in
/-- The components `Q((N × N) × N) → (N × N) × N`. -/
def tripleOut : Assembly.quotientObject (triples.{v} p) ⟶
    ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗ (modelNumerals.{0, v} p).N :=
  lift (lift (numQ (Assembly.fst _ _ ≫ Assembly.fst _ _))
    (numQ (Assembly.fst _ _ ≫ Assembly.snd _ _))) (numQ (Assembly.snd _ _))

theorem quotientMap_tripleOut {W : Assembly.{0, v} p} (α β γ : W ⟶ numerals.{0, v} p) :
    Assembly.quotientMap (Assembly.pairLift (Assembly.pairLift α β) γ) ≫ tripleOut.{v} p =
      lift (lift (numQ α) (numQ β)) (numQ γ) := by
  rw [tripleOut, comp_lift, comp_lift, ← numQ_comp, ← numQ_comp, ← numQ_comp]
  rfl

variable (p) in
/-- `(n, m) ∈ ν(l)` decided on tracked families of numerals. -/
def GraphDecision (δ : (ℕ × ℕ) × ℕ → Bool) : Prop :=
  ∀ ⦃W : Assembly.{0, v} p⦄ (α β γ : W ⟶ numerals.{0, v} p),
    Mem truthRepresentation (lift (numQ α) (numQ β))
        (numQ γ ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) ↔
      ∀ w, δ (((α w).down, (β w).down), (γ w).down) = true

variable (p) in
/-- **The recursive test `(n, m) ∈ ν(l)`** of §41.1: finite graph membership is decided by a
total recursive function of the codes. -/
theorem exists_graphDecision : ∃ δ : (ℕ × ℕ) × ℕ → Bool, Tracked p δ ∧ GraphDecision.{v} p δ := by
  obtain ⟨d, hd⟩ := exists_decision (X := triples.{v} p)
    ((isDecidable_enumMem.{v} (p := p)).pull (tripleOut.{v} p))
  refine ⟨fun z => (d ((ULift.up z.1.1, ULift.up z.1.2), ULift.up z.2)).down, ?_,
    fun W α β γ => ?_⟩
  · obtain ⟨t, ht, k⟩ := d.tracked
    refine ⟨t, ht, fun z => ?_⟩
    obtain ⟨b, hb, hbz⟩ := k (Programs.name p z) ((ULift.up z.1.1, ULift.up z.1.2), ULift.up z.2)
      ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩
    rw [show b = _ from hbz] at hb
    exact Part.eq_some_iff.mpr hb
  · rw [← factors_enumMem, ← quotientMap_tripleOut, ← holds_pull, hd]
    rfl

/-! ## The stream evaluator on names -/

variable (R : RegisterRealization p o)

/-- **Point membership of `PC` is `Σ`-classified**: `PtΣ(F) = F ×_{Ω^G} Σ^G` (Theorem 19.10). -/
theorem semidecidable_memberFamily {Γ : RealizabilityObject.{0, v} p} (c : Γ ⟶ PC.{v} R) :
    Semidecidable p ((pres truthRepresentation (modelNumerals.{0, v} p)).memberFamily
      (c ≫ (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance)).arrow)) := by
  have e : pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance) =
      (pres truthRepresentation (modelNumerals.{0, v} p)).sigmaRounded (sigmaTruth.{0, v} p) :=
    AbstractBasis.points_eq R.numerical.modelPrinciples.dominance
      (isEffective (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance
        R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt)
  change Admissible truthRepresentation (sigmaTruth.{0, v} p) _
  rw [← AbstractBasis.factors_sigmaRounded_iff, ← e]
  exact Subobject.factors_comp_arrow c

variable {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]

/-- `θ(v, l)` has a hit exactly when `ν(l) ∈ c(v)`, on tracked families. -/
def MemberStream (c : Assembly.quotientObject V ⟶ PC.{v} R)
    (θ : Assembly.product V (numerals.{0, v} p) ⟶ streams.{0, v} p) : Prop :=
  ∀ ⦃W : Assembly.{0, v} p⦄ (x : W ⟶ V) (l : W ⟶ numerals.{0, v} p),
    (∀ w, (x w, l w) ∈ Hit θ) ↔
      (pres truthRepresentation (modelNumerals.{0, v} p)).Mem (numQ l ≫ graphEnum.{v} p)
        (Assembly.quotientMap x ≫ c ≫ (pts (observed (sigmaTruth.{0, v} p)
          (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance)).arrow)

/-- **The stream evaluator on names** (Proposition 41.1): the point-membership predicate on
`P × G`, pulled back along `ν`, lifted through the stream cover on the projective source. -/
theorem exists_memberStream (c : Assembly.quotientObject V ⟶ PC.{v} R) :
    ∃ θ : Assembly.product V (numerals.{0, v} p) ⟶ streams.{0, v} p, MemberStream R c θ := by
  let κ : Assembly.quotientObject (Assembly.product V (numerals.{0, v} p)) ⟶
      (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).carrier ⊗
        Assembly.quotientObject V :=
    lift (numQ (Assembly.snd _ _) ≫ graphEnum.{v} p) (Assembly.quotientMap (Assembly.fst _ _))
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable (pull κ _)
    (semidecidable_pullback κ (semidecidable_memberFamily R c))
  refine ⟨θ, fun W x l => ?_⟩
  have hk : Assembly.quotientMap (Assembly.pairLift x l) ≫ κ =
      lift (numQ l ≫ graphEnum.{v} p) (Assembly.quotientMap x) := by
    rw [comp_lift, ← Category.assoc, ← numQ_comp, ← quotientMap_comp]
    rfl
  refine (factors_streamClassifier_iff θ (Assembly.pairLift x l)).symm.trans ?_
  rw [hθ, holds_pull, hk]
  exact AbstractBasis.holds_memberFamily _ _ _ _

/-! ## The search -/

section Search

variable {R} {c : Assembly.quotientObject V ⟶ PC.{v} R}
  {θ : Assembly.product V (numerals.{0, v} p) ⟶ streams.{0, v} p} {δ : (ℕ × ℕ) × ℕ → Bool}

variable (θ δ) in
/-- **What the search of §41.1 finds**: an enumerated graph `ν(l)` with a hit `θ(v, l, k) = 1`
containing `(n, m)`. -/
def Found (x : V) (n m : ℕ) : Prop :=
  ∃ l k, streamBits p (θ (x, ULift.up l)) k = true ∧ δ ((n, m), l) = true

omit [Assembly.IsPartitioned V] in
/-- **The search finds exactly the graph of the point**: on a family constant at `(v, n, m)`,
`(n, m) ∈ R_{c(v)}` holds when the search finds `(n, m)`, and conversely on an inhabited one. -/
theorem found_iff_mem_graph (hθ : MemberStream R c θ) (hδ : GraphDecision.{v} p δ)
    {W : Assembly.{0, v} p} (x : W ⟶ V) (α β : W ⟶ numerals.{0, v} p) (w₀ : W)
    (hx : ∀ w, x w = x w₀) (hα : ∀ w, α w = α w₀) (hβ : ∀ w, β w = β w₀) :
    Found θ δ (x w₀) (α w₀).down (β w₀).down ↔
      Mem truthRepresentation (lift (numQ α) (numQ β))
        ((Assembly.quotientMap x ≫ c ≫ (pts (observed (sigmaTruth.{0, v} p)
          (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance)).arrow) ≫
          graph truthRepresentation _) := by
  constructor
  · rintro ⟨l, k, hk, hd⟩
    let cl := Assembly.const W (Y := numerals.{0, v} p) (ULift.up l) ⟨_, numeral_mem p l, rfl⟩
    refine mem_graph_of_mem (modelNumerals.{0, v} p) (g := numQ cl ≫ graphEnum.{v} p)
      ((hθ x cl).mp fun w => ?_) ?_
    · rw [hx w]
      exact ⟨k, hk⟩
    · rw [Category.assoc]
      exact (hδ α β cl).mpr fun w => by rw [hα w, hβ w]; exact hd
  · intro h
    rw [mem_graph] at h
    obtain ⟨S, e, he, g, hg, hp⟩ := h
    obtain ⟨S', d, hd, l, hl⟩ := (isRegularEpi_iff_locally (graphEnum.{v} p)).mp inferInstance g
    obtain ⟨W', _, q', hq'⟩ := exists_partitioned_cover S'
    obtain ⟨t, ht⟩ := Assembly.embedding_full (q' ≫ d ≫ e)
    obtain ⟨μ, hμ⟩ := exists_numerals_lift (q' ≫ l)
    have : IsRegularEpi (Assembly.quotientMap t) := by rw [ht]; infer_instance
    obtain ⟨w'⟩ := nonempty_of_cover (Assembly.quotientMap t) w₀
    have hg' : q' ≫ d ≫ g = numQ μ ≫ graphEnum.{v} p := by
      rw [hμ, Category.assoc, hl]
    have h1 := AbstractBasis.Mem.reindex hg (q' ≫ d)
    rw [Category.assoc, hg', ← Category.assoc (q' ≫ d), Category.assoc q', ← ht,
      ← Category.assoc, ← quotientMap_comp] at h1
    have E1 : (q' ≫ d) ≫ e ≫ lift (numQ α) (numQ β) = lift (numQ (t ≫ α)) (numQ (t ≫ β)) := by
      rw [← Category.assoc, Category.assoc q', ← ht, comp_lift, numQ_comp, numQ_comp]
    have E2 : (q' ≫ d) ≫ g ≫ FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p) =
        numQ μ ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _ := by
      have := congrArg (· ≫ FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p)) hg'
      simpa only [Category.assoc] using this
    have h2 : Mem truthRepresentation (lift (numQ (t ≫ α)) (numQ (t ≫ β)))
        (numQ μ ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) :=
      E1 ▸ E2 ▸ FinitePower.Mem.reindex hp (q' ≫ d)
    obtain ⟨k, hk⟩ := (hθ (t ≫ x) μ).mpr h1 w'
    have k2 := (hδ (t ≫ α) (t ≫ β) μ).mp h2 w'
    refine ⟨(μ w').down, k, ?_, ?_⟩
    · rw [← hx (t w')]
      exact hk
    · rw [← hα (t w'), ← hβ (t w')]
      exact k2

omit [Assembly.IsPartitioned V] in
/-- **Functionality** (Proposition 41.1: "The ideal properties ensure functionality"): two
discoveries at the same input return the same value. -/
theorem found_functional (hθ : MemberStream R c θ) (hδ : GraphDecision.{v} p δ) {x : V} {n m m' : ℕ}
    (h : Found θ δ x n m) (h' : Found θ δ x n m') : m = m' := by
  let ι := Assembly.inclusion V (· = x)
  let w₀ : Assembly.restrict V (· = x) := ⟨x, rfl⟩
  let cst := fun j : ℕ => Assembly.const (Assembly.restrict V (· = x)) (Y := numerals.{0, v} p)
    (ULift.up j) ⟨_, numeral_mem p j, rfl⟩
  have hι : ∀ w, ι w = ι w₀ := fun w => w.property
  have k := (found_iff_mem_graph hθ hδ ι (cst n) (cst m) w₀ hι (fun _ => rfl) (fun _ => rfl)).mp h
  have k' :=
    (found_iff_mem_graph hθ hδ ι (cst n) (cst m') w₀ hι (fun _ => rfl) (fun _ => rfl)).mp h'
  have hf := graph_functional (modelNumerals.{0, v} p) (Assembly.quotientMap ι ≫ c ≫
    (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
      R.numerical.modelPrinciples.dominance)).arrow)
  rw [← Category.id_comp (_ ≫ FunctionObject.graph _ _)] at k k'
  have e := hf (𝟙 _) _ _ k k' (by simp only [lift_fst])
  rw [lift_snd, lift_snd] at e
  have e' : cst m' = cst m := Assembly.embedding.map_injective e
  exact (congrArg (fun f : _ ⟶ numerals.{0, v} p => (f w₀).down) e').symm

end Search

/-! ## The program compiled from a point name -/

section Program

variable {R} {c : Assembly.quotientObject V ⟶ PC.{v} R}
  {θ : Assembly.product V (numerals.{0, v} p) ⟶ streams.{0, v} p} {δ : (ℕ × ℕ) × ℕ → Bool}

variable (θ δ) in
/-- The search stream at `(v, n)`: the stage `w = ⟨l, ⟨m, k⟩⟩` tests `θ(v, l, k) = 1` and
`(n, m) ∈ ν(l)`. -/
def searchBits (z : (V.Carrier × ℕ) × ℕ) : Bool :=
  streamBits p (θ (z.1.1, ULift.up (fstN z.2))) (sndN (sndN z.2)) &&
    δ ((z.1.2, fstN (sndN z.2)), fstN z.2)

omit [Assembly.IsPartitioned V] in
theorem found_iff_exists_searchBits {x : V} {n m : ℕ} :
    Found θ δ x n m ↔ ∃ w, searchBits θ δ ((x, n), w) = true ∧ fstN (sndN w) = m := by
  constructor
  · rintro ⟨l, k, hk, hd⟩
    refine ⟨Nat.pair l (Nat.pair m k), ?_, by simp only [Oracle.fstN_pair, Oracle.sndN_pair]⟩
    simp only [searchBits, Oracle.fstN_pair, Oracle.sndN_pair, hk, hd, Bool.and_self]
  · rintro ⟨w, hw, rfl⟩
    simp only [searchBits, Bool.and_eq_true] at hw
    exact ⟨fstN w, sndN (sndN w), hw.1, hw.2⟩

theorem tracked_searchBits (hδ : Tracked p δ) :
    letI := Programs.namedOf V
    Tracked p (searchBits θ δ) := by
  let _inst : Named p V.Carrier := Programs.namedOf V
  have h1 := (tracked_streamBits θ).comp
    (f := fun z : (V.Carrier × ℕ) × ℕ => ((z.1.1, fstN z.2), sndN (sndN z.2)))
    (((Tracked.fst.comp Tracked.fst).pair (Tracked.fstN.comp Tracked.snd)).pair
      (Tracked.sndN.comp (Tracked.sndN.comp Tracked.snd)))
  have h2 := hδ.comp (f := fun z : (V.Carrier × ℕ) × ℕ => ((z.1.2, fstN (sndN z.2)), fstN z.2))
    (((Tracked.snd.comp Tracked.fst).pair (Tracked.fstN.comp (Tracked.sndN.comp Tracked.snd))).pair
      (Tracked.fstN.comp Tracked.snd))
  refine (h1.ite h2 (Tracked.const (y := false) (bit_mem p false))).congr fun z => ?_
  simp only [searchBits]
  cases streamBits p (θ (z.1.1, ULift.up (fstN z.2))) (sndN (sndN z.2)) <;> rfl

/-- **The search program of §41.1**, on the name of `v` and the input `n`: the output at the first
discovery, divergence when there is none. -/
theorem exists_searchProgram (hp : IsNumerical p) (hδ : Tracked p δ) :
    ∃ r ∈ p.permitted, ∀ (x : V) (n c' : ℕ),
      c' ∈ p.app r (p.pair (Assembly.realizer V x) (numeral p n)) ↔
        ∃ h : ∃ j, searchBits θ δ ((x, n), j) = true,
          c' = numeral p (fstN (sndN (Nat.find h))) := by
  let _inst : Named p V.Carrier := Programs.namedOf V
  obtain ⟨r, hr, k⟩ := hp.exists_search (X := V.Carrier × ℕ) (tracked_searchBits hδ)
    (g := fun z => fstN (sndN z.2)) (Tracked.fstN.comp (Tracked.sndN.comp Tracked.snd))
  exact ⟨r, hr, fun x n c' => k (x, n) c'⟩

/-- **The search is compiled uniformly from the name** into register syntax: a total tracked
`F` with `φ_{F(a)}(n) = m` exactly when the search on the name `a` of `v` finds `(n, m)`. -/
theorem exists_programTracker (hθ : MemberStream R c θ) (hδt : Tracked p δ)
    (hδ : GraphDecision.{v} p δ) :
    ∃ F : ℕ → ℕ, Tracked p (fun a : Raw p => F a) ∧ ∀ (x : V) (n m : ℕ),
      Registers.Eval o (F (Assembly.realizer V x)) n m ↔ Found θ δ x n m := by
  obtain ⟨r, hr, kr⟩ := exists_searchProgram (V := V) (θ := θ) R.numerical hδt
  obtain ⟨qc, hqc, kq⟩ := R.numerical.quote
  obtain ⟨uc, huc, ku⟩ := R.numerical.unquote
  obtain ⟨w₀, hw⟩ := R.simulate
  let cprog : ℕ → ℕ := fun a => p.compose uc (p.compose (p.curryPairAt r a) qc)
  refine ⟨fun a => Registers.spec o w₀ (cprog a), ?_, fun x n m => ?_⟩
  · have t1 : Tracked (X := Raw p) (Y := Raw p) p (fun a => p.curryPairAt r a) :=
      (Realized.call (f := fun _ : Raw p => (p.curryPair r : Raw p))
        (Tracked.const (Y := Raw p) (y := p.curryPair r) (RelativePCA.curryPair_mem hr))
        (Tracked.id (X := Raw p))).congr fun a => by
          simp [p.app_curryPair]
    have t2 : Tracked (X := Raw p) (Y := Raw p) p (fun a => p.compose (p.curryPairAt r a) qc) :=
      (Realized.call (f := fun _ : Raw p => (p.composeCode : Raw p))
        (Tracked.const (Y := Raw p) (y := p.composeCode) RelativePCA.composeCode_mem)
        (t1.pair (Tracked.const (Y := Raw p) (y := qc) hqc))).congr fun a => by simp
    have t3 : Tracked (X := Raw p) (Y := Raw p) p (fun a => cprog a) :=
      (Realized.call (f := fun _ : Raw p => (p.composeCode : Raw p))
        (Tracked.const (Y := Raw p) (y := p.composeCode) RelativePCA.composeCode_mem)
        ((Tracked.const (Y := Raw p) (y := uc) huc).pair t2)).congr fun a => by simp [cprog]
    have t4 : Tracked (X := Raw p) (Y := ℕ) p (fun a => a) := ⟨qc, hqc, fun a => kq a⟩
    have t5 : Tracked p (fun c' : ℕ => Registers.spec o w₀ c') :=
      ((R.tracked_primrec (Registers.primrec_spec o (Z := o.oracle))).comp
        (Tracked.natPair.comp ((Tracked.const (numeral_mem p w₀)).pair Tracked.id))).congr
        fun c' => by simp only [Oracle.fstN_pair, Oracle.sndN_pair]
    exact t5.comp (t4.comp t3)
  · rw [Registers.eval_spec, hw]
    have hc : p.app (cprog (Assembly.realizer V x)) n =
        (p.app r (p.pair (Assembly.realizer V x) (numeral p n))).bind (p.app uc) := by
      simp only [cprog, p.app_compose, kq, Part.bind_some, p.app_curryPairAt]
    rw [hc, Part.mem_bind_iff]
    constructor
    · rintro ⟨c', hc', hm⟩
      obtain ⟨h, rfl⟩ := (kr x n c').mp hc'
      rw [ku, Part.mem_some_iff] at hm
      subst hm
      exact found_iff_exists_searchBits.mpr ⟨_, Nat.find_spec h, rfl⟩
    · intro hf
      obtain ⟨j, hj, -⟩ := found_iff_exists_searchBits.mp hf
      have h : ∃ j, searchBits θ δ ((x, n), j) = true := ⟨j, hj⟩
      refine ⟨_, (kr x n _).mpr ⟨h, rfl⟩, ?_⟩
      rw [ku, Part.mem_some_iff]
      exact found_functional hθ hδ hf
        (found_iff_exists_searchBits.mpr ⟨_, Nat.find_spec h, rfl⟩)

/-- **The tracked map `P → N` of Proposition 41.1**: the program index of the search compiled from
the name of each point. -/
theorem exists_programHom (hθ : MemberStream R c θ) (hδt : Tracked p δ)
    (hδ : GraphDecision.{v} p δ) :
    ∃ f : V ⟶ numerals.{0, v} p, ∀ (x : V) (n m : ℕ),
      Registers.Eval o (f x).down n m ↔ Found θ δ x n m := by
  obtain ⟨F, ⟨tF, htF, kF⟩, hF⟩ := exists_programTracker hθ hδt hδ
  refine ⟨{ toFun := fun x => ULift.up (F (Assembly.realizer V x))
            tracked := ⟨tF, htF, fun a x ha => ⟨numeral p (F a), Part.eq_some_iff.mp (kF a), ?_⟩⟩ },
    fun x n m => hF x n m⟩
  change numeral p (F a) = numeral p (F (Assembly.realizer V x))
  rw [← Assembly.realizer_eq ha]

/-! ## The graph of the search -/

variable (θ δ) in
/-- The graph search, stage by stage: `θ(v, l, k) = 1` and `(n, m) ∈ ν(l)` at `((v, (n, m)), l)`. -/
theorem exists_graphStream (hδ : Tracked p δ) :
    ∃ ζ : Assembly.product (Assembly.product V (Assembly.product (numerals.{0, v} p)
        (numerals.{0, v} p))) (numerals.{0, v} p) ⟶ streams.{0, v} p,
      ∀ x k, streamBits p (ζ x) k = true ↔ streamBits p (θ (x.1.1, x.2)) k = true ∧
        δ ((x.1.2.1.down, x.1.2.2.down), x.2.down) = true := by
  let _inst : Named p V.Carrier := Programs.namedOf V
  have h1 := (tracked_streamBits θ).comp
    (f := fun z : ((V.Carrier × (ℕ × ℕ)) × ℕ) × ℕ => ((z.1.1.1, z.1.2), z.2))
    (((Tracked.fst.comp (Tracked.fst.comp Tracked.fst)).pair (Tracked.snd.comp Tracked.fst)).pair
      Tracked.snd)
  have h2 := hδ.comp (f := fun z : ((V.Carrier × (ℕ × ℕ)) × ℕ) × ℕ => (z.1.1.2, z.1.2))
    ((Tracked.snd.comp (Tracked.fst.comp Tracked.fst)).pair (Tracked.snd.comp Tracked.fst))
  have he : ∀ a (x : Assembly.product (Assembly.product V (Assembly.product (numerals.{0, v} p)
      (numerals.{0, v} p))) (numerals.{0, v} p)),
      (Assembly.product (Assembly.product V (Assembly.product (numerals.{0, v} p)
        (numerals.{0, v} p))) (numerals.{0, v} p)).realizes a x →
      a = Programs.name p ((x.1.1, (x.1.2.1.down, x.1.2.2.down)), x.2.down) := by
    rintro a x ⟨a₁, a₂, rfl, ⟨a₁₁, a₁₂, rfl, ha, ⟨b₁, b₂, rfl, rfl, rfl⟩⟩, rfl⟩
    rw [Assembly.realizer_eq ha]
    rfl
  obtain ⟨ζ, hζ⟩ := exists_streams_of_tracked _ he
    (h1.ite h2 (Tracked.const (y := false) (bit_mem p false)))
  refine ⟨ζ, fun x k => ?_⟩
  rw [hζ]
  cases streamBits p (θ (x.1.1, x.2)) k <;> simp

omit [Assembly.IsPartitioned V] in
/-- **The discoveries of the dovetailed graph search are the discoveries of the search.** -/
theorem mem_hit_dovetail_found {ζ : Assembly.product (Assembly.product V (Assembly.product
      (numerals.{0, v} p) (numerals.{0, v} p))) (numerals.{0, v} p) ⟶ streams.{0, v} p}
    (hζ : ∀ x k, streamBits p (ζ x) k = true ↔ streamBits p (θ (x.1.1, x.2)) k = true ∧
      δ ((x.1.2.1.down, x.1.2.2.down), x.2.down) = true)
    (x : Assembly.product V (Assembly.product (numerals.{0, v} p) (numerals.{0, v} p))) :
    x ∈ Hit (dovetail ζ) ↔ Found θ δ x.1 x.2.1.down x.2.2.down := by
  rw [mem_hit_dovetail]
  constructor
  · rintro ⟨l, k, hk⟩
    exact ⟨l, k, ((hζ _ k).mp hk).1, ((hζ _ k).mp hk).2⟩
  · rintro ⟨l, k, hk, hd⟩
    exact ⟨l, k, (hζ _ k).mpr ⟨hk, hd⟩⟩

end Program

/-! ## The graph of a family of points -/

/-- The graph of a family of points: `{(v, (n, m)) | (n, m) ∈ R_{c(v)}}`. -/
def pointGraph (c : Assembly.quotientObject V ⟶ PC.{v} R) :
    Subobject (Assembly.quotientObject
      (Assembly.product V (Assembly.product (numerals.{0, v} p) (numerals.{0, v} p)))) :=
  pull (lift (lift (numQ (Assembly.snd _ _ ≫ Assembly.fst _ _))
      (numQ (Assembly.snd _ _ ≫ Assembly.snd _ _)))
      (Assembly.quotientMap (Assembly.fst _ _) ≫ c ≫ (pts (observed (sigmaTruth.{0, v} p)
        (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance)).arrow ≫
        graph truthRepresentation _))
    (Family.universal truthRepresentation _)

omit [Assembly.IsPartitioned V] in
theorem factors_pointGraph (c : Assembly.quotientObject V ⟶ PC.{v} R) {W : Assembly.{0, v} p}
    (x : W ⟶ V) (α β : W ⟶ numerals.{0, v} p) :
    (pointGraph R c).Factors (Assembly.quotientMap (Assembly.pairLift x (Assembly.pairLift α β))) ↔
      Mem truthRepresentation (lift (numQ α) (numQ β))
        ((Assembly.quotientMap x ≫ c ≫ (pts (observed (sigmaTruth.{0, v} p)
          (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance)).arrow) ≫
          graph truthRepresentation _) := by
  have e₁ : Assembly.pairLift x (Assembly.pairLift α β) ≫ Assembly.snd _ _ ≫ Assembly.fst _ _ = α :=
    Assembly.Hom.ext fun _ => rfl
  have e₂ : Assembly.pairLift x (Assembly.pairLift α β) ≫ Assembly.snd _ _ ≫ Assembly.snd _ _ = β :=
    Assembly.Hom.ext fun _ => rfl
  have e₃ : Assembly.pairLift x (Assembly.pairLift α β) ≫ Assembly.fst _ _ = x :=
    Assembly.Hom.ext fun _ => rfl
  rw [pointGraph, holds_pull, comp_lift, comp_lift, ← numQ_comp, ← numQ_comp, e₁, e₂,
    ← Category.assoc, ← quotientMap_comp, e₃]
  simp only [Category.assoc]

omit [Assembly.IsPartitioned V] in
/-- **The graph of a family of points is `Σ`-classified**: it is the graph of semantic evaluation
`U_sem`, a `Σ`-partial map. -/
theorem semidecidable_pointGraph (c : Assembly.quotientObject V ⟶ PC.{v} R) :
    Semidecidable p (pointGraph R c) := by
  let L : ∀ A : RealizabilityObject.{0, v} p,
      PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} p) A :=
    fun A => PartialSingleton.classifier R.numerical.modelPrinciples.dominance A
  have e : pointGraph R c = pull (lift (numQ (Assembly.snd _ _ ≫ Assembly.snd _ _))
      (lift (Assembly.quotientMap (Assembly.fst _ _) ≫ c)
        (numQ (Assembly.snd _ _ ≫ Assembly.fst _ _)) ≫
        usem (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance
          R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt L))
      (Partial.graph L _) := by
    refine eq_of_holds fun T k => ?_
    have h₁ : (pointGraph R c).Factors k ↔ Mem truthRepresentation
        (lift (k ≫ numQ (Assembly.snd _ _ ≫ Assembly.fst _ _))
          (k ≫ numQ (Assembly.snd _ _ ≫ Assembly.snd _ _)))
        ((k ≫ Assembly.quotientMap (Assembly.fst _ _) ≫ c ≫ (pts (observed (sigmaTruth.{0, v} p)
          (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance)).arrow) ≫
          graph truthRepresentation _) := by
      rw [pointGraph, holds_pull, comp_lift, comp_lift]
      simp only [Category.assoc]
    rw [h₁, holds_pull, comp_lift, Partial.factors_graph, comp_lift_assoc, usem_value]
    simp only [Category.assoc]
  rw [e]
  exact semidecidable_pullback _ (admissible_graph_defined (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance L R.numerical.modelPrinciples.bot_mem)

/-! ## Proposition 41.1 -/

section Cover

variable {R} {c : Assembly.quotientObject V ⟶ PC.{v} R}
  {θ : Assembly.product V (numerals.{0, v} p) ⟶ streams.{0, v} p} {δ : (ℕ × ℕ) × ℕ → Bool}

/-- **The search has exactly the graph represented by the parameter point**: the dovetailed graph
search classifies `{(v, (n, m)) | (n, m) ∈ R_{c(v)}}`. -/
theorem streamClassifier_dovetail_graph (hθ : MemberStream R c θ) (hδ : GraphDecision.{v} p δ)
    {ζ : Assembly.product (Assembly.product V (Assembly.product (numerals.{0, v} p)
      (numerals.{0, v} p))) (numerals.{0, v} p) ⟶ streams.{0, v} p}
    (hζ : ∀ x k, streamBits p (ζ x) k = true ↔ streamBits p (θ (x.1.1, x.2)) k = true ∧
      δ ((x.1.2.1.down, x.1.2.2.down), x.2.down) = true) :
    streamClassifier (dovetail ζ) = pointGraph R c := by
  refine streamClassifier_eq_of_hit (semidecidable_pointGraph R c) _ fun x => ?_
  rw [mem_hit_dovetail_found hζ]
  let X := Assembly.product V (Assembly.product (numerals.{0, v} p) (numerals.{0, v} p))
  let ι := Assembly.inclusion X (· = x)
  have e : Assembly.quotientMap ι = Assembly.quotientMap (Assembly.pairLift (ι ≫ Assembly.fst _ _)
      (Assembly.pairLift (ι ≫ Assembly.snd _ _ ≫ Assembly.fst _ _)
        (ι ≫ Assembly.snd _ _ ≫ Assembly.snd _ _))) :=
    congrArg _ (Assembly.Hom.ext fun _ => rfl)
  rw [e, factors_pointGraph]
  exact found_iff_mem_graph hθ hδ (ι ≫ Assembly.fst _ _) (ι ≫ Assembly.snd _ _ ≫ Assembly.fst _ _)
    (ι ≫ Assembly.snd _ _ ≫ Assembly.snd _ _) (⟨x, rfl⟩ : Assembly.restrict X (· = x))
    (fun w => by obtain ⟨_, rfl⟩ := w; rfl) (fun w => by obtain ⟨_, rfl⟩ := w; rfl)
    (fun w => by obtain ⟨_, rfl⟩ := w; rfl)

variable (R) in
/-- **The search compiled uniformly from the name is a tracked map `P → N` whose composite with
`q` is the cover** (Proposition 41.1). -/
theorem exists_programFamily (c : Assembly.quotientObject V ⟶ PC.{v} R) :
    ∃ f : V ⟶ numerals.{0, v} p, numQ f ≫ programCover R = c := by
  obtain ⟨θ, hθ⟩ := exists_memberStream R c
  obtain ⟨δ, hδt, hδ⟩ := exists_graphDecision.{v} p
  obtain ⟨f, hf⟩ := exists_programHom hθ hδt hδ
  obtain ⟨ζ, hζ⟩ := exists_graphStream θ δ hδt
  have hG := streamClassifier_dovetail_graph hθ hδ hζ
  refine ⟨f, (cancel_mono (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance)).arrow).mp
    (carrier_ext (modelNumerals.{0, v} p) fun T e n m => ?_)⟩
  obtain ⟨W, _, d, hd⟩ := exists_partitioned_cover T
  obtain ⟨x, hx⟩ := Assembly.embedding_full (d ≫ e)
  obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ n)
  obtain ⟨β, hβ⟩ := exists_numerals_lift (d ≫ m)
  have E₁ : d ≫ lift n m = lift (numQ α) (numQ β) := by rw [comp_lift, hα, hβ]
  have transport : ∀ J : Assembly.quotientObject V ⟶ carrier truthRepresentation
      (modelNumerals.{0, v} p),
      Mem truthRepresentation (lift n m) ((e ≫ J) ≫ graph truthRepresentation _) ↔
        Mem truthRepresentation (lift (numQ α) (numQ β))
          ((Assembly.quotientMap x ≫ J) ≫ graph truthRepresentation _) := fun J => by
    have E₂ : d ≫ (e ≫ J) ≫ graph truthRepresentation (modelNumerals.{0, v} p) =
        (Assembly.quotientMap x ≫ J) ≫ graph truthRepresentation _ := by
      rw [hx]
      simp only [Category.assoc]
    exact ⟨fun h => by
      have k := FinitePower.Mem.reindex h d
      rwa [E₁, E₂] at k,
      fun h => holds_of_cover (P := Family.universal truthRepresentation _) d (by
        rw [comp_lift, E₁, E₂]
        exact h)⟩
  rw [transport, transport]
  have k := mem_graph_programCover_numQ R α β (x ≫ f)
  rw [numQ_comp] at k
  have e₁ : Assembly.quotientMap x ≫ (numQ f ≫ programCover R) ≫
      (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance)).arrow =
      (Assembly.quotientMap x ≫ numQ f) ≫ programCover R ≫
        (pts (observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
          R.numerical.modelPrinciples.dominance)).arrow := by
    simp only [Category.assoc]
  rw [e₁, k, ← factors_pointGraph, ← hG, factors_streamClassifier_iff]
  exact forall_congr' fun w => (hf _ _ _).trans
    (mem_hit_dovetail_found hζ (Assembly.pairLift x (Assembly.pairLift α β) w)).symm

end Cover

/-- **Proposition 41.1.** The numerical presentation `q : N → PC` is a regular epimorphism. -/
theorem isRegularEpi_programCover : IsRegularEpi (programCover.{v} R) := by
  obtain ⟨V, _, c, hc⟩ := exists_partitioned_cover (PC.{v} R)
  obtain ⟨f, hf⟩ := exists_programFamily R c
  have : IsRegularEpi (numQ f ≫ programCover R) := by rw [hf]; exact hc
  exact isRegularEpi_of_comp (numQ f) (programCover R)

end EffectiveDomainTheory.Relative
