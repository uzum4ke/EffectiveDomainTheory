import EffectiveDomainTheory.Programs.NumericalOrder

/-!
# The compilers on the numerical cover (Proposition 41.3, §41.2)

Proposition 41.3: "There are total computable operations `s(e, a)` and `c(e, d)` satisfying
`φ_{s(e,a)}(x) ≃ φ_e(⟨a, x⟩)` (41.2) and `φ_{c(e,d)}(x) ≃ φ_e(φ_d(x))` (41.3). There is also a total
computable `j : G → N` coding each finite partial graph exactly." The equations (41.2) and (41.3)
are `Registers.eval_spec` and `Registers.eval_comp`. Here the compilers become maps of the topos
and their squares over the numerical cover `q : N ↠ PC` are proved: they preserve complete partial
values, including divergence.

* **Binary maps.** A tracked binary function of numerals is a map `N × N → N` (`binHom`). The
  compilers are `specHom R` and `compHom R`; the pairing `⟨a, x⟩` is `pairHom`.
* **The evaluation square** `U = U_sem(q × id_N)` is `usem_programCover` (in `NumericalCover`).
* **Specialization.** Typed specialization is already a total semantic operation: curry
  evaluation with one argument held fixed. At effective points this is
  `paramPt R L : PtΣ(F) × N → PtΣ(F)`, `paramPt(I, a) = (x ↦ U_sem(I, ⟨a, x⟩))`, through the
  isomorphism (30.2) `PtΣ(F) ≅ (LΣ N)^N` (`FunctionObject.ofPartialPt`). **The compiler `s`
  implements semantic parameterization** (`spec_square`): `q ∘ s = paramPt ∘ (q × id_N)`.
* **Composition (§41.2).** `Comp : F × F → F` is the effective composition of
  `FunctionObject.comp`; its value is given by the matrix (41.4) (`FunctionObject.mem_comp_iff`). On
  effective points it is `compPt`. **The compiler `c` implements partial-map composition**
  (`comp_square`): `q ∘ c = PtΣ(Comp) ∘ (q × q)`. The graph of the composite of two points is the
  relational composite (`mem_graph_pcComp`). A pair in the compiled graph is found locally from the
  value of the inner program (`exists_valueHom`); the converse direction composes the two
  computations. **Associativity** gives equality of the two three-program compilations after `q`
  (`comp_assoc_cover`), while their codes may differ.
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
open EffectiveTopos.Partiality IndexedLogic InternalLogic PartialMapClassifier
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn)
open ObservedDcpo (pts)
open FunctionObject FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Binary maps of numerals -/

/-- A tracked binary function of numerals, as a map of assemblies. -/
def binMap (f : ℕ → ℕ → ℕ) (hf : Tracked p (fun z : ℕ × ℕ => f z.1 z.2)) :
    Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶ numerals.{0, v} p where
  toFun z := ULift.up (f z.1.down z.2.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := hf
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, rfl, rfl⟩
    exact ⟨_, Part.eq_some_iff.mp (k (z.1.down, z.2.down)), rfl⟩

/-- A tracked binary function of numerals, as a map `N × N → N` of the topos. -/
def binHom (f : ℕ → ℕ → ℕ) (hf : Tracked p (fun z : ℕ × ℕ => f z.1 z.2)) :
    (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N ⟶ (modelNumerals.{0, v} p).N :=
  numPair.{v} p ≫ Assembly.quotientMap (binMap f hf)

theorem lift_binHom (f : ℕ → ℕ → ℕ) (hf : Tracked p (fun z : ℕ × ℕ => f z.1 z.2))
    {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p) :
    lift (numQ α) (numQ β) ≫ binHom f hf = numQ (Assembly.pairLift α β ≫ binMap f hf) := by
  rw [binHom, ← Category.assoc, lift_numPair, numQ_comp]
  rfl

theorem binHom_apply (f : ℕ → ℕ → ℕ) (hf : Tracked p (fun z : ℕ × ℕ => f z.1 z.2))
    {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p) (w : V) :
    ((Assembly.pairLift α β ≫ binMap f hf) w).down = f (α w).down (β w).down :=
  rfl

theorem tracked_curry {f : ℕ → ℕ → ℕ} (hf : Tracked p (fun y => f (fstN y) (sndN y))) :
    Tracked p (fun z : ℕ × ℕ => f z.1 z.2) :=
  (hf.comp Tracked.natPair).congr fun z => by simp

variable (p) in
/-- **The pairing `⟨a, x⟩`** as a map `N × N → N`. -/
def pairHom : (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N ⟶
    (modelNumerals.{0, v} p).N :=
  binHom Nat.pair Tracked.natPair

variable (R : RegisterRealization p o)

/-- **The specialization compiler** `s : N × N → N` of Proposition 41.3. -/
def specHom : (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N ⟶
    (modelNumerals.{0, v} p).N :=
  binHom (Registers.spec o) (tracked_curry (R.tracked_primrec (Registers.primrec_spec o)))

/-- **The composition compiler** `c : N × N → N` of Proposition 41.3. -/
def compHom : (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N ⟶
    (modelNumerals.{0, v} p).N :=
  binHom (Registers.comp o) (tracked_curry (R.tracked_primrec (Registers.primrec_comp o)))

/-! ## Local reasoning on the universal family -/

/-- Two factorizations agree when they agree over a partitioned cover. -/
theorem factors_iff_of_cover {Γ Γ' : RealizabilityObject.{0, v} p} {P : Subobject Γ}
    {Q : Subobject Γ'} {S : RealizabilityObject.{0, v} p} {x : S ⟶ Γ} {y : S ⟶ Γ'}
    (h : ∀ (V : Assembly.{0, v} p) [Assembly.IsPartitioned V] (d : Assembly.quotientObject V ⟶ S),
      P.Factors (d ≫ x) ↔ Q.Factors (d ≫ y)) :
    P.Factors x ↔ Q.Factors y := by
  obtain ⟨V, _, d, _⟩ := exists_partitioned_cover S
  exact ⟨fun hx => holds_of_cover d ((h V d).mp (holds_precomp hx d)),
    fun hy => holds_of_cover d ((h V d).mpr (holds_precomp hy d))⟩

/-- A generalized element of `N × N` over a partitioned cover is a pair of tracked families. -/
theorem exists_pair_numerals {V : Assembly.{0, v} p}
    (x : Assembly.quotientObject V ⟶ (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :
    ∃ α β : V ⟶ numerals.{0, v} p, x = lift (numQ α) (numQ β) := by
  obtain ⟨α, hα⟩ := exists_numerals_lift (x ≫ fst _ _)
  obtain ⟨β, hβ⟩ := exists_numerals_lift (x ≫ snd _ _)
  exact ⟨α, β, by rw [hα, hβ, lift_comp_fst_snd]⟩

/-! ## The specialization square -/

variable (L : ∀ A : RealizabilityObject.{0, v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{0, v} p) A)

/-- The semantic evaluator `U_sem : PtΣ(F) × N ⇀ N` of the model. -/
abbrev usemR : PC.{v} R ⊗ (modelNumerals.{0, v} p).N ⟶ (L (modelNumerals.{0, v} p).N).obj :=
  usem (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance
    R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt L

/-- `((x, (I, a)) ↦ U_sem(I, ⟨a, x⟩))`. -/
def paramFamily : (modelNumerals.{0, v} p).N ⊗ (PC.{v} R ⊗ (modelNumerals.{0, v} p).N) ⟶
    (L (modelNumerals.{0, v} p).N).obj :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ pairHom.{v} p) ≫ usemR R L

/-- **Semantic parameterization** at effective points: curry evaluation with one argument held
fixed, `paramPt(I, a) = (x ↦ U_sem(I, ⟨a, x⟩))`, through (30.2). -/
def paramPt : PC.{v} R ⊗ (modelNumerals.{0, v} p).N ⟶ PC.{v} R :=
  ofPartialPt (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance (L := L) R.numerical.modelPrinciples.bot_mem
    R.numerical.modelPrinciples.overt (paramFamily R L)

/-- The graph of `paramPt(I, a)` is `{(x, m) | U_sem(I, ⟨a, x⟩) = η m}`. -/
theorem mem_graph_paramPt {S : RealizabilityObject.{0, v} p}
    (z : S ⟶ PC.{v} R ⊗ (modelNumerals.{0, v} p).N) (n m : S ⟶ (modelNumerals.{0, v} p).N) :
    Mem truthRepresentation (lift n m) ((z ≫ paramPt R L ≫ pcArrow p R) ≫
      graph truthRepresentation _) ↔
      lift (z ≫ fst _ _) (lift (z ≫ snd _ _) n ≫ pairHom.{v} p) ≫ usemR R L =
        m ≫ (L _).defined := by
  rw [paramPt, ofPartialPt_arrow, mem_graph_ofPartial, paramFamily, ← Category.assoc,
    comp_lift, lift_snd_assoc, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst]

/-- **The compiler `s` implements semantic parameterization**: `q ∘ s = paramPt ∘ (q × id_N)`,
equality of points of `F`, hence of complete partial values including divergence. -/
theorem spec_square :
    specHom R ≫ programCover.{v} R =
      lift (fst _ _ ≫ programCover.{v} R) (snd _ _) ≫ paramPt R L := by
  apply (cancel_mono (pcArrow p R)).mp
  apply carrier_ext
  intro S e n m
  have hz : e ≫ lift (fst _ _ ≫ programCover.{v} R) (snd _ _) =
      lift ((e ≫ fst _ _) ≫ programCover.{v} R) (e ≫ snd _ _) := by
    rw [comp_lift, Category.assoc]
  have kL := mem_graph_programCover R (e ≫ specHom R) n m
  have kR := mem_graph_paramPt R L (lift ((e ≫ fst _ _) ≫ programCover.{v} R) (e ≫ snd _ _)) n m
  rw [lift_fst, lift_snd, usem_programCover R L, ← hz] at kR
  simp only [Category.assoc] at kL kR ⊢
  rw [kL, kR]
  refine factors_iff_of_cover fun V _ d => ?_
  obtain ⟨α, β, hαβ⟩ := exists_pair_numerals (d ≫ e)
  obtain ⟨ν, hν⟩ := exists_numerals_lift (d ≫ n)
  obtain ⟨μ, hμ⟩ := exists_numerals_lift (d ≫ m)
  simp only [comp_lift, comp_lift_assoc, reassoc_of% hαβ, lift_fst, lift_snd, ← hν, ← hμ]
  rw [specHom, lift_binHom, pairHom, lift_binHom, factors_universalFamily,
    factors_universalFamily]
  exact forall_congr' fun w => Registers.eval_spec o _ _ _ _

/-! ## The composition square -/

/-- Composition of effective points of `F`, `PtΣ(Comp)`. -/
abbrev pcComp {T : RealizabilityObject.{0, v} p} (I J : T ⟶ PC.{v} R) : T ⟶ PC.{v} R :=
  compPt (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance
    R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt I J

@[reassoc]
theorem pcComp_arrow {T : RealizabilityObject.{0, v} p} (I J : T ⟶ PC.{v} R) :
    pcComp R I J ≫ pcArrow p R =
      lift (I ≫ pcArrow p R) (J ≫ pcArrow p R) ≫
        (comp (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance
          R.numerical.modelPrinciples.bot_mem R.numerical.modelPrinciples.overt).map.f.arrow :=
  compPt_arrow _ _ _ _ _ _

@[reassoc]
theorem comp_pcComp {S T : RealizabilityObject.{0, v} p} (e : S ⟶ T) (I J : T ⟶ PC.{v} R) :
    e ≫ pcComp R I J = pcComp R (e ≫ I) (e ≫ J) := by
  apply (cancel_mono (pcArrow p R)).mp
  rw [Category.assoc, pcComp_arrow, pcComp_arrow, comp_lift_assoc, Category.assoc,
    Category.assoc]

/-- **The graph of a composite of program points is the relational composite** of the graphs of
the programs. -/
theorem mem_graph_pcComp {S : RealizabilityObject.{0, v} p}
    (a b n m : S ⟶ (modelNumerals.{0, v} p).N) :
    Mem truthRepresentation (lift n m)
        ((pcComp R (a ≫ programCover.{v} R) (b ≫ programCover.{v} R) ≫ pcArrow p R) ≫
          graph truthRepresentation _) ↔
      ∃ k : S ⟶ (modelNumerals.{0, v} p).N, (universalFamily R).Factors (lift (lift n k) b) ∧
        (universalFamily R).Factors (lift (lift k m) a) := by
  rw [pcComp_arrow, mem_graph_comp]
  refine exists_congr fun k => and_congr ?_ ?_
  · have := mem_graph_programCover R b n k
    simp only [Category.assoc] at this ⊢
    exact this
  · have := mem_graph_programCover R a k m
    simp only [Category.assoc] at this ⊢
    exact this

/-- The graph of a compiled composite is the graph of the composite of the points. -/
theorem factors_compHom_iff {S : RealizabilityObject.{0, v} p}
    (a b n m : S ⟶ (modelNumerals.{0, v} p).N) :
    (universalFamily R).Factors (lift (lift n m) (lift a b ≫ compHom R)) ↔
      Mem truthRepresentation (lift n m)
        ((pcComp R (a ≫ programCover.{v} R) (b ≫ programCover.{v} R) ≫ pcArrow p R) ≫
          graph truthRepresentation _) := by
  constructor
  · intro h
    apply mem_of_locally
    obtain ⟨V, _, d, _⟩ := exists_partitioned_cover S
    refine ⟨_, d, inferInstance, ?_⟩
    obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ a)
    obtain ⟨β, hβ⟩ := exists_numerals_lift (d ≫ b)
    obtain ⟨ν, hν⟩ := exists_numerals_lift (d ≫ n)
    obtain ⟨μ, hμ⟩ := exists_numerals_lift (d ≫ m)
    have k := holds_precomp h d
    simp only [comp_lift, comp_lift_assoc, ← hα, ← hβ, ← hν, ← hμ] at k
    rw [compHom, lift_binHom, factors_universalFamily] at k
    have k' : ∀ w, ∃ c, Registers.Eval o (β w).down (ν w).down c ∧
        Registers.Eval o (α w).down c (μ w).down :=
      fun w => (Registers.eval_comp o _ _ _ _).mp (k w)
    obtain ⟨κ, hκ⟩ := exists_valueHom R β ν fun w => (k' w).imp fun _ h => h.1
    have e₁ : d ≫ (pcComp R (a ≫ programCover.{v} R) (b ≫ programCover.{v} R) ≫ pcArrow p R) ≫
        graph truthRepresentation _ =
        (pcComp R (numQ α ≫ programCover.{v} R) (numQ β ≫ programCover.{v} R) ≫ pcArrow p R) ≫
          graph truthRepresentation _ := by
      simp only [Category.assoc, comp_pcComp_assoc, reassoc_of% hα, reassoc_of% hβ]
    rw [comp_lift, e₁, ← hν, ← hμ, mem_graph_pcComp]
    refine ⟨numQ κ, ?_, ?_⟩
    · rw [factors_universalFamily]
      exact hκ
    · rw [factors_universalFamily]
      intro w
      obtain ⟨c, hc₁, hc₂⟩ := k' w
      rwa [Registers.Eval.det (hκ w) hc₁]
  · intro h
    rw [mem_graph_pcComp] at h
    obtain ⟨κ₀, h₁, h₂⟩ := h
    obtain ⟨V, _, d, _⟩ := exists_partitioned_cover S
    apply holds_of_cover d
    obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ a)
    obtain ⟨β, hβ⟩ := exists_numerals_lift (d ≫ b)
    obtain ⟨ν, hν⟩ := exists_numerals_lift (d ≫ n)
    obtain ⟨μ, hμ⟩ := exists_numerals_lift (d ≫ m)
    obtain ⟨κ, hκ⟩ := exists_numerals_lift (d ≫ κ₀)
    have k₁ := holds_precomp h₁ d
    have k₂ := holds_precomp h₂ d
    simp only [comp_lift, ← hα, ← hβ, ← hν, ← hμ, ← hκ] at k₁ k₂
    simp only [comp_lift, comp_lift_assoc, ← hα, ← hβ, ← hν, ← hμ]
    rw [factors_universalFamily] at k₁ k₂
    rw [compHom, lift_binHom, factors_universalFamily]
    exact fun w => (Registers.eval_comp o _ _ _ _).mpr ⟨_, k₁ w, k₂ w⟩

/-- The composition square at generalized elements. -/
theorem comp_square_apply {T : RealizabilityObject.{0, v} p}
    (a b : T ⟶ (modelNumerals.{0, v} p).N) :
    lift a b ≫ compHom R ≫ programCover.{v} R =
      pcComp R (a ≫ programCover.{v} R) (b ≫ programCover.{v} R) := by
  apply (cancel_mono (pcArrow p R)).mp
  apply carrier_ext
  intro S e n m
  have kL := mem_graph_programCover R (lift (e ≫ a) (e ≫ b) ≫ compHom R) n m
  have kR := factors_compHom_iff R (e ≫ a) (e ≫ b) n m
  simp only [Category.assoc, comp_lift_assoc, comp_pcComp_assoc] at kL kR ⊢
  rw [kL, kR]

/-- **The compiler `c` implements partial-map composition**: `q ∘ c = PtΣ(Comp) ∘ (q × q)`,
equality of points of `F`, hence of complete partial values including divergence. -/
theorem comp_square :
    compHom R ≫ programCover.{v} R =
      pcComp R (fst _ _ ≫ programCover.{v} R) (snd _ _ ≫ programCover.{v} R) := by
  have := comp_square_apply R (fst (modelNumerals.{0, v} p).N (modelNumerals.{0, v} p).N)
    (snd _ _)
  rwa [lift_fst_snd, Category.id_comp] at this

/-- **Associativity**: the two three-program compilations `c(c(e, d), b)` and `c(e, c(d, b))`
are equal after `q`, although their numerical codes may differ. -/
theorem comp_assoc_cover {T : RealizabilityObject.{0, v} p}
    (e d b : T ⟶ (modelNumerals.{0, v} p).N) :
    lift (lift e d ≫ compHom R) b ≫ compHom R ≫ programCover.{v} R =
      lift e (lift d b ≫ compHom R) ≫ compHom R ≫ programCover.{v} R := by
  rw [comp_square_apply, comp_square_apply, Category.assoc, Category.assoc, comp_square_apply,
    comp_square_apply]
  apply (cancel_mono (pcArrow p R)).mp
  rw [pcComp_arrow, pcComp_arrow, pcComp_arrow, pcComp_arrow]
  exact comp_assoc_apply _ _ _ _ _ _ _

end EffectiveDomainTheory.Relative
