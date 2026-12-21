import EffectiveDomainTheory.NumericalCoverEpi

/-!
# Program indices as names of `PC`, and the stream of a program (Proposition 7.17, §7.4.1)

Proposition 7.17: "The object `PC` is the modest object of partial recursive functions with
program indices as names, and the kernel pair of `q` is `e ∼ d ⟺ φ_e = φ_d`." Its proof: "Hence
the map from codes descends through the PER of extensional equality, not merely through an
external set quotient. The two translations just constructed, between point names and program
indices, induce inverse maps between `PC` and this PER quotient. It is modest by Proposition 5.1."

§7.4.1, the second translation: "a program index `e` supplies the stream
`θ_e(g, s) = 1 ⟺ every pair (n, m) ∈ g is verified by an s-step run of e on n`. The empty graph is
accepted immediately. This stream is total and recursive jointly in `(e, g, s)`. Its hit support is
the ideal of finite subgraphs of `φ_e`." The uniform interpretation of the kernel pair: "given two
extensionally equal codes and a hit witnessing finite graph containment for either one, search the
other program for the same finitely many outputs. The search terminates and transforms the
witness."

* `programPER`: the PER `e ∼ d ⟺ φ_e = φ_d` on the numerals, `programIndex : P_∼ ↠ N`.
* `exists_programNamesIso`: `X_∼ ≅ PC`, compatible with the covers by names and by program indices,
  from the kernel pair of `q`; `isModestObject_PC`.
* `stageFamily`: the run predicate `T(e, n, s, m)` at a stage, decidable and monotone in `s`
  (`stageFamily_mono`); `exists_stage`: halting stages of convergent families are found by search.
* `exists_commonStage`: `∀x ∈ A. ∃s T_s(x)` gives `∃s ∀x ∈ A. T_s(x)` for finite `A`, by induction
  over the finite subsets.
* `exists_verifyBits`: `θ_e(ν(l), s)` is a total recursive function of `(e, l, s)`
  (`verifyBits_iff`, `verifyBits_zero_of_empty`); `exists_verifyBits_iff`: its hit support is
  `ν(l) ⊆ graph(φ_e)`.
* `exists_verifyStreams`, `memberStream_verifyStreams`: the streams of the program indices; their
  hit support is the ideal `q(e)` of `PC`.
* `exists_hitTranslation`: the witness transformation for extensional equality, uniform in the
  pair of codes.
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
open ObservedDcpo (pts)
open FunctionObject FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## The PER of extensional equality -/

variable (p o) in
/-- **The PER of extensional equality** on program indices, `e ∼ d ⟺ φ_e = φ_d`: related names are
numerals of codes with the same partial function. -/
def programPER : PER ℕ where
  rel a b := ∃ e d : ℕ, a = numeral p e ∧ b = numeral p d ∧
    ∀ n m, Registers.Eval o e n m ↔ Registers.Eval o d n m
  symm := fun ⟨e, d, ha, hb, h⟩ => ⟨d, e, hb, ha, fun n m => (h n m).symm⟩
  trans := fun ⟨e, d, ha, hb, h⟩ ⟨d', c, hb', hc, h'⟩ => by
    obtain rfl : d = d' := numeral_injective p (hb.symm.trans hb')
    exact ⟨e, c, ha, hc, fun n m => (h n m).trans (h' n m)⟩

/-- The code of a valid name. -/
def programCode (a : (programPER p o).support) : ℕ := a.property.choose

theorem programCode_spec (a : (programPER p o).support) : a.val = numeral p (programCode a) :=
  a.property.choose_spec.choose_spec.1

theorem numeral_mem_programPER (n : ℕ) : numeral p n ∈ (programPER p o).support :=
  ⟨n, n, rfl, rfl, fun _ _ => Iff.rfl⟩

theorem programCode_numeral (n : ℕ) (h : numeral p n ∈ (programPER p o).support) :
    programCode ⟨numeral p n, h⟩ = n :=
  numeral_injective p (programCode_spec ⟨numeral p n, h⟩).symm

/-- Two valid names are related exactly when their codes have the same partial function. -/
theorem programPER_rel_iff (a b : (programPER p o).support) :
    (programPER p o).rel a.val b.val ↔
      ∀ n m, Registers.Eval o (programCode a) n m ↔ Registers.Eval o (programCode b) n m := by
  constructor
  · rintro ⟨e, d, ha, hb, h⟩
    obtain rfl : programCode a = e := numeral_injective p ((programCode_spec a).symm.trans ha)
    obtain rfl : programCode b = d := numeral_injective p ((programCode_spec b).symm.trans hb)
    exact h
  · exact fun h => ⟨_, _, programCode_spec a, programCode_spec b, h⟩

variable (p o) in
/-- **Program indices name the classes**: a valid name goes to its code. -/
def programIndex : perCover.{0, v} (p := p) (programPER p o) ⟶ numerals.{0, v} p where
  toFun a := ULift.up (programCode a.down)
  tracked := ⟨p.identity, RelativePCA.identity_mem, by
    rintro _ a rfl
    exact ⟨_, by simp, programCode_spec a.down⟩⟩

theorem programIndex_cover : Assembly.Cover (programIndex.{v} p o) := by
  refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
  rintro _ ⟨n⟩ rfl
  exact ⟨ULift.up ⟨numeral p n, numeral_mem_programPER n⟩, numeral p n,
    ULift.ext (programCode_numeral n _), by simp, rfl⟩

instance : IsRegularEpi (numQ (programIndex.{v} p o)) := by
  have : IsRegularEpi (programIndex.{v} p o) :=
    Assembly.isRegularEpi_of_cover _ programIndex_cover
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

/-- The names of the class of `e` are the numerals of the codes of `φ_e`. -/
theorem programNames_realizes_iff (a e : ℕ) :
    (perAssembly.{0, v} (p := p) (programPER p o)).realizes a
        (ULift.up (Quotient.mk _ ⟨numeral p e, numeral_mem_programPER e⟩)) ↔
      ∃ d, a = numeral p d ∧ ∀ n m, Registers.Eval o d n m ↔ Registers.Eval o e n m := by
  rw [perAssembly_realizes_iff]
  constructor
  · rintro ⟨d, e', ha, he, h⟩
    obtain rfl := numeral_injective p he
    exact ⟨d, ha, h⟩
  · rintro ⟨d, ha, h⟩
    exact ⟨d, e, ha, rfl, h⟩

variable (R : RegisterRealization p o)

/-- **The PER quotient is `PC`** (Proposition 7.17): the cover of the quotient of extensional
equality by names and the cover `q ∘ index` by program indices present the same object, since the
kernel pair of `q` is extensional equality. -/
theorem exists_programNamesIso :
    ∃ e : Assembly.quotientObject (perAssembly.{0, v} (p := p) (programPER p o)) ≅ PC.{v} R,
      Assembly.quotientMap (perQuotient (programPER p o)) ≫ e.hom =
        numQ (programIndex.{v} p o) ≫ programCover R := by
  have := isRegularEpi_programCover R
  have : IsRegularEpi (numQ (programIndex.{v} p o) ≫ programCover R) := isRegularEpi_comp _ _
  refine exists_iso_of_same_names _ _ fun V _ m m' => ?_
  rw [perQuotient_map_eq_iff, ← Category.assoc, ← Category.assoc, ← numQ_comp, ← numQ_comp,
    programCover_eq_iff_eval]
  exact forall_congr' fun v => programPER_rel_iff _ _

/-- **`PC` is the modest object of partial recursive functions with program indices as names**
(Proposition 7.17, by Proposition 5.1). -/
theorem isModestObject_PC : IsModestObject (PC.{v} R) := by
  obtain ⟨e, -⟩ := exists_programNamesIso R
  exact ⟨_, inferInstance, ⟨e⟩⟩

/-! ## The run predicate at a stage -/

theorem universalBits_iff (x : (ℕ × ℕ) × ℕ) (s : ℕ) :
    universalBits o x s = true ↔ Registers.T o x.2 x.1.1 s x.1.2 := by
  simp [universalBits, Registers.T_iff]

/-- An `s`-step verification stays verified at later stages. -/
theorem universalBits_mono {x : (ℕ × ℕ) × ℕ} {s t : ℕ} (h : universalBits o x s = true)
    (hst : s ≤ t) : universalBits o x t = true :=
  (universalBits_iff x t).mpr (((universalBits_iff x s).mp h).mono hst)

theorem tracked_max : Tracked p (fun z : ℕ × ℕ => max z.1 z.2) :=
  (Tracked.lt.ite Tracked.fst Tracked.snd).congr fun z => by
    by_cases h : z.2 < z.1
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (not_lt.mp h)]

/-- The maximum of two numerals, as a map of assemblies. -/
def maxHom : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶ numerals.{0, v} p where
  toFun z := ULift.up (max z.1.down z.2.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := tracked_max (p := p)
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, rfl, rfl⟩
    exact ⟨_, Part.eq_some_iff.mp (k (z.1.down, z.2.down)), rfl⟩

/-- The pointwise maximum of two tracked families of numerals. -/
def maxFamily {W : Assembly.{0, v} p} (σ τ : W ⟶ numerals.{0, v} p) : W ⟶ numerals.{0, v} p :=
  Assembly.pairLift σ τ ≫ maxHom

theorem tracked_stageBits (R : RegisterRealization p o) :
    Tracked p (fun z : (ℕ × ℕ) × (ℕ × ℕ) => universalBits o (z.1, z.2.1) z.2.2) := by
  have hg : Tracked p (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ((z.1, z.2.1), z.2.2)) :=
    (Tracked.fst.pair (Tracked.fst.comp Tracked.snd)).pair (Tracked.snd.comp Tracked.snd)
  exact ((tracked_universalBits R).comp hg).congr fun _ => rfl

variable (p) in
/-- Quadruples `((n, m), (e, s))` of numerals. -/
abbrev quads : Assembly.{0, v} p :=
  Assembly.product (Assembly.product (numerals.{0, v} p) (numerals p))
    (Assembly.product (numerals.{0, v} p) (numerals p))

variable (p) in
/-- The comparison `(N × N) × (N × N) ⟶ Q(quads)`. -/
def quadMap : ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⟶
      Assembly.quotientObject (quads.{v} p) :=
  lift (fst _ _ ≫ numPair.{v} p) (snd _ _ ≫ numPair.{v} p) ≫
    (Assembly.productComparisonIso _ _).inv

theorem lift_quadMap {W : Assembly.{0, v} p} (α β γ σ : W ⟶ numerals.{0, v} p) :
    lift (lift (numQ α) (numQ β)) (lift (numQ γ) (numQ σ)) ≫ quadMap.{v} p =
      Assembly.quotientMap
        (Assembly.pairLift (Assembly.pairLift α β) (Assembly.pairLift γ σ)) := by
  rw [quadMap, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_numPair,
    lift_numPair, lift_quotientMap_comparison]

/-- The tracked bit map `((n, m), (e, s)) ↦ T(e, n, s, m)` on quadruples. -/
def stageHom : quads.{v} p ⟶ bits.{0, v} p where
  toFun z := ULift.up (universalBits o ((z.1.1.down, z.1.2.down), z.2.1.down) z.2.2.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := tracked_stageBits R
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩
    exact ⟨_, Part.eq_some_iff.mp (k ((z.1.1.down, z.1.2.down), (z.2.1.down, z.2.2.down))), rfl⟩

/-- The true bit holds of a tracked family of bits exactly when every bit is `true`. -/
theorem factors_trueBit_iff {W : Assembly.{0, v} p} (g : W ⟶ bits.{0, v} p) :
    (trueBit.{0, v} p).Factors (Assembly.quotientMap g) ↔ ∀ w, (g w).down = true := by
  rw [trueBit, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨h, hh⟩ w
    have e : h = Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W) :=
      globalOneIsTerminal.hom_ext _ _
    subst e
    have hh' : Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W ≫
        Assembly.constPoint _ (bitAssemblyPoint p true)) = Assembly.quotientMap g :=
      (quotientMap_comp _ _).trans hh
    exact (congrArg (fun f : W ⟶ bits.{0, v} p => (f w).down)
      (Assembly.embedding.map_injective hh')).symm
  · intro hw
    refine ⟨Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W), ?_⟩
    refine (quotientMap_comp _ (Assembly.constPoint _ (bitAssemblyPoint p true))).symm.trans ?_
    exact congrArg Assembly.quotientMap (Assembly.Hom.ext fun w => ULift.ext (hw w).symm)

/-- **The run predicate at a stage**, `{((n, m), (e, s)) | T(e, n, s, m)}`. -/
def stageFamily : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)) :=
  pull (quadMap.{v} p ≫ Assembly.quotientMap (stageHom R)) (trueBit.{0, v} p)

theorem isDecidable_stageFamily : Truth.IsDecidable truthRepresentation (stageFamily.{v} R) :=
  isDecidable_trueBit.pull _

theorem factors_stageFamily {W : Assembly.{0, v} p} (α β γ σ : W ⟶ numerals.{0, v} p) :
    (stageFamily.{v} R).Factors (lift (lift (numQ α) (numQ β)) (lift (numQ γ) (numQ σ))) ↔
      ∀ w, universalBits o (((α w).down, (β w).down), (γ w).down) (σ w).down = true := by
  rw [stageFamily, holds_pull, ← Category.assoc, lift_quadMap, ← quotientMap_comp,
    factors_trueBit_iff]
  rfl

/-- A generalized element of `N × N` on an assembly is a pair of tracked families. -/
theorem exists_pair_lift {V : Assembly.{0, v} p}
    (x : Assembly.quotientObject V ⟶ (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :
    ∃ α β : V ⟶ numerals.{0, v} p, lift (numQ α) (numQ β) = x := by
  obtain ⟨α, hα⟩ := exists_numerals_lift (x ≫ fst _ _)
  obtain ⟨β, hβ⟩ := exists_numerals_lift (x ≫ snd _ _)
  exact ⟨α, β, by rw [hα, hβ, ← comp_lift, lift_fst_snd, Category.comp_id]⟩

/-- **The run predicate is monotone in the stage**, on generalized elements. -/
theorem stageFamily_mono {T : RealizabilityObject.{0, v} p} {W : Assembly.{0, v} p}
    (x : T ⟶ (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) (e : T ⟶
      (modelNumerals.{0, v} p).N)
    (f : T ⟶ Assembly.quotientObject W)
    {σ τ : W ⟶ numerals.{0, v} p} (hle : ∀ w, (σ w).down ≤ (τ w).down)
    (h : (stageFamily.{v} R).Factors (lift x (lift e (f ≫ numQ σ)))) :
    (stageFamily.{v} R).Factors (lift x (lift e (f ≫ numQ τ))) := by
  obtain ⟨V, _, c, _⟩ := exists_partitioned_cover T
  obtain ⟨g, hg⟩ := Assembly.embedding_full (c ≫ f)
  obtain ⟨α, β, hx⟩ := exists_pair_lift (c ≫ x)
  obtain ⟨γ, hγ⟩ := exists_numerals_lift (c ≫ e)
  have E : ∀ ζ : W ⟶ numerals.{0, v} p, c ≫ lift x (lift e (f ≫ numQ ζ)) =
      lift (lift (numQ α) (numQ β)) (lift (numQ γ) (numQ (g ≫ ζ))) := fun ζ => by
    rw [comp_lift, comp_lift, ← hx, ← hγ, numQ_comp, hg, Category.assoc]
  refine holds_of_cover c ?_
  have k := holds_precomp h c
  rw [E, factors_stageFamily] at k
  rw [E, factors_stageFamily]
  exact fun w => universalBits_mono (k w) (hle (g w))

/-- Monotonicity under a bounded universal quantifier. -/
theorem forallMem_stageFamily_mono {T : RealizabilityObject.{0, v} p} {W : Assembly.{0, v} p}
    (A : T ⟶ Power (Ω := truthValues.{0, v} p) ((modelNumerals.{0, v} p).N ⊗
      (modelNumerals.{0, v} p).N))
    (e : T ⟶ (modelNumerals.{0, v} p).N)
    (f : T ⟶ Assembly.quotientObject W) {σ τ : W ⟶ numerals.{0, v} p}
    (hle : ∀ w, (σ w).down ≤ (τ w).down)
    (h : (forallMem truthRepresentation (stageFamily.{v} R)).Factors
      (lift A (lift e (f ≫ numQ σ)))) :
    (forallMem truthRepresentation (stageFamily.{v} R)).Factors (lift A (lift e (f ≫ numQ τ))) := by
  rw [holds_forallMem] at h ⊢
  intro S d x hx
  have k := h d x hx
  rw [comp_lift, ← Category.assoc] at k
  rw [comp_lift, ← Category.assoc]
  exact stageFamily_mono R x (d ≫ e) (d ≫ f) hle k

include R in
/-- **Halting stages are found by search**: a family of convergent computations on a partitioned
assembly has a tracked family of stages at which they are verified. -/
theorem exists_haltingStage {W : Assembly.{0, v} p} [Assembly.IsPartitioned W]
    (α β γ : W ⟶ numerals.{0, v} p)
    (h : ∀ w, Registers.Eval o (γ w).down (α w).down (β w).down) :
    ∃ σ : W ⟶ numerals.{0, v} p,
      ∀ w, universalBits o (((α w).down, (β w).down), (γ w).down) (σ w).down = true := by
  let _inst : Named p W.Carrier := Programs.namedOf W
  have hd : ∀ δ : W ⟶ numerals.{0, v} p, Tracked p (fun w : W.Carrier => (δ w).down) := by
    intro δ
    obtain ⟨t, ht, k⟩ := δ.tracked
    refine ⟨t, ht, fun w => ?_⟩
    obtain ⟨b, hb, rfl⟩ := k _ w (Assembly.realizer_spec W w)
    exact Part.eq_some_iff.mpr hb
  have hf : Tracked p (fun z : W.Carrier × ℕ =>
      ((((α z.1).down, (β z.1).down), (γ z.1).down), z.2)) :=
    ((((hd α).comp Tracked.fst).pair ((hd β).comp Tracked.fst)).pair
      ((hd γ).comp Tracked.fst)).pair Tracked.snd
  have hb : Tracked p (fun z : W.Carrier × ℕ =>
      universalBits o (((α z.1).down, (β z.1).down), (γ z.1).down) z.2) :=
    ((tracked_universalBits R).comp hf).congr fun _ => rfl
  have hex : ∀ w, ∃ j, universalBits o (((α w).down, (β w).down), (γ w).down) j = true :=
    fun w => (exists_universalBits_iff _).mpr (h w)
  obtain ⟨r, hr, hrs⟩ := R.numerical.exists_search hb (Tracked.snd (X := W.Carrier) (Y := ℕ))
  refine ⟨{ toFun := fun w => ULift.up (Nat.find (hex w))
            tracked := ⟨r, hr, fun a w ha => ?_⟩ }, fun w => Nat.find_spec (hex w)⟩
  rw [Assembly.realizer_eq ha]
  exact ⟨_, (hrs w _).mpr ⟨hex w, rfl⟩, rfl⟩

/-! ## A common stage for a finite conjunction -/

/-- `∃ s. T(e, n, s, m)`, in the variables `((n, m), e)`. -/
def haltsFamily : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    (modelNumerals.{0, v} p).N) :=
  existsOn (modelNumerals.{0, v} p).N
    (pull (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))) (stageFamily.{v} R))

theorem factors_haltsFamily {T : RealizabilityObject.{0, v} p} (x : T ⟶ (modelNumerals.{0, v} p).N ⊗
    (modelNumerals.{0, v} p).N)
    (e : T ⟶ (modelNumerals.{0, v} p).N) :
    (haltsFamily.{v} R).Factors (lift x e) ↔ Locally T (fun S c => ∃ s : S ⟶
      (modelNumerals.{0, v} p).N,
      (stageFamily.{v} R).Factors (lift (c ≫ x) (lift (c ≫ e) s))) := by
  simp only [haltsFamily, holds_existsOn, holds_pull, comp_lift, lift_fst, lift_snd,
    lift_snd_assoc]

theorem factors_haltsFamily_of_eval {W : Assembly.{0, v} p} [Assembly.IsPartitioned W]
    (α β γ : W ⟶ numerals.{0, v} p) (h : ∀ w, Registers.Eval o (γ w).down (α w).down (β w).down) :
    (haltsFamily.{v} R).Factors (lift (lift (numQ α) (numQ β)) (numQ γ)) := by
  obtain ⟨σ, hσ⟩ := exists_haltingStage R α β γ h
  rw [factors_haltsFamily]
  refine Locally.here ⟨numQ σ, ?_⟩
  rw [Category.id_comp, Category.id_comp, factors_stageFamily]
  exact hσ

/-- **A finite conjunction of halting predicates has a common stage**: `∀x ∈ A. ∃s T_s(x, e)`
gives `∃s ∀x ∈ A. T_s(x, e)` for a finite `A`. Induction over the finite subsets; at an added
element the two stages are combined by their maximum on a partitioned cover, since the run predicate
is monotone in the stage. -/
theorem exists_commonStage {T : RealizabilityObject.{0, v} p}
    {A : T ⟶ Power (Ω := truthValues.{0, v} p) ((modelNumerals.{0, v} p).N ⊗
      (modelNumerals.{0, v} p).N)}
    (hA : (finite truthRepresentation ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)
      (modelNumerals.{0, v} p)).Factors A)
    (e : T ⟶ (modelNumerals.{0, v} p).N)
    (h : (forallMem truthRepresentation (haltsFamily.{v} R)).Factors (lift A e)) :
    Locally T (fun S c => ∃ s : S ⟶ (modelNumerals.{0, v} p).N,
      (forallMem truthRepresentation (stageFamily.{v} R)).Factors
        (lift (c ≫ A) (lift (c ≫ e) s))) := by
  let r : (modelNumerals.{0, v} p).N ⊗
      (Power (Ω := truthValues.{0, v} p) ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
        (modelNumerals.{0, v} p).N) ⟶
      Power (Ω := truthValues.{0, v} p) ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
        ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))
  let Q := implies truthRepresentation (forallMem truthRepresentation (haltsFamily.{v} R))
    (existsOn (modelNumerals.{0, v} p).N
      (pull r (forallMem truthRepresentation (stageFamily.{v} R))))
  have hQ : ∀ {S : RealizabilityObject.{0, v} p}
      (B : S ⟶ Power (Ω := truthValues.{0, v} p) ((modelNumerals.{0, v} p).N ⊗
        (modelNumerals.{0, v} p).N))
      (ε : S ⟶ (modelNumerals.{0, v} p).N),
      Q.Factors (lift B ε) ↔ ∀ ⦃S' : RealizabilityObject.{0, v} p⦄ (d : S' ⟶ S),
        (forallMem truthRepresentation (haltsFamily.{v} R)).Factors (lift (d ≫ B) (d ≫ ε)) →
          Locally S' (fun S'' c => ∃ s : S'' ⟶ (modelNumerals.{0, v} p).N,
            (forallMem truthRepresentation (stageFamily.{v} R)).Factors
              (lift (c ≫ d ≫ B) (lift (c ≫ d ≫ ε) s))) := by
    intro S B ε
    simp only [Q, r, holds_implies, holds_existsOn, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_snd_assoc]
  have key : Q.Factors (lift A e) := by
    refine FinitePower.induction (modelNumerals.{0, v} p) Q (fun S γ => ?_)
      (fun S B y γ _ ih => ?_) hA e
    · rw [hQ]
      intro S' d _
      refine Locally.here ⟨(modelNumerals.{0, v} p).zeroAt S', ?_⟩
      simp only [Category.id_comp, comp_toUnit_assoc]
      exact forallMem_empty _ _
    · rw [hQ] at ih ⊢
      intro S' d hd
      rw [comp_adjoin, forallMem_adjoin_iff] at hd
      obtain ⟨hd₁, hd₂⟩ := hd
      refine (ih d hd₁).bind fun S₁ c₁ ⟨s₁, hs₁⟩ => ?_
      have k₂ := holds_precomp hd₂ c₁
      rw [comp_lift, factors_haltsFamily] at k₂
      refine k₂.bind fun S₂ c₂ ⟨s₂, hs₂⟩ => ?_
      obtain ⟨W, _, c₃, _⟩ := exists_partitioned_cover S₂
      obtain ⟨σ₁, hσ₁⟩ := exists_numerals_lift (c₃ ≫ c₂ ≫ s₁)
      obtain ⟨σ₂, hσ₂⟩ := exists_numerals_lift (c₃ ≫ s₂)
      refine ⟨_, c₃, inferInstance, numQ (maxFamily σ₁ σ₂), ?_⟩
      simp only [Category.assoc, comp_adjoin]
      rw [forallMem_adjoin_iff]
      constructor
      · have k := holds_precomp hs₁ (c₃ ≫ c₂)
        simp only [comp_lift, Category.assoc] at k
        rw [← hσ₁, ← Category.id_comp (numQ σ₁)] at k
        have k' := forallMem_stageFamily_mono R _ _ (𝟙 _) (τ := maxFamily σ₁ σ₂)
          (fun w => (le_max_left (σ₁ w).down (σ₂ w).down :)) k
        rwa [Category.id_comp] at k'
      · have k := holds_precomp hs₂ c₃
        simp only [comp_lift] at k
        rw [← hσ₂, ← Category.id_comp (numQ σ₂)] at k
        have k' := stageFamily_mono R _ _ (𝟙 _) (τ := maxFamily σ₁ σ₂)
          (fun w => (le_max_right (σ₁ w).down (σ₂ w).down :)) k
        rwa [Category.id_comp] at k'
  rw [hQ] at key
  simpa only [Category.id_comp] using key (𝟙 T) (by simpa only [Category.id_comp] using h)

/-! ## The stream of a program index -/

section Verify

variable {δ : (ℕ × ℕ) × ℕ → Bool}

/-- **A bounded universal quantifier over `ν(l)` on tracked families**, from pointwise truth: the
finite graph `ν(l)` is decided by `δ`. -/
theorem forallMem_enum_of (hδ : GraphDecision.{v} p δ) {Γ : RealizabilityObject.{0, v} p}
    (K : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗ Γ))
      {W : Assembly.{0, v} p}
    (l : W ⟶ numerals.{0, v} p)
    (γ : Assembly.quotientObject W ⟶ Γ) (P : W → ℕ → ℕ → Prop)
    (hK : ∀ ⦃V : Assembly.{0, v} p⦄ [Assembly.IsPartitioned V] (g : V ⟶ W)
      (α β : V ⟶ numerals.{0, v} p), (∀ v, P (g v) (α v).down (β v).down) →
        K.Factors (lift (lift (numQ α) (numQ β)) (Assembly.quotientMap g ≫ γ)))
    (h : ∀ w n m, δ ((n, m), (l w).down) = true → P w n m) :
    (forallMem truthRepresentation K).Factors
      (lift (numQ l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) γ) := by
  rw [holds_forallMem]
  intro S d x hx
  obtain ⟨V, _, c, _⟩ := exists_partitioned_cover S
  obtain ⟨g, hg⟩ := Assembly.embedding_full (c ≫ d)
  obtain ⟨α, β, hαβ⟩ := exists_pair_lift (c ≫ x)
  have E : c ≫ d ≫ numQ l ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p) =
      numQ (g ≫ l) ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _ := by
    rw [numQ_comp, hg, Category.assoc, Category.assoc]
  have hx' : Mem truthRepresentation (lift (numQ α) (numQ β))
      (numQ (g ≫ l) ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) :=
    hαβ.symm ▸ E ▸ FinitePower.Mem.reindex hx c
  have E2 : c ≫ lift x (d ≫ γ) =
      lift (lift (numQ α) (numQ β)) (Assembly.quotientMap g ≫ γ) := by
    rw [comp_lift, hαβ, hg, Category.assoc]
  refine holds_of_cover c ?_
  rw [E2]
  exact hK g α β fun v => h _ _ _ ((hδ α β (g ≫ l)).mp hx' v)

/-- A bounded universal quantifier over `ν(l)` on tracked families, to pointwise truth: the points
of `ν(l)` are tested on one-point restrictions. -/
theorem of_forallMem_enum (hδ : GraphDecision.{v} p δ) {Γ : RealizabilityObject.{0, v} p}
    (K : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗ Γ))
      {W : Assembly.{0, v} p}
    (l : W ⟶ numerals.{0, v} p)
    (γ : Assembly.quotientObject W ⟶ Γ) (P : W → ℕ → ℕ → Prop)
    (hK : ∀ ⦃V : Assembly.{0, v} p⦄ (g : V ⟶ W) (α β : V ⟶ numerals.{0, v} p),
      K.Factors (lift (lift (numQ α) (numQ β)) (Assembly.quotientMap g ≫ γ)) →
        ∀ v, P (g v) (α v).down (β v).down)
    (h : (forallMem truthRepresentation K).Factors
      (lift (numQ l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) γ)) :
    ∀ w n m, δ ((n, m), (l w).down) = true → P w n m := by
  rw [holds_forallMem] at h
  intro w n m hw
  let ι := Assembly.inclusion W (· = w)
  let cst := fun j : ℕ => Assembly.const (Assembly.restrict W (· = w)) (Y := numerals.{0, v} p)
    (ULift.up j) ⟨_, numeral_mem p j, rfl⟩
  have E : numQ (ι ≫ l) ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p) =
      Assembly.quotientMap ι ≫ numQ l ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation _ := by
    rw [numQ_comp, Category.assoc]
  have hm : Mem truthRepresentation (lift (numQ (cst n)) (numQ (cst m)))
      (Assembly.quotientMap ι ≫ numQ l ≫ graphEnum.{v} p ≫
        FiniteGraph.code truthRepresentation _) :=
    E ▸ (hδ (cst n) (cst m) (ι ≫ l)).mpr fun v => by obtain ⟨_, rfl⟩ := v; exact hw
  exact hK ι (cst n) (cst m) (h _ _ hm) ⟨w, rfl⟩

/-- A bounded universal quantifier over `ν(l)` on tracked families. -/
theorem factors_forallMem_enum_iff (hδ : GraphDecision.{v} p δ) {Γ : RealizabilityObject.{0, v} p}
    (K : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗ Γ))
      {W : Assembly.{0, v} p}
    (l : W ⟶ numerals.{0, v} p)
    (γ : Assembly.quotientObject W ⟶ Γ) (P : W → ℕ → ℕ → Prop)
    (hK : ∀ ⦃V : Assembly.{0, v} p⦄ (g : V ⟶ W) (α β : V ⟶ numerals.{0, v} p),
      K.Factors (lift (lift (numQ α) (numQ β)) (Assembly.quotientMap g ≫ γ)) ↔
        ∀ v, P (g v) (α v).down (β v).down) :
    (forallMem truthRepresentation K).Factors
        (lift (numQ l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) γ) ↔
      ∀ w n m, δ ((n, m), (l w).down) = true → P w n m :=
  ⟨of_forallMem_enum hδ K l γ P fun _ g α β => (hK g α β).mp,
    forallMem_enum_of hδ K l γ P fun _ _ g α β => (hK g α β).mpr⟩

/-- `∀x ∈ ν(l). T_s(x, e)` on tracked families. -/
theorem factors_forallMem_stage_iff (hδ : GraphDecision.{v} p δ) {W : Assembly.{0, v} p}
    (γ l σ : W ⟶ numerals.{0, v} p) :
    (forallMem truthRepresentation (stageFamily.{v} R)).Factors
        (lift (numQ l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _)
          (lift (numQ γ) (numQ σ))) ↔
      ∀ w n m, δ ((n, m), (l w).down) = true →
        universalBits o ((n, m), (γ w).down) (σ w).down = true :=
  factors_forallMem_enum_iff hδ (stageFamily.{v} R) l _
    (fun w n m => universalBits o ((n, m), (γ w).down) (σ w).down = true) fun V g α β => by
      rw [comp_lift, ← numQ_comp, ← numQ_comp]
      exact factors_stageFamily R α β (g ≫ γ) (g ≫ σ)

/-- `ν(l) ⊆ graph(φ_e)` on tracked families. -/
theorem factors_forallMem_universal_iff (hδ : GraphDecision.{v} p δ) {W : Assembly.{0, v} p}
    (γ l : W ⟶ numerals.{0, v} p) :
    (forallMem truthRepresentation (universalFamily R)).Factors
        (lift (numQ l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) (numQ γ)) ↔
      ∀ w n m, δ ((n, m), (l w).down) = true → Registers.Eval o (γ w).down n m :=
  factors_forallMem_enum_iff hδ (universalFamily R) l _
    (fun w n m => Registers.Eval o (γ w).down n m) fun V g α β => by
      rw [← numQ_comp]
      exact factors_universalFamily R α β (g ≫ γ)

/-- `θ_e(ν(l), s)`, in the variables `((e, l), s)`: every pair of `ν(l)` is verified by an `s`-step
run of `e`. -/
def verifiedFamily : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    (modelNumerals.{0, v} p).N) :=
  pull (lift (fst _ _ ≫ snd _ _ ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _)
    (lift (fst _ _ ≫ fst _ _) (snd _ _))) (forallMem truthRepresentation (stageFamily.{v} R))

/-- A finite conjunction of verifications is decidable. -/
theorem isDecidable_verifiedFamily :
    Truth.IsDecidable truthRepresentation (verifiedFamily.{v} R) := by
  unfold Truth.IsDecidable verifiedFamily
  rw [Truth.name_pull]
  have := FinitePower.forallMem_decidable (modelNumerals.{0, v} p) (φ := stageFamily R)
    (fun _ x γ => holds_precomp (isDecidable_stageFamily R) (lift x γ))
    (FiniteGraph.code_finite (modelNumerals.{0, v} p) (fst _ _ ≫ snd _ _ ≫ graphEnum.{v} p))
    (lift (fst _ _ ≫ fst _ _) (snd _ _))
  simpa only [Category.assoc] using this

theorem factors_verifiedFamily_iff (hδ : GraphDecision.{v} p δ) {W : Assembly.{0, v} p}
    (γ l σ : W ⟶ numerals.{0, v} p) :
    (verifiedFamily.{v} R).Factors (lift (lift (numQ γ) (numQ l)) (numQ σ)) ↔
      ∀ w n m, δ ((n, m), (l w).down) = true →
        universalBits o ((n, m), (γ w).down) (σ w).down = true := by
  rw [verifiedFamily, holds_pull]
  simp only [comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
  exact factors_forallMem_stage_iff R hδ γ l σ

/-- `Θ` decides `θ_e(ν(l), s)` on tracked families. -/
def VerifyBits (Θ : (ℕ × ℕ) × ℕ → Bool) : Prop :=
  ∀ ⦃W : Assembly.{0, v} p⦄ (γ l σ : W ⟶ numerals.{0, v} p),
    (verifiedFamily.{v} R).Factors (lift (lift (numQ γ) (numQ l)) (numQ σ)) ↔
      ∀ w, Θ (((γ w).down, (l w).down), (σ w).down) = true

/-- **The stream of a program index is total and recursive jointly in `(e, g, s)`** (§7.4.1). -/
theorem exists_verifyBits : ∃ Θ : (ℕ × ℕ) × ℕ → Bool, Tracked p Θ ∧ VerifyBits.{v} R Θ := by
  obtain ⟨d, hd⟩ := exists_decision (X := triples.{v} p)
    ((isDecidable_verifiedFamily R).pull (tripleOut.{v} p))
  refine ⟨fun z => (d ((ULift.up z.1.1, ULift.up z.1.2), ULift.up z.2)).down, ?_,
    fun W γ l σ => ?_⟩
  · obtain ⟨t, ht, k⟩ := d.tracked
    refine ⟨t, ht, fun z => ?_⟩
    obtain ⟨b, hb, hbz⟩ := k (Programs.name p z) ((ULift.up z.1.1, ULift.up z.1.2), ULift.up z.2)
      ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩
    rw [show b = _ from hbz] at hb
    exact Part.eq_some_iff.mpr hb
  · rw [← quotientMap_tripleOut, ← holds_pull, hd]
    rfl

variable {R} {Θ : (ℕ × ℕ) × ℕ → Bool}

/-- **`θ_e(ν(l), s) = 1` exactly when every pair `(n, m) ∈ ν(l)` is verified by an `s`-step run of
`e` on `n`.** -/
theorem verifyBits_iff (hΘ : VerifyBits.{v} R Θ) (hδ : GraphDecision.{v} p δ) (e l s : ℕ) :
    Θ ((e, l), s) = true ↔
      ∀ n m, δ ((n, m), l) = true → universalBits o ((n, m), e) s = true := by
  let c := fun j : ℕ => Assembly.const (numerals.{0, v} p) (Y := numerals.{0, v} p)
    (ULift.up j) ⟨_, numeral_mem p j, rfl⟩
  have k := (hΘ (c e) (c l) (c s)).symm.trans (factors_verifiedFamily_iff R hδ (c e) (c l) (c s))
  constructor
  · intro h
    exact k.mp (fun _ => h) (ULift.up 0)
  · intro h
    exact k.mpr (fun _ => h) (ULift.up 0)

/-- **The empty graph is accepted immediately.** -/
theorem verifyBits_zero_of_empty (hΘ : VerifyBits.{v} R Θ) (hδ : GraphDecision.{v} p δ) {l : ℕ}
    (hl : ∀ n m, δ ((n, m), l) = false) (e : ℕ) : Θ ((e, l), 0) = true :=
  (verifyBits_iff hΘ hδ e l 0).mpr fun n m h => absurd h (by rw [hl n m]; decide)

/-- **The hit support of `θ_e(ν(l), -)` is `ν(l) ⊆ graph(φ_e)`.** A finite subgraph of `φ_e` is
verified at a common stage of its finitely many pairs (`exists_commonStage`). -/
theorem exists_verifyBits_iff (hΘ : VerifyBits.{v} R Θ) (hδ : GraphDecision.{v} p δ) (e l : ℕ) :
    (∃ s, Θ ((e, l), s) = true) ↔ ∀ n m, δ ((n, m), l) = true → Registers.Eval o e n m := by
  constructor
  · rintro ⟨s, hs⟩ n m hnm
    exact (exists_universalBits_iff ((n, m), e)).mp ⟨s, (verifyBits_iff hΘ hδ e l s).mp hs n m hnm⟩
  · intro h
    let c := fun j : ℕ => Assembly.const (numerals.{0, v} p) (Y := numerals.{0, v} p)
      (ULift.up j) ⟨_, numeral_mem p j, rfl⟩
    have hall := forallMem_enum_of hδ (haltsFamily.{v} R) (c l) (numQ (c e))
      (fun _ n m => Registers.Eval o e n m) (fun V _ g α β hv => by
        rw [← numQ_comp]
        exact factors_haltsFamily_of_eval R α β (g ≫ c e) hv) fun _ n m hnm => h n m hnm
    obtain ⟨S, c₁, _, s, hs⟩ := exists_commonStage R
      (A := numQ (c l) ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _)
      (by simpa only [Category.assoc] using
        FiniteGraph.code_finite (modelNumerals.{0, v} p) (numQ (c l) ≫ graphEnum.{v} p)) _ hall
    obtain ⟨V, _, c₂, _⟩ := exists_partitioned_cover S
    obtain ⟨g, hg⟩ := Assembly.embedding_full (c₂ ≫ c₁)
    obtain ⟨σ, hσ⟩ := exists_numerals_lift (c₂ ≫ s)
    have : IsRegularEpi (Assembly.quotientMap g) := by rw [hg]; exact isRegularEpi_comp _ _
    obtain ⟨v₀⟩ := nonempty_of_cover (Assembly.quotientMap g) (ULift.up 0 : numerals.{0, v} p)
    have k := holds_precomp hs c₂
    have E : c₂ ≫ lift (c₁ ≫ numQ (c l) ≫ graphEnum.{v} p ≫
          FiniteGraph.code truthRepresentation (modelNumerals.{0, v} p))
          (lift (c₁ ≫ numQ (c e)) s) =
        lift (numQ (g ≫ c l) ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _)
          (lift (numQ (g ≫ c e)) (numQ σ)) := by
      rw [numQ_comp, numQ_comp, hg, hσ]
      simp only [comp_lift, Category.assoc]
    rw [E, factors_forallMem_stage_iff R hδ] at k
    exact ⟨(σ v₀).down, (verifyBits_iff hΘ hδ e l _).mpr fun n m hnm => k v₀ n m hnm⟩

/-- **The streams of the program indices**: `θ(e, l)` has the bits `θ_e(ν(l), -)`. -/
theorem exists_verifyStreams (hΘt : Tracked p Θ) :
    ∃ θ : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶ streams.{0, v} p,
      ∀ y s, streamBits p (θ y) s = Θ ((y.1.down, y.2.down), s) :=
  exists_streams_of_tracked (Y := Assembly.product (numerals.{0, v} p) (numerals.{0, v} p))
    (Z := ℕ × ℕ) (fun y => (y.1.down, y.2.down)) (by rintro _ y ⟨_, _, rfl, rfl, rfl⟩; rfl) hΘt

/-- **The hit support of the stream of `e` is the ideal `q(e)`** of the finite subgraphs of `φ_e`
(§7.4.1): the streams of the program indices are a stream evaluator for `q`. -/
theorem memberStream_verifyStreams (hΘ : VerifyBits.{v} R Θ) (hδ : GraphDecision.{v} p δ)
    {θ : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶ streams.{0, v} p}
    (hθ : ∀ y s, streamBits p (θ y) s = Θ ((y.1.down, y.2.down), s)) :
    MemberStream R (V := numerals.{0, v} p) (programCover R) θ := by
  intro W x l
  have e₁ : Assembly.quotientMap x ≫ programCover R ≫ (pts (observed (sigmaTruth.{0, v} p)
      (modelNumerals.{0, v} p) R.numerical.modelPrinciples.dominance)).arrow =
        numQ x ≫ ofFamily truthRepresentation (universalFamily R)
          (singleValued_universalFamily R) := by
    rw [programCover, ofFamilyPt_arrow]
    rfl
  rw [e₁, mem_ofFamily, Category.assoc, factors_forallMem_universal_iff R hδ x l]
  refine forall_congr' fun w => (exists_congr fun s => ?_).trans (exists_verifyBits_iff hΘ hδ _ _)
  rw [hθ]

/-- **The witness transformation for extensional equality** (Proposition 7.17): one program,
uniform in the pair of codes `(e, d)` and the graph code `l`, searches the stream of `d`. Its
outputs are hits for `d`, and on extensionally equal codes it terminates whenever `θ_e(ν(l), -)`
has a hit. -/
theorem exists_hitTranslation (hΘt : Tracked p Θ) (hΘ : VerifyBits.{v} R Θ)
    (hδ : GraphDecision.{v} p δ) :
    ∃ r ∈ p.permitted,
      (∀ e d l c : ℕ, c ∈ p.app r (Programs.name p ((e, d), l)) →
        ∃ s, c = numeral p s ∧ Θ ((d, l), s) = true) ∧
      ∀ e d l : ℕ, (∀ n m, Registers.Eval o e n m ↔ Registers.Eval o d n m) →
        (∃ s, Θ ((e, l), s) = true) → (p.app r (Programs.name p ((e, d), l))).Dom := by
  have hb : Tracked p (fun z : ((ℕ × ℕ) × ℕ) × ℕ => Θ ((z.1.1.2, z.1.2), z.2)) :=
    hΘt.comp (((Tracked.snd.comp (Tracked.fst.comp Tracked.fst)).pair
      (Tracked.snd.comp Tracked.fst)).pair Tracked.snd)
  obtain ⟨r, hr, hrs⟩ := R.numerical.exists_search hb (Tracked.snd (X := (ℕ × ℕ) × ℕ) (Y := ℕ))
  refine ⟨r, hr, fun e d l c hc => ?_, fun e d l hed he => ?_⟩
  · obtain ⟨hd, rfl⟩ := (hrs _ _).mp hc
    exact ⟨_, rfl, Nat.find_spec hd⟩
  · have hd : ∃ j, Θ ((d, l), j) = true := (exists_verifyBits_iff hΘ hδ d l).mpr fun n m hnm =>
      (hed n m).mp ((exists_verifyBits_iff hΘ hδ e l).mp he n m hnm)
    exact Part.dom_iff_mem.mpr ⟨_, (hrs _ _).mpr ⟨hd, rfl⟩⟩

end Verify

end EffectiveDomainTheory.Relative
