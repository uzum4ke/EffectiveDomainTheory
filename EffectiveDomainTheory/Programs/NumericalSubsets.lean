import EffectiveDomainTheory.Programs.NumericalSemidecisions

/-!
# The enumeration of the enumerable subsets and Rice–Shapiro for c.e. sets (§43.2)

§43.2: For the semantic finite-subset domain `W` of §30.2, we have `PtΣ W ≅ Σ^N`.
Program domains give the numerical enumeration `e ↦ W_e = dom(φ_e)` of effective points. To present
any semidecidable subset, search its membership stream on input `n` and return `0` on a hit; thus
this enumeration is a cover by the same projective argument as Proposition 41.1.

Corollary 43.5 (Rice–Shapiro for computably enumerable sets): An extensional c.e. property of
indices for c.e. subsets of `N` has the form `W_e ∈ A ⇔ ∃F ∈ S (F ⊆ W_e)` for a c.e. family `S`
of finite subsets. Equivalently, in `Eff`, `O_W ≅ Σ^{PtΣ(W)}`. *Proof.* Descend the saturated
index predicate to `W = Σ^N` and use the finite-subset instance of Theorem 36.3. Its trace
consists of the finite subsets satisfying the descended predicate. For explicit witness
transformations, use increasing finite enumerations in the switching and freezing constructions.
Inclusion ensures correctness of switching, and freezing returns the required finite subset.
These operations are uniform on presented parameters.

## The enumeration

* `domFamily R`: the `Σ`-classified family `{(n, e) | ∃m. φ_e(n) = m}`, i.e. `n ∈ W_e`.
* `subsetsCover R : N ⟶ PtΣ(W)`: `e ↦ W_e`, through `Σ^N ≅ PtΣ(W)` (`pointsInv`). Its union is the
  domain (`subsetsCover_union`), and the finite subsets in `q_W(e)` are those contained in `W_e`
  (`mem_subsetsCover_finite`).
* `factors_domFamily_numQ`: **`n ∈ W_e` on tracked families is convergence at every member**; a
  `Σ`-predicate on a partitioned assembly is tested at its points
  (`factors_quotientMap_iff_points`).
* `subsetsCover_eq_iff`: **the kernel pair of the enumeration is equality of domains.**
* `exists_hitProgram`: **search the membership stream on input `n` and return `0` on a hit**,
  compiled uniformly from names into register programs.
* `exists_subsetsFamily`, `isRegularEpi_subsetsCover`: **the enumeration is a cover**, by the
  projective argument of Proposition 41.1.

## Corollary 43.5

* `ModelPrinciples.factors_iff_finite_index_subsets`: **the finite-subset instance of
  Theorem 36.3 on names**, for every presentation `q : B ↠ PtΣ(W)`; at the enumeration
  (`factors_iff_finiteSubset`) the trace consists of the finite subsets `F ⊆ W_c` whose indices
  satisfy the predicate.
* `observationIso_subsetsCover`, `indexObservationEquiv_subsetsCover`: **`O_W ≅ Σ^{PtΣ(W)}`**, and
  the saturated `Σ`-predicates on indices are the observations of `W`.
* Register level, with finite subsets presented by finite graphs `ν(l)` through their domains
  (`W_{j(ν(l))} = dom ν(l)`):
  * `ExtensionalDom`: extensionality for c.e. sets, `W_e = W_d`; it follows from saturation
    along the enumeration (`extensionalDom_of_saturated`).
  * **switching with inclusion of domains** (`dom_switchProgram`, `accepts_of_domSub`,
    `switchWitness_spec_dom`): the switching construction of Lemma 43.1 is correct for `W_f ⊆ W_g`.
  * **freezing returns the required finite subset** (`exists_finite_of_accepts_dom`,
    `freezeWitness_spec_dom`): the increasing finite enumeration `ν(c_k) ⊆ φ_f` of Lemma 43.2
    gives `dom ν(l) ⊆ W_f`.
  * **Corollary 43.5 on indices** (`accepts_iff_exists_code_dom`), with `S_a` upper and well
    defined on finite subsets (`accepts_code_mono_dom`) and the uniform reverse transformation
    (`extendWitness_spec_dom`); for saturated predicates (`factors_iff_exists_code_dom`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open ObservedDcpo (pts)
open Descent

/-! ## The finite-subset instance of Theorem 36.3 on names -/

section Models

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C}

namespace ModelPrinciples

variable (hM : ModelPrinciples ρ σ 𝒩)

/-- **Semidecidable saturated predicates on names of enumerable sets are the observations of `W`**
(Proposition 39.3 with `O_W ≅ Σ^{PtΣ(W)}`). -/
def indexObservationEquiv_subsets {B : C}
    (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q] (Γ : C) :
    {u : B ⊗ Γ ⟶ (σ : C) // Respects q u} ≃
      (Γ ⟶ ((EnumerableSubsets.observed σ 𝒩 hM.dominance).obs : C)) :=
  (descentEquiv q Γ (σ : C)).symm.trans
    ((ihom.adjunction _).homEquiv _ _ |>.trans hM.subsetsObsIso.symm.homToEquiv)

/-- **Finite information for indices of enumerable sets** (the finite-subset instance of
Theorem 36.3, Corollary 43.5). A semidecidable saturated predicate holds at a name `c` exactly when
it holds at the names of the principal ideal `↓F` of some finite subset `F` in `q(c)`. -/
theorem factors_iff_finite_index_subsets {B : C}
    (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q] {Γ : C}
    {K : Subobject (B ⊗ Γ)} (hK : Admissible ρ σ K) (hs : Saturated q K) {T : C} (c : T ⟶ B)
    (γ : T ⟶ Γ) :
    K.Factors (lift c γ) ↔ Locally T (fun S e => ∃ (F : S ⟶ (EnumerableSubsets.basis ρ 𝒩).carrier)
      (c' : S ⟶ B), (EnumerableSubsets.pres ρ 𝒩).Mem F
        ((e ≫ c ≫ q) ≫ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance)).arrow) ∧
          c' ≫ q = F ≫ hM.principal 𝒩.isFiniteData_subsets ∧ K.Factors (lift c' (e ≫ γ))) := by
  have hD : Admissible ρ σ (descendPredicate q K) :=
    ((semidecidablePredicateEquiv (ρ := ρ) (σ := σ) q Γ).symm ⟨K, hK, hs⟩).property
  have hp : ∀ {S : C} (c : S ⟶ B) (γ : S ⟶ Γ), K.Factors (lift c γ) ↔
      (descendPredicate q K).Factors (lift (c ≫ q) γ) := fun c γ => by
    conv_lhs => rw [← pull_descendPredicate q hs]
    rw [holds_pull, lift_whiskerRight]
  rw [hp, hM.factors_iff_principal 𝒩.isFiniteData_subsets hD]
  constructor
  · refine fun h => h.bind fun S e ⟨g, hg, hd⟩ => ?_
    let r := localRepresentative q (g ≫ hM.principal 𝒩.isFiniteData_subsets)
    refine ⟨r.context, r.cover, r.isRegularEpi, r.cover ≫ g, r.representative, ?_, ?_, ?_⟩
    · refine (congrArg ((EnumerableSubsets.pres ρ 𝒩).Mem _) ?_).mp (hg.reindex r.cover)
      simp only [Category.assoc]
      rfl
    · rw [r.comm, Category.assoc]
    · rw [hp, r.comm]
      have k := holds_precomp hd r.cover
      rwa [comp_lift, ← Category.assoc r.cover e] at k
  · refine fun h => h.map fun S e ⟨g, c', hg, hc, hd⟩ => ⟨g, ?_, ?_⟩
    · refine (congrArg ((EnumerableSubsets.pres ρ 𝒩).Mem g) ?_).mp hg
      simp only [Category.assoc]
      rfl
    · rwa [hp, hc] at hd

end ModelPrinciples

end Models

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn exists_least)
open FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## `Σ`-predicates on partitioned assemblies are tested at points -/

/-- **A `Σ`-predicate on a partitioned assembly holds on a family exactly when it holds at the
one-point restriction of each member**: both are read on the hits of one stream. -/
theorem factors_quotientMap_iff_points {X W : Assembly.{0, v} p} [Assembly.IsPartitioned X]
    {S : Subobject (Assembly.quotientObject X)} (hS : Semidecidable p S) (x : W ⟶ X) :
    S.Factors (Assembly.quotientMap x) ↔
      ∀ w, S.Factors (Assembly.quotientMap (Assembly.inclusion X (· = x w))) := by
  obtain ⟨η, rfl⟩ := exists_stream_of_semidecidable S hS
  simp only [factors_streamClassifier_iff]
  constructor
  · rintro h w ⟨_, rfl⟩
    exact h w
  · intro h w
    exact h w ⟨x w, rfl⟩

variable (R : RegisterRealization p o)

/-! ## The domain family -/

/-- **The domain family** `{(n, e) | ∃m. φ_e(n) = m} ⊆ N × N`: `n ∈ W_e = dom(φ_e)`. -/
def domFamily : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  existsOn (modelNumerals.{0, v} p).N
    (pull (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)) (universalFamily R))

theorem factors_domFamily {T : RealizabilityObject.{0, v} p}
    (n e : T ⟶ (modelNumerals.{0, v} p).N) :
    (domFamily R).Factors (lift n e) ↔ Locally T (fun S d =>
      ∃ m : S ⟶ (modelNumerals.{0, v} p).N,
        (universalFamily R).Factors (lift (lift (d ≫ n) m) (d ≫ e))) := by
  rw [domFamily, holds_existsOn]
  simp only [holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc]

/-- **`W_e` is `Σ`-classified, uniformly in `e`**: an overt projection of the universal family. -/
theorem admissible_domFamily : Semidecidable p (domFamily.{v} R) :=
  R.numerical.modelPrinciples.overt.admissible_existsOn
    (semidecidable_pullback _ (admissible_universalFamily R))

/-- **Convergence at one point.** On a family constant at `(n, e)`, `n ∈ W_e` holds exactly when
`φ_e(n)` converges: a value gives a constant witness, and a point of a cover recovers a value. -/
theorem factors_domFamily_const {W : Assembly.{0, v} p} (α γ : W ⟶ numerals.{0, v} p) (w₀ : W)
    (hα : ∀ w, α w = α w₀) (hγ : ∀ w, γ w = γ w₀) :
    (domFamily R).Factors (lift (numQ α) (numQ γ)) ↔
      ∃ m, Registers.Eval o (γ w₀).down (α w₀).down m := by
  rw [factors_domFamily]
  constructor
  · rintro ⟨S, d, hd, m, hm⟩
    obtain ⟨W', _, q', hq'⟩ := exists_partitioned_cover S
    obtain ⟨t, ht⟩ := Assembly.embedding_full (q' ≫ d)
    obtain ⟨μ, hμ⟩ := exists_numerals_lift (q' ≫ m)
    have : IsRegularEpi (Assembly.quotientMap t) := by rw [ht]; infer_instance
    obtain ⟨w'⟩ := nonempty_of_cover (Assembly.quotientMap t) w₀
    have k := holds_precomp hm q'
    rw [comp_lift, comp_lift, ← Category.assoc, ← Category.assoc, ← ht, ← hμ, ← numQ_comp,
      ← numQ_comp, factors_universalFamily] at k
    have k' : Registers.Eval o (γ (t w')).down (α (t w')).down (μ w').down := k w'
    rw [hα, hγ] at k'
    exact ⟨_, k'⟩
  · rintro ⟨m, hm⟩
    refine Locally.here ⟨numQ (Assembly.const W (Y := numerals.{0, v} p) (ULift.up m)
      ⟨_, numeral_mem p m, rfl⟩), ?_⟩
    rw [Category.id_comp, Category.id_comp, factors_universalFamily]
    intro w
    change Registers.Eval o (γ w).down (α w).down m
    rw [hα w, hγ w]
    exact hm

/-- **`n ∈ W_e` on tracked families is convergence at every member.** The predicate is pulled back
to the partitioned assembly of pairs of numerals and tested at its points. -/
theorem factors_domFamily_numQ {W : Assembly.{0, v} p} (α γ : W ⟶ numerals.{0, v} p) :
    (domFamily R).Factors (lift (numQ α) (numQ γ)) ↔
      ∀ w, ∃ m, Registers.Eval o (γ w).down (α w).down m := by
  let X := Assembly.product (numerals.{0, v} p) (numerals.{0, v} p)
  let κ : Assembly.quotientObject X ⟶
      (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N :=
    lift (numQ (Assembly.fst _ _)) (numQ (Assembly.snd _ _))
  have hκ : ∀ {W' : Assembly.{0, v} p} (β δ : W' ⟶ numerals.{0, v} p),
      Assembly.quotientMap (Assembly.pairLift β δ) ≫ κ = lift (numQ β) (numQ δ) :=
    fun β δ => by
      rw [comp_lift, ← numQ_comp, ← numQ_comp]
      rfl
  have hS : Semidecidable p (pull κ (domFamily R)) :=
    semidecidable_pullback κ (admissible_domFamily R)
  have k := factors_quotientMap_iff_points hS (Assembly.pairLift α γ)
  simp only [holds_pull] at k
  rw [hκ] at k
  rw [k]
  refine forall_congr' fun w => ?_
  let ι := Assembly.inclusion X (· = Assembly.pairLift α γ w)
  have e : Assembly.quotientMap ι ≫ κ =
      lift (numQ (ι ≫ Assembly.fst _ _)) (numQ (ι ≫ Assembly.snd _ _)) := by
    rw [comp_lift, ← numQ_comp, ← numQ_comp]
  rw [e, factors_domFamily_const R _ _
    (⟨_, rfl⟩ : Assembly.restrict X (· = Assembly.pairLift α γ w))
    (fun u => by obtain ⟨_, rfl⟩ := u; rfl) (fun u => by obtain ⟨_, rfl⟩ := u; rfl)]
  rfl

/-! ## The enumeration `e ↦ W_e` -/

/-- The object `PtΣ(W)` of `RT(p)`. -/
abbrev PW : RealizabilityObject.{0, v} p :=
  (pts (EnumerableSubsets.observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance) : RealizabilityObject.{0, v} p)

/-- `PtΣ(W) ↪ W`. -/
abbrev pwArrow :
    PW.{v} R ⟶ EnumerableSubsets.carrier truthRepresentation (modelNumerals.{0, v} p) :=
  (pts (EnumerableSubsets.observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance)).arrow

/-- `e ↦ W_e` as a map `N → Σ^N`. -/
def domSubset : (modelNumerals.{0, v} p).N ⟶
    (sigmaPower (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p).N : RealizabilityObject.{0, v} p) :=
  (sigmaPower (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p).N).factorThru
    (classify truthRepresentation (domFamily R))
    ((factors_sigmaPower_iff (ρ := truthRepresentation) _).mpr
      (by rw [family_classify]; exact admissible_domFamily R))

/-- **The enumeration `e ↦ W_e = dom(φ_e)` of the effective points of `W`** (§43.2), through
`Σ^N ≅ PtΣ(W)`. -/
def subsetsCover : (modelNumerals.{0, v} p).N ⟶ PW.{v} R :=
  domSubset R ≫ EnumerableSubsets.pointsInv (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance R.numerical.modelPrinciples.bot_mem
    R.numerical.modelPrinciples.overt

theorem union_finSubsets_eq :
    EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p) ≫
      EnumerableSubsets.finSubsets truthRepresentation (modelNumerals.{0, v} p) = 𝟙 _ := by
  have h := congrArg OmegaFunctor.arrow
    (EnumerableSubsets.unionIso truthRepresentation (modelNumerals.{0, v} p)).hom_inv_id
  simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id,
    EnumerableSubsets.unionIso_hom_arrow, EnumerableSubsets.unionIso_inv_arrow] using h

theorem finSubsets_union_eq :
    EnumerableSubsets.finSubsets truthRepresentation (modelNumerals.{0, v} p) ≫
      EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p) = 𝟙 _ := by
  have h := congrArg OmegaFunctor.arrow
    (EnumerableSubsets.unionIso truthRepresentation (modelNumerals.{0, v} p)).inv_hom_id
  simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id,
    EnumerableSubsets.unionIso_hom_arrow, EnumerableSubsets.unionIso_inv_arrow] using h

/-- `q_W(e) = {F | F ⊆ W_e}`. -/
theorem subsetsCover_arrow : subsetsCover R ≫ pwArrow R =
    classify truthRepresentation (domFamily R) ≫
      EnumerableSubsets.finSubsets truthRepresentation (modelNumerals.{0, v} p) := by
  have k := EnumerableSubsets.pointsInv_arrow (modelNumerals.{0, v} p)
    R.numerical.modelPrinciples.dominance R.numerical.modelPrinciples.bot_mem
    R.numerical.modelPrinciples.overt
  rw [subsetsCover, Category.assoc, k, ← Category.assoc, domSubset, Subobject.factorThru_arrow]

/-- **The union of `q_W(e)` is `W_e`.** -/
theorem subsetsCover_union : subsetsCover R ≫ pwArrow R ≫
    EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p) =
      classify truthRepresentation (domFamily R) := by
  rw [← Category.assoc, subsetsCover_arrow, Category.assoc, finSubsets_union_eq, Category.comp_id]

theorem mem_subsetsCover {T : RealizabilityObject.{0, v} p}
    (z n : T ⟶ (modelNumerals.{0, v} p).N) :
    Mem truthRepresentation n (z ≫ subsetsCover R ≫ pwArrow R ≫
      EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p)) ↔
        (domFamily R).Factors (lift n z) := by
  rw [subsetsCover_union, mem_classify]

/-- **The finite subsets in `q_W(e)` are those contained in `W_e`.** -/
theorem mem_subsetsCover_finite {T : RealizabilityObject.{0, v} p}
    (z : T ⟶ (modelNumerals.{0, v} p).N)
    (F : T ⟶ (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier) :
    (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem F
        ((z ≫ subsetsCover R) ≫ pwArrow R) ↔
      ∀ ⦃S : RealizabilityObject.{0, v} p⦄ (e : S ⟶ T) (x : S ⟶ (modelNumerals.{0, v} p).N),
        Mem truthRepresentation x
            (e ≫ F ≫ (finite truthRepresentation _ (modelNumerals.{0, v} p)).arrow) →
          (domFamily R).Factors (lift x (e ≫ z)) := by
  rw [Category.assoc, subsetsCover_arrow, ← Category.assoc, EnumerableSubsets.mem_finSubsets]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun x => imp_congr Iff.rfl ?_
  rw [← Category.assoc, mem_classify]

/-- Two families of effective points of `W` agree when their unions agree. -/
theorem eq_of_union {T : RealizabilityObject.{0, v} p} {a b : T ⟶ PW.{v} R}
    (h : a ≫ pwArrow R ≫ EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p) =
      b ≫ pwArrow R ≫ EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p)) :
    a = b := by
  refine (cancel_mono (pwArrow R)).mp ?_
  have k := congrArg (· ≫ EnumerableSubsets.finSubsets truthRepresentation
    (modelNumerals.{0, v} p)) h
  simpa only [Category.assoc, union_finSubsets_eq, Category.comp_id] using k

/-- **Codes of subsets of `N` over the quotient of an assembly are determined on tracked families
of numerals**, by covering with partitioned assemblies. -/
theorem power_ext {V : Assembly.{0, v} p}
    {A₁ A₂ : Assembly.quotientObject V ⟶
      Power (Ω := truthValues.{0, v} p) (modelNumerals.{0, v} p).N}
    (h : ∀ (W : Assembly.{0, v} p) (t : W ⟶ V) (ν : W ⟶ numerals.{0, v} p),
      Mem truthRepresentation (numQ ν) (Assembly.quotientMap t ≫ A₁) ↔
        Mem truthRepresentation (numQ ν) (Assembly.quotientMap t ≫ A₂)) : A₁ = A₂ := by
  refine FinitePower.ext (ρ := truthRepresentation) fun S e x => ?_
  obtain ⟨W, _, d, hd⟩ := exists_partitioned_cover S
  obtain ⟨t, ht⟩ := Assembly.embedding_full (d ≫ e)
  obtain ⟨ν, hν⟩ := exists_numerals_lift (d ≫ x)
  have transport : ∀ A : Assembly.quotientObject V ⟶
      Power (Ω := truthValues.{0, v} p) (modelNumerals.{0, v} p).N,
      Mem truthRepresentation x (e ≫ A) ↔
        Mem truthRepresentation (numQ ν) (Assembly.quotientMap t ≫ A) := fun A => by
    constructor
    · intro k
      have k' := FinitePower.Mem.reindex k d
      rwa [← Category.assoc, ← ht, ← hν] at k'
    · intro k
      refine holds_of_cover (P := Family.universal truthRepresentation _) d ?_
      rw [comp_lift, ← hν, ← Category.assoc, ← ht]
      exact k
  rw [transport, transport]
  exact h W t ν

/-- **The kernel pair of the enumeration is equality of domains**, `W_e = W_d`, on tracked
families of codes. -/
theorem subsetsCover_eq_iff {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p) :
    numQ α ≫ subsetsCover R = numQ β ≫ subsetsCover R ↔
      ∀ x n, (∃ m, Registers.Eval o (α x).down n m) ↔ ∃ m, Registers.Eval o (β x).down n m := by
  have key : ∀ {W : Assembly.{0, v} p} (t : W ⟶ V) (ν : W ⟶ numerals.{0, v} p)
      (γ : V ⟶ numerals.{0, v} p),
      Mem truthRepresentation (numQ ν)
          (Assembly.quotientMap t ≫ numQ γ ≫ classify truthRepresentation (domFamily R)) ↔
        ∀ w, ∃ m, Registers.Eval o (γ (t w)).down (ν w).down m := fun t ν γ => by
    rw [← Category.assoc, ← numQ_comp, mem_classify]
    exact factors_domFamily_numQ R ν (t ≫ γ)
  constructor
  · intro h x n
    let ι := Assembly.inclusion V (· = x)
    let cn := Assembly.const (Assembly.restrict V (· = x)) (Y := numerals.{0, v} p) (ULift.up n)
      ⟨_, numeral_mem p n, rfl⟩
    have k : numQ α ≫ classify truthRepresentation (domFamily R) =
        numQ β ≫ classify truthRepresentation (domFamily R) := by
      rw [← subsetsCover_union, reassoc_of% h]
    have kα := key ι cn α
    rw [k] at kα
    have e := kα.symm.trans (key ι cn β)
    constructor
    · rintro ⟨m, hm⟩
      exact (e.mp fun w => by obtain ⟨_, rfl⟩ := w; exact ⟨m, hm⟩) ⟨x, rfl⟩
    · rintro ⟨m, hm⟩
      exact (e.mpr fun w => by obtain ⟨_, rfl⟩ := w; exact ⟨m, hm⟩) ⟨x, rfl⟩
  · intro h
    refine eq_of_union R ?_
    rw [Category.assoc, Category.assoc, subsetsCover_union]
    exact power_ext fun W t ν => (key t ν α).trans
      ((forall_congr' fun w => h (t w) (ν w).down).trans (key t ν β).symm)

/-! ## Search the membership stream and return `0` on a hit -/

section Search

variable {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]

include R in
/-- **Search the membership stream on input `n` and return `0` on a hit** (§43.2), compiled
uniformly from the name of `v` into register syntax: a tracked family of programs `f(v)` with
`φ_{f(v)}(n) = m ⇔ m = 0 ∧ θ(v, n)` has a hit. -/
theorem exists_hitProgram (θ : Assembly.product V (numerals.{0, v} p) ⟶ streams.{0, v} p) :
    ∃ f : V ⟶ numerals.{0, v} p, ∀ (x : V) (n m : ℕ),
      Registers.Eval o (f x).down n m ↔ m = 0 ∧ (x, ULift.up n) ∈ Hit θ := by
  let _inst : Named p V.Carrier := Programs.namedOf V
  obtain ⟨r, hr, kr⟩ := R.numerical.exists_search (X := V.Carrier × ℕ) (tracked_streamBits θ)
    (g := fun _ => 0) (Tracked.const (numeral_mem p 0))
  obtain ⟨qc, hqc, kq⟩ := R.numerical.quote
  obtain ⟨uc, huc, ku⟩ := R.numerical.unquote
  obtain ⟨w₀, hw⟩ := R.simulate
  let cprog : ℕ → ℕ := fun a => p.compose uc (p.compose (p.curryPairAt r a) qc)
  let F : ℕ → ℕ := fun a => Registers.spec o w₀ (cprog a)
  have hF : Tracked p (fun a : Raw p => F a) := by
    have t1 : Tracked (X := Raw p) (Y := Raw p) p (fun a => p.curryPairAt r a) :=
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
  have hE : ∀ (x : V) (n m : ℕ), Registers.Eval o (F (Assembly.realizer V x)) n m ↔
      m = 0 ∧ (x, ULift.up n) ∈ Hit θ := by
    intro x n m
    rw [Registers.eval_spec, hw]
    have hc : p.app (cprog (Assembly.realizer V x)) n =
        (p.app r (p.pair (Assembly.realizer V x) (numeral p n))).bind (p.app uc) := by
      simp only [cprog, p.app_compose, kq, Part.bind_some, p.app_curryPairAt]
    rw [hc, Part.mem_bind_iff]
    constructor
    · rintro ⟨c', hc', hm⟩
      obtain ⟨h, rfl⟩ := (kr (x, n) c').mp hc'
      rw [ku, Part.mem_some_iff] at hm
      exact ⟨hm, h⟩
    · rintro ⟨rfl, h⟩
      refine ⟨_, (kr (x, n) _).mpr ⟨h, rfl⟩, ?_⟩
      rw [ku]
      exact Part.mem_some _
  obtain ⟨tF, htF, kF⟩ := hF
  refine ⟨{ toFun := fun x => ULift.up (F (Assembly.realizer V x))
            tracked := ⟨tF, htF, fun a x ha => ⟨numeral p (F a), Part.eq_some_iff.mp (kF a), ?_⟩⟩ },
    fun x n m => hE x n m⟩
  change numeral p (F a) = numeral p (F (Assembly.realizer V x))
  rw [← Assembly.realizer_eq ha]

/-- **The enumeration presents every family of effective points of `W` over a partitioned
assembly** (§43.2): the `Σ`-subset `{(n, v) | n ∈ ⋃c(v)}` is lifted through the stream cover on the
projective source, and the program searching its membership stream on input `n` returns `0` on a
hit. -/
theorem exists_subsetsFamily (c : Assembly.quotientObject V ⟶ PW.{v} R) :
    ∃ f : V ⟶ numerals.{0, v} p, numQ f ≫ subsetsCover R = c := by
  let A := c ≫ pwArrow R ≫ EnumerableSubsets.union truthRepresentation (modelNumerals.{0, v} p)
  have hA : Semidecidable p (family truthRepresentation A) := by
    have k := EnumerableSubsets.union_sigma (modelNumerals.{0, v} p)
      R.numerical.modelPrinciples.dominance R.numerical.modelPrinciples.bot_mem
      R.numerical.modelPrinciples.overt (c ≫ pwArrow R) (Subobject.factors_comp_arrow c)
    rw [Category.assoc] at k
    exact (factors_sigmaPower_iff _).mp k
  let κ : Assembly.quotientObject (Assembly.product V (numerals.{0, v} p)) ⟶
      (modelNumerals.{0, v} p).N ⊗ Assembly.quotientObject V :=
    lift (numQ (Assembly.snd _ _)) (Assembly.quotientMap (Assembly.fst _ _))
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable (pull κ (family truthRepresentation A))
    (semidecidable_pullback κ hA)
  obtain ⟨f, hf⟩ := exists_hitProgram R θ
  refine ⟨f, eq_of_union R ?_⟩
  rw [Category.assoc, subsetsCover_union]
  refine power_ext fun W t ν => ?_
  have hκ : Assembly.quotientMap (Assembly.pairLift t ν) ≫ κ =
      lift (numQ ν) (Assembly.quotientMap t) := by
    rw [comp_lift, ← numQ_comp, ← quotientMap_comp]
    rfl
  have rhs : Mem truthRepresentation (numQ ν) (Assembly.quotientMap t ≫ A) ↔
      ∀ w, Assembly.pairLift t ν w ∈ Hit θ := by
    refine Iff.trans ?_ (factors_streamClassifier_iff θ (Assembly.pairLift t ν))
    rw [hθ, holds_pull, hκ]
    exact (holds_family A (numQ ν) (Assembly.quotientMap t)).symm
  have lhs : Mem truthRepresentation (numQ ν)
      (Assembly.quotientMap t ≫ numQ f ≫ classify truthRepresentation (domFamily R)) ↔
        ∀ w, Assembly.pairLift t ν w ∈ Hit θ := by
    rw [← Category.assoc, ← numQ_comp, mem_classify]
    refine (factors_domFamily_numQ R ν (t ≫ f)).trans (forall_congr' fun w => ?_)
    constructor
    · rintro ⟨m, hm⟩
      exact ((hf _ _ _).mp hm).2
    · intro h
      exact ⟨0, (hf _ _ _).mpr ⟨rfl, h⟩⟩
  exact lhs.trans rhs.symm

end Search

/-- **The enumeration `e ↦ W_e` is a regular epimorphism** `N ↠ PtΣ(W)` (§43.2). -/
theorem isRegularEpi_subsetsCover : IsRegularEpi (subsetsCover.{v} R) := by
  obtain ⟨V, _, c, hc⟩ := exists_partitioned_cover (PW.{v} R)
  obtain ⟨f, hf⟩ := exists_subsetsFamily R c
  have : IsRegularEpi (numQ f ≫ subsetsCover R) := by rw [hf]; exact hc
  exact isRegularEpi_of_comp (numQ f) (subsetsCover R)

/-! ## Corollary 43.5, internally -/

/-- **Corollary 43.5, internally and uniformly in a parameter.** A `Σ`-predicate on indices of
c.e. sets and parameters, saturated along the enumeration, holds at `(c, γ)` exactly when, locally,
a finite subset `F` of `q_W(c)` (i.e. `F ⊆ W_c`) has an index `c'` (`q_W(c') = ↓F`, i.e.
`W_{c'} = F`) with `K(c', γ)`: the trace consists of the finite subsets satisfying the descended
predicate. -/
theorem factors_iff_finiteSubset {Γ : RealizabilityObject.{0, v} p}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ Γ)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hs : Saturated (subsetsCover.{v} R) K) {T : RealizabilityObject.{0, v} p}
    (c : T ⟶ (modelNumerals.{0, v} p).N) (γ : T ⟶ Γ) :
    K.Factors (lift c γ) ↔ Locally T (fun S e => ∃ (F : S ⟶
        (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier)
      (c' : S ⟶ (modelNumerals.{0, v} p).N),
        (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem F
          ((e ≫ c ≫ subsetsCover R) ≫ pwArrow R) ∧
        c' ≫ subsetsCover R = F ≫ R.numerical.modelPrinciples.principal
          (modelNumerals.{0, v} p).isFiniteData_subsets ∧
        K.Factors (lift c' (e ≫ γ))) :=
  have := isRegularEpi_subsetsCover R
  R.numerical.modelPrinciples.factors_iff_finite_index_subsets (subsetsCover.{v} R) hK hs c γ

/-- **Corollary 43.5: `O_W ≅ Σ^{PtΣ(W)}`.** -/
def observationIso_subsetsCover :
    ((EnumerableSubsets.observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance).obs : RealizabilityObject.{0, v} p) ≅
      (ihom (PW.{v} R)).obj (sigmaTruth.{0, v} p : RealizabilityObject.{0, v} p) :=
  R.numerical.modelPrinciples.subsetsObsIso

/-- **Saturated `Σ`-predicates on indices of c.e. sets are the observations of `W`**, naturally in
the parameter `Γ` (Proposition 39.3 with Corollary 43.5). -/
def indexObservationEquiv_subsetsCover (Γ : RealizabilityObject.{0, v} p) :
    {u : (modelNumerals.{0, v} p).N ⊗ Γ ⟶ (sigmaTruth.{0, v} p : RealizabilityObject.{0, v} p) //
        Respects (subsetsCover.{v} R) u} ≃
      (Γ ⟶ ((EnumerableSubsets.observed (sigmaTruth.{0, v} p) (modelNumerals.{0, v} p)
        R.numerical.modelPrinciples.dominance).obs : RealizabilityObject.{0, v} p)) :=
  have := isRegularEpi_subsetsCover R
  R.numerical.modelPrinciples.indexObservationEquiv_subsets (subsetsCover.{v} R) Γ

/-! ## Switching and freezing for c.e. sets -/

variable (o) in
/-- `W_f ⊆ W_g`. -/
def DomSub (f g : ℕ) : Prop :=
  ∀ x, (∃ m, Registers.Eval o f x m) → ∃ m, Registers.Eval o g x m

variable (o) in
/-- `W_f = W_g`. -/
def DomEq (f g : ℕ) : Prop :=
  ∀ x, (∃ m, Registers.Eval o f x m) ↔ ∃ m, Registers.Eval o g x m

variable (o) in
/-- **`W_a` is extensional for c.e. sets**: it respects equality of domains. -/
def ExtensionalDom (θ : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ e d, DomEq o e d → Accepts θ a e → Accepts θ a d

/-- Extensionality for c.e. sets implies extensionality for partial functions. -/
theorem ExtensionalDom.extensional {θ : ℕ → ℕ} {a : ℕ} (h : ExtensionalDom o θ a) :
    Extensional o θ a :=
  fun e d hed => h e d fun x => exists_congr fun m => hed x m

include R in
/-- **`W_a` is extensional for c.e. sets when the predicate is defined on enumerable sets**: a
predicate saturated along the enumeration `e ↦ W_e` respects equality of domains. -/
theorem extensionalDom_of_saturated {θ : ℕ → ℕ}
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)}
    (hs : Saturated (subsetsCover.{v} R) K)
    (hθ : ∀ a e, Accepts θ a e ↔ K.Factors (lift (numPt.{v} p e) (numPt p a))) (a : ℕ) :
    ExtensionalDom o θ a := by
  intro e d hed he
  rw [hθ] at he ⊢
  refine hs _ _ _ ?_ he
  exact (subsetsCover_eq_iff R _ _).mpr fun _ n => hed n

section Switch

variable {θ : ℕ → ℕ}

/-- **The domain of the switching program** (Lemma 43.1 for c.e. sets): with no inclusion
hypothesis, `W_e = W_f ∪ (W_g` once `e ∈ W_a)`. -/
theorem dom_switchProgram (hθ : TotalIn o.oracle θ) (a f g x : ℕ) :
    (∃ m, Registers.Eval o (switchProgram hθ (Nat.pair a (Nat.pair f g))) x m) ↔
      (∃ m, Registers.Eval o f x m) ∨
        (Accepts θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) ∧
          ∃ m, Registers.Eval o g x m) := by
  simp only [switchProgram_spec, SwitchRel, Oracle.fstN_pair, Oracle.sndN_pair]
  constructor
  · rintro ⟨_, j, hj, rfl⟩
    rcases hj.1 with h | ⟨hk, h⟩
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inr ⟨⟨_, hk⟩, _, _, h⟩
  · intro h
    have hex : ∃ j, SwitchTest o θ (switchProgram hθ (Nat.pair a (Nat.pair f g))) a f g x j := by
      rcases h with ⟨m, s, hs⟩ | ⟨⟨k, hk⟩, m, s, hs⟩
      · exact ⟨Nat.pair (Nat.pair s m) 0, Or.inl (by simpa using hs)⟩
      · exact ⟨Nat.pair (Nat.pair s m) k, Or.inr ⟨by simpa using hk, by simpa using hs⟩⟩
    obtain ⟨j, hj⟩ := exists_least hex
    exact ⟨_, j, hj, rfl⟩

/-- **Inclusion ensures correctness of switching**: if `W_a` is extensional for c.e. sets,
`W_f ⊆ W_g` and `f ∈ W_a`, the switching program lies in `W_a` and enumerates `W_g`. -/
theorem accepts_switchProgram_dom (hθ : TotalIn o.oracle θ) {a f g : ℕ}
    (hext : ExtensionalDom o θ a) (hfg : DomSub o f g) (hf : Accepts θ a f) :
    Accepts θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) ∧
      DomEq o (switchProgram hθ (Nat.pair a (Nat.pair f g))) g := by
  have he : Accepts θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) := by
    by_contra hne
    refine hne (hext f _ (fun x => ?_) hf)
    rw [dom_switchProgram hθ]
    simp [hne]
  refine ⟨he, fun x => ?_⟩
  rw [dom_switchProgram hθ]
  exact ⟨fun h => h.elim (hfg x) And.right, fun h => Or.inr ⟨he, h⟩⟩

/-- **Lemma 43.1 for c.e. sets.** If `W_f ⊆ W_g` and `f ∈ A`, then `g ∈ A`. -/
theorem accepts_of_domSub (hθ : TotalIn o.oracle θ) {a f g : ℕ} (hext : ExtensionalDom o θ a)
    (hfg : DomSub o f g) (hf : Accepts θ a f) : Accepts θ a g :=
  hext _ _ (accepts_switchProgram_dom hθ hext hfg hf).2 (accepts_switchProgram_dom hθ hext hfg hf).1

/-- **Lemma 43.1 for c.e. sets, the uniform witness transformation**: the switching witness
transformation terminates on every input satisfying the premises (`W_a` extensional for c.e. sets,
`W_f ⊆ W_g`, a hit `s` at `f`), and returns hits at the switching program and at `g`. -/
theorem switchWitness_spec_dom (hθ : TotalIn o.oracle θ) {a f g s : ℕ}
    (hext : ExtensionalDom o θ a) (hfg : DomSub o f g) (hs : StageHit θ a f s) :
    (∃ y, SwitchWitness hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y) ∧
      ∀ y, SwitchWitness hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y →
        StageHit θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) (fstN y) ∧
          StageHit θ a g (sndN y) := by
  obtain ⟨he, heq⟩ := accepts_switchProgram_dom hθ hext hfg ⟨s, hs⟩
  have hg := hext _ _ heq he
  unfold SwitchWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_least he
    obtain ⟨t, ht⟩ := exists_least hg
    exact ⟨_, k, t, hk, ht, rfl⟩
  · rintro _ ⟨k, t, hk, ht, rfl⟩
    simp only [Oracle.fstN_pair, Oracle.sndN_pair]
    exact ⟨hk.1, ht.1⟩

end Switch

namespace CodeData

variable {R} (D : CodeData.{v} R) {θ : ℕ → ℕ}

/-- **`W_{j(ν(l))} = dom ν(l)`**: the finite subset presented by the finite graph `ν(l)`. -/
theorem dom_code (l x : ℕ) :
    (∃ m, Registers.Eval o (D.code l) x m) ↔ ∃ m, D.δ ((x, m), l) = true :=
  exists_congr fun m => D.eval_code l x m

/-- `dom ν(l) ⊆ W_e`. -/
theorem domSub_code_iff (l e : ℕ) :
    DomSub o (D.code l) e ↔ ∀ n m, D.δ ((n, m), l) = true → ∃ m', Registers.Eval o e n m' := by
  refine ⟨fun h n m hm => h n ⟨m, (D.eval_code l n m).mpr hm⟩, fun h n ⟨m, hm⟩ => ?_⟩
  exact h n m ((D.eval_code l n m).mp hm)

/-- **Lemma 43.2 for c.e. sets: freezing returns the required finite subset.** If `f ∈ A`, the
increasing finite enumeration of `φ_f` is frozen at a graph `ν(l) ⊆ φ_f`; its domain is a finite
subset of `W_f` whose index `j(ν(l))` lies in `W_a`. -/
theorem exists_finite_of_accepts_dom (hθ : TotalIn o.oracle θ) {a f : ℕ}
    (hext : ExtensionalDom o θ a) (hf : Accepts θ a f) :
    ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval o f n m) ∧
      DomSub o (D.code l) f ∧ Accepts θ a (D.code l) := by
  obtain ⟨l, hl, hacc⟩ := D.exists_finite_of_accepts hθ hext.extensional hf
  exact ⟨l, hl, (D.domSub_code_iff l f).mpr fun n m h => ⟨m, hl n m h⟩, hacc⟩

/-- **Lemma 43.2 for c.e. sets, the uniform witness transformation**: on every input satisfying
the premises (`W_a` extensional for c.e. sets and a hit `s` at `f`), the freezing witness
transformation terminates, and every output `⟨l, ⟨t, t'⟩⟩` consists of a code of a finite graph
`ν(l) ⊆ φ_f`, whose domain is the required finite subset of `W_f`, a hit `t` at `j(ν(l))`, and the
stage `t'` verifying `ν(l) ⊆ φ_f`. -/
theorem freezeWitness_spec_dom (hθ : TotalIn o.oracle θ) {a f s : ℕ}
    (hext : ExtensionalDom o θ a) (hs : StageHit θ a f s) :
    (∃ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y) ∧
      ∀ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y →
        DomSub o (D.code (fstN y)) f ∧ StageHit θ a (D.code (fstN y)) (fstN (sndN y)) ∧
          D.Θ ((f, fstN y), sndN (sndN y)) = true := by
  obtain ⟨h₁, h₂⟩ := D.freezeWitness_spec hθ hext.extensional hs
  refine ⟨h₁, fun y hy => ?_⟩
  obtain ⟨hl, ht, ht'⟩ := h₂ y hy
  exact ⟨(D.domSub_code_iff _ f).mpr fun n m h => ⟨m, hl n m h⟩, ht, ht'⟩

/-- **Corollary 43.5 on indices**: for `W_a` extensional for c.e. sets, `e ∈ W_a` exactly when
some finite subset `F = dom ν(l) ⊆ W_e` lies in the c.e. family `S_a = {F | j(F) ∈ W_a}`. Freezing
gives the forward direction and switching with inclusion of domains the reverse. -/
theorem accepts_iff_exists_code_dom (hθ : TotalIn o.oracle θ) {a e : ℕ}
    (hext : ExtensionalDom o θ a) :
    Accepts θ a e ↔ ∃ l, DomSub o (D.code l) e ∧ Accepts θ a (D.code l) :=
  ⟨fun h => (D.exists_finite_of_accepts_dom hθ hext h).imp fun _ h => h.2,
    fun ⟨_, hl, hacc⟩ => accepts_of_domSub hθ hext hl hacc⟩

/-- **`S_a` is upper and depends only on the finite subset**: `dom ν(l) ⊆ dom ν(l')` and a hit at
`j(ν(l))` give a hit at `j(ν(l'))`. -/
theorem accepts_code_mono_dom (hθ : TotalIn o.oracle θ) {a l l' : ℕ}
    (hext : ExtensionalDom o θ a) (hll : DomSub o (D.code l) (D.code l'))
    (h : Accepts θ a (D.code l)) : Accepts θ a (D.code l') :=
  accepts_of_domSub hθ hext hll h

/-- **Corollary 43.5, the uniform reverse transformation**: from a code `l` with
`dom ν(l) ⊆ W_e` and a hit `t` at `j(ν(l))`, the extension witness transformation terminates, and
the second component of every output is a hit at `e`. -/
theorem extendWitness_spec_dom (hθ : TotalIn o.oracle θ) {a l e t : ℕ}
    (hext : ExtensionalDom o θ a) (hl : DomSub o (D.code l) e)
    (ht : StageHit θ a (D.code l) t) :
    (∃ y, D.ExtendWitness hθ (Nat.pair (Nat.pair a (Nat.pair l e)) t) y) ∧
      ∀ y, D.ExtendWitness hθ (Nat.pair (Nat.pair a (Nat.pair l e)) t) y →
        StageHit θ a e (sndN y) := by
  have k := switchWitness_spec_dom hθ hext hl ht
  unfold ExtendWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  exact ⟨k.1, fun y hy => (k.2 y hy).2⟩

/-- **Corollary 43.5 for a `Σ`-predicate saturated along the enumeration, on global indices and
parameter names**: it holds at `(e, a)` exactly when it holds at `(j(ν(l)), a)` for a finite
subset `dom ν(l) ⊆ W_e`. -/
theorem factors_iff_exists_code_dom
    {K : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)}
    (hK : Admissible truthRepresentation (sigmaTruth.{0, v} p) K)
    (hs : Saturated (subsetsCover.{v} R) K) (a e : ℕ) :
    K.Factors (lift (numPt.{v} p e) (numPt p a)) ↔
      ∃ l, DomSub o (D.code l) e ∧ K.Factors (lift (numPt.{v} p (D.code l)) (numPt p a)) := by
  obtain ⟨θ, hθ, hθK⟩ := exists_stagedSemidecision R hK
  rw [← hθK, D.accepts_iff_exists_code_dom hθ (extensionalDom_of_saturated R hs hθK a)]
  simp only [hθK]

end CodeData

end Relative

end EffectiveDomainTheory
