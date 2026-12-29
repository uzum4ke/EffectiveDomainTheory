import EffectiveDomainTheory.PartialFunctions.Guarded.ComputationBases
import EffectiveDomainTheory.PartialFunctions.Guarded.CausalParameters
import EffectiveDomainTheory.DomainTheory.EndpointIdeals

/-!
# Rice–Shapiro at a finite stage (§36.4, Theorem 36.10)

Let `X` be a computation object with generating poset `K_X`, and let `U : Hist X → Hist Σ` be a
causal observation, with parameters in `Z`. The value `U(x)_n` is the last output on the prefix
`x_{≤n}`. Stages, prefixes and parameters are generalized elements, so every statement is uniform
in `n`.

* `NumeralObject.IsPersistent`: persistence of a predicate on prefixes under one further entry,
  and `NumeralObject.IsPersistent.takes`: then it persists under every extension.
* `ComputationBasis.timed_riceShapiro`: **(36.1)**
  `U(x)_n ⇔ ∃ g : C_n K_X. g ≤ x_{≤n} ∧ S_n(g)` with `S_n(g) = U(g)_n`, on prefixes, and
  `ComputationBasis.timed_riceShapiro_history` on histories.
* `ComputationBasis.IsFiniteTest`: the uniformly semidecidable upper predicates `S_n` on finite
  prefixes for which `S_n(g)` implies `S_{n+1}(g, h)` whenever `g_n ≤ h`.
* `ComputationBasis.finiteTestEquiv`: **Theorem 36.10**, restriction is a bijection of the causal
  observations with these predicates; it is natural in parameters
  (`ComputationBasis.finiteTests_reparam`), hence internal.
* `InverseDiagram.observed_increasing`: the truth values `U(x)_n` increase with `n`.
* `ComputationBasis.semanticTest_iff`: on the prefixes of the semantic completion the tests
  `g ≤ x_{≤n}` are truth values in `Ω`; on the prefixes of `X` they are those in `Σ`
  (`ComputationBasis.basicBelow_admissible`). `NumeralObject.top_relates_iff`: on the truth-value
  factor `1 ≤ p` is `p` itself.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis OmegaFunctor
open NumeralObject InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z Z' Γ : C} {𝒩 : NumeralObject C}

/-! ## Persistence under extension -/

namespace NumeralObject

variable {K : OmegaCat ρ}

/-- **Persistence**: a test which holds at `g` holds at every extension `(g, h)` of `g` by one
entry `h ≥ g_n`. -/
def IsPersistent (R : Subobject (𝒩.Prefix K ⊗ Z)) : Prop :=
  ∀ ⦃T : C⦄ (g g' : T ⟶ 𝒩.Prefix K) (z : T ⟶ Z), Takes g' (g ≫ 𝒩.len K) g →
    g' ≫ 𝒩.len K = (g ≫ 𝒩.len K) ≫ 𝒩.succ → R.Factors (lift g z) → R.Factors (lift g' z)

/-- A persistent test persists under every extension, by induction on the length. -/
theorem IsPersistent.takes {R : Subobject (𝒩.Prefix K ⊗ Z)} (hR : IsPersistent R)
    {g g' : T ⟶ 𝒩.Prefix K} {z : T ⟶ Z} (h : Takes g' (g ≫ 𝒩.len K) g)
    (hg : R.Factors (lift g z)) : R.Factors (lift g' z) := by
  let cut : 𝒩.N ⊗ T ⟶ 𝒩.Prefix K := lift (fst _ _) (snd _ _ ≫ g') ≫ 𝒩.cutPrefix K
  let P : Subobject (𝒩.N ⊗ T) := implies ρ (pull (lift (snd _ _ ≫ g ≫ 𝒩.len K) (fst _ _)) 𝒩.le)
    (pull (lift cut (snd _ _ ≫ z)) R)
  have hcut : ∀ {V : C} (n : V ⟶ 𝒩.N) (γ : V ⟶ T),
      lift n γ ≫ cut = lift n (γ ≫ g') ≫ 𝒩.cutPrefix K := fun n γ => by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
  have hP : ∀ {V : C} (n : V ⟶ 𝒩.N) (γ : V ⟶ T), P.Factors (lift n γ) ↔
      ∀ ⦃V' : C⦄ (e : V' ⟶ V), 𝒩.le.Factors (lift ((e ≫ γ) ≫ g ≫ 𝒩.len K) (e ≫ n)) →
        R.Factors (lift (lift (e ≫ n) ((e ≫ γ) ≫ g') ≫ 𝒩.cutPrefix K) ((e ≫ γ) ≫ z)) :=
    fun n γ => by
      rw [holds_implies]
      refine forall_congr' fun V' => forall_congr' fun e => ?_
      rw [holds_pull, holds_pull, comp_lift, comp_lift, comp_lift, lift_snd_assoc, lift_fst,
        hcut, lift_snd_assoc]
  have base : ∀ {V : C} (n : V ⟶ 𝒩.N) (γ : V ⟶ T), n = γ ≫ g ≫ 𝒩.len K →
      R.Factors (lift (lift n (γ ≫ g') ≫ 𝒩.cutPrefix K) (γ ≫ z)) := fun n γ hn => by
    have h₁ : Takes (γ ≫ g') n (γ ≫ g) := by
      rw [hn]
      exact h.comp γ
    rw [(takes_cutPrefix_of_le (γ ≫ g') h₁.le).unique h₁, ← comp_lift]
    exact holds_precomp hg γ
  have key := 𝒩.induction P (fun V γ => (hP _ γ).mpr fun V' e he => ?_)
    (fun V n γ ih => (hP _ γ).mpr fun V' e he => ?_) (g' ≫ 𝒩.len K) (𝟙 T)
  · have k := (hP _ _).mp key (𝟙 T) (by
      rw [Category.id_comp, Category.id_comp, Category.id_comp]
      exact h.le)
    rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
      (takes_cutPrefix_of_le g' (𝒩.le_refl _)).unique (takes_self g')] at k
    exact k
  · refine base _ _ ?_
    rw [𝒩.comp_zeroAt] at he ⊢
    exact (𝒩.eq_zero_of_le_zero ρ he).symm
  · rw [← Category.assoc] at he ⊢
    refine 𝒩.lt_succ_cases ρ ((𝒩.factors_le_iff_lt _ _).mp he) (fun V'' d hd => ?_)
      (fun V'' d hd => ?_)
    · -- the case `len g ≤ n`
      have hd' : 𝒩.le.Factors (lift ((d ≫ e) ≫ γ ≫ g ≫ 𝒩.len K) (d ≫ e ≫ n)) := by
        rw [𝒩.factors_le_iff_lt]
        simpa only [Category.assoc] using hd
      have k := (hP n γ).mp ih (d ≫ e) (by simpa only [Category.assoc] using hd')
      rw [comp_lift, ← Category.assoc d, comp_lift]
      refine le_lt_cases ρ 𝒩 (d ≫ (e ≫ n) ≫ 𝒩.succ) (d ≫ ((e ≫ γ) ≫ g') ≫ 𝒩.len K)
        (fun U c hc => ?_) (fun U c hc => ?_)
      · -- one more entry
        rw [comp_lift, ← Category.assoc c, comp_lift]
        have t₁ := takes_cutPrefix_of_le (c ≫ d ≫ (e ≫ γ) ≫ g') (i := c ≫ d ≫ (e ≫ n) ≫ 𝒩.succ)
          (by simpa only [Category.assoc] using hc)
        have t₂ := takes_cutPrefix_of_le (c ≫ d ≫ (e ≫ γ) ≫ g') (i := c ≫ d ≫ e ≫ n)
          (𝒩.le_trans (𝒩.le_succ (𝒩.le_refl _)) (by simpa only [Category.assoc] using hc))
        have hle : 𝒩.le.Factors (lift (c ≫ d ≫ e ≫ n) (c ≫ d ≫ (e ≫ n) ≫ 𝒩.succ)) := by
          have := 𝒩.le_succ (𝒩.le_refl (c ≫ d ≫ e ≫ n))
          simpa only [Category.assoc] using this
        have t₃ := t₁.through hle t₂
        refine hR _ _ _ (by rwa [t₂.len]) (by
          rw [t₁.len, t₂.len]
          simp only [Category.assoc]) ?_
        have k' := holds_precomp k c
        rw [comp_lift, ← Category.assoc c, comp_lift] at k'
        simpa only [Category.assoc] using k'
      · -- the prefix was already exhausted
        rw [comp_lift, ← Category.assoc c, comp_lift]
        have hc' : 𝒩.le.Factors (lift ((c ≫ d ≫ (e ≫ γ) ≫ g') ≫ 𝒩.len K) (c ≫ d ≫ e ≫ n)) := by
          rw [𝒩.factors_le_iff_lt]
          simpa only [Category.assoc] using hc
        have t₁ := takes_cutPrefix (c ≫ d ≫ (e ≫ γ) ≫ g') (c ≫ d ≫ (e ≫ n) ≫ 𝒩.succ)
        have t₂ := takes_cutPrefix (c ≫ d ≫ (e ≫ γ) ≫ g') (c ≫ d ≫ e ≫ n)
        rw [𝒩.min_of_ge ρ (𝒩.le_trans hc' (by
          have := 𝒩.le_succ (𝒩.le_refl (c ≫ d ≫ e ≫ n))
          simpa only [Category.assoc] using this))] at t₁
        rw [𝒩.min_of_ge ρ hc'] at t₂
        rw [t₁.unique t₂]
        have k' := holds_precomp k c
        rw [comp_lift, ← Category.assoc c, comp_lift] at k'
        simpa only [Category.assoc] using k'
    · -- the case `len g = n + 1`
      rw [comp_lift, ← Category.assoc d, comp_lift]
      have k := base (d ≫ (e ≫ n) ≫ 𝒩.succ) (d ≫ e ≫ γ) (by
        simpa only [Category.assoc] using hd.symm)
      simpa only [Category.assoc] using k

end NumeralObject

/-! ## Causal observations -/

namespace InverseDiagram

variable {X : OmegaCat ρ}

/-- The value `U(x)_n` of a causal observation, as a predicate in the prefix `x_{≤n}` and the
parameter. -/
def observed (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) : Subobject (𝒩.Prefix X ⊗ Z) :=
  ρ.homEquiv (lastOutput U (fst (𝒩.Prefix X) Z) (snd _ _) ≫ σ.arrow)

theorem holds_observed (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) (w : T ⟶ 𝒩.Prefix X)
    (z : T ⟶ Z) : (observed U).Factors (lift w z) ↔
      Truth.Holds ρ (lastOutput U w z ≫ σ.arrow) := by
  rw [observed, ← Truth.holds_comp, ← Category.assoc]
  refine iff_of_eq (congrArg (fun a => Truth.Holds ρ (a ≫ σ.arrow)) ?_)
  exact (comp_lastOutput _ _ _).trans (by rw [lift_fst, lift_snd])

theorem observed_admissible (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) :
    Admissible ρ σ (observed U) :=
  (SemidecidableUpper.admissible_homEquiv_iff _).mpr (Subobject.factors_comp_arrow _)

/-- **The values increase with the stage**: evidence at a truncation remains evidence. -/
theorem observed_increasing (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ))
    {w w' : T ⟶ 𝒩.Prefix X} {m : T ⟶ 𝒩.N} (h : Takes w m w') (z : T ⟶ Z)
    (hw : (observed U).Factors (lift w' z)) : (observed U).Factors (lift w z) := by
  rw [holds_observed] at hw ⊢
  have k := (Endpoint.sigma_relates _ _).mp (lastOutput_mono (A := U) (x := z) h) (𝟙 T)
  rw [Category.id_comp, Category.id_comp] at k
  exact k hw

/-- A `Σ`-predicate on prefixes which persists under extension is the value of a unique causal
observation. -/
theorem exists_observed {P : Subobject (𝒩.Prefix X ⊗ Z)} (hP : Admissible ρ σ P)
    (h : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix X) (m : T ⟶ 𝒩.N) (z : T ⟶ Z), Takes w m w' →
      P.Factors (lift w' z) → P.Factors (lift w z)) :
    ∃ U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ), observed U = P := by
  have hσ : σ.Factors (Truth.name ρ P) := by
    rw [← SemidecidableUpper.admissible_homEquiv_iff]
    exact (ρ.homEquiv.apply_symm_apply P).symm ▸ hP
  have e : ∀ {S : C} (w : S ⟶ 𝒩.Prefix X) (z : S ⟶ Z),
      Truth.Holds ρ ((lift w z ≫ σ.factorThru _ hσ) ≫ σ.arrow) ↔ P.Factors (lift w z) :=
    fun w z => by rw [Category.assoc, Subobject.factorThru_arrow, Truth.holds_name]
  let f : 𝒩.Prefix X ⊗ Z ⟶ (SemidecidableUpper.sigma ρ σ).carrier := σ.factorThru _ hσ
  have hf : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix X) (m : T ⟶ 𝒩.N) (z : T ⟶ Z), Takes w m w' →
      (SemidecidableUpper.sigma ρ σ).relates (lift w' z ≫ f) (lift w z ≫ f) :=
    fun T w w' m z t => (Endpoint.sigma_relates _ _).mpr fun S d hd => by
      rw [← Category.assoc, ← Category.assoc, comp_lift] at hd ⊢
      exact (e _ _).mpr (h _ _ _ _ (t.comp d) ((e _ _).mp hd))
  refine ⟨causalOf f hf, eq_of_holds fun T x => ?_⟩
  obtain ⟨w, z, rfl⟩ : ∃ (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z), x = lift w z :=
    ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  rw [holds_observed, lastOutput_causalOf]
  exact e w z

theorem observed_injective {U V : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)}
    (h : observed U = observed V) : U = V :=
  causal_ext fun T w z => Partial.sigma_ext (ρ := ρ) fun S e => by
    have k := (holds_observed U (e ≫ w) (e ≫ z)).symm.trans
      ((iff_of_eq (congrArg (Subobject.Factors · _) h)).trans (holds_observed V (e ≫ w) (e ≫ z)))
    rw [← comp_lastOutput, ← comp_lastOutput, Category.assoc, Category.assoc] at k
    exact k

theorem observed_reparam (e : Z' ⟶ Z) (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) :
    observed (reparam e U) = pull (𝒩.Prefix X ◁ e) (observed U) := eq_of_holds fun T x => by
  obtain ⟨w, z, rfl⟩ : ∃ (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z'), x = lift w z :=
    ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  rw [holds_observed, holds_pull, lift_whiskerLeft, holds_observed, lastOutput_reparam]

end InverseDiagram

/-! ## Theorem 36.10 -/

namespace ComputationBasis

variable {X : OmegaCat ρ} (β : ComputationBasis σ 𝒩 X) (hM : ModelPrinciples ρ σ 𝒩)

/-- **The finite tests of Theorem 36.10**: uniformly semidecidable upper predicates `S_n` on
finite prefixes, for which `S_n(g)` implies `S_{n+1}(g, h)` whenever `g_n ≤ h`. -/
structure IsFiniteTest (R : Subobject (𝒩.Prefix β.gens ⊗ Z)) : Prop where
  /-- The predicates are `Σ`-classified, uniformly in the length. -/
  admissible : Admissible ρ σ R
  /-- They are upper. -/
  upper : ∀ ⦃T : C⦄ (g g' : T ⟶ 𝒩.Prefix β.gens) (z : T ⟶ Z),
    (𝒩.prefixOrder β.gens).relates g g' → R.Factors (lift g z) → R.Factors (lift g' z)
  /-- They persist under extension by one entry. -/
  persistent : IsPersistent R

/-- **Restriction to finite prefixes**: `S_n(g) = U(g)_n`. -/
def finiteTests (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) :
    Subobject (𝒩.Prefix β.gens ⊗ Z) := pull (𝒩.mapPrefixArrow β.basic ▷ Z) (observed U)

theorem holds_finiteTests (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ))
    (g : T ⟶ 𝒩.Prefix β.gens) (z : T ⟶ Z) : (β.finiteTests U).Factors (lift g z) ↔
      Truth.Holds ρ (lastOutput U (g ≫ 𝒩.mapPrefixArrow β.basic) z ≫ σ.arrow) := by
  rw [finiteTests, holds_pull, lift_whiskerRight, holds_observed]

/-- Restriction is natural in parameters. -/
theorem finiteTests_reparam (e : Z' ⟶ Z) (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) :
    β.finiteTests (reparam e U) = pull (𝒩.Prefix β.gens ◁ e) (β.finiteTests U) :=
  eq_of_holds fun T x => by
    obtain ⟨g, z, rfl⟩ : ∃ (g : T ⟶ 𝒩.Prefix β.gens) (z : T ⟶ Z'), x = lift g z :=
      ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [holds_finiteTests, holds_pull, lift_whiskerLeft, holds_finiteTests, lastOutput_reparam]

section Restriction

variable [HasFiniteCoproducts C]
include hM

/-- **Theorem 36.10, (36.1), on prefixes**: `U(w) ⇔ ∃ g : C_n K_X. ĝ ≤ w ∧ S_n(g)`. -/
theorem timed_riceShapiro (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ))
    (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z) :
    Truth.Holds ρ (lastOutput U w z ≫ σ.arrow) ↔
      Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix β.gens,
        (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
          (β.finiteTests U).Factors (lift g (e ≫ z)) := by
  rw [← holds_observed, β.prefix_test hM (observed_admissible U)]
  simp only [holds_observed, holds_finiteTests]

/-- **Theorem 36.10, (36.1), on histories**:
`U(x)_n ⇔ ∃ g : C_n K_X. g ≤ x_{≤n} ∧ S_n(g)`. -/
theorem timed_riceShapiro_history (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ))
    (x : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    Truth.Holds ρ (term (x ≫ onComplete U) n ≫ σ.arrow) ↔
      Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix β.gens, g ≫ 𝒩.len β.gens = e ≫ n ∧
        (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ upTo x n) ∧
          (β.finiteTests U).Factors (lift g (e ≫ x ≫ familiesBase ρ _)) := by
  rw [term_onComplete, β.timed_riceShapiro hM]
  refine ⟨fun h => h.map fun S e ⟨g, hg, k⟩ => ⟨g, ?_, hg, k⟩,
    fun h => h.map fun S e ⟨g, _, hg, k⟩ => ⟨g, hg, k⟩⟩
  have l := ((β.basicPrefix_relates_iff g _).mp hg).1
  rw [l, Category.assoc, upTo_len]

/-- The restriction of a causal observation is a finite test. -/
theorem finiteTests_isFiniteTest (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) :
    β.IsFiniteTest (β.finiteTests U) where
  admissible := admissible_pullback ρ σ _ (observed_admissible U)
  upper T g g' z h hg := by
    rw [finiteTests, holds_pull, lift_whiskerRight] at hg ⊢
    exact β.prefix_upper hM (observed_admissible U)
      ((β.basicPrefix_fullyFaithful g g').mpr h) z hg
  persistent T g g' z t _ hg := by
    rw [finiteTests, holds_pull, lift_whiskerRight] at hg ⊢
    exact observed_increasing U (t.map β.basic) z hg

omit [HasFiniteCoproducts C] in
/-- **The converse**: every finite test is the restriction of a causal observation, whose value on
`w` is `∃ g. ĝ ≤ w ∧ S_n(g)`. -/
theorem exists_finiteTests {R : Subobject (𝒩.Prefix β.gens ⊗ Z)} (hR : β.IsFiniteTest R) :
    ∃ U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ), β.finiteTests U = R := by
  let P : Subobject (𝒩.Prefix X ⊗ Z) := existsOn (𝒩.Prefix β.gens)
    (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) β.basicBelow ⊓
      pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) R)
  have hP : ∀ {V : C} (w : V ⟶ 𝒩.Prefix X) (z : V ⟶ Z), P.Factors (lift w z) ↔
      Locally V fun S e => ∃ g : S ⟶ 𝒩.Prefix β.gens,
        (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
          R.Factors (lift g (e ≫ z)) := fun w z => by
    rw [holds_existsOn]
    have c : ∀ {S : C} (e : S ⟶ _) (g : S ⟶ 𝒩.Prefix β.gens),
        (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) β.basicBelow ⊓
          pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) R).Factors (lift g (e ≫ lift w z)) ↔
        ((𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
          R.Factors (lift g (e ≫ z))) := fun e g => by
      rw [holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, comp_lift, lift_fst,
        lift_snd_assoc, lift_snd_assoc, lift_fst, lift_snd, holds_basicBelow]
    exact ⟨fun h => h.map fun S e ⟨g, k⟩ => ⟨g, (c e g).mp k⟩,
      fun h => h.map fun S e ⟨g, k⟩ => ⟨g, (c e g).mpr k⟩⟩
  have hσ : Admissible ρ σ P := (isSemidecidableBasis_prefixOrder hM β.data).overt _ _
    (admissible_inf hM.dominance (admissible_pullback ρ σ _ (β.basicBelow_admissible hM))
      (admissible_pullback ρ σ _ hR.admissible))
  obtain ⟨U, hU⟩ := exists_observed hσ fun T w w' m z t h => by
    rw [hP] at h ⊢
    refine h.map fun S e ⟨g, hg, hr⟩ => ?_
    have hg' := (β.basicPrefix_relates_iff g _).mp hg
    have t' := t.comp e
    have hl : 𝒩.le.Factors (lift (g ≫ 𝒩.len β.gens) ((e ≫ w) ≫ 𝒩.len X)) := by
      rw [hg'.1, t'.len]
      exact t'.le
    obtain ⟨g₁, hl₁, ht₁, he₁⟩ := exists_extend g _ hl
    refine ⟨g₁, (β.basicPrefix_relates_iff g₁ _).mpr ⟨hl₁, fun V d i => ?_⟩,
      hR.persistent.takes ht₁ hr⟩
    rw [he₁ d i]
    refine X.trans (hg'.2 d i) ?_
    rw [(t'.comp d).entry_eq i]
    exact entry_mono _ (𝒩.min_le_left ρ _ _)
  refine ⟨U, eq_of_holds fun T x => ?_⟩
  obtain ⟨g, z, rfl⟩ : ∃ (g : T ⟶ 𝒩.Prefix β.gens) (z : T ⟶ Z), x = lift g z :=
    ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  rw [finiteTests, holds_pull, lift_whiskerRight, hU, hP]
  constructor
  · rintro ⟨S, q, hq, g', hg', hr⟩
    refine holds_of_cover q ?_
    rw [comp_lift]
    refine hR.upper _ _ _ ((β.basicPrefix_fullyFaithful _ _).mp ?_) hr
    rwa [Category.assoc]
  · intro h
    refine Locally.here ⟨g, ?_, by rwa [Category.id_comp]⟩
    rw [Category.id_comp]
    exact (𝒩.prefixOrder X).refl _

theorem finiteTests_injective {U V : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)}
    (h : β.finiteTests U = β.finiteTests V) : U = V := by
  refine observed_injective (eq_of_holds fun T x => ?_)
  obtain ⟨w, z, rfl⟩ : ∃ (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z), x = lift w z :=
    ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  rw [holds_observed, holds_observed, β.timed_riceShapiro hM, β.timed_riceShapiro hM, h]

variable (Z) in
/-- **Theorem 36.10 (Rice–Shapiro at a finite stage).** Restriction to finite prefixes is a
bijection of the causal observations `Hist X → Hist Σ` with the uniformly semidecidable upper
predicates on finite prefixes which persist under extension. It holds with parameters in every
`Z`, naturally by `ComputationBasis.finiteTests_reparam`. -/
def finiteTestEquiv : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ) ≃
    {R : Subobject (𝒩.Prefix β.gens ⊗ Z) // β.IsFiniteTest R} :=
  Equiv.ofBijective (fun U => ⟨β.finiteTests U, β.finiteTests_isFiniteTest hM U⟩)
    ⟨fun _ _ h => β.finiteTests_injective hM (congrArg Subtype.val h),
      fun R => (β.exists_finiteTests hM R.property).imp fun _ h => Subtype.ext h⟩

theorem finiteTestEquiv_apply (U : Causal Z 𝒩 X (SemidecidableUpper.sigma ρ σ)) :
    (β.finiteTestEquiv Z hM U).val = β.finiteTests U := rfl

end Restriction

/-! ### The tests on semantic prefixes -/

/-- The test `g ≤ x_{≤n}` on prefixes of the semantic completion, a predicate with values in
`Ω`. -/
def semanticBelow : Subobject (𝒩.Prefix β.gens ⊗ 𝒩.Prefix β.all) :=
  pull (𝒩.mapPrefixArrow (Ideal.yoneda β.gens) ▷ _) (𝒩.prefixOrder β.all).matrix

theorem holds_semanticBelow (g : T ⟶ 𝒩.Prefix β.gens) (w : T ⟶ 𝒩.Prefix β.all) :
    β.semanticBelow.Factors (lift g w) ↔
      (𝒩.prefixOrder β.all).relates (g ≫ 𝒩.mapPrefixArrow (Ideal.yoneda β.gens)) w := by
  rw [semanticBelow, holds_pull, lift_whiskerRight]

/-- On the prefixes of `X` the semantic test is the semidecidable test. -/
theorem semanticTest_iff (g : T ⟶ 𝒩.Prefix β.gens) (w : T ⟶ 𝒩.Prefix X) :
    β.semanticBelow.Factors (lift g (w ≫ 𝒩.mapPrefixArrow β.incl)) ↔
      β.basicBelow.Factors (lift g w) := by
  rw [holds_semanticBelow, holds_basicBelow, ← β.basic_incl, mapPrefixArrow_comp, ← Category.assoc]
  exact ⟨mapPrefix_reflects β.incl fun _ x y => (β.incl_relates x y).mp,
    mapPrefix_relates β.incl⟩

end ComputationBasis

/-- **On the truth-value factor the test `1 ≤ p` is `p` itself.** -/
theorem NumeralObject.top_relates_iff (htop : σ.Factors (Truth.top ρ))
    (p : T ⟶ (SemidecidableUpper.sigma ρ σ).carrier) :
    (SemidecidableUpper.sigma ρ σ).relates (toUnit T ≫ Endpoint.sigmaTop htop) p ↔
      Truth.Holds ρ (p ≫ σ.arrow) := by
  rw [Endpoint.sigma_relates]
  constructor
  · intro h
    have k := h (𝟙 T)
    rw [Category.id_comp, Category.id_comp, Category.assoc, Endpoint.sigmaTop_arrow] at k
    exact k (Truth.holds_top _)
  · intro h S e _
    exact holds_precomp (P := Truth.value ρ) h e

end EffectiveDomainTheory
