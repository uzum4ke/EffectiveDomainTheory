import EffectiveDomainTheory.PartialFunctions.Guarded.ScottDelays
import EffectiveDomainTheory.PartialFunctions.Guarded.TraceComparison

/-!
# Extension before taking suprema (§36.5, Proposition 36.14)

Extension on finite prefixes commutes with guarded feedback itself. Let `X`, `Y` and `D` have bases
of finite data, and let `λ : ▷Hist D → Hist D`, `A : Hist X × Hist D → Hist D` and
`B : Hist X × Hist D → Hist Y`.

* `ComputationBasis.histIncl`: `Hist j_D : Hist D → Hist D'`, for `D' = D^all`.
* `ComputationBasis.semanticDelay`: `λ̂ = \widehat{λ q_D} σ_{D'} : ▷Hist D' → Hist D'`.
* `ComputationBasis.semanticDelay_extends`, `ComputationBasis.semanticDelay_hasScottStages`,
  `ComputationBasis.existsUnique_semanticDelay`: **`λ̂` is the unique extension of `λ` with
  Scott-continuous prefix maps**.
* `ComputationBasis.delayOf_semanticDelay`: `L̂ = λ̂ next`, so extension commutes with truncation.
* `ComputationBasis.pairTimedExtension`: `Â : Hist X' × Hist D' → Hist D'`, the extension of
  Theorem 36.11 with histories of pairs read as pairs of histories; it extends `A`
  (`ComputationBasis.pairTimedExtension_extends`).
* `ComputationBasis.timedExtension_lift`: extension preserves pairing.
* `ComputationBasis.timedExtension_feedback`: `ŷ` is the semantic guarded solution.
* `ComputationBasis.timedExtension_guardedOutput`: **Proposition 36.14**,
  `T̂ = Tr_g^{Hist D'}(⟨B̂, Â⟩(id × λ̂))`.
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
variable {S T Z : C} {𝒩 : NumeralObject C} {X Y D W : OmegaCat ρ} [HasFiniteCoproducts C]

namespace ComputationBasis

variable (β : ComputationBasis σ 𝒩 X) (γ : ComputationBasis σ 𝒩 Y) (δ : ComputationBasis σ 𝒩 D)
variable (κ : ComputationBasis σ 𝒩 W) (hM : ModelPrinciples ρ σ 𝒩)

/-! ## The inclusion of histories -/

variable (Z) in
omit [HasFiniteCoproducts C] in
/-- **`Hist j_D : Hist D → Hist D'`.** -/
def histIncl : Causal Z 𝒩 D δ.all := historyMap _ (isMonotoneOver_fst δ.incl)

omit [HasFiniteCoproducts C] in
theorem outputs_histIncl (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z) :
    outputs (δ.histIncl Z) w z = w ≫ 𝒩.mapPrefixArrow δ.incl := by
  refine prefix_ext (by rw [outputs_len, Category.assoc, mapPrefixArrow_len]) fun S e i _ => ?_
  rw [comp_outputs, histIncl, entry_outputs_historyMap, lift_fst_assoc, ← Category.assoc,
    entry_mapPrefix]

omit [HasFiniteCoproducts C] in
theorem lastOutput_comp_histIncl {P : OmegaCat ρ} (A : Causal Z 𝒩 P D) (w : T ⟶ 𝒩.Prefix P)
    (z : T ⟶ Z) : lastOutput (A ≫ δ.histIncl Z) w z = lastOutput A w z ≫ δ.incl.arrow := by
  rw [lastOutput, outputs_comp, outputs_histIncl, lastOf_mapPrefix, lastOutput]

/-- `Â` extends `A`. -/
theorem histIncl_timedExtension (A : Causal Z 𝒩 X Y) :
    β.histIncl Z ≫ β.timedExtension γ hM A = A ≫ γ.histIncl Z :=
  β.incl_timedExtension γ hM A _ _

/-- A map with Scott-continuous prefix maps which extends `A` is `Â`. -/
theorem eq_timedExtension {A : Causal Z 𝒩 X Y} {B : Causal Z 𝒩 β.all γ.all}
    (hB : HasScottPrefixes B) (h : β.histIncl Z ≫ B = A ≫ γ.histIncl Z) :
    B = β.timedExtension γ hM A := by
  refine β.timedExtension_unique γ hM A hB fun T w z => ?_
  have k : lastOutput (β.histIncl Z ≫ B) w z = lastOutput (A ≫ γ.histIncl Z) w z := by rw [h]
  rw [lastOutput, lastOutput, outputs_comp, outputs_comp, outputs_histIncl, outputs_histIncl] at k
  rw [lastOutput, k, lastOutput]
  exact lastOf_mapPrefix _ _

/-! ## The least element of the completion -/

omit [HasFiniteCoproducts C] in
/-- The least element of `D'`, which is the image of the least element of `D`. -/
theorem leastAll_le ⦃T : C⦄ (I : T ⟶ δ.all.carrier) :
    δ.all.relates (toUnit T ≫ δ.leastPoint ≫ δ.incl.arrow) I := by
  have k := δ.semanticLeast_le (𝟙 T) I
  rwa [Category.id_comp] at k

/-- **`σ_{D'}` commutes with the inclusion**, since `j_D` preserves the least element. -/
theorem prepend_histIncl : laterMap ρ (δ.histIncl Z) ≫ prepend Z 𝒩 δ.leastAll_le =
    prepend Z 𝒩 δ.leastPoint_le ≫ δ.histIncl Z :=
  prepend_historyMap _ _ δ.leastPoint_le δ.leastAll_le fun T z => by
    rw [lift_fst_assoc, Category.assoc]

/-- **`q_{D'}` commutes with the inclusion.** -/
theorem dropFirst_histIncl : δ.histIncl Z ≫ dropFirst Z 𝒩 δ.all =
    dropFirst Z 𝒩 D ≫ laterMap ρ (δ.histIncl Z) := dropFirst_historyMap _ _

/-! ## The extended delay -/

variable (l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 Y)

/-- **`λ̂ = \widehat{λ q_D} σ_{D'}`.** -/
def semanticDelay : later ρ (historyDiagram Z 𝒩 δ.all) ⟶ historyDiagram Z 𝒩 γ.all :=
  prepend Z 𝒩 δ.leastAll_le ≫ δ.timedExtension γ hM (dropFirst Z 𝒩 D ≫ l)

/-- **`λ̂` extends `λ`.** -/
theorem semanticDelay_extends :
    laterMap ρ (δ.histIncl Z) ≫ semanticDelay γ δ hM l = l ≫ γ.histIncl Z := by
  rw [semanticDelay, ← Category.assoc, prepend_histIncl, Category.assoc, histIncl_timedExtension,
    Category.assoc, prepend_dropFirst_assoc]

/-- **`λ̂` has Scott-continuous prefix maps.** -/
theorem semanticDelay_hasScottStages : HasScottStages (semanticDelay γ δ hM l) :=
  (δ.timedExtension_hasScottPrefixes γ hM _).prepend δ.leastAll_le

/-- **Uniqueness of `λ̂`**: `ℓ q_{D'} = \widehat{λ q_D}` for every extension `ℓ` with
Scott-continuous prefix maps, and `q_{D'} σ_{D'} = id`. -/
theorem semanticDelay_unique {ℓ : later ρ (historyDiagram Z 𝒩 δ.all) ⟶ historyDiagram Z 𝒩 γ.all}
    (hℓ : HasScottStages ℓ) (h : laterMap ρ (δ.histIncl Z) ≫ ℓ = l ≫ γ.histIncl Z) :
    ℓ = semanticDelay γ δ hM l := by
  have k : dropFirst Z 𝒩 δ.all ≫ ℓ = δ.timedExtension γ hM (dropFirst Z 𝒩 D ≫ l) :=
    δ.eq_timedExtension γ hM hℓ.dropFirst (by
      rw [← Category.assoc, dropFirst_histIncl, Category.assoc, h, Category.assoc])
  rw [semanticDelay, ← k, prepend_dropFirst_assoc]

include hM in
/-- **`λ` has a unique extension `λ̂` with Scott-continuous prefix maps.** -/
theorem existsUnique_semanticDelay :
    ∃! ℓ : later ρ (historyDiagram Z 𝒩 δ.all) ⟶ historyDiagram Z 𝒩 γ.all,
      HasScottStages ℓ ∧ laterMap ρ (δ.histIncl Z) ≫ ℓ = l ≫ γ.histIncl Z :=
  ⟨semanticDelay γ δ hM l, ⟨semanticDelay_hasScottStages γ δ hM l,
    semanticDelay_extends γ δ hM l⟩, fun _ h => semanticDelay_unique γ δ hM l h.1 h.2⟩

/-! ## Truncation -/

/-- The extension of `σ_D next` is `σ_{D'} next`. -/
theorem timedExtension_prepend :
    δ.timedExtension δ hM (delayOf (prepend Z 𝒩 δ.leastPoint_le)) =
      delayOf (prepend Z 𝒩 δ.leastAll_le) := by
  refine causal_ext fun T w z => ?_
  refine 𝒩.hom_ext_on ρ (w ≫ 𝒩.len δ.all) (fun S e he => ?_) fun S e n hn => ?_
  · rw [← Category.assoc] at he
    rw [comp_lastOutput, comp_lastOutput, lastOutput_delay_prepend_zero _ _ _ he]
    refine Ideal.ext _ fun V d b => ?_
    have hr : Ideal.Mem δ.gens b (d ≫ toUnit S ≫ δ.leastPoint ≫ δ.incl.arrow) ↔
        D.relates (b ≫ δ.basic.arrow) (toUnit V ≫ δ.leastPoint) := by
      have k := δ.yoneda_incl_relates b (toUnit V ≫ δ.leastPoint)
      rwa [Category.assoc, ← toUnit_unique (d ≫ toUnit S) (toUnit V), Category.assoc,
        toUnit_unique (d ≫ toUnit S) (toUnit V)] at k
    rw [comp_lastOutput]
    refine (δ.mem_timedExtension δ hM _ _ _ _).trans (Iff.trans ?_ hr.symm)
    have hl : ∀ {U : C} (c : U ⟶ V) (g : U ⟶ 𝒩.Prefix δ.gens),
        (𝒩.prefixOrder δ.all).relates (finitePrefix g) (c ≫ d ≫ e ≫ w) →
          lastOutput (delayOf (prepend Z 𝒩 δ.leastPoint_le)) (g ≫ 𝒩.mapPrefixArrow δ.basic)
            (c ≫ d ≫ e ≫ z) = toUnit U ≫ δ.leastPoint := fun c g hg => by
      refine lastOutput_delay_prepend_zero _ _ _ ?_
      have k := len_of_relates hg
      rw [finitePrefix_len] at k
      rw [Category.assoc, mapPrefixArrow_len, k, Category.assoc, Category.assoc, he, comp_zeroAt,
        comp_zeroAt]
    constructor
    · intro ⟨U, c, hc, g, hg, k⟩
      have := hc
      rw [hl c g hg] at k
      refine D.reflect c ?_
      rwa [← Category.assoc, ← Category.assoc, toUnit_unique (c ≫ toUnit V) (toUnit U)]
    · intro k
      refine (exists_finitePrefix δ.least_le (d ≫ e ≫ w)).map fun U c ⟨g, hg⟩ => ⟨g, hg, ?_⟩
      rw [hl c g hg]
      have k' := D.reindex c k
      rwa [← Category.assoc, ← Category.assoc, toUnit_unique (c ≫ toUnit V) (toUnit U)] at k'
  · rw [← Category.assoc] at hn
    rw [comp_lastOutput, comp_lastOutput, lastOutput_delay_prepend_succ _ _ _ hn]
    refine Ideal.ext _ fun V d b => ?_
    have hd : (d ≫ e ≫ w) ≫ 𝒩.len δ.all = (d ≫ n) ≫ 𝒩.succ := by
      rw [Category.assoc, hn, Category.assoc]
    have hl : ∀ {U : C} (c : U ⟶ V) (g : U ⟶ 𝒩.Prefix δ.gens),
        (𝒩.prefixOrder δ.all).relates (finitePrefix g) (c ≫ d ≫ e ≫ w) →
          lastOutput (delayOf (prepend Z 𝒩 δ.leastPoint_le)) (g ≫ 𝒩.mapPrefixArrow δ.basic)
            (c ≫ d ≫ e ≫ z) = entry g (c ≫ d ≫ n) ≫ δ.basic.arrow := fun c g hg => by
      rw [lastOutput_delay_prepend_succ (n := c ≫ d ≫ n), entry_mapPrefix]
      have k := len_of_relates hg
      rw [finitePrefix_len] at k
      rw [Category.assoc, mapPrefixArrow_len, k, Category.assoc c, hd, Category.assoc c]
    rw [comp_lastOutput, comp_entry]
    refine (δ.mem_timedExtension δ hM _ _ _ _).trans ⟨?_, fun hb => ?_⟩
    · intro ⟨U, c, hc, g, hg, k⟩
      have := hc
      rw [hl c g hg, basic_fullyFaithful] at k
      refine Ideal.mem_reflect _ c (Ideal.lower _ k ?_)
      have k' := ((finitePrefix_relates g _).mp hg).2 (𝟙 U) (c ≫ d ≫ n)
      rw [Category.id_comp, Category.id_comp] at k'
      rwa [comp_entry]
    · have t := takes_cutPrefix_of_le (d ≫ e ≫ w) (i := d ≫ n) (by
        rw [hd]
        exact 𝒩.le_succ (𝒩.le_refl _))
      have hw := (HasScottPrefixes.id (K := δ.gens) (Z := Z) (𝒩 := 𝒩)).isFinitary δ.least_le
      refine (hw.witness (lift (d ≫ n) (d ≫ e ≫ w) ≫ 𝒩.cutPrefix δ.all) (d ≫ e ≫ z) b (by
        rw [lastOutput, outputs_id, t.last]
        exact hb)).map fun U c ⟨g, hg, k⟩ => ?_
      obtain ⟨g', tg, hn', hg'⟩ := exists_extend_below (t.comp c) hg
      refine ⟨g', hg', ?_⟩
      rw [hl c g' hg', basic_fullyFaithful]
      rw [lastOutput, outputs_id] at k
      have k₂ : lastOf (finitePrefix g) = lastOf g ≫ (Ideal.yoneda δ.gens).arrow :=
        lastOf_mapPrefix _ _
      rw [k₂] at k
      have k₃ := (Ideal.mem_yoneda ..).mp k
      rwa [tg.last, hn'] at k₃

/-- **Extension commutes with truncation: `L̂ = λ̂ next`** for `L = λ next`. -/
theorem delayOf_semanticDelay (l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D) :
    delayOf (semanticDelay δ δ hM l) = δ.timedExtension δ hM (delayOf l) := by
  have h : delayOf l = delayOf (prepend Z 𝒩 δ.leastPoint_le) ≫ dropFirst Z 𝒩 D ≫ l := by
    rw [delayOf, delayOf, Category.assoc, prepend_dropFirst_assoc]
  rw [h, δ.timedExtension_comp δ δ hM, timedExtension_prepend, semanticDelay, delayOf, delayOf,
    Category.assoc]

/-! ## Pairs -/

omit [HasFiniteCoproducts C] in
theorem lastOutput_lift_pair {P Q R : OmegaCat ρ} (f : Causal Z 𝒩 P Q) (g : Causal Z 𝒩 P R)
    (w : T ⟶ 𝒩.Prefix P) (z : T ⟶ Z) :
    lastOutput (lift f g ≫ (historyProductIso Z 𝒩 Q R).inv) w z =
      lift (lastOutput f w z) (lastOutput g w z) := lastValue_lift_pair f g _

omit [HasFiniteCoproducts C] in
variable (Z) in
theorem pairAll_isMonotoneOver : IsMonotoneOver (D := β.all.product δ.all) (E := (β.prod δ).all)
    (fst (β.all.product δ.all).carrier Z ≫ β.pairAll δ) := fun T p q z h => by
  obtain ⟨I, J, rfl⟩ : ∃ (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier), p = lift I J :=
    ⟨p ≫ fst _ _, p ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  obtain ⟨I', J', rfl⟩ : ∃ (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier), q = lift I J :=
    ⟨q ≫ fst _ _, q ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  rw [OmegaCat.product_relates, lift_fst, lift_fst, lift_snd, lift_snd] at h
  rw [lift_fst_assoc, lift_fst_assoc]
  refine (Ideal.relates_iff ..).mpr fun S e b hb => ?_
  rw [← Category.assoc, comp_lift, mem_pairAll] at hb ⊢
  exact ⟨(Ideal.relates_iff ..).mp h.1 e _ hb.1, (Ideal.relates_iff ..).mp h.2 e _ hb.2⟩

variable (Z) in
omit [HasFiniteCoproducts C] in
/-- **`Hist X' × Hist D' → Hist (X × D)'`**: histories of pairs are pairs of histories, and
`F K_X × F K_D ≅ F(K_X × K_D)`. -/
def histPairAll : historyDiagram Z 𝒩 β.all ⊗ historyDiagram Z 𝒩 δ.all ⟶
    historyDiagram Z 𝒩 (β.prod δ).all :=
  (historyProductIso Z 𝒩 β.all δ.all).inv ≫ historyMap _ (β.pairAll_isMonotoneOver Z δ)

/-- **The extension of `B : Hist X × Hist D → Hist Y`** given by Theorem 36.11 for `X × D`. -/
def pairTimedExtension (B : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 Y) :
    historyDiagram Z 𝒩 β.all ⊗ historyDiagram Z 𝒩 δ.all ⟶ historyDiagram Z 𝒩 γ.all :=
  β.histPairAll Z δ ≫ (β.prod δ).timedExtension γ hM ((historyProductIso Z 𝒩 X D).hom ≫ B)

omit [HasFiniteCoproducts C] in
/-- The last output of a pair of maps into the completions. -/
theorem lastOutput_histPairAll {P : OmegaCat ρ} (f : Causal Z 𝒩 P β.all) (g : Causal Z 𝒩 P δ.all)
    (w : T ⟶ 𝒩.Prefix P) (z : T ⟶ Z) : lastOutput (lift f g ≫ β.histPairAll Z δ) w z =
      lift (lastOutput f w z) (lastOutput g w z) ≫ β.pairAll δ := by
  rw [histPairAll, ← Category.assoc, lastOutput, outputs_comp]
  refine (lastOutput_historyMap _ _ _ z).trans ?_
  rw [lift_fst_assoc]
  exact congrArg (· ≫ β.pairAll δ) (lastOutput_lift_pair f g w z)

/-- **Extension preserves pairing**: the projections of an extended pair extend the respective
components. -/
theorem timedExtension_lift (f : Causal Z 𝒩 W X) (g : Causal Z 𝒩 W D) :
    κ.timedExtension (β.prod δ) hM (lift f g ≫ (historyProductIso Z 𝒩 X D).inv) =
      lift (κ.timedExtension β hM f) (κ.timedExtension δ hM g) ≫ β.histPairAll Z δ := by
  refine causal_ext fun T w z => Ideal.ext _ fun S e p => ?_
  rw [comp_lastOutput, comp_lastOutput, lastOutput_histPairAll, mem_pairAll, mem_timedExtension]
  have hp : ∀ {V : C} (d : V ⟶ S) (h : V ⟶ 𝒩.Prefix κ.gens),
      (X.product D).relates ((d ≫ p) ≫ (β.prod δ).basic.arrow)
          (lastOutput (lift f g ≫ (historyProductIso Z 𝒩 X D).inv)
            (h ≫ 𝒩.mapPrefixArrow κ.basic) (d ≫ e ≫ z)) ↔
        X.relates ((d ≫ p ≫ fst _ _) ≫ β.basic.arrow)
            (lastOutput f (h ≫ 𝒩.mapPrefixArrow κ.basic) (d ≫ e ≫ z)) ∧
          D.relates ((d ≫ p ≫ snd _ _) ≫ δ.basic.arrow)
            (lastOutput g (h ≫ 𝒩.mapPrefixArrow κ.basic) (d ≫ e ≫ z)) := fun d h => by
    rw [lastOutput_lift_pair, prod_basic, OmegaCat.product_relates, lift_fst, lift_snd, lift_fst,
      lift_snd, Category.assoc d p, Category.assoc d p]
  constructor
  · intro h
    exact ⟨(κ.mem_timedExtension β hM _ _ _ _).mpr
        (h.map fun V d ⟨h, hh, k⟩ => ⟨h, hh, ((hp d h).mp k).1⟩),
      (κ.mem_timedExtension δ hM _ _ _ _).mpr
        (h.map fun V d ⟨h, hh, k⟩ => ⟨h, hh, ((hp d h).mp k).2⟩)⟩
  · intro ⟨h₁, h₂⟩
    -- the two finite witnesses have a common upper bound below `w`
    refine ((κ.mem_timedExtension β hM _ _ _ _).mp h₁).bind fun V d ⟨u, hu, k₁⟩ => ?_
    have h₂' := Ideal.mem_reindex _ h₂ d
    rw [comp_lastOutput] at h₂'
    refine ((κ.mem_timedExtension δ hM _ _ _ _).mp h₂').bind fun V' d' ⟨u', hu', k₂⟩ => ?_
    have hu₁ := (𝒩.prefixOrder κ.all).reindex d' hu
    have hu₂ : (𝒩.prefixOrder κ.all).relates (finitePrefix (d' ≫ u)) (d' ≫ d ≫ e ≫ w) := by
      rwa [finitePrefix, Category.assoc]
    refine (finitePrefix_directed κ.least_le hu₂ hu').map fun U c ⟨t, ht, l₁, l₂⟩ =>
      ⟨t, by simpa only [Category.assoc] using ht, ?_⟩
    have m₁ := κ.lastOutput_relates β hM f (mapPrefix_relates κ.basic l₁) (c ≫ d' ≫ d ≫ e ≫ z)
    have m₂ := κ.lastOutput_relates δ hM g (mapPrefix_relates κ.basic l₂) (c ≫ d' ≫ d ≫ e ≫ z)
    have n₁ := X.reindex (c ≫ d') k₁
    have n₂ := D.reindex c k₂
    rw [comp_lastOutput] at n₁ n₂
    simp only [Category.assoc] at m₁ m₂ n₁ n₂
    have k := (hp (c ≫ d' ≫ d) t).mpr ⟨by
      simpa only [Category.assoc] using X.trans n₁ m₁, by
      simpa only [Category.assoc] using D.trans n₂ m₂⟩
    simpa only [Category.assoc] using k

/-- Extension commutes with composition after a pair. -/
theorem timedExtension_lift_comp (f : Causal Z 𝒩 W X) (g : Causal Z 𝒩 W D)
    (B : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 Y) :
    κ.timedExtension γ hM (lift f g ≫ B) =
      lift (κ.timedExtension β hM f) (κ.timedExtension δ hM g) ≫ β.pairTimedExtension γ δ hM B := by
  have h : lift f g ≫ B = (lift f g ≫ (historyProductIso Z 𝒩 X D).inv) ≫
      (historyProductIso Z 𝒩 X D).hom ≫ B := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h, κ.timedExtension_comp (β.prod δ) γ hM, timedExtension_lift, pairTimedExtension,
    Category.assoc]

/-- `B̂` extends `B`. -/
theorem pairTimedExtension_extends
    (B : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 Y) :
    (β.histIncl Z ⊗ₘ δ.histIncl Z) ≫ β.pairTimedExtension γ δ hM B = B ≫ γ.histIncl Z := by
  have h : (historyProductIso Z 𝒩 X D).hom ≫ (β.histIncl Z ⊗ₘ δ.histIncl Z) ≫ β.histPairAll Z δ =
      (β.prod δ).histIncl Z := by
    have e : (historyProductIso Z 𝒩 X D).hom ≫ (β.histIncl Z ⊗ₘ δ.histIncl Z) =
        lift (firstHistory Z 𝒩 X D ≫ β.histIncl Z) (secondHistory Z 𝒩 X D ≫ δ.histIncl Z) :=
      lift_map _ _ _ _
    rw [← Category.assoc, e]
    refine causal_ext fun T w z => ?_
    have hw : lastOf w = lift (lastOf w ≫ fst X.carrier D.carrier) (lastOf w ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd]
      exact (Category.comp_id _).symm
    have k : lastOutput ((β.prod δ).histIncl Z) w z = lastOf w ≫ (β.prod δ).incl.arrow := by
      rw [lastOutput, outputs_histIncl, lastOf_mapPrefix]
    rw [k, lastOutput_histPairAll, lastOutput_comp_histIncl, lastOutput_comp_histIncl,
      lastOutput_firstHistory, lastOutput_secondHistory]
    exact ((congrArg (· ≫ (β.prod δ).incl.arrow) hw).trans (β.prod_incl δ _ _)).symm
  rw [pairTimedExtension, ← Category.assoc, ← cancel_epi (historyProductIso Z 𝒩 X D).hom,
    ← Category.assoc, h, histIncl_timedExtension, Category.assoc]

/-! ## The guarded solution -/

variable (l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D)
variable (A : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 D)
variable (B : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 Y)

/-- **`ŷ = Â⟨id, λ̂ next ŷ⟩`**, so the extension of the guarded solution is the semantic guarded
solution. -/
theorem timedExtension_feedback : β.timedExtension δ hM (feedback l A) =
    feedback (semanticDelay δ δ hM l) (β.pairTimedExtension δ δ hM A) := by
  refine feedback_unique _ _ ?_
  have k := congrArg (β.timedExtension δ hM) (feedback_equation l A)
  rw [β.timedExtension_lift_comp δ δ β hM, timedExtension_id, β.timedExtension_comp δ δ hM] at k
  rw [delayOf_semanticDelay]
  exact k

/-- **Proposition 36.14.** Extension on finite prefixes commutes with guarded feedback:
`T̂ = Tr_g^{Hist D'}(⟨B̂, Â⟩(id × λ̂))` for `T = Tr_g^{Hist D}(⟨B, A⟩(id × λ))`. -/
theorem timedExtension_guardedOutput : β.timedExtension γ hM (guardedOutput l A B) =
    guardedOutput (semanticDelay δ δ hM l) (β.pairTimedExtension δ δ hM A)
      (β.pairTimedExtension γ δ hM B) := by
  rw [guardedOutput_eq, guardedOutput_eq, β.timedExtension_lift_comp γ δ β hM, timedExtension_id,
    β.timedExtension_comp δ δ hM, timedExtension_feedback, delayOf_semanticDelay]

end ComputationBasis

end EffectiveDomainTheory
