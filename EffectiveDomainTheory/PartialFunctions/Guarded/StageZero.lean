import EffectiveDomainTheory.PartialFunctions.Guarded.TimedExtension
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedLeast

/-!
# The extension of ambient maps at stage zero (§36.4, Theorem 36.11)

Let `X` and `Y` be computation objects with generating posets `K_X` and `K_Y`. A prefix of length
zero is one element, so Theorem 36.11 at stage zero extends an ambient map `G : X → Y`, possibly
with a parameter, to the semantic completions.

* `ComputationBasis.isDomain`, `ComputationBasis.isMonotoneOver`: a computation object is a domain
  and every ambient map between computation objects is monotone.
* `ComputationBasis.stageExtension`: the extension `Ĝ : X^all → Y^all` at stage zero, with
  `ComputationBasis.mem_stageExtension`: `b ≤ Ĝ(x) ⇔ ∃ a ∈ K_X. a ≤ x ∧ b ≤ G(a)`.
* `ComputationBasis.incl_stageExtension`: it extends `G`.
* `ComputationBasis.stageExtension_graph`: the extension of `x ↦ G(x, u(x))` is
  `x ↦ Ĝ(x, û(x))`.
* `ComputationBasis.timedExtension_realizes`: **if `T : Hist X → Hist Y` realizes `H₀ : X → Y`, then
  `T̂` realizes `Ĥ₀`**, that is, `s_{Y'} Φ(T̂) = Ĥ₀ s_{X'}`.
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
variable {S T Z Z' Γ : C} {𝒩 : NumeralObject C} {X Y W : OmegaCat ρ}

/-! ## Suprema of increasing sequences of ideals -/

/-- **The supremum of an increasing sequence of ideals is their union.** -/
theorem Ideal.mem_chainSup {K : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ (Ideal.obj K).carrier}
    (ha : 𝒩.IsIncreasing (Ideal.obj K) a) {s : Γ ⟶ (Ideal.obj K).carrier}
    (hs : 𝒩.IsChainSup (Ideal.obj K) a s) (b : T ⟶ K.carrier) (γ : T ⟶ Γ) :
    Ideal.Mem K b (γ ≫ s) ↔ Locally T fun S e => ∃ n : S ⟶ 𝒩.N,
      Ideal.Mem K (e ≫ b) (lift n (e ≫ γ) ≫ a) := by
  let A : Ideal.Algebra ρ := Ideal.completionMonad.free.obj K
  have ha' : 𝒩.IsIncreasing A.A a := ha
  have e : s = chainIdeal ha ≫ (Ideal.flatten K).arrow :=
    IsChainSup.unique (Ideal.separated K) hs (dcpoSup_isChainSup (D := A) ha')
  rw [e, ← Category.assoc, Ideal.mem_flatten]
  constructor
  · refine fun h => h.bind fun S d ⟨I, hI, hp⟩ => ?_
    rw [← Category.assoc, mem_chainIdeal] at hI
    refine hI.map fun V v ⟨n, hn⟩ => ⟨n, ?_⟩
    have k := (Ideal.relates_iff ..).mp hn (𝟙 V) (v ≫ d ≫ b) (by
      rw [Category.id_comp]
      exact Ideal.mem_reindex _ hp v)
    simpa only [Category.id_comp, Category.assoc] using k
  · refine fun h => h.map fun S d ⟨n, hn⟩ => ⟨lift n (d ≫ γ) ≫ a, ?_, hn⟩
    rw [← Category.assoc]
    exact term_mem_chainIdeal ha n (d ≫ γ)

namespace InverseDiagram

/-- A basic element below the supremum of a history of ideals is below one of its terms. -/
theorem mem_historySup {K : OmegaCat ρ} {s : Complete Z 𝒩 (Ideal.obj K) ⟶ (Ideal.obj K).carrier}
    (hs : IsHistorySup s) (φ : T ⟶ Complete Z 𝒩 (Ideal.obj K)) (b : T ⟶ K.carrier) :
    Ideal.Mem K b (φ ≫ s) ↔ Locally T fun S e => ∃ n : S ⟶ 𝒩.N,
      Ideal.Mem K (e ≫ b) (term (e ≫ φ) n) := by
  have k := Ideal.mem_chainSup (terms_increasing φ) (hs φ) b (𝟙 T)
  rw [Category.id_comp] at k
  simpa only [Category.comp_id, terms_app] using k

/-- Prefixes of histories inherit the termwise order, along a monotone map. -/
theorem mapPrefix_upTo_relates (f : X ⟶ Y) {ψ : T ⟶ Complete Z 𝒩 X} {φ : T ⟶ Complete Z 𝒩 Y}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      Y.relates (term (e ≫ ψ) i ≫ f.arrow) (term (e ≫ φ) i)) (n : T ⟶ 𝒩.N) :
    (𝒩.prefixOrder Y).relates (upTo ψ n ≫ 𝒩.mapPrefixArrow f) (upTo φ n) := by
  have he : ∀ {P : OmegaCat ρ} ⦃S : C⦄ (χ : S ⟶ Complete Z 𝒩 P) (m i : S ⟶ 𝒩.N),
      entry (upTo χ m) i = term χ (lift i m ≫ 𝒩.min ρ) := fun {P} S χ m i => by
    rw [← entry_min (upTo χ m), upTo_len, entry_upTo _ (𝒩.min_le_right ρ i m)]
  refine (𝒩.prefixOrder_relates _ _ _).mpr
    ⟨by rw [Category.assoc, mapPrefixArrow_len, upTo_len, upTo_len], fun S e i => ?_⟩
  rw [← Category.assoc, entry_mapPrefix, comp_upTo, comp_upTo, he, he]
  exact h e _

/-- The last entry of an image prefix. -/
theorem lastOf_mapPrefix (f : X ⟶ Y) (w : T ⟶ 𝒩.Prefix X) :
    lastOf (w ≫ 𝒩.mapPrefixArrow f) = lastOf w ≫ f.arrow := by
  have e : (w ≫ 𝒩.mapPrefixArrow f) ≫ 𝒩.len Y = w ≫ 𝒩.len X := by
    rw [Category.assoc, mapPrefixArrow_len]
  rw [lastOf, e, entry_mapPrefix]

/-- The entries of a one-element prefix. -/
theorem entry_single (x : T ⟶ X.carrier) (i : T ⟶ 𝒩.N) : entry (x ≫ single 𝒩 X) i = x := by
  rw [single, (exists_constPrefix 𝒩 (𝒩.zeroAt X.carrier) (𝟙 X.carrier)).choose_spec.2,
    Category.comp_id]

/-- The last entry of a one-element prefix. -/
theorem lastOf_single (x : T ⟶ X.carrier) : lastOf (x ≫ single 𝒩 X) = x := entry_single x _

/-- The image of a one-element prefix. -/
theorem single_mapPrefix (f : X ⟶ Y) (x : T ⟶ X.carrier) :
    (x ≫ single 𝒩 X) ≫ 𝒩.mapPrefixArrow f = (x ≫ f.arrow) ≫ single 𝒩 Y := by
  have e := eq_single (w := (x ≫ single 𝒩 X) ≫ 𝒩.mapPrefixArrow f) (by
    rw [Category.assoc, mapPrefixArrow_len, single_len])
  rw [e, headOf, entry_mapPrefix]
  exact congrArg (fun t => (t ≫ f.arrow) ≫ single 𝒩 Y) (single_head x)

end InverseDiagram

namespace ComputationBasis

variable (β : ComputationBasis σ 𝒩 X) (γ : ComputationBasis σ 𝒩 Y) (δ : ComputationBasis σ 𝒩 W)
variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩)

include β hM

omit [HasFiniteCoproducts C] in
/-- A computation object has the suprema of increasing sequences. -/
theorem isOmegaCpo : 𝒩.IsOmegaCpo X := (Admitted.isOmegaCpo hM.overt _).of_iso β.iso

/-- **A computation object is a domain.** -/
theorem isDomain : 𝒩.IsDomain X := by
  obtain ⟨ν, hν⟩ := β.data.enumerated
  exact (hM.isDomain_admitted ν β.data.separated β.data.decidable β.data.pointed).of_iso β.iso

include γ in
/-- **Every ambient map between computation objects is monotone.** -/
theorem isMonotoneOver (G : X.carrier ⊗ Z ⟶ Y.carrier) : IsMonotoneOver (D := X) (E := Y) G :=
  fun _ _ _ z h => hM.monotone (β.isOmegaCpo hM) (γ.isDomain hM) G h z

omit [HasFiniteCoproducts C] in
/-- A basic element below the supremum of an increasing sequence is below one of its terms. -/
theorem basic_le_chainSup {a : 𝒩.N ⊗ Γ ⟶ X.carrier} (ha : 𝒩.IsIncreasing X a) {s : Γ ⟶ X.carrier}
    (hs : 𝒩.IsChainSup X a s) (b : T ⟶ β.gens.carrier) (g : T ⟶ Γ) :
    X.relates (b ≫ β.basic.arrow) (g ≫ s) ↔ Locally T fun S e => ∃ n : S ⟶ 𝒩.N,
      X.relates ((e ≫ b) ≫ β.basic.arrow) (lift n (e ≫ g) ≫ a) := by
  have hU : Admissible ρ σ (pull (lift (snd X.carrier β.gens.carrier) (fst _ _)) β.below) :=
    admissible_pullback ρ σ _ (β.below_admissible hM)
  have hh : ∀ ⦃S : C⦄ (x : S ⟶ X.carrier) (c : S ⟶ β.gens.carrier),
      (pull (lift (snd X.carrier β.gens.carrier) (fst _ _)) β.below).Factors (lift x c) ↔
        X.relates (c ≫ β.basic.arrow) x := fun S x c => by
    rw [holds_pull, comp_lift, lift_fst, lift_snd, holds_below]
  have k := hM.sigma_sup_iff (β.isOmegaCpo hM) hU (ha.substitute g) (hs.substitute g) b
  rw [hh] at k
  refine k.trans (iff_of_eq (congrArg (Locally T) (funext fun S => funext fun e => propext ?_)))
  refine exists_congr fun n => ?_
  rw [hh, ← Category.assoc, lift_whiskerLeft]

omit [HasFiniteCoproducts C] in
/-- A basic element below the supremum of a history is below one of its terms. -/
theorem basic_le_sup {s : Complete Z 𝒩 X ⟶ X.carrier} (hs : IsHistorySup s)
    (φ : T ⟶ Complete Z 𝒩 X) (b : T ⟶ β.gens.carrier) :
    X.relates (b ≫ β.basic.arrow) (φ ≫ s) ↔ Locally T fun S e => ∃ n : S ⟶ 𝒩.N,
      X.relates ((e ≫ b) ≫ β.basic.arrow) (term (e ≫ φ) n) := by
  have k := β.basic_le_chainSup hM (terms_increasing φ) (hs φ) b (𝟙 T)
  rw [Category.id_comp] at k
  simpa only [Category.comp_id, terms_app] using k

/-- **The extension `Ĝ : X^all → Y^all` of an ambient map `G : X → Y`**: Theorem 36.11 at stage
zero, where a prefix is one element. The parameter is in `Z`. -/
def stageExtension (G : X.carrier ⊗ Z ⟶ Y.carrier) : β.all.carrier ⊗ Z ⟶ γ.all.carrier :=
  lastOutput (β.timedExtension γ hM (historyMap G (β.isMonotoneOver γ hM G)))
    (fst β.all.carrier Z ≫ single 𝒩 β.all) (snd _ _)

/-- **`b ≤ Ĝ(I) ⇔ ∃ a ∈ I. b ≤ G(a)`.** -/
theorem mem_stageExtension (G : X.carrier ⊗ Z ⟶ Y.carrier) (I : T ⟶ β.all.carrier) (z : T ⟶ Z)
    (b : T ⟶ γ.gens.carrier) :
    Ideal.Mem γ.gens b (lift I z ≫ β.stageExtension γ hM G) ↔ Locally T fun S e =>
      ∃ a : S ⟶ β.gens.carrier, Ideal.Mem β.gens a (e ≫ I) ∧
        Y.relates ((e ≫ b) ≫ γ.basic.arrow) (lift (a ≫ β.basic.arrow) (e ≫ z) ≫ G) := by
  rw [stageExtension, comp_lastOutput, lift_snd, ← Category.assoc, lift_fst, mem_timedExtension]
  constructor
  · refine fun h => h.map fun S e ⟨g, hg, hb⟩ => ⟨lastOf g, ?_, ?_⟩
    · have k := lastOf_relates hg
      rw [lastOf_mapPrefix, ← Category.assoc, lastOf_single] at k
      exact (Ideal.yoneda_relates ..).mp k
    · rwa [lastOutput_historyMap, lastOf_mapPrefix] at hb
  · refine fun h => h.map fun S e ⟨a, ha, hb⟩ => ⟨a ≫ single 𝒩 β.gens, ?_, ?_⟩
    · rw [finitePrefix, single_mapPrefix, ← Category.assoc]
      refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨by rw [single_len, single_len], fun V d i => ?_⟩
      rw [← Category.assoc, ← Category.assoc d (e ≫ I), entry_single, entry_single]
      exact (Ideal.obj _).reindex d ((Ideal.yoneda_relates ..).mpr ha)
    · rwa [lastOutput_historyMap, lastOf_mapPrefix, lastOf_single]

/-- **`Ĝ` extends `G`.** -/
theorem incl_stageExtension (G : X.carrier ⊗ Z ⟶ Y.carrier) (x : T ⟶ X.carrier) (z : T ⟶ Z) :
    lift (x ≫ β.incl.arrow) z ≫ β.stageExtension γ hM G = (lift x z ≫ G) ≫ γ.incl.arrow := by
  rw [stageExtension, comp_lastOutput, lift_snd, ← Category.assoc, lift_fst, ← single_mapPrefix,
    lastOutput_timedExtension, lastOutput_historyMap, lastOf_single]

/-- The finite approximations of a value: `b ≤ G(x) ⇔ ∃ a ≤ x. b ≤ G(a)`. -/
theorem basic_le_iff (G : X.carrier ⊗ Z ⟶ Y.carrier) (x : T ⟶ X.carrier) (z : T ⟶ Z)
    (b : T ⟶ γ.gens.carrier) :
    Y.relates (b ≫ γ.basic.arrow) (lift x z ≫ G) ↔ Locally T fun S e =>
      ∃ a : S ⟶ β.gens.carrier, X.relates (a ≫ β.basic.arrow) (e ≫ x) ∧
        Y.relates ((e ≫ b) ≫ γ.basic.arrow) (lift (a ≫ β.basic.arrow) (e ≫ z) ≫ G) := by
  rw [basic_relates, ← incl_stageExtension β γ hM, mem_stageExtension]
  simp only [← Category.assoc, ← basic_relates]

/-- `Ĝ` is monotone. -/
theorem stageExtension_mono (G : X.carrier ⊗ Z ⟶ Y.carrier) {I J : T ⟶ β.all.carrier}
    (h : β.all.relates I J) (z : T ⟶ Z) :
    γ.all.relates (lift I z ≫ β.stageExtension γ hM G) (lift J z ≫ β.stageExtension γ hM G) := by
  refine (Ideal.relates_iff ..).mpr fun S e b hb => ?_
  rw [← Category.assoc, comp_lift, mem_stageExtension] at hb ⊢
  refine hb.map fun V d ⟨a, ha, hb⟩ => ⟨a, ?_, hb⟩
  have k := (Ideal.relates_iff ..).mp h (d ≫ e) a
  simp only [Category.assoc] at k ha ⊢
  exact k ha

/-- The extension at a parameter depends only on the values on basic elements. -/
theorem stageExtension_congr {G : X.carrier ⊗ Z ⟶ Y.carrier} {G' : X.carrier ⊗ Z' ⟶ Y.carrier}
    (I : T ⟶ β.all.carrier) (z : T ⟶ Z) (z' : T ⟶ Z')
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ β.gens.carrier),
      lift (a ≫ β.basic.arrow) (e ≫ z) ≫ G = lift (a ≫ β.basic.arrow) (e ≫ z') ≫ G') :
    lift I z ≫ β.stageExtension γ hM G = lift I z' ≫ β.stageExtension γ hM G' := by
  refine Ideal.ext _ fun S e b => ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, mem_stageExtension,
    mem_stageExtension]
  refine iff_of_eq (congrArg (Locally S) (funext fun V => funext fun d => propext ?_))
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have k := h (d ≫ e) a
  simp only [Category.assoc] at k ⊢
  rw [k]

/-- The extension of a map which does not depend on `X`. -/
theorem stageExtension_const (c : Z ⟶ Y.carrier) (I : T ⟶ β.all.carrier) (z : T ⟶ Z) :
    lift I z ≫ β.stageExtension γ hM (snd X.carrier Z ≫ c) = z ≫ c ≫ γ.incl.arrow := by
  refine Ideal.ext _ fun S e b => ?_
  have h : Ideal.Mem γ.gens b (e ≫ z ≫ c ≫ γ.incl.arrow) ↔
      Y.relates (b ≫ γ.basic.arrow) (e ≫ z ≫ c) := by
    rw [γ.basic_relates]
    simp only [Category.assoc]
  rw [← Category.assoc, comp_lift, mem_stageExtension, h]
  constructor
  · rintro ⟨V, d, hd, a, _, hb⟩
    have := hd
    refine Y.reflect d ?_
    rw [lift_snd_assoc] at hb
    simpa only [Category.assoc] using hb
  · intro hb
    refine (Ideal.inhabited _ (e ≫ I)).map fun V d ⟨a, ha⟩ => ⟨a, ha, ?_⟩
    rw [lift_snd_assoc]
    simpa only [Category.assoc] using Y.reindex d hb

/-! ## Two arguments -/

omit hM [HasFiniteCoproducts C] in
/-- The basic elements of a product are the pairs of basic elements. -/
theorem prod_basic (p : T ⟶ (β.prod γ).gens.carrier) : p ≫ (β.prod γ).basic.arrow =
    lift ((p ≫ fst β.gens.carrier γ.gens.carrier) ≫ β.basic.arrow)
      ((p ≫ snd β.gens.carrier γ.gens.carrier) ≫ γ.basic.arrow) := by
  have h : (β.prod γ).basic =
      OmegaCat.pair (β.gens.first γ.gens ≫ β.basic) (β.gens.second γ.gens ≫ γ.basic) := by
    have k := IdealSubmonad.unit_productIso (Admitted.hasProducts (ρ := ρ) σ) β.gens γ.gens
    change (Admitted.submonad ρ σ).unit (β.gens.product γ.gens) ≫
      (Admitted.productIso ρ σ _ _).hom ≫ (productCongr β.iso γ.iso).hom = _
    rw [← Category.assoc]
    refine (congrArg (· ≫ (productCongr β.iso γ.iso).hom) k).trans ?_
    refine OmegaCat.product_hom_ext ?_ ?_
    · simp [productCongr, basic]
    · simp [productCongr, basic]
  rw [h]
  refine (comp_lift _ _ _).trans ?_
  rw [arrow_comp, arrow_comp, ← Category.assoc, ← Category.assoc]
  rfl

omit hM [HasFiniteCoproducts C] in
/-- `F K_X × F K_Y → F(K_X × K_Y)`, `(I, J) ↦ I × J`. -/
def pairAll : (β.all.product γ.all).carrier ⟶ (β.prod γ).all.carrier :=
  Ideal.productIdeal β.gens γ.gens

omit hM [HasFiniteCoproducts C] in
theorem mem_pairAll (p : T ⟶ (β.prod γ).gens.carrier) (I : T ⟶ β.all.carrier)
    (J : T ⟶ γ.all.carrier) : Ideal.Mem (β.prod γ).gens p (lift I J ≫ β.pairAll γ) ↔
      Ideal.Mem β.gens (p ≫ fst β.gens.carrier γ.gens.carrier) I ∧
        Ideal.Mem γ.gens (p ≫ snd β.gens.carrier γ.gens.carrier) J :=
  Ideal.mem_productIdeal β.gens γ.gens p I J

omit hM [HasFiniteCoproducts C] in
/-- The inclusion of a product is the product of the inclusions. -/
theorem prod_incl (x : T ⟶ X.carrier) (y : T ⟶ Y.carrier) :
    (lift x y : T ⟶ (X.product Y).carrier) ≫ (β.prod γ).incl.arrow =
      lift (x ≫ β.incl.arrow) (y ≫ γ.incl.arrow) ≫ β.pairAll γ := by
  refine Ideal.ext _ fun S e p => ?_
  have k := β.mem_pairAll γ p (e ≫ x ≫ β.incl.arrow) (e ≫ y ≫ γ.incl.arrow)
  rw [← comp_lift, Category.assoc] at k
  refine Iff.trans ?_ k.symm
  rw [← Category.assoc, yoneda_incl_relates, prod_basic, comp_lift, ← Category.assoc,
    ← Category.assoc, yoneda_incl_relates, yoneda_incl_relates, OmegaCat.product_relates, lift_fst,
    lift_snd, lift_fst, lift_snd]

variable (G : (X.product Y).carrier ⊗ Z ⟶ W.carrier)

/-- **The extension `Ĝ : X^all × Y^all → W^all`** of an ambient map of two arguments, through
`F K_X × F K_Y ≅ F(K_X × K_Y)`. -/
def pairExtension : (β.all.product γ.all).carrier ⊗ Z ⟶ δ.all.carrier :=
  β.pairAll γ ▷ Z ≫ (β.prod γ).stageExtension δ hM G

theorem applyAt_pairExtension (I : T ⟶ β.all.carrier) (J : T ⟶ γ.all.carrier) (z : T ⟶ Z) :
    applyAt (β.pairExtension γ δ hM G) I J z =
      lift (lift I J ≫ β.pairAll γ) z ≫ (β.prod γ).stageExtension δ hM G := by
  rw [applyAt, pairExtension, ← Category.assoc]
  exact congrArg (· ≫ (β.prod γ).stageExtension δ hM G) (lift_whiskerRight ..)

/-- **`b ≤ Ĝ(I, J) ⇔ ∃ a ∈ I. ∃ c ∈ J. b ≤ G(a, c)`.** -/
theorem mem_pairExtension (I : T ⟶ β.all.carrier) (J : T ⟶ γ.all.carrier) (z : T ⟶ Z)
    (b : T ⟶ δ.gens.carrier) :
    Ideal.Mem δ.gens b (applyAt (β.pairExtension γ δ hM G) I J z) ↔ Locally T fun S e =>
      ∃ (a : S ⟶ β.gens.carrier) (c : S ⟶ γ.gens.carrier), Ideal.Mem β.gens a (e ≫ I) ∧
        Ideal.Mem γ.gens c (e ≫ J) ∧ W.relates ((e ≫ b) ≫ δ.basic.arrow)
          (applyAt G (a ≫ β.basic.arrow) (c ≫ γ.basic.arrow) (e ≫ z)) := by
  rw [applyAt_pairExtension]
  refine ((β.prod γ).mem_stageExtension δ hM G (lift I J ≫ β.pairAll γ) z
    b).trans (iff_of_eq (congrArg (Locally T) (funext fun S => funext fun e => propext ?_)))
  constructor
  · rintro ⟨p, hp, hb⟩
    rw [← Category.assoc, comp_lift, mem_pairAll] at hp
    exact ⟨_, _, hp.1, hp.2, by rwa [prod_basic] at hb⟩
  · rintro ⟨a, c, ha, hc, hb⟩
    refine ⟨(lift a c : S ⟶ β.gens.carrier ⊗ γ.gens.carrier), ?_, ?_⟩
    · rw [← Category.assoc, comp_lift, mem_pairAll, lift_fst, lift_snd]
      exact ⟨ha, hc⟩
    · rwa [prod_basic, lift_fst, lift_snd]

/-- **`Ĝ` extends `G`.** -/
theorem incl_pairExtension (x : T ⟶ X.carrier) (y : T ⟶ Y.carrier) (z : T ⟶ Z) :
    applyAt (β.pairExtension γ δ hM G) (x ≫ β.incl.arrow) (y ≫ γ.incl.arrow) z =
      applyAt G x y z ≫ δ.incl.arrow := by
  rw [applyAt_pairExtension, ← prod_incl]
  exact (β.prod γ).incl_stageExtension δ hM G (lift x y) z

/-- The extension at a parameter depends only on the values on basic elements. -/
theorem pairExtension_congr {G' : (X.product Y).carrier ⊗ Z' ⟶ W.carrier} (I : T ⟶ β.all.carrier)
    (J : T ⟶ γ.all.carrier) (z : T ⟶ Z) (z' : T ⟶ Z')
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X.carrier) (y : S ⟶ Y.carrier),
      applyAt G x y (e ≫ z) = applyAt G' x y (e ≫ z')) :
    applyAt (β.pairExtension γ δ hM G) I J z = applyAt (β.pairExtension γ δ hM G') I J z' := by
  rw [applyAt_pairExtension, applyAt_pairExtension]
  refine (β.prod γ).stageExtension_congr δ hM _ z z' fun S e a => ?_
  rw [prod_basic]
  exact h e _ _

include γ δ in
/-- An ambient map of two arguments is monotone in both. -/
theorem applyAt_monotone {x x' : T ⟶ X.carrier} {y y' : T ⟶ Y.carrier} (hx : X.relates x x')
    (hy : Y.relates y y') (z : T ⟶ Z) : W.relates (applyAt G x y z) (applyAt G x' y' z) :=
  (β.prod γ).isMonotoneOver δ hM G _ _ z ((OmegaCat.product_relates _ _).mpr
    ⟨by rwa [lift_fst, lift_fst], by rwa [lift_snd, lift_snd]⟩)

/-- **Graphs.** The extension of `x ↦ G(x, u(x))` is `x ↦ Ĝ(x, û(x))`. -/
theorem stageExtension_graph (u : X.carrier ⊗ Z ⟶ Y.carrier) (I : T ⟶ β.all.carrier) (z : T ⟶ Z) :
    lift I z ≫ β.stageExtension δ hM (applyAt G (fst X.carrier Z) u (snd _ _)) =
      applyAt (β.pairExtension γ δ hM G) I (lift I z ≫ β.stageExtension γ hM u) z := by
  have hg : ∀ ⦃V : C⦄ (x : V ⟶ X.carrier) (c : V ⟶ Z),
      lift x c ≫ applyAt G (fst X.carrier Z) u (snd _ _) = applyAt G x (lift x c ≫ u) c :=
    fun V x c => by rw [comp_applyAt, lift_fst, lift_snd]
  refine Ideal.ext _ fun S e b => ?_
  rw [← Category.assoc, comp_lift, mem_stageExtension, comp_applyAt, ← Category.assoc, comp_lift,
    mem_pairExtension]
  constructor
  · refine fun h => h.bind fun V d ⟨a, ha, hb⟩ => ?_
    rw [hg] at hb
    refine (((β.prod γ).basic_le_iff δ hM G _ _ _).mp hb).map fun U c ⟨p, hp, hb'⟩ => ?_
    rw [prod_basic, comp_lift] at hp
    have hp' := (OmegaCat.product_relates _ _).mp hp
    rw [lift_fst, lift_fst, lift_snd, lift_snd] at hp'
    have h₁ : β.gens.relates (p ≫ fst _ _) (c ≫ a) := by
      rw [← basic_fullyFaithful, Category.assoc c]
      exact hp'.1
    refine ⟨p ≫ fst _ _, p ≫ snd _ _, ?_, ?_, ?_⟩
    · have k := Ideal.lower _ h₁ (Ideal.mem_reindex _ ha c)
      simpa only [Category.assoc] using k
    · rw [← Category.assoc, comp_lift, mem_stageExtension]
      refine Locally.here ⟨c ≫ a, ?_, ?_⟩
      · have k := Ideal.mem_reindex _ ha c
        simpa only [Category.id_comp, Category.assoc] using k
      · have k := hp'.2
        rw [← Category.assoc, comp_lift] at k
        simpa only [Category.id_comp, Category.assoc] using k
    · rw [prod_basic] at hb'
      have e₁ : applyAt G ((p ≫ fst _ _) ≫ β.basic.arrow) ((p ≫ snd _ _) ≫ γ.basic.arrow)
          ((c ≫ d) ≫ e ≫ z) = lift (lift ((p ≫ fst _ _) ≫ β.basic.arrow)
            ((p ≫ snd _ _) ≫ γ.basic.arrow)) ((c ≫ d) ≫ e ≫ z) ≫ G := rfl
      rw [e₁, Category.assoc c d, Category.assoc c d]
      exact hb'
  · refine fun h => h.bind fun V d ⟨a, c, ha, hc, hb⟩ => ?_
    rw [← Category.assoc, comp_lift, mem_stageExtension] at hc
    refine hc.bind fun U f ⟨a', ha', hc'⟩ => ?_
    have ha₁ := Ideal.mem_reindex _ ha f
    rw [← Category.assoc] at ha₁ ha'
    refine (Ideal.directed _ ha₁ ha').map fun U' f' ⟨m, hm, h₁, h₂⟩ => ⟨m, ?_, ?_⟩
    · simpa only [Category.assoc] using hm
    · rw [hg]
      have k := W.reindex (f' ≫ f) hb
      rw [comp_applyAt] at k
      refine W.trans (by simpa only [Category.assoc] using k)
        (β.applyAt_monotone γ δ hM G ?_ ?_ _)
      · have k' := (β.basic_fullyFaithful _ _).mpr h₁
        simpa only [Category.assoc] using k'
      · have k₁ := Y.reindex f' hc'
        have k₂ := β.isMonotoneOver γ hM u _ _ (f' ≫ f ≫ d ≫ e ≫ z)
          ((β.basic_fullyFaithful _ _).mpr h₂)
        rw [← Category.assoc f' _ u, comp_lift] at k₁
        simp only [Category.assoc] at k₁ k₂ ⊢
        exact Y.trans k₁ k₂

/-! ## Causal maps which realize an ambient map -/

variable {sX : Complete Z 𝒩 X ⟶ X.carrier} {sY : Complete Z 𝒩 Y ⟶ Y.carrier}
variable {tX : Complete Z 𝒩 β.all ⟶ β.all.carrier} {tY : Complete Z 𝒩 γ.all ⟶ γ.all.carrier}

omit hM [HasFiniteCoproducts C] in
/-- The least basic element belongs to every ideal. -/
theorem least_mem (I : T ⟶ β.all.carrier) : Ideal.Mem β.gens (toUnit T ≫ β.least) I := by
  obtain ⟨V, d, hd, a, ha⟩ := Ideal.inhabited _ I
  have := hd
  refine Ideal.mem_reflect _ d ?_
  rw [← Category.assoc, toUnit_unique (d ≫ toUnit T) (toUnit V)]
  exact Ideal.lower _ (β.least_le a) ha

omit hM [HasFiniteCoproducts C] in
/-- **The basic history `d_k(a)`** of a basic element `a` of the term `x_k`: it is least up to `k`
and `a` afterwards. It lies below `x` and has the supremum `a`. -/
theorem exists_basicHistory (φ : T ⟶ Complete Z 𝒩 β.all) (k : T ⟶ 𝒩.N)
    (a : T ⟶ β.gens.carrier) (ha : Ideal.Mem β.gens a (term φ k)) :
    ∃ ψ : T ⟶ Complete Z 𝒩 X, ψ ≫ familiesBase ρ _ = φ ≫ familiesBase ρ _ ∧
      (∀ s : Complete Z 𝒩 X ⟶ X.carrier, IsHistorySup s → ψ ≫ s = a ≫ β.basic.arrow) ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
        β.all.relates (term (e ≫ ψ) i ≫ β.incl.arrow) (term (e ≫ φ) i) := by
  have hl : X.relates ((toUnit T ≫ β.least) ≫ β.basic.arrow) (a ≫ β.basic.arrow) :=
    β.basic.map_rel (β.least_le a)
  obtain ⟨ψ, hψ, h₀, h₁⟩ := exists_step k hl (φ ≫ familiesBase ρ _)
  have e₁ : ∀ ⦃S : C⦄ (c : S ⟶ β.gens.carrier), (c ≫ β.basic.arrow) ≫ β.incl.arrow =
      c ≫ (Ideal.yoneda β.gens).arrow := fun S c => by rw [Category.assoc, basic_incl_arrow]
  refine ⟨ψ, hψ, fun s hs => ?_, fun S e i => ?_⟩
  · refine hs.eq_of_term β.separated ψ _ (k ≫ 𝒩.succ) ?_ fun S e i => ?_
    · have k₁ := h₁ (𝟙 T) (k ≫ 𝒩.succ) (by
        rw [Category.id_comp]
        exact 𝒩.lt_succ_self k)
      rw [Category.id_comp, Category.id_comp] at k₁
      rw [k₁]
      exact X.refl _
    · refine 𝒩.relates_of_le_cases X i (e ≫ k) (fun V d hd => ?_) fun V d hd => ?_
      · rw [comp_term, ← Category.assoc, h₀ _ _ (by rwa [Category.assoc]), ← Category.assoc d e]
        exact X.reindex _ hl
      · rw [comp_term, ← Category.assoc, h₁ _ _ (by rwa [Category.assoc]), ← Category.assoc d e]
        exact X.refl _
  · refine 𝒩.relates_of_le_cases β.all i (e ≫ k) (fun V d hd => ?_) fun V d hd => ?_
    · rw [← Category.assoc, comp_term, ← Category.assoc, h₀ _ _ (by rwa [Category.assoc]),
        ← Category.assoc (d ≫ e), e₁]
      refine (Ideal.yoneda_relates ..).mpr ?_
      rw [← Category.assoc, toUnit_unique ((d ≫ e) ≫ toUnit T) (toUnit V)]
      exact β.least_mem _
    · rw [← Category.assoc, comp_term, ← Category.assoc, h₁ _ _ (by rwa [Category.assoc]),
        ← Category.assoc (d ≫ e), e₁]
      refine β.all.trans ((Ideal.yoneda_relates ..).mpr (Ideal.mem_reindex _ ha (d ≫ e))) ?_
      rw [comp_term, comp_term, ← Category.assoc d e φ]
      exact term_mono _ (𝒩.le_of_lt (by rwa [Category.assoc]))

/-- **The extension of a realization is a realization.** If `s_Y Φ(T) = H s_X`, then
`s_{Y'} Φ(T̂) = Ĥ s_{X'}`. -/
theorem timedExtension_realizes (hX : IsHistorySup sX) (hY : IsHistorySup sY)
    (hX' : IsHistorySup tX) (hY' : IsHistorySup tY) {A : Causal Z 𝒩 X Y}
    {H : X.carrier ⊗ Z ⟶ Y.carrier} (hA : Realizes sX sY A H) :
    Realizes tX tY (β.timedExtension γ hM A) (β.stageExtension γ hM H) := by
  refine realizes_iff_at.mpr fun T φ => Ideal.ext _ fun S e b => ?_
  rw [← Category.assoc, ← Category.assoc, mem_historySup hY', ← Category.assoc, comp_lift,
    mem_stageExtension]
  constructor
  · -- A term of the extended output has a finite witness, and `T(g)_n ≤ H(g_n)`.
    refine fun h => h.bind fun V d ⟨n, hn⟩ => ?_
    rw [← Category.assoc, term_onComplete, mem_timedExtension] at hn
    refine hn.map fun U c ⟨g, hg, hb⟩ => ⟨lastOf g, ?_, ?_⟩
    · have k := lastOf_relates hg
      rw [lastOf_mapPrefix, ← comp_lastOf] at k
      have k' := (Ideal.relates_iff ..).mp ((Ideal.obj _).reindex c
        (hX'.term_le (d ≫ e ≫ φ) n)) (𝟙 U) (lastOf g) (by
          rw [Category.id_comp]
          exact (Ideal.yoneda_relates ..).mp k)
      simpa only [Category.id_comp, Category.assoc] using k'
    · have k := hA.lastOutput_le hX hY β.separated (g ≫ 𝒩.mapPrefixArrow β.basic)
        (c ≫ (d ≫ e ≫ φ) ≫ familiesBase ρ _)
      rw [lastOf_mapPrefix] at k
      have k' := Y.trans hb k
      simpa only [Category.assoc] using k'
  · -- A basic element of a term is the supremum of a basic history below `φ`.
    refine fun h => h.bind fun V d ⟨a, ha, hb⟩ => ?_
    rw [← Category.assoc, ← Category.assoc, mem_historySup hX'] at ha
    refine ha.bind fun U c ⟨k, hk⟩ => ?_
    obtain ⟨ψ, hψ, hs, hle⟩ := β.exists_basicHistory _ k _ hk
    have hr := realizes_iff_at.mp hA ψ
    rw [hs sX hX, hψ] at hr
    have hb' := Y.reindex c hb
    have e₂ : c ≫ lift (a ≫ β.basic.arrow) (d ≫ e ≫ φ ≫ familiesBase ρ _) ≫ H =
        (ψ ≫ onComplete A) ≫ sY := by
      rw [Category.assoc, hr, ← Category.assoc, comp_lift]
      simp only [Category.assoc]
    have hb₁ : Y.relates (((c ≫ d) ≫ b) ≫ γ.basic.arrow) ((ψ ≫ onComplete A) ≫ sY) := by
      rw [← e₂]
      simpa only [Category.assoc] using hb'
    refine ((γ.basic_le_sup hM hY _ _).mp hb₁).map fun U' f ⟨m, hm⟩ => ⟨m, ?_⟩
    have hw := mapPrefix_upTo_relates β.incl (ψ := f ≫ ψ) (φ := f ≫ c ≫ d ≫ e ≫ φ)
      (fun V' e' i => by
        have q := hle (e' ≫ f) i
        simpa only [Category.assoc] using q) m
    have q : γ.all.relates
        (lastOutput (β.timedExtension γ hM A) (upTo (f ≫ ψ) m ≫ 𝒩.mapPrefixArrow β.incl)
          ((f ≫ c ≫ d ≫ e ≫ φ) ≫ familiesBase ρ _))
        (lastOutput (β.timedExtension γ hM A) (upTo (f ≫ c ≫ d ≫ e ≫ φ) m)
          ((f ≫ c ≫ d ≫ e ≫ φ) ≫ familiesBase ρ _)) :=
      lastOf_relates ((β.timedExtension_hasScottPrefixes γ hM A).mono _ hw)
    have q' := (Ideal.relates_iff ..).mp q (𝟙 U') ((f ≫ (c ≫ d) ≫ b)) (by
      rw [Category.id_comp]
      refine (iff_of_eq (congrArg (Ideal.Mem γ.gens _)
        (β.lastOutput_timedExtension γ hM A _ _))).mpr ?_
      rw [← basic_relates]
      rw [← Category.assoc f ψ, term_onComplete] at hm
      have hz : (f ≫ ψ) ≫ familiesBase ρ _ = (f ≫ c ≫ d ≫ e ≫ φ) ≫ familiesBase ρ _ := by
        rw [Category.assoc, hψ]
        simp only [Category.assoc]
      rwa [hz] at hm)
    rw [Category.id_comp] at q'
    rw [← Category.assoc _ _ (onComplete _), term_onComplete]
    simpa only [Category.assoc] using q'

end ComputationBasis

end EffectiveDomainTheory
