import EffectiveDomainTheory.PartialFunctions.Guarded.AmbientMaps
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseConstants
import EffectiveDomainTheory.PartialFunctions.Guarded.TimedExtension

/-!
# Causal maps with the input given all at once (§36.4)

* `InverseDiagram.constantInputEquiv`: **a map `ΔX → Hist Y` amounts to an increasing family
  `F_n : X → Y`**, for every object `X` of the base topos, with parameters.
* `InverseDiagram.constantExtension F`: the causal map `A(x)_n = F_n(x_n)`, when every `F_n` is
  monotone. It extends the given map along the constant histories
  (`InverseDiagram.constantHistories_constantExtension`), and it is **the greatest causal map lying
  below `F_n` on constant histories** (`InverseDiagram.le_constantExtension_iff`), by comparison
  with the constant prefix at `x_n`.
* `InverseDiagram.constantExtension_realizes`: **it realizes `F = ⋁ₙ F_n`**, by
  `⋁ₙ F_n(x_n) = ⋁ᵢ ⋁ⱼ Fᵢ(xⱼ) = F(s_X(x))` (`InverseDiagram.diagonal_isChainSup`).
* `ModelPrinciples.constantInput_realizes`: for algebras of `JΣ` with values in a domain the
  hypotheses on `F_n` hold by the model principles.
* `ComputationBasis.value_test`: `b ≤ f(x) ⇔ ∃ a ≤ x basic, b ≤ f(a)` for a map of computation
  objects with parameters, and `ModelPrinciples.graph_test`: **for `X = P`, `b ≤ F_n(f)` holds
  precisely when `b ≤ F_n(↓g)` for some finite subgraph `g` of `f`**.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X P Γ : C} {𝒩 : NumeralObject C} {D E : OmegaCat ρ}

namespace InverseDiagram

/-! ## Maps out of constant diagrams -/

/-- The history `n ↦ F_n(d)` of a map `ΔP → Hist E`. -/
def inputFamily (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) : P ⊗ X ⟶ Complete X 𝒩 E :=
  ((familiesEquiv (ρ := ρ) (snd P X)).symm (familyEquiv (snd P X) B)).val

theorem inputFamily_base (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) :
    inputFamily B ≫ familiesBase ρ _ = snd P X :=
  ((familiesEquiv (ρ := ρ) (snd P X)).symm (familyEquiv (snd P X) B)).property

theorem familyAt_inputFamily (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) (w : T ⟶ P ⊗ X)
    (n : T ⟶ 𝒩.N) : familyAt (w ≫ inputFamily B) n =
      (lift n w : T ⟶ 𝒩.N ⊗ (P ⊗ X)) ≫ B.arrow := by
  have k := congrArg Subtype.val
    ((familiesEquiv (ρ := ρ) (snd P X)).apply_symm_apply (familyEquiv (snd P X) B))
  exact (familyArrow_app (inputFamily B) w n).symm.trans
    (congrArg ((lift n w : T ⟶ 𝒩.N ⊗ (P ⊗ X)) ≫ ·) k)

/-- **The maps `F_n : P → E` of a map `ΔP → Hist E`**: `F_n(d)` is the entry at `n` of the value at
the stage `n`. -/
def stageValues (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) : 𝒩.N ⊗ (P ⊗ X) ⟶ E.carrier :=
  terms (inputFamily B)

theorem stageValues_app (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) (w : T ⟶ P ⊗ X)
    (n : T ⟶ 𝒩.N) : lift n w ≫ stageValues B =
      lastOf (prefixOf ((lift n w : T ⟶ 𝒩.N ⊗ (P ⊗ X)) ≫ B.arrow)) := by
  rw [stageValues, terms_app, term, upTo, familyAt_inputFamily]

theorem stageValues_increasing (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) :
    𝒩.IsIncreasing E (stageValues B) := terms_increasing _

theorem stageValues_bijective : Function.Bijective
    fun B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E =>
      (⟨stageValues B, stageValues_increasing B⟩ :
        {a : 𝒩.N ⊗ (P ⊗ X) ⟶ E.carrier // 𝒩.IsIncreasing E a}) := by
  constructor
  · intro B B' h
    have h' : terms (inputFamily B) = terms (inputFamily B') := congrArg Subtype.val h
    have k : inputFamily B = inputFamily B' :=
      history_ext ((inputFamily_base B).trans (inputFamily_base B').symm) fun S e n => by
        rw [← terms_app, ← terms_app, h']
    exact (familyEquiv (snd P X)).injective
      ((familiesEquiv (ρ := ρ) (snd P X)).symm.injective (Subtype.ext k))
  · rintro ⟨a, ha⟩
    obtain ⟨φ, hφ, hv⟩ := exists_history ha (snd P X)
    refine ⟨(familyEquiv (snd P X)).symm (familiesEquiv (ρ := ρ) (snd P X) ⟨φ, hφ⟩),
      Subtype.ext ?_⟩
    have k : inputFamily ((familyEquiv (snd P X)).symm
        (familiesEquiv (ρ := ρ) (snd P X) ⟨φ, hφ⟩)) = φ := by
      rw [inputFamily, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    change terms (inputFamily _) = a
    rw [k, hv]

variable (X 𝒩 P E) in
/-- **A map `ΔP → Hist E` amounts to an increasing family of maps `F_n : P → E`**, with
parameters. -/
def constantInputEquiv : (const X 𝒩 P ⟶ historyDiagram X 𝒩 E) ≃
    {a : 𝒩.N ⊗ (P ⊗ X) ⟶ E.carrier // 𝒩.IsIncreasing E a} :=
  Equiv.ofBijective _ stageValues_bijective

theorem constantInputEquiv_apply (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 E) :
    (constantInputEquiv X P 𝒩 E B).val = stageValues B := rfl

/-! ## The constant histories as a map of diagrams -/

variable (X 𝒩 D) in
/-- **The constant histories** `ΔD → Hist D`, `d ↦ d̄`. -/
def constantHistories : const X 𝒩 D.carrier ⟶ historyDiagram X 𝒩 D :=
  (constantInputEquiv X D.carrier 𝒩 D).symm ⟨snd _ _ ≫ fst _ _, fun T n γ => by
    rw [lift_snd_assoc, lift_snd_assoc]
    exact D.refl _⟩

theorem inputFamily_constantHistories :
    inputFamily (constantHistories X 𝒩 D) = constantHistory X 𝒩 D := by
  have k : stageValues (constantHistories X 𝒩 D) = snd _ _ ≫ fst _ _ :=
    congrArg Subtype.val ((constantInputEquiv X D.carrier 𝒩 D).apply_symm_apply _)
  have hc : ∀ {T : C} (w : T ⟶ D.carrier ⊗ X), w = lift (w ≫ fst _ _) (w ≫ snd _ _) := fun w => by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  refine history_ext ?_ fun S e n => ?_
  · rw [inputFamily_base]
    have k := constantHistory_base (𝒩 := 𝒩) (fst D.carrier X) (snd D.carrier X)
    rw [lift_fst_snd, Category.id_comp] at k
    exact k.symm
  · rw [← terms_app]
    refine (congrArg (lift n e ≫ ·) k).trans ?_
    rw [lift_snd_assoc, hc e, constantHistory_term, lift_fst]

theorem inputFamily_comp (B : const X 𝒩 P ⟶ historyDiagram X 𝒩 D) (A : Causal X 𝒩 D E) :
    inputFamily (B ≫ A) = inputFamily B ≫ onComplete A := by
  refine family_ext fun S e n => ?_
  rw [familyAt_inputFamily, comp_arrow, ← Category.assoc, ← familyAt_inputFamily,
    ← Category.assoc, familyAt_map]

/-- On constant histories a causal map is the map `ΔD → Hist E` with
`F_n(d) = A(d̄)_n`. -/
theorem stageValues_constantHistories_comp (A : Causal X 𝒩 D E) (n : T ⟶ 𝒩.N) (d : T ⟶ D.carrier)
    (x : T ⟶ X) : lift n (lift d x) ≫ stageValues (constantHistories X 𝒩 D ≫ A) =
      term (lift d x ≫ constantHistory X 𝒩 D ≫ onComplete A) n := by
  rw [stageValues, terms_app, inputFamily_comp, inputFamily_constantHistories]

/-! ## The greatest causal extension -/

section Extension

variable (F : 𝒩.N ⊗ (D.carrier ⊗ X) ⟶ E.carrier)

/-- Every map `F_n` of a family with parameters is monotone. -/
def IsStagewiseMonotone : Prop :=
  ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (a b : T ⟶ D.carrier) (x : T ⟶ X), D.relates a b →
    E.relates (lift n (lift a x) ≫ F) (lift n (lift b x) ≫ F)

variable (hF : 𝒩.IsIncreasing E F) (hm : IsStagewiseMonotone F)

/-- **`A(x)_n = F_n(x_n)`**, a causal map since `F_n` increases with `n`. -/
def constantExtension : Causal X 𝒩 D E :=
  causalOf (lift (fst _ _ ≫ 𝒩.len D) (lift (lastOf (fst _ _)) (snd _ _)) ≫ F)
    fun T w w' m x h => by
      have k : ∀ v : T ⟶ 𝒩.Prefix D, lift v x ≫
          lift (fst _ _ ≫ 𝒩.len D) (lift (lastOf (fst (𝒩.Prefix D) X)) (snd _ _)) ≫ F =
            lift (v ≫ 𝒩.len D) (lift (lastOf v) x) ≫ F := fun v => by
        rw [← Category.assoc, comp_lift, comp_lift, comp_lastOf, lift_fst, lift_snd, lift_fst_assoc]
      rw [k, k]
      refine E.trans (hm _ _ (lastOf w) x ?_) (increasing_le hF _ ?_)
      · rw [h.last]
        exact entry_le_last _ _
      · rw [h.len]
        exact h.le

theorem lastOutput_constantExtension (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    lastOutput (constantExtension F hF hm) w x = lift (w ≫ 𝒩.len D) (lift (lastOf w) x) ≫ F := by
  rw [constantExtension, lastOutput_causalOf, ← Category.assoc, comp_lift, comp_lift, comp_lastOf,
    lift_fst, lift_snd, lift_fst_assoc]

/-- **`A(x)_n = F_n(x_n)`** on complete histories. -/
theorem term_constantExtension (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (constantExtension F hF hm)) n =
      lift n (lift (term φ n) (φ ≫ familiesBase ρ _)) ≫ F := by
  rw [term_onComplete, lastOutput_constantExtension, upTo_len, term]

theorem terms_constantExtension (φ : T ⟶ Complete X 𝒩 D) :
    terms (φ ≫ onComplete (constantExtension F hF hm)) =
      lift (fst _ _) (lift (terms φ) (snd _ _ ≫ φ ≫ familiesBase ρ _)) ≫ F := by
  rw [terms, ← Category.assoc, term_constantExtension, terms, Category.assoc]

/-- `A(d̄)_n = F_n(d)`. -/
theorem constantExtension_constant (d : T ⟶ D.carrier) (x : T ⟶ X) (n : T ⟶ 𝒩.N) :
    term (lift d x ≫ constantHistory X 𝒩 D ≫ onComplete (constantExtension F hF hm)) n =
      lift n (lift d x) ≫ F := by
  rw [← Category.assoc, term_constantExtension, constantHistory_term, constantHistory_base]

/-- **It extends the given map `ΔD → Hist E`** along the constant histories. -/
theorem constantHistories_constantExtension :
    constantHistories X 𝒩 D ≫ constantExtension F hF hm =
      (constantInputEquiv X D.carrier 𝒩 E).symm ⟨F, hF⟩ := by
  apply (constantInputEquiv X D.carrier 𝒩 E).injective
  rw [Equiv.apply_symm_apply]
  refine Subtype.ext ?_
  have k := stageValues_constantHistories_comp (constantExtension F hF hm) (fst 𝒩.N (D.carrier ⊗ X))
    (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
  rw [constantExtension_constant, ← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd,
    Category.id_comp] at k
  exact k.trans (Category.id_comp F)

/-- **It is the greatest causal extension from constant histories**: a causal map `B`, monotone in
the prefix, lies below it exactly when `B(d̄)_n ≤ F_n(d)`, by comparison of a prefix with the
constant prefix at its last entry. -/
theorem le_constantExtension_iff (B : Causal X 𝒩 D E)
    (hB : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix D) (x : T ⟶ X), (𝒩.prefixOrder D).relates w w' →
      E.relates (lastOutput B w x) (lastOutput B w' x)) :
    (histories X 𝒩 E).relates B (constantExtension F hF hm) ↔
      ∀ ⦃T : C⦄ (d : T ⟶ D.carrier) (x : T ⟶ X) (n : T ⟶ 𝒩.N),
        E.relates (term (lift d x ≫ constantHistory X 𝒩 D ≫ onComplete B) n)
          (lift n (lift d x) ≫ F) := by
  constructor
  · intro h T d x n
    have k := below_causal_iff_complete.mp h (lift d x ≫ constantHistory X 𝒩 D) n
    rwa [Category.assoc, Category.assoc, constantExtension_constant] at k
  · intro h
    refine below_causal_iff.mpr fun T w x => ?_
    let φ : T ⟶ Complete X 𝒩 D := lift (lastOf w) x ≫ constantHistory X 𝒩 D
    have hφ : φ ≫ familiesBase ρ _ = x := constantHistory_base _ _
    have h₁ : (𝒩.prefixOrder D).relates w (upTo φ (w ≫ 𝒩.len D)) := by
      refine 𝒩.prefix_le_of_le (upTo_len _ _).symm fun S e i hi => ?_
      have h : entry (e ≫ upTo φ (w ≫ 𝒩.len D)) i = e ≫ lastOf w := by
        rw [comp_upTo, entry_upTo _ hi]
        have k := constantHistory_term (X := X) (𝒩 := 𝒩) (e ≫ lastOf w) (e ≫ x) i
        rwa [← comp_lift, Category.assoc] at k
      rw [h, comp_lastOf]
      exact entry_le_last _ _
    have h₂ := h (lastOf w) x (w ≫ 𝒩.len D)
    rw [← Category.assoc, term_onComplete, hφ] at h₂
    rw [lastOutput_constantExtension]
    exact E.trans (hB _ _ x h₁) h₂

/-! ## The supremum of the diagonal -/

/-- Every map `F_n` of a family with parameters preserves suprema of increasing sequences. -/
def IsStagewiseContinuous (F : 𝒩.N ⊗ (D.carrier ⊗ X) ⟶ E.carrier) : Prop :=
  ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (a : 𝒩.N ⊗ T ⟶ D.carrier) (d : T ⟶ D.carrier) (x : T ⟶ X),
    𝒩.IsIncreasing D a → 𝒩.IsChainSup D a d →
      𝒩.IsChainSup E (lift (snd _ _ ≫ n) (lift a (snd _ _ ≫ x)) ≫ F) (lift n (lift d x) ≫ F)

variable {F}

include hF hm in
/-- **`⋁ₙ F_n(x_n) = ⋁ᵢ ⋁ⱼ Fᵢ(xⱼ) = F(⋁ x)`**: the diagonal is cofinal, by comparing `i` with `j`,
and every `Fᵢ` preserves the supremum of `x`. -/
theorem diagonal_isChainSup (hc : IsStagewiseContinuous F)
    {G : D.carrier ⊗ X ⟶ E.carrier} (hG : 𝒩.IsChainSup E F G)
    {a : 𝒩.N ⊗ T ⟶ D.carrier} (ha : 𝒩.IsIncreasing D a) {d : T ⟶ D.carrier}
    (hd : 𝒩.IsChainSup D a d) (x : T ⟶ X) :
    𝒩.IsChainSup E (lift (fst _ _) (lift a (snd _ _ ≫ x)) ≫ F) (lift d x ≫ G) := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T),
      lift n e ≫ lift (fst _ _) (lift a (snd _ _ ≫ x)) ≫ F =
        lift n (lift (lift n e ≫ a) (e ≫ x)) ≫ F := fun n e => by
    rw [← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd_assoc]
  intro S e z
  have hG' : e ≫ lift d x ≫ G = lift (e ≫ d) (e ≫ x) ≫ G := by rw [← Category.assoc, comp_lift]
  rw [hG', hG]
  constructor
  · intro h V q n
    rw [hv]
    refine E.trans (hm n _ ((q ≫ e) ≫ d) _ (hd.le n (q ≫ e))) ?_
    have k := h q n
    rwa [comp_lift, ← Category.assoc, ← Category.assoc] at k
  · intro h V q i
    have k := hc i (𝒩.N ◁ (q ≫ e) ≫ a) ((q ≫ e) ≫ d) ((q ≫ e) ≫ x) (ha.substitute (q ≫ e))
      (hd.substitute (q ≫ e)) (𝟙 V) (q ≫ z)
    rw [Category.id_comp] at k
    rw [comp_lift, ← Category.assoc, ← Category.assoc]
    refine k.mpr fun V' q' j => ?_
    have hw : lift j (q' ≫ 𝟙 V) ≫ lift (snd 𝒩.N V ≫ i) (lift (𝒩.N ◁ (q ≫ e) ≫ a)
        (snd _ _ ≫ (q ≫ e) ≫ x)) ≫ F =
          lift (q' ≫ i) (lift (lift j (q' ≫ q ≫ e) ≫ a) ((q' ≫ q ≫ e) ≫ x)) ≫ F := by
      rw [← Category.assoc, comp_lift, comp_lift, lift_snd_assoc, lift_snd_assoc,
        ← Category.assoc, lift_whiskerLeft, Category.comp_id, Category.assoc q']
    rw [hw]
    -- compare the two indices
    have h₁ : ∀ ⦃U : C⦄ (c : U ⟶ V') (n : U ⟶ 𝒩.N), 𝒩.le.Factors (lift (c ≫ q' ≫ i) n) →
        𝒩.le.Factors (lift (c ≫ j) n) → E.relates
          (c ≫ lift (q' ≫ i) (lift (lift j (q' ≫ q ≫ e) ≫ a) ((q' ≫ q ≫ e) ≫ x)) ≫ F)
          (c ≫ q' ≫ q ≫ z) := fun U c n hi hj => by
      have k := h (c ≫ q' ≫ q) n
      rw [hv] at k
      have e₁ : c ≫ lift (q' ≫ i) (lift (lift j (q' ≫ q ≫ e) ≫ a) ((q' ≫ q ≫ e) ≫ x)) ≫ F =
          lift (c ≫ q' ≫ i) (lift (lift (c ≫ j) ((c ≫ q' ≫ q) ≫ e) ≫ a)
            (((c ≫ q' ≫ q) ≫ e) ≫ x)) ≫ F := by
        rw [← Category.assoc, comp_lift, comp_lift, ← Category.assoc c (lift j _) a, comp_lift]
        simp only [Category.assoc]
      rw [e₁]
      refine E.trans (hm _ _ _ _ (increasing_le ha _ hj)) (E.trans (increasing_le hF _ hi) ?_)
      simpa only [Category.assoc] using k
    refine le_lt_cases ρ 𝒩 (q' ≫ i) j (fun U c hc => ?_) (fun U c hc => ?_)
    · rw [comp_lift]
      exact h₁ c (c ≫ j) hc (𝒩.le_refl _)
    · rw [comp_lift]
      exact h₁ c (c ≫ q' ≫ i) (𝒩.le_refl _) (𝒩.le_of_lt hc)

variable {s : Complete X 𝒩 D ⟶ D.carrier} {t : Complete X 𝒩 E ⟶ E.carrier}

/-- **The greatest causal extension realizes `F = ⋁ₙ F_n`.** -/
theorem constantExtension_realizes (hs : IsHistorySup s) (ht : IsHistorySup t)
    (sep : E.IsSeparated) (hc : IsStagewiseContinuous F) {G : D.carrier ⊗ X ⟶ E.carrier}
    (hG : 𝒩.IsChainSup E F G) : Realizes s t (constantExtension F hF hm) G :=
  realizes_iff_at.mpr fun T φ => by
    rw [← Category.assoc]
    refine (ht (φ ≫ onComplete (constantExtension F hF hm))).unique sep ?_
    rw [terms_constantExtension]
    exact diagonal_isChainSup hF hm hc hG (terms_increasing φ) (hs φ) _

end Extension

end InverseDiagram

/-! ## Algebras with values in a domain -/

namespace ModelPrinciples

open InverseDiagram

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩)
variable {Z Y : (Admitted.submonad ρ σ).Algebra} (hY : 𝒩.IsDomain Y.A)
variable (F : 𝒩.N ⊗ (Z.A.carrier ⊗ X) ⟶ Y.A.carrier) (hF : 𝒩.IsIncreasing Y.A F)

omit [HasFiniteCoproducts C] in
theorem stage_swap (n : T ⟶ 𝒩.N) (d : T ⟶ Z.A.carrier) (x : T ⟶ X) :
    lift d (lift n x) ≫ lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ F =
      lift n (lift d x) ≫ F := by
  rw [← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc, lift_fst,
    lift_snd]

include hM hY

/-- Every `F_n` is monotone, by the model principles. -/
theorem isStagewiseMonotone : IsStagewiseMonotone (D := Z.A) (E := Y.A) F := fun T n a b x h => by
  have k := hM.monotone (isOmegaCpo_algebra hM.overt Z) hY
    (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ F) h (lift n x)
  rwa [stage_swap, stage_swap] at k

/-- Every `F_n` preserves suprema of increasing sequences, by the model principles. -/
theorem isStagewiseContinuous : IsStagewiseContinuous (D := Z.A) (E := Y.A) F :=
  fun T n a d x ha hd => by
    have k := (hM.preserves_sup (isOmegaCpo_algebra hM.overt Z) hY
      (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ F) ha hd (lift n x)).2
    rwa [stage_swap, comp_lift, stage_swap] at k

/-- **The greatest causal extension of a map `ΔZ → Hist Y`** into a domain `Y`: `A(x)_n = F_n(x_n)`
bounds every causal map which lies below `F_n` on constant histories. -/
theorem le_constantInput_iff (B : Causal X 𝒩 Z.A Y.A) :
    (histories X 𝒩 Y.A).relates B
        (constantExtension F hF (hM.isStagewiseMonotone hY F)) ↔
      ∀ ⦃T : C⦄ (d : T ⟶ Z.A.carrier) (x : T ⟶ X) (n : T ⟶ 𝒩.N),
        Y.A.relates (term (lift d x ≫ constantHistory X 𝒩 Z.A ≫ onComplete B) n)
          (lift n (lift d x) ≫ F) :=
  le_constantExtension_iff F hF _ B fun _ _ _ x h => hM.lastOutput_monotone hY B h x

/-- **It realizes `F = ⋁ₙ F_n`.** -/
theorem constantInput_realizes :
    Realizes (historySup X hM.overt Z) (historySup X hM.overt Y)
      (constantExtension F hF (hM.isStagewiseMonotone hY F)) (algebraSup hM.overt hF) :=
  constantExtension_realizes hF _ (historySup_isSup hM.overt Z) (historySup_isSup hM.overt Y)
    ((Admitted.submonad ρ σ).algebra_separated Y) (hM.isStagewiseContinuous hY F)
    (algebraSup_isChainSup hM.overt hF)

end ModelPrinciples

/-! ## Finite tests -/

namespace ComputationBasis

variable [HasFiniteCoproducts C] {W Y : OmegaCat ρ} (β : ComputationBasis σ 𝒩 W)
  (γ : ComputationBasis σ 𝒩 Y) (hM : ModelPrinciples ρ σ 𝒩)
include hM

omit [HasFiniteCoproducts C] hM in
/-- Membership in the ideal of `x` is the order `a ≤ x`. -/
theorem mem_inv_iff (a : T ⟶ β.gens.carrier) (x : T ⟶ W.carrier) :
    (Admitted.submonad ρ σ).Mem β.gens a (x ≫ β.iso.inv.arrow) ↔
      W.relates (a ≫ β.basic.arrow) x := by
  rw [basic_relates]
  exact iff_of_eq (congrArg (Ideal.Mem β.gens a) (Category.assoc ..))

/-- **The finite witness test on a computation object**: `U(x) ⇔ ∃ a ≤ x basic. U(a)`, with
parameters. -/
theorem point_test {U : Subobject (W.carrier ⊗ Γ)} (hU : Admissible ρ σ U) (x : T ⟶ W.carrier)
    (y : T ⟶ Γ) : U.Factors (lift x y) ↔ Locally T fun S e => ∃ a : S ⟶ β.gens.carrier,
      W.relates (a ≫ β.basic.arrow) (e ≫ x) ∧
        U.Factors (lift (a ≫ β.basic.arrow) (e ≫ y)) := by
  have k := hM.admitted_test β.data.enumerated β.data.separated β.data.decidable
    (admissible_pullback ρ σ (β.iso.hom.arrow ▷ Γ) hU) (x ≫ β.iso.inv.arrow) y
  have i : β.iso.inv.arrow ≫ β.iso.hom.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow β.iso.inv_hom_id
  rw [holds_pull, lift_whiskerRight, Category.assoc, i, Category.comp_id] at k
  have h₁ : ∀ {S : C} (e : S ⟶ T) (a : S ⟶ β.gens.carrier),
      (Admitted.submonad ρ σ).Mem β.gens a (e ≫ x ≫ β.iso.inv.arrow) ↔
        W.relates (a ≫ β.basic.arrow) (e ≫ x) := fun e a => by
    rw [← β.mem_inv_iff, Category.assoc]
  have h₂ : ∀ {S : C} (e : S ⟶ T) (a : S ⟶ β.gens.carrier),
      (pull (β.iso.hom.arrow ▷ Γ) U).Factors
          (lift (a ≫ ((Admitted.submonad ρ σ).unit β.gens).arrow) (e ≫ y)) ↔
        U.Factors (lift (a ≫ β.basic.arrow) (e ≫ y)) := fun e a => by
    rw [holds_pull, lift_whiskerRight, Category.assoc]
    exact Iff.rfl
  exact k.trans ⟨fun h => h.map fun S e ⟨a, ha, hu⟩ => ⟨a, (h₁ e a).mp ha, (h₂ e a).mp hu⟩,
    fun h => h.map fun S e ⟨a, ha, hu⟩ => ⟨a, (h₁ e a).mpr ha, (h₂ e a).mpr hu⟩⟩

/-- **`b ≤ f(x) ⇔ ∃ a ≤ x basic. b ≤ f(a)`** for maps of computation objects with parameters. -/
theorem value_test (f : W.carrier ⊗ Γ ⟶ Y.carrier) (x : T ⟶ W.carrier) (y : T ⟶ Γ)
    (b : T ⟶ γ.gens.carrier) : Y.relates (b ≫ γ.basic.arrow) (lift x y ≫ f) ↔
      Locally T fun S e => ∃ a : S ⟶ β.gens.carrier,
        W.relates (a ≫ β.basic.arrow) (e ≫ x) ∧
          Y.relates ((e ≫ b) ≫ γ.basic.arrow) (lift (a ≫ β.basic.arrow) (e ≫ y) ≫ f) := by
  have hU : Admissible ρ σ (pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ f)
      : W.carrier ⊗ (γ.gens.carrier ⊗ Γ) ⟶ _) γ.below) :=
    admissible_pullback ρ σ _ (γ.below_admissible hM)
  have h : ∀ {S : C} (x : S ⟶ W.carrier) (b : S ⟶ γ.gens.carrier) (y : S ⟶ Γ),
      (pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ f)
        : W.carrier ⊗ (γ.gens.carrier ⊗ Γ) ⟶ _) γ.below).Factors (lift x (lift b y)) ↔
          Y.relates (b ≫ γ.basic.arrow) (lift x y ≫ f) := fun x b y => by
    rw [holds_pull, comp_lift, ← Category.assoc _ _ f, comp_lift, lift_snd_assoc,
      lift_snd_assoc, lift_fst, lift_fst, lift_snd, holds_below]
  rw [← h, β.point_test hM hU]
  simp only [comp_lift, h]

end ComputationBasis

namespace ModelPrinciples

open InverseDiagram

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩) {Y : OmegaCat ρ}
  (γ : ComputationBasis σ 𝒩 Y)
include hM

/-- **The test for `X = P`**: `b ≤ F_n(f)` holds precisely when `b ≤ F_n(↓g)` for some finite
subgraph `g` of `f`, for `b ∈ K_Y`. Here `↓g` is the partial function of the finite graph `g`. -/
theorem graph_test (F : 𝒩.N ⊗ ((computationObject 𝒩 hM.dominance .graphs).carrier ⊗ X) ⟶ Y.carrier)
    (n : T ⟶ 𝒩.N) (f : T ⟶ (computationObject 𝒩 hM.dominance .graphs).carrier) (x : T ⟶ X)
    (b : T ⟶ γ.gens.carrier) :
    Y.relates (b ≫ γ.basic.arrow) (lift n (lift f x) ≫ F) ↔
      Locally T fun S e => ∃ g : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier,
        (computationObject 𝒩 hM.dominance .graphs).relates
            (g ≫ (ComputationBasis.ofShape hM .graphs).basic.arrow) (e ≫ f) ∧
          Y.relates ((e ≫ b) ≫ γ.basic.arrow)
            (lift (e ≫ n) (lift (g ≫ (ComputationBasis.ofShape hM .graphs).basic.arrow)
              (e ≫ x)) ≫ F) := by
  have k := (ComputationBasis.ofShape hM .graphs).value_test γ hM
    (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ F) f (lift n x) b
  have h : ∀ {S : C} (f : S ⟶ (computationObject 𝒩 hM.dominance .graphs).carrier) (n : S ⟶ 𝒩.N)
      (x : S ⟶ X), lift f (lift n x) ≫
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ F =
          lift n (lift f x) ≫ F := fun f n x => by
    rw [← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc, lift_fst,
      lift_snd]
  rw [h] at k
  simp only [comp_lift, h] at k
  exact k

end ModelPrinciples

end EffectiveDomainTheory
