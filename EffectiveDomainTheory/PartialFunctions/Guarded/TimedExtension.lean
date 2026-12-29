import EffectiveDomainTheory.PartialFunctions.Guarded.FinitaryMaps

/-!
# Myhill–Shepherdson for causal maps (§36.4, Theorem 36.11)

Let `X` and `Y` be computation objects with generating posets `K_X` and `K_Y`, and let
`X^all = F K_X` and `Y^all = F K_Y` be their semantic completions. Causal maps carry parameters in
an arbitrary object `Z`, and all lengths are treated at once.

* `ComputationBasis.finite_test`: `b ≤ A(x)_n ⇔ ∃ g : C_n K_X. g ≤ x_{≤n} ∧ b ≤ A(g)_n` for a
  causal `A : Hist X → Hist Y`, by Theorem 36.10 with `b` as a parameter.
* `ComputationBasis.timedRelation`: the relations `m_n(g, b) ⇔ b ≤ A(g)_n`.
* `ComputationBasis.timedExtension`: the extension `Â : Hist X^all → Hist Y^all`, with
  `ComputationBasis.mem_timedExtension`: **(36.2)**.
* `ComputationBasis.timedExtension_isSup`: `Â_n(x) = ⋁ {C_n(j_Y)(A_n(g)) | g ∈ C_n K_X, g ≤ x}`.
* `ComputationBasis.incl_timedExtension`: it extends `A`;
  `ComputationBasis.timedExtension_hasScottPrefixes`: its prefix maps are Scott continuous;
  `ComputationBasis.existsUnique_timedExtension`: **it is the only such extension**.
* `ComputationBasis.IsTimedRelation` and `ComputationBasis.timedRelationEquiv`: **the relations
  `m_n` are precisely the uniformly semidecidable relations which are upper in `g`, have ideals as
  rows in `b`, and persist under extension of `g` by one entry.**
* `ComputationBasis.timedExtension_id`, `ComputationBasis.timedExtension_comp`,
  `ComputationBasis.timedExtension_reparam`: extension preserves identities and composition and
  commutes with parameter substitution.
* `ComputationBasis.finite_le_timedExtension` and
  `ComputationBasis.finite_le_outputs_iff`: the test for a whole output prefix, on a finite input
  the conjunction `⋀_{i ≤ n} m_i(g_{≤i}, b_i)`.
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

namespace ComputationBasis

variable (β : ComputationBasis σ 𝒩 X) (γ : ComputationBasis σ 𝒩 Y) (δ : ComputationBasis σ 𝒩 W)

/-! ## The order on basic elements -/

/-- The test `b ≤ x`, for `b ∈ K_X` and `x ∈ X`. -/
def below : Subobject (β.gens.carrier ⊗ X.carrier) :=
  pull (lift (fst _ _ ≫ β.basic.arrow) (snd _ _)) X.matrix

theorem holds_below (b : T ⟶ β.gens.carrier) (x : T ⟶ X.carrier) :
    β.below.Factors (lift b x) ↔ X.relates (b ≫ β.basic.arrow) x := by
  rw [below, holds_pull, comp_lift, lift_fst_assoc, lift_snd]

/-- **`b ≤ x` is semidecidable.** -/
theorem below_admissible (hM : ModelPrinciples ρ σ 𝒩) : Admissible ρ σ β.below :=
  admissible_of_holds_iff (admissible_pullback ρ σ
      (lift (fst β.gens.carrier X.carrier) (snd _ _ ≫ β.iso.inv.arrow))
      (membership_admissible hM.dominance (β.isSemidecidableBasis hM)))
    fun T x => by
      have e : x = lift (x ≫ fst _ _) (x ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      rw [e, holds_below, basic_relates]
      refine (holds_pull ..).trans ?_
      rw [comp_lift, lift_fst, lift_snd_assoc]
      refine (holds_membership _ _).trans (iff_of_eq (congrArg (Ideal.Mem β.gens _) ?_))
      exact Category.assoc ..

/-- The order of `X^all` on principal ideals. -/
theorem yoneda_incl_relates (b : T ⟶ β.gens.carrier) (x : T ⟶ X.carrier) :
    Ideal.Mem β.gens b (x ≫ β.incl.arrow) ↔ X.relates (b ≫ β.basic.arrow) x :=
  (β.basic_relates b x).symm

/-- `C_n(j_X)` carries the basic prefixes to the finite prefixes. -/
theorem basicPrefix_incl (g : T ⟶ 𝒩.Prefix β.gens) :
    (g ≫ 𝒩.mapPrefixArrow β.basic) ≫ 𝒩.mapPrefixArrow β.incl = finitePrefix g := by
  rw [Category.assoc, ← mapPrefixArrow_comp, β.basic_incl]

theorem finitePrefix_incl_relates (g : T ⟶ 𝒩.Prefix β.gens) (w : T ⟶ 𝒩.Prefix X) :
    (𝒩.prefixOrder β.all).relates (finitePrefix g) (w ≫ 𝒩.mapPrefixArrow β.incl) ↔
      (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) w := by
  rw [← basicPrefix_incl]
  exact ⟨mapPrefix_reflects β.incl fun _ x y => (β.incl_relates x y).mp, mapPrefix_relates β.incl⟩

/-! ## The finite tests of a causal map -/

section Tests

variable (hM : ModelPrinciples ρ σ 𝒩) (A : Causal Z 𝒩 X Y)

/-- `b ≤ A(w)_n`, in the variables `w`, `b` and the parameter. -/
def outputTest : Subobject (𝒩.Prefix X ⊗ (γ.gens.carrier ⊗ Z)) :=
  pull (lift (snd _ _ ≫ fst _ _) (lastOutput A (fst _ _) (snd _ _ ≫ snd _ _))) γ.below

theorem holds_outputTest (w : T ⟶ 𝒩.Prefix X) (b : T ⟶ γ.gens.carrier) (z : T ⟶ Z) :
    (γ.outputTest A).Factors (lift w (lift b z)) ↔
      Y.relates (b ≫ γ.basic.arrow) (lastOutput A w z) := by
  rw [outputTest, holds_pull, comp_lift, comp_lastOutput, lift_snd_assoc, lift_snd_assoc, lift_fst,
    lift_fst, lift_snd, holds_below]

include hM in
theorem outputTest_admissible : Admissible ρ σ (γ.outputTest A) :=
  admissible_pullback ρ σ _ (γ.below_admissible hM)

variable [HasFiniteCoproducts C]
include hM

include β γ in
/-- Every last output is monotone in the prefix. -/
theorem lastOutput_relates {w w' : T ⟶ 𝒩.Prefix X} (h : (𝒩.prefixOrder X).relates w w')
    (z : T ⟶ Z) : Y.relates (lastOutput A w z) (lastOutput A w' z) :=
  (γ.relates_iff _ _).mpr fun S e b hb => by
    rw [comp_lastOutput, ← holds_outputTest] at hb ⊢
    exact β.prefix_upper hM (γ.outputTest_admissible hM A) ((𝒩.prefixOrder X).reindex e h) _ hb

/-- **(36.2) on effective inputs**: Theorem 36.10 for the tests `b ≤ A(x)_n`, with `b` as a
parameter. -/
theorem finite_test (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z) (b : T ⟶ γ.gens.carrier) :
    Y.relates (b ≫ γ.basic.arrow) (lastOutput A w z) ↔ Locally T fun S e =>
      ∃ g : S ⟶ 𝒩.Prefix β.gens,
        (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
          Y.relates ((e ≫ b) ≫ γ.basic.arrow)
            (lastOutput A (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ z)) := by
  rw [← holds_outputTest, β.prefix_test hM (γ.outputTest_admissible hM A)]
  simp only [comp_lift, holds_outputTest]

end Tests

/-! ## The relations -/

/-- **The relations `m_n(g, b) ⇔ b ≤ A(g)_n`.** -/
def timedRelation (A : Causal Z 𝒩 X Y) : Subobject (γ.gens.carrier ⊗ (𝒩.Prefix β.gens ⊗ Z)) :=
  Family.changeParam (Ideal.family γ.gens)
    (lastOutput A (fst (𝒩.Prefix β.gens) Z ≫ 𝒩.mapPrefixArrow β.basic) (snd _ _) ≫ γ.incl.arrow)

theorem holds_timedRelation (A : Causal Z 𝒩 X Y) (b : T ⟶ γ.gens.carrier)
    (g : T ⟶ 𝒩.Prefix β.gens) (z : T ⟶ Z) :
    (β.timedRelation γ A).Factors (lift b (lift g z)) ↔
      Y.relates (b ≫ γ.basic.arrow) (lastOutput A (g ≫ 𝒩.mapPrefixArrow β.basic) z) := by
  refine (Family.holds_changeParam (Ideal.family γ.gens) _ b (lift g z)).trans ?_
  rw [← Category.assoc, comp_lastOutput, lift_snd, lift_fst_assoc, basic_relates]

/-- **The relations of Theorem 36.11**: uniformly semidecidable, upper in the finite prefix, with
ideals as rows, and persistent under extension by one entry. -/
structure IsTimedRelation (m : Subobject (γ.gens.carrier ⊗ (𝒩.Prefix β.gens ⊗ Z))) : Prop
    extends IsPrefixRelation m where
  /-- The relation is `Σ`-classified, uniformly in the length. -/
  admissible : Admissible ρ σ m

section Extension

variable (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]

include hM in
theorem timedRelation_isTimedRelation (A : Causal Z 𝒩 X Y) :
    β.IsTimedRelation γ (β.timedRelation γ A) where
  upper T b g g' z h hb := by
    rw [holds_timedRelation] at hb ⊢
    exact Y.trans hb (β.lastOutput_relates γ hM A ((β.basicPrefix_fullyFaithful g g').mpr h) z)
  ideal := Ideal.isIdeal γ.gens _
  persistent T b g g' z t _ hb := by
    rw [holds_timedRelation] at hb ⊢
    exact Y.trans hb (lastOutput_mono (t.map β.basic))
  admissible := admissible_of_holds_iff (admissible_pullback ρ σ
      (lift (snd _ _ ≫ fst _ _ ≫ 𝒩.mapPrefixArrow β.basic) (lift (fst _ _) (snd _ _ ≫ snd _ _)))
      (γ.outputTest_admissible hM A)) fun T x => by
    obtain ⟨b, g, z, rfl⟩ := split_triple x
    rw [holds_timedRelation, ← holds_outputTest]
    refine (holds_pull ..).trans (iff_of_eq (congrArg _ ?_))
    rw [comp_lift, comp_lift, lift_snd_assoc, lift_snd_assoc, lift_fst_assoc, lift_fst, lift_snd]

/-- **The extension `Â : Hist X^all → Hist Y^all`** of a causal map `A : Hist X → Hist Y`. -/
def timedExtension (A : Causal Z 𝒩 X Y) : Causal Z 𝒩 β.all γ.all :=
  ofPrefixRelation β.least_le (β.timedRelation_isTimedRelation γ hM A).toIsPrefixRelation

/-- **Theorem 36.11, (36.2)**: for every semantic prefix `w`,
`b ≤ Â(w)_n ⇔ ∃ g : C_n K_X. g ≤ w ∧ b ≤ A(g)_n`. -/
theorem mem_timedExtension (A : Causal Z 𝒩 X Y) (w : T ⟶ 𝒩.Prefix β.all) (z : T ⟶ Z)
    (b : T ⟶ γ.gens.carrier) :
    Ideal.Mem γ.gens b (lastOutput (β.timedExtension γ hM A) w z) ↔ Locally T fun S e =>
      ∃ g : S ⟶ 𝒩.Prefix β.gens, (𝒩.prefixOrder β.all).relates (finitePrefix g) (e ≫ w) ∧
        Y.relates ((e ≫ b) ≫ γ.basic.arrow)
          (lastOutput A (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ z)) := by
  rw [timedExtension, mem_ofPrefixRelation]
  simp only [holds_timedRelation]

/-- **Theorem 36.11, (36.2), on histories** of `X^all`. -/
theorem mem_timedExtension_history (A : Causal Z 𝒩 X Y) (x : T ⟶ Complete Z 𝒩 β.all)
    (n : T ⟶ 𝒩.N) (b : T ⟶ γ.gens.carrier) :
    γ.all.relates (b ≫ (Ideal.yoneda γ.gens).arrow)
        (term (x ≫ onComplete (β.timedExtension γ hM A)) n) ↔ Locally T fun S e =>
      ∃ g : S ⟶ 𝒩.Prefix β.gens, g ≫ 𝒩.len β.gens = e ≫ n ∧
        (𝒩.prefixOrder β.all).relates (finitePrefix g) (e ≫ upTo x n) ∧
          Y.relates ((e ≫ b) ≫ γ.basic.arrow) (lastOutput A (g ≫ 𝒩.mapPrefixArrow β.basic)
            (e ≫ x ≫ familiesBase ρ _)) := by
  rw [Ideal.yoneda_relates, term_onComplete, mem_timedExtension]
  refine ⟨fun h => h.map fun S e ⟨g, hg, k⟩ => ⟨g, ?_, hg, k⟩,
    fun h => h.map fun S e ⟨g, _, hg, k⟩ => ⟨g, hg, k⟩⟩
  rw [((finitePrefix_relates g _).mp hg).1, Category.assoc, upTo_len]

/-- `Â` has Scott-continuous prefix maps. -/
theorem timedExtension_hasScottPrefixes (A : Causal Z 𝒩 X Y) :
    HasScottPrefixes (β.timedExtension γ hM A) :=
  (ofPrefixRelation_isFinitary β.least_le _).hasScottPrefixes β.least_le β.data.separated

/-- `Â(j_X w) = j_Y(A(w))` on last outputs. -/
theorem lastOutput_timedExtension (A : Causal Z 𝒩 X Y) (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z) :
    lastOutput (β.timedExtension γ hM A) (w ≫ 𝒩.mapPrefixArrow β.incl) z =
      lastOutput A w z ≫ γ.incl.arrow :=
  Ideal.ext γ.gens fun S e b => by
    rw [comp_lastOutput, ← Category.assoc, ← Category.assoc, comp_lastOutput, mem_timedExtension,
      yoneda_incl_relates, β.finite_test γ hM]
    simp only [← Category.assoc, finitePrefix_incl_relates]

/-- `Â_n(j_X w) = j_Y(A_n(w))` on whole prefixes. -/
theorem outputs_timedExtension (A : Causal Z 𝒩 X Y) (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z) :
    outputs (β.timedExtension γ hM A) (w ≫ 𝒩.mapPrefixArrow β.incl) z =
      outputs A w z ≫ 𝒩.mapPrefixArrow γ.incl := by
  refine prefix_ext ?_ fun S e i _ => ?_
  · rw [outputs_len, Category.assoc, mapPrefixArrow_len, Category.assoc, mapPrefixArrow_len,
      outputs_len]
  · have t := (takes_cutPrefix (e ≫ w) i).map β.incl
    have t' := takes_cutPrefix ((e ≫ w) ≫ 𝒩.mapPrefixArrow β.incl) i
    rw [show ((e ≫ w) ≫ 𝒩.mapPrefixArrow β.incl) ≫ 𝒩.len β.all = (e ≫ w) ≫ 𝒩.len X by
      rw [Category.assoc, mapPrefixArrow_len]] at t'
    rw [← Category.assoc, entry_mapPrefix, comp_outputs, comp_outputs, entry_outputs_cut,
      entry_outputs_cut, ← Category.assoc, t'.unique t, lastOutput_timedExtension]

/-- **`Â` extends `A`.** -/
theorem incl_timedExtension (A : Causal Z 𝒩 X Y)
    (hX : IsMonotoneOver (D := X) (E := β.all) (fst X.carrier Z ≫ β.incl.arrow))
    (hY : IsMonotoneOver (D := Y) (E := γ.all) (fst Y.carrier Z ≫ γ.incl.arrow)) :
    historyMap (𝒩 := 𝒩) (fst X.carrier Z ≫ β.incl.arrow) hX ≫ β.timedExtension γ hM A =
      A ≫ historyMap (fst Y.carrier Z ≫ γ.incl.arrow) hY := by
  refine causal_ext fun T w z => ?_
  have e : outputs (historyMap (𝒩 := 𝒩) (fst X.carrier Z ≫ β.incl.arrow) hX) w z =
      w ≫ 𝒩.mapPrefixArrow β.incl := by
    refine prefix_ext (by rw [outputs_len, Category.assoc, mapPrefixArrow_len]) fun S d i _ => ?_
    rw [comp_outputs, entry_outputs_cut, lastOutput_historyMap, lift_fst_assoc, ← Category.assoc,
      entry_mapPrefix, (takes_cutPrefix (d ≫ w) i).last, entry_min]
  rw [lastOutput_comp, lastOutput_comp, e, lastOutput_timedExtension, lastOutput_historyMap,
    lift_fst_assoc, lastOutput]

/-- **The displayed supremum**: `Â_n(x) = ⋁ {C_n(j_Y)(A_n(g)) | g ∈ C_n K_X, g ≤ x}`. -/
theorem timedExtension_isSup (A : Causal Z 𝒩 X Y) (w : T ⟶ 𝒩.Prefix β.all) (z : T ⟶ Z)
    (v : T ⟶ 𝒩.Prefix γ.all) :
    (𝒩.prefixOrder γ.all).relates (outputs (β.timedExtension γ hM A) w z) v ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix β.gens),
        (𝒩.prefixOrder β.all).relates (finitePrefix g) (e ≫ w) →
          (𝒩.prefixOrder γ.all).relates
            (outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ z) ≫ 𝒩.mapPrefixArrow γ.incl)
              (e ≫ v) := by
  rw [(β.timedExtension_hasScottPrefixes γ hM A).outputs_isSup β.least_le]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun g =>
    imp_congr_right fun _ => ?_
  rw [← β.basicPrefix_incl g, outputs_timedExtension]

/-- **Uniqueness**: a causal map with Scott-continuous prefix maps which extends `A` is `Â`. -/
theorem timedExtension_unique (A : Causal Z 𝒩 X Y) {B : Causal Z 𝒩 β.all γ.all}
    (hB : HasScottPrefixes B) (h : ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z),
      lastOutput B (w ≫ 𝒩.mapPrefixArrow β.incl) z = lastOutput A w z ≫ γ.incl.arrow) :
    B = β.timedExtension γ hM A :=
  hB.ext β.least_le (β.timedExtension_hasScottPrefixes γ hM A) fun T g z => by
    rw [← β.basicPrefix_incl g, h, lastOutput_timedExtension]

include hM in
/-- **Theorem 36.11 (Myhill–Shepherdson for causal maps)**: every causal map
`A : Hist X → Hist Y` extends uniquely to a causal map `Hist X^all → Hist Y^all` with
Scott-continuous prefix maps. -/
theorem existsUnique_timedExtension (A : Causal Z 𝒩 X Y) :
    ∃! B : Causal Z 𝒩 β.all γ.all, HasScottPrefixes B ∧
      ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix X) (z : T ⟶ Z),
        lastOutput B (w ≫ 𝒩.mapPrefixArrow β.incl) z = lastOutput A w z ≫ γ.incl.arrow :=
  ⟨β.timedExtension γ hM A, ⟨β.timedExtension_hasScottPrefixes γ hM A,
    fun _ w z => β.lastOutput_timedExtension γ hM A w z⟩,
      fun _ h => β.timedExtension_unique γ hM A h.1 h.2⟩

/-! ## Identities, composition and substitution -/

theorem timedExtension_id :
    β.timedExtension β hM (𝟙 (historyDiagram Z 𝒩 X)) = 𝟙 (historyDiagram Z 𝒩 β.all) :=
  (β.timedExtension_unique β hM _ HasScottPrefixes.id fun T w z => by
    rw [lastOutput_id, lastOutput_id, lastOf, entry_mapPrefix, Category.assoc,
      mapPrefixArrow_len]).symm

theorem timedExtension_comp (A : Causal Z 𝒩 X Y) (B : Causal Z 𝒩 Y W) :
    β.timedExtension δ hM (A ≫ B) = β.timedExtension γ hM A ≫ γ.timedExtension δ hM B :=
  (β.timedExtension_unique δ hM _ ((β.timedExtension_hasScottPrefixes γ hM A).comp
    (γ.timedExtension_hasScottPrefixes δ hM B)) fun T w z => by
      rw [lastOutput_comp, lastOutput_comp, outputs_timedExtension, lastOutput_timedExtension]).symm

theorem timedExtension_reparam (f : Z' ⟶ Z) (A : Causal Z 𝒩 X Y) :
    β.timedExtension γ hM (reparam f A) = reparam f (β.timedExtension γ hM A) :=
  (β.timedExtension_unique γ hM _ ((β.timedExtension_hasScottPrefixes γ hM A).reparam f)
    fun T w z => by
      rw [lastOutput_reparam, lastOutput_reparam, lastOutput_timedExtension]).symm

/-! ## The relations are precisely those of the theorem -/

omit [HasFiniteCoproducts C] in
/-- The causal map of a relation: the union of the rows over `g ≤ x_{≤n}` is a semidecidable
ideal, hence a point of `Y`. -/
theorem exists_ofTimedRelation {m : Subobject (γ.gens.carrier ⊗ (𝒩.Prefix β.gens ⊗ Z))}
    (hm : β.IsTimedRelation γ m) (hM : ModelPrinciples ρ σ 𝒩) :
    ∃ A : Causal Z 𝒩 X Y, β.timedRelation γ A = m := by
  let i : 𝒩.Prefix X ⊗ Z ⟶ 𝒩.Prefix β.all ⊗ Z := 𝒩.mapPrefixArrow β.incl ▷ Z
  let F : Subobject (γ.gens.carrier ⊗ (𝒩.Prefix X ⊗ Z)) :=
    Family.changeParam (unionRelation m) i
  have hF : ∀ {V : C} (b : V ⟶ γ.gens.carrier) (w : V ⟶ 𝒩.Prefix X) (z : V ⟶ Z),
      F.Factors (lift b (lift w z)) ↔ Locally V fun S e => ∃ g : S ⟶ 𝒩.Prefix β.gens,
        (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
          m.Factors (lift (e ≫ b) (lift g (e ≫ z))) := fun b w z => by
    refine (Family.holds_changeParam (unionRelation m) i b (lift w z)).trans ?_
    rw [lift_whiskerRight]
    refine (holds_unionRelation m b _ z).trans ?_
    simp only [← Category.assoc, finitePrefix_incl_relates]
  have hI : Ideal.IsIdeal γ.gens F := by
    have h := unionRelation_isIdeal β.least_le hm.toIsPrefixRelation
    refine ⟨fun j a c hac hc => ?_, fun j => ?_, fun j a c ha hc => ?_⟩
    · rw [Family.holds_changeParam] at hc ⊢
      exact h.lower _ hac hc
    · refine (h.inhabited (j ≫ i)).map fun V e ⟨a, ha⟩ => ⟨a, ?_⟩
      rwa [Family.holds_changeParam, Category.assoc]
    · rw [Family.holds_changeParam] at ha hc
      refine (h.directed _ ha hc).map fun V e ⟨x, hx, l⟩ => ⟨x, ?_, l⟩
      rwa [Family.holds_changeParam, Category.assoc]
  have hσ : Admissible ρ σ F := by
    refine admissible_of_holds_iff ((isSemidecidableBasis_prefixOrder hM β.data).overt _
      (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) β.basicBelow ⊓
        pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))) m)
      (admissible_inf hM.dominance (admissible_pullback ρ σ _ (β.basicBelow_admissible hM))
        (admissible_pullback ρ σ _ hm.admissible))) fun T x => ?_
    obtain ⟨b, w, z, rfl⟩ := split_triple x
    refine (holds_existsOn ..).trans (Iff.trans ?_ (hF b w z).symm)
    have c : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix β.gens),
        (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) β.basicBelow ⊓
          pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
            m).Factors (lift g (e ≫ lift b (lift w z))) ↔
        ((𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
          m.Factors (lift (e ≫ b) (lift g (e ≫ z)))) := fun e g => by
      rw [holds_inf, holds_pull, holds_pull]
      simp only [comp_lift, lift_fst, lift_snd_assoc, lift_snd, holds_basicBelow]
    exact ⟨fun h => h.map fun S e ⟨g, k⟩ => ⟨g, (c e g).mp k⟩,
      fun h => h.map fun S e ⟨g, k⟩ => ⟨g, (c e g).mpr k⟩⟩
  obtain ⟨f, hf⟩ := γ.exists_of_admissible hM F hI hσ
  have mem : ∀ {V : C} (b : V ⟶ γ.gens.carrier) (w : V ⟶ 𝒩.Prefix X) (z : V ⟶ Z),
      Y.relates (b ≫ γ.basic.arrow) (lift w z ≫ f) ↔ F.Factors (lift b (lift w z)) :=
    fun b w z => by
      rw [basic_relates, Category.assoc, hf, Ideal.mem_encode]
  have mono : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix X) (n : T ⟶ 𝒩.N) (z : T ⟶ Z), Takes w n w' →
      Y.relates (lift w' z ≫ f) (lift w z ≫ f) := fun T w w' n z t =>
    (γ.relates_iff _ _).mpr fun S e b h => by
      rw [← Category.assoc, comp_lift, mem, hF] at h ⊢
      refine h.map fun V d ⟨g, hg, k⟩ => ?_
      rw [← finitePrefix_incl_relates] at hg
      have t' := ((t.comp e).comp d).map β.incl
      obtain ⟨g', tg, _, hg'⟩ := exists_extend_below t' hg
      exact ⟨g', (β.finitePrefix_incl_relates g' _).mp hg', hm.toIsPrefixRelation.takes tg k⟩
  refine ⟨causalOf f mono, eq_of_holds fun T x => ?_⟩
  obtain ⟨b, g, z, rfl⟩ := split_triple x
  rw [holds_timedRelation, lastOutput_causalOf, mem, hF]
  constructor
  · rintro ⟨S, e, he, g', hg', k⟩
    refine holds_of_cover e ?_
    rw [comp_lift, comp_lift]
    refine hm.upper _ _ _ _ ((β.basicPrefix_fullyFaithful g' (e ≫ g)).mp ?_) k
    rwa [Category.assoc]
  · intro h
    refine Locally.here ⟨g, ?_, by rwa [Category.id_comp, Category.id_comp]⟩
    rw [Category.id_comp]
    exact (𝒩.prefixOrder _).refl _

include hM in
theorem timedRelation_injective {A B : Causal Z 𝒩 X Y}
    (h : β.timedRelation γ A = β.timedRelation γ B) : A = B :=
  causal_ext fun T w z => γ.ext fun S e b => by
    rw [comp_lastOutput, comp_lastOutput, β.finite_test γ hM, β.finite_test γ hM]
    simp only [← holds_timedRelation, h]

variable (Z) in
/-- **Theorem 36.11, the relations**: causal maps `Hist X → Hist Y` correspond to the uniformly
semidecidable relations `m_n(g, b)` which are upper in `g`, have ideals as rows in `b`, and persist
under extension of `g` by one entry. -/
def timedRelationEquiv : Causal Z 𝒩 X Y ≃
    {m : Subobject (γ.gens.carrier ⊗ (𝒩.Prefix β.gens ⊗ Z)) // β.IsTimedRelation γ m} :=
  Equiv.ofBijective (fun A => ⟨β.timedRelation γ A, β.timedRelation_isTimedRelation γ hM A⟩)
    ⟨fun _ _ h => β.timedRelation_injective γ hM (congrArg Subtype.val h),
      fun m => (β.exists_ofTimedRelation γ m.property hM).imp fun _ h => Subtype.ext h⟩

theorem timedRelationEquiv_apply (A : Causal Z 𝒩 X Y) :
    (β.timedRelationEquiv Z γ hM A).val = β.timedRelation γ A := rfl

/-! ## The test for a whole output prefix -/

/-- **Whole output prefixes**: `h ≤ Â_n(w) ⇔ ∃ g : C_n K_X. g ≤ w ∧ h ≤ A_n(g)`. -/
theorem finite_le_timedExtension (A : Causal Z 𝒩 X Y) (w : T ⟶ 𝒩.Prefix β.all) (z : T ⟶ Z)
    (h : T ⟶ 𝒩.Prefix γ.gens) :
    (𝒩.prefixOrder γ.all).relates (finitePrefix h) (outputs (β.timedExtension γ hM A) w z) ↔
      Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix β.gens,
        (𝒩.prefixOrder β.all).relates (finitePrefix g) (e ≫ w) ∧
          (𝒩.prefixOrder Y).relates ((e ≫ h) ≫ 𝒩.mapPrefixArrow γ.basic)
            (outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ z)) := by
  rw [(β.timedExtension_hasScottPrefixes γ hM A).finite_le_outputs β.least_le γ.least_le
    γ.data.separated]
  have c : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix β.gens),
      (𝒩.prefixOrder γ.all).relates (finitePrefix (e ≫ h))
        (outputs (β.timedExtension γ hM A) (finitePrefix g) (e ≫ z)) ↔
      (𝒩.prefixOrder Y).relates ((e ≫ h) ≫ 𝒩.mapPrefixArrow γ.basic)
        (outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ z)) := fun e g => by
    rw [← β.basicPrefix_incl g, outputs_timedExtension, finitePrefix_incl_relates]
  simp only [c]

omit [HasFiniteCoproducts C] in
/-- **On a finite input `g` the test for the whole output prefix is the conjunction
`⋀_{i ≤ n} m_i(g_{≤i}, h_i)`.** -/
theorem finite_le_outputs_iff (A : Causal Z 𝒩 X Y) (g : T ⟶ 𝒩.Prefix β.gens) (z : T ⟶ Z)
    (h : T ⟶ 𝒩.Prefix γ.gens) :
    (𝒩.prefixOrder Y).relates (h ≫ 𝒩.mapPrefixArrow γ.basic)
        (outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) z) ↔
      h ≫ 𝒩.len γ.gens = g ≫ 𝒩.len β.gens ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
        𝒩.le.Factors (lift i (e ≫ h ≫ 𝒩.len γ.gens)) → (β.timedRelation γ A).Factors
          (lift (entry (e ≫ h) i) (lift (lift i (e ≫ g) ≫ 𝒩.cutPrefix β.gens) (e ≫ z))) := by
  have c : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), (β.timedRelation γ A).Factors
      (lift (entry (e ≫ h) i) (lift (lift i (e ≫ g) ≫ 𝒩.cutPrefix β.gens) (e ≫ z))) ↔
      Y.relates (entry (e ≫ h ≫ 𝒩.mapPrefixArrow γ.basic) i)
        (entry (e ≫ outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) z) i) := fun e i => by
    have t := (takes_cutPrefix (e ≫ g) i).map β.basic
    have t' := takes_cutPrefix ((e ≫ g) ≫ 𝒩.mapPrefixArrow β.basic) i
    rw [show ((e ≫ g) ≫ 𝒩.mapPrefixArrow β.basic) ≫ 𝒩.len X = (e ≫ g) ≫ 𝒩.len β.gens by
      rw [Category.assoc, mapPrefixArrow_len]] at t'
    rw [holds_timedRelation, ← Category.assoc e h, entry_mapPrefix, comp_outputs,
      entry_outputs_cut, ← Category.assoc e g, t'.unique t]
  have l : (h ≫ 𝒩.mapPrefixArrow γ.basic) ≫ 𝒩.len Y = h ≫ 𝒩.len γ.gens := by
    rw [Category.assoc, mapPrefixArrow_len]
  have l' : outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) z ≫ 𝒩.len Y = g ≫ 𝒩.len β.gens := by
    rw [outputs_len, Category.assoc, mapPrefixArrow_len]
  constructor
  · intro k
    have k' := (𝒩.prefixOrder_relates _ _ _).mp k
    exact ⟨by rw [← l, k'.1, l'], fun S e i _ => (c e i).mpr (k'.2 e i)⟩
  · rintro ⟨hl, k⟩
    exact prefix_le_of_le (by rw [l, l', hl]) fun S e i hi => (c e i).mp (k e i (by rwa [← l]))

end Extension

end ComputationBasis

end EffectiveDomainTheory
