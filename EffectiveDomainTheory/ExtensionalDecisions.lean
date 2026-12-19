import EffectiveDomainTheory.IntrinsicModels
import EffectiveDomainTheory.PresentationFibration

/-!
# Conservativity of extensional decisions (Part I, §§7.2.4–7.2.5)

Let `q : B ↠ P` be a regular epimorphism, read as an interpretation of names.

* `Respects q u`: the arrow `u : B × Γ → V` has equal values on names of equal denotation.
  `respects_iff_kernelPair` is the equation on the kernel pair of `q`.
* **Proposition 7.10.** `existsUnique_descent`: `u` descends to `P × Γ` exactly when it respects
  denotation. `descentEquiv` and `descend_reindex`: pullback and descent are inverse, naturally in
  the parameter. `descentIsLimit` is the internal form: `V^P` is the equalizer of the two
  restrictions `V^B ⇉ V^(B ×_P B)`. With `V = 2` and `V = Σ` these are the two kinds of classifier.
  `decidablePredicateEquiv` and `positivePredicateEquiv` state the same for predicates.
* **Index form of Rice** for every presentation of `P` and of `W`: `IndexTheory.rice`,
  `IndexTheory.rice_subsets`. No decider of halting on names: `IndexTheory.halting`.
* **Positive saturated predicates** are the finite-information observations:
  `indexObservationEquiv`, `factors_iff_finite_index`.
* **§7.2.5.** For `t : B → B` the regular image of `(q, t ≫ q)` is a total relation
  (`nameRelation_isTotal`). It is the graph of a map exactly when `t ≫ q` respects denotation
  (`graphImage_functional_iff`). In the models it has a fixed point
  (`exists_interpreted_fixedPoint`).
* `NativeComparison.indexTheory`, `Oracle.indexTheory`: the statements in the effective topos and in
  its oracle-effective versions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Realizability
open EffectiveTopos.Partiality IndexedLogic InternalLogic

namespace Descent

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {B P V S T Γ Δ : C}

/-! ## Arrows that respect denotation -/

/-- `u : B × Γ → V` **respects denotation** along `q : B → P`. -/
def Respects (q : B ⟶ P) (u : B ⊗ Γ ⟶ V) : Prop :=
  ∀ ⦃T : C⦄ (b b' : T ⟶ B) (γ : T ⟶ Γ), b ≫ q = b' ≫ q → lift b γ ≫ u = lift b' γ ≫ u

/-- `u` respects denotation exactly when it equalizes the kernel pair of `q`. -/
theorem respects_iff_kernelPair (q : B ⟶ P) (u : B ⊗ Γ ⟶ V) :
    Respects q u ↔ pullback.fst q q ▷ Γ ≫ u = pullback.snd q q ▷ Γ ≫ u := by
  constructor
  · intro h
    have k := h (fst _ Γ ≫ pullback.fst q q) (fst _ Γ ≫ pullback.snd q q) (snd _ Γ)
      (by rw [Category.assoc, Category.assoc, pullback.condition])
    have e : ∀ f : pullback q q ⟶ B, lift (fst _ Γ ≫ f) (snd _ Γ) = f ▷ Γ := fun f => by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rwa [e, e] at k
  · intro h T b b' γ hb
    have k := congrArg (lift (pullback.lift b b' hb) γ ≫ ·) h
    simpa only [← Category.assoc, lift_whiskerRight, pullback.lift_fst, pullback.lift_snd] using k

omit [Regular C] in
theorem respects_comp (q : B ⟶ P) (c : P ⊗ Γ ⟶ V) : Respects q (q ▷ Γ ≫ c) := fun T b b' γ h => by
  rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, lift_whiskerRight, h]

omit [Regular C] in
/-- Reindexing of the parameter. -/
theorem Respects.reindex {q : B ⟶ P} {u : B ⊗ Γ ⟶ V} (h : Respects q u) (t : Δ ⟶ Γ) :
    Respects q (B ◁ t ≫ u) := fun T b b' γ hb => by
  rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft]
  exact h b b' _ hb

variable (q : B ⟶ P) [IsRegularEpi q]

/-- **Proposition 7.10**: an arrow on names descends to `P`, uniquely, exactly when it respects
denotation. The codomain is unchanged, so a 2-classifier descends to a 2-classifier and a
`Σ`-classifier to a `Σ`-classifier. -/
theorem existsUnique_descent (u : B ⊗ Γ ⟶ V) :
    (∃! c : P ⊗ Γ ⟶ V, q ▷ Γ ≫ c = u) ↔ Respects q u := by
  constructor
  · rintro ⟨c, rfl, -⟩
    exact respects_comp q c
  · intro h
    refine (InternalLogic.descends_iff (q ▷ Γ) u).mpr ?_
    have k := pullback.condition (f := q ▷ Γ) (g := q ▷ Γ)
    have k₁ := congrArg (· ≫ fst P Γ) k
    have k₂ := congrArg (· ≫ snd P Γ) k
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at k₁ k₂
    have e := h (pullback.fst (q ▷ Γ) (q ▷ Γ) ≫ fst B Γ) (pullback.snd (q ▷ Γ) (q ▷ Γ) ≫ fst B Γ)
      (pullback.fst (q ▷ Γ) (q ▷ Γ) ≫ snd B Γ) (by simpa only [Category.assoc] using k₁)
    rw [← comp_lift, lift_fst_snd, Category.comp_id, k₂, ← comp_lift, lift_fst_snd,
      Category.comp_id] at e
    exact e

/-- The descent of an arrow that respects denotation. -/
def descend (u : B ⊗ Γ ⟶ V) (h : Respects q u) : P ⊗ Γ ⟶ V :=
  ((existsUnique_descent q u).mpr h).choose

@[reassoc (attr := simp)]
theorem whisker_descend (u : B ⊗ Γ ⟶ V) (h : Respects q u) : q ▷ Γ ≫ descend q u h = u :=
  ((existsUnique_descent q u).mpr h).choose_spec.1

theorem descend_unique (u : B ⊗ Γ ⟶ V) (h : Respects q u) {c : P ⊗ Γ ⟶ V} (hc : q ▷ Γ ≫ c = u) :
    c = descend q u h := ((existsUnique_descent q u).mpr h).choose_spec.2 c hc

theorem lift_descend (u : B ⊗ Γ ⟶ V) (h : Respects q u) (b : T ⟶ B) (γ : T ⟶ Γ) :
    lift (b ≫ q) γ ≫ descend q u h = lift b γ ≫ u := by
  rw [← lift_whiskerRight, Category.assoc, whisker_descend]

/-- **Proposition 7.10**: pullback and descent are inverse. -/
def descentEquiv (Γ V : C) : (P ⊗ Γ ⟶ V) ≃ {u : B ⊗ Γ ⟶ V // Respects q u} where
  toFun c := ⟨q ▷ Γ ≫ c, respects_comp q c⟩
  invFun u := descend q u.1 u.2
  left_inv _ := (descend_unique q _ _ rfl).symm
  right_inv u := Subtype.ext (whisker_descend q u.1 u.2)

/-- **Proposition 7.10**, parameters: descent commutes with substitution. -/
theorem descend_reindex (u : B ⊗ Γ ⟶ V) (h : Respects q u) (t : Δ ⟶ Γ) :
    descend q (B ◁ t ≫ u) (h.reindex t) = P ◁ t ≫ descend q u h := by
  refine (descend_unique q _ _ ?_).symm
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, whisker_descend]

section Internal

variable [MonoidalClosed C]

omit [IsRegularEpi q] in
theorem pre_kernelPair (V : C) : Code.pre (Z := V) q ≫ Code.pre (pullback.fst q q) =
    Code.pre q ≫ Code.pre (pullback.snd q q) := by
  rw [Code.pre_comp, Code.pre_comp, pullback.condition]

/-- **Proposition 7.10, internally**: `V^P` is the equalizer of the two restrictions of `V^B` to the
kernel pair of `q`. -/
def descentIsLimit (V : C) : IsLimit (Fork.ofι (Code.pre (Z := V) q) (pre_kernelPair q V)) :=
  Fork.IsLimit.mk' _ fun s => by
    have hs : Respects q (MonoidalClosed.uncurry s.ι) := by
      rw [respects_iff_kernelPair]
      have h := s.condition
      refine Eq.trans (Eq.trans ?_ (congrArg MonoidalClosed.uncurry h)) ?_
      · rw [← MonoidalClosed.curry_injective.eq_iff, MonoidalClosed.curry_uncurry]
        exact Code.ext fun T e x => by
          rw [Code.curry_ev, ← Category.assoc e, Code.pre_ev, ← Category.assoc,
            lift_whiskerRight, Code.uncurry_ev]
      · rw [← MonoidalClosed.curry_injective.eq_iff, MonoidalClosed.curry_uncurry]
        exact Code.ext fun T e x => by
          rw [Code.curry_ev, ← Category.assoc e, Code.pre_ev, ← Category.assoc,
            lift_whiskerRight, Code.uncurry_ev]
    refine ⟨MonoidalClosed.curry (descend q _ hs), ?_, fun {m} hm => ?_⟩
    · exact Code.ext fun T e x => by
        rw [Fork.ι_ofι, ← Category.assoc e, Code.pre_ev, Code.curry_ev, lift_descend,
          Code.uncurry_ev]
    · rw [← MonoidalClosed.uncurry_injective.eq_iff, MonoidalClosed.uncurry_curry]
      refine descend_unique q _ hs ?_
      rw [← hm, Fork.ι_ofι, ← MonoidalClosed.curry_injective.eq_iff, MonoidalClosed.curry_uncurry]
      exact Code.ext fun T e x => by
        rw [Code.curry_ev, ← Category.assoc e, Code.pre_ev, ← Category.assoc, lift_whiskerRight,
          Code.uncurry_ev]

end Internal

/-! ## Predicates -/

/-- `K ⊆ B × Γ` is **saturated** along `q`: it contains every name of equal denotation. -/
def Saturated (q : B ⟶ P) (K : Subobject (B ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (b b' : T ⟶ B) (γ : T ⟶ Γ), b ≫ q = b' ≫ q → K.Factors (lift b γ) →
    K.Factors (lift b' γ)

theorem saturated_pull (q : B ⟶ P) (D : Subobject (P ⊗ Γ)) :
    Saturated q (pull (q ▷ Γ) D) := fun T b b' γ h hb => by
  rw [holds_pull, lift_whiskerRight] at hb ⊢
  rwa [← h]

/-- The descent of a saturated predicate, its direct image. -/
def descendPredicate (K : Subobject (B ⊗ Γ)) : Subobject (P ⊗ Γ) :=
  (Subobject.«exists» (q ▷ Γ)).obj K

omit [IsRegularEpi q] in
theorem pull_descendPredicate {K : Subobject (B ⊗ Γ)} (h : Saturated q K) :
    pull (q ▷ Γ) (descendPredicate q K) = K := by
  refine eq_of_holds fun T x => ?_
  rw [holds_pull, descendPredicate, holds_exists]
  constructor
  · rintro ⟨S, e, he, y, hy, hK⟩
    refine holds_of_cover e ?_
    have h₁ := congrArg (· ≫ fst P Γ) hy
    have h₂ := congrArg (· ≫ snd P Γ) hy
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at h₁ h₂
    have k := h (y ≫ fst B Γ) (e ≫ x ≫ fst B Γ) (y ≫ snd B Γ)
      (by simpa only [Category.assoc] using h₁)
    rw [← comp_lift, lift_fst_snd, Category.comp_id, h₂, ← Category.assoc, ← Category.assoc,
      ← comp_lift, lift_fst_snd, Category.comp_id] at k
    exact k hK
  · exact fun hx => Locally.here ⟨x, (Category.id_comp _).symm, hx⟩

theorem descendPredicate_pull (D : Subobject (P ⊗ Γ)) :
    descendPredicate q (pull (q ▷ Γ) D) = D := exists_pullback_cover (q ▷ Γ) D

variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

omit [CartesianMonoidalCategory C] in
/-- Admissibility is detected along a cover. -/
theorem admissible_pull_cover_iff {X Y : C} (e : X ⟶ Y) [IsRegularEpi e] (D : Subobject Y) :
    Admissible ρ σ (pull e D) ↔ Admissible ρ σ D := by
  refine ⟨fun h => ?_, admissible_pullback ρ σ e⟩
  have k := (Truth.admissible_homEquiv_iff (ρ := ρ) (σ := σ) (e ≫ ρ.homEquiv.symm D)).mp (by
    rw [ρ.homEquiv_comp, Equiv.apply_symm_apply]
    exact h)
  have k' := (Truth.admissible_homEquiv_iff (ρ := ρ) (σ := σ) (ρ.homEquiv.symm D)).mpr
    (holds_of_cover e k)
  rwa [Equiv.apply_symm_apply] at k'

/-- **Proposition 7.10 for `Σ`-predicates**: the positive predicates on `P × Γ` are the positive
saturated predicates on names. -/
def positivePredicateEquiv (Γ : C) : {D : Subobject (P ⊗ Γ) // Admissible ρ σ D} ≃
    {K : Subobject (B ⊗ Γ) // Admissible ρ σ K ∧ Saturated q K} where
  toFun D := ⟨pull (q ▷ Γ) D.1, admissible_pullback ρ σ _ D.2, saturated_pull q D.1⟩
  invFun K := ⟨descendPredicate q K.1, (admissible_pull_cover_iff (q ▷ Γ) _).mp (by
    rw [pull_descendPredicate q K.2.2]
    exact K.2.1)⟩
  left_inv D := Subtype.ext (descendPredicate_pull q D.1)
  right_inv K := Subtype.ext (pull_descendPredicate q K.2.2)

section Decidable

variable [MonoidalClosed C]

/-- Decidability is detected along a cover. -/
theorem isDecidable_pull_cover_iff {X Y : C} (e : X ⟶ Y) [IsRegularEpi e] (D : Subobject Y) :
    Truth.IsDecidable ρ (pull e D) ↔ Truth.IsDecidable ρ D := by
  refine ⟨fun h => ?_, fun h => h.pull e⟩
  have k : Truth.name ρ (pull e D) = e ≫ Truth.name ρ D := Truth.ext (ρ := ρ) fun T x => by
    rw [Truth.holds_name, holds_pull, ← Category.assoc, Truth.holds_name]
  unfold Truth.IsDecidable at h ⊢
  rw [k] at h
  exact holds_of_cover e h

/-- **Proposition 7.10 for decidable predicates**: the decidable predicates on `P × Γ` are the
decidable saturated predicates on names. -/
def decidablePredicateEquiv (Γ : C) : {D : Subobject (P ⊗ Γ) // Truth.IsDecidable ρ D} ≃
    {K : Subobject (B ⊗ Γ) // Truth.IsDecidable ρ K ∧ Saturated q K} where
  toFun D := ⟨pull (q ▷ Γ) D.1, D.2.pull _, saturated_pull q D.1⟩
  invFun K := ⟨descendPredicate q K.1, (isDecidable_pull_cover_iff (q ▷ Γ) _).mp (by
    rw [pull_descendPredicate q K.2.2]
    exact K.2.1)⟩
  left_inv D := Subtype.ext (descendPredicate_pull q D.1)
  right_inv K := Subtype.ext (pull_descendPredicate q K.2.2)

end Decidable

end Descent

/-! ## §7.2.5: the total relation of a name transformation -/

namespace Relational

open Descent

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {B D T Γ : C}

/-- **§7.2.5**: the regular image of `(q, t ≫ q)` is a total semantic relation. -/
theorem nameRelation_isTotal (q : B ⟶ D) [IsRegularEpi q] (t : B ⊗ Γ ⟶ B) :
    IsTotal (graphImage q (t ≫ q)) := isTotal_graphImage q _

/-- **§7.2.5**: the relation is single valued, the graph of a semantic map, exactly when the
transformation respects denotation. -/
theorem graphImage_functional_iff (q : B ⟶ D) (h : B ⊗ Γ ⟶ D) :
    (∀ ⦃T : C⦄ (x y y' : T ⟶ D) (γ : T ⟶ Γ), (graphImage q h).Factors (lift (lift x y) γ) →
      (graphImage q h).Factors (lift (lift x y') γ) → y = y') ↔ Respects q h := by
  constructor
  · intro k T b b' γ hb
    refine k (b ≫ q) _ _ γ ((holds_graphImage ..).mpr (Locally.here ⟨b, ?_, ?_⟩))
      ((holds_graphImage ..).mpr (Locally.here ⟨b', ?_, ?_⟩)) <;>
      simp only [Category.id_comp, hb]
  · intro k T x y y' γ hy hy'
    refine eq_of_locally (((holds_graphImage ..).mp hy).bind fun S e ⟨b, h₁, h₂⟩ => ?_)
    have hy'' := holds_precomp hy' e
    rw [comp_lift, comp_lift] at hy''
    refine ((holds_graphImage ..).mp hy'').map fun V d ⟨b', h₁', h₂'⟩ => ?_
    have e₁ := k (d ≫ b) b' (d ≫ e ≫ γ) (by rw [Category.assoc, h₁, h₁'])
    rw [← comp_lift, Category.assoc, h₂, h₂'] at e₁
    simpa only [Category.assoc] using e₁

end Relational

/-! ## The consequences in the effective models -/

section Models

open ObservedPreorder (underlying restrictObs)
open ObservedDcpo (pts)
open FunctionObject Descent

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C}

/-- **§7.2.4**, the consequences of Proposition 7.10 for every presentation `q : B ↠ P` of the
object of partial functions and every presentation of the object `W` of enumerable subsets. -/
structure IndexTheory (hM : ModelPrinciples ρ σ 𝒩)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) : Prop where
  /-- **Rice, index form**: a decision on names that respects denotation is constant. -/
  rice : ∀ ⦃B : C⦄ (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q] ⦃Γ : C⦄
    (d : B ⊗ Γ ⟶ (Two.obj ρ).carrier), Respects q d →
      ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd B Γ ≫ c
  /-- The same for `W`. -/
  rice_subsets : ∀ ⦃B : C⦄ (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C))
    [IsRegularEpi q] ⦃Γ : C⦄ (d : B ⊗ Γ ⟶ (Two.obj ρ).carrier), Respects q d →
      ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd B Γ ≫ c
  /-- **No decider of halting on names**: a decider descends on the program argument. -/
  halting : ∀ ⦃B : C⦄ (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q] ⦃Γ : C⦄
    (b : (B ⊗ 𝒩.N) ⊗ Γ ⟶ (Two.obj ρ).carrier),
      (∀ ⦃T : C⦄ (c : T ⟶ B) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
        lift (lift c n) γ ≫ b = toUnit T ≫ Two.one ρ ↔ Truth.Holds ρ (lift (c ≫ q) n ≫
          FunctionObject.halting σ 𝒩 hM.dominance hM.bot_mem hM.overt L ≫ σ.arrow)) →
      Truth.Degenerate ρ Γ
  /-- Divergence on names is not a `Σ`-predicate. -/
  halting_no_complement : ∀ ⦃B : C⦄ (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C))
    [IsRegularEpi q] ⦃Γ : C⦄ (K : Subobject ((B ⊗ 𝒩.N) ⊗ Γ)),
      Truth.IsComplementary ρ (pull (fst (B ⊗ 𝒩.N) Γ ≫ q ▷ 𝒩.N)
        (Partial.extent (L := L) (usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L))) K →
      Truth.Degenerate ρ Γ
  /-- **Positive saturated predicates are finite-information observations.** -/
  observation : ∀ ⦃B : C⦄ (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q]
    ⦃Γ : C⦄ (u : B ⊗ Γ ⟶ (σ : C)), Respects q u →
      ∃! U : Γ ⟶ ((observed σ 𝒩 hM.dominance).obs : C), ∀ ⦃T : C⦄ (c : T ⟶ B) (γ : T ⟶ Γ),
        lift (γ ≫ U) (c ≫ q) ≫ Points.observe σ (underlying (observed σ 𝒩 hM.dominance)).carrier
          (underlying (observed σ 𝒩 hM.dominance)).obs = lift c γ ≫ u
  /-- The same for `W`. -/
  observation_subsets : ∀ ⦃B : C⦄
    (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q]
    ⦃Γ : C⦄ (u : B ⊗ Γ ⟶ (σ : C)), Respects q u →
      ∃! U : Γ ⟶ ((EnumerableSubsets.observed σ 𝒩 hM.dominance).obs : C),
        ∀ ⦃T : C⦄ (c : T ⟶ B) (γ : T ⟶ Γ), lift (γ ≫ U) (c ≫ q) ≫ Points.observe σ
          (underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).carrier
            (underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).obs = lift c γ ≫ u
  /-- **§7.2.5**: every name transformation has a fixed point after denotation. -/
  fixedPoint : ∀ ⦃B : C⦄ (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q]
    ⦃Γ : C⦄ (t : B ⊗ Γ ⟶ B),
      Locally Γ (fun S e => ∃ b : S ⟶ B, b ≫ q = (lift b e ≫ t) ≫ q)
  /-- The same for `W`. -/
  fixedPoint_subsets : ∀ ⦃B : C⦄
    (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)) [IsRegularEpi q]
    ⦃Γ : C⦄ (t : B ⊗ Γ ⟶ B),
      Locally Γ (fun S e => ∃ b : S ⟶ B, b ≫ q = (lift b e ≫ t) ≫ q)

namespace ModelPrinciples

variable (hM : ModelPrinciples ρ σ 𝒩)

omit [MonoidalClosed C] [HasFiniteCoproducts C] in
/-- Constancy descends along a cover. -/
private theorem constant_of_descent {B P Γ V : C} (q : B ⟶ P) [IsRegularEpi q]
    (k : ∀ d : P ⊗ Γ ⟶ V, ∃! c : Γ ⟶ V, d = snd P Γ ≫ c) (d : B ⊗ Γ ⟶ V) (h : Respects q d) :
    ∃! c : Γ ⟶ V, d = snd B Γ ≫ c := by
  obtain ⟨c, hc, hu⟩ := k (descend q d h)
  have e : ∀ c : Γ ⟶ V, d = snd B Γ ≫ c ↔ descend q d h = snd P Γ ≫ c := fun c => by
    rw [← cancel_epi (q ▷ Γ), whisker_descend, whiskerRight_snd_assoc]
  exact ⟨c, (e c).mpr hc, fun c' hc' => hu c' ((e c').mp hc')⟩

omit [HasFiniteCoproducts C] in
/-- A saturated positive predicate on names is the restriction of a unique observation. -/
private theorem observation_of_descent {B : C} {D : ObservedDcpo ρ σ} (q : B ⟶ (pts D : C))
    [IsRegularEpi q] {Γ : C}
    (k : ∀ u : (pts D : C) ⊗ Γ ⟶ (σ : C), ∃! U : Γ ⟶ (D.obs : C), ∀ ⦃T : C⦄ (I : T ⟶ (pts D : C))
      (γ : T ⟶ Γ), lift (γ ≫ U) I ≫ Points.observe σ (underlying D).carrier (underlying D).obs =
        lift I γ ≫ u) (u : B ⊗ Γ ⟶ (σ : C)) (h : Respects q u) :
    ∃! U : Γ ⟶ (D.obs : C), ∀ ⦃T : C⦄ (c : T ⟶ B) (γ : T ⟶ Γ), lift (γ ≫ U) (c ≫ q) ≫
      Points.observe σ (underlying D).carrier (underlying D).obs = lift c γ ≫ u := by
  obtain ⟨U, hU, hu⟩ := k (descend q u h)
  refine ⟨U, fun T c γ => (hU (c ≫ q) γ).trans (lift_descend q u h c γ), fun U' hU' => hu U' ?_⟩
  intro T I γ
  let r := localRepresentative q I
  have := r.isRegularEpi
  refine (cancel_epi r.cover).mp ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, ← r.comm, lift_descend,
    ← Category.assoc]
  exact hU' r.representative (r.cover ≫ γ)

/-- **The index theory from the model principles.** -/
theorem indexTheory (L : ∀ A : C, PartialMapClassifier ρ σ A) : IndexTheory hM L where
  rice _ q _ _ d h := constant_of_descent q hM.decision_computation d h
  rice_subsets _ q _ _ d h := constant_of_descent q hM.decision_subsets d h
  halting B q _ Γ b h := by
    refine hM.halting_not_decidable L (Γ := Γ) ?_
    refine (isDecidable_pull_cover_iff ((q ▷ 𝒩.N) ▷ Γ) _).mp ?_
    refine (Two.isDecidable_support b).of_eq (eq_of_holds fun T x => ?_)
    have e : x = lift (lift (x ≫ fst _ _ ≫ fst _ _) (x ≫ fst _ _ ≫ snd _ _)) (x ≫ snd _ _) := by
      rw [← comp_lift, ← comp_lift, lift_comp_fst_snd, lift_fst_snd, Category.comp_id]
    rw [e, Two.holds_support, h, holds_halting_iff_extent, holds_pull, holds_pull,
      lift_whiskerRight, lift_whiskerRight, lift_fst]
  halting_no_complement B q _ Γ K h := by
    refine hM.halting_not_decidable L (Γ := Γ) ?_
    refine (isDecidable_pull_cover_iff ((q ▷ 𝒩.N) ▷ Γ) _).mp (h.isDecidable.of_eq ?_)
    rw [Points.pull_pull, whiskerRight_fst]
  observation _ q _ _ u h := observation_of_descent q
    (hM.exists_unique_observation 𝒩.isFiniteData_graphs) u h
  observation_subsets _ q _ _ u h := observation_of_descent q
    (hM.exists_unique_observation 𝒩.isFiniteData_subsets) u h
  fixedPoint _ q _ _ t := Relational.transport_endo ρ
    (hM.relational_hasFixedPoints hM.isDomain_computation.isCountablyGenerated) q t
  fixedPoint_subsets _ q _ _ t := Relational.transport_endo ρ
    (hM.relational_hasFixedPoints hM.isDomain_subsets.isCountablyGenerated) q t

/-- **Positive saturated predicates on names are the finite-information observations.** -/
def indexObservationEquiv {B : C} (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C))
    [IsRegularEpi q] (Γ : C) : {u : B ⊗ Γ ⟶ (σ : C) // Respects q u} ≃
      (Γ ⟶ ((observed σ 𝒩 hM.dominance).obs : C)) :=
  (descentEquiv q Γ (σ : C)).symm.trans
    ((ihom.adjunction _).homEquiv _ _ |>.trans hM.computationObsIso.symm.homToEquiv)

/-- **Finite information for indices** (the index form of Theorem 6.38). A positive saturated
predicate holds at a name `c` exactly when it holds at the names of the principal ideal `↓g` of some
finite graph `g` in the graph of `q(c)`. -/
theorem factors_iff_finite_index {B : C} (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C))
    [IsRegularEpi q] {Γ : C} {K : Subobject (B ⊗ Γ)} (hK : Admissible ρ σ K)
    (hs : Saturated q K) {T : C} (c : T ⟶ B) (γ : T ⟶ Γ) :
    K.Factors (lift c γ) ↔ Locally T (fun S e => ∃ (g : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
      (c' : S ⟶ B), (FunctionObject.pres ρ 𝒩).Mem g
        ((e ≫ c ≫ q) ≫ (pts (observed σ 𝒩 hM.dominance)).arrow) ∧
          c' ≫ q = g ≫ hM.principal 𝒩.isFiniteData_graphs ∧ K.Factors (lift c' (e ≫ γ))) := by
  have hD : Admissible ρ σ (descendPredicate q K) :=
    ((positivePredicateEquiv (ρ := ρ) (σ := σ) q Γ).symm ⟨K, hK, hs⟩).2
  have hp : ∀ {S : C} (c : S ⟶ B) (γ : S ⟶ Γ), K.Factors (lift c γ) ↔
      (descendPredicate q K).Factors (lift (c ≫ q) γ) := fun c γ => by
    conv_lhs => rw [← pull_descendPredicate q hs]
    rw [holds_pull, lift_whiskerRight]
  rw [hp, hM.factors_iff_principal 𝒩.isFiniteData_graphs hD]
  constructor
  · refine fun h => h.bind fun S e ⟨g, hg, hd⟩ => ?_
    let r := localRepresentative q (g ≫ hM.principal 𝒩.isFiniteData_graphs)
    refine ⟨r.context, r.cover, r.isRegularEpi, r.cover ≫ g, r.representative, ?_, ?_, ?_⟩
    · refine (congrArg ((FunctionObject.pres ρ 𝒩).Mem _) ?_).mp (hg.reindex r.cover)
      simp only [Category.assoc]
      rfl
    · rw [r.comm, Category.assoc]
    · rw [hp, r.comm]
      have k := holds_precomp hd r.cover
      rwa [comp_lift, ← Category.assoc r.cover e] at k
  · refine fun h => h.map fun S e ⟨g, c', hg, hc, hd⟩ => ⟨g, ?_, ?_⟩
    · refine (congrArg ((FunctionObject.pres ρ 𝒩).Mem g) ?_).mp hg
      simp only [Category.assoc]
      rfl
    · rwa [hp, hc] at hd

end ModelPrinciples

end Models

namespace NativeComparison

/-- **§§7.2.4–7.2.5 in the effective topos.** -/
theorem indexTheory : IndexTheory modelPrinciples.{v} partialMaps :=
  modelPrinciples.indexTheory partialMaps

end NativeComparison

namespace Oracle

/-- **§§7.2.4–7.2.5 in the oracle-effective toposes.** -/
theorem indexTheory (Z : Set ℕ) : IndexTheory (modelPrinciples.{v} Z) (partialMaps Z) :=
  (modelPrinciples Z).indexTheory (partialMaps Z)

end Oracle

end EffectiveDomainTheory
