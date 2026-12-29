import EffectiveDomainTheory.DomainTheory.SubmonadProducts

/-!
# Function algebras of a submonad (§12, Theorem 12.2, first part)

For algebras `A` and `B` of an ideal submonad `D`, let `H = [A, B]` be the subobject of the
monotone maps `A → B` cut out by preservation of the selected suprema:

  `h (a I) = b (D h (I))`   for every selected ideal `I` of `A`.

The condition is an equality of two maps out of `D A × Mon(A, B)`, so `H` is a represented
subobject, not a set of externally continuous maps. A parameter is held fixed by taking
the product with its discrete Ω-category: the slice ideal `I × {h}` is selected by the
`slice` closure of the submonad.

For a selected ideal `I` of `H`, `f_I(x) = b (D(ev_x)(I))` is the pointwise supremum. Both
iterated suprema `⋁_{h ∈ I} ⋁_{x ∈ J} h(x)` and `⋁_{x ∈ J} ⋁_{h ∈ I} h(x)` have the same
upper bounds, so `f_I` preserves the selected suprema, and `I ↦ f_I` is the algebra
structure of `H`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ)

/-- Codes of monotone maps `A → B`. -/
abbrev codes (X Y : D.Algebra) := (OmegaCat.functorLocus X.A Y.A : C)

/-- Evaluation `(x, h) ↦ h(x)`, with the map held fixed as a discrete parameter. -/
def evaluation (X Y : D.Algebra) :
    X.A.product (OmegaCat.discrete ρ (D.codes X Y)) ⟶ Y.A :=
  OmegaFunctor.ofArrow
    (OmegaCat.evalAt (fst X.A.carrier (D.codes X Y))
      (snd _ _ ≫ (OmegaCat.functorLocus X.A Y.A).arrow))
    (by
      intro T p q h
      have h' := (OmegaCat.product_relates ..).mp h
      have he := (OmegaCat.discrete_relates ..).mp h'.2
      let f := p ≫ snd X.A.carrier (D.codes X Y)
      have hm := (OmegaCat.functorLocus_holds
        (f ≫ (OmegaCat.functorLocus X.A Y.A).arrow)).mp (Subobject.factors_comp_arrow f)
        (𝟙 T) (p ≫ fst _ _) (q ≫ fst _ _) h'.1
      have hc : p ≫ snd X.A.carrier (D.codes X Y) ≫ (OmegaCat.functorLocus X.A Y.A).arrow =
          q ≫ snd X.A.carrier (D.codes X Y) ≫ (OmegaCat.functorLocus X.A Y.A).arrow := by
        simpa only [Category.assoc] using
          congrArg (· ≫ (OmegaCat.functorLocus X.A Y.A).arrow) he
      simp only [OmegaCat.comp_evalAt]
      rw [← hc]
      simpa only [Category.assoc, Category.id_comp, f] using hm)

/-- `(I, h) ↦ h (a I)`. -/
def evaluateSup (X Y : D.Algebra) : (D.obj X.A).carrier ⊗ D.codes X Y ⟶ Y.A.carrier :=
  OmegaCat.evalAt (fst _ _ ≫ X.a.arrow) (snd _ _ ≫ (OmegaCat.functorLocus X.A Y.A).arrow)

/-- `(I, h) ↦ b (D h (I))`, computed as the supremum of the lower image of the selected
slice ideal `I × {h}` under evaluation. -/
def supEvaluate (X Y : D.Algebra) : (D.obj X.A).carrier ⊗ D.codes X Y ⟶ Y.A.carrier :=
  D.sliceArrow X.A (D.codes X Y) ≫ (D.map (D.evaluation X Y)).arrow ≫ Y.a.arrow

/-- The algebra maps, cut out of the monotone maps by preservation of selected suprema. -/
def functionLocus (X Y : D.Algebra) : Subobject (D.codes X Y) :=
  equalizerSubobject (MonoidalClosed.curry (D.evaluateSup X Y))
    (MonoidalClosed.curry (D.supEvaluate X Y))

/-- Theorem 12.2: `[A, B]`, the algebra maps with the pointwise order. -/
abbrev functionObject (X Y : D.Algebra) : OmegaCat ρ :=
  OmegaCat.pointwise ((D.functionLocus X Y).arrow ≫ (OmegaCat.functorLocus X.A Y.A).arrow)

theorem functionLocus_holds (X Y : D.Algebra) (f : Γ ⟶ D.codes X Y) :
    (D.functionLocus X Y).Factors f ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (D.obj X.A).carrier),
      lift I (e ≫ f) ≫ D.evaluateSup X Y = lift I (e ≫ f) ≫ D.supEvaluate X Y := by
  rw [functionLocus, equalizerSubobject_factors_iff, ← MonoidalClosed.uncurry_injective.eq_iff,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  constructor
  · intro h T e I
    simpa only [lift_whiskerLeft_assoc] using congrArg (fun k => lift I e ≫ k) h
  · intro h
    have hh := h (snd (D.obj X.A).carrier Γ) (fst (D.obj X.A).carrier Γ)
    rw [← lift_whiskerLeft, lift_fst_snd, Category.id_comp] at hh
    exact hh

abbrev functionCode (X Y : D.Algebra) :
    (D.functionObject X Y).carrier ⟶ OmegaCat.FunctionSpace X.A Y.A :=
  (D.functionLocus X Y).arrow ≫ (OmegaCat.functorLocus X.A Y.A).arrow

/-- The value `h(x)` of a generalized element of `[A, B]`. -/
abbrev valueAt (X Y : D.Algebra) (f : Γ ⟶ (D.functionObject X Y).carrier)
    (x : Γ ⟶ X.A.carrier) : Γ ⟶ Y.A.carrier :=
  OmegaCat.evalAt x (f ≫ D.functionCode X Y)

theorem comp_valueAt {T : C} (X Y : D.Algebra) (e : T ⟶ Γ)
    (f : Γ ⟶ (D.functionObject X Y).carrier) (x : Γ ⟶ X.A.carrier) :
    e ≫ D.valueAt X Y f x = D.valueAt X Y (e ≫ f) (e ≫ x) := by
  simp only [valueAt, OmegaCat.comp_evalAt, Category.assoc]

/-- The order of `[A, B]` is pointwise. -/
theorem pointwise_iff (X Y : D.Algebra) (f g : Γ ⟶ (D.functionObject X Y).carrier) :
    (D.functionObject X Y).relates f g ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.A.carrier),
      Y.A.relates (D.valueAt X Y (e ≫ f) x) (D.valueAt X Y (e ≫ g) x) := by
  simpa only [valueAt, Category.assoc] using
    OmegaCat.pointwise_relates (D.functionCode X Y) f g

/-- Evaluation `(h, x) ↦ h(x)`, with the argument held fixed as a discrete parameter. -/
def evaluateAtArgument (X Y : D.Algebra) :
    (D.functionObject X Y).product (OmegaCat.discrete ρ X.A.carrier) ⟶ Y.A :=
  OmegaFunctor.ofArrow
    (D.valueAt X Y (fst _ _) (snd _ _))
    (by
      intro T p q h
      have hp := (OmegaCat.product_relates ..).mp h
      have hq := (OmegaCat.discrete_relates ..).mp hp.2
      have hv := (OmegaCat.pointwise_relates (D.functionCode X Y) _ _).mp hp.1
        (𝟙 T) (p ≫ snd _ _)
      simp only [valueAt, OmegaCat.comp_evalAt]
      rw [← hq]
      simpa only [Category.id_comp, Category.assoc] using hv)

/-- The pointwise supremum `f_I(x) = b (D(ev_x)(I))`. -/
def pointwiseValue (X Y : D.Algebra) :
    (D.obj (D.functionObject X Y)).carrier ⊗ X.A.carrier ⟶ Y.A.carrier :=
  D.sliceArrow (D.functionObject X Y) X.A.carrier ≫
    (D.map (D.evaluateAtArgument X Y)).arrow ≫ Y.a.arrow

theorem pointwiseValue_le (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (x : Γ ⟶ X.A.carrier)
    (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (lift I x ≫ D.pointwiseValue X Y) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (f : T ⟶ (D.functionObject X Y).carrier),
        D.Mem (D.functionObject X Y) f (e ≫ I) →
          Y.A.relates (D.valueAt X Y f (e ≫ x)) (e ≫ z) := by
  rw [pointwiseValue, ← Category.assoc (lift I x), D.push_sup_le]
  constructor
  · intro h T e f hf
    have hmem : D.Mem _ (lift f (e ≫ x)) (e ≫ (lift I x ≫ D.sliceArrow _ _)) := by
      rw [← Category.assoc e, comp_lift, D.mem_sliceArrow]
      simpa only [lift_fst, lift_snd, and_true] using hf
    simpa only [evaluateAtArgument, OmegaFunctor.ofArrow, valueAt, OmegaCat.comp_evalAt,
      Category.assoc, lift_fst_assoc, lift_snd] using h e (lift f (e ≫ x)) hmem
  · intro h T e p hp
    rw [← Category.assoc e, comp_lift, D.mem_sliceArrow] at hp
    simpa only [evaluateAtArgument, OmegaFunctor.ofArrow, valueAt, OmegaCat.comp_evalAt,
      Category.assoc, hp.2] using h e (p ≫ fst _ _) hp.1

theorem supEvaluate_le (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj X.A).carrier) (s : Γ ⟶ D.codes X Y) (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (lift I s ≫ D.supEvaluate X Y) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier), D.Mem X.A p (e ≫ I) →
        Y.A.relates (OmegaCat.evalAt p (e ≫ s ≫ (OmegaCat.functorLocus X.A Y.A).arrow))
          (e ≫ z) := by
  rw [supEvaluate, ← Category.assoc (lift I s), D.push_sup_le]
  constructor
  · intro h T e p hp
    have hmem : D.Mem _ (lift p (e ≫ s)) (e ≫ (lift I s ≫ D.sliceArrow _ _)) := by
      rw [← Category.assoc e, comp_lift, D.mem_sliceArrow]
      simpa only [lift_fst, lift_snd, and_true] using hp
    simpa only [evaluation, OmegaFunctor.ofArrow, OmegaCat.comp_evalAt,
      Category.assoc, lift_fst, lift_snd_assoc] using h e (lift p (e ≫ s)) hmem
  · intro h T e p hp
    rw [← Category.assoc e, comp_lift, D.mem_sliceArrow] at hp
    have hparam : p ≫ snd X.A.carrier (D.codes X Y) ≫ (OmegaCat.functorLocus X.A Y.A).arrow =
        e ≫ s ≫ (OmegaCat.functorLocus X.A Y.A).arrow :=
      congrArg (· ≫ (OmegaCat.functorLocus X.A Y.A).arrow) hp.2 |>
        fun hh => by simpa only [Category.assoc] using hh
    simp only [evaluation, OmegaFunctor.ofArrow, OmegaCat.comp_evalAt, hparam]
    exact h e (p ≫ fst _ _) hp.1

theorem evaluate_sup_le (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj X.A).carrier) (f : Γ ⟶ (D.functionObject X Y).carrier)
    (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (D.valueAt X Y f (I ≫ X.a.arrow)) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier), D.Mem X.A p (e ≫ I) →
        Y.A.relates (D.valueAt X Y (e ≫ f) p) (e ≫ z) := by
  let s := f ≫ (D.functionLocus X Y).arrow
  have hh := (D.functionLocus_holds X Y s).mp (Subobject.factors_comp_arrow f) (𝟙 Γ) I
  have he : D.valueAt X Y f (I ≫ X.a.arrow) = lift I s ≫ D.supEvaluate X Y := by
    simpa only [evaluateSup, valueAt, OmegaCat.comp_evalAt, Category.id_comp, Category.assoc,
      lift_fst_assoc, lift_snd_assoc, functionCode, s] using hh
  rw [he, supEvaluate_le]
  simp only [valueAt, functionCode, s, Category.assoc]

/-- The two iterated suprema `⋁_{h ∈ I} ⋁_{x ∈ J} h(x)` and `⋁_{x ∈ J} ⋁_{h ∈ I} h(x)`
have the same upper bounds, in every context. -/
theorem pointwiseValue_sup_le (X Y : D.Algebra)
    (K : Γ ⟶ (D.obj (D.functionObject X Y)).carrier)
    (I : Γ ⟶ (D.obj X.A).carrier) (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (lift K (I ≫ X.a.arrow) ≫ D.pointwiseValue X Y) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.A.carrier), D.Mem X.A x (e ≫ I) →
        Y.A.relates (lift (e ≫ K) x ≫ D.pointwiseValue X Y) (e ≫ z) := by
  rw [pointwiseValue_le]
  constructor
  · intro h T e x hx
    apply (D.pointwiseValue_le ..).mpr
    intro U d f hf
    have h' : Y.A.relates (D.valueAt X Y f (((d ≫ e) ≫ I) ≫ X.a.arrow)) ((d ≫ e) ≫ z) := by
      simpa only [Category.assoc] using h (d ≫ e) f (by
        simpa only [Category.assoc] using hf)
    have hh := (D.evaluate_sup_le ..).mp h' (𝟙 U) (d ≫ x)
    simp only [Category.id_comp, Category.assoc] at hh
    exact hh (by simpa only [Category.assoc] using D.mem_reindex hx d)
  · intro h T e f hf
    suffices hh : Y.A.relates (D.valueAt X Y f ((e ≫ I) ≫ X.a.arrow)) (e ≫ z) by
      simpa only [Category.assoc] using hh
    apply (D.evaluate_sup_le ..).mpr
    intro U d x hx
    have h' := h (d ≫ e) x (by simpa only [Category.assoc] using hx)
    have hh := (D.pointwiseValue_le ..).mp h' (𝟙 U) (d ≫ f)
    simp only [Category.id_comp, Category.assoc] at hh
    exact hh (by simpa only [Category.assoc] using D.mem_reindex hf d)

private def supCode (X Y : D.Algebra) :
    (D.obj (D.functionObject X Y)).carrier ⟶ OmegaCat.FunctionSpace X.A Y.A :=
  MonoidalClosed.curry (lift (snd X.A.carrier _) (fst X.A.carrier _) ≫ D.pointwiseValue X Y)

private theorem eval_supCode (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (x : Γ ⟶ X.A.carrier) :
    OmegaCat.evalAt x (I ≫ supCode D X Y) = lift I x ≫ D.pointwiseValue X Y := by
  have h := MonoidalClosed.uncurry_curry
    (lift (snd X.A.carrier (D.obj (D.functionObject X Y)).carrier)
      (fst X.A.carrier (D.obj (D.functionObject X Y)).carrier) ≫ D.pointwiseValue X Y)
  rw [MonoidalClosed.uncurry_eq] at h
  change (X.A.carrier ◁ supCode D X Y) ≫ _ = _ at h
  calc
    _ = lift x I ≫ ((X.A.carrier ◁ supCode D X Y) ≫ (ihom.ev X.A.carrier).app Y.A.carrier) := by
      rw [← Category.assoc, lift_whiskerLeft]
    _ = _ := by rw [h, ← Category.assoc, comp_lift, lift_snd, lift_fst]

private theorem supCode_monotone (X Y : D.Algebra) :
    (OmegaCat.functorLocus X.A Y.A).Factors (supCode D X Y) := by
  apply (OmegaCat.functorLocus_holds ..).mpr
  intro T I x y h
  rw [eval_supCode, eval_supCode]
  apply (D.pointwiseValue_le ..).mpr
  intro U e f hf
  have hcode := (Subobject.factors_comp_arrow (f ≫ (D.functionLocus X Y).arrow) :
    (OmegaCat.functorLocus X.A Y.A).Factors ((f ≫ (D.functionLocus X Y).arrow) ≫
      (OmegaCat.functorLocus X.A Y.A).arrow))
  have hxy := (OmegaCat.functorLocus_holds ..).mp hcode (𝟙 U) (e ≫ x) (e ≫ y)
    (X.A.reindex e h)
  have hb := (D.pointwiseValue_le X Y I y (lift I y ≫ D.pointwiseValue X Y)).mp
    (Y.A.refl _) e f hf
  exact Y.A.trans (by
    simpa only [Category.id_comp, valueAt, functionCode, Category.assoc] using hxy) hb

private def supMonotone (X Y : D.Algebra) :
    (D.obj (D.functionObject X Y)).carrier ⟶ D.codes X Y :=
  (OmegaCat.functorLocus X.A Y.A).factorThru _ (supCode_monotone D X Y)

private theorem supMonotone_code (X Y : D.Algebra) :
    supMonotone D X Y ≫ (OmegaCat.functorLocus X.A Y.A).arrow = supCode D X Y :=
  Subobject.factorThru_arrow _ _ _

private theorem evalSupMonotone (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (x : Γ ⟶ X.A.carrier) :
    OmegaCat.evalAt x (I ≫ supMonotone D X Y ≫ (OmegaCat.functorLocus X.A Y.A).arrow) =
      lift I x ≫ D.pointwiseValue X Y := by
  rw [supMonotone_code, eval_supCode]

/-- The pointwise supremum `f_I` preserves the selected suprema: `f_I (a J) = b (D f_I (J))`. -/
private theorem supMonotone_preserves (X Y : D.Algebra) :
    (D.functionLocus X Y).Factors (supMonotone D X Y) := by
  apply (D.functionLocus_holds ..).mpr
  intro T I J
  have hl : lift J (I ≫ supMonotone D X Y) ≫ D.evaluateSup X Y =
      lift I (J ≫ X.a.arrow) ≫ D.pointwiseValue X Y := by
    simp only [evaluateSup, OmegaCat.comp_evalAt, Category.assoc, lift_fst_assoc,
      lift_snd_assoc]
    exact evalSupMonotone ..
  have hs (z : T ⟶ Y.A.carrier) :
      Y.A.relates (lift J (I ≫ supMonotone D X Y) ≫ D.evaluateSup X Y) z ↔
      Y.A.relates (lift J (I ≫ supMonotone D X Y) ≫ D.supEvaluate X Y) z := by
    rw [hl, pointwiseValue_sup_le, supEvaluate_le]
    have hEval {U : C} (e : U ⟶ T) (x : U ⟶ X.A.carrier) :
        OmegaCat.evalAt x (e ≫ (I ≫ supMonotone D X Y) ≫
          (OmegaCat.functorLocus X.A Y.A).arrow) =
          lift (e ≫ I) x ≫ D.pointwiseValue X Y := by
      simpa only [Category.assoc] using evalSupMonotone D X Y (e ≫ I) x
    simp only [hEval]
  exact D.algebra_separated Y ((hs _).mpr (Y.A.refl _)) ((hs _).mp (Y.A.refl _))

private def supremumArrow (X Y : D.Algebra) :
    (D.obj (D.functionObject X Y)).carrier ⟶ (D.functionObject X Y).carrier :=
  (D.functionLocus X Y).factorThru _ (supMonotone_preserves D X Y)

private theorem value_supremumArrow (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (x : Γ ⟶ X.A.carrier) :
    D.valueAt X Y (I ≫ supremumArrow D X Y) x = lift I x ≫ D.pointwiseValue X Y := by
  have h : supremumArrow D X Y ≫ (D.functionLocus X Y).arrow = supMonotone D X Y :=
    Subobject.factorThru_arrow _ _ _
  have h' := congrArg (fun k => I ≫ k ≫ (OmegaCat.functorLocus X.A Y.A).arrow) h
  simp only [Category.assoc] at h'
  simp only [valueAt, functionCode, Category.assoc, h', evalSupMonotone]

private theorem function_sup_le (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (f : Γ ⟶ (D.functionObject X Y).carrier) :
    (D.functionObject X Y).relates (I ≫ supremumArrow D X Y) f ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (g : T ⟶ (D.functionObject X Y).carrier),
        D.Mem (D.functionObject X Y) g (e ≫ I) →
          (D.functionObject X Y).relates g (e ≫ f) := by
  constructor
  · intro h T e g hg
    apply (D.pointwise_iff X Y ..).mpr
    intro U d x
    have hh := (D.pointwise_iff X Y ..).mp h (d ≫ e) x
    rw [← Category.assoc (d ≫ e), value_supremumArrow] at hh
    have hl := (D.pointwiseValue_le ..).mp hh (𝟙 U) (d ≫ g)
    simp only [Category.id_comp, Category.assoc] at hl
    exact hl (by simpa only [Category.assoc] using D.mem_reindex hg d)
  · intro h
    apply (D.pointwise_iff X Y ..).mpr
    intro T e x
    rw [← Category.assoc e, value_supremumArrow]
    apply (D.pointwiseValue_le ..).mpr
    intro U d g hg
    have hh := h (d ≫ e) g (by simpa only [Category.assoc] using hg)
    simpa only [comp_valueAt, Category.id_comp, Category.assoc] using
      (D.pointwise_iff X Y ..).mp hh (𝟙 U) (d ≫ x)

private def supremumFunctor (X Y : D.Algebra) :
    D.obj (D.functionObject X Y) ⟶ D.functionObject X Y :=
  OmegaFunctor.ofArrow (supremumArrow D X Y) (by
    intro T I J h
    apply (function_sup_le ..).mpr
    intro U e g hg
    exact (function_sup_le D X Y J (J ≫ supremumArrow D X Y)).mp
      ((D.functionObject X Y).refl _) e g ((D.relates_iff ..).mp h e g hg))

private theorem supremumFunctor_adj (X Y : D.Algebra) :
    IsAdjoint (supremumFunctor D X Y) (D.unit (D.functionObject X Y)) := by
  apply (isAdjoint_iff ..).mpr
  intro T I f
  change (D.functionObject X Y).relates (I ≫ supremumArrow D X Y) f ↔ _
  rw [function_sup_le, D.relates_iff]
  simp only [← Category.assoc, D.mem_unit]

/-- Theorem 12.2: `[A, B]` is an algebra, with pointwise selected suprema. -/
def functionAlgebra (X Y : D.Algebra) : D.Algebra :=
  D.algebraOfSup (supremumFunctor D X Y)
    (OmegaCat.pointwise_separated (D.algebra_separated Y) (D.functionCode X Y))
    (supremumFunctor_adj D X Y)

@[simp] theorem functionAlgebra_A (X Y : D.Algebra) :
    (D.functionAlgebra X Y).A = D.functionObject X Y := rfl

/-- The supremum in `[A, B]` is computed pointwise: `(⋁ I)(x) = b (D(ev_x)(I))`. -/
theorem value_functionSup (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (x : Γ ⟶ X.A.carrier) :
    D.valueAt X Y (I ≫ (D.functionAlgebra X Y).a.arrow) x = lift I x ≫ D.pointwiseValue X Y :=
  value_supremumArrow D X Y I x

/-- Pointwise suprema in `[A, B]` have the pointwise upper bounds. -/
theorem functionSup_le (X Y : D.Algebra)
    (I : Γ ⟶ (D.obj (D.functionObject X Y)).carrier) (f : Γ ⟶ (D.functionObject X Y).carrier) :
    (D.functionObject X Y).relates (I ≫ (D.functionAlgebra X Y).a.arrow) f ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (g : T ⟶ (D.functionObject X Y).carrier),
        D.Mem (D.functionObject X Y) g (e ≫ I) →
          (D.functionObject X Y).relates g (e ≫ f) :=
  function_sup_le D X Y I f

end EffectiveDomainTheory.IdealSubmonad
