import EffectiveDomainTheory.OrderTheory.DcpoProducts

/-!
# The internal locus of Scott-continuous functions

A parameter is held fixed by taking the product with its discrete
Ω-category. The image of a slice ideal under evaluation is then computed
by the ordinary ideal functor. Equality of the two transposed supremum
maps cuts out the Scott-continuity locus in the exponential.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ A : C} {ρ : SubobjectRepresentableBy Ω}

namespace OmegaCat

abbrev discrete (ρ : SubobjectRepresentableBy Ω) (A : C) : OmegaCat ρ :=
  ofMatrix (equalizerSubobject (fst A A) (snd A A))
    (by intro T x; rw [equalizerSubobject_factors_iff, lift_fst, lift_snd])
    (by
      intro T x y z h k
      simp only [equalizerSubobject_factors_iff, lift_fst, lift_snd] at h k ⊢
      exact h.trans k)

omit [MonoidalClosed C] in
@[simp] theorem discrete_relates (ρ : SubobjectRepresentableBy Ω) (a b : Γ ⟶ A) :
    (discrete ρ A).relates a b ↔ a = b := by
  have hm : (discrete ρ A).matrix = equalizerSubobject (fst A A) (snd A A) :=
    ρ.homEquiv.apply_symm_apply _
  unfold relates
  rw [hm, equalizerSubobject_factors_iff, lift_fst, lift_snd]

end OmegaCat

namespace Scott

variable (P : OmegaCat ρ) (A : C)

private abbrev sliceDomain := (Ideal.obj P).carrier ⊗ A
private abbrev sliceTarget := P.product (OmegaCat.discrete ρ A)

private def sliceFamily : Subobject ((sliceTarget P A).carrier ⊗ sliceDomain P A) :=
  let p := fst (sliceTarget P A).carrier (sliceDomain P A)
  let j := snd (sliceTarget P A).carrier (sliceDomain P A)
  pull (lift (p ≫ fst P.carrier A) (j ≫ fst (Ideal.obj P).carrier A)) (Ideal.family P) ⊓
    pull (lift (p ≫ snd P.carrier A) (j ≫ snd (Ideal.obj P).carrier A))
      (OmegaCat.discrete ρ A).matrix

private theorem sliceFamily_holds (p : Γ ⟶ P.carrier ⊗ A) (j : Γ ⟶ sliceDomain P A) :
    Family.Holds (sliceFamily P A) p j ↔
      Ideal.Mem P (p ≫ fst P.carrier A) (j ≫ fst (Ideal.obj P).carrier A) ∧
        p ≫ snd P.carrier A = j ≫ snd (Ideal.obj P).carrier A := by
  simp only [Family.Holds, sliceFamily, holds_inf, holds_pull, comp_lift, lift_fst_assoc,
    lift_snd_assoc]
  exact and_congr_right fun _ => OmegaCat.discrete_relates ..

private theorem slice_ideal : Ideal.IsIdeal (sliceTarget P A) (sliceFamily P A) where
  lower := by
    intro T j a b hab hb
    have h := (OmegaCat.product_relates ..).mp hab
    have h' := (sliceFamily_holds ..).mp hb
    exact (sliceFamily_holds ..).mpr
      ⟨Ideal.lower P h.1 h'.1, ((OmegaCat.discrete_relates ..).mp h.2).trans h'.2⟩
  inhabited := by
    intro T j
    refine (Ideal.inhabited P (j ≫ fst _ _)).map fun _ e ⟨p, hp⟩ => ?_
    refine ⟨lift p (e ≫ j ≫ snd _ _), (sliceFamily_holds ..).mpr ⟨?_, ?_⟩⟩
    · simpa only [Category.assoc, lift_fst] using hp
    · simp only [Category.assoc, lift_snd]
  directed := by
    intro T j p q hp hq
    have h₁ := (sliceFamily_holds ..).mp hp
    have h₂ := (sliceFamily_holds ..).mp hq
    refine (Ideal.directed P h₁.1 h₂.1).map fun _ e ⟨r, hr, hrp, hrq⟩ => ?_
    let b := lift r (e ≫ j ≫ snd (Ideal.obj P).carrier A)
    refine ⟨b, (sliceFamily_holds ..).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa only [b, Category.assoc, lift_fst] using hr
    · simp only [b, Category.assoc, lift_snd]
    · apply (OmegaCat.product_relates ..).mpr
      simp only [b, Category.assoc, lift_fst, lift_snd, OmegaCat.discrete_relates, h₁.2]
      exact ⟨hrp, trivial⟩
    · apply (OmegaCat.product_relates ..).mpr
      simp only [b, Category.assoc, lift_fst, lift_snd, OmegaCat.discrete_relates, h₂.2]
      exact ⟨hrq, trivial⟩

def sliceIdeal : sliceDomain P A ⟶ (Ideal.obj (sliceTarget P A)).carrier :=
  Ideal.encode _ (sliceFamily P A) (slice_ideal P A)

@[simp] theorem mem_sliceIdeal (p : Γ ⟶ P.carrier ⊗ A) (j : Γ ⟶ sliceDomain P A) :
    Ideal.Mem (sliceTarget P A) p (j ≫ sliceIdeal P A) ↔
      Ideal.Mem P (p ≫ fst P.carrier A) (j ≫ fst (Ideal.obj P).carrier A) ∧
        p ≫ snd P.carrier A = j ≫ snd (Ideal.obj P).carrier A :=
  (Ideal.mem_encode _ _ (slice_ideal P A) p j).trans (sliceFamily_holds P A p j)

variable {P A}

abbrev codes (D E : Ideal.Algebra ρ) := (OmegaCat.functorLocus D.A E.A : C)

def evaluation (D E : Ideal.Algebra ρ) :
    sliceTarget D.A (codes D E) ⟶ E.A :=
  OmegaFunctor.ofArrow
    (OmegaCat.evalAt (fst D.A.carrier (codes D E))
      (snd _ _ ≫ (OmegaCat.functorLocus D.A E.A).arrow))
    (by
      intro T p q h
      have h' := (OmegaCat.product_relates ..).mp h
      have he := (OmegaCat.discrete_relates ..).mp h'.2
      let f := p ≫ snd D.A.carrier (codes D E)
      have hm := (OmegaCat.functorLocus_holds
        (f ≫ (OmegaCat.functorLocus D.A E.A).arrow)).mp (Subobject.factors_comp_arrow f)
        (𝟙 T) (p ≫ fst _ _) (q ≫ fst _ _) h'.1
      have hc : p ≫ snd D.A.carrier (codes D E) ≫ (OmegaCat.functorLocus D.A E.A).arrow =
          q ≫ snd D.A.carrier (codes D E) ≫ (OmegaCat.functorLocus D.A E.A).arrow := by
        simpa only [Category.assoc] using congrArg (· ≫ (OmegaCat.functorLocus D.A E.A).arrow) he
      simp only [OmegaCat.comp_evalAt]
      rw [← hc]
      simpa only [Category.assoc, Category.id_comp, f] using hm)

def evaluateSup (D E : Ideal.Algebra ρ) : (Ideal.obj D.A).carrier ⊗ codes D E ⟶ E.A.carrier :=
  OmegaCat.evalAt (fst _ _ ≫ D.a.arrow) (snd _ _ ≫ (OmegaCat.functorLocus D.A E.A).arrow)

def supEvaluate (D E : Ideal.Algebra ρ) : (Ideal.obj D.A).carrier ⊗ codes D E ⟶ E.A.carrier :=
  sliceIdeal D.A (codes D E) ≫ (Ideal.extend (evaluation D E ≫ Ideal.yoneda E.A)).arrow ≫ E.a.arrow

/-- A represented subobject of the exponential, cut out by preservation
of ideal suprema rather than a set of externally continuous functions. -/
def locus (D E : Ideal.Algebra ρ) : Subobject (codes D E) :=
  equalizerSubobject (MonoidalClosed.curry (evaluateSup D E))
    (MonoidalClosed.curry (supEvaluate D E))

abbrev functionObject (D E : Ideal.Algebra ρ) : OmegaCat ρ :=
  OmegaCat.pointwise ((locus D E).arrow ≫ (OmegaCat.functorLocus D.A E.A).arrow)

theorem locus_holds (D E : Ideal.Algebra ρ) (f : Γ ⟶ codes D E) :
    (locus D E).Factors f ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (Ideal.obj D.A).carrier),
      lift I (e ≫ f) ≫ evaluateSup D E = lift I (e ≫ f) ≫ supEvaluate D E := by
  rw [locus, equalizerSubobject_factors_iff, ← MonoidalClosed.uncurry_injective.eq_iff,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  constructor
  · intro h T e I
    simpa only [lift_whiskerLeft_assoc] using congrArg (fun k => lift I e ≫ k) h
  · intro h
    have hh := h (snd (Ideal.obj D.A).carrier Γ) (fst (Ideal.obj D.A).carrier Γ)
    rw [← lift_whiskerLeft, lift_fst_snd, Category.id_comp] at hh
    exact hh

abbrev functionCode (D E : Ideal.Algebra ρ) :
    (functionObject D E).carrier ⟶ OmegaCat.FunctionSpace D.A E.A :=
  (locus D E).arrow ≫ (OmegaCat.functorLocus D.A E.A).arrow

abbrev valueAt (D E : Ideal.Algebra ρ) (f : Γ ⟶ (functionObject D E).carrier)
    (x : Γ ⟶ D.A.carrier) : Γ ⟶ E.A.carrier :=
  OmegaCat.evalAt x (f ≫ functionCode D E)

theorem comp_valueAt {T : C} (D E : Ideal.Algebra ρ) (e : T ⟶ Γ)
    (f : Γ ⟶ (functionObject D E).carrier) (x : Γ ⟶ D.A.carrier) :
    e ≫ valueAt D E f x = valueAt D E (e ≫ f) (e ≫ x) := by
  simp only [valueAt, OmegaCat.comp_evalAt, Category.assoc]

theorem pointwise_iff (D E : Ideal.Algebra ρ) (f g : Γ ⟶ (functionObject D E).carrier) :
    (functionObject D E).relates f g ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ D.A.carrier),
      E.A.relates (valueAt D E (e ≫ f) x) (valueAt D E (e ≫ g) x) := by
  simpa only [valueAt, Category.assoc] using OmegaCat.pointwise_relates (functionCode D E) f g

def evaluateAtArgument (D E : Ideal.Algebra ρ) :
    (functionObject D E).product (OmegaCat.discrete ρ D.A.carrier) ⟶ E.A :=
  OmegaFunctor.ofArrow
    (valueAt D E (fst _ _) (snd _ _))
    (by
      intro T p q h
      have hp := (OmegaCat.product_relates ..).mp h
      have hq := (OmegaCat.discrete_relates ..).mp hp.2
      have hv := (OmegaCat.pointwise_relates (functionCode D E) _ _).mp hp.1
        (𝟙 T) (p ≫ snd _ _)
      simp only [valueAt, OmegaCat.comp_evalAt]
      rw [← hq]
      simpa only [Category.id_comp, Category.assoc] using hv)

def pointwiseValue (D E : Ideal.Algebra ρ) :
    (Ideal.obj (functionObject D E)).carrier ⊗ D.A.carrier ⟶ E.A.carrier :=
  sliceIdeal (functionObject D E) D.A.carrier ≫
    (Ideal.extend (evaluateAtArgument D E ≫ Ideal.yoneda E.A)).arrow ≫ E.a.arrow

theorem pointwiseValue_le (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj (functionObject D E)).carrier) (x : Γ ⟶ D.A.carrier) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (lift I x ≫ pointwiseValue D E) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (f : T ⟶ (functionObject D E).carrier),
        Ideal.Mem (functionObject D E) f (e ≫ I) →
          E.A.relates (valueAt D E f (e ≫ x)) (e ≫ z) := by
  rw [pointwiseValue, ← Category.assoc (lift I x), Ideal.push_sup_le]
  constructor
  · intro h T e f hf
    have hmem : Ideal.Mem _ (lift f (e ≫ x)) (e ≫ (lift I x ≫ sliceIdeal _ _)) := by
      rw [← Category.assoc e, mem_sliceIdeal]
      simpa only [comp_lift, lift_fst, lift_snd, and_true] using hf
    simpa only [evaluateAtArgument, OmegaFunctor.ofArrow, valueAt, OmegaCat.comp_evalAt,
      Category.assoc, lift_fst_assoc, lift_snd] using h e (lift f (e ≫ x)) hmem
  · intro h T e p hp
    rw [← Category.assoc e, mem_sliceIdeal] at hp
    simp only [comp_lift, lift_fst, lift_snd] at hp
    simpa only [evaluateAtArgument, OmegaFunctor.ofArrow, valueAt, OmegaCat.comp_evalAt,
      Category.assoc, hp.2] using h e (p ≫ fst _ _) hp.1

theorem supEvaluate_le (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj D.A).carrier) (s : Γ ⟶ codes D E) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (lift I s ≫ supEvaluate D E) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ D.A.carrier), Ideal.Mem D.A p (e ≫ I) →
        E.A.relates (OmegaCat.evalAt p (e ≫ s ≫ (OmegaCat.functorLocus D.A E.A).arrow))
          (e ≫ z) := by
  rw [supEvaluate, ← Category.assoc (lift I s), Ideal.push_sup_le]
  constructor
  · intro h T e p hp
    have hmem : Ideal.Mem _ (lift p (e ≫ s)) (e ≫ (lift I s ≫ sliceIdeal _ _)) := by
      rw [← Category.assoc e, mem_sliceIdeal]
      simpa only [comp_lift, lift_fst, lift_snd, and_true] using hp
    simpa only [evaluation, OmegaFunctor.ofArrow, OmegaCat.comp_evalAt,
      Category.assoc, lift_fst, lift_snd_assoc] using h e (lift p (e ≫ s)) hmem
  · intro h T e p hp
    rw [← Category.assoc e, mem_sliceIdeal] at hp
    simp only [comp_lift, lift_fst, lift_snd] at hp
    have hparam : p ≫ snd D.A.carrier (codes D E) ≫ (OmegaCat.functorLocus D.A E.A).arrow =
        e ≫ s ≫ (OmegaCat.functorLocus D.A E.A).arrow :=
      congrArg (· ≫ (OmegaCat.functorLocus D.A E.A).arrow) hp.2 |>
        fun hh => by simpa only [Category.assoc] using hh
    simp only [evaluation, OmegaFunctor.ofArrow, OmegaCat.comp_evalAt, hparam]
    exact h e (p ≫ fst _ _) hp.1

theorem evaluate_sup_le (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj D.A).carrier) (f : Γ ⟶ (functionObject D E).carrier) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (valueAt D E f (I ≫ D.a.arrow)) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ D.A.carrier), Ideal.Mem D.A p (e ≫ I) →
        E.A.relates (valueAt D E (e ≫ f) p) (e ≫ z) := by
  let s := f ≫ (locus D E).arrow
  have hh := (locus_holds D E s).mp (Subobject.factors_comp_arrow f) (𝟙 Γ) I
  have he : valueAt D E f (I ≫ D.a.arrow) = lift I s ≫ supEvaluate D E := by
    simpa only [evaluateSup, valueAt, OmegaCat.comp_evalAt, Category.id_comp, Category.assoc,
      lift_fst_assoc, lift_snd_assoc, functionCode, s] using hh
  rw [he, supEvaluate_le]
  simp only [valueAt, functionCode, s, Category.assoc]

/-- The two orders of directed quantification in §8.3 have the same
upper bounds, for families varying in an arbitrary context. -/
theorem pointwiseValue_sup_le (D E : Ideal.Algebra ρ)
    (K : Γ ⟶ (Ideal.obj (functionObject D E)).carrier)
    (I : Γ ⟶ (Ideal.obj D.A).carrier) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (lift K (I ≫ D.a.arrow) ≫ pointwiseValue D E) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ D.A.carrier), Ideal.Mem D.A x (e ≫ I) →
        E.A.relates (lift (e ≫ K) x ≫ pointwiseValue D E) (e ≫ z) := by
  rw [pointwiseValue_le]
  constructor
  · intro h T e x hx
    apply (pointwiseValue_le ..).mpr
    intro U d f hf
    have h' : E.A.relates (valueAt D E f (((d ≫ e) ≫ I) ≫ D.a.arrow)) ((d ≫ e) ≫ z) := by
      simpa only [Category.assoc] using h (d ≫ e) f (by
        simpa only [Category.assoc] using hf)
    have hh := (evaluate_sup_le ..).mp h' (𝟙 U) (d ≫ x)
    simp only [Category.id_comp, Category.assoc] at hh
    exact hh (by simpa only [Category.assoc] using Ideal.mem_reindex D.A hx d)
  · intro h T e f hf
    suffices hh : E.A.relates (valueAt D E f ((e ≫ I) ≫ D.a.arrow)) (e ≫ z) by
      simpa only [Category.assoc] using hh
    apply (evaluate_sup_le ..).mpr
    intro U d x hx
    have h' := h (d ≫ e) x (by simpa only [Category.assoc] using hx)
    have hh := (pointwiseValue_le ..).mp h' (𝟙 U) (d ≫ f)
    simp only [Category.id_comp, Category.assoc] at hh
    exact hh (by simpa only [Category.assoc] using Ideal.mem_reindex (functionObject D E) hf d)

private def supCode (D E : Ideal.Algebra ρ) :
    (Ideal.obj (functionObject D E)).carrier ⟶ OmegaCat.FunctionSpace D.A E.A :=
  MonoidalClosed.curry (lift (snd D.A.carrier _) (fst D.A.carrier _) ≫ pointwiseValue D E)

private theorem eval_supCode (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj (functionObject D E)).carrier) (x : Γ ⟶ D.A.carrier) :
    OmegaCat.evalAt x (I ≫ supCode D E) = lift I x ≫ pointwiseValue D E := by
  have h := MonoidalClosed.uncurry_curry
    (lift (snd D.A.carrier (Ideal.obj (functionObject D E)).carrier)
      (fst D.A.carrier (Ideal.obj (functionObject D E)).carrier) ≫ pointwiseValue D E)
  rw [MonoidalClosed.uncurry_eq] at h
  change (D.A.carrier ◁ supCode D E) ≫ _ = _ at h
  calc
    _ = lift x I ≫ ((D.A.carrier ◁ supCode D E) ≫ (ihom.ev D.A.carrier).app E.A.carrier) := by
      rw [← Category.assoc, lift_whiskerLeft]
    _ = _ := by rw [h, ← Category.assoc, comp_lift, lift_snd, lift_fst]

private theorem supCode_monotone (D E : Ideal.Algebra ρ) :
    (OmegaCat.functorLocus D.A E.A).Factors (supCode D E) := by
  apply (OmegaCat.functorLocus_holds ..).mpr
  intro T I x y h
  rw [eval_supCode, eval_supCode]
  apply (pointwiseValue_le ..).mpr
  intro U e f hf
  have hcode := (Subobject.factors_comp_arrow (f ≫ (locus D E).arrow) :
    (OmegaCat.functorLocus D.A E.A).Factors ((f ≫ (locus D E).arrow) ≫
      (OmegaCat.functorLocus D.A E.A).arrow))
  have hxy := (OmegaCat.functorLocus_holds ..).mp hcode (𝟙 U) (e ≫ x) (e ≫ y)
    (D.A.reindex e h)
  have hb := (pointwiseValue_le D E I y (lift I y ≫ pointwiseValue D E)).mp
    (E.A.refl _) e f hf
  exact E.A.trans (by simpa only [Category.id_comp, valueAt, functionCode, Category.assoc]
    using hxy) hb

private def supMonotone (D E : Ideal.Algebra ρ) :
    (Ideal.obj (functionObject D E)).carrier ⟶ codes D E :=
  (OmegaCat.functorLocus D.A E.A).factorThru _ (supCode_monotone D E)

@[simp] private theorem supMonotone_code (D E : Ideal.Algebra ρ) :
    supMonotone D E ≫ (OmegaCat.functorLocus D.A E.A).arrow = supCode D E :=
  Subobject.factorThru_arrow _ _ _

private theorem evalSupMonotone (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj (functionObject D E)).carrier) (x : Γ ⟶ D.A.carrier) :
    OmegaCat.evalAt x (I ≫ supMonotone D E ≫ (OmegaCat.functorLocus D.A E.A).arrow) =
      lift I x ≫ pointwiseValue D E := by
  rw [supMonotone_code, eval_supCode]

private theorem supMonotone_scott (D E : Ideal.Algebra ρ) :
    (locus D E).Factors (supMonotone D E) := by
  apply (locus_holds ..).mpr
  intro T I J
  have hl : lift J (I ≫ supMonotone D E) ≫ evaluateSup D E =
      lift I (J ≫ D.a.arrow) ≫ pointwiseValue D E := by
    simp only [evaluateSup, OmegaCat.comp_evalAt, Category.assoc, lift_fst_assoc, lift_snd_assoc]
    exact evalSupMonotone ..
  have hs (z : T ⟶ E.A.carrier) :
      E.A.relates (lift J (I ≫ supMonotone D E) ≫ evaluateSup D E) z ↔
      E.A.relates (lift J (I ≫ supMonotone D E) ≫ supEvaluate D E) z := by
    rw [hl, pointwiseValue_sup_le, supEvaluate_le]
    have hEval {U : C} (e : U ⟶ T) (x : U ⟶ D.A.carrier) :
        OmegaCat.evalAt x (e ≫ (I ≫ supMonotone D E) ≫ (OmegaCat.functorLocus D.A E.A).arrow) =
          lift (e ≫ I) x ≫ pointwiseValue D E := by
      simpa only [Category.assoc] using evalSupMonotone D E (e ≫ I) x
    simp only [hEval]
  exact Ideal.algebra_separated E ((hs _).mpr (E.A.refl _)) ((hs _).mp (E.A.refl _))

private def supremumArrow (D E : Ideal.Algebra ρ) :
    (Ideal.obj (functionObject D E)).carrier ⟶ (functionObject D E).carrier :=
  (locus D E).factorThru _ (supMonotone_scott D E)

theorem value_supremumArrow (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj (functionObject D E)).carrier) (x : Γ ⟶ D.A.carrier) :
    valueAt D E (I ≫ supremumArrow D E) x = lift I x ≫ pointwiseValue D E := by
  have h : supremumArrow D E ≫ (locus D E).arrow = supMonotone D E :=
    Subobject.factorThru_arrow _ _ _
  have h' := congrArg (fun k => I ≫ k ≫ (OmegaCat.functorLocus D.A E.A).arrow) h
  simp only [Category.assoc] at h'
  simp only [valueAt, functionCode, Category.assoc, h', evalSupMonotone]

theorem function_sup_le (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj (functionObject D E)).carrier) (f : Γ ⟶ (functionObject D E).carrier) :
    (functionObject D E).relates (I ≫ supremumArrow D E) f ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (g : T ⟶ (functionObject D E).carrier),
        Ideal.Mem (functionObject D E) g (e ≫ I) →
          (functionObject D E).relates g (e ≫ f) := by
  constructor
  · intro h T e g hg
    apply (pointwise_iff D E ..).mpr
    intro U d x
    have hh := (pointwise_iff D E ..).mp h (d ≫ e) x
    rw [← Category.assoc (d ≫ e), value_supremumArrow] at hh
    have hl := (pointwiseValue_le ..).mp hh (𝟙 U) (d ≫ g)
    simp only [Category.id_comp, Category.assoc] at hl
    exact hl (by simpa only [Category.assoc] using Ideal.mem_reindex (functionObject D E) hg d)
  · intro h
    apply (pointwise_iff D E ..).mpr
    intro T e x
    rw [← Category.assoc e, value_supremumArrow]
    apply (pointwiseValue_le ..).mpr
    intro U d g hg
    have hh := h (d ≫ e) g (by simpa only [Category.assoc] using hg)
    simpa only [comp_valueAt, Category.id_comp, Category.assoc] using
      (pointwise_iff D E ..).mp hh (𝟙 U) (d ≫ x)

private def supremumFunctor (D E : Ideal.Algebra ρ) :
    Ideal.obj (functionObject D E) ⟶ functionObject D E :=
  OmegaFunctor.ofArrow (supremumArrow D E) (by
    intro T I J h
    apply (function_sup_le ..).mpr
    intro U e g hg
    exact (function_sup_le D E J (J ≫ supremumArrow D E)).mp ((functionObject D E).refl _) e g
      ((Ideal.relates_iff ..).mp h e g hg))

private theorem supremumFunctor_adj (D E : Ideal.Algebra ρ) :
    OmegaFunctor.IsAdjoint (supremumFunctor D E) (Ideal.yoneda (functionObject D E)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I f
  change (functionObject D E).relates (I ≫ supremumArrow D E) f ↔ _
  rw [function_sup_le, Ideal.relates_iff]
  simp only [← Category.assoc, Ideal.mem_yoneda]

/-- The represented object of Scott maps is a dcpo, with pointwise ideal suprema. -/
def functionDcpo (D E : Ideal.Algebra ρ) : Ideal.Algebra ρ :=
  Ideal.algebraOfSup (supremumFunctor D E)
    (OmegaCat.pointwise_separated (Ideal.algebra_separated E) (functionCode D E))
    (supremumFunctor_adj D E)

theorem value_functionSup (D E : Ideal.Algebra ρ)
    (I : Γ ⟶ (Ideal.obj (functionObject D E)).carrier) (x : Γ ⟶ D.A.carrier) :
    valueAt D E (I ≫ (functionDcpo D E).a.arrow) x = lift I x ≫ pointwiseValue D E :=
  value_supremumArrow D E I x

end Scott

end EffectiveDomainTheory
