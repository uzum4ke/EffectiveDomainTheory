import EffectiveDomainTheory.PartialFunctions.Guarded.InverseConstants
import EffectiveDomainTheory.PartialFunctions.Guarded.RunningNormalForm
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExponentials
import EffectiveDomainTheory.PartialFunctions.Guarded.PassageCount

/-!
# The guarded classifier of a running process (§34.7)

Work in `𝒯 = Seq(E)`. The elements of `V = Ω_𝒯^{ΔX}` at the stage `n` are the decreasing prefixes
of predicates on `X`.

* `FiniteReturns.predicates`: `V`, with membership `FiniteReturns.HoldsAt x v`: the predicate `v`
  holds at `x` at its last stage.
* `FiniteReturns.stepPredicate`: `φ_f : V → V`, which acts entrywise by `S ↦ P_Y ∨ C(S)`.
* `FiniteReturns.prependTruth`: `δ_X : ▷V → V`, which prepends truth.
* `FiniteReturns.runningName`: `(δ_X ∘ ▷φ_f)♯ : 1 → V`.
* **`FiniteReturns.runningName_classifies`**: it classifies the diagram `G = Run(f) ↪ ΔX`.
* `FiniteReturns.running_admissible`, `FiniteReturns.survive_admissible`: every stage `G_n` and
  every domain `H_n` is semidecidable, uniformly in `n`.
* **`FiniteReturns.run_constSigma_iff`**: the whole mono `G ↪ ΔX` is classified by `ΔΣ` exactly when
  the partial step is total.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic FiniteSums

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω) {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {S T X Y Γ : C} (𝒩 : NumeralObject C)

/-- **Finite disjunction preserves semidecidability**, by overtness of `N`: `P ∨ Q` holds when one
entry of the sequence `P, Q, Q, …` does. -/
theorem Overt.admissible_disj {ρ : SubobjectRepresentableBy Ω} {𝒩 : NumeralObject C}
    (hN : Overt ρ σ 𝒩.N) {P Q : Subobject X} (hP : Admissible ρ σ P) (hQ : Admissible ρ σ Q) :
    Admissible ρ σ (Truth.disj ρ P Q) := by
  obtain ⟨p, hp⟩ := (admissible_iff_factor ..).mp hP
  obtain ⟨q, hq⟩ := (admissible_iff_factor ..).mp hQ
  let c : 𝒩.N ⊗ X ⟶ (σ : C) := 𝒩.recP p (fst _ _ ≫ snd _ _ ≫ q)
  have hc : Admissible ρ σ (ρ.homEquiv (c ≫ σ.arrow)) :=
    (SemidecidableUpper.admissible_homEquiv_iff _).mpr (Subobject.factors_comp_arrow c)
  have of_eq : ∀ {T : C} (R : Subobject X) (r : X ⟶ (σ : C)), r ≫ σ.arrow = ρ.homEquiv.symm R →
      ∀ (w : T ⟶ 𝒩.N ⊗ X) (x : T ⟶ X), w ≫ c = x ≫ r →
        ((ρ.homEquiv (c ≫ σ.arrow)).Factors w ↔ R.Factors x) := fun R r hr w x e => by
    rw [← Truth.holds_comp, ← Category.assoc, e, Category.assoc, hr, Truth.holds_comp,
      Equiv.apply_symm_apply]
  have h₀ : ∀ {T : C} (x : T ⟶ X),
      (ρ.homEquiv (c ≫ σ.arrow)).Factors (lift (𝒩.zeroAt T) x) ↔ P.Factors x := fun x =>
    of_eq P p hp _ x (𝒩.recP_zero _ _ _)
  have h₁ : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ X),
      (ρ.homEquiv (c ≫ σ.arrow)).Factors (lift (n ≫ 𝒩.succ) x) ↔ Q.Factors x := fun n x =>
    of_eq Q q hq _ x (by rw [𝒩.recP_succ, lift_fst_assoc, lift_snd_assoc])
  have e : Truth.disj ρ P Q = existsOn 𝒩.N (ρ.homEquiv (c ≫ σ.arrow)) := by
    refine eq_of_holds fun T x => ⟨fun h => disj_cases h (fun S e he => ?_) fun S e he => ?_,
      fun h => ?_⟩
    · exact (holds_existsOn _ _).mpr (Locally.here ⟨𝒩.zeroAt S, by
        rw [Category.id_comp]
        exact (h₀ _).mpr he⟩)
    · exact (holds_existsOn _ _).mpr (Locally.here ⟨𝒩.zeroAt S ≫ 𝒩.succ, by
        rw [Category.id_comp]
        exact (h₁ _ _).mpr he⟩)
    · refine (locally_holds_iff _ _).mp (((holds_existsOn _ _).mp h).map fun S e ⟨n, hn⟩ => ?_)
      refine 𝒩.cases_on ρ n (fun V d hd => Truth.disj_inl _ ((h₀ _).mp ?_)) fun V d m hd =>
        Truth.disj_inr _ ((h₁ m _).mp ?_)
      · rw [← hd, ← comp_lift]
        exact holds_precomp hn d
      · rw [← hd, ← comp_lift]
        exact holds_precomp hn d
  rw [e]
  exact hN.admissible_existsOn hc

namespace FiniteReturns

open InverseDiagram

/-! ## Elements of `ΔX × A` -/

section Pairs

variable {𝒩} {A : InverseDiagram 𝒩 (𝟙_ C)}

theorem constPair_snd (x : T ⟶ X) (a : T ⟶ A.total) :
    constPair x a ≫ (snd (const (𝟙_ C) 𝒩 X) A).arrow = a := by rw [constPair, pair_snd]

theorem constPair_val (x : T ⟶ X) (a : T ⟶ A.total) :
    constPair x a ≫ (fst (const (𝟙_ C) 𝒩 X) A).arrow ≫ constVal (𝟙_ C) 𝒩 X = x := by
  rw [← Category.assoc, constPair, pair_fst, constElement_val]

end Pairs

/-! ## Predicates on `ΔX` -/

section Predicates

variable (X) in
/-- **`V = Ω_𝒯^{ΔX}`.** -/
abbrev predicates : InverseDiagram 𝒩 (𝟙_ C) :=
  expo ρ (const (𝟙_ C) 𝒩 X) (truth (𝟙_ C) 𝒩 ρ)

variable (X) in
/-- The generic predicate, a subobject of `ΔX × V`. -/
def genericPredicate : Subobject (const (𝟙_ C) 𝒩 X ⊗ predicates ρ X 𝒩) :=
  (truthRepresentation (𝟙_ C) 𝒩 ρ).homEquiv (ev ρ _ _)

variable {ρ 𝒩}

/-- The predicate `v` holds at `x`, at the last stage of `v`. -/
def HoldsAt (x : T ⟶ X) (v : T ⟶ (predicates ρ X 𝒩).total) : Prop :=
  At (genericPredicate ρ X 𝒩) (constPair x v)

theorem HoldsAt.comp {x : T ⟶ X} {v : T ⟶ (predicates ρ X 𝒩).total} (h : HoldsAt x v)
    (e : S ⟶ T) : HoldsAt (e ≫ x) (e ≫ v) := by
  have k : (stages (genericPredicate ρ X 𝒩)).Factors (e ≫ constPair x v) :=
    holds_precomp (P := stages (genericPredicate ρ X 𝒩)) h e
  rwa [comp_constPair] at k

/-- **Predicates are decreasing**: they persist under restriction to an earlier stage. -/
theorem HoldsAt.res {x : T ⟶ X} {v v' : T ⟶ (predicates ρ X 𝒩).total} {m : T ⟶ 𝒩.N}
    (h : HoldsAt x v) (hr : (predicates ρ X 𝒩).Res v m v') : HoldsAt x v' :=
  At.res h (constPair_res x hr)

variable {A : InverseDiagram 𝒩 (𝟙_ C)}

variable (ρ) in
/-- The morphism `A → V` with a given extension in `ΔX × A`. -/
def predicateOf (P : Subobject (const (𝟙_ C) 𝒩 X ⊗ A)) : A ⟶ predicates ρ X 𝒩 :=
  curry ρ ((truthRepresentation (𝟙_ C) 𝒩 ρ).homEquiv.symm P)

theorem holdsAt_predicateOf (P : Subobject (const (𝟙_ C) 𝒩 X ⊗ A)) (x : T ⟶ X)
    (a : T ⟶ A.total) : HoldsAt x (a ≫ (predicateOf ρ P).arrow) ↔ At P (constPair x a) := by
  have e : (Subobject.pullback (const (𝟙_ C) 𝒩 X ◁ predicateOf ρ P)).obj
      (genericPredicate ρ X 𝒩) = P := by
    refine ((truthRepresentation (𝟙_ C) 𝒩 ρ).homEquiv_comp _ _).symm.trans ?_
    rw [predicateOf, curry_ev]
    exact Equiv.apply_symm_apply _ _
  have h : constPair x a ≫ (const (𝟙_ C) 𝒩 X ◁ predicateOf ρ P).arrow =
      constPair x (a ≫ (predicateOf ρ P).arrow) := by
    apply prod_hom_ext
    · rw [Category.assoc, ← comp_arrow, whiskerLeft_fst, constPair, pair_fst, constPair, pair_fst]
      apply const_ext
      · rw [constElement_stage, constElement_stage, stage_comp]
      · exact toUnit_unique _ _
      · rw [constElement_val, constElement_val]
    · rw [Category.assoc, ← comp_arrow, whiskerLeft_snd, comp_arrow, ← Category.assoc, constPair,
        pair_snd, constPair, pair_snd]
  conv_rhs => rw [← e]
  rw [at_pull, h]
  rfl

variable (ρ X 𝒩) in
/-- `{(v, x) | v holds at x}`, as a family of predicates on `X` in the base. -/
def fibrePredicate : Subobject ((predicates ρ X 𝒩).total ⊗ X) :=
  pull (constPair (snd _ _) (fst _ _)) (stages (genericPredicate ρ X 𝒩))

theorem factors_fibrePredicate (v : T ⟶ (predicates ρ X 𝒩).total) (x : T ⟶ X) :
    (fibrePredicate ρ X 𝒩).Factors (lift v x) ↔ HoldsAt x v := by
  rw [fibrePredicate, holds_pull, comp_constPair, lift_snd, lift_fst]
  rfl

end Predicates

variable {ρ 𝒩} {L : ∀ A : C, PartialMapClassifier ρ σ A} (f : X ⟶ (L (Y ⨿ X)).obj)

/-! ## The two operations -/

section Operations

variable (𝒩) in
/-- `{(x, v) | x ∈ P_Y ∨ C(v)}`. -/
def stepLocus : Subobject (const (𝟙_ C) 𝒩 X ⊗ predicates ρ X 𝒩).total :=
  pull (lift (snd (const (𝟙_ C) 𝒩 X) (predicates ρ X 𝒩)).arrow
      ((fst (const (𝟙_ C) 𝒩 X) (predicates ρ X 𝒩)).arrow ≫ constVal (𝟙_ C) 𝒩 X))
    (runStep L f (fibrePredicate ρ X 𝒩))

theorem factors_stepLocus (x : T ⟶ X) (v : T ⟶ (predicates ρ X 𝒩).total) :
    (stepLocus 𝒩 f).Factors (constPair x v) ↔
      (runStep L f (fibrePredicate ρ X 𝒩)).Factors (lift v x) := by
  rw [stepLocus, holds_pull, comp_lift, constPair_snd, constPair_val]

/-- `φ_f` commutes with truncation, since it is monotone. -/
theorem isClosed_stepLocus :
    IsClosed (const (𝟙_ C) 𝒩 X ⊗ predicates ρ X 𝒩) (stepLocus 𝒩 f) := by
  intro T a b m h ha
  rw [eq_constPair a, factors_stepLocus] at ha
  rw [eq_constPair b, factors_stepLocus]
  obtain ⟨h₁, h₂⟩ := (prod_res _ _ _).mp h
  rw [const_res_val h₁]
  refine runStep_mono (fun S e x' hx' => ?_) ha
  rw [factors_fibrePredicate] at hx' ⊢
  exact hx'.res (h₂.comp e)

variable (𝒩) in
/-- **`φ_f : V → V`**, entrywise `S ↦ P_Y ∨ C(S)`. -/
def stepPredicate : predicates ρ X 𝒩 ⟶ predicates ρ X 𝒩 :=
  predicateOf ρ (ofStages _ (isClosed_stepLocus (𝒩 := 𝒩) f))

theorem holdsAt_stepPredicate (x : T ⟶ X) (v : T ⟶ (predicates ρ X 𝒩).total) :
    HoldsAt x (v ≫ (stepPredicate 𝒩 f).arrow) ↔
      (runStep L f (fibrePredicate ρ X 𝒩)).Factors (lift v x) := by
  rw [stepPredicate, holdsAt_predicateOf, at_ofStages, factors_stepLocus]

variable (ρ 𝒩 X) in
/-- `{(x, w) | w at stage zero, or w = succ v with v holding at x}`. -/
def prependLocus : Subobject (const (𝟙_ C) 𝒩 X ⊗ later ρ (predicates ρ X 𝒩)).total :=
  Truth.disj ρ
    (equalizerSubobject ((snd (const (𝟙_ C) 𝒩 X) (later ρ (predicates ρ X 𝒩))).arrow ≫
      (later ρ (predicates ρ X 𝒩)).stage) (𝒩.zeroAt _))
    ((Subobject.«exists» (constPair ((fst (const (𝟙_ C) 𝒩 X) (predicates ρ X 𝒩)).arrow ≫
      constVal (𝟙_ C) 𝒩 X)
      ((snd (const (𝟙_ C) 𝒩 X) (predicates ρ X 𝒩)).arrow ≫ laterSucc ρ _))).obj
        (stages (genericPredicate ρ X 𝒩)))

theorem prependLocus_zero (x : T ⟶ X) (w : T ⟶ (later ρ (predicates ρ X 𝒩)).total)
    (h : w ≫ (later ρ (predicates ρ X 𝒩)).stage = 𝒩.zeroAt T) :
    (prependLocus ρ X 𝒩).Factors (constPair x w) := by
  refine Truth.disj_inl _ ?_
  rw [equalizerSubobject_factors_iff, ← Category.assoc, constPair_snd, h, 𝒩.comp_zeroAt]

theorem prependLocus_succ (x : T ⟶ X) (v : T ⟶ (predicates ρ X 𝒩).total) :
    (prependLocus ρ X 𝒩).Factors (constPair x (v ≫ laterSucc ρ _)) ↔ HoldsAt x v := by
  constructor
  · intro h
    refine disj_cases h (fun S e he => ?_) fun S e he => ?_
    · rw [equalizerSubobject_factors_iff, Category.assoc, ← Category.assoc (constPair _ _),
        constPair_snd, laterSucc_stage, 𝒩.comp_zeroAt] at he
      exact (𝒩.degenerate_of_zero_eq_succ ρ (n := e ≫ v ≫ (predicates ρ X 𝒩).stage) (by
        rw [← he]
        simp only [Category.assoc])).factors _ _
    · refine (locally_holds_iff _ _).mp (((holds_exists _ _ _).mp he).map fun U d ⟨a, hd, ha⟩ => ?_)
      rw [comp_constPair] at hd
      have h₁ : a ≫ (fst (const (𝟙_ C) 𝒩 X) (predicates ρ X 𝒩)).arrow ≫ constVal (𝟙_ C) 𝒩 X =
          d ≫ e ≫ x := by
        refine (constPair_val _ _).symm.trans ((congrArg (fun t => t ≫ _ ≫ _) hd).trans ?_)
        rw [Category.assoc, Category.assoc, constPair_val]
      have h₂ : a ≫ (snd (const (𝟙_ C) 𝒩 X) (predicates ρ X 𝒩)).arrow = d ≫ e ≫ v := by
        refine (cancel_mono (laterSucc ρ (predicates ρ X 𝒩))).mp ?_
        rw [Category.assoc]
        refine (constPair_snd _ _).symm.trans ((congrArg (fun t => t ≫ _) hd).trans ?_)
        rw [Category.assoc, Category.assoc, constPair_snd]
        simp only [Category.assoc]
      have h₃ := eq_constPair a
      rw [Category.assoc a, h₁, h₂] at h₃
      rw [comp_constPair, comp_constPair, ← h₃]
      exact ha
  · intro h
    refine Truth.disj_inr _ ((holds_exists _ _ _).mpr (Locally.here ⟨constPair x v, ?_, h⟩))
    rw [Category.id_comp, comp_constPair, constPair_val, ← Category.assoc, constPair_snd]

variable (ρ 𝒩 X) in
/-- `δ_X` commutes with truncation. -/
theorem isClosed_prependLocus :
    IsClosed (const (𝟙_ C) 𝒩 X ⊗ later ρ (predicates ρ X 𝒩)) (prependLocus ρ X 𝒩) := by
  intro T a b m h ha
  obtain ⟨h₁, h₂⟩ := (prod_res _ _ _).mp h
  rw [eq_constPair a] at ha
  rw [eq_constPair b, const_res_val h₁]
  refine 𝒩.cases_on ρ m (fun S e he => ?_) fun S e k hk => ?_
  · rw [comp_constPair]
    exact prependLocus_zero _ _ (by rw [Category.assoc, h₂.stage, he])
  · have h₂' := h₂.comp e
    rw [hk] at h₂'
    obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le h₂'.le
    obtain ⟨v, hv, -⟩ := later_succ ρ hj
    rw [hv] at h₂'
    obtain ⟨v', hv', e'⟩ := later_res_succ ρ h₂'
    have ha' := holds_precomp ha e
    rw [comp_constPair, hv, prependLocus_succ] at ha'
    rw [comp_constPair, e', prependLocus_succ]
    exact ha'.res hv'

variable (ρ 𝒩 X) in
/-- **`δ_X : ▷V → V` prepends truth.** -/
def prependTruth : later ρ (predicates ρ X 𝒩) ⟶ predicates ρ X 𝒩 :=
  predicateOf ρ (ofStages _ (isClosed_prependLocus ρ X 𝒩))

theorem holdsAt_prependTruth_zero (x : T ⟶ X) (w : T ⟶ (later ρ (predicates ρ X 𝒩)).total)
    (h : w ≫ (later ρ (predicates ρ X 𝒩)).stage = 𝒩.zeroAt T) :
    HoldsAt x (w ≫ (prependTruth ρ X 𝒩).arrow) := by
  rw [prependTruth, holdsAt_predicateOf, at_ofStages]
  exact prependLocus_zero x w h

theorem holdsAt_prependTruth_succ (x : T ⟶ X) (v : T ⟶ (predicates ρ X 𝒩).total) :
    HoldsAt x ((v ≫ laterSucc ρ _) ≫ (prependTruth ρ X 𝒩).arrow) ↔ HoldsAt x v := by
  rw [prependTruth, holdsAt_predicateOf, at_ofStages, prependLocus_succ]

end Operations

/-! ## The classifier -/

section Classifier

variable (𝒩) in
/-- **`(δ_X ∘ ▷φ_f)♯ : 1 → V`.** -/
def runningName : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ predicates ρ X 𝒩 :=
  sharp ρ (snd _ _ ≫ laterMap ρ (stepPredicate 𝒩 f) ≫ prependTruth ρ X 𝒩)

theorem runningName_equation : runningName 𝒩 f ≫ next ρ _ ≫
    laterMap ρ (stepPredicate 𝒩 f) ≫ prependTruth ρ X 𝒩 = runningName 𝒩 f := by
  have k := sharp_equation ρ (snd (𝟙_ (InverseDiagram 𝒩 (𝟙_ C))) _ ≫
    laterMap ρ (stepPredicate 𝒩 f) ≫ prependTruth ρ X 𝒩)
  rwa [lift_snd_assoc, Category.assoc] at k

variable (𝒩) in
/-- The prefix of length `n + 1` which the classifier names. -/
def runningPrefix : 𝒩.N ⟶ (predicates ρ X 𝒩).total :=
  (lift (𝟙 𝒩.N) (toUnit _) ≫ unitElement (𝟙_ C) 𝒩) ≫ (runningName 𝒩 f).arrow

theorem runningPrefix_stage : runningPrefix 𝒩 f ≫ (predicates ρ X 𝒩).stage = 𝟙 𝒩.N := by
  rw [runningPrefix, stage_comp, Category.assoc, unitElement_stage, lift_fst]

theorem runningPrefix_zero (x : T ⟶ X) : HoldsAt x (𝒩.zeroAt T ≫ runningPrefix 𝒩 f) := by
  have e : 𝒩.zeroAt T ≫ runningPrefix 𝒩 f = ((𝒩.zeroAt T ≫ runningPrefix 𝒩 f) ≫
      (next ρ _).arrow ≫ (laterMap ρ (stepPredicate 𝒩 f)).arrow) ≫ (prependTruth ρ X 𝒩).arrow := by
    have k := congrArg Hom.arrow (runningName_equation (𝒩 := 𝒩) f)
    simp only [comp_arrow] at k
    simp only [runningPrefix, Category.assoc]
    rw [k]
  rw [e]
  refine holdsAt_prependTruth_zero x _ ?_
  rw [← comp_arrow, stage_comp, Category.assoc, runningPrefix_stage, Category.comp_id]

theorem runningPrefix_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    HoldsAt x ((n ≫ 𝒩.succ) ≫ runningPrefix 𝒩 f) ↔
      (runStep L f (fibrePredicate ρ X 𝒩)).Factors (lift (n ≫ runningPrefix 𝒩 f) x) := by
  have hs : ∀ {S : C} (m : S ⟶ 𝒩.N), (m ≫ runningPrefix 𝒩 f) ≫ (predicates ρ X 𝒩).stage = m :=
    fun m => by rw [Category.assoc, runningPrefix_stage, Category.comp_id]
  have hr : (predicates ρ X 𝒩).Res ((n ≫ 𝒩.succ) ≫ runningPrefix 𝒩 f) n
      (n ≫ runningPrefix 𝒩 f) := by
    have k : (𝟙_ (InverseDiagram 𝒩 (𝟙_ C))).Res
        ((n ≫ 𝒩.succ) ≫ lift (𝟙 𝒩.N) (toUnit _) ≫ unitElement (𝟙_ C) 𝒩) n
          (n ≫ lift (𝟙 𝒩.N) (toUnit _) ≫ unitElement (𝟙_ C) 𝒩) := by
      obtain ⟨b, hb⟩ := exists_res (A := 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)))
        (a := (n ≫ 𝒩.succ) ≫ lift (𝟙 𝒩.N) (toUnit _) ≫ unitElement (𝟙_ C) 𝒩) (m := n) (by
          simp only [Category.assoc, unitElement_stage, lift_fst, Category.comp_id]
          exact 𝒩.le_succ (𝒩.le_refl n))
      have e : n ≫ lift (𝟙 𝒩.N) (toUnit _) ≫ unitElement (𝟙_ C) 𝒩 = b :=
        unit_total_ext (by
          rw [hb.stage, Category.assoc, Category.assoc, unitElement_stage, lift_fst,
            Category.comp_id]) (toUnit_unique _ _)
      rw [e]
      exact hb
    have k' := (runningName 𝒩 f).natural k
    simpa only [runningPrefix, Category.assoc] using k'
  have e : (n ≫ 𝒩.succ) ≫ runningPrefix 𝒩 f = ((n ≫ runningPrefix 𝒩 f) ≫
      (stepPredicate 𝒩 f).arrow ≫ laterSucc ρ _) ≫ (prependTruth ρ X 𝒩).arrow := by
    have k := congrArg Hom.arrow (runningName_equation (𝒩 := 𝒩) f)
    simp only [comp_arrow] at k
    have hn : ((n ≫ 𝒩.succ) ≫ runningPrefix 𝒩 f) ≫ (next ρ (predicates ρ X 𝒩)).arrow =
        (n ≫ runningPrefix 𝒩 f) ≫ laterSucc ρ _ := next_succ ρ (hs _) hr
    have k' : (n ≫ 𝒩.succ) ≫ runningPrefix 𝒩 f = ((n ≫ 𝒩.succ) ≫ runningPrefix 𝒩 f) ≫
        (next ρ _).arrow ≫ (laterMap ρ (stepPredicate 𝒩 f)).arrow ≫ (prependTruth ρ X 𝒩).arrow := by
      simp only [runningPrefix, Category.assoc]
      rw [k]
    rw [k', ← Category.assoc, hn, Category.assoc, laterSucc_map_assoc]
    simp only [Category.assoc]
  rw [e, ← Category.assoc _ (stepPredicate 𝒩 f).arrow, holdsAt_prependTruth_succ,
    holdsAt_stepPredicate]

/-- **The stage `n` of the classified diagram is `G_n`.** -/
theorem runningPrefix_iff (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    HoldsAt x (n ≫ runningPrefix 𝒩 f) ↔ (running L 𝒩 f).Factors (lift n x) := by
  have key := running_unique L 𝒩 f (pull (runningPrefix 𝒩 f ▷ X) (fibrePredicate ρ X 𝒩))
    (fun T x => by
      rw [holds_pull, lift_whiskerRight, factors_fibrePredicate]
      exact runningPrefix_zero f x)
    (fun T n x => by
      rw [holds_pull, lift_whiskerRight, factors_fibrePredicate, runningPrefix_succ]
      refine ⟨runStep_mono fun S e x' hx' => ?_, runStep_mono fun S e x' hx' => ?_⟩
      · rwa [holds_pull, lift_whiskerRight, Category.assoc]
      · rwa [holds_pull, lift_whiskerRight, Category.assoc] at hx')
  rw [← key, holds_pull, lift_whiskerRight, factors_fibrePredicate]

/-- The inclusion `G ↪ ΔX`. -/
def runInclusion (L : ∀ A : C, PartialMapClassifier ρ σ A) (𝒩 : NumeralObject C)
    (f : X ⟶ (L (Y ⨿ X)).obj) : runBase L 𝒩 f ⟶ const (𝟙_ C) 𝒩 X :=
  toConst (runBase L 𝒩 f) (Run L 𝒩 f).base fun _ _ _ _ h => Res.base (A := Run L 𝒩 f) h

instance mono_runInclusion : Mono (runInclusion L 𝒩 f) where
  right_cancellation g g' e := hom_ext ((run_hasExtent L 𝒩 f).ext
    (g.stage.trans g'.stage.symm) (by
      have k := congrArg (fun t => Hom.arrow t ≫ constVal (𝟙_ C) 𝒩 X) e
      simp only [comp_arrow, Category.assoc] at k
      have hv : (runInclusion L 𝒩 f).arrow ≫ constVal (𝟙_ C) 𝒩 X = (Run L 𝒩 f).base :=
        toConst_val _ _
      rwa [hv] at k))

theorem at_runInclusion (a : T ⟶ (const (𝟙_ C) 𝒩 X).total) :
    At (Subobject.mk (runInclusion L 𝒩 f)) a ↔ (running L 𝒩 f).Factors
      (lift (a ≫ (const (𝟙_ C) 𝒩 X).stage) (a ≫ constVal (𝟙_ C) 𝒩 X)) := by
  have hv : (runInclusion L 𝒩 f).arrow ≫ constVal (𝟙_ C) 𝒩 X = (Run L 𝒩 f).base :=
    toConst_val _ _
  rw [at_mk, (run_hasExtent L 𝒩 f).factors_iff]
  constructor
  · rintro ⟨(b : T ⟶ (runBase L 𝒩 f).total), rfl⟩
    exact ⟨b, (stage_comp (runInclusion L 𝒩 f) b).symm, by rw [Category.assoc, hv]⟩
  · rintro ⟨b, h₁, h₂⟩
    refine ⟨b, const_ext ?_ (toUnit_unique _ _) ?_⟩
    · exact (stage_comp (runInclusion L 𝒩 f) b).trans h₁
    · rw [Category.assoc, hv, h₂]

/-- **`(δ_X ∘ ▷φ_f)♯` classifies `G = Run(f) ↪ ΔX`**: the predicate on `ΔX` that it names is the
subobject `G`. -/
theorem runningName_classifies :
    (truthRepresentation (𝟙_ C) 𝒩 ρ).homEquiv
        (lift (𝟙 _) (toUnit _ ≫ runningName 𝒩 f) ≫ ev ρ (const (𝟙_ C) 𝒩 X) _) =
      Subobject.mk (runInclusion L 𝒩 f) := by
  refine ext_at fun T a => ?_
  have h : a ≫ (lift (𝟙 (const (𝟙_ C) 𝒩 X)) (toUnit _ ≫ runningName 𝒩 f)).arrow =
      constPair (a ≫ constVal (𝟙_ C) 𝒩 X)
        ((a ≫ (const (𝟙_ C) 𝒩 X).stage) ≫ runningPrefix 𝒩 f) := by
    have e₂ : a ≫ (toUnit (const (𝟙_ C) 𝒩 X) ≫ runningName 𝒩 f).arrow =
        (a ≫ (const (𝟙_ C) 𝒩 X).stage) ≫ runningPrefix 𝒩 f := by
      rw [comp_arrow, runningPrefix, ← Category.assoc, ← Category.assoc _ (_ ≫ _) _]
      refine congrArg (· ≫ (runningName 𝒩 f).arrow) (unit_total_ext ?_ (toUnit_unique _ _))
      rw [stage_comp]
      simp only [Category.assoc, unitElement_stage, lift_fst, Category.comp_id]
    apply prod_hom_ext
    · rw [Category.assoc, ← comp_arrow, lift_fst, constPair, pair_fst]
      apply const_ext
      · rw [constElement_stage, Category.assoc _ (runningPrefix 𝒩 f), runningPrefix_stage,
          Category.comp_id]
        exact congrArg (· ≫ _) (Category.comp_id a)
      · exact toUnit_unique _ _
      · rw [constElement_val]
        exact congrArg (· ≫ _) (Category.comp_id a)
    · rw [Category.assoc, ← comp_arrow, lift_snd, constPair, pair_snd, e₂]
  rw [(truthRepresentation (𝟙_ C) 𝒩 ρ).homEquiv_comp, at_runInclusion, ← runningPrefix_iff]
  exact (at_pull _ _ _).trans (iff_of_eq (congrArg (At (genericPredicate ρ X 𝒩)) h))

end Classifier

/-! ## Semidecidable stages -/

section Stages

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-- **Every domain `H_n` is semidecidable**, uniformly in `n`. -/
theorem survive_admissible :
    Admissible ρ σ (survive 𝒩 hD hb f) := Partial.extent_admissible _

theorem finishedBy_admissible : Admissible ρ σ (finishedBy 𝒩 hD hb f) :=
  Partial.extent_admissible _

/-- `G_n` is the union of the finished part and `H_n`. -/
theorem running_eq_disj : running L 𝒩 f =
    Truth.disj ρ (finishedBy 𝒩 hD hb f) (survive 𝒩 hD hb f) := by
  refine eq_of_holds fun T w => ?_
  obtain ⟨n, x, rfl⟩ : ∃ n x, w = lift n x := ⟨w ≫ fst _ _, w ≫ snd _ _, by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  constructor
  · exact running_cases 𝒩 hD hb f
  · intro h
    refine disj_cases h (fun S e he => ?_) fun S e he => ?_
    · rw [comp_lift] at he ⊢
      exact finishedBy_running 𝒩 hD hb f he
    · rw [comp_lift] at he ⊢
      exact survive_running 𝒩 hD hb f he

include hD hb in
/-- **Every stage `G_n` is semidecidable**, uniformly in `n`. -/
theorem running_admissible (hN : Overt ρ σ 𝒩.N) : Admissible ρ σ (running L 𝒩 f) := by
  rw [running_eq_disj f hD hb]
  exact hN.admissible_disj (finishedBy_admissible f hD hb) (survive_admissible f hD hb)

end Stages

/-! ## Classification by `ΔΣ` -/

section Total

/-- **The whole mono `G ↪ ΔX` is classified by `ΔΣ` exactly when the partial step is total.**
Classification forces `G_1 = dom f` to equal `G_0 = X`, and totality gives `G_n = X`. -/
theorem run_constSigma_iff (hD : IsDominance ρ σ) :
    Admissible (truthRepresentation (𝟙_ C) 𝒩 ρ) (constSigma (𝟙_ C) 𝒩 σ)
        (Subobject.mk (runInclusion L 𝒩 f)) ↔ Partial.extent f = ⊤ := by
  constructor
  · intro h
    obtain ⟨-, hi⟩ := (admissible_iff _).mp h
    refine eq_of_holds fun T x => iff_of_true ?_ (holds_top _)
    have h₀ : At (Subobject.mk (runInclusion L 𝒩 f)) (constElement (𝒩.zeroAt T) (toUnit T) x) := by
      rw [at_runInclusion, constElement_stage, constElement_val]
      exact running_zero x
    have hr : (const (𝟙_ C) 𝒩 X).Res (constElement (𝒩.zeroAt T ≫ 𝒩.succ) (toUnit T) x)
        (𝒩.zeroAt T) (constElement (𝒩.zeroAt T) (toUnit T) x) := by
      rw [const_res, constElement_stage, constElement_base, constElement_val]
      exact ⟨𝒩.zero_le _, rfl⟩
    have h₁ := (hi hr).mpr h₀
    rw [at_runInclusion, constElement_stage, constElement_val, running_succ] at h₁
    refine runStep_cases h₁ (fun S e y hy => ?_) fun S e x' hx' _ => ?_
    · exact (Partial.factors_extent f _).mpr ⟨_, hy⟩
    · exact (Partial.factors_extent f _).mpr ⟨_, hx'⟩
  · intro h
    obtain ⟨g, hg⟩ := (Partial.factors_extent f (𝟙 X)).mp (by rw [h]; exact holds_top _)
    rw [Category.id_comp] at hg
    subst hg
    have e : Subobject.mk (runInclusion L 𝒩 (g ≫ (L (Y ⨿ X)).defined)) = ⊤ :=
      ext_at fun T a => iff_of_true (by
        rw [at_runInclusion, running_total]
        exact holds_top _) (at_top a)
    rw [e]
    exact (isDominance_constSigma hD).total _

end Total

end FiniteReturns

end EffectiveDomainTheory
