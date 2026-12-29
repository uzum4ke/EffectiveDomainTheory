import EffectiveDomainTheory.PartialFunctions.FunctionObject
import EffectiveDomainTheory.PartialFunctions.DiscreteDecisions
import EffectiveDomainTheory.DomainTheory.LiftedObservations
import EffectiveDomainTheory.DomainTheory.LiftedPresentation
import EffectiveDomainTheory.OrderTheory.ScottExponentials

/-!
# The effective numerical exponential (§30, Theorem 30.4)

Let `N` be the discrete dcpo on a natural numbers object observed by `Σ^N`
(`FunctionObject.numeralsObs`), `N⊥` its observed domain lift (`FunctionObject.liftedObs`,
Theorem 22.2) and `F` the function object of finite partial graphs (`FunctionObject.observed`).

* **Partial maps are Scott maps into the lift.** A partial graph `R` names `n ↦ R(n) : N → N⊥`
  (`FunctionObject.applyArrow`), and every map out of the discrete dcpo `N` is Scott-continuous
  (`Scott.discrete_locus`). The graph `{(n, m) | f(n) = η m}` of a Scott map `f : N → N⊥` is
  functional (`FunctionObject.fromFunction`). These are inverse isomorphisms of Ω-categories
  (`FunctionObject.functionIso`). With Proposition 30.3 the underlying dcpo of `F` is the Scott
  function space `[N → N⊥]` (`FunctionObject.dcpoIso`); no program index is assigned.
* **Evaluation** `ev : F × N → N⊥` (`FunctionObject.evalDcpo`) is defined by the functional
  relation `R_I`: `ev(I, n) = η m ⇔ (n, m) ∈ R_I` (`FunctionObject.evalDcpo_eq_iff`). It is
  jointly Scott-continuous, as the evaluation of the Scott exponential.
* **`ev` is effective** (`FunctionObject.ev`). The inverse image of a generator `U⁺` of `N⊥` is
  the overt union `⋃_{(n₀, m) | U(m)} δ_{{(n₀, m)}} × {n₀}` of rectangle observations
  (`FunctionObject.comap_evalDcpo_plus`); the observation closure does the rest (Lemma 13.2).
* **Currying.** For `h : X × N → N⊥`, `λh(x)` is the ideal of finite graphs compatible with
  `n ↦ h(x, n)` (`FunctionObject.mem_curryDcpo`); it preserves directed joins as the Scott
  transpose (`FunctionObject.curryDcpo`). Its coordinate predicate is the finite conjunction
  (30.4) `δ_g(λh(x)) ⇔ ⋀_{(n,m) ∈ g} [h(x, n) = η m]` (`FunctionObject.delta_comap_curry`). Each
  factor is an observation of `X` by effectiveness of `h` and **insertion of the effective
  numeral** (`ObservedDcpo.obs_insert`), finite folding is uniform in `g`
  (`ObservedDcpo.obs_finiteMeet`), and (30.3) with overtness of `G` shows that `λh` is effective
  (`FunctionObject.obs_comap_curry`, `FunctionObject.lam`).
* **Theorem 30.4.** `EDcpoΣ(X, F) ≅ EDcpoΣ(X × N, N⊥)` by `k ↦ ev ∘ (k × id)` with inverse
  `h ↦ λh` (`FunctionObject.homEquiv`), natural in `X` (`FunctionObject.homEquiv_naturality`). The
  transpose is characterized by the evaluation triangle (`FunctionObject.eval_triangle`,
  `FunctionObject.eq_lam_iff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T X Y : C}

/-! ## Scott maps out of a discrete dcpo -/

namespace Scott

variable {D E : Ideal.Algebra ρ}

/-- Every map out of a discrete order is monotone. -/
theorem discrete_functorLocus
    (hD : ∀ ⦃T : C⦄ (x y : T ⟶ D.A.carrier), D.A.relates x y → x = y)
    (f : Γ ⟶ OmegaCat.FunctionSpace D.A E.A) : (OmegaCat.functorLocus D.A E.A).Factors f :=
  (OmegaCat.functorLocus_holds f).mpr fun T e x y hxy => by
    rw [hD x y hxy]
    exact E.A.refl _

/-- Every monotone map out of a discrete dcpo preserves ideal suprema: the members of an ideal
of a discrete order are its supremum. -/
theorem discrete_locus (hD : ∀ ⦃T : C⦄ (x y : T ⟶ D.A.carrier), D.A.relates x y → x = y)
    (s : Γ ⟶ codes D E) : (locus D E).Factors s := by
  refine (locus_holds D E s).mpr fun T e I => ?_
  have hmem : ∀ ⦃T' : C⦄ (d : T' ⟶ T) (p : T' ⟶ D.A.carrier), Ideal.Mem D.A p (d ≫ I) →
      p = (d ≫ I) ≫ D.a.arrow := fun T' d p hp => hD _ _ (Ideal.le_sup D hp)
  have hev : lift I (e ≫ s) ≫ evaluateSup D E =
      OmegaCat.evalAt (I ≫ D.a.arrow) (e ≫ s ≫ (OmegaCat.functorLocus D.A E.A).arrow) := by
    simp only [evaluateSup, OmegaCat.comp_evalAt, lift_fst_assoc, lift_snd_assoc,
      Category.assoc]
  rw [hev]
  apply Ideal.algebra_separated E
  · obtain ⟨S, d, hd, p, hp⟩ := Ideal.inhabited D.A I
    have := hd
    apply E.A.reflect d
    have h := (supEvaluate_le D E I (e ≫ s) (lift I (e ≫ s) ≫ supEvaluate D E)).mp
      (E.A.refl _) d p hp
    have hp' := hmem d p hp
    rw [OmegaCat.comp_evalAt, ← Category.assoc d I, ← hp']
    simpa only [Category.assoc] using h
  · refine (supEvaluate_le D E I (e ≫ s) _).mpr fun T' d p hp => ?_
    rw [hmem d p hp]
    simp only [OmegaCat.comp_evalAt, Category.assoc]
    exact E.A.refl _

end Scott

/-! ## Inverse images of unions, rectangles, and insertion of a parameter -/

/-- Inverse image preserves weighted unions. -/
theorem Upper.union_imageOver_comap {A : C} {P Q : OmegaCat ρ} (f : P ⟶ Q)
    (k : A ⊗ Γ ⟶ (Upper.obj Q).carrier) (S : Subobject (A ⊗ Γ)) :
    Upper.union Q (Family.imageOver k S) ≫ Upper.comap f =
      Upper.union P (Family.imageOver (k ≫ Upper.comap f) S) := by
  apply Upper.ext
  intro T e p
  rw [← Category.assoc, Upper.mem_comap, Upper.mem_union_imageOver, Upper.mem_union_imageOver]
  constructor
  · refine fun h => h.map fun S' d ⟨a, ha, hm⟩ => ⟨a, ha, ?_⟩
    rw [← Category.assoc, Upper.mem_comap]
    simpa only [Category.assoc] using hm
  · refine fun h => h.map fun S' d ⟨a, ha, hm⟩ => ⟨a, ha, ?_⟩
    rw [← Category.assoc, Upper.mem_comap] at hm
    simpa only [Category.assoc] using hm

namespace ObservedDcpo

variable (X Y : ObservedDcpo ρ σ)

/-- Membership in a rectangle `π₁* V ∧ π₂* W`. -/
theorem mem_rectangle (r : Γ ⟶ (X.obs : C) ⊗ (Y.obs : C))
    (p : Γ ⟶ X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier) :
    Upper.Mem (prodDcpo X Y).A p (r ≫ rectangle X Y) ↔
      Upper.Mem X.dcpo.A (p ≫ fst _ _) (r ≫ fst _ _ ≫ X.obs.arrow) ∧
        Upper.Mem Y.dcpo.A (p ≫ snd _ _) (r ≫ snd _ _ ≫ Y.obs.arrow) := by
  have e : r ≫ rectangle X Y =
      lift ((r ≫ fst _ _ ≫ X.obs.arrow) ≫ Upper.comap (Ideal.productFirst X.dcpo Y.dcpo).f)
        ((r ≫ snd _ _ ≫ Y.obs.arrow) ≫ Upper.comap (Ideal.productSecond X.dcpo Y.dcpo).f) ≫
          Upper.meet _ := by
    simp only [rectangle, comp_lift_assoc, Category.assoc]
  rw [e, Upper.mem_meet, Upper.mem_comap, Upper.mem_comap]
  exact Iff.rfl

/-- `y ↦ (x ↦ (x, y))`: the monotone insertions `X → X × Y` at a parameter of `Y`. -/
def insertCode : Y.dcpo.A.carrier ⟶ (OmegaCat.functorLocus X.dcpo.A (prodDcpo X Y).A : C) :=
  (OmegaCat.functorLocus X.dcpo.A (prodDcpo X Y).A).factorThru
    (MonoidalClosed.curry (𝟙 (X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier)))
    ((OmegaCat.functorLocus_holds _).mpr fun T e x x' h => by
      rw [OmegaCat.evalAt_curry, OmegaCat.evalAt_curry, Category.comp_id, Category.comp_id]
      exact (OmegaCat.product_relates ..).mpr (by
        simpa only [lift_fst, lift_snd] using And.intro h (Y.dcpo.A.refl e)))

theorem mem_insertCode (W : Γ ⟶ (Upper.obj (prodDcpo X Y).A).carrier)
    (y : Γ ⟶ Y.dcpo.A.carrier) (x : Γ ⟶ X.dcpo.A.carrier) :
    Upper.Mem X.dcpo.A x (lift W (y ≫ insertCode X Y) ≫ Upper.comapCode _ _) ↔
      Upper.Mem (prodDcpo X Y).A (lift x y) W := by
  rw [Upper.mem_comapCode, insertCode, Category.assoc, Subobject.factorThru_arrow,
    OmegaCat.evalAt_curry, Category.comp_id]

/-- **Insertion of a parameter.** If the observations of `Y` are `Σ`-valued, then fixing the
second argument of an observation of `X × Y` gives an observation of `X`, uniformly in the
parameter. A generating rectangle specializes to `V ∧ [W(y)]`, a meet with a `Σ`-constant, and
inverse image along a family of monotone maps preserves the observation closure (Lemma 13.2). -/
theorem obs_insert (hY : Y.obs ≤ SemidecidableUpper.uppers σ Y.dcpo.A)
    {W : Γ ⟶ (Upper.obj (prodDcpo X Y).A).carrier} (hW : (prod X Y).obs.Factors W)
    (y : Γ ⟶ Y.dcpo.A.carrier) :
    X.obs.Factors (lift W (y ≫ insertCode X Y) ≫ Upper.comapCode _ _) := by
  have hW' : Family.Holds (closure σ (prodDcpo X Y).A
      (Family.changeParam (globalFamily (rectangles X Y)) (toUnit Y.dcpo.A.carrier))) W y := by
    rw [← closure_substitute, Family.holds_changeParam, ← globalFamily_generated,
      holds_globalFamily]
    exact hW
  have hc := comapCode_closure (insertCode X Y) (X.isObservation.changeParam (toUnit _))
    (fun T V j hV => ?_) hW'
  · rw [Family.holds_changeParam, holds_globalFamily] at hc
    exact hc
  rw [Family.holds_changeParam, holds_globalFamily] at hV ⊢
  obtain ⟨S, e, he, a, ha, -⟩ := (holds_exists ..).mp hV
  have := he
  apply holds_of_cover e
  obtain ⟨u, hu⟩ := (SemidecidableUpper.factors_uppers _).mp
    (Subobject.factors_of_le _ hY (Subobject.factors_comp_arrow (a ≫ snd _ _)))
  obtain ⟨s, hs⟩ : ∃ s : S ⟶ (σ : C), s ≫ σ.arrow = SemidecidableUpper.value σ u (e ≫ j) := ⟨_, rfl⟩
  have key : e ≫ lift V (j ≫ insertCode X Y) ≫ Upper.comapCode _ _ =
      lift (a ≫ fst _ _ ≫ X.obs.arrow) (s ≫ σ.arrow ≫ Upper.constant _) ≫ Upper.meet _ := by
    apply Upper.ext
    intro S' d x
    have e₁ : d ≫ e ≫ lift V (j ≫ insertCode X Y) ≫ Upper.comapCode _ _ =
        lift (d ≫ e ≫ V) ((d ≫ e ≫ j) ≫ insertCode X Y) ≫ Upper.comapCode _ _ := by
      simp only [comp_lift_assoc, Category.assoc]
    have e₂ : d ≫ e ≫ V = (d ≫ a) ≫ rectangle X Y := by rw [Category.assoc, ha]
    have e₃ : (d ≫ a) ≫ snd _ _ ≫ Y.obs.arrow =
      (d ≫ u) ≫ SemidecidableUpper.toUpper σ Y.dcpo.A := by
      rw [Category.assoc, ← Category.assoc a, ← hu, Category.assoc]
    rw [e₁, mem_insertCode, e₂, mem_rectangle, comp_lift_assoc, Upper.mem_meet, lift_fst,
      lift_snd, e₃, SemidecidableUpper.mem_toUpper, ← SemidecidableUpper.comp_value, ← hs,
      show d ≫ s ≫ σ.arrow ≫ Upper.constant X.dcpo.A =
        (d ≫ s ≫ σ.arrow) ≫ Upper.constant X.dcpo.A by simp only [Category.assoc],
      Upper.mem_constant]
    simp only [Category.assoc]
  rw [key]
  refine obs_meet X (by simpa only [Category.assoc] using
    Subobject.factors_comp_arrow (a ≫ fst _ _)) ?_
  have hk := X.isObservation.constant (toUnit S) s
  rwa [holds_globalFamily] at hk

end ObservedDcpo

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

/-! ## The numerals and their lift -/

variable (ρ) in
/-- The discrete dcpo `N` (`DiscreteDcpo.dcpo`), with its fields displayed. -/
abbrev numerals : Ideal.Algebra ρ where
  A := OmegaCat.discrete ρ 𝒩.N
  a := DiscreteDcpo.supHom ρ 𝒩.N
  unit := (DiscreteDcpo.dcpo ρ 𝒩.N).unit
  assoc := (DiscreteDcpo.dcpo ρ 𝒩.N).assoc

theorem numerals_eq : numerals ρ 𝒩 = DiscreteDcpo.dcpo ρ 𝒩.N := rfl

theorem numerals_discrete ⦃T : C⦄ (x y : T ⟶ 𝒩.N) (h : (numerals ρ 𝒩).A.relates x y) :
    x = y :=
  (OmegaCat.discrete_relates ρ x y).mp h

variable (ρ) in
/-- The domain lift `N⊥` (`Partial.dcpo`, Lemma 22.1), with its fields displayed. -/
abbrev lifted : Ideal.Algebra ρ where
  A := Partial.obj (omegaLift ρ) (numerals ρ 𝒩).A
  a := Partial.sup (numerals ρ 𝒩)
  unit := (Partial.dcpo (numerals ρ 𝒩)).unit
  assoc := (Partial.dcpo (numerals ρ 𝒩)).assoc

theorem lifted_eq : lifted ρ 𝒩 = Partial.dcpo (numerals ρ 𝒩) := rfl

variable (σ) in
/-- **`N` observed by `Σ^N`** (`DiscreteDcpo.observed`). -/
abbrev numeralsObs (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := numerals ρ 𝒩
  obs := SemidecidableUpper.uppers σ (OmegaCat.discrete ρ 𝒩.N)
  isObservation := SemidecidableUpper.uppers_isObservation hD _
  scott _ U _ := DiscreteDcpo.isScott U

theorem numeralsObs_eq (hD : IsDominance ρ σ) :
    numeralsObs σ 𝒩 hD = DiscreteDcpo.observed σ 𝒩.N hD := rfl

variable (σ) in
/-- **`N⊥` with the observations generated by the extensions `U⁺`**
(`Partial.observed`, Theorem 22.2). -/
abbrev liftedObs (hD : IsDominance ρ σ) : ObservedDcpo ρ σ :=
  ObservedDcpo.ofGenerators (lifted ρ 𝒩) (Partial.plusObs _ (numeralsObs σ 𝒩 hD).obs)
    fun _ W hW => by
      obtain ⟨U, hU, rfl⟩ := (Partial.factors_plusObs W).mp hW
      exact Partial.isScott_plus ((numeralsObs σ 𝒩 hD).scott U hU)

theorem liftedObs_eq (hD : IsDominance ρ σ) :
    liftedObs σ 𝒩 hD = Partial.observed (numeralsObs σ 𝒩 hD) := rfl

/-! ## Partial maps are Scott maps `N → N⊥` -/

variable (ρ) in
/-- The Scott maps `N → N⊥`. -/
abbrev scottMaps : OmegaCat ρ := Scott.functionObject (numerals ρ 𝒩) (lifted ρ 𝒩)

variable (ρ) in
/-- `{((n, R), m) | (n, m) ∈ R}`. -/
def applyRel : Subobject ((𝒩.N ⊗ (functionalLocus ρ 𝒩 : C)) ⊗ 𝒩.N) :=
  pull (lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
    (fst _ _ ≫ snd _ _ ≫ (functionalLocus ρ 𝒩).arrow)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N))

theorem factors_applyRel (x : T ⟶ 𝒩.N ⊗ (functionalLocus ρ 𝒩 : C)) (m : T ⟶ 𝒩.N) :
    (applyRel ρ 𝒩).Factors (lift x m) ↔
      Mem ρ (lift (x ≫ fst _ _) m) (x ≫ snd _ _ ≫ (functionalLocus ρ 𝒩).arrow) := by
  rw [applyRel, holds_pull]
  simp only [comp_lift, lift_fst_assoc, lift_snd, Mem, Family.Holds]

/-- A partial graph has at most one value at each input. -/
instance mono_applyRel : Mono ((applyRel ρ 𝒩).arrow ≫ fst _ _) where
  right_cancellation {T} a b h := by
    have hm : ∀ c : T ⟶ (applyRel ρ 𝒩 : C), Mem ρ
        (lift (c ≫ (applyRel ρ 𝒩).arrow ≫ fst _ _ ≫ fst _ _) (c ≫ (applyRel ρ 𝒩).arrow ≫ snd _ _))
        (c ≫ (applyRel ρ 𝒩).arrow ≫ fst _ _ ≫ snd _ _ ≫ (functionalLocus ρ 𝒩).arrow) := by
      intro c
      have e : lift (c ≫ (applyRel ρ 𝒩).arrow ≫ fst _ _) (c ≫ (applyRel ρ 𝒩).arrow ≫ snd _ _) =
          c ≫ (applyRel ρ 𝒩).arrow := by
        simp only [← Category.assoc, lift_comp_fst_snd]
      have k := (factors_applyRel 𝒩 (c ≫ (applyRel ρ 𝒩).arrow ≫ fst _ _)
        (c ≫ (applyRel ρ 𝒩).arrow ≫ snd _ _)).mp (by
          rw [e]
          exact Subobject.factors_comp_arrow c)
      simpa only [Category.assoc] using k
    have h₁ := congrArg (· ≫ fst 𝒩.N (functionalLocus ρ 𝒩 : C)) h
    have h₂ := congrArg (· ≫ snd 𝒩.N (functionalLocus ρ 𝒩 : C) ≫ (functionalLocus ρ 𝒩).arrow) h
    simp only [Category.assoc] at h₁ h₂
    have ha := hm a
    have hb := hm b
    rw [h₁, h₂] at ha
    have hf := (factors_functionalLocus 𝒩 _).mp (Subobject.factors_comp_arrow
      (b ≫ (applyRel ρ 𝒩).arrow ≫ fst _ _ ≫ snd _ _))
    have k := hf (𝟙 T) _ _ (by simpa only [Category.id_comp, Category.assoc] using hb)
      (by simpa only [Category.id_comp, Category.assoc] using ha)
      (by simp only [lift_fst])
    simp only [lift_snd] at k
    apply (cancel_mono (applyRel ρ 𝒩).arrow).mp
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using h
    · simpa only [Category.assoc] using k

variable (ρ) in
/-- `(n, R) ↦ R(n)`: the partial value of a partial graph. -/
def applyArrow : 𝒩.N ⊗ (functionalLocus ρ 𝒩 : C) ⟶ (omegaLift ρ 𝒩.N).obj :=
  (omegaLift ρ 𝒩.N).name ((applyRel ρ 𝒩).arrow ≫ fst _ _) ((applyRel ρ 𝒩).arrow ≫ snd _ _)
    (admissible_all _ _)

/-- `R(n) = η m ⇔ (n, m) ∈ R`. -/
theorem applyArrow_eq_iff (x : T ⟶ 𝒩.N ⊗ (functionalLocus ρ 𝒩 : C)) (m : T ⟶ 𝒩.N) :
    x ≫ applyArrow ρ 𝒩 = m ≫ (omegaLift ρ 𝒩.N).defined ↔
      Mem ρ (lift (x ≫ fst _ _) m) (x ≫ snd _ _ ≫ (functionalLocus ρ 𝒩).arrow) := by
  rw [applyArrow, (omegaLift ρ 𝒩.N).value_iff ((omegaLift ρ 𝒩.N).name_pullback ..),
    ← factors_applyRel]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e : lift x (w ≫ (applyRel ρ 𝒩).arrow ≫ snd _ _) = w ≫ (applyRel ρ 𝒩).arrow := by
      rw [← hw]
      simp only [← Category.assoc, lift_comp_fst_snd]
    rw [e]
    exact Subobject.factors_comp_arrow w
  · intro h
    refine ⟨(applyRel ρ 𝒩).factorThru _ h, ?_, ?_⟩
    · rw [Subobject.factorThru_arrow_assoc, lift_fst]
    · rw [Subobject.factorThru_arrow_assoc, lift_snd]

variable (ρ) in
/-- `R ↦ (n ↦ R(n))`, as a Scott map `N → N⊥`. -/
def toFunction : (functionalLocus ρ 𝒩 : C) ⟶ (scottMaps ρ 𝒩).carrier :=
  (Scott.locus (numerals ρ 𝒩) (lifted ρ 𝒩)).factorThru
    ((OmegaCat.functorLocus (numerals ρ 𝒩).A (lifted ρ 𝒩).A).factorThru
      (MonoidalClosed.curry (applyArrow ρ 𝒩)) (Scott.discrete_functorLocus (numerals_discrete 𝒩) _))
    (Scott.discrete_locus (numerals_discrete 𝒩) _)

theorem valueAt_toFunction (R : T ⟶ (functionalLocus ρ 𝒩 : C)) (n : T ⟶ 𝒩.N) :
    Scott.valueAt (numerals ρ 𝒩) (lifted ρ 𝒩) (R ≫ toFunction ρ 𝒩) n =
      lift n R ≫ applyArrow ρ 𝒩 := by
  simp only [Scott.valueAt, Scott.functionCode, toFunction, Category.assoc,
    Subobject.factorThru_arrow_assoc, Subobject.factorThru_arrow]
  exact OmegaCat.evalAt_curry (P := (numerals ρ 𝒩).A) (Q := (lifted ρ 𝒩).A) (applyArrow ρ 𝒩) n R

variable (ρ) in
/-- `{((n, m), f) | f(n) = η m}`. -/
def functionGraph : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (scottMaps ρ 𝒩).carrier) :=
  equalizerSubobject (Scott.valueAt (numerals ρ 𝒩) (lifted ρ 𝒩) (snd _ _) (fst _ _ ≫ fst _ _))
    (fst _ _ ≫ snd _ _ ≫ (omegaLift ρ 𝒩.N).defined)

theorem holds_functionGraph (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (f : T ⟶ (scottMaps ρ 𝒩).carrier) :
    Family.Holds (functionGraph ρ 𝒩) p f ↔
      Scott.valueAt (numerals ρ 𝒩) (lifted ρ 𝒩) f (p ≫ fst _ _) =
        (p ≫ snd _ _) ≫ (omegaLift ρ 𝒩.N).defined := by
  rw [Family.Holds, functionGraph, equalizerSubobject_factors_iff, Scott.comp_valueAt]
  simp only [lift_snd, lift_fst_assoc, Category.assoc]

variable (ρ) in
/-- `f ↦ {(n, m) | f(n) = η m}`: the graph of a Scott map `N → N⊥` is functional. -/
def fromFunction : (scottMaps ρ 𝒩).carrier ⟶ (functionalLocus ρ 𝒩 : C) :=
  (functionalLocus ρ 𝒩).factorThru (classify ρ (functionGraph ρ 𝒩))
    ((factors_functionalLocus 𝒩 _).mpr fun S e p q hp hq hpq => by
      rw [mem_classify, holds_functionGraph] at hp hq
      rw [hpq, hp] at hq
      exact (cancel_mono (omegaLift ρ 𝒩.N).defined).mp hq.symm)

theorem mem_fromFunction (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (f : T ⟶ (scottMaps ρ 𝒩).carrier) :
    Mem ρ p (f ≫ fromFunction ρ 𝒩 ≫ (functionalLocus ρ 𝒩).arrow) ↔
      Scott.valueAt (numerals ρ 𝒩) (lifted ρ 𝒩) f (p ≫ fst _ _) =
        (p ≫ snd _ _) ≫ (omegaLift ρ 𝒩.N).defined := by
  rw [fromFunction, Subobject.factorThru_arrow, mem_classify, holds_functionGraph]

theorem mem_fromFunction_toFunction (R : T ⟶ (functionalLocus ρ 𝒩 : C))
    (p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    Mem ρ p ((R ≫ toFunction ρ 𝒩) ≫ fromFunction ρ 𝒩 ≫ (functionalLocus ρ 𝒩).arrow) ↔
      Mem ρ p (R ≫ (functionalLocus ρ 𝒩).arrow) := by
  rw [mem_fromFunction, valueAt_toFunction, applyArrow_eq_iff]
  simp only [lift_fst, lift_snd_assoc, lift_comp_fst_snd]

/-- Scott maps `N → N⊥` are determined by the graphs of their values. -/
theorem scottMaps_ext {f g : Γ ⟶ (scottMaps ρ 𝒩).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (n m : T ⟶ 𝒩.N),
      Scott.valueAt (numerals ρ 𝒩) (lifted ρ 𝒩) (e ≫ f) n = m ≫ (omegaLift ρ 𝒩.N).defined ↔
        Scott.valueAt (numerals ρ 𝒩) (lifted ρ 𝒩) (e ≫ g) n =
          m ≫ (omegaLift ρ 𝒩.N).defined) : f = g := by
  apply OmegaCat.pointwise_ext (j := Scott.functionCode (numerals ρ 𝒩) (lifted ρ 𝒩))
  intro T e n
  apply (omegaLift ρ 𝒩.N).hom_ext
  intro T' d m
  have k := h (d ≫ e) (d ≫ n) m
  simp only [Scott.valueAt, OmegaCat.comp_evalAt, Category.assoc] at k ⊢
  exact k

variable (ρ) in
/-- **Ω-partial maps `N ⇀ N` are the Scott maps `N → N⊥`**, by `R ↦ (n ↦ R(n))` with inverse
`f ↦ {(n, m) | f(n) = η m}`. -/
def functionIso : partialMaps ρ 𝒩 ≅ scottMaps ρ 𝒩 where
  hom := OmegaFunctor.ofArrow (toFunction ρ 𝒩) fun T R R' hR => by
    apply (Scott.pointwise_iff _ _ _ _).mpr
    intro S e n
    rw [← Category.assoc, ← Category.assoc, valueAt_toFunction, valueAt_toFunction]
    apply (Partial.relates_iff _ _).mpr
    intro S' d m hm
    refine ⟨m, ?_, (numerals ρ 𝒩).A.refl m⟩
    rw [← Category.assoc, applyArrow_eq_iff] at hm ⊢
    simp only [comp_lift, lift_fst, lift_snd_assoc] at hm ⊢
    have k := (partialMaps_relates 𝒩 R R').mp hR (d ≫ e) _
      (by simpa only [Category.assoc] using hm)
    simpa only [Category.assoc] using k
  inv := OmegaFunctor.ofArrow (fromFunction ρ 𝒩) fun T f g hfg => by
    apply (partialMaps_relates 𝒩 _ _).mpr
    intro S e p hp
    simp only [Category.assoc] at hp ⊢
    rw [← Category.assoc e f, mem_fromFunction] at hp
    rw [← Category.assoc e g, mem_fromFunction]
    have k := (Scott.pointwise_iff _ _ f g).mp hfg e (p ≫ fst _ _)
    rw [hp] at k
    obtain ⟨y, hy, hxy⟩ := (Partial.eta_relates_iff _ _).mp k
    rw [hy, (OmegaCat.discrete_relates ..).mp hxy]
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply partialMaps_ext
    intro T e p
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.id_comp,
      Category.assoc]
    rw [← Category.assoc e, mem_fromFunction_toFunction]
  inv_hom_id := by
    apply OmegaFunctor.ext
    apply scottMaps_ext
    intro T e n m
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id]
    rw [← Category.assoc e, valueAt_toFunction, applyArrow_eq_iff]
    simp only [lift_fst, lift_snd_assoc]
    rw [Category.assoc, mem_fromFunction]
    simp only [lift_fst, lift_snd]

theorem functionIso_hom_arrow : (functionIso ρ 𝒩).hom.arrow = toFunction ρ 𝒩 := rfl

theorem functionIso_inv_arrow : (functionIso ρ 𝒩).inv.arrow = fromFunction ρ 𝒩 := rfl

/-! ## `F ≅ [N → N⊥]`, evaluation and currying -/

@[reassoc (attr := simp)] theorem subgraphs_graph :
    subgraphs ρ 𝒩 ≫ graph ρ 𝒩 = (functionalLocus ρ 𝒩).arrow := by
  have h := congrArg OmegaFunctor.arrow (graphIso ρ 𝒩).inv_hom_id
  simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, graphIso_inv_arrow,
    graphIso_hom_arrow] at h
  rw [← graphArrow_arrow, ← Category.assoc, h, Category.id_comp]

/-- Ideals of finite graphs are determined by their graphs. -/
theorem carrier_ext {I J : Γ ⟶ carrier ρ 𝒩}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (n m : T ⟶ 𝒩.N),
      Mem ρ (lift n m) ((e ≫ I) ≫ graph ρ 𝒩) ↔ Mem ρ (lift n m) ((e ≫ J) ≫ graph ρ 𝒩)) :
    I = J := by
  have e : I ≫ graphArrow 𝒩 = J ≫ graphArrow 𝒩 := by
    apply partialMaps_ext
    intro T e p
    rw [← lift_comp_fst_snd p]
    simpa only [Category.assoc, graphArrow_arrow] using h e (p ≫ fst _ _) (p ≫ snd _ _)
  have hi := congrArg OmegaFunctor.arrow (graphIso ρ 𝒩).hom_inv_id
  simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, graphIso_inv_arrow,
    graphIso_hom_arrow] at hi
  simpa only [Category.assoc, hi, Category.comp_id] using congrArg (· ≫ subgraphs ρ 𝒩) e

/-- `{(n, m)} ∈ I ⇔ (n, m) ∈ R_I`. -/
theorem single_mem_iff (q : T ⟶ 𝒩.N ⊗ 𝒩.N) (I : T ⟶ carrier ρ 𝒩) :
    (pres ρ 𝒩).Mem (q ≫ single 𝒩) I ↔ Mem ρ q (I ≫ graph ρ 𝒩) := by
  rw [mem_iff_le_graph]
  constructor
  · intro h
    have k := h (𝟙 T) q (by rw [Category.id_comp, Category.assoc, mem_single_iff])
    simpa only [Category.id_comp] using k
  · intro h S e p hp
    simp only [Category.assoc] at hp
    rw [← Category.assoc e q, mem_single_iff] at hp
    rw [hp]
    exact Mem.reindex h e

variable (ρ) in
/-- **The underlying dcpo of `F` is the Scott function space `[N → N⊥]`** (Proposition 30.3 with
`functionIso`): an Ω-isomorphism of carriers commutes with ideal suprema. -/
def dcpoIso : (pres ρ 𝒩).completion ≅ Scott.functionDcpo (numerals ρ 𝒩) (lifted ρ 𝒩) :=
  Ideal.algebraIsoOfIso (graphIso ρ 𝒩 ≪≫ functionIso ρ 𝒩)

theorem dcpoIso_hom_arrow : (dcpoIso ρ 𝒩).hom.f.arrow = graphArrow 𝒩 ≫ toFunction ρ 𝒩 := rfl

theorem dcpoIso_inv_arrow :
    (dcpoIso ρ 𝒩).inv.f.arrow = fromFunction ρ 𝒩 ≫ subgraphs ρ 𝒩 := rfl

variable (ρ) in
/-- **Evaluation `F × N → N⊥`** on underlying dcpos: the evaluation of the Scott exponential,
read through `F ≅ [N → N⊥]`. It is Scott-continuous jointly. -/
def evalDcpo : Ideal.productDcpo (pres ρ 𝒩).completion (numerals ρ 𝒩) ⟶ lifted ρ 𝒩 :=
  Scott.uncurry (dcpoIso ρ 𝒩).hom

/-- **Evaluation is defined by the functional relation `R_I`**: `ev(I, n) = η m ⇔ (n, m) ∈ R_I`. -/
theorem evalDcpo_eq_iff (I : T ⟶ carrier ρ 𝒩) (n m : T ⟶ 𝒩.N) :
    lift I n ≫ (evalDcpo ρ 𝒩).f.arrow = m ≫ (omegaLift ρ 𝒩.N).defined ↔
      Mem ρ (lift n m) (I ≫ graph ρ 𝒩) := by
  have k : lift I n ≫ (evalDcpo ρ 𝒩).f.arrow = lift n (I ≫ graphArrow 𝒩) ≫ applyArrow ρ 𝒩 := by
    refine (Scott.value_uncurry (dcpoIso ρ 𝒩).hom I n).trans ?_
    rw [dcpoIso_hom_arrow, ← Category.assoc, valueAt_toFunction]
  rw [k, applyArrow_eq_iff]
  simp only [lift_fst, lift_snd_assoc, Category.assoc, graphArrow_arrow]

/-- **Currying into `F`**: `λh` is the Scott transpose of `h`, read through `[N → N⊥] ≅ F`. -/
def curryDcpo {B : Ideal.Algebra ρ} (h : Ideal.productDcpo B (numerals ρ 𝒩) ⟶ lifted ρ 𝒩) :
    B ⟶ (pres ρ 𝒩).completion :=
  Scott.curry h ≫ (dcpoIso ρ 𝒩).inv

theorem curryDcpo_arrow {B : Ideal.Algebra ρ}
    (h : Ideal.productDcpo B (numerals ρ 𝒩) ⟶ lifted ρ 𝒩) :
    (curryDcpo 𝒩 h).f.arrow = (Scott.curry h).f.arrow ≫ fromFunction ρ 𝒩 ≫ subgraphs ρ 𝒩 :=
  rfl

/-- `(n, m) ∈ R_{λh(b)} ⇔ h(b, n) = η m`. -/
theorem mem_graph_curryDcpo {B : Ideal.Algebra ρ}
    (h : Ideal.productDcpo B (numerals ρ 𝒩) ⟶ lifted ρ 𝒩) (b : T ⟶ B.A.carrier)
    (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((b ≫ (curryDcpo 𝒩 h).f.arrow) ≫ graph ρ 𝒩) ↔
      lift b n ≫ h.f.arrow = m ≫ (omegaLift ρ 𝒩.N).defined := by
  rw [curryDcpo_arrow]
  simp only [Category.assoc, subgraphs_graph]
  rw [← Category.assoc b, mem_fromFunction, lift_fst, lift_snd, Scott.value_curry]

/-- **`λh(b)` is the ideal of finite graphs compatible with `n ↦ h(b, n)`.** -/
theorem mem_curryDcpo {B : Ideal.Algebra ρ}
    (h : Ideal.productDcpo B (numerals ρ 𝒩) ⟶ lifted ρ 𝒩) (b : T ⟶ B.A.carrier)
    (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    (pres ρ 𝒩).Mem g (b ≫ (curryDcpo 𝒩 h).f.arrow) ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N), Mem ρ p (e ≫ g ≫ FiniteGraph.code ρ 𝒩) →
        lift (e ≫ b) (p ≫ fst _ _) ≫ h.f.arrow = (p ≫ snd _ _) ≫ (omegaLift ρ 𝒩.N).defined := by
  rw [mem_iff_le_graph]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun p =>
    imp_congr_right fun _ => ?_
  have hp : Mem ρ p (e ≫ (b ≫ (curryDcpo 𝒩 h).f.arrow) ≫ graph ρ 𝒩) ↔
      Mem ρ (lift (p ≫ fst _ _) (p ≫ snd _ _))
        (((e ≫ b) ≫ (curryDcpo 𝒩 h).f.arrow) ≫ graph ρ 𝒩) := by
    rw [lift_comp_fst_snd]
    simp only [Category.assoc]
  rw [hp, mem_graph_curryDcpo]

/-! ## Effectivity of evaluation -/

variable (ρ) in
/-- The singleton `{n₀}`, an upper set of the discrete order on `N`. -/
def pointUpper : 𝒩.N ⟶ (Upper.obj (numerals ρ 𝒩).A).carrier :=
  Upper.encode _ (InternalLogic.graph (𝟙 𝒩.N)) fun T j p q hpq hp => by
    rw [← numerals_discrete 𝒩 p q hpq]
    exact hp

theorem mem_pointUpper (n n₀ : T ⟶ 𝒩.N) :
    Upper.Mem (numerals ρ 𝒩).A n (n₀ ≫ pointUpper ρ 𝒩) ↔ n = n₀ := by
  rw [pointUpper, Upper.mem_encode]
  exact factors_graph_id n n₀

/-- `{n₀}` is an observation of `N`: equality of numerals is `Σ`-classified. -/
theorem pointUpper_mem (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    (numeralsObs σ 𝒩 hD).obs.Factors (pointUpper ρ 𝒩) := by
  apply SemidecidableUpper.factors_uppers_of_admissible
  have e : Points.value (numerals ρ 𝒩).A (fst 𝒩.N 𝒩.N) (snd 𝒩.N 𝒩.N ≫ pointUpper ρ 𝒩) =
      InternalLogic.graph (𝟙 𝒩.N) := by
    apply eq_of_holds
    intro T k
    have k' := factors_graph_id (k ≫ fst 𝒩.N 𝒩.N) (k ≫ snd 𝒩.N 𝒩.N)
    rw [lift_comp_fst_snd] at k'
    rw [Points.factors_value, ← Category.assoc, mem_pointUpper, k']
  rw [e]
  exact 𝒩.admissible_eq hD hbot

/-- `{m}⁺(s) ⇔ s = η m`. -/
theorem mem_plus_pointUpper (s : T ⟶ (omegaLift ρ 𝒩.N).obj) (m : T ⟶ 𝒩.N) :
    Upper.Mem (lifted ρ 𝒩).A s ((m ≫ pointUpper ρ 𝒩) ≫ Partial.plus _) ↔
      s = m ≫ (omegaLift ρ 𝒩.N).defined := by
  rw [Partial.mem_plus]
  constructor
  · intro h
    apply eq_of_locally
    refine h.map fun S d ⟨y, hy, hyU⟩ => ?_
    rw [← Category.assoc d m, mem_pointUpper] at hyU
    rw [hy, hyU, Category.assoc]
  · intro h
    exact Locally.here ⟨m, by rw [Category.id_comp, h], by rw [Category.id_comp, mem_pointUpper]⟩

variable (σ) in
/-- The rectangle observations `δ_{{(n₀, m)}} × {n₀}` of `F × N`, indexed by `(n₀, m)`. -/
def evalRect (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (T : C) :
    (𝒩.N ⊗ 𝒩.N) ⊗ T ⟶
      (Upper.obj (ObservedDcpo.prodDcpo (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD)).A).carrier :=
  lift (fst _ _ ≫ single 𝒩 ≫ ((pres ρ 𝒩).obs σ).factorThru (delta ρ 𝒩) (delta_mem_obs 𝒩 hD hbot))
      (fst _ _ ≫ fst _ _ ≫ (numeralsObs σ 𝒩 hD).obs.factorThru (pointUpper ρ 𝒩)
        (pointUpper_mem 𝒩 hD hbot)) ≫
    ObservedDcpo.rectangle (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD)

theorem mem_evalRect (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (a : S ⟶ 𝒩.N ⊗ 𝒩.N) (t : S ⟶ T) (q : S ⟶ carrier ρ 𝒩 ⊗ 𝒩.N) :
    Upper.Mem _ q (lift a t ≫ evalRect σ 𝒩 hD hbot T) ↔
      (pres ρ 𝒩).Mem (a ≫ single 𝒩) (q ≫ fst _ _) ∧ q ≫ snd _ _ = a ≫ fst _ _ := by
  rw [evalRect, ← Category.assoc, ObservedDcpo.mem_rectangle]
  simp only [comp_lift, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    Subobject.factorThru_arrow]
  rw [← Category.assoc a, mem_delta, ← Category.assoc a, mem_pointUpper]

theorem evalRect_mem (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (T : C) :
    (ObservedDcpo.prod (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD)).obs.Factors
      (evalRect σ 𝒩 hD hbot T) :=
  ObservedDcpo.generator_mem ((holds_exists ..).mpr
    (Locally.here ⟨_, (Category.id_comp _).symm, holds_top _⟩))

/-- **The inverse image of a semidecidable observation under evaluation** is the overt union
`U⁺ ∘ ev = ⋃_{(n₀, m) | U(m)} δ_{{(n₀, m)}} × {n₀}` of rectangle observations: the observation
"defined with value `m`" pulls back to `∃n₀ [n = n₀ ∧ δ_{{(n₀, m)}}(I)]`, and a general `U⁺` is
the union over `m` with weight `U(m)`. -/
theorem comap_evalDcpo_plus (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (U : T ⟶ (Upper.obj (numerals ρ 𝒩).A).carrier) :
    (U ≫ Partial.plus _) ≫ Upper.comap (evalDcpo ρ 𝒩).f =
      Upper.union _ (Family.imageOver (evalRect σ 𝒩 hD hbot T)
        (Points.value (numerals ρ 𝒩).A (fst _ _ ≫ snd _ _) (snd _ _ ≫ U))) := by
  apply Upper.ext
  intro S e (p : S ⟶ carrier ρ 𝒩 ⊗ 𝒩.N)
  rw [← Category.assoc e, Upper.mem_comap, ← Category.assoc e U, Partial.mem_plus,
    Upper.mem_union_imageOver]
  have hw : ∀ ⦃S' : C⦄ (a : S' ⟶ 𝒩.N ⊗ 𝒩.N) (t : S' ⟶ T),
      Family.Holds (Points.value (numerals ρ 𝒩).A (fst _ _ ≫ snd _ _) (snd _ _ ≫ U)) a t ↔
        Upper.Mem (numerals ρ 𝒩).A (a ≫ snd _ _) (t ≫ U) := by
    intro S' a t
    rw [Family.Holds, Points.factors_value, lift_fst_assoc, lift_snd_assoc]
  have hp : ∀ ⦃S' : C⦄ (d : S' ⟶ S) (y : S' ⟶ 𝒩.N),
      d ≫ p ≫ (evalDcpo ρ 𝒩).f.arrow = y ≫ (omegaLift ρ 𝒩.N).defined ↔
        Mem ρ (lift (d ≫ p ≫ snd _ _) y) ((d ≫ p ≫ fst _ _) ≫ graph ρ 𝒩) := by
    intro S' d y
    rw [← evalDcpo_eq_iff]
    simp only [← Category.assoc, lift_comp_fst_snd]
  constructor
  · refine fun h => h.map fun S' d ⟨y, hy, hyU⟩ => ⟨lift (d ≫ p ≫ snd _ _) y, ?_, ?_⟩
    · rw [hw, lift_snd, Category.assoc]
      exact hyU
    · rw [mem_evalRect, lift_fst, single_mem_iff]
      exact ⟨by simpa only [Category.assoc] using (hp d y).mp hy, by rw [Category.assoc]⟩
  · refine fun h => h.map fun S' d ⟨a, ha, hm⟩ => ⟨a ≫ snd _ _, ?_, ?_⟩
    · rw [mem_evalRect, single_mem_iff] at hm
      rw [hp]
      have e₁ : lift (d ≫ p ≫ snd _ _) (a ≫ snd _ _) = a := by
        rw [← Category.assoc, hm.2, lift_comp_fst_snd]
      rw [e₁]
      simpa only [Category.assoc] using hm.1
    · rw [hw] at ha
      simpa only [Category.assoc] using ha

variable (σ) in
/-- **Theorem 30.4: evaluation `ev : F × N → N⊥` is effective.** It is Scott-continuous as the
evaluation of the Scott exponential; the generators `U⁺` of `N⊥` pull back to overt unions of
rectangle observations (`comap_evalDcpo_plus`), and the observation closure completes the
proof (Lemma 13.2). -/
def ev (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    ObservedDcpo.prod (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD :=
  ObservedDcpo.homOfGenerators _ (evalDcpo ρ 𝒩) fun T V hV => by
    obtain ⟨U, hU, rfl⟩ := (Partial.factors_plusObs V).mp hV
    obtain ⟨u, rfl⟩ := (SemidecidableUpper.factors_uppers U).mp hU
    have e := comap_evalDcpo_plus 𝒩 hD hbot (u ≫ SemidecidableUpper.toUpper σ _)
    refine e ▸ ObservedDcpo.obs_union_imageOver _ hD (hN.product hN) ?_ (evalRect_mem 𝒩 hD hbot T)
    have k := SemidecidableUpper.admissible_value_toUpper (snd (𝒩.N ⊗ 𝒩.N) T ≫ u)
      (fst _ _ ≫ snd _ _)
    simpa only [Category.assoc] using k

theorem ev_map (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    (ev σ 𝒩 hD hbot hN).map = evalDcpo ρ 𝒩 := rfl

/-! ## Effectivity of currying -/

section Currying

variable {hD : IsDominance ρ σ} {X : ObservedDcpo ρ σ}

variable (σ hD) in
/-- `((n, m), ∗) ↦ {x | h(x, n) = η m}`: the inverse image of the observation `{m}⁺` of `N⊥`
along `h`, with the effective numeral `n` inserted. -/
def valueObs (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) :
    (𝒩.N ⊗ 𝒩.N) ⊗ 𝟙_ C ⟶ (Upper.obj X.dcpo.A).carrier :=
  lift ((((fst _ _ ≫ snd _ _) ≫ pointUpper ρ 𝒩) ≫ Partial.plus _) ≫ Upper.comap h.map.f)
      ((fst _ _ ≫ fst _ _) ≫ ObservedDcpo.insertCode X (numeralsObs σ 𝒩 hD)) ≫
    Upper.comapCode _ _

theorem mem_valueObs (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD)
    (q : S ⟶ (𝒩.N ⊗ 𝒩.N) ⊗ 𝟙_ C) (x : S ⟶ X.dcpo.A.carrier) :
    Upper.Mem X.dcpo.A x (q ≫ valueObs σ 𝒩 hD h) ↔
      lift x (q ≫ fst _ _ ≫ fst _ _) ≫ h.map.f.arrow =
        (q ≫ fst _ _ ≫ snd _ _) ≫ (omegaLift ρ 𝒩.N).defined := by
  have e : q ≫ valueObs σ 𝒩 hD h =
      lift ((((q ≫ fst _ _ ≫ snd _ _) ≫ pointUpper ρ 𝒩) ≫ Partial.plus _) ≫
          Upper.comap h.map.f)
        ((q ≫ fst _ _ ≫ fst _ _) ≫ ObservedDcpo.insertCode X (numeralsObs σ 𝒩 hD)) ≫
      Upper.comapCode _ _ := by
    simp only [valueObs, comp_lift_assoc, Category.assoc]
  rw [e, ObservedDcpo.mem_insertCode, Upper.mem_comap, mem_plus_pointUpper]

/-- The observations `{x | h(x, n) = η m}` of `X`, uniformly in `(n, m)`: `{m}⁺` is an
observation of `N⊥`, `h` is effective, and the numeral `n` is inserted effectively. -/
theorem valueObs_mem (hbot : σ.Factors (Truth.bot ρ))
    (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) :
    X.obs.Factors (valueObs σ 𝒩 hD h) :=
  ObservedDcpo.obs_insert X (numeralsObs σ 𝒩 hD) le_rfl
    (h.preserves _ (Partial.plus_mem_observed (numeralsObs σ 𝒩 hD)
      (holds_precomp (pointUpper_mem 𝒩 hD hbot) _))) _

/-- **Formula (30.4).** `δ_g(λh(x)) ⇔ ⋀_{(n, m) ∈ g} [h(x, n) is defined with value m]`. -/
theorem delta_comap_curry (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) :
    delta ρ 𝒩 ≫ Upper.comap (curryDcpo 𝒩 h.map).f =
      lift (FiniteGraph.code ρ 𝒩) (toUnit _) ≫ ObservedDcpo.finiteMeet ρ (valueObs σ 𝒩 hD h) := by
  apply Upper.ext
  intro S e x
  rw [← Category.assoc, Upper.mem_comap, mem_delta, mem_curryDcpo, comp_lift_assoc,
    ObservedDcpo.mem_finiteMeet]
  refine forall_congr' fun S' => forall_congr' fun d => forall_congr' fun p =>
    imp_congr_right fun _ => ?_
  rw [mem_valueObs, lift_fst_assoc, lift_fst_assoc]

variable (hD) in
/-- **The transposes are effective.** By (30.3) an observation of `F` is the union of the tests
`δ_g` over the overt `Σ`-family `S_U ⊆ G`. Each `δ_g ∘ λh` is the finite meet (30.4) of
observations of `X`, folded uniformly in `g`. -/
theorem obs_comap_curry (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD)
    {U : Γ ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier} (hU : ((pres ρ 𝒩).obs σ).Factors U) :
    X.obs.Factors (U ≫ Upper.comap (curryDcpo 𝒩 h.map).f) := by
  rw [eq_union_delta 𝒩 hU, Upper.union_imageOver_comap, Category.assoc, delta_comap_curry]
  refine ObservedDcpo.obs_union_imageOver X hD (isSemidecidableBasis 𝒩 hD hbot hN).overt
    ((SemidecidableUpper.admissible_changeParam_iff _).mpr (trace_sigma 𝒩 hU)) (holds_precomp ?_ _)
  exact ObservedDcpo.obs_finiteMeet X 𝒩 (valueObs_mem 𝒩 hbot h)
    (by simpa only [Category.id_comp] using code_finite 𝒩 (𝟙 _)) _

variable (σ hD) in
/-- **Currying `λh : X → F`** of an effective `h : X × N → N⊥` (Theorem 30.4). -/
def lam (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) : X ⟶ observed σ 𝒩 hD :=
  ⟨curryDcpo 𝒩 h.map, fun _ _ hU => obs_comap_curry 𝒩 hD hbot hN h hU⟩

theorem lam_map (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) :
    (lam σ 𝒩 hD hbot hN h).map = curryDcpo 𝒩 h.map := rfl

end Currying

/-! ## The natural bijection -/

section Exponential

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable {X : ObservedDcpo ρ σ}

variable (σ) in
/-- `k ↦ ev ∘ (k × id)`. -/
def evalAfter (k : X ⟶ observed σ 𝒩 hD) :
    ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD :=
  ObservedDcpo.prodLift (ObservedDcpo.prodFst X _ ≫ k) (ObservedDcpo.prodSnd X _) ≫
    ev σ 𝒩 hD hbot hN

theorem evalAfter_arrow (k : X ⟶ observed σ 𝒩 hD) :
    (evalAfter σ 𝒩 hD hbot hN k).map.f.arrow =
      lift (fst _ _ ≫ k.map.f.arrow) (snd _ _) ≫ (evalDcpo ρ 𝒩).f.arrow := rfl

variable (σ) in
/-- **Theorem 30.4 (Effective numerical exponential).** For every effective dcpo `X`,
`EDcpoΣ(X, F) ≅ EDcpoΣ(X × N, N⊥)` by `k ↦ ev ∘ (k × id)`, with inverse `h ↦ λh`. Evaluation
and currying are inverse by functionality of the graphs. -/
def homEquiv (X : ObservedDcpo ρ σ) :
    (X ⟶ observed σ 𝒩 hD) ≃ (ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) where
  toFun := evalAfter σ 𝒩 hD hbot hN
  invFun := lam σ 𝒩 hD hbot hN
  left_inv k := by
    apply ObservedDcpo.hom_ext
    apply OmegaFunctor.ext
    apply carrier_ext
    intro T e n m
    rw [lam_map, mem_graph_curryDcpo, evalAfter_arrow, comp_lift_assoc, lift_fst_assoc,
      lift_snd, evalDcpo_eq_iff]
  right_inv h := by
    apply ObservedDcpo.hom_ext
    apply OmegaFunctor.ext
    rw [evalAfter_arrow]
    apply (omegaLift ρ 𝒩.N).hom_ext
    intro T z y
    rw [comp_lift_assoc, evalDcpo_eq_iff, ← Category.assoc z, lam_map, mem_graph_curryDcpo,
      lift_comp_fst_snd]

theorem homEquiv_apply (k : X ⟶ observed σ 𝒩 hD) :
    homEquiv σ 𝒩 hD hbot hN X k = evalAfter σ 𝒩 hD hbot hN k := rfl

theorem homEquiv_symm_apply
    (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) :
    (homEquiv σ 𝒩 hD hbot hN X).symm h = lam σ 𝒩 hD hbot hN h := rfl

/-- **The evaluation triangle** `ev ∘ (λh × id) = h`. -/
theorem eval_triangle (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD) :
    ObservedDcpo.prodLift (ObservedDcpo.prodFst X _ ≫ lam σ 𝒩 hD hbot hN h)
        (ObservedDcpo.prodSnd X _) ≫ ev σ 𝒩 hD hbot hN = h :=
  (homEquiv σ 𝒩 hD hbot hN X).right_inv h

/-- **The transpose is characterized by the evaluation triangle.** -/
theorem eq_lam_iff (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD)
    (k : X ⟶ observed σ 𝒩 hD) :
    k = lam σ 𝒩 hD hbot hN h ↔
      ObservedDcpo.prodLift (ObservedDcpo.prodFst X _ ≫ k) (ObservedDcpo.prodSnd X _) ≫
        ev σ 𝒩 hD hbot hN = h :=
  (Equiv.eq_symm_apply (homEquiv σ 𝒩 hD hbot hN X)).trans Iff.rfl

/-- **Naturality in `X`**: the bijection commutes with substitution `f : X' → X`. -/
theorem homEquiv_naturality {X' : ObservedDcpo ρ σ} (f : X' ⟶ X) (k : X ⟶ observed σ 𝒩 hD) :
    homEquiv σ 𝒩 hD hbot hN X' (f ≫ k) =
      ObservedDcpo.prodLift (ObservedDcpo.prodFst X' _ ≫ f) (ObservedDcpo.prodSnd X' _) ≫
        homEquiv σ 𝒩 hD hbot hN X k := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  change lift (fst _ _ ≫ f.map.f.arrow ≫ k.map.f.arrow) (snd _ _) ≫ (evalDcpo ρ 𝒩).f.arrow =
    lift (fst _ _ ≫ f.map.f.arrow) (snd _ _) ≫ lift (fst _ _ ≫ k.map.f.arrow) (snd _ _) ≫
      (evalDcpo ρ 𝒩).f.arrow
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

end Exponential

end FunctionObject

end EffectiveDomainTheory
