import EffectiveDomainTheory.PartialFunctions.Recursion.TraceHistories

/-!
# Finite evidence for feedback (§34.5, Corollary 34.16)

A **semidecidable observation** of `Y` is a map `u : Y → Σ`, an element of `[Y, Σ] = Σ^Y`
(`Transformer.Obs`), with `Transformer.Observes y u` for `u(y)`.

* A partial map `g : X ⇀ Y` has the semidecidable inverse-image transformer `g* : [Y, Σ] → [X, Σ]`,
  with `(g*u)(x) ⇔ ∃y. g(x) = η(y) ∧ u(y)` (`Transformer.transformer`, `observes_transformer`).
  This is the construction of §33 for partial maps of `E`. **Composition reverses**,
  `(g f)* = f* g*` (`transformer_bind`), `η* = id` (`transformer_unit`), and **classified
  existential images commute** with `g*` (`transformer_overtJoin`).
* The transformer of `c bⁿ a` is `a* (b*)ⁿ c*`, where `(b*)ⁿ` is defined by recursion on `n`
  (`observes_iterate`, `observes_loopMap`).
* **Corollary 34.16**: `(Tr^U(f))* u = d* u ∨ ⋁ₙ a* (b*)ⁿ c* u`, as an equation of predicates on
  `X`, for every family of observations (`truthSet_traceMap`), and as an equation of arrows
  `[Y, Σ] → [X, Σ]`, with the union classified by overtness of `N` (`transformer_traceMap`).
* Thus **a semidecidable observation of feedback is witnessed by a finite successful path and a
  semidecidable observation of its returned value** (`observes_traceMap_iff`).
* For the trace of `KΣ` the same holds on the carriers (`AlgebraTrace.truthSet_traceHom`,
  `AlgebraTrace.observes_traceHom_iff`).

The realizability clause is in `FeedbackWitnesses`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T U W X Y Z Γ Δ : C}

namespace Transformer

open FiniteReturns
open PartialMapClassifier (bind bind_value unit_bind pairWith pairWith_value)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

/-! ## Semidecidable observations -/

section Observations

variable (σ) in
/-- The object `[Y, Σ]` of semidecidable observations of `Y`. -/
abbrev Obs (Y : C) : C := (ihom Y).obj (σ : C)

variable (ρ σ Y) in
/-- `{(y, u) | u(y)}`. -/
def holdsAt : Subobject (Y ⊗ Obs σ Y) := ρ.homEquiv ((ihom.ev Y).app (σ : C) ≫ σ.arrow)

theorem holdsAt_admissible : Admissible ρ σ (holdsAt ρ σ Y) := ⟨_, rfl⟩

variable (ρ) in
/-- `u(y)`. -/
abbrev Observes (y : T ⟶ Y) (u : T ⟶ Obs σ Y) : Prop := (holdsAt ρ σ Y).Factors (lift y u)

variable (ρ) in
/-- The predicate `{(y, γ) | u(γ)(y)}` of a family of observations. -/
def truthSet (u : Γ ⟶ Obs σ Y) : Subobject (Y ⊗ Γ) := pull (Y ◁ u) (holdsAt ρ σ Y)

theorem factors_truthSet (u : Γ ⟶ Obs σ Y) (y : T ⟶ Y) (γ : T ⟶ Γ) :
    (truthSet ρ u).Factors (lift y γ) ↔ Observes ρ y (γ ≫ u) := by
  rw [truthSet, holds_pull, lift_whiskerLeft]

theorem factors_comp (e : S ⟶ T) (y : T ⟶ Y) (u : T ⟶ Obs σ Y) :
    (holdsAt ρ σ Y).Factors (e ≫ lift y u) ↔ Observes ρ (e ≫ y) (e ≫ u) := by
  rw [comp_lift]

theorem truthSet_admissible (u : Γ ⟶ Obs σ Y) : Admissible ρ σ (truthSet ρ u) :=
  admissible_pullback ρ σ _ holdsAt_admissible

theorem truthSet_eq (u : Γ ⟶ Obs σ Y) :
    truthSet ρ u = ρ.homEquiv (MonoidalClosed.uncurry u ≫ σ.arrow) := by
  rw [truthSet, holdsAt, MonoidalClosed.uncurry_eq, Category.assoc]
  exact (classified_comp ρ _ _).symm

/-- Observations are determined by the elements at which they hold. -/
theorem obs_ext {u u' : T ⟶ Obs σ Y}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), Observes ρ y (e ≫ u) ↔ Observes ρ y (e ≫ u')) :
    u = u' := by
  apply MonoidalClosed.uncurry_injective
  apply (cancel_mono σ.arrow).mp
  apply ρ.homEquiv.injective
  rw [← truthSet_eq, ← truthSet_eq]
  refine eq_of_holds fun S x => ?_
  obtain ⟨y, e, rfl⟩ := exists_eq_lift x
  rw [factors_truthSet, factors_truthSet]
  exact h e y

/-- The family of observations of a `Σ`-classified family of predicates. -/
def observation (P : Subobject (Y ⊗ Γ)) (h : Admissible ρ σ P) : Γ ⟶ Obs σ Y :=
  MonoidalClosed.curry ((admissibleEquiv ρ σ _).symm ⟨P, h⟩)

theorem truthSet_observation (P : Subobject (Y ⊗ Γ)) (h : Admissible ρ σ P) :
    truthSet ρ (observation P h) = P := by
  rw [truthSet_eq, observation, MonoidalClosed.uncurry_curry]
  exact congrArg Subtype.val ((admissibleEquiv ρ σ _).apply_symm_apply ⟨P, h⟩)

theorem observes_observation {P : Subobject (Y ⊗ Γ)} (h : Admissible ρ σ P) (y : T ⟶ Y)
    (γ : T ⟶ Γ) : Observes ρ y (γ ≫ observation P h) ↔ P.Factors (lift y γ) := by
  rw [← factors_truthSet, truthSet_observation]

theorem Observes.comp {y : T ⟶ Y} {u : T ⟶ Obs σ Y} (h : Observes ρ y u) (e : S ⟶ T) :
    Observes ρ (e ≫ y) (e ≫ u) := by
  have k := holds_precomp h e
  rwa [comp_lift] at k

end Observations

/-! ## The transformer of a partial map -/

section Definition

/-- `{(x, γ) | ∃y. g(x) = η(y) ∧ P(y, γ)}`. -/
def preimage (g : X ⟶ (L Y).obj) (P : Subobject (Y ⊗ Γ)) : Subobject (X ⊗ Γ) :=
  pull (pairWith L (snd X Γ) (fst X Γ ≫ g)) (Subobject.mk
    ((pull (lift (snd Γ Y) (fst Γ Y)) P).arrow ≫ (L (Γ ⊗ Y)).defined))

omit [MonoidalClosed C] in
theorem factors_preimage (g : X ⟶ (L Y).obj) (P : Subobject (Y ⊗ Γ)) (x : T ⟶ X) (γ : T ⟶ Γ) :
    (preimage g P).Factors (lift x γ) ↔
      ∃ y : T ⟶ Y, x ≫ g = y ≫ (L Y).defined ∧ P.Factors (lift y γ) := by
  have e : lift x γ ≫ pairWith L (snd X Γ) (fst X Γ ≫ g) = pairWith L γ (x ≫ g) := by
    rw [pairWith, pairWith, ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc]
  have hv : ∀ z : T ⟶ Γ ⊗ Y, pairWith L γ (x ≫ g) = z ≫ (L (Γ ⊗ Y)).defined ↔
      γ = z ≫ fst _ _ ∧ x ≫ g = (z ≫ snd _ _) ≫ (L Y).defined := fun z => by
    have h := pairWith_value L γ (x ≫ g) (𝟙 T) z
    rwa [Category.id_comp, Category.id_comp, Category.id_comp] at h
  rw [preimage, holds_pull, e, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k ≫ (pull (lift (snd Γ Y) (fst Γ Y)) P).arrow) ≫ (L (Γ ⊗ Y)).defined =
        pairWith L γ (x ≫ g) := (Category.assoc ..).trans hk
    obtain ⟨h₁, h₂⟩ := (hv _).mp hk'.symm
    have hP := Subobject.factors_comp_arrow (P := pull (lift (snd Γ Y) (fst Γ Y)) P) k
    rw [holds_pull, comp_lift, ← h₁] at hP
    exact ⟨_, h₂, hP⟩
  · rintro ⟨y, hy, hP⟩
    have hP' : (pull (lift (snd Γ Y) (fst Γ Y)) P).Factors (lift γ y) := by
      rw [holds_pull, comp_lift, lift_snd, lift_fst]
      exact hP
    refine ⟨Subobject.factorThru _ _ hP', ?_⟩
    change Subobject.factorThru _ _ hP' ≫ (pull (lift (snd Γ Y) (fst Γ Y)) P).arrow ≫
      (L (Γ ⊗ Y)).defined = _
    rw [← Category.assoc, Subobject.factorThru_arrow]
    exact ((hv _).mpr ⟨(lift_fst ..).symm, by rw [lift_snd]; exact hy⟩).symm

variable (hD : IsDominance ρ σ)

include hD in
omit [MonoidalClosed C] in
theorem preimage_admissible (g : X ⟶ (L Y).obj) {P : Subobject (Y ⊗ Γ)}
    (hP : Admissible ρ σ P) : Admissible ρ σ (preimage g P) :=
  admissible_pullback ρ σ _ (hD.comp _ _
    (by simpa only [Subobject.mk_arrow] using admissible_pullback ρ σ _ hP) (L _).admissible)

/-- **The semidecidable inverse-image transformer** `g* : [Y, Σ] → [X, Σ]` of a partial map
`g : X ⇀ Y`. -/
def transformer (g : X ⟶ (L Y).obj) : Obs σ Y ⟶ Obs σ X :=
  observation (preimage g (holdsAt ρ σ Y)) (preimage_admissible hD g holdsAt_admissible)

/-- `(g*u)(x) ⇔ ∃y. g(x) = η(y) ∧ u(y)`. -/
theorem observes_transformer (g : X ⟶ (L Y).obj) (x : T ⟶ X) (u : T ⟶ Obs σ Y) :
    Observes ρ x (u ≫ transformer hD g) ↔
      ∃ y : T ⟶ Y, x ≫ g = y ≫ (L Y).defined ∧ Observes ρ y u := by
  rw [transformer, observes_observation, factors_preimage]

/-- **Composition reverses**: `(g f)* = f* g*`. -/
theorem transformer_bind (f : X ⟶ (L Y).obj) (g : Y ⟶ (L Z).obj) :
    transformer hD (f ≫ bind hD L g) = transformer hD g ≫ transformer hD f := by
  refine obs_ext (ρ := ρ) fun S u x => ?_
  rw [observes_transformer, ← Category.assoc u, observes_transformer, ← Category.assoc]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨y, hy, hz⟩ := (bind_value hD L _ _ _).mp hz
    exact ⟨y, hy, (observes_transformer hD g y u).mpr ⟨z, hz, h⟩⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, hz, h⟩ := (observes_transformer hD g y u).mp h
    exact ⟨z, (bind_value hD L _ _ _).mpr ⟨y, hy, hz⟩, h⟩

/-- `η* = id`. -/
theorem transformer_unit : transformer hD (L Y).defined = 𝟙 _ := by
  refine obs_ext (ρ := ρ) fun S u x => ?_
  rw [observes_transformer, Category.comp_id]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [(cancel_mono _).mp hy]
  · exact fun h => ⟨x, rfl, h⟩

end Definition

/-! ## Overt joins of observations -/

section Joins

variable {I : C} (hI : Overt ρ σ I)

/-- `{(i, (y, γ)) | v(i, γ)(y)}`. -/
def familyTruth (ρ : SubobjectRepresentableBy Ω) (v : I ⊗ Γ ⟶ Obs σ Y) :
    Subobject (I ⊗ (Y ⊗ Γ)) :=
  pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))) (truthSet ρ v)

theorem factors_familyTruth (v : I ⊗ Γ ⟶ Obs σ Y) (i : T ⟶ I) (y : T ⟶ Y) (γ : T ⟶ Γ) :
    (familyTruth ρ v).Factors (lift i (lift y γ)) ↔ Observes ρ y (lift i γ ≫ v) := by
  rw [familyTruth, holds_pull, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc,
    lift_fst, lift_snd, factors_truthSet]

theorem familyTruth_admissible (v : I ⊗ Γ ⟶ Obs σ Y) : Admissible ρ σ (familyTruth ρ v) :=
  admissible_pullback ρ σ _ (truthSet_admissible v)

/-- **The join `⋁ᵢ v(i, −)`**, classified by overtness of `I`. -/
def overtJoin (v : I ⊗ Γ ⟶ Obs σ Y) : Γ ⟶ Obs σ Y :=
  observation (existsOn I (familyTruth ρ v)) (hI _ _ (familyTruth_admissible v))

theorem truthSet_overtJoin (v : I ⊗ Γ ⟶ Obs σ Y) :
    truthSet ρ (overtJoin hI v) = existsOn I (familyTruth ρ v) := truthSet_observation _ _

theorem observes_overtJoin (v : I ⊗ Γ ⟶ Obs σ Y) (y : T ⟶ Y) (γ : T ⟶ Γ) :
    Observes ρ y (γ ≫ overtJoin hI v) ↔
      Locally T (fun S e => ∃ i : S ⟶ I, Observes ρ (e ≫ y) (lift i (e ≫ γ) ≫ v)) := by
  rw [overtJoin, observes_observation, holds_existsOn]
  refine ⟨fun h => h.map fun S e ⟨i, hi⟩ => ⟨i, ?_⟩, fun h => h.map fun S e ⟨i, hi⟩ => ⟨i, ?_⟩⟩
  · rwa [comp_lift, factors_familyTruth] at hi
  · rwa [comp_lift, factors_familyTruth]

/-- **Classified existential images commute** with the transformers: `g*(⋁ᵢ vᵢ) = ⋁ᵢ g* vᵢ`. -/
theorem transformer_overtJoin (hD : IsDominance ρ σ) (g : X ⟶ (L Y).obj)
    (v : I ⊗ Γ ⟶ Obs σ Y) :
    overtJoin hI v ≫ transformer hD g = overtJoin hI (v ≫ transformer hD g) := by
  refine obs_ext (ρ := ρ) fun S γ x => ?_
  rw [← Category.assoc, observes_transformer, observes_overtJoin]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ((observes_overtJoin hI v y γ).mp h).map fun S e ⟨i, hi⟩ => ⟨i, ?_⟩
    rw [← Category.assoc, observes_transformer]
    exact ⟨e ≫ y, by rw [Category.assoc, hy, Category.assoc], hi⟩
  · rintro ⟨S', e, he, i, hi⟩
    have := he
    rw [← Category.assoc, observes_transformer] at hi
    obtain ⟨y, hy, hi⟩ := hi
    refine (observes_transformer hD g x _).mp ?_
    refine holds_of_cover e ?_
    rw [factors_comp, ← Category.assoc e, observes_transformer]
    refine ⟨y, hy, ?_⟩
    rw [← Category.assoc, observes_overtJoin]
    exact Locally.here ⟨i, by rwa [Category.id_comp, Category.id_comp]⟩

end Joins

/-! ## The transformers of the loops -/

section Loops

variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ)

variable (𝒩) in
/-- `(n, u) ↦ (b*)ⁿ (c* u)`, by recursion on `n`. -/
def iterate (b : U ⟶ (L U).obj) (c : U ⟶ (L Y).obj) : 𝒩.N ⊗ Obs σ Y ⟶ Obs σ U :=
  𝒩.iter (transformer hD c) (transformer hD b)

theorem iterate_zero (b : U ⟶ (L U).obj) (c : U ⟶ (L Y).obj) (u : T ⟶ Obs σ Y) :
    lift (𝒩.zeroAt T) u ≫ iterate 𝒩 hD b c = u ≫ transformer hD c := 𝒩.iter_zero _ _ u

theorem iterate_succ (b : U ⟶ (L U).obj) (c : U ⟶ (L Y).obj) (n : T ⟶ 𝒩.N) (u : T ⟶ Obs σ Y) :
    lift (n ≫ 𝒩.succ) u ≫ iterate 𝒩 hD b c =
      (lift n u ≫ iterate 𝒩 hD b c) ≫ transformer hD b := by
  rw [iterate, 𝒩.iter_succ, Category.assoc]

/-- **`(b*)ⁿ c* = (c bⁿ)*`.** -/
theorem observes_iterate (b : U ⟶ (L U).obj) (c : U ⟶ (L Y).obj) (n : T ⟶ 𝒩.N)
    (u : T ⟶ Obs σ Y) (w : T ⟶ U) : Observes ρ w (lift n u ≫ iterate 𝒩 hD b c) ↔
      ∃ y : T ⟶ Y, (lift n w ≫ power 𝒩 hD b) ≫ bind hD L c = y ≫ (L Y).defined ∧
        Observes ρ y u := by
  let P : Subobject (U ⊗ (𝒩.N ⊗ Obs σ Y)) :=
    pull (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _))
      (preimage (power 𝒩 hD b ≫ bind hD L c) (holdsAt ρ σ Y))
  have hP : Admissible ρ σ P :=
    admissible_pullback ρ σ _ (preimage_admissible hD _ holdsAt_admissible)
  have key : ∀ {T : C} (n : T ⟶ 𝒩.N) (u : T ⟶ Obs σ Y) (w : T ⟶ U),
      Observes ρ w (lift n u ≫ observation P hP) ↔ ∃ y : T ⟶ Y,
        (lift n w ≫ power 𝒩 hD b) ≫ bind hD L c = y ≫ (L Y).defined ∧ Observes ρ y u := by
    intro T n u w
    rw [observes_observation, holds_pull, comp_lift, comp_lift, lift_fst, lift_snd_assoc,
      lift_snd_assoc, lift_fst, lift_snd, factors_preimage, Category.assoc]
  have e : observation P hP = iterate 𝒩 hD b c := by
    refine 𝒩.iter_unique _ _ _ (fun T u => ?_) (fun T n u => ?_)
    · refine obs_ext (ρ := ρ) fun S e w => ?_
      rw [← Category.assoc, comp_lift, 𝒩.comp_zeroAt, key, ← Category.assoc,
        observes_transformer, power_zero, Category.assoc, unit_bind]
    · refine obs_ext (ρ := ρ) fun S e w => ?_
      rw [← Category.assoc, comp_lift, ← Category.assoc, key, ← Category.assoc, ← Category.assoc,
        comp_lift, observes_transformer]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨w', hw', hy⟩ := (bind_value hD L _ _ _).mp hy
        obtain ⟨v, hv, hw'⟩ := (power_succ_value' hD b _ _ _).mp hw'
        exact ⟨v, hv, (key _ _ _).mpr ⟨y, (bind_value hD L _ _ _).mpr ⟨w', hw', hy⟩, h⟩⟩
      · rintro ⟨v, hv, h⟩
        obtain ⟨y, hy, h⟩ := (key _ _ _).mp h
        obtain ⟨w', hw', hy⟩ := (bind_value hD L _ _ _).mp hy
        exact ⟨y, (bind_value hD L _ _ _).mpr
          ⟨w', (power_succ_value' hD b _ _ _).mpr ⟨v, hv, hw'⟩, hy⟩, h⟩
  rw [← e]
  exact key n u w

end Loops

/-! ## Corollary 34.16 -/

section Feedback

variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

variable (𝒩) in
/-- `(n, u) ↦ a* (b*)ⁿ c* u`, for the branches `a`, `b`, `c` of `f`. -/
def loops : 𝒩.N ⊗ Obs σ Y ⟶ Obs σ X :=
  iterate 𝒩 hD (branchB hD hb f) (branchC hD hb f) ≫ transformer hD (branchA hD hb f)

/-- **`a* (b*)ⁿ c*` is the transformer of `c bⁿ a`.** -/
theorem observes_loopMap (n : T ⟶ 𝒩.N) (u : T ⟶ Obs σ Y) (x : T ⟶ X) :
    Observes ρ x (lift n u ≫ loops 𝒩 hD hb f) ↔
      ∃ y : T ⟶ Y, lift n x ≫ loopMap 𝒩 hD hb f = y ≫ (L Y).defined ∧ Observes ρ y u := by
  rw [loops, ← Category.assoc, observes_transformer]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨y, hy, h⟩ := (observes_iterate hD _ _ n u w).mp h
    exact ⟨y, (loopMap_value hD hb f n x y).mpr
      ⟨w, hw, (returnsIn_iff_power hD hb _ n w y).mpr hy⟩, h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨w, hw, hr⟩ := (loopMap_value hD hb f n x y).mp hy
    exact ⟨w, hw, (observes_iterate hD _ _ n u w).mpr
      ⟨y, (returnsIn_iff_power hD hb _ n w y).mp hr, h⟩⟩

/-- **Corollary 34.16**: `(Tr^U(f))* u = d* u ∨ ⋁ₙ a* (b*)ⁿ c* u`, for every family `u` of
semidecidable observations of `Y`. -/
theorem truthSet_traceMap (u : Γ ⟶ Obs σ Y) :
    truthSet ρ (u ≫ transformer hD (traceMap hD hb hN f)) =
      Truth.disj ρ (truthSet ρ (u ≫ transformer hD (branchD hD hb f)))
        (existsOn 𝒩.N (familyTruth ρ (𝒩.N ◁ u ≫ loops 𝒩 hD hb f))) := by
  refine eq_of_holds fun T z => ?_
  obtain ⟨x, γ, rfl⟩ := exists_eq_lift z
  rw [factors_truthSet, ← Category.assoc, observes_transformer]
  constructor
  · rintro ⟨y, hy, h⟩
    refine traceMap_cases hD hb hN f hy (fun S e hd => ?_) (fun S e n hl => ?_)
    · refine Truth.disj_inl _ ?_
      rw [comp_lift, factors_truthSet, ← Category.assoc, observes_transformer]
      exact ⟨_, hd, by simpa only [Category.assoc] using h.comp e⟩
    · refine Truth.disj_inr _ ?_
      rw [holds_existsOn]
      refine Locally.here ⟨n, ?_⟩
      rw [Category.id_comp, comp_lift, factors_familyTruth, ← Category.assoc (lift _ _),
        lift_whiskerLeft, observes_loopMap]
      exact ⟨_, hl, by simpa only [Category.assoc] using h.comp e⟩
  · intro h
    refine (observes_transformer hD _ x _).mp (?_ : (holdsAt ρ σ X).Factors (lift x _))
    refine FiniteSums.disj_cases h (fun S e h => ?_) (fun S e h => ?_)
    · rw [comp_lift, factors_truthSet, ← Category.assoc, observes_transformer] at h
      obtain ⟨y, hy, h⟩ := h
      rw [factors_comp, ← Category.assoc e, observes_transformer]
      exact ⟨y, traceMap_of_direct hD hb hN f hy, by rwa [← Category.assoc]⟩
    · obtain ⟨S', e', he', n, hn⟩ := (holds_existsOn _ _).mp h
      have := he'
      rw [comp_lift, comp_lift, factors_familyTruth, ← Category.assoc (lift _ _),
        lift_whiskerLeft, observes_loopMap] at hn
      obtain ⟨y, hy, hn⟩ := hn
      refine holds_of_cover e' ?_
      rw [← Category.assoc e' e, factors_comp, ← Category.assoc (e' ≫ e), observes_transformer]
      exact ⟨y, traceMap_of_loop hD hb hN f (by simpa only [Category.assoc] using hy),
        by simpa only [Category.assoc] using hn⟩

variable (𝒩) in
/-- The terms of the union, in one family over `N`: `d* u` at `0` and `a* (b*)ⁿ c* u` at
`n + 1`. -/
def terms : 𝒩.N ⊗ Obs σ Y ⟶ Obs σ X :=
  𝒩.natCases (transformer hD (branchD hD hb f)) (loops 𝒩 hD hb f)

theorem terms_zero (u : T ⟶ Obs σ Y) : lift (𝒩.zeroAt T) u ≫ terms 𝒩 hD hb f =
    u ≫ transformer hD (branchD hD hb f) := 𝒩.natCases_zero _ _ u

theorem terms_succ (n : T ⟶ 𝒩.N) (u : T ⟶ Obs σ Y) :
    lift (n ≫ 𝒩.succ) u ≫ terms 𝒩 hD hb f = lift n u ≫ loops 𝒩 hD hb f :=
  𝒩.natCases_succ _ _ n u

/-- **Corollary 34.16, as an equation of transformers** `[Y, Σ] → [X, Σ]`. Overtness of `N`
classifies the union. -/
theorem transformer_traceMap : transformer hD (traceMap hD hb hN f) =
    overtJoin hN (terms 𝒩 hD hb f) := by
  refine obs_ext (ρ := ρ) fun S u x => ?_
  rw [observes_transformer]
  constructor
  · rintro ⟨y, hy, h⟩
    refine (traceMap_cases hD hb hN f hy (R := holdsAt ρ σ X) (fun S e hd => ?_)
      (fun S e n hl => ?_) : (holdsAt ρ σ X).Factors (lift x _))
    · rw [factors_comp, ← Category.assoc e, observes_overtJoin]
      refine Locally.here ⟨𝒩.zeroAt S, ?_⟩
      rw [Category.id_comp, Category.id_comp, terms_zero, observes_transformer]
      exact ⟨_, hd, h.comp e⟩
    · rw [factors_comp, ← Category.assoc e, observes_overtJoin]
      refine Locally.here ⟨n ≫ 𝒩.succ, ?_⟩
      rw [Category.id_comp, Category.id_comp, terms_succ, observes_loopMap]
      exact ⟨_, hl, h.comp e⟩
  · intro h
    obtain ⟨S', e, he, n, hn⟩ := (observes_overtJoin hN _ x u).mp h
    have := he
    refine (observes_transformer hD _ x u).mp (holds_of_cover e ?_)
    refine (NumeralObject.isDisjointUnion ρ 𝒩).cases n (fun S d t ht => ?_) (fun S d m hm => ?_)
    · have k := hn.comp d
      rw [← Category.assoc d (lift _ _), comp_lift, ht, toUnit_unique t (toUnit S)] at k
      change Observes ρ _ (lift (𝒩.zeroAt S) _ ≫ _) at k
      rw [terms_zero, observes_transformer] at k
      obtain ⟨y, hy, k⟩ := k
      rw [← Category.assoc d e, factors_comp, ← Category.assoc (d ≫ e), observes_transformer]
      exact ⟨y, traceMap_of_direct hD hb hN f (by simpa only [Category.assoc] using hy),
        by simpa only [Category.assoc] using k⟩
    · have k := hn.comp d
      rw [← Category.assoc d (lift _ _), comp_lift, hm, terms_succ, observes_loopMap] at k
      obtain ⟨y, hy, k⟩ := k
      rw [← Category.assoc d e, factors_comp, ← Category.assoc (d ≫ e), observes_transformer]
      exact ⟨y, traceMap_of_loop hD hb hN f (by simpa only [Category.assoc] using hy),
        by simpa only [Category.assoc] using k⟩

/-- **A semidecidable observation of feedback is witnessed by a finite successful path and a
semidecidable observation of its returned value.** -/
theorem observes_traceMap_iff (x : T ⟶ X) (u : T ⟶ Obs σ Y) :
    Observes ρ x (u ≫ transformer hD (traceMap hD hb hN f)) ↔
      ∃ (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y),
        TraceHistory.Valid f (x ≫ coprod.inl) l y ∧ Observes ρ y u := by
  rw [observes_transformer]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨l, hl⟩ := (TraceHistory.traceMap_iff hD hb hN f x y).mp hy
    exact ⟨l, y, hl, h⟩
  · rintro ⟨l, y, hl, h⟩
    exact ⟨y, (TraceHistory.traceMap_iff hD hb hN f x y).mpr ⟨l, hl⟩, h⟩

end Feedback

end Transformer

/-! ## The trace of `KΣ` -/

namespace AlgebraTrace

open Admitted IdealSubmonad FiniteReturns Transformer
open Partial (algebraMonad)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable {X Y U : (submonad ρ σ).Algebra}
variable (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U))

/-- **Corollary 34.16 for the trace of `KΣ`**, on the carriers. -/
theorem truthSet_traceHom (u : Γ ⟶ Obs σ Y.A.carrier) :
    truthSet ρ (u ≫ transformer hD (traceHom hD hb hN f).f.arrow) =
      Truth.disj ρ (truthSet ρ (u ≫ transformer hD (branchD hD hb (carrierMap hD hb f))))
        (existsOn 𝒩.N (familyTruth ρ (𝒩.N ◁ u ≫ loops 𝒩 hD hb (carrierMap hD hb f)))) := by
  rw [traceHom_arrow]
  exact truthSet_traceMap hD hb hN (carrierMap hD hb f) u

/-- A semidecidable observation of feedback in `KΣ` is witnessed by a finite successful path and a
semidecidable observation of its returned value. -/
theorem observes_traceHom_iff (x : T ⟶ X.A.carrier) (u : T ⟶ Obs σ Y.A.carrier) :
    Observes ρ x (u ≫ transformer hD (traceHom hD hb hN f).f.arrow) ↔
      ∃ (l : T ⟶ ListObject.obj ρ 𝒩 U.A.carrier) (y : T ⟶ Y.A.carrier),
        TraceHistory.Valid (carrierMap hD hb f) (x ≫ coprod.inl) l y ∧ Observes ρ y u := by
  rw [traceHom_arrow]
  exact observes_traceMap_iff hD hb hN (carrierMap hD hb f) x u

end AlgebraTrace

end EffectiveDomainTheory
