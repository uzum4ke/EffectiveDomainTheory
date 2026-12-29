import EffectiveDomainTheory.Foundations.FiniteSubsets

/-!
# Bounded quantifiers over finite subsets (§30)

For a predicate `φ(x, γ)` and a code `A`, write `∀x ∈ A. φ(x, γ)` (`FinitePower.forallMem`).
On finite subsets this is a finite conjunction: it holds of `∅` and

  `∀x ∈ A ∪ {y}. φ  ⇔  (∀x ∈ A. φ) ∧ φ(y)`  (`FinitePower.forallMem_adjoin_iff`).

So it preserves every class of truth values containing `⊤` and closed under `∧`
(`FinitePower.forallMem_valued`). In particular a finite conjunction of `Σ`-valued predicates is
`Σ`-valued (`FinitePower.forallMem_sigma`), the finite folding of conjunction in the proof of
Theorem 30.4, and a finite conjunction of decidable predicates is decidable.

When `X` has decidable equality, membership in a finite subset is decidable
(`FinitePower.decidable_mem`). Hence the inclusion order of the finite subsets
(`FinitePower.obj`) is decidable, and `Σ`-classified when `⊥ ∈ Σ`
(`FinitePower.admissible_matrix`).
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
variable {Γ S T X : C}

namespace Truth

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem name_pull (x : T ⟶ Γ) (P : Subobject Γ) : name ρ (pull x P) = x ≫ name ρ P := by
  apply ρ.homEquiv.injective
  rw [classified_comp]
  simp only [name, Equiv.apply_symm_apply]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem homEquiv_name (P : Subobject Γ) : ρ.homEquiv (name ρ P) = P := Equiv.apply_symm_apply _ _

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem name_homEquiv (t : Γ ⟶ Ω) : name ρ (ρ.homEquiv t) = t := Equiv.symm_apply_apply _ _

theorem name_inf (P Q : Subobject Γ) :
    name ρ (P ⊓ Q) = lift (name ρ P) (name ρ Q) ≫ tensor ρ :=
  Truth.ext fun T e => by
    rw [holds_name, holds_inf, ← Category.assoc, comp_lift, holds_tensor, holds_name, holds_name]

theorem decidable_iff_isDecidable (t : Γ ⟶ Ω) :
    (decidable ρ).Factors t ↔ IsDecidable ρ (ρ.homEquiv t) := by
  rw [IsDecidable, name_homEquiv]

theorem decidable_tensor {a b : T ⟶ Ω} (ha : (decidable ρ).Factors a)
    (hb : (decidable ρ).Factors b) : (decidable ρ).Factors (lift a b ≫ tensor ρ) := by
  have h := ((decidable_iff_isDecidable a).mp ha).inf ((decidable_iff_isDecidable b).mp hb)
  rw [IsDecidable, name_inf, name_homEquiv, name_homEquiv] at h
  exact h

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem sigma_iff_admissible (t : Γ ⟶ Ω) : σ.Factors t ↔ Admissible ρ σ (ρ.homEquiv t) := by
  constructor
  · intro h
    exact ⟨σ.factorThru t h, by rw [Subobject.factorThru_arrow]⟩
  · rintro ⟨f, hf⟩
    have k : f ≫ σ.arrow = t := ρ.homEquiv.injective hf
    rw [← k]
    exact Subobject.factors_comp_arrow f

theorem sigma_tensor (hD : IsDominance ρ σ) {a b : T ⟶ Ω} (ha : σ.Factors a)
    (hb : σ.Factors b) : σ.Factors (lift a b ≫ tensor ρ) := by
  have e : lift a b ≫ tensor ρ = name ρ (ρ.homEquiv a ⊓ ρ.homEquiv b) := by
    rw [name_inf, name_homEquiv, name_homEquiv]
  rw [e, sigma_iff_admissible, homEquiv_name]
  exact admissible_inf hD ((sigma_iff_admissible a).mp ha) ((sigma_iff_admissible b).mp hb)

end Truth

namespace FinitePower

/-! ## Bounded universal quantification -/

variable (ρ) in
/-- `∀x ∈ A. φ(x, γ)`, in the variables `(A, γ)`. -/
def forallMem (φ : Subobject (X ⊗ Γ)) : Subobject (Power (Ω := Ω) X ⊗ Γ) :=
  forallOn ρ X (implies ρ (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Family.universal ρ X))
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) φ))

theorem holds_forallMem (φ : Subobject (X ⊗ Γ)) (A : T ⟶ Power (Ω := Ω) X) (γ : T ⟶ Γ) :
    (forallMem ρ φ).Factors (lift A γ) ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), Mem ρ x (e ≫ A) → φ.Factors (lift x (e ≫ γ)) := by
  simp only [forallMem, holds_forallOn, holds_implies, holds_pull, comp_lift, lift_fst, lift_snd,
    lift_snd_assoc]
  constructor
  · intro h S e x hx
    simpa only [Category.id_comp] using h e x (𝟙 S) (by simpa only [Category.id_comp] using hx)
  · intro h S e x S' d hd
    exact h (d ≫ e) (d ≫ x) (by simpa only [Category.assoc] using hd)
      |> fun k => by simpa only [Category.assoc] using k

theorem forallMem_empty (φ : Subobject (X ⊗ Γ)) (γ : T ⟶ Γ) :
    (forallMem ρ φ).Factors (lift (toUnit T ≫ empty ρ X) γ) :=
  (holds_forallMem φ _ γ).mpr fun S e x hx => by
    rw [← Category.assoc, mem_empty] at hx
    exact hx.factors φ _

theorem forallMem_adjoin_iff (φ : Subobject (X ⊗ Γ)) (A : T ⟶ Power (Ω := Ω) X) (y : T ⟶ X)
    (γ : T ⟶ Γ) :
    (forallMem ρ φ).Factors (lift (lift A y ≫ adjoin ρ X) γ) ↔
      (forallMem ρ φ).Factors (lift A γ) ∧ φ.Factors (lift y γ) := by
  rw [holds_forallMem, holds_forallMem]
  constructor
  · intro h
    refine ⟨fun S e x hx => h e x ?_, ?_⟩
    · rw [comp_adjoin]
      exact mem_adjoin_of_mem _ hx
    · simpa only [Category.id_comp] using h (𝟙 T) y (by
        rw [Category.id_comp]; exact mem_adjoin_self A y)
  · rintro ⟨hA, hy⟩ S e x hx
    rw [comp_adjoin] at hx
    have k := mem_adjoin_cases hx (pull (lift x (e ≫ γ)) φ)
      (fun S' d hd => by
        rw [holds_pull, comp_lift]
        simpa only [Category.assoc] using hA (d ≫ e) (d ≫ x) (by
          simpa only [Category.assoc] using hd))
      (fun S' d hd => by
        rw [holds_pull, comp_lift, hd]
        simpa only [comp_lift, Category.assoc] using holds_precomp hy (d ≫ e))
    rw [holds_pull, Category.id_comp] at k
    exact k

theorem name_forallMem_adjoin (φ : Subobject (X ⊗ Γ)) (A : T ⟶ Power (Ω := Ω) X) (y : T ⟶ X)
    (γ : T ⟶ Γ) :
    lift (lift A y ≫ adjoin ρ X) γ ≫ Truth.name ρ (forallMem ρ φ) =
      lift (lift A γ ≫ Truth.name ρ (forallMem ρ φ)) (lift y γ ≫ Truth.name ρ φ) ≫
        Truth.tensor ρ := by
  apply Truth.ext (ρ := ρ)
  intro S e
  have l : Truth.Holds ρ (e ≫ lift (lift A y ≫ adjoin ρ X) γ ≫ Truth.name ρ (forallMem ρ φ)) ↔
      (forallMem ρ φ).Factors (lift (lift (e ≫ A) (e ≫ y) ≫ adjoin ρ X) (e ≫ γ)) := by
    rw [← Category.assoc, Truth.holds_name, comp_lift, comp_adjoin]
  have r : Truth.Holds ρ (e ≫ lift (lift A γ ≫ Truth.name ρ (forallMem ρ φ))
      (lift y γ ≫ Truth.name ρ φ) ≫ Truth.tensor ρ) ↔
      (forallMem ρ φ).Factors (lift (e ≫ A) (e ≫ γ)) ∧ φ.Factors (lift (e ≫ y) (e ≫ γ)) := by
    rw [← Category.assoc, comp_lift, Truth.holds_tensor, ← Category.assoc, Truth.holds_name,
      ← Category.assoc, Truth.holds_name, comp_lift, comp_lift]
  rw [l, r, forallMem_adjoin_iff]

variable (𝒩 : NumeralObject C)

/-- A finite conjunction preserves any class of truth values that contains `⊤` and is closed
under `∧`. -/
theorem forallMem_valued (V : Subobject Ω) (hTop : V.Factors (Truth.top ρ))
    (hAnd : ∀ ⦃T : C⦄ (a b : T ⟶ Ω), V.Factors a → V.Factors b →
      V.Factors (lift a b ≫ Truth.tensor ρ))
    {φ : Subobject (X ⊗ Γ)}
    (hφ : ∀ ⦃T : C⦄ (x : T ⟶ X) (γ : T ⟶ Γ), V.Factors (lift x γ ≫ Truth.name ρ φ))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (γ : T ⟶ Γ) :
    V.Factors (lift A γ ≫ Truth.name ρ (forallMem ρ φ)) := by
  have k := induction 𝒩 (pull (Truth.name ρ (forallMem ρ φ)) V)
    (fun T γ => by
      rw [holds_pull, Truth.eq_top_of_holds
        (a := lift (toUnit T ≫ empty ρ X) γ ≫ Truth.name ρ (forallMem ρ φ)) (by
          rw [Truth.holds_name]; exact forallMem_empty φ γ)]
      exact holds_precomp hTop _)
    (fun T A y γ _ hR => by
      rw [holds_pull] at hR ⊢
      rw [name_forallMem_adjoin]
      exact hAnd _ _ hR (hφ y γ))
    hA γ
  rwa [holds_pull] at k

/-- A finite conjunction of `Σ`-valued predicates is `Σ`-valued. -/
theorem forallMem_sigma (hD : IsDominance ρ σ) {φ : Subobject (X ⊗ Γ)}
    (hφ : ∀ ⦃T : C⦄ (x : T ⟶ X) (γ : T ⟶ Γ), σ.Factors (lift x γ ≫ Truth.name ρ φ))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (γ : T ⟶ Γ) :
    σ.Factors (lift A γ ≫ Truth.name ρ (forallMem ρ φ)) :=
  forallMem_valued 𝒩 σ (Two.sigma_factors_top hD) (fun _ _ _ => Truth.sigma_tensor hD) hφ hA γ

/-- A finite conjunction of decidable predicates is decidable. -/
theorem forallMem_decidable {φ : Subobject (X ⊗ Γ)}
    (hφ : ∀ ⦃T : C⦄ (x : T ⟶ X) (γ : T ⟶ Γ),
      (Truth.decidable ρ).Factors (lift x γ ≫ Truth.name ρ φ))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (γ : T ⟶ Γ) :
    (Truth.decidable ρ).Factors (lift A γ ≫ Truth.name ρ (forallMem ρ φ)) :=
  forallMem_valued 𝒩 (Truth.decidable ρ) Truth.decidable_top
    (fun _ _ _ => Truth.decidable_tensor) hφ hA γ

/-! ## Decidable membership -/

/-- With decidable equality on `X`, membership in a finite subset is decidable. -/
theorem decidable_mem
    (hX : ∀ ⦃T : C⦄ (a b : T ⟶ X),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 X))))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (x : T ⟶ X) :
    (Truth.decidable ρ).Factors (lift x A ≫ Truth.name ρ (Family.universal ρ X)) := by
  let R : Subobject (Power (Ω := Ω) X ⊗ X) :=
    pull (lift (snd _ _) (fst _ _) ≫ Truth.name ρ (Family.universal ρ X)) (Truth.decidable ρ)
  have hR : ∀ {T : C} (A : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X), R.Factors (lift A x) ↔
      Truth.IsDecidable ρ (pull (lift x A) (Family.universal ρ X)) := by
    intro T A x
    rw [holds_pull, ← Category.assoc, comp_lift, lift_snd, lift_fst, Truth.IsDecidable,
      Truth.name_pull]
  have k := induction 𝒩 R
    (fun T x => (hR _ x).mpr (by
      rw [Truth.IsDecidable, Truth.name_pull, Truth.eq_bot_of_not
        (a := lift x (toUnit T ≫ empty ρ X) ≫ Truth.name ρ (Family.universal ρ X))
        (fun S e he => by
        rw [← Category.assoc, Truth.holds_name, comp_lift, ← Category.assoc] at he
        exact (mem_empty _ _).mp he)]
      exact holds_precomp Truth.decidable_bot _))
    (fun T A y x _ hA' => (hR _ x).mpr (by
      rw [pull_mem_adjoin]
      refine Truth.IsDecidable.disj ((hR A x).mp hA') ?_
      rw [Truth.IsDecidable, Truth.name_pull]
      exact hX x y))
    hA x
  exact (hR A x).mp k |> fun h => by rwa [Truth.IsDecidable, Truth.name_pull] at h

/-! ## The inclusion order on finite subsets -/

variable (ρ X) in
/-- The finite subsets of `X`, ordered by inclusion. -/
abbrev obj : OmegaCat ρ := Family.inclusionCategory ρ (Family.restrict ρ (finite ρ X 𝒩))

theorem holds_restrict (x : T ⟶ X) (a : T ⟶ (finite ρ X 𝒩 : C)) :
    Family.Holds (Family.restrict ρ (finite ρ X 𝒩)) x a ↔
      Mem ρ x (a ≫ (finite ρ X 𝒩).arrow) := by
  rw [Family.restrict, Family.holds_changeParam]

theorem obj_relates (a b : T ⟶ (finite ρ X 𝒩 : C)) :
    (obj ρ X 𝒩).relates a b ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X),
      Mem ρ x (e ≫ a ≫ (finite ρ X 𝒩).arrow) → Mem ρ x (e ≫ b ≫ (finite ρ X 𝒩).arrow) := by
  rw [Family.inclusion_relates]
  simp only [holds_restrict, Category.assoc]

/-- `x ∈ B`, for `B` a finite subset. -/
private abbrev memFinite (ρ : SubobjectRepresentableBy Ω) (X : C) (𝒩 : NumeralObject C) :
    Subobject (X ⊗ (finite ρ X 𝒩 : C)) :=
  pull (X ◁ (finite ρ X 𝒩).arrow) (Family.universal ρ X)

theorem matrix_eq : (obj ρ X 𝒩).matrix =
    pull (lift (fst _ _ ≫ (finite ρ X 𝒩).arrow) (snd _ _)) (forallMem ρ (memFinite ρ X 𝒩)) := by
  apply eq_of_holds
  intro T z
  have hz : z = lift (z ≫ fst _ _) (z ≫ snd _ _) := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  rw [hz, holds_pull, comp_lift, lift_fst_assoc, lift_snd, holds_forallMem]
  change (obj ρ X 𝒩).relates _ _ ↔ _
  rw [obj_relates]
  simp only [holds_pull, lift_whiskerLeft, Category.assoc]

/-- With decidable equality on `X`, inclusion of finite subsets is decidable. -/
theorem isDecidable_matrix
    (hX : ∀ ⦃T : C⦄ (a b : T ⟶ X),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 X)))) :
    Truth.IsDecidable ρ (obj ρ X 𝒩).matrix := by
  rw [Truth.IsDecidable, matrix_eq, Truth.name_pull]
  apply forallMem_decidable 𝒩 _ (Subobject.factors_comp_arrow _) (snd _ _)
  intro T x B
  change (Truth.decidable ρ).Factors
    (lift x B ≫ Truth.name ρ (pull (X ◁ (finite ρ X 𝒩).arrow) (Family.universal ρ X)))
  rw [Truth.name_pull, ← Category.assoc, lift_whiskerLeft]
  exact decidable_mem 𝒩 hX (Subobject.factors_comp_arrow B) x

/-- With decidable equality on `X` and `⊥ ∈ Σ`, inclusion of finite subsets is
`Σ`-classified. -/
theorem admissible_matrix (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hX : ∀ ⦃T : C⦄ (a b : T ⟶ X),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 X)))) :
    Admissible ρ σ (obj ρ X 𝒩).matrix :=
  (isDecidable_matrix 𝒩 hX).admissible hD hbot

end FinitePower

end EffectiveDomainTheory
