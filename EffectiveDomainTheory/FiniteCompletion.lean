import EffectiveDomainTheory.RunningNormalForm
import EffectiveDomainTheory.FeedbackWitnesses

/-!
# Finite completion of a running family (Definition 6.27)

A **running family** (`RunningFamily`) is an internally indexed family
`(ρ_n : C_n → X, w_n : C_n → Y)_{n : N}`, given by its dependent sum `∑_n C_n` with the index, the
domain and the value of an element, such that every `ρ_n` is a Σ-classified monomorphism, uniformly
in `n`, and the domains are pairwise disjoint.

* Pairwise disjointness says that the index is determined by the point of `X`; equivalently, no
  point lies in `C_n` and `C_m` for `n < m` (`RunningFamily.pairwise_disjoint_iff`).
* Pairwise disjointness makes `ρ : ∑_n C_n → X` a monomorphism (`RunningFamily.mono_domain`), with
  classifier `x ↦ ∃n : N. x ∈ C_n` (`RunningFamily.domain_eq`), which belongs to `Σ` by overtness of
  `N` (`RunningFamily.domain_admissible`).
* **The finite completion** `RunningFamily.finComp` is the Σ-partial map represented by the span
  `X ↩ ∑_n C_n → Y` (`RunningFamily.finComp_isPullback`, `RunningFamily.finComp_value`). Its domain
  of definition is `∃n : N. x ∈ C_n` (`RunningFamily.extent_finComp`).
* Positive observations of the completion are witnessed at one index
  (`RunningFamily.observes_finComp`).
* The construction is stable under pullback (`RunningFamily.finComp_baseChange`).
* A partial map on `N × X` whose stages have pairwise disjoint domains is a running family
  (`RunningFamily.ofPartial`).
* For `Run(f)` the family is `C_n = R_n(f)`, `w_n = v_n` (`FiniteReturns.runFamily`).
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
variable {S T U V W X Y Z Γ Δ : C}

/-! ## Comparison of numerals -/

namespace NumeralObject

variable {𝒩 : NumeralObject C}

/-- **Trichotomy** for numerals, as a case principle. -/
theorem trichotomy (ρ : SubobjectRepresentableBy Ω) (n m : T ⟶ 𝒩.N) {R : Subobject Γ} {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ n) (e ≫ m)) → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ n = e ≫ m → R.Factors (e ≫ q))
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ m) (e ≫ n)) → R.Factors (e ≫ q)) :
    R.Factors q := by
  let E : Subobject (𝒩.N ⊗ 𝒩.N) := equalizerSubobject (fst _ _) (snd _ _)
  let G : Subobject (𝒩.N ⊗ 𝒩.N) := pull (lift (snd _ _) (fst _ _)) 𝒩.lt
  have hE : ∀ {S : C} (a b : S ⟶ 𝒩.N), E.Factors (lift a b) ↔ a = b := fun a b => by
    rw [equalizerSubobject_factors_iff, lift_fst, lift_snd]
  have hG : ∀ {S : C} (a b : S ⟶ 𝒩.N), G.Factors (lift a b) ↔ 𝒩.lt.Factors (lift b a) :=
    fun a b => by rw [holds_pull, comp_lift, lift_fst, lift_snd]
  have key : (Truth.disj ρ 𝒩.lt (Truth.disj ρ E G)).Factors (lift n m) := by
    refine 𝒩.induction_all ρ _ (fun S b => ?_) (fun S a ih b => ?_) n m
    · refine 𝒩.cases_on ρ b (fun S' e he => ?_) (fun S' e k hk => ?_)
      · rw [comp_lift, he, NumeralObject.comp_zeroAt]
        exact Truth.disj_inr _ (Truth.disj_inl _ ((hE _ _).mpr rfl))
      · rw [comp_lift, hk, NumeralObject.comp_zeroAt]
        exact Truth.disj_inl _ (𝒩.zero_lt_succ k)
    · refine 𝒩.cases_on ρ b (fun S' e he => ?_) (fun S' e k hk => ?_)
      · rw [comp_lift, he, ← Category.assoc]
        exact Truth.disj_inr _ (Truth.disj_inr _ ((hG _ _).mpr (𝒩.zero_lt_succ _)))
      · rw [comp_lift, hk, ← Category.assoc]
        refine FiniteSums.disj_cases (ih e k) (fun S'' d hd => ?_) (fun S'' d hd => ?_)
        · rw [comp_lift] at hd ⊢
          have k' := 𝒩.succ_lt_succ hd
          exact Truth.disj_inl _ (by simpa only [Category.assoc] using k')
        · refine Truth.disj_inr _ (FiniteSums.disj_cases hd (fun S₃ c hc => ?_)
            (fun S₃ c hc => ?_))
          · rw [comp_lift, comp_lift, hE] at hc
            rw [comp_lift, comp_lift]
            refine Truth.disj_inl _ ((hE _ _).mpr ?_)
            have k' := congrArg (fun t => t ≫ 𝒩.succ) hc
            simpa only [Category.assoc] using k'
          · rw [comp_lift, comp_lift, hG] at hc
            rw [comp_lift, comp_lift]
            refine Truth.disj_inr _ ((hG _ _).mpr ?_)
            have k' := 𝒩.succ_lt_succ hc
            simpa only [Category.assoc] using k'
  refine FiniteSums.disj_cases key (fun S e he => ?_) (fun S e he => ?_)
  · rw [comp_lift] at he
    exact h₁ e he
  · refine FiniteSums.disj_cases he (fun S' d hd => ?_) (fun S' d hd => ?_)
    · rw [comp_lift, comp_lift, hE, ← Category.assoc, ← Category.assoc] at hd
      rw [← Category.assoc]
      exact h₂ _ hd
    · rw [comp_lift, comp_lift, hG, ← Category.assoc, ← Category.assoc] at hd
      rw [← Category.assoc]
      exact h₃ _ hd

end NumeralObject

/-! ## Running families -/

variable (ρ σ) in
/-- **A running family** `(ρ_n : C_n → X, w_n : C_n → Y)_{n : N}` (Definition 6.27), given by its
dependent sum over `N`. -/
structure RunningFamily (𝒩 : NumeralObject C) (X Y : C) where
  /-- The dependent sum `∑_{n : N} C_n`. -/
  total : C
  /-- The index `n` of an element of `C_n`. -/
  index : total ⟶ 𝒩.N
  /-- The maps `ρ_n : C_n → X`. -/
  domain : total ⟶ X
  /-- The maps `w_n : C_n → Y`. -/
  value : total ⟶ Y
  /-- Every `ρ_n` is a monomorphism, uniformly in `n`. -/
  mono : Mono (lift index domain)
  /-- Every `ρ_n` is Σ-classified, uniformly in `n`. -/
  classified : Admissible ρ σ (haveI := mono; Subobject.mk (lift index domain))
  /-- The domains are pairwise disjoint: a point of `X` determines its index. -/
  disjoint : ∀ ⦃T : C⦄ (a b : T ⟶ total), a ≫ domain = b ≫ domain → a ≫ index = b ≫ index

namespace RunningFamily

variable {𝒩 : NumeralObject C}

variable (ρ) in
/-- **Pairwise disjointness**: the index is determined by the point of `X` exactly when no point
lies in `C_n` and `C_m` for `n < m`. -/
theorem pairwise_disjoint_iff {D : C} (index : D ⟶ 𝒩.N) (domain : D ⟶ X) :
    (∀ ⦃T : C⦄ (a b : T ⟶ D), a ≫ domain = b ≫ domain → a ≫ index = b ≫ index) ↔
      ∀ ⦃T : C⦄ (a b : T ⟶ D), a ≫ domain = b ≫ domain →
        𝒩.lt.Factors (lift (a ≫ index) (b ≫ index)) → Truth.Degenerate ρ T := by
  constructor
  · intro h T a b hab hlt
    rw [h a b hab] at hlt
    exact 𝒩.degenerate_of_lt_self ρ hlt
  · intro h T a b hab
    have key : (equalizerSubobject (a ≫ index) (b ≫ index)).Factors (𝟙 T) := by
      refine NumeralObject.trichotomy ρ (a ≫ index) (b ≫ index) (fun S e he => ?_)
        (fun S e he => ?_) (fun S e he => ?_)
      · refine (h (e ≫ a) (e ≫ b) ?_ ?_).factors _ _
        · rw [Category.assoc, hab, Category.assoc]
        · rwa [Category.assoc, Category.assoc]
      · rw [Category.comp_id, equalizerSubobject_factors_iff]
        exact he
      · refine (h (e ≫ b) (e ≫ a) ?_ ?_).factors _ _
        · rw [Category.assoc, ← hab, Category.assoc]
        · rwa [Category.assoc, Category.assoc]
    rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

variable (F : RunningFamily ρ σ 𝒩 X Y)

omit [MonoidalClosed C] in
/-- **Pairwise disjointness makes `ρ : ∑_n C_n → X` monic.** -/
theorem mono_domain : Mono F.domain := ⟨fun {T} a b h => by
  have := F.mono
  refine (cancel_mono (lift F.index F.domain)).mp ?_
  rw [comp_lift, comp_lift, F.disjoint a b h, h]⟩

/-- The uniform family of domains `{(n, x) | x ∈ C_n} ⊆ N × X`. -/
def strata : Subobject (𝒩.N ⊗ X) := haveI := F.mono; Subobject.mk (lift F.index F.domain)

omit [MonoidalClosed C] in
theorem factors_strata (n : T ⟶ 𝒩.N) (x : T ⟶ X) : F.strata.Factors (lift n x) ↔
    ∃ w : T ⟶ F.total, w ≫ F.index = n ∧ w ≫ F.domain = x := by
  have := F.mono
  refine (Subobject.mk_factors_iff _ _).trans ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, h₁, h₂⟩ => ⟨w, ?_⟩⟩
  · have hw : w ≫ lift F.index F.domain = lift n x := hw
    refine ⟨w, ?_, ?_⟩
    · rw [← lift_fst F.index F.domain, ← Category.assoc, hw, lift_fst]
    · rw [← lift_snd F.index F.domain, ← Category.assoc, hw, lift_snd]
  · change w ≫ lift F.index F.domain = lift n x
    rw [comp_lift, h₁, h₂]

omit [MonoidalClosed C] in
/-- Each stratum is Σ-classified. -/
theorem stratum_admissible (n : T ⟶ 𝒩.N) : Admissible ρ σ (pull (n ▷ X) F.strata) :=
  admissible_pullback _ _ _ F.classified

omit [MonoidalClosed C] in
/-- **The classifier of `ρ`** is `x ↦ ∃n : N. x ∈ C_n`. -/
theorem domain_eq : (haveI := F.mono_domain; Subobject.mk F.domain) =
    existsOn 𝒩.N F.strata := by
  have := F.mono_domain
  refine eq_of_holds fun T x => ?_
  rw [holds_existsOn]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (Subobject.mk_factors_iff _ _).mp h
    have hw : w ≫ F.domain = x := hw
    exact Locally.here ⟨w ≫ F.index, (F.factors_strata _ _).mpr ⟨w, rfl, by
      rw [Category.id_comp, hw]⟩⟩
  · intro h
    refine (locally_holds_iff _ _).mp (h.map fun S e ⟨n, hn⟩ => ?_)
    obtain ⟨w, -, hw⟩ := (F.factors_strata _ _).mp hn
    exact (Subobject.mk_factors_iff _ _).mpr ⟨w, hw⟩

omit [MonoidalClosed C] in
/-- **The domain of a finite completion is Σ-classified**, by overtness of `N`. -/
theorem domain_admissible (hN : Overt ρ σ 𝒩.N) :
    Admissible ρ σ (haveI := F.mono_domain; Subobject.mk F.domain) := by
  rw [domain_eq]
  exact hN.admissible_existsOn F.classified

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hN : Overt ρ σ 𝒩.N)

/-- **The finite completion** (Definition 6.27): the Σ-partial map `X ⇀ Y` represented by
`X ↩ ∑_{n : N} C_n → Y`. -/
def finComp : X ⟶ (L Y).obj :=
  haveI := F.mono_domain
  (L Y).name F.domain F.value (F.domain_admissible hN)

omit [MonoidalClosed C] in
theorem finComp_isPullback :
    IsPullback F.value F.domain (L Y).defined (F.finComp L hN) :=
  haveI := F.mono_domain
  (L Y).name_pullback _ _ (F.domain_admissible hN)

omit [MonoidalClosed C] in
/-- The completion is defined at `x` with value `y` exactly when some `C_n` contains `x`, with
`w_n(x) = y`. -/
theorem finComp_value (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ F.finComp L hN = y ≫ (L Y).defined ↔
      ∃ w : T ⟶ F.total, w ≫ F.domain = x ∧ w ≫ F.value = y := by
  have := F.mono_domain
  exact (L Y).value_iff (F.finComp_isPullback L hN) x y

/-- **The domain of definition** of the completion is `{x | ∃n : N. x ∈ C_n}`. -/
theorem extent_finComp : Partial.extent (F.finComp L hN) = existsOn 𝒩.N F.strata := by
  have := F.mono_domain
  rw [← domain_eq]
  refine eq_of_holds fun T x => (Partial.factors_extent _ _).trans ?_
  rw [Subobject.mk_factors_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw, -⟩ := (F.finComp_value L hN x y).mp hy
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (F.finComp_value L hN x _).mpr ⟨w, hw, rfl⟩⟩

/-- A partial map with the same graph is the finite completion. -/
theorem finComp_eq {g : X ⟶ (L Y).obj} (h : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y),
    x ≫ g = y ≫ (L Y).defined ↔ ∃ w : T ⟶ F.total, w ≫ F.domain = x ∧ w ≫ F.value = y) :
    F.finComp L hN = g :=
  FiniteReturns.ExtLE.antisymm
    (fun _ x y hy => (h x y).mpr ((F.finComp_value L hN x y).mp hy))
    (fun _ x y hy => (F.finComp_value L hN x y).mpr ((h x y).mp hy))

/-- **Positive observations of a finite completion** are witnessed by an element of one `C_n` and a
positive observation of its value. -/
theorem observes_finComp (hD : IsDominance ρ σ) (x : T ⟶ X) (u : T ⟶ Transformer.Obs σ Y) :
    Transformer.Observes ρ x (u ≫ Transformer.transformer hD (F.finComp L hN)) ↔
      ∃ w : T ⟶ F.total, w ≫ F.domain = x ∧ Transformer.Observes ρ (w ≫ F.value) u := by
  rw [Transformer.observes_transformer]
  constructor
  · rintro ⟨y, hy, hu⟩
    obtain ⟨w, hw, rfl⟩ := (F.finComp_value L hN x y).mp hy
    exact ⟨w, hw, hu⟩
  · rintro ⟨w, hw, hu⟩
    exact ⟨_, (F.finComp_value L hN x _).mpr ⟨w, hw, rfl⟩, hu⟩

/-! ### Substitution -/

/-- The pullback of a running family along `r : Z → X`. -/
def baseChange (r : Z ⟶ X) : RunningFamily ρ σ 𝒩 Z Y :=
  have hs : ∀ {T : C} (n : T ⟶ 𝒩.N) (z : T ⟶ Z), (∃ w : T ⟶ pullback F.domain r,
      w ≫ pullback.fst _ _ ≫ F.index = n ∧ w ≫ pullback.snd _ _ = z) ↔
        (pull (𝒩.N ◁ r) F.strata).Factors (lift n z) := by
    intro T n z
    rw [holds_pull, lift_whiskerLeft, factors_strata]
    constructor
    · rintro ⟨w, h₁, h₂⟩
      exact ⟨w ≫ pullback.fst _ _, by rw [Category.assoc, h₁],
        by rw [Category.assoc, pullback.condition, ← Category.assoc, h₂]⟩
    · rintro ⟨w, h₁, h₂⟩
      exact ⟨pullback.lift w z h₂, by rw [pullback.lift_fst_assoc, h₁], pullback.lift_snd _ _ _⟩
  have hm : Mono (lift (pullback.fst F.domain r ≫ F.index) (pullback.snd F.domain r)) :=
    ⟨fun {T} a b h => by
      have := F.mono_domain
      have h₂ := congrArg (· ≫ snd _ _) h
      simp only [Category.assoc, lift_snd] at h₂
      refine pullback.hom_ext ((cancel_mono F.domain).mp ?_) h₂
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₂]⟩
  { total := pullback F.domain r
    index := pullback.fst _ _ ≫ F.index
    domain := pullback.snd _ _
    value := pullback.fst _ _ ≫ F.value
    mono := hm
    classified := by
      have e : Subobject.mk (lift (pullback.fst F.domain r ≫ F.index) (pullback.snd F.domain r)) =
          pull (𝒩.N ◁ r) F.strata := InverseDiagram.subobject_ext fun T n z => by
        rw [← hs, Subobject.mk_factors_iff]
        constructor
        · rintro ⟨w, hw⟩
          have hw : w ≫ lift (pullback.fst F.domain r ≫ F.index) (pullback.snd F.domain r) =
              lift n z := hw
          rw [comp_lift] at hw
          have h₁ := congrArg (· ≫ fst _ _) hw
          have h₂ := congrArg (· ≫ snd _ _) hw
          simp only [lift_fst, lift_snd] at h₁ h₂
          exact ⟨w, h₁, h₂⟩
        · rintro ⟨w, h₁, h₂⟩
          refine ⟨w, ?_⟩
          change w ≫ lift (pullback.fst F.domain r ≫ F.index) (pullback.snd F.domain r) = _
          rw [comp_lift, h₁, h₂]
      rw [e]
      exact admissible_pullback _ _ _ F.classified
    disjoint := fun T a b h => by
      rw [← Category.assoc, ← Category.assoc]
      refine F.disjoint _ _ ?_
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h] }

/-- **Finite completion is stable under pullback.** -/
theorem finComp_baseChange (r : Z ⟶ X) :
    (F.baseChange r).finComp L hN = r ≫ F.finComp L hN :=
  finComp_eq _ L hN fun T z y => by
    rw [← Category.assoc, finComp_value]
    constructor
    · rintro ⟨w, h₁, h₂⟩
      exact ⟨pullback.lift w z h₁, pullback.lift_snd _ _ _, by
        change pullback.lift w z h₁ ≫ pullback.fst _ _ ≫ F.value = y
        rw [pullback.lift_fst_assoc, h₂]⟩
    · rintro ⟨w, h₁, h₂⟩
      have h₁ : w ≫ pullback.snd F.domain r = z := h₁
      have h₂ : w ≫ pullback.fst F.domain r ≫ F.value = y := h₂
      exact ⟨w ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, h₁],
        by rw [Category.assoc, h₂]⟩

/-! ### Families of partial maps -/

section OfPartial

variable {L}

/-- A family `g_n : X ⇀ Y` of Σ-partial maps with pairwise disjoint domains is a running family. -/
def ofPartial (g : 𝒩.N ⊗ X ⟶ (L Y).obj)
    (hg : ∀ ⦃T : C⦄ {n m : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y},
      lift n x ≫ g = y ≫ (L Y).defined → lift m x ≫ g = y' ≫ (L Y).defined → n = m) :
    RunningFamily ρ σ 𝒩 X Y :=
  have e : lift ((Partial.extent g).arrow ≫ fst _ _) ((Partial.extent g).arrow ≫ snd _ _) =
      (Partial.extent g).arrow := by rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hv : ∃ v : (Partial.extent g : C) ⟶ Y,
      (Partial.extent g).arrow ≫ g = v ≫ (L Y).defined :=
    (Partial.factors_extent g _).mp (Subobject.factors_self _)
  { total := (Partial.extent g : C)
    index := (Partial.extent g).arrow ≫ fst _ _
    domain := (Partial.extent g).arrow ≫ snd _ _
    value := hv.choose
    mono := by
      rw [e]
      infer_instance
    classified := by
      have h : ∀ (i : (Partial.extent g : C) ⟶ 𝒩.N ⊗ X) [Mono i], i = (Partial.extent g).arrow →
          Admissible ρ σ (Subobject.mk i) := by
        rintro _ _ rfl
        rw [Subobject.mk_arrow]
        exact Partial.extent_admissible g
      have : Mono (lift ((Partial.extent g).arrow ≫ fst _ _)
          ((Partial.extent g).arrow ≫ snd _ _)) := by
        rw [e]
        infer_instance
      exact h _ e
    disjoint := fun T a b h => by
      have k : ∀ c : T ⟶ (Partial.extent g : C), lift (c ≫ (Partial.extent g).arrow ≫ fst _ _)
          (c ≫ (Partial.extent g).arrow ≫ snd _ _) ≫ g = (c ≫ hv.choose) ≫ (L Y).defined :=
        fun c => by
          rw [← comp_lift, e, Category.assoc]
          exact (congrArg (fun t => c ≫ t) hv.choose_spec).trans (Category.assoc _ _ _).symm
      have hb := k b
      rw [← h] at hb
      exact hg (k a) hb }

variable (g : 𝒩.N ⊗ X ⟶ (L Y).obj)
  (hg : ∀ ⦃T : C⦄ {n m : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y},
    lift n x ≫ g = y ≫ (L Y).defined → lift m x ≫ g = y' ≫ (L Y).defined → n = m)

omit [MonoidalClosed C] in
/-- The elements of `ofPartial g` are the triples `(n, x, y)` with `g_n(x) = y`. -/
theorem ofPartial_iff (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    (∃ w : T ⟶ (ofPartial g hg).total, w ≫ (ofPartial g hg).index = n ∧
      w ≫ (ofPartial g hg).domain = x ∧ w ≫ (ofPartial g hg).value = y) ↔
      lift n x ≫ g = y ≫ (L Y).defined := by
  have hv : (Partial.extent g).arrow ≫ g = (ofPartial g hg).value ≫ (L Y).defined :=
    ((Partial.factors_extent g _).mp (Subobject.factors_self _)).choose_spec
  constructor
  · rintro ⟨w, h₁, h₂, h₃⟩
    have h₁ : w ≫ (Partial.extent g).arrow ≫ fst _ _ = n := h₁
    have h₂ : w ≫ (Partial.extent g).arrow ≫ snd _ _ = x := h₂
    have e : w ≫ (Partial.extent g).arrow = lift n x := by
      rw [← h₁, ← h₂, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
    have k := congrArg (fun t => w ≫ t) hv
    simp only [← Category.assoc] at k
    rw [e] at k
    rw [k, ← h₃]
  · intro h
    obtain ⟨w, h₁, h₂⟩ := InverseDiagram.exists_extent_lift
      ((Partial.factors_extent g (lift n x)).mpr ⟨y, h⟩)
    refine ⟨w, h₁, h₂, (cancel_mono (L Y).defined).mp ?_⟩
    have e : w ≫ (Partial.extent g).arrow = lift n x := by
      rw [← h₁, ← h₂, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
    have hv' : w ≫ (Partial.extent g).arrow ≫ g =
        w ≫ (ofPartial g hg).value ≫ (L Y).defined := congrArg (fun t => w ≫ t) hv
    refine (Category.assoc _ _ _).trans (hv'.symm.trans ?_)
    rw [← Category.assoc, e, h]

omit [MonoidalClosed C] in
/-- The strata of `ofPartial g` are the domains of the `g_n`. -/
theorem ofPartial_strata : (ofPartial g hg).strata = Partial.extent g :=
  InverseDiagram.subobject_ext fun T n x => by
    rw [factors_strata, Partial.factors_extent]
    constructor
    · rintro ⟨w, h₁, h₂⟩
      exact ⟨_, (ofPartial_iff g hg n x _).mp ⟨w, h₁, h₂, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨w, h₁, h₂, -⟩ := (ofPartial_iff g hg n x y).mpr hy
      exact ⟨w, h₁, h₂⟩

/-- The completion of a family of partial maps is their union. -/
theorem ofPartial_value (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ (ofPartial g hg).finComp L hN = y ≫ (L Y).defined ↔
      ∃ n : T ⟶ 𝒩.N, lift n x ≫ g = y ≫ (L Y).defined := by
  rw [finComp_value]
  constructor
  · rintro ⟨w, h₁, h₂⟩
    exact ⟨_, (ofPartial_iff g hg _ x y).mp ⟨w, rfl, h₁, h₂⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨w, -, h₁, h₂⟩ := (ofPartial_iff g hg n x y).mpr hn
    exact ⟨w, h₁, h₂⟩

end OfPartial

end RunningFamily

/-! ## The completed strata of `Run(f)` -/

namespace FiniteReturns

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- **The running family of `Run(f)`**: `C_n = R_n(f)` and `w_n = v_n`. -/
def runFamily : RunningFamily ρ σ 𝒩 X Y where
  total := returnObject L 𝒩 f
  index := length L 𝒩 f
  domain := source L 𝒩 f
  value := output L 𝒩 f
  mono := mono_lengthSource L 𝒩 f
  classified := returnDomain_admissible L 𝒩 f hD hb
  disjoint T a b h := by
    have k := (returnsIn_self L 𝒩 f).comp b
    rw [← h] at k
    exact returnsIn_length_unique ((returnsIn_self L 𝒩 f).comp a) k

end FiniteReturns

end EffectiveDomainTheory
