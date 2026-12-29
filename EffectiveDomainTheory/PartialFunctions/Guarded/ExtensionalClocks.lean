import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedLeast
import EffectiveDomainTheory.PartialFunctions.Guarded.StageZero

/-!
# Rice's theorem for extensional clocks (Theorem 36.15)

Let `u : P → Σ` be a semidecision with domain `U = {f : P | u(f)}`, and let
`S = {g : F G | u(↓g)}` be the finite graphs which it accepts. An *extensional clock* on `u` is a
map `t : U → N`. **Theorem 36.15**: restriction to finite graphs identifies `N^U` with the subobject
of `N^S` consisting of the maps which agree on compatible pairs, where two finite graphs are
compatible when their union is a partial graph. In particular a clock defined on all of `P` is
constant.

The argument uses only a basis of finite data (`ComputationBasis`), and it is carried out for a
semidecision with parameters: a mono `m : A → X × Γ` with `Σ`-classified image, and the pullback
`s : B → K_X × Γ` of `m` along the basic elements. The generalized elements of `A` are the accepted
pairs `(x, γ)`, those of `B` the accepted pairs `(g, γ)` with `g` finite.

* **The fibres are upper.** `ComputationBasis.fibre_admissible`: the graph
  `{(x, γ, k) | t(x, γ) = k}` of a clock is classified by `Σ` in `X × Γ × N`.
  `ComputationBasis.exists_extension`: hence every
  `x' ≥ x` is accepted with the same parameter and at the same time, and
  `ComputationBasis.clock_eq_of_relates`: **comparable elements have the same time**.
* **Compatible elements.** `ComputationBasis.Compatible` (a common upper bound in `K_X`),
  `ComputationBasis.AgreesOnCompatible`, `ComputationBasis.restrict_agrees`.
* **Extending a compatible labelling.** `ComputationBasis.exists_finite`: an accepted `x` has an
  accepted finite element below it; `ComputationBasis.existsUnique_clock`: a labelling
  `ℓ : B → N` which agrees on compatible pairs is the restriction of exactly one clock.
* **The two constructions are inverse**, in every parameter: `ComputationBasis.clockEquiv`.
* **The objects.** For a `Σ`-classified `U ⊆ X`, `ComputationBasis.restriction : N^U → N^S` is mono
  (`ComputationBasis.mono_restriction`), and an element of `N^S` lies in its image exactly when it
  agrees on compatible pairs (`ComputationBasis.factors_restriction`).
* **Total support.** `ComputationBasis.clock_total`: a clock on `X × Γ` does not depend on `X`, and
  `ComputationBasis.isIso_constantClock`: the constants are an isomorphism `N ≅ N^X`.
* **The case of `P`.** `ModelPrinciples.compatible_graphs_iff`: two finite graphs have a common
  upper bound exactly when their union is a partial graph, and
  `ModelPrinciples.extensional_clocks`: **Theorem 36.15** as stated.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis OmegaFunctor
open NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {T Γ A B : C} {𝒩 : NumeralObject C} {X : OmegaCat ρ}

namespace ComputationBasis

variable (β : ComputationBasis σ 𝒩 X)

/-! ## The fibres are upper -/

section Fibres

variable (hM : ModelPrinciples ρ σ 𝒩) {m : A ⟶ X.carrier ⊗ Γ} [Mono m]
  (hm : Admissible ρ σ (Subobject.mk m)) (t : A ⟶ 𝒩.N)

/-- The graph of a clock, `{(x, γ, k) | (x, γ) ∈ A, t(x, γ) = k}`. -/
def timeGraph (m : A ⟶ X.carrier ⊗ Γ) (t : A ⟶ 𝒩.N) : A ⟶ X.carrier ⊗ (Γ ⊗ 𝒩.N) :=
  lift (m ≫ fst _ _) (lift (m ≫ snd _ _) t)

instance : Mono (timeGraph m t) := by
  refine ⟨fun a a' h => (cancel_mono m).mp ?_⟩
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) h
  simp only [timeGraph, comp_lift, lift_fst, lift_snd_assoc] at h₁ h₂
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa only [Category.assoc] using h₁)
    (by simpa only [Category.assoc] using h₂)

include hM hm in
/-- **The fibres of a clock are classified by `Σ`**: each `t⁻¹(k)` is decidable in the domain, and
`Σ`-classified inclusions compose. -/
theorem fibre_admissible : Admissible ρ σ (Subobject.mk (timeGraph m t)) := by
  let g : A ⟶ A ⊗ 𝒩.N := lift (𝟙 A) t
  let n : A ⊗ 𝒩.N ⟶ X.carrier ⊗ (Γ ⊗ 𝒩.N) := m ▷ 𝒩.N ≫ (α_ _ _ _).hom
  have : Mono g := ⟨fun a a' h => by simpa [g] using congrArg (· ≫ fst _ _) h⟩
  have hg : Admissible ρ σ (Subobject.mk g) := by
    refine admissible_of_holds_iff
      (hM.admissible_of_decidable ((𝒩.isDecidable_graph (ρ := ρ)).pull (t ▷ 𝒩.N))) fun T x => ?_
    obtain ⟨a, k, rfl⟩ : ∃ a k, x = lift a k := ⟨_, _, (AbstractBasis.lift_comp_fst_snd x).symm⟩
    rw [holds_pull, lift_whiskerRight, factors_graph_id, Subobject.mk_factors_iff]
    constructor
    · rintro rfl
      exact ⟨a, by simp [g]⟩
    · rintro ⟨b, hb⟩
      have h₁ : b = a := by simpa [g] using congrArg (· ≫ fst _ _) hb
      have h₂ : b ≫ t = k := by simpa [g] using congrArg (· ≫ snd _ _) hb
      rw [← h₁, h₂]
  have hn' : n = lift (fst _ _ ≫ m ≫ fst _ _) (lift (fst _ _ ≫ m ≫ snd _ _) (snd _ _)) := by
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [n])
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [n]) (by simp [n]))
  have hv : ∀ {T : C} (a : T ⟶ A) (k : T ⟶ 𝒩.N),
      lift a k ≫ n = lift (a ≫ m ≫ fst _ _) (lift (a ≫ m ≫ snd _ _) k) := fun a k => by
    rw [hn', comp_lift, comp_lift, lift_fst_assoc, lift_fst_assoc, lift_snd]
  have : Mono n := by
    refine ⟨fun {T} x y h => ?_⟩
    obtain ⟨a, k, rfl⟩ : ∃ a k, x = lift a k := ⟨_, _, (AbstractBasis.lift_comp_fst_snd x).symm⟩
    obtain ⟨b, l, rfl⟩ : ∃ a k, y = lift a k := ⟨_, _, (AbstractBasis.lift_comp_fst_snd y).symm⟩
    rw [hv, hv] at h
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) h
    have h₃ := congrArg (· ≫ snd _ _ ≫ snd _ _) h
    simp only [lift_fst, lift_snd, lift_snd_assoc] at h₁ h₂ h₃
    have k : a = b := (cancel_mono m).mp (CartesianMonoidalCategory.hom_ext _ _
      (by simpa only [Category.assoc] using h₁) (by simpa only [Category.assoc] using h₂))
    rw [k, h₃]
  have hn : Admissible ρ σ (Subobject.mk n) := by
    refine admissible_of_holds_iff (admissible_pullback ρ σ
      (lift (fst _ _) (snd _ _ ≫ fst _ _)) hm) fun T x => ?_
    obtain ⟨x, y, rfl⟩ : ∃ a k, x = lift a k := ⟨_, _, (AbstractBasis.lift_comp_fst_snd x).symm⟩
    obtain ⟨c, k, rfl⟩ : ∃ a k, y = lift a k := ⟨_, _, (AbstractBasis.lift_comp_fst_snd y).symm⟩
    refine (holds_pull _ _ _).trans ?_
    rw [comp_lift, lift_fst, lift_snd_assoc, lift_fst, Subobject.mk_factors_iff,
      Subobject.mk_factors_iff]
    constructor
    · rintro ⟨a, ha⟩
      have ha : a ≫ m = lift x c := ha
      refine ⟨lift a k, (hv a k).trans ?_⟩
      rw [← Category.assoc, ← Category.assoc, ha, lift_fst, lift_snd]
    · rintro ⟨z, hz⟩
      obtain ⟨a, l, hz'⟩ : ∃ (a : T ⟶ A) (l : T ⟶ 𝒩.N), z = lift a l :=
        ⟨_, _, (AbstractBasis.lift_comp_fst_snd (X := A) (Y := 𝒩.N) z).symm⟩
      have hz : lift a l ≫ n = lift x (lift c k) := by rw [← hz']; exact hz
      rw [hv] at hz
      have h₁ := congrArg (· ≫ fst _ _) hz
      have h₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) hz
      simp only [lift_fst, lift_snd_assoc] at h₁ h₂
      exact ⟨a, CartesianMonoidalCategory.hom_ext _ _
        (by rw [lift_fst, ← h₁]; exact Category.assoc _ _ _)
        (by rw [lift_snd, ← h₂]; exact Category.assoc _ _ _)⟩
  have k := hM.dominance.comp g n hg hn
  have e : g ≫ n = timeGraph m t := (hv _ _).trans (by
    rw [Category.id_comp, Category.id_comp, timeGraph])
  simpa only [e] using k

include β hM hm in
/-- **Larger elements are accepted at the same time**: if `x` is accepted with parameter `γ` and
`x ≤ x'`, then `x'` is accepted with parameter `γ`, and every clock gives it the time of `x`. -/
theorem exists_extension (a : T ⟶ A) {x' : T ⟶ X.carrier}
    (hx : X.relates (a ≫ m ≫ fst _ _) x') : ∃ a' : T ⟶ A, a' ≫ m ≫ fst _ _ = x' ∧
      a' ≫ m ≫ snd _ _ = a ≫ m ≫ snd _ _ ∧ a' ≫ t = a ≫ t := by
  have h : (Subobject.mk (timeGraph m t)).Factors
      (lift (a ≫ m ≫ fst _ _) (lift (a ≫ m ≫ snd _ _) (a ≫ t))) :=
    (Subobject.mk_factors_iff _ _).mpr ⟨a, by
      change a ≫ lift (m ≫ fst _ _) (lift (m ≫ snd _ _) t) = _
      rw [comp_lift, comp_lift]⟩
  obtain ⟨a', ha'⟩ := (Subobject.mk_factors_iff _ _).mp
    (hM.sigma_upper (β.isOmegaCpo hM) (fibre_admissible hM hm t) hx _ h)
  have ha' : a' ≫ lift (m ≫ fst _ _) (lift (m ≫ snd _ _) t) = _ := ha'
  rw [comp_lift, comp_lift] at ha'
  have h₁ := congrArg (· ≫ fst _ _) ha'
  have h₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) ha'
  have h₃ := congrArg (· ≫ snd _ _ ≫ snd _ _) ha'
  simp only [lift_fst, lift_snd, lift_snd_assoc] at h₁ h₂ h₃
  exact ⟨a', h₁, h₂, h₃⟩

include β hM hm in
/-- **Comparable elements have the same time.** -/
theorem clock_eq_of_relates {a a' : T ⟶ A}
    (hx : X.relates (a ≫ m ≫ fst _ _) (a' ≫ m ≫ fst _ _))
    (hγ : a ≫ m ≫ snd _ _ = a' ≫ m ≫ snd _ _) : a ≫ t = a' ≫ t := by
  obtain ⟨b, h₁, h₂, h₃⟩ := β.exists_extension hM hm t a hx
  have k : b = a' := (cancel_mono m).mp (CartesianMonoidalCategory.hom_ext _ _
    (by simpa only [Category.assoc] using h₁)
    (by simpa only [Category.assoc] using h₂.trans hγ))
  rw [← h₃, k]

end Fibres

/-! ## Compatible elements -/

/-- Two finite elements are **compatible** when they have a common upper bound in `K_X`. For the
finite graphs this says that their union is a partial graph
(`ModelPrinciples.compatible_graphs_iff`). -/
def Compatible (g g' : T ⟶ β.gens.carrier) : Prop :=
  Locally T fun S e => ∃ c : S ⟶ β.gens.carrier,
    β.gens.relates (e ≫ g) c ∧ β.gens.relates (e ≫ g') c

/-- Finite elements below the same element of `X` are compatible. -/
theorem compatible_of_relates {g g' : T ⟶ β.gens.carrier} {x : T ⟶ X.carrier}
    (h : X.relates (g ≫ β.basic.arrow) x) (h' : X.relates (g' ≫ β.basic.arrow) x) :
    β.Compatible g g' :=
  (Ideal.directed β.gens ((β.basic_relates g x).mp h) ((β.basic_relates g' x).mp h')).map
    fun _ _ ⟨c, _, h₁, h₂⟩ => ⟨c, h₁, h₂⟩

/-- A labelling `ℓ` of the accepted finite elements **agrees on compatible pairs**. -/
def AgreesOnCompatible (s : B ⟶ β.gens.carrier ⊗ Γ) (ℓ : B ⟶ 𝒩.N) : Prop :=
  ∀ ⦃T : C⦄ (b b' : T ⟶ B), b ≫ s ≫ snd _ _ = b' ≫ s ≫ snd _ _ →
    β.Compatible (b ≫ s ≫ fst _ _) (b' ≫ s ≫ fst _ _) → b ≫ ℓ = b' ≫ ℓ

/-! ## Restriction and extension -/

section Restriction

variable (hM : ModelPrinciples ρ σ 𝒩) {m : A ⟶ X.carrier ⊗ Γ} [Mono m]
  (hm : Admissible ρ σ (Subobject.mk m)) {s : B ⟶ β.gens.carrier ⊗ Γ} {r : B ⟶ A}
  (sq : IsPullback r s m (β.basic.arrow ▷ Γ))

include sq in
omit [Mono m] in
theorem restrict_fst (b : T ⟶ B) :
    (b ≫ r) ≫ m ≫ fst _ _ = (b ≫ s ≫ fst _ _) ≫ β.basic.arrow := by
  have k := congrArg (fun z => b ≫ z ≫ fst _ _) sq.w
  simp only [Category.assoc, whiskerRight_fst] at k
  simpa only [Category.assoc] using k

include sq in
omit [Mono m] in
theorem restrict_snd (b : T ⟶ B) : (b ≫ r) ≫ m ≫ snd _ _ = b ≫ s ≫ snd _ _ := by
  have k := congrArg (fun z => b ≫ z ≫ snd _ _) sq.w
  simp only [Category.assoc, whiskerRight_snd] at k
  simpa only [Category.assoc] using k

include hM hm sq in
/-- **The restriction of a clock agrees on compatible pairs**: compatible accepted finite elements
have a common accepted extension. -/
theorem restrict_agrees (t : A ⟶ 𝒩.N) : β.AgreesOnCompatible s (r ≫ t) := by
  intro T b b' hγ ⟨V, d, hd, c, h, h'⟩
  have := hd
  refine (cancel_epi d).mp ?_
  have key : ∀ b₀ : T ⟶ B, β.gens.relates (d ≫ b₀ ≫ s ≫ fst _ _) c →
      ∃ a : V ⟶ A, a ≫ m ≫ fst _ _ = c ≫ β.basic.arrow ∧
        a ≫ m ≫ snd _ _ = d ≫ b₀ ≫ s ≫ snd _ _ ∧ a ≫ t = d ≫ b₀ ≫ r ≫ t := fun b₀ hc => by
    have e₁ := β.restrict_fst sq (d ≫ b₀)
    have e₂ := β.restrict_snd sq (d ≫ b₀)
    obtain ⟨a, h₁, h₂, h₃⟩ := β.exists_extension hM hm t ((d ≫ b₀) ≫ r) (x' := c ≫ β.basic.arrow)
      (by rw [e₁]; exact β.basic.map_rel (by simpa only [Category.assoc] using hc))
    exact ⟨a, h₁, h₂.trans (e₂.trans (Category.assoc ..)), by simpa only [Category.assoc] using h₃⟩
  obtain ⟨a, h₁, h₂, h₃⟩ := key b h
  obtain ⟨a', h₁', h₂', h₃'⟩ := key b' h'
  have k : a = a' := (cancel_mono m).mp (CartesianMonoidalCategory.hom_ext _ _
    (by simpa only [Category.assoc] using h₁.trans h₁'.symm)
    (by rw [Category.assoc, Category.assoc, h₂, h₂', hγ]))
  rw [← h₃, ← h₃', k]

variable [HasFiniteCoproducts C]

include hM hm sq in
/-- **The finite witness**: below an accepted `x` there is, locally, an accepted finite element with
the same parameter. -/
theorem exists_finite (a : T ⟶ A) : Locally T fun S e => ∃ b : S ⟶ B,
    X.relates ((b ≫ s ≫ fst _ _) ≫ β.basic.arrow) (e ≫ a ≫ m ≫ fst _ _) ∧
      b ≫ s ≫ snd _ _ = e ≫ a ≫ m ≫ snd _ _ := by
  have e₁ : β.iso.inv.arrow ≫ β.iso.hom.arrow = 𝟙 _ :=
    congrArg OmegaFunctor.arrow β.iso.inv_hom_id
  let U : Subobject (((Admitted.submonad ρ σ).obj β.gens).carrier ⊗ Γ) :=
    pull (β.iso.hom.arrow ▷ Γ) (Subobject.mk m)
  have hU : Admissible ρ σ U := admissible_pullback ρ σ _ hm
  have key : ∀ {S : C} (I : S ⟶ _) (c : S ⟶ Γ),
      U.Factors (lift I c) ↔ (Subobject.mk m).Factors (lift (I ≫ β.iso.hom.arrow) c) :=
    fun I c => by
    rw [holds_pull, lift_whiskerRight]
  have e₂ : ((a ≫ m ≫ fst _ _) ≫ β.iso.inv.arrow) ≫ β.iso.hom.arrow = a ≫ m ≫ fst _ _ :=
    (Category.assoc ..).trans ((congrArg ((a ≫ m ≫ fst _ _) ≫ ·) e₁).trans (Category.comp_id _))
  have k := (hM.admitted_test β.data.enumerated β.data.separated β.data.decidable hU
    ((a ≫ m ≫ fst _ _) ≫ β.iso.inv.arrow) (a ≫ m ≫ snd _ _)).mp (by
      rw [key, e₂]
      exact (Subobject.mk_factors_iff _ _).mpr ⟨a, (CartesianMonoidalCategory.hom_ext _ _
        (by rw [lift_fst]; exact Category.assoc _ _ _)
        (by rw [lift_snd]; exact Category.assoc _ _ _))⟩)
  refine k.map fun S e ⟨g, hg, hu⟩ => ?_
  rw [key] at hu
  obtain ⟨a', ha'⟩ := (Subobject.mk_factors_iff _ _).mp hu
  have ha' : a' ≫ m = lift g (e ≫ a ≫ m ≫ snd _ _) ≫ β.basic.arrow ▷ Γ := by
    rw [lift_whiskerRight]
    exact ha'.trans (congrArg (lift · (e ≫ a ≫ m ≫ snd _ _)) (Category.assoc ..))
  have hs : sq.lift a' _ ha' ≫ s = lift g (e ≫ a ≫ m ≫ snd _ _) := sq.lift_snd _ _ _
  refine ⟨sq.lift a' _ ha', ?_, ?_⟩
  · rw [← Category.assoc _ s, hs, lift_fst, β.basic_relates]
    have e₃ : (e ≫ a ≫ m ≫ fst _ _) ≫ β.incl.arrow =
        (e ≫ (a ≫ m ≫ fst _ _) ≫ β.iso.inv.arrow) ≫
          ((Admitted.submonad ρ σ).incl β.gens).arrow := by
      simp only [Category.assoc]
      rfl
    rw [e₃]
    exact hg
  · rw [← Category.assoc, hs, lift_snd]

include hM hm sq in
/-- **Every labelling which agrees on compatible pairs is the restriction of exactly one clock.**
The relation assigning `ℓ(g)` to `(x, γ)`, for accepted finite `g ≤ x`, is total and
single-valued. -/
theorem existsUnique_clock {ℓ : B ⟶ 𝒩.N} (hℓ : β.AgreesOnCompatible s ℓ) :
    ∃! t : A ⟶ 𝒩.N, r ≫ t = ℓ := by
  obtain ⟨V, q, hq, b, h₁, h₂⟩ := β.exists_finite hM hm sq (𝟙 A)
  have := hq
  rw [Category.id_comp] at h₁ h₂
  -- two finite elements below the same `x` have the same label
  have single : ∀ {T : C} (y y' : T ⟶ B) (a : T ⟶ A),
      X.relates ((y ≫ s ≫ fst _ _) ≫ β.basic.arrow) (a ≫ m ≫ fst _ _) →
      X.relates ((y' ≫ s ≫ fst _ _) ≫ β.basic.arrow) (a ≫ m ≫ fst _ _) →
      y ≫ s ≫ snd _ _ = a ≫ m ≫ snd _ _ → y' ≫ s ≫ snd _ _ = a ≫ m ≫ snd _ _ →
      y ≫ ℓ = y' ≫ ℓ := fun y y' a h h' k k' =>
    hℓ y y' (k.trans k'.symm) (β.compatible_of_relates h h')
  have pull_rel : ∀ {T : C} (d : T ⟶ V),
      X.relates (((d ≫ b) ≫ s ≫ fst _ _) ≫ β.basic.arrow) ((d ≫ q) ≫ m ≫ fst _ _) ∧
        (d ≫ b) ≫ s ≫ snd _ _ = (d ≫ q) ≫ m ≫ snd _ _ := fun d =>
    ⟨by simpa only [Category.assoc] using X.reindex d h₁, by
      simpa only [Category.assoc] using congrArg (d ≫ ·) h₂⟩
  obtain ⟨t, ht, -⟩ := (descends_iff q (b ≫ ℓ)).mpr (by
    have k₁ := pull_rel (pullback.fst q q)
    have k₂ := pull_rel (pullback.snd q q)
    rw [← pullback.condition] at k₂
    simpa only [Category.assoc] using single _ _ _ k₁.1 k₂.1 k₁.2 k₂.2)
  have ht : q ≫ t = b ≫ ℓ := ht
  refine ⟨t, ?_, fun t' ht' => ?_⟩
  · -- at an accepted finite `g` the value is the label of `g`
    have : IsRegularEpi (pullback.fst r q) := inferInstance
    refine (cancel_epi (pullback.fst r q)).mp ?_
    have k := pull_rel (pullback.snd r q)
    rw [← pullback.condition] at k
    change _ ≫ r ≫ t = _ ≫ ℓ
    rw [pullback.condition_assoc, ht, ← Category.assoc]
    refine single _ _ (pullback.fst r q ≫ r) k.1 ?_ k.2 ?_
    · rw [β.restrict_fst sq]; exact X.refl _
    · exact (β.restrict_snd sq _).symm
  · -- a clock is determined by its values at finite elements
    refine (cancel_epi q).mp ?_
    rw [ht, ← ht', ← Category.assoc]
    refine (β.clock_eq_of_relates hM hm t' ?_ ?_).symm
    · rw [β.restrict_fst sq]; exact h₁
    · rw [β.restrict_snd sq]; exact h₂

/-- **Restriction and extension are inverse**, in every parameter: the clocks on `A` are the
labellings of the accepted finite elements which agree on compatible pairs. -/
def clockEquiv : (A ⟶ 𝒩.N) ≃ {ℓ : B ⟶ 𝒩.N // β.AgreesOnCompatible s ℓ} :=
  Equiv.ofBijective (fun t => ⟨r ≫ t, β.restrict_agrees hM hm sq t⟩)
    ⟨fun t t' h => (β.existsUnique_clock hM hm sq (β.restrict_agrees hM hm sq t')).unique
      (congrArg Subtype.val h) rfl, fun ℓ => by
      obtain ⟨t, ht, -⟩ := β.existsUnique_clock hM hm sq ℓ.property
      exact ⟨t, Subtype.ext ht⟩⟩

@[simp] theorem clockEquiv_apply (t : A ⟶ 𝒩.N) :
    (β.clockEquiv hM hm sq t : B ⟶ 𝒩.N) = r ≫ t := rfl

end Restriction

/-! ## The objects `N^U` and `N^S` -/

omit [Regular C] [MonoidalClosed C] in
instance {A : C} (U : Subobject A) (Γ : C) : Mono (U.arrow ▷ Γ) := ⟨fun a b h => by
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _) h
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at h₁ h₂
  exact CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono U.arrow).mp (by
    simpa only [Category.assoc] using h₁)) h₂⟩

omit [MonoidalClosed C] in
/-- A `Σ`-classified domain with a parameter added is `Σ`-classified. -/
theorem admissible_whisker {A : C} (U : Subobject A) (hU : Admissible ρ σ U) (Γ : C) :
    Admissible ρ σ (Subobject.mk (U.arrow ▷ Γ)) := by
  refine admissible_of_holds_iff (admissible_pullback ρ σ (fst A Γ) hU) fun T x => ?_
  refine (holds_pull _ _ _).trans ?_
  rw [Subobject.mk_factors_iff]
  constructor
  · intro h
    exact ⟨lift (U.factorThru _ h) (x ≫ snd _ _), (lift_whiskerRight _ _ _).trans (by
      rw [Subobject.factorThru_arrow]; exact AbstractBasis.lift_comp_fst_snd x)⟩
  · rintro ⟨a, ha⟩
    have ha : a ≫ U.arrow ▷ Γ = x := ha
    rw [← ha, Category.assoc, whiskerRight_fst, ← Category.assoc]
    exact Subobject.factors_comp_arrow _

section Objects

variable (U : Subobject X.carrier)

/-- The accepted finite elements `S = {g : K_X | ↓g ∈ U}`. -/
def accepted : Subobject β.gens.carrier := pull β.basic.arrow U

theorem factors_accepted (g : T ⟶ β.gens.carrier) :
    (β.accepted U).Factors g ↔ U.Factors (g ≫ β.basic.arrow) := holds_pull _ _ _

/-- An accepted finite element, as an element of `U`. -/
def acceptedMap : (β.accepted U : C) ⟶ (U : C) := Subobject.pullbackπ β.basic.arrow U

theorem isPullback_accepted (Γ : C) : IsPullback (β.acceptedMap U ▷ Γ) ((β.accepted U).arrow ▷ Γ)
    (U.arrow ▷ Γ) (β.basic.arrow ▷ Γ) := by
  have sq := Subobject.isPullback β.basic.arrow U
  refine ⟨⟨by rw [← comp_whiskerRight, ← comp_whiskerRight]; exact congrArg (· ▷ Γ) sq.w⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c => lift (sq.lift (c.fst ≫ fst _ _) (c.snd ≫ fst _ _) ?_)
      (c.snd ≫ snd _ _)) (fun c => ?_) (fun c => ?_) (fun c l h₁ h₂ => ?_)⟩⟩
  · have k := congrArg (· ≫ fst _ _) c.condition
    simpa only [Category.assoc, whiskerRight_fst] using k
  · have k := congrArg (· ≫ snd _ _) c.condition
    simp only [Category.assoc, whiskerRight_snd] at k
    rw [lift_whiskerRight]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ((lift_snd _ _).trans k.symm)
    exact (lift_fst _ _).trans (sq.lift_fst _ _ _)
  · rw [lift_whiskerRight]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (lift_snd _ _)
    exact (lift_fst _ _).trans (sq.lift_snd _ _ _)
  · refine CartesianMonoidalCategory.hom_ext _ _ (sq.hom_ext ?_ ?_) ?_
    · rw [lift_fst, sq.lift_fst, ← h₁, Category.assoc, Category.assoc, whiskerRight_fst]; rfl
    · rw [lift_fst, sq.lift_snd, ← h₂, Category.assoc, Category.assoc, whiskerRight_fst]; rfl
    · rw [lift_snd, ← h₂, Category.assoc, whiskerRight_snd]

/-- **Restriction to finite elements**, `N^U → N^S`. -/
def restriction : (ihom (U : C)).obj 𝒩.N ⟶ (ihom (β.accepted U : C)).obj 𝒩.N :=
  (MonoidalClosed.pre (β.acceptedMap U)).app 𝒩.N

theorem uncurry_restriction (a : T ⟶ (ihom (U : C)).obj 𝒩.N) :
    MonoidalClosed.uncurry (a ≫ β.restriction U) =
      β.acceptedMap U ▷ T ≫ MonoidalClosed.uncurry a := by
  rw [MonoidalClosed.uncurry_natural_left, restriction, MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_eq, whisker_exchange_assoc]

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩) (hU : Admissible ρ σ U)

include hM hU in
/-- Restriction to finite elements is a monomorphism. -/
theorem mono_restriction : Mono (β.restriction U) := ⟨fun {T} a a' h =>
  MonoidalClosed.uncurry_injective ((β.clockEquiv hM (admissible_whisker U hU T)
    (β.isPullback_accepted U T)).injective (Subtype.ext (by
      rw [clockEquiv_apply, clockEquiv_apply, ← uncurry_restriction, ← uncurry_restriction, h])))⟩

include hM hU in
/-- **Theorem 36.15 for the objects of maps**: an element of `N^S`, in any context, is the
restriction of an element of `N^U` exactly when it agrees on compatible pairs. -/
theorem factors_restriction (a : T ⟶ (ihom (β.accepted U : C)).obj 𝒩.N) :
    (∃ t : T ⟶ (ihom (U : C)).obj 𝒩.N, t ≫ β.restriction U = a) ↔
      β.AgreesOnCompatible ((β.accepted U).arrow ▷ T) (MonoidalClosed.uncurry a) := by
  have hm := admissible_whisker U hU T
  have sq := β.isPullback_accepted U T
  constructor
  · rintro ⟨t, rfl⟩
    rw [uncurry_restriction]
    exact β.restrict_agrees hM hm sq _
  · intro h
    obtain ⟨t, ht, -⟩ := β.existsUnique_clock hM hm sq h
    refine ⟨MonoidalClosed.curry t, MonoidalClosed.uncurry_injective ?_⟩
    rw [uncurry_restriction, MonoidalClosed.uncurry_curry, ht]

omit [HasFiniteCoproducts C] in
/-- Agreement on compatible pairs, for the values of an element of `N^S`. -/
theorem agreesOnCompatible_iff (a : T ⟶ (ihom (β.accepted U : C)).obj 𝒩.N) :
    β.AgreesOnCompatible ((β.accepted U).arrow ▷ T) (MonoidalClosed.uncurry a) ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (g g' : S ⟶ (β.accepted U : C)),
        β.Compatible (g ≫ (β.accepted U).arrow) (g' ≫ (β.accepted U).arrow) →
          FunctionValue.app (e ≫ a) g = FunctionValue.app (e ≫ a) g' := by
  have hv : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ (β.accepted U : C)),
      lift g e ≫ MonoidalClosed.uncurry a = FunctionValue.app (e ≫ a) g := fun e g => by
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, FunctionValue.app]
  constructor
  · intro h S e g g' hc
    rw [← hv, ← hv]
    refine h _ _ (by simp) ?_
    simpa only [whiskerRight_fst, lift_fst_assoc] using hc
  · intro h S b b' hγ hc
    obtain ⟨g, e, rfl⟩ : ∃ (g : S ⟶ (β.accepted U : C)) (e : S ⟶ T), b = lift g e :=
      ⟨_, _, (AbstractBasis.lift_comp_fst_snd b).symm⟩
    obtain ⟨g', e', rfl⟩ : ∃ (g : S ⟶ (β.accepted U : C)) (e : S ⟶ T), b' = lift g e :=
      ⟨_, _, (AbstractBasis.lift_comp_fst_snd b').symm⟩
    simp only [whiskerRight_snd, lift_snd, whiskerRight_fst, lift_fst_assoc] at hγ hc
    subst hγ
    rw [hv, hv]
    exact h e g g' hc

end Objects

/-! ## Total support -/

section Total

variable (hM : ModelPrinciples ρ σ 𝒩)

include hM in
/-- **A clock defined on all of `X` is constant**: its value at `(x, γ)` is its value at the least
element. -/
theorem clock_total (t : X.carrier ⊗ Γ ⟶ 𝒩.N) :
    t = snd _ _ ≫ lift (toUnit Γ ≫ β.leastPoint) (𝟙 Γ) ≫ t := by
  have hm : Admissible ρ σ (Subobject.mk (𝟙 (X.carrier ⊗ Γ))) := by
    rw [← Subobject.top_eq_id]
    exact hM.dominance.total _
  have k := β.clock_eq_of_relates hM hm t
    (a := snd _ _ ≫ lift (toUnit Γ ≫ β.leastPoint) (𝟙 Γ)) (a' := 𝟙 _) (by
      simp only [Category.id_comp, Category.assoc, lift_fst]
      rw [comp_toUnit_assoc]
      exact β.leastPoint_le _) (by simp)
  rw [Category.id_comp, Category.assoc] at k
  exact k.symm

/-- The constant clocks, `N → N^X`. -/
def constantClock (X : OmegaCat ρ) (𝒩 : NumeralObject C) : 𝒩.N ⟶ (ihom X.carrier).obj 𝒩.N :=
  MonoidalClosed.curry (snd _ _)

include β hM in
/-- **The constants are an isomorphism `N ≅ N^X`.** -/
theorem isIso_constantClock : IsIso (constantClock X 𝒩) := by
  refine ⟨lift (toUnit _ ≫ β.leastPoint) (𝟙 _) ≫ (ihom.ev X.carrier).app 𝒩.N, ?_, ?_⟩
  · rw [comp_lift_assoc, Category.comp_id, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (toUnit _), ← FunctionValue.app,
      ← Category.id_comp (constantClock X 𝒩), constantClock,
      ← FunctionValue.lam, FunctionValue.app_lam, lift_snd]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, constantClock, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd]
    have k := β.clock_total hM (MonoidalClosed.uncurry (𝟙 ((ihom X.carrier).obj 𝒩.N)))
    rw [k, MonoidalClosed.uncurry_id_eq_ev]

end Total

end ComputationBasis

/-! ## The object `P` of partial functions -/

namespace ModelPrinciples

variable (hM : ModelPrinciples ρ σ 𝒩)

/-- **Two finite graphs are compatible exactly when their union is a partial graph.** -/
theorem compatible_graphs_iff (g g' : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    (ComputationBasis.ofShape hM .graphs).Compatible g g' ↔ FiniteGraph.IsFunctional ρ 𝒩
      (lift (g ≫ FiniteGraph.code ρ 𝒩) (g' ≫ FiniteGraph.code ρ 𝒩) ≫ FinitePower.union ρ _) := by
  constructor
  · rintro ⟨V, d, hd, c, h, h'⟩ S e p q hp hq hpq
    have := hd
    have h := (FiniteGraph.relates_iff 𝒩 _ _).mp h
    have h' := (FiniteGraph.relates_iff 𝒩 _ _).mp h'
    have : IsRegularEpi (pullback.fst e d) := inferInstance
    refine (cancel_epi (pullback.fst e d)).mp ?_
    -- a member of the union belongs to the common upper bound
    have key : ∀ x : S ⟶ 𝒩.N ⊗ 𝒩.N, FinitePower.Mem ρ x (e ≫ lift (g ≫ FiniteGraph.code ρ 𝒩)
        (g' ≫ FiniteGraph.code ρ 𝒩) ≫ FinitePower.union ρ _) →
        FinitePower.Mem ρ (pullback.fst e d ≫ x)
          (pullback.snd e d ≫ c ≫ FiniteGraph.code ρ 𝒩) := fun x hx => by
      have hx := holds_precomp hx (pullback.fst e d)
      rw [comp_lift, pullback.condition_assoc, ← Category.assoc _ d, FinitePower.comp_union] at hx
      have k := FinitePower.mem_union_cases hx (pull (lift (pullback.fst e d ≫ x)
        (pullback.snd e d ≫ c ≫ FiniteGraph.code ρ 𝒩)) (Family.universal ρ _))
        (fun S' z hz => by
          rw [holds_pull, comp_lift]
          simpa only [Category.assoc] using h (z ≫ pullback.snd e d) (z ≫ pullback.fst e d ≫ x)
            (by simpa only [Category.assoc] using hz))
        (fun S' z hz => by
          rw [holds_pull, comp_lift]
          simpa only [Category.assoc] using h' (z ≫ pullback.snd e d) (z ≫ pullback.fst e d ≫ x)
            (by simpa only [Category.assoc] using hz))
      simpa only [holds_pull, Category.id_comp] using k
    have k := FiniteGraph.code_functional 𝒩 c (pullback.snd e d) _ _ (key p hp) (key q hq)
      (by rw [Category.assoc, Category.assoc, hpq])
    simpa only [Category.assoc] using k
  · intro h
    have hl : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
        FinitePower.Mem ρ p (e ≫ g ≫ FiniteGraph.code ρ 𝒩) → FinitePower.Mem ρ p
          (e ≫ lift (g ≫ FiniteGraph.code ρ 𝒩) (g' ≫ FiniteGraph.code ρ 𝒩) ≫
            FinitePower.union ρ _) := fun S e p hp => by
      rw [FinitePower.comp_union]
      exact FinitePower.mem_union_left _ hp
    have hr : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
        FinitePower.Mem ρ p (e ≫ g' ≫ FiniteGraph.code ρ 𝒩) → FinitePower.Mem ρ p
          (e ≫ lift (g ≫ FiniteGraph.code ρ 𝒩) (g' ≫ FiniteGraph.code ρ 𝒩) ≫
            FinitePower.union ρ _) := fun S e p hp => by
      rw [FinitePower.comp_union]
      exact FinitePower.mem_union_right _ hp
    refine Locally.here ⟨FiniteGraph.unionBelow 𝒩 g g' h hl hr, ?_, ?_⟩
    · rw [Category.id_comp]; exact FiniteGraph.le_unionBelow_left 𝒩 g g' h hl hr
    · rw [Category.id_comp]; exact FiniteGraph.le_unionBelow_right 𝒩 g g' h hl hr

variable [HasFiniteCoproducts C]

/-- **Theorem 36.15 (Rice's theorem for extensional clocks).** Let `U ⊆ P` be the domain of a
semidecision `P → Σ` and let `S` be the object of the finite graphs `g` with `↓g ∈ U`.

1. Restriction to finite graphs is a monomorphism `N^U → N^S`, and an element `a` of `N^S`, in any
   context, lies in its image exactly when `a(g) = a(g')` for all accepted finite graphs `g`, `g'`
   whose union is a partial graph.
2. A clock defined on all of `P` is constant: the constants are an isomorphism `N ≅ N^P`. -/
theorem extensional_clocks :
    (∀ {U : Subobject (FunctionObject.computation σ 𝒩 hM.dominance).carrier}, Admissible ρ σ U →
      Mono ((ComputationBasis.ofShape hM .graphs).restriction U) ∧
      ∀ ⦃T : C⦄ (a : T ⟶
          (ihom ((ComputationBasis.ofShape hM .graphs).accepted U : C)).obj 𝒩.N),
        (∃ t, t ≫ (ComputationBasis.ofShape hM .graphs).restriction U = a) ↔
          ∀ ⦃S : C⦄ (e : S ⟶ T)
            (g g' : S ⟶ ((ComputationBasis.ofShape hM .graphs).accepted U : C)),
            FiniteGraph.IsFunctional ρ 𝒩
              (lift ((g ≫ Subobject.arrow _) ≫ FiniteGraph.code ρ 𝒩)
                ((g' ≫ Subobject.arrow _) ≫ FiniteGraph.code ρ 𝒩) ≫ FinitePower.union ρ _) →
            FunctionValue.app (e ≫ a) g = FunctionValue.app (e ≫ a) g') ∧
    IsIso (ComputationBasis.constantClock (FunctionObject.computation σ 𝒩 hM.dominance) 𝒩) := by
  let β := ComputationBasis.ofShape hM .graphs
  refine ⟨fun {U} hU => ⟨β.mono_restriction U hM hU, fun T a => ?_⟩, β.isIso_constantClock hM⟩
  rw [β.factors_restriction U hM hU, β.agreesOnCompatible_iff]
  exact forall_congr' fun S => forall_congr' fun e => forall_congr' fun g => forall_congr' fun g' =>
    imp_congr_left (hM.compatible_graphs_iff _ _)

end ModelPrinciples

end EffectiveDomainTheory
