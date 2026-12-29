import EffectiveDomainTheory.PartialFunctions.Guarded.ComputationShapes

/-!
# Bases of finite data and the finite witness test on prefixes (§36.4)

A computation object `X` is presented by its generating poset `K_X`: an order isomorphism
`JΣ K_X ≅ X`, where `K_X` has a uniform enumeration, decidable order and a least element. All that
the timed theorems of §36.4 use about `X` is recorded in `ComputationBasis σ 𝒩 X`.

* `ComputationBasis.basic : K_X → X` and `ComputationBasis.incl : X → X^all = F K_X`, with
  `ComputationBasis.basic_relates : b ≤ x ⇔ b ∈ x` and `ComputationBasis.relates_iff`: the elements
  of `X` are ordered by their basic parts.
* `ComputationBasis.exists_of_admissible`: a `Σ`-classified ideal of `K_X` is a point of `X`.
* `ComputationBasis.ofShape`: the finite products of `P`, `W`, `Σ` and `1`.
* `ModelPrinciples.admitted_test`: **the finite witness argument of Theorem 36.3 for an enumerated
  poset with decidable order**, which need not have a least element: a `Σ`-predicate `u` on `JΣ B`
  satisfies `u(I) ⇔ ∃ g ∈ I. u(↓g)`.
* `ComputationBasis.prefix_test`: the same for the prefixes `C_n X`, uniformly in `n`, with the
  basic prefixes `C_n K_X`.
* `ComputationBasis.basicBelow_admissible`: **`g ≤ x_{≤n}` is a uniformly semidecidable test** for
  `g ∈ C_n K_X` and `x_{≤n} ∈ C_n X`.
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
variable {S T Γ : C} {𝒩 : NumeralObject C}

/-! ## The finite witness test for an enumerated poset -/

namespace ModelPrinciples

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩) {B : OmegaCat ρ}
include hM

/-- **The finite witness test** on the admitted ideals of an enumerated poset with decidable order:
`u(I) ⇔ ∃ g ∈ I. u(↓g)` for every `Σ`-predicate `u`, with parameters. -/
theorem admitted_test (hν : ∃ ν : 𝒩.N ⟶ B.carrier, IsRegularEpi ν) (sep : B.IsSeparated)
    (hle : Truth.IsDecidable ρ B.matrix)
    {U : Subobject (((Admitted.submonad ρ σ).obj B).carrier ⊗ Γ)} (hU : Admissible ρ σ U)
    (I : T ⟶ ((Admitted.submonad ρ σ).obj B).carrier) (γ : T ⟶ Γ) :
    U.Factors (lift I γ) ↔ Locally T (fun S e => ∃ g : S ⟶ B.carrier,
      (Admitted.submonad ρ σ).Mem B g (e ≫ I) ∧
        U.Factors (lift (g ≫ ((Admitted.submonad ρ σ).unit B).arrow) (e ≫ γ))) := by
  obtain ⟨ν, hν⟩ := hν
  have hX := Admitted.isOmegaCpo hM.overt B
  constructor
  · intro h
    refine (hM.exists_principal_chain ν hle (isDecidable_graph_of_order sep hle) I).bind
      fun S e ⟨a, ha, hmem, hs⟩ => ?_
    have hm : 𝒩.IsIncreasing ((Admitted.submonad ρ σ).obj B)
        (a ≫ ((Admitted.submonad ρ σ).unit B).arrow) := ha.map _
    have h' : U.Factors (lift (e ≫ I) (e ≫ γ)) := by
      rw [← comp_lift]
      exact holds_precomp h e
    refine ((hM.sigma_sup_iff hX hU hm hs (e ≫ γ)).mp h').map fun V d ⟨n, hn⟩ =>
      ⟨lift n d ≫ a, ?_, by simpa only [Category.assoc] using hn⟩
    have k := (hmem (lift n d ≫ a) d).mpr
      (Locally.here ⟨n, by rw [Category.id_comp, Category.id_comp]; exact B.refl _⟩)
    simpa only [Category.assoc] using k
  · rintro ⟨S, q, hq, g, hg, hU'⟩
    refine holds_of_cover q ?_
    rw [comp_lift]
    exact hM.sigma_upper hX hU (((Admitted.submonad ρ σ).unit_relates B g _).mpr hg) _ hU'

end ModelPrinciples

/-! ## Bases of finite data -/

variable (σ 𝒩) in
/-- **A presentation of an order `X` by finite data**: a generating poset `K_X` with a uniform
enumeration, decidable order and a least element, and an isomorphism `JΣ K_X ≅ X`. -/
structure ComputationBasis (X : OmegaCat ρ) where
  /-- The generating poset `K_X`. -/
  gens : OmegaCat ρ
  /-- It is enumerated, separated and decidable, with a least element. -/
  data : 𝒩.IsFiniteData gens
  /-- `X` consists of the admitted ideals of `K_X`. -/
  iso : (Admitted.submonad ρ σ).obj gens ≅ X

namespace ComputationBasis

/-- **The computation objects**: finite products of `P`, `W`, `Σ` and `1`. -/
def ofShape (hM : ModelPrinciples ρ σ 𝒩) (s : ComputationShape) :
    ComputationBasis σ 𝒩 (computationObject 𝒩 hM.dominance s) :=
  ⟨generators ρ 𝒩 s, 𝒩.isFiniteData_generators ρ s, computationIso hM s⟩

/-- The admitted ideals of finite data. -/
def free {K : OmegaCat ρ} (hK : 𝒩.IsFiniteData K) :
    ComputationBasis σ 𝒩 ((Admitted.submonad ρ σ).obj K) := ⟨K, hK, Iso.refl _⟩

variable {X Y : OmegaCat ρ} (β : ComputationBasis σ 𝒩 X) (β' : ComputationBasis σ 𝒩 Y)

/-- The product of two presentations. -/
def prod : ComputationBasis σ 𝒩 (X.product Y) :=
  ⟨β.gens.product β'.gens, β.data.prod β'.data,
    Admitted.productIso ρ σ _ _ ≪≫ productCongr β.iso β'.iso⟩

/-- The least generator. -/
def least : 𝟙_ C ⟶ β.gens.carrier := β.data.pointed.choose

theorem least_le ⦃T : C⦄ (a : T ⟶ β.gens.carrier) :
    β.gens.relates (toUnit T ≫ β.least) a := β.data.pointed.choose_spec a

/-- The basic elements `K_X → X`. -/
def basic : β.gens ⟶ X := (Admitted.submonad ρ σ).unit β.gens ≫ β.iso.hom

/-- The semantic completion `X^all = F K_X`. -/
abbrev all : OmegaCat ρ := Ideal.obj β.gens

/-- The inclusion `X → X^all`. -/
def incl : X ⟶ β.all := β.iso.inv ≫ (Admitted.submonad ρ σ).incl β.gens

@[reassoc (attr := simp)] theorem basic_incl : β.basic ≫ β.incl = Ideal.yoneda β.gens := by
  rw [basic, incl, Category.assoc, Iso.hom_inv_id_assoc, IdealSubmonad.unit_incl]

@[reassoc (attr := simp)] theorem basic_incl_arrow :
    β.basic.arrow ≫ β.incl.arrow = (Ideal.yoneda β.gens).arrow :=
  congrArg OmegaFunctor.arrow β.basic_incl

/-- The order of `X` is inclusion of ideals. -/
theorem incl_relates (x y : T ⟶ X.carrier) :
    β.all.relates (x ≫ β.incl.arrow) (y ≫ β.incl.arrow) ↔ X.relates x y := by
  refine Iff.trans ?_ (OmegaCat.relates_iso β.iso x y).symm
  refine Iff.trans ?_ (OmegaCat.induced_relates ..).symm
  rw [Category.assoc, Category.assoc]
  exact Iff.rfl

include β in
theorem separated : X.IsSeparated := fun T x y h h' => by
  have k : x ≫ β.incl.arrow = y ≫ β.incl.arrow :=
    Ideal.separated β.gens ((β.incl_relates x y).mpr h) ((β.incl_relates y x).mpr h')
  have e : ∀ z : T ⟶ X.carrier, z ≫ β.incl.arrow =
      (z ≫ β.iso.inv.arrow) ≫ ((Admitted.submonad ρ σ).locus β.gens).arrow := fun z =>
    (Category.assoc ..).symm
  rw [e, e] at k
  have k' := (cancel_mono _).mp k
  have i : β.iso.inv.arrow ≫ β.iso.hom.arrow = 𝟙 _ :=
    congrArg OmegaFunctor.arrow β.iso.inv_hom_id
  have k'' := congrArg (· ≫ β.iso.hom.arrow) k'
  simpa only [Category.assoc, i, Category.comp_id] using k''

/-- `b ≤ x` is membership of `b` in the ideal `x`. -/
theorem basic_relates (b : T ⟶ β.gens.carrier) (x : T ⟶ X.carrier) :
    X.relates (b ≫ β.basic.arrow) x ↔ Ideal.Mem β.gens b (x ≫ β.incl.arrow) := by
  rw [← β.incl_relates, Category.assoc, basic_incl_arrow, Ideal.yoneda_relates]

theorem basic_fullyFaithful (a b : T ⟶ β.gens.carrier) :
    X.relates (a ≫ β.basic.arrow) (b ≫ β.basic.arrow) ↔ β.gens.relates a b := by
  rw [basic_relates, Category.assoc, basic_incl_arrow, Ideal.mem_yoneda]

/-- **The elements of `X` are ordered by their basic parts.** -/
theorem relates_iff (x y : T ⟶ X.carrier) : X.relates x y ↔
    ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ β.gens.carrier),
      X.relates (b ≫ β.basic.arrow) (e ≫ x) → X.relates (b ≫ β.basic.arrow) (e ≫ y) := by
  rw [← β.incl_relates, Ideal.relates_iff]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun b => ?_
  rw [basic_relates, basic_relates, Category.assoc, Category.assoc]

theorem ext {x y : T ⟶ X.carrier} (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ β.gens.carrier),
    X.relates (b ≫ β.basic.arrow) (e ≫ x) ↔ X.relates (b ≫ β.basic.arrow) (e ≫ y)) : x = y :=
  β.separated ((β.relates_iff x y).mpr fun _ e b => (h e b).mp)
    ((β.relates_iff y x).mpr fun _ e b => (h e b).mpr)

theorem isSemidecidableBasis (hM : ModelPrinciples ρ σ 𝒩) : IsSemidecidableBasis σ β.gens :=
  hM.isSemidecidableBasis_of_data β.data

/-- **A `Σ`-classified ideal of generators is a point of `X`.** -/
theorem exists_of_admissible (hM : ModelPrinciples ρ σ 𝒩) (F : Subobject (β.gens.carrier ⊗ Γ))
    (hF : Ideal.IsIdeal β.gens F) (hσ : Admissible ρ σ F) :
    ∃ x : Γ ⟶ X.carrier, x ≫ β.incl.arrow = Ideal.encode β.gens F hF := by
  have h : (Admitted.locus σ β.gens).Factors (Ideal.encode β.gens F hF) := by
    refine (Admitted.factors_locus_iff hM.dominance (β.isSemidecidableBasis hM) _).mpr
      (admissible_of_holds_iff hσ fun T x => ?_)
    have k := Ideal.mem_encode β.gens F hF (x ≫ fst _ _) (x ≫ snd _ _)
    rw [Family.Holds, ← comp_lift, lift_fst_snd, Category.comp_id] at k
    refine k.symm.trans (Iff.trans ?_ (holds_pull ..).symm)
    exact iff_of_eq (congrArg (Ideal.family β.gens).Factors (CartesianMonoidalCategory.hom_ext _ _
      (by simp) (by simp)))
  refine ⟨(Admitted.locus σ β.gens).factorThru _ h ≫ β.iso.hom.arrow, ?_⟩
  have i : β.iso.hom.arrow ≫ β.iso.inv.arrow = 𝟙 _ :=
    congrArg OmegaFunctor.arrow β.iso.hom_inv_id
  have k : β.incl.arrow = β.iso.inv.arrow ≫ (Admitted.locus σ β.gens).arrow := rfl
  rw [k, Category.assoc, ← Category.assoc β.iso.hom.arrow, i, Category.id_comp,
    Subobject.factorThru_arrow]

/-! ## Basic prefixes -/

section Prefixes

variable (hM : ModelPrinciples ρ σ 𝒩)

/-- `C_n X ≅ JΣ (C_n K_X)`, uniformly in `n` (Lemma 36.8). -/
def prefixIso : 𝒩.prefixOrder X ≅ (Admitted.submonad ρ σ).obj (𝒩.prefixOrder β.gens) :=
  𝒩.mapPrefixIso β.iso.symm ≪≫ admittedPrefixesIso hM β.data β.least_le

/-- The basic prefixes are the principal ideals. -/
theorem basic_prefixIso : 𝒩.mapPrefix β.basic ≫ (β.prefixIso hM).hom =
    (Admitted.submonad ρ σ).unit (𝒩.prefixOrder β.gens) := by
  have h : β.basic ≫ β.iso.symm.hom = (Admitted.submonad ρ σ).unit β.gens := by
    rw [basic, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [prefixIso, Iso.trans_hom, mapPrefixIso_hom, ← Category.assoc, ← mapPrefix_comp, h,
    admittedPrefixesIso_hom, mapPrefix_unit_admittedPrefix hM β.data β.least_le]

/-- `ĝ ≤ w` is membership of the finite prefix `g` in the ideal of `w`. -/
theorem basicPrefix_relates (g : T ⟶ 𝒩.Prefix β.gens) (w : T ⟶ 𝒩.Prefix X) :
    (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) w ↔
      (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder β.gens) g
        (w ≫ (β.prefixIso hM).hom.arrow) := by
  have h : 𝒩.mapPrefixArrow β.basic ≫ (β.prefixIso hM).hom.arrow =
      ((Admitted.submonad ρ σ).unit (𝒩.prefixOrder β.gens)).arrow :=
    congrArg OmegaFunctor.arrow (β.basic_prefixIso hM)
  rw [OmegaCat.relates_iso (β.prefixIso hM).symm, Iso.symm_inv, Category.assoc, h]
  exact IdealSubmonad.unit_relates ..

omit hM in
/-- `ĝ ≤ w` is `g_i ≤ w_i` for all `i`. -/
theorem basicPrefix_relates_iff (g : T ⟶ 𝒩.Prefix β.gens) (w : T ⟶ 𝒩.Prefix X) :
    (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) w ↔
      g ≫ 𝒩.len β.gens = w ≫ 𝒩.len X ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
        X.relates (entry (e ≫ g) i ≫ β.basic.arrow) (entry (e ≫ w) i) := by
  rw [prefixOrder_relates, Category.assoc, mapPrefixArrow_len]
  refine and_congr_right fun _ => forall_congr' fun S => forall_congr' fun e =>
    forall_congr' fun i => ?_
  rw [← Category.assoc, entry_mapPrefix]

omit hM in
theorem basicPrefix_fullyFaithful (g g' : T ⟶ 𝒩.Prefix β.gens) :
    (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (g' ≫ 𝒩.mapPrefixArrow β.basic) ↔
      (𝒩.prefixOrder β.gens).relates g g' :=
  ⟨mapPrefix_reflects β.basic fun _ x y => (β.basic_fullyFaithful x y).mp,
    mapPrefix_relates β.basic⟩

include hM in
/-- **The order of prefixes is determined by the basic prefixes below.** -/
theorem prefix_le_iff (w w' : T ⟶ 𝒩.Prefix X) : (𝒩.prefixOrder X).relates w w' ↔
    ∀ ⦃S : C⦄ (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix β.gens),
      (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) →
        (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w') := by
  refine ⟨fun h S e g hg => (𝒩.prefixOrder X).trans hg ((𝒩.prefixOrder X).reindex e h),
    fun h => ?_⟩
  rw [OmegaCat.relates_iso (β.prefixIso hM).symm, Iso.symm_inv, IdealSubmonad.relates_iff]
  intro S e g hg
  rw [← Category.assoc] at hg ⊢
  exact (β.basicPrefix_relates hM g _).mp (h e g ((β.basicPrefix_relates hM g _).mpr hg))

variable (σ) in
/-- The test `ĝ ≤ w`, in the variables `g ∈ C_n K_X` and `w ∈ C_n X`. -/
def basicBelow : Subobject (𝒩.Prefix β.gens ⊗ 𝒩.Prefix X) :=
  pull (lift (fst _ _ ≫ 𝒩.mapPrefixArrow β.basic) (snd _ _)) (𝒩.prefixOrder X).matrix

omit hM in
theorem holds_basicBelow (g : T ⟶ 𝒩.Prefix β.gens) (w : T ⟶ 𝒩.Prefix X) :
    β.basicBelow.Factors (lift g w) ↔
      (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) w := by
  rw [basicBelow, holds_pull, comp_lift, lift_fst_assoc, lift_snd]

include hM in
/-- **`g ≤ x_{≤n}` is a uniformly semidecidable test.** -/
theorem basicBelow_admissible : Admissible ρ σ β.basicBelow :=
  let t : 𝒩.Prefix X ⟶ ((Admitted.submonad ρ σ).obj (𝒩.prefixOrder β.gens)).carrier :=
    (β.prefixIso hM).hom.arrow
  admissible_of_holds_iff (admissible_pullback ρ σ
      (lift (fst (𝒩.Prefix β.gens) (𝒩.Prefix X)) (snd _ _ ≫ t))
      (membership_admissible hM.dominance (isSemidecidableBasis_prefixOrder hM β.data)))
    fun T x => by
      have e : x = lift (x ≫ fst _ _) (x ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      rw [e, holds_basicBelow, β.basicPrefix_relates hM]
      refine (holds_pull ..).trans ?_
      rw [comp_lift, lift_fst, lift_snd_assoc]
      exact holds_membership ..

include β hM in
/-- The prefixes have suprema of increasing sequences. -/
theorem isOmegaCpo_prefixOrder : 𝒩.IsOmegaCpo (𝒩.prefixOrder X) :=
  (Admitted.isOmegaCpo hM.overt _).of_iso (β.prefixIso hM).symm

variable [HasFiniteCoproducts C]

include β hM in
/-- `Σ`-predicates on prefixes are upper. -/
theorem prefix_upper {U : Subobject (𝒩.Prefix X ⊗ Γ)} (hU : Admissible ρ σ U)
    {w w' : T ⟶ 𝒩.Prefix X} (h : (𝒩.prefixOrder X).relates w w') (γ : T ⟶ Γ)
    (hw : U.Factors (lift w γ)) : U.Factors (lift w' γ) :=
  hM.sigma_upper (β.isOmegaCpo_prefixOrder hM) (X := 𝒩.prefixOrder X) hU h γ hw

include hM in
/-- **The finite witness test on prefixes**: a `Σ`-predicate `u` on `C_n X` satisfies
`u(w) ⇔ ∃ g : C_n K_X. ĝ ≤ w ∧ u(ĝ)`, uniformly in `n` and in parameters. -/
theorem prefix_test {U : Subobject (𝒩.Prefix X ⊗ Γ)} (hU : Admissible ρ σ U)
    (w : T ⟶ 𝒩.Prefix X) (γ : T ⟶ Γ) :
    U.Factors (lift w γ) ↔ Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix β.gens,
      (𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
        U.Factors (lift (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ γ)) := by
  let θ := β.prefixIso hM
  have h₁ : θ.hom.arrow ≫ θ.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow θ.hom_inv_id
  have h₂ : ((Admitted.submonad ρ σ).unit (𝒩.prefixOrder β.gens)).arrow ≫ θ.inv.arrow =
      𝒩.mapPrefixArrow β.basic := by
    have k : 𝒩.mapPrefixArrow β.basic ≫ θ.hom.arrow =
        ((Admitted.submonad ρ σ).unit (𝒩.prefixOrder β.gens)).arrow :=
      congrArg OmegaFunctor.arrow (β.basic_prefixIso hM)
    rw [← k]
    exact (Category.assoc ..).trans ((congrArg (𝒩.mapPrefixArrow β.basic ≫ ·) h₁).trans
      (Category.comp_id (𝒩.mapPrefixArrow β.basic)))
  have h₃ : (w ≫ θ.hom.arrow) ≫ θ.inv.arrow = w :=
    (Category.assoc ..).trans ((congrArg (w ≫ ·) h₁).trans (Category.comp_id w))
  let U' : Subobject (((Admitted.submonad ρ σ).obj (𝒩.prefixOrder β.gens)).carrier ⊗ Γ) :=
    pull (lift (fst _ _ ≫ θ.inv.arrow) (snd _ _)) U
  have hU' : Admissible ρ σ U' := admissible_pullback ρ σ _ hU
  have key : ∀ {S : C} (I : S ⟶ _) (c : S ⟶ Γ),
      U'.Factors (lift I c) ↔ U.Factors (lift (I ≫ θ.inv.arrow) c) := fun I c => by
    rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd]
  obtain ⟨ν, hν⟩ := β.data.enumerated
  have k := hM.admitted_test (B := 𝒩.prefixOrder β.gens)
    ⟨enumeratePrefix β.data.decidable β.least_le ν, inferInstance⟩
    (prefixOrder_separated β.data.separated) (isDecidable_prefixOrder β.data.decidable)
    hU' (w ≫ θ.hom.arrow) γ
  rw [key, h₃] at k
  have c : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix β.gens),
      ((Admitted.submonad ρ σ).Mem (𝒩.prefixOrder β.gens) g (e ≫ w ≫ θ.hom.arrow) ∧
        U'.Factors (lift (g ≫ ((Admitted.submonad ρ σ).unit (𝒩.prefixOrder β.gens)).arrow)
          (e ≫ γ))) ↔
      ((𝒩.prefixOrder X).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ w) ∧
        U.Factors (lift (g ≫ 𝒩.mapPrefixArrow β.basic) (e ≫ γ))) := fun e g => by
    refine and_congr ?_ ?_
    · rw [β.basicPrefix_relates hM, Category.assoc]
    · rw [key, Category.assoc, h₂]
  exact k.trans ⟨fun h => h.map fun S e ⟨g, hg⟩ => ⟨g, (c e g).mp hg⟩,
    fun h => h.map fun S e ⟨g, hg⟩ => ⟨g, (c e g).mpr hg⟩⟩

end Prefixes

end ComputationBasis

end EffectiveDomainTheory
