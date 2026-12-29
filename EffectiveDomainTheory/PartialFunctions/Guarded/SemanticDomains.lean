import EffectiveDomainTheory.PartialFunctions.Guarded.StageZero
import EffectiveDomainTheory.PartialFunctions.Recursion.PointedRecursion
import EffectiveDomainTheory.PartialFunctions.AutomaticExtension
import EffectiveDomainTheory.DomainTheory.GlobalEffectivePoints

/-!
# The semantic completions as effectively pointed dcpos (§36.4–36.5)

Let `X` be a computation object with generating poset `K_X`. Its semantic completion
`X^all = F K_X` is the underlying order of the effective domain `FΣ K_X`, whose least element is
the principal ideal of the least generator.

* `ComputationBasis.domain`: `X^all` as an object of the traced category `C⊥` of Theorem 34.4.
* `ComputationBasis.toDomain`: the identification of the ideals of `K_X` with its elements.
* `ComputationBasis.effective_apply`: **an effective map which restricts to `G : X → Y` is the
  extension `Ĝ` of `G` at stage zero.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis OmegaFunctor
open NumeralObject InverseDiagram ObservedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z Γ : C} {𝒩 : NumeralObject C} {X Y D : OmegaCat ρ}

/-- An effective map is determined by its underlying arrow. -/
theorem ObservedDcpo.hom_ext_arr {D E : ObservedDcpo ρ σ} {f g : D ⟶ E} (h : arr f = arr g) :
    f = g :=
  ObservedDcpo.Hom.ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext h))

/-! ## Products of ideal domains -/

section Products

variable (hM : ModelPrinciples ρ σ 𝒩) {K L : OmegaCat ρ}

/-- For algebraic presentations the product rows are the principal ideals. -/
theorem prodR_algebraic (K L : OmegaCat ρ) :
    (algebraic ρ K).prodR (algebraic ρ L) = Ideal.yoneda (K.product L) := by
  refine OmegaFunctor.ext (Ideal.ext _ fun S e p => ?_)
  have k₁ := (algebraic ρ K).mem_prodRows (algebraic ρ L) p e
  have k₂ := Ideal.mem_yoneda (K.product L) p e
  refine k₁.trans (Iff.trans ?_ k₂.symm)
  rw [OmegaCat.product_relates]
  exact and_congr (Ideal.mem_yoneda ..) (Ideal.mem_yoneda ..)

include hM in
private theorem exists_prodIso_rows (hK : 𝒩.IsFiniteData K) (hL : 𝒩.IsFiniteData L)
    (r : K.product L ⟶ Ideal.obj (K.product L)) (h₁ : r ≤ Ideal.yoneda (K.product L))
    (h₂ : r ≫ Ideal.extend r = r) (hr : (algebraic ρ K).prodR (algebraic ρ L) = r) :
    ∃ θ : ObservedDcpo.prod (hM.idealDomain K) (hM.idealDomain L) ≅
        (AbstractBasis.mk (K.product L) r h₁ h₂).observedCompletion hM.dominance,
      ∀ ⦃T : C⦄ (I : T ⟶ (hM.idealDomain K).dcpo.A.carrier)
        (J : T ⟶ (hM.idealDomain L).dcpo.A.carrier) (b : T ⟶ (K.product L).carrier),
        (AbstractBasis.mk (K.product L) r h₁ h₂).Mem b (lift I J ≫ arr θ.hom) ↔
          (algebraic ρ K).Mem (b ≫ fst K.carrier L.carrier) I ∧
            (algebraic ρ L).Mem (b ≫ snd K.carrier L.carrier) J := by
  subst hr
  refine ⟨(AbstractBasis.prodIso hM.dominance (hM.isEffective hK) (hM.isEffective hL)).symm,
    fun T I J b => ?_⟩
  have k := AbstractBasis.mem_pairArrow (R := algebraic ρ K) (S := algebraic ρ L) b (lift I J)
  rw [lift_fst, lift_snd] at k
  exact k

/-- **`FΣ K × FΣ L ≅ FΣ(K × L)`**, `(I, J) ↦ I × J`, for finite data (Proposition 20.3). -/
theorem ModelPrinciples.exists_prodIso (hK : 𝒩.IsFiniteData K) (hL : 𝒩.IsFiniteData L) :
    ∃ θ : ObservedDcpo.prod (hM.idealDomain K) (hM.idealDomain L) ≅ hM.idealDomain (K.product L),
      ∀ ⦃T : C⦄ (I : T ⟶ (hM.idealDomain K).dcpo.A.carrier)
        (J : T ⟶ (hM.idealDomain L).dcpo.A.carrier) (b : T ⟶ (K.product L).carrier),
        (algebraic ρ (K.product L)).Mem b (lift I J ≫ arr θ.hom) ↔
          (algebraic ρ K).Mem (b ≫ fst K.carrier L.carrier) I ∧
            (algebraic ρ L).Mem (b ≫ snd K.carrier L.carrier) J :=
  exists_prodIso_rows hM hK hL (Ideal.yoneda (K.product L)) (algebraic ρ (K.product L)).le_yoneda
    (algebraic ρ (K.product L)).idempotent (prodR_algebraic K L)

end Products

namespace ComputationBasis

variable (β : ComputationBasis σ 𝒩 X) (γ : ComputationBasis σ 𝒩 Y) (δ : ComputationBasis σ 𝒩 D)
variable (hM : ModelPrinciples ρ σ 𝒩)

/-- The identification of `X^all` with the elements of the effective domain `FΣ K_X`. -/
def toDomain : β.all.carrier ⟶ (hM.idealDomain β.gens).dcpo.A.carrier :=
  (idealRoundedIso β.gens).hom.arrow

theorem mem_toDomain (b : T ⟶ β.gens.carrier) (I : T ⟶ β.all.carrier) :
    (algebraic ρ β.gens).Mem b (I ≫ β.toDomain hM) ↔ Ideal.Mem β.gens b I := by
  have e : β.toDomain hM ≫ (algebraic ρ β.gens).locus.arrow = 𝟙 _ :=
    congrArg OmegaFunctor.arrow (idealRoundedIso β.gens).hom_inv_id
  change Ideal.Mem β.gens b ((I ≫ β.toDomain hM) ≫ (algebraic ρ β.gens).locus.arrow) ↔ _
  rw [Category.assoc, e, Category.comp_id]

theorem toDomain_basic : (Ideal.yoneda β.gens).arrow ≫ β.toDomain hM =
    (algebraic ρ β.gens).basic.arrow :=
  congrArg OmegaFunctor.arrow (algebraic ρ β.gens).yoneda_proj

/-- Elements of `FΣ K_X` are determined by their members. -/
theorem domain_ext {I J : T ⟶ (hM.idealDomain β.gens).dcpo.A.carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ β.gens.carrier),
      (algebraic ρ β.gens).Mem b (e ≫ I) ↔ (algebraic ρ β.gens).Mem b (e ≫ J)) : I = J := by
  apply (cancel_mono (algebraic ρ β.gens).locus.arrow).mp
  refine Ideal.ext _ fun S e b => ?_
  have k := h e b
  simp only [AbstractBasis.Mem, Category.assoc] at k
  exact k

/-- Every element of `FΣ K_X` is an ideal of `K_X`. -/
theorem exists_toDomain (J : T ⟶ (hM.idealDomain β.gens).dcpo.A.carrier) :
    ∃ I : T ⟶ β.all.carrier, J = I ≫ β.toDomain hM :=
  ⟨J ≫ (idealRoundedIso β.gens).inv.arrow, by
    have e : (idealRoundedIso β.gens).inv.arrow ≫ β.toDomain hM = 𝟙 _ :=
      congrArg OmegaFunctor.arrow (idealRoundedIso β.gens).inv_hom_id
    rw [Category.assoc, e]
    exact (Category.comp_id J).symm⟩

/-- The effective map `1 → FΣ K_X` at the least generator. -/
def leastMap : ObservedDcpo.terminal ⟶ hM.idealDomain β.gens :=
  (globalPointsEquiv hM.dominance (hM.idealDomain β.gens)).symm (β.least ≫ hM.principal β.data)

theorem leastMap_arrow (T : C) :
    toUnit T ≫ arr (β.leastMap hM) = (toUnit T ≫ β.least) ≫ (algebraic ρ β.gens).basic.arrow := by
  have k := globalPointsEquiv_arrow hM.dominance (hM.idealDomain β.gens) (β.leastMap hM)
  rw [leastMap, Equiv.apply_symm_apply] at k
  have k' : (β.least ≫ hM.principal β.data) ≫
      (ObservedPreorder.underlying (hM.idealDomain β.gens)).points.arrow =
        β.least ≫ (algebraic ρ β.gens).basic.arrow := by
    rw [Category.assoc, hM.principal_arrow β.data]
  have k₂ : β.least ≫ (algebraic ρ β.gens).basic.arrow =
      toUnit (𝟙_ C) ≫ arr (β.leastMap hM) := k'.symm.trans k
  rw [Category.assoc, k₂, ← Category.assoc, toUnit_unique (toUnit T ≫ toUnit (𝟙_ C)) (toUnit T)]

/-- **`X^all` as an effectively pointed dcpo**: the effective domain `FΣ K_X`, with the least
generator. -/
def domain : EffectivelyPointed ρ σ where
  obj := hM.idealDomain β.gens
  bottom :=
    { bot := β.leastMap hM
      bot_le := fun T J => by
        obtain ⟨I, rfl⟩ := β.exists_toDomain hM J
        have k := (algebraic ρ β.gens).basic_le ((β.mem_toDomain hM _ I).mpr (β.least_mem I))
        rw [← leastMap_arrow β hM] at k
        exact k }

/-- **Effective maps between semantic completions are finitary**: `b ∈ k(I)` exactly when
`b ∈ k(↓a)` for some `a ∈ I`. -/
theorem mem_effective (k : hM.idealDomain β.gens ⟶ hM.idealDomain γ.gens) (I : T ⟶ β.all.carrier)
    (b : T ⟶ γ.gens.carrier) :
    (algebraic ρ γ.gens).Mem b ((I ≫ β.toDomain hM) ≫ arr k) ↔ Locally T fun S e =>
      ∃ a : S ⟶ β.gens.carrier, Ideal.Mem β.gens a (e ≫ I) ∧
        (algebraic ρ γ.gens).Mem (e ≫ b) ((a ≫ (algebraic ρ β.gens).basic.arrow) ≫ arr k) := by
  let R := algebraic ρ β.gens
  let J := I ≫ β.toDomain hM
  have h₀ : J ≫ R.incl.arrow = I := by
    have e : β.toDomain hM ≫ R.incl.arrow = 𝟙 _ :=
      congrArg OmegaFunctor.arrow (idealRoundedIso β.gens).hom_inv_id
    rw [Category.assoc, e, Category.comp_id]
  have h₁ : J = (I ≫ (Ideal.completionFunctor.map R.basic).arrow) ≫ R.sup.arrow := by
    have k := R.reconstruct_apply J
    rw [arrow_comp, arrow_comp, ← Category.assoc, ← Category.assoc, h₀] at k
    exact k.symm
  have h₂ : R.sup.arrow ≫ arr k =
      (Ideal.completionFunctor.map k.map.f).arrow ≫ (algebraic ρ γ.gens).sup.arrow :=
    (congrArg OmegaFunctor.arrow k.map.h).symm
  have h₃ : J ≫ arr k = (I ≫ (Ideal.completionFunctor.map (R.basic ≫ k.map.f)).arrow) ≫
      (algebraic ρ γ.gens).sup.arrow := by
    rw [h₁, Category.assoc, h₂, Functor.map_comp, arrow_comp]
    simp only [Category.assoc]
  change (algebraic ρ γ.gens).Mem b (J ≫ arr k) ↔ _
  rw [h₃, AbstractBasis.mem_sup]
  constructor
  · refine fun h => h.bind fun S e ⟨L, hL, hb⟩ => ?_
    rw [← Category.assoc, Ideal.mem_lowerImage] at hL
    refine hL.map fun V d ⟨a, ha, hle⟩ => ⟨a, ?_, ?_⟩
    · simpa only [Category.assoc] using ha
    · have k₁ := ((algebraic ρ γ.gens).rounded_relates _ _).mp hle (𝟙 V) (d ≫ e ≫ b) (by
        rw [Category.id_comp]
        have q := Ideal.mem_reindex _ hb d
        rw [← Category.assoc d L] at q
        exact q)
      rw [Category.id_comp, arrow_comp] at k₁
      simpa only [Category.assoc] using k₁
  · refine fun h => h.map fun S e ⟨a, ha, hb⟩ =>
      ⟨(a ≫ R.basic.arrow) ≫ arr k, ?_, hb⟩
    have k₁ := Ideal.mem_lowerImage_of_mem (R.basic ≫ k.map.f) ha
    rw [arrow_comp, Category.assoc e I, ← Category.assoc a] at k₁
    exact k₁

/-- **An effective map which restricts to `G` on `X` is the stage-zero extension of `G`.** -/
theorem effective_apply [HasFiniteCoproducts C]
    (k : hM.idealDomain β.gens ⟶ hM.idealDomain γ.gens)
    (G : X.carrier ⊗ 𝟙_ C ⟶ Y.carrier)
    (hk : ∀ ⦃T : C⦄ (x : T ⟶ X.carrier), ((x ≫ β.incl.arrow) ≫ β.toDomain hM) ≫ arr k =
      ((lift x (toUnit T) ≫ G) ≫ γ.incl.arrow) ≫ γ.toDomain hM) (I : T ⟶ β.all.carrier) :
    (I ≫ β.toDomain hM) ≫ arr k =
      (lift I (toUnit T) ≫ β.stageExtension γ hM G) ≫ γ.toDomain hM := by
  refine γ.domain_ext hM fun S e b => ?_
  have h₁ : ∀ ⦃V : C⦄ (a : V ⟶ β.gens.carrier), a ≫ (algebraic ρ β.gens).basic.arrow =
      ((a ≫ β.basic.arrow) ≫ β.incl.arrow) ≫ β.toDomain hM := fun V a => by
    rw [Category.assoc a, basic_incl_arrow, Category.assoc, toDomain_basic]
  rw [← Category.assoc, ← Category.assoc, mem_effective, ← Category.assoc, mem_toDomain,
    ← Category.assoc, comp_lift, mem_stageExtension]
  refine iff_of_eq (congrArg (Locally S) (funext fun V => funext fun d => propext ?_))
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [h₁, hk, mem_toDomain, ← basic_relates, toUnit_unique (d ≫ e ≫ toUnit T) (toUnit V)]

/-! ## Effective points -/

/-- **`X` consists of the effective points of `FΣ K_X`.** -/
def pointsIso : X ≅ hM.idealPoints β.gens :=
  β.iso.symm ≪≫ (algebraicPointsIso hM.dominance (β.isSemidecidableBasis hM)).symm

theorem pointsIso_arrow (x : T ⟶ X.carrier) :
    (x ≫ (β.pointsIso hM).hom.arrow) ≫
        (ObservedPreorder.underlying (hM.idealDomain β.gens)).points.arrow =
      (x ≫ β.incl.arrow) ≫ β.toDomain hM := by
  let ψ := algebraicPointsIso hM.dominance (β.isSemidecidableBasis hM)
  have h := algebraicPointsIso_hom_arrow hM.dominance (β.isSemidecidableBasis hM)
  have h₁ : ψ.inv.arrow ≫ ψ.hom.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow ψ.inv_hom_id
  have h₂ : β.incl.arrow = β.iso.inv.arrow ≫ (Admitted.locus σ β.gens).arrow := rfl
  have h₃ : (algebraic ρ β.gens).incl.arrow ≫ β.toDomain hM = 𝟙 _ :=
    congrArg OmegaFunctor.arrow (idealRoundedIso β.gens).inv_hom_id
  have h₄ : (Admitted.locus σ β.gens).arrow =
      ψ.inv.arrow ≫ (ObservedPreorder.underlying (hM.idealDomain β.gens)).points.arrow ≫
        (algebraic ρ β.gens).incl.arrow := by
    refine Eq.trans ?_ (congrArg (ψ.inv.arrow ≫ ·) h)
    rw [← Category.assoc, h₁, Category.id_comp]
  have h₅ : (β.pointsIso hM).hom.arrow = β.iso.inv.arrow ≫ ψ.inv.arrow := rfl
  rw [h₂, h₄, h₅]
  simp only [Category.assoc]
  rw [h₃]
  exact congrArg (fun t => x ≫ β.iso.inv.arrow ≫ ψ.inv.arrow ≫ t) (Category.comp_id _).symm

/-- Every ambient map `G : X → Y` is the restriction of an effective map (Corollary 36.4). -/
theorem exists_effective [HasFiniteCoproducts C] (G : X.carrier ⊗ 𝟙_ C ⟶ Y.carrier) :
    ∃ k : hM.idealDomain β.gens ⟶ hM.idealDomain γ.gens, ∀ ⦃T : C⦄ (x : T ⟶ X.carrier),
      ((x ≫ β.incl.arrow) ≫ β.toDomain hM) ≫ arr k =
        ((lift x (toUnit T) ≫ G) ≫ γ.incl.arrow) ≫ γ.toDomain hM := by
  let g : (hM.idealPoints β.gens).carrier ⟶ (hM.idealPoints γ.gens).carrier :=
    (lift (β.pointsIso hM).inv.arrow (toUnit _) ≫ G) ≫ (γ.pointsIso hM).hom.arrow
  refine ⟨hM.extension β.data γ.data g, fun T x => ?_⟩
  have h₁ := ptMap'_arrow (hM.extension β.data γ.data g)
  rw [hM.ptMap_extension] at h₁
  have h₂ : (β.pointsIso hM).hom.arrow ≫ (β.pointsIso hM).inv.arrow = 𝟙 _ :=
    congrArg OmegaFunctor.arrow (β.pointsIso hM).hom_inv_id
  rw [← pointsIso_arrow, ← pointsIso_arrow]
  refine (Category.assoc ..).trans ((congrArg ((x ≫ (β.pointsIso hM).hom.arrow) ≫ ·)
    h₁.symm).trans ?_)
  rw [← Category.assoc]
  refine congrArg (· ≫ (ObservedPreorder.underlying (hM.idealDomain γ.gens)).points.arrow) ?_
  have h₃ : (x ≫ (β.pointsIso hM).hom.arrow) ≫ (β.pointsIso hM).inv.arrow = x := by
    rw [Category.assoc, h₂, Category.comp_id]
  change (x ≫ (β.pointsIso hM).hom.arrow) ≫
    (lift (β.pointsIso hM).inv.arrow (toUnit _) ≫ G) ≫ (γ.pointsIso hM).hom.arrow = _
  rw [← Category.assoc, ← Category.assoc, comp_lift, h₃]
  exact congrArg (fun t => (lift x t ≫ G) ≫ (γ.pointsIso hM).hom.arrow) (toUnit_unique _ _)

/-! ## Two arguments -/

/-- `(I, J) ↦ I × J` in the effective domains. -/
theorem pair_toDomain {θ : ObservedDcpo.prod (hM.idealDomain β.gens) (hM.idealDomain δ.gens) ≅
      hM.idealDomain (β.gens.product δ.gens)}
    (hθ : ∀ ⦃T : C⦄ (I : T ⟶ (hM.idealDomain β.gens).dcpo.A.carrier)
      (J : T ⟶ (hM.idealDomain δ.gens).dcpo.A.carrier) (b : T ⟶ (β.gens.product δ.gens).carrier),
      (algebraic ρ (β.gens.product δ.gens)).Mem b (lift I J ≫ arr θ.hom) ↔
        (algebraic ρ β.gens).Mem (b ≫ fst β.gens.carrier δ.gens.carrier) I ∧
          (algebraic ρ δ.gens).Mem (b ≫ snd β.gens.carrier δ.gens.carrier) J)
    (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier) :
    (lift I J ≫ β.pairAll δ) ≫ (β.prod δ).toDomain hM =
      lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ arr θ.hom := by
  refine (β.prod δ).domain_ext hM fun S e b => ?_
  have k₁ := hθ (e ≫ I ≫ β.toDomain hM) (e ≫ J ≫ δ.toDomain hM) b
  rw [← comp_lift, Category.assoc, ← Category.assoc e I, ← Category.assoc e J, mem_toDomain,
    mem_toDomain] at k₁
  refine Iff.trans ?_ k₁.symm
  rw [← Category.assoc, mem_toDomain, ← Category.assoc, comp_lift, mem_pairAll]

variable [HasFiniteCoproducts C]

/-- **An effective map of two arguments which restricts to `G` on `X × D` is the stage-zero
extension of `G`.** -/
theorem effective_pair_apply (k : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM)
    (G : (X.product D).carrier ⊗ 𝟙_ C ⟶ Y.carrier)
    (hk : ∀ ⦃T : C⦄ (x : T ⟶ X.carrier) (d : T ⟶ D.carrier),
      lift ((x ≫ β.incl.arrow) ≫ β.toDomain hM) ((d ≫ δ.incl.arrow) ≫ δ.toDomain hM) ≫
          k.map.f.arrow =
        (applyAt G x d (toUnit T) ≫ γ.incl.arrow) ≫ γ.toDomain hM)
    (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier) :
    lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ k.map.f.arrow =
      applyAt (β.pairExtension δ γ hM G) I J (toUnit T) ≫ γ.toDomain hM := by
  obtain ⟨θ, hθ⟩ := hM.exists_prodIso β.data δ.data
  let k₀ : ObservedDcpo.prod (hM.idealDomain β.gens) (hM.idealDomain δ.gens) ⟶
    hM.idealDomain γ.gens := k
  let k' : hM.idealDomain (β.prod δ).gens ⟶ hM.idealDomain γ.gens := θ.inv ≫ k₀
  have hc : ∀ ⦃T : C⦄ (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier),
      ((lift I J ≫ β.pairAll δ) ≫ (β.prod δ).toDomain hM) ≫ arr k' =
        lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ k.map.f.arrow := fun T I J => by
    have h₁ : arr θ.hom ≫ arr k' = arr k₀ := by
      change arr θ.hom ≫ arr θ.inv ≫ arr k₀ = arr k₀
      rw [← Category.assoc]
      have e : arr θ.hom ≫ arr θ.inv = 𝟙 _ := congrArg arr θ.hom_inv_id
      rw [e, Category.id_comp]
    rw [β.pair_toDomain δ hM hθ, Category.assoc, h₁]
  have h := (β.prod δ).effective_apply γ hM k' G (fun T p => ?_) (lift I J ≫ β.pairAll δ)
  · rw [hc] at h
    rw [h, applyAt_pairExtension]
  · obtain ⟨x, d, rfl⟩ : ∃ (x : T ⟶ X.carrier) (d : T ⟶ D.carrier), p = lift x d :=
      ⟨p ≫ fst _ _, p ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [prod_incl, hc, hk]
    rfl

/-- **Every ambient map of two arguments is the restriction of a unique effective map.** -/
theorem existsUnique_effective_pair (G : (X.product D).carrier ⊗ 𝟙_ C ⟶ Y.carrier) :
    ∃! k : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM,
      ∀ ⦃T : C⦄ (x : T ⟶ X.carrier) (d : T ⟶ D.carrier),
        lift ((x ≫ β.incl.arrow) ≫ β.toDomain hM) ((d ≫ δ.incl.arrow) ≫ δ.toDomain hM) ≫
            k.map.f.arrow =
          (applyAt G x d (toUnit T) ≫ γ.incl.arrow) ≫ γ.toDomain hM := by
  obtain ⟨θ, hθ⟩ := hM.exists_prodIso β.data δ.data
  obtain ⟨k₀, hk₀⟩ := (β.prod δ).exists_effective γ hM G
  let k : ObservedDcpo.prod (hM.idealDomain β.gens) (hM.idealDomain δ.gens) ⟶
    hM.idealDomain γ.gens := θ.hom ≫ k₀
  refine ⟨k, fun T x d => ?_, fun k' hk' => ObservedDcpo.hom_ext_arr ?_⟩
  · have h := hk₀ (lift x d)
    rw [prod_incl, β.pair_toDomain δ hM hθ, Category.assoc] at h
    exact h
  · have hk : ∀ ⦃T : C⦄ (x : T ⟶ X.carrier) (d : T ⟶ D.carrier),
        lift ((x ≫ β.incl.arrow) ≫ β.toDomain hM) ((d ≫ δ.incl.arrow) ≫ δ.toDomain hM) ≫ arr k =
          (applyAt G x d (toUnit T) ≫ γ.incl.arrow) ≫ γ.toDomain hM := fun T x d => by
      have h := hk₀ (lift x d)
      rw [prod_incl, β.pair_toDomain δ hM hθ, Category.assoc] at h
      exact h
    let P := (hM.idealDomain β.gens).dcpo.A.carrier
    let Q := (hM.idealDomain δ.gens).dcpo.A.carrier
    obtain ⟨I, hI⟩ := β.exists_toDomain hM (fst P Q)
    obtain ⟨J, hJ⟩ := δ.exists_toDomain hM (snd P Q)
    have e₁ := β.effective_pair_apply γ δ hM k' G hk' I J
    have e₂ := β.effective_pair_apply γ δ hM k G hk I J
    rw [← hI, ← hJ, lift_fst_snd] at e₁ e₂
    exact (Category.id_comp _).symm.trans ((e₁.trans e₂.symm).trans (Category.id_comp _))

end ComputationBasis

end EffectiveDomainTheory
