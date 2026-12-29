import EffectiveDomainTheory.PartialFunctions.IntrinsicInformation

/-!
# Automatic effective extension (§36.2, Corollary 36.4)

Let `B` and `B'` be finite data (`NumeralObject.IsFiniteData`) with effective domains `FΣ B`,
`FΣ B'` and effective points `P_B`, `P_B'`, and assume the model principles of §35.2.

* For `f : P_B → P_B'`, inverse image `Σ^f` conjugated by the observation isomorphisms of
  Theorem 36.3 is a map of observations satisfying the evaluation square, so Theorem 31.3 gives an
  effective Scott map `FΣ B → FΣ B'` extending `f`, and only one
  (`ModelPrinciples.exists_unique_extension`, `ModelPrinciples.extension`).
* Internally, restriction to effective points is an isomorphism
  `EDcpoΣ(FΣ B, FΣ B') ≅ P_B'^{P_B}` (`ModelPrinciples.extensionIso`). So a family
  `f : P_B × Γ → P_B'` extends uniquely to a family of effective maps
  (`ModelPrinciples.extendFamily`, `ModelPrinciples.valueAt_extendFamily`,
  `ModelPrinciples.extendFamily_unique`).
* The extension is natural in parameters (`ModelPrinciples.comp_extendFamily`) and preserves
  composition and identities (`ModelPrinciples.extendFamily_comp`,
  `ModelPrinciples.extendFamily_id`, `ModelPrinciples.extension_comp`,
  `ModelPrinciples.extension_id`).
* **Corollary 36.4** is the case where `B` and `B'` are the finite partial graphs or the finite
  subsets: maps `P → P`, `W → W`, `P → W` and `W → P`
  (`ModelPrinciples.automatic_extension`, `ModelPrinciples.automatic_extension_subsets`,
  `ModelPrinciples.automatic_extension_computation_subsets`,
  `ModelPrinciples.automatic_extension_subsets_computation`).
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
variable {S T X Y Γ Δ : C}

namespace ObservedDcpo

open ObservedPreorder (underlying)

variable (D E : ObservedDcpo ρ σ)

/-- The value of the point part of a family of effective maps. -/
theorem ev_ptCode (F : T ⟶ (homObject D E).carrier) (x : T ⟶ ((underlying D).points : C)) :
    (lift x (F ≫ ptCode D E) ≫ (ihom.ev ((underlying D).points : C)).app
        ((underlying E).points : C)) ≫ (underlying E).points.arrow =
      valueAt D E F (x ≫ (underlying D).points.arrow) := by
  have h := fval_chuCode (D := D) (E := E) F x
  rw [ChuSpace.fval, chuCode, lift_fst] at h
  exact h

end ObservedDcpo

namespace ModelPrinciples

open NumeralObject AbstractBasis ObservedPreorder
open ObservedDcpo (homObject valueAt ptCode ptMap' homName homOfName compFamily)

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]
variable {B B' B'' : OmegaCat ρ}
variable (hB : 𝒩.IsFiniteData B) (hB' : 𝒩.IsFiniteData B') (hB'' : 𝒩.IsFiniteData B'')

omit [HasFiniteCoproducts C] in
include hB in
theorem hasEffectiveBasis_idealDomain :
    ObservedDcpo.HasEffectiveBasis hM.dominance (hM.idealDomain B) :=
  ObservedDcpo.HasEffectiveBasis.completion hM.dominance (hM.isEffective hB)

/-! ## The external statement -/

include hB hB' in
/-- **Automatic effective extension.** A map `f : P_B → P_B'` is the restriction of a unique
effective Scott map `FΣ B → FΣ B'`. The observation transpose is `Σ^f` conjugated by the
isomorphisms of Theorem 36.3. -/
theorem exists_unique_extension
    (f : (hM.idealPoints B).carrier ⟶ (hM.idealPoints B').carrier) :
    ∃! F : hM.idealDomain B ⟶ hM.idealDomain B', ptMap' F = f := by
  obtain ⟨F, hF⟩ := (ObservedDcpo.extends_iff (hM.hasEffectiveBasis_idealDomain hB)
    (hM.hasEffectiveBasis_idealDomain hB') f).mpr
      ⟨restrictObs (underlying (hM.idealDomain B')) ≫ Code.pre f ≫ hM.inverseTrace hB, by
        rw [Category.assoc, Category.assoc, hM.inverseTrace_restrictObs hB, Category.comp_id]⟩
  exact ⟨F, hF, fun F' hF' =>
    ObservedDcpo.eq_of_ptMap_eq (hM.hasEffectiveBasis_idealDomain hB) (hF'.trans hF.symm)⟩

/-- The effective extension of a map of effective points. -/
def extension (f : (hM.idealPoints B).carrier ⟶ (hM.idealPoints B').carrier) :
    hM.idealDomain B ⟶ hM.idealDomain B' := (hM.exists_unique_extension hB hB' f).choose

@[simp] theorem ptMap_extension (f : (hM.idealPoints B).carrier ⟶ (hM.idealPoints B').carrier) :
    ptMap' (hM.extension hB hB' f) = f := (hM.exists_unique_extension hB hB' f).choose_spec.1

theorem extension_unique {f : (hM.idealPoints B).carrier ⟶ (hM.idealPoints B').carrier}
    {F : hM.idealDomain B ⟶ hM.idealDomain B'} (h : ptMap' F = f) :
    F = hM.extension hB hB' f := (hM.exists_unique_extension hB hB' f).choose_spec.2 F h

/-- The extension preserves composition. -/
theorem extension_comp (f : (hM.idealPoints B).carrier ⟶ (hM.idealPoints B').carrier)
    (g : (hM.idealPoints B').carrier ⟶ (hM.idealPoints B'').carrier) :
    hM.extension hB hB'' (f ≫ g) = hM.extension hB hB' f ≫ hM.extension hB' hB'' g :=
  (hM.extension_unique hB hB'' (by
    rw [ObservedDcpo.ptMap'_comp, ptMap_extension, ptMap_extension])).symm

/-- The extension preserves identities. -/
theorem extension_id : hM.extension hB hB (𝟙 _) = 𝟙 _ :=
  (hM.extension_unique hB hB (ObservedDcpo.ptMap'_id _)).symm

/-! ## The internal statement -/

section Internal

variable (B B') in
/-- `(x, (V, f)) ↦ Obs(V, f(x))`. -/
private def pulled : (hM.idealPoints B).carrier ⊗ (((hM.idealDomain B').obs : C) ⊗
    (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier) ⟶ (σ : C) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
    (ihom.ev (hM.idealPoints B).carrier).app (hM.idealPoints B').carrier) ≫
      Points.observe σ (underlying (hM.idealDomain B')).carrier
        (underlying (hM.idealDomain B')).obs

variable (B') in
/-- The observation transpose `f ↦ R⁻¹ ∘ Σ^f ∘ R`, as a map of objects. -/
def transpose : (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier ⟶
    (ihom ((hM.idealDomain B').obs : C)).obj ((hM.idealDomain B).obs : C) :=
  MonoidalClosed.curry (MonoidalClosed.curry (hM.pulled B B') ≫ hM.inverseTrace hB)

/-- `Obs(g_f(V), x) = Obs(V, f(x))`. -/
theorem observe_transpose
    (f : T ⟶ (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier)
    (V : T ⟶ ((hM.idealDomain B').obs : C)) (x : T ⟶ (hM.idealPoints B).carrier) :
    lift (lift V (f ≫ hM.transpose B' hB) ≫ (ihom.ev ((hM.idealDomain B').obs : C)).app
        ((hM.idealDomain B).obs : C)) x ≫ Points.observe σ (underlying (hM.idealDomain B)).carrier
          (underlying (hM.idealDomain B)).obs =
      lift V (lift x f ≫ (ihom.ev (hM.idealPoints B).carrier).app (hM.idealPoints B').carrier) ≫
        Points.observe σ (underlying (hM.idealDomain B')).carrier
          (underlying (hM.idealDomain B')).obs := by
  rw [transpose, Code.curry_ev]
  refine (restrictObs_ev (underlying (hM.idealDomain B))
    (lift V f ≫ MonoidalClosed.curry (hM.pulled B B') ≫ hM.inverseTrace hB) x).symm.trans ?_
  have k : (lift V f ≫ MonoidalClosed.curry (hM.pulled B B') ≫ hM.inverseTrace hB) ≫
      restrictObs (underlying (hM.idealDomain B)) =
        lift V f ≫ MonoidalClosed.curry (hM.pulled B B') := by
    rw [Category.assoc, Category.assoc, hM.inverseTrace_restrictObs hB, Category.comp_id]
  rw [k]
  refine (Code.curry_ev (hM.pulled B B') x (lift V f)).trans ?_
  rw [pulled, comp_lift_assoc, lift_snd_assoc, lift_fst, comp_lift_assoc, lift_fst,
    lift_snd_assoc, lift_snd]

/-- `f ↦ (f, g_f)`. -/
private def pairs : (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier ⟶
    ChuSpace.Pairs (ObservedDcpo.toChu (hM.idealDomain B))
      (ObservedDcpo.toChu (hM.idealDomain B')) :=
  lift (𝟙 _) (hM.transpose B' hB)

/-- The pair satisfies the evaluation square. -/
private theorem pairs_factors : (ChuSpace.homLocus (ObservedDcpo.toChu (hM.idealDomain B))
    (ObservedDcpo.toChu (hM.idealDomain B'))).Factors (hM.pairs (B' := B') hB) := by
  refine (ChuSpace.factors_homLocus_iff _).mpr fun T e x V => ?_
  have e₁ : e ≫ hM.pairs (B' := B') hB ≫ fst _ _ = e := by
    rw [pairs, lift_fst, Category.comp_id]
  have e₂ : e ≫ hM.pairs (B' := B') hB ≫ snd _ _ = e ≫ hM.transpose B' hB := by
    rw [pairs, lift_snd]
  rw [e₁, e₂]
  refine (ObservedDcpo.toChu_pair_apply (hM.idealDomain B') _ _).trans
    (Eq.trans ?_ (ObservedDcpo.toChu_pair_apply (hM.idealDomain B) _ _).symm)
  exact (hM.observe_transpose hB e V x).symm

/-- The extension of maps of effective points, as a map of objects. -/
def extendCode : (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier ⟶
    (homObject (hM.idealDomain B) (hM.idealDomain B')).carrier :=
  chuExtension (hM.isEffective hB) (hM.isEffective hB') (hM.pairs_factors hB)

/-- The extension of `f` restricts to `f` on effective points. -/
theorem valueAt_extendCode
    (f : T ⟶ (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier)
    (x : T ⟶ (hM.idealPoints B).carrier) :
    valueAt (hM.idealDomain B) (hM.idealDomain B') (f ≫ hM.extendCode hB hB')
        (x ≫ (underlying (hM.idealDomain B)).points.arrow) =
      (lift x f ≫ (ihom.ev (hM.idealPoints B).carrier).app (hM.idealPoints B').carrier) ≫
        (underlying (hM.idealDomain B')).points.arrow := by
  have h := valueAt_chuExtension (hD := hM.dominance) (hM.isEffective hB) (hM.isEffective hB')
    (hM.pairs_factors (B' := B') hB) f x
  have e₁ : f ≫ hM.pairs (B' := B') hB ≫ fst _ _ = f := by
    rw [pairs, lift_fst, Category.comp_id]
  rw [ChuSpace.fval, e₁] at h
  exact h

/-- **Corollary 36.4, internally**: restriction to effective points is an isomorphism
`EDcpoΣ(FΣ B, FΣ B') ≅ P_B'^{P_B}`. -/
@[simps] def extensionIso : (homObject (hM.idealDomain B) (hM.idealDomain B')).carrier ≅
    (ihom (hM.idealPoints B).carrier).obj (hM.idealPoints B').carrier where
  hom := ptCode (hM.idealDomain B) (hM.idealDomain B')
  inv := hM.extendCode hB hB'
  hom_inv_id := by
    refine ObservedDcpo.family_ext_points (hD := hM.dominance) (hM.isEffective hB) (Iso.refl _)
      fun T e x => ?_
    rw [← Category.assoc, valueAt_extendCode, ObservedDcpo.ev_ptCode, Category.comp_id]
  inv_hom_id := by
    refine Code.ext fun T f x => ?_
    apply (cancel_mono (underlying (hM.idealDomain B')).points.arrow).mp
    rw [← Category.assoc, ObservedDcpo.ev_ptCode, valueAt_extendCode, Category.comp_id]

/-- The effective extension of a family `f : P_B × Γ → P_B'`. -/
def extendFamily (f : (hM.idealPoints B).carrier ⊗ Γ ⟶ (hM.idealPoints B').carrier) :
    Γ ⟶ (homObject (hM.idealDomain B) (hM.idealDomain B')).carrier :=
  MonoidalClosed.curry f ≫ hM.extendCode hB hB'

/-- The extension of `f` restricts to `f`. -/
theorem valueAt_extendFamily
    (f : (hM.idealPoints B).carrier ⊗ Γ ⟶ (hM.idealPoints B').carrier) (γ : T ⟶ Γ)
    (x : T ⟶ (hM.idealPoints B).carrier) :
    valueAt (hM.idealDomain B) (hM.idealDomain B') (γ ≫ hM.extendFamily hB hB' f)
        (x ≫ (underlying (hM.idealDomain B)).points.arrow) =
      (lift x γ ≫ f) ≫ (underlying (hM.idealDomain B')).points.arrow := by
  rw [extendFamily, ← Category.assoc, valueAt_extendCode, Code.curry_ev]

/-- It is the only such family of effective maps. -/
theorem extendFamily_unique
    {f : (hM.idealPoints B).carrier ⊗ Γ ⟶ (hM.idealPoints B').carrier}
    {F : Γ ⟶ (homObject (hM.idealDomain B) (hM.idealDomain B')).carrier}
    (h : ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (x : T ⟶ (hM.idealPoints B).carrier),
      valueAt (hM.idealDomain B) (hM.idealDomain B') (γ ≫ F)
          (x ≫ (underlying (hM.idealDomain B)).points.arrow) =
        (lift x γ ≫ f) ≫ (underlying (hM.idealDomain B')).points.arrow) :
    F = hM.extendFamily hB hB' f := by
  refine ObservedDcpo.family_ext_points (hD := hM.dominance) (hM.isEffective hB) (Iso.refl _)
    fun T γ x => ?_
  rw [h, valueAt_extendFamily]

/-- **The extension is natural in parameters.** -/
theorem comp_extendFamily (f : (hM.idealPoints B).carrier ⊗ Γ ⟶ (hM.idealPoints B').carrier)
    (e : Δ ⟶ Γ) : e ≫ hM.extendFamily hB hB' f =
      hM.extendFamily hB hB' ((hM.idealPoints B).carrier ◁ e ≫ f) :=
  hM.extendFamily_unique hB hB' fun T δ x => by
    rw [← Category.assoc, valueAt_extendFamily, lift_whiskerLeft_assoc]

/-- **The extension preserves composition** of families. -/
theorem extendFamily_comp (f : (hM.idealPoints B).carrier ⊗ Γ ⟶ (hM.idealPoints B').carrier)
    (g : (hM.idealPoints B').carrier ⊗ Γ ⟶ (hM.idealPoints B'').carrier) :
    hM.extendFamily hB hB'' (lift f (snd _ _) ≫ g) =
      compFamily (hM.extendFamily hB hB' f) (hM.extendFamily hB' hB'' g) := by
  refine (hM.extendFamily_unique hB hB'' fun T γ x => ?_).symm
  rw [ObservedDcpo.comp_compFamily, ObservedDcpo.valueAt_compFamily, valueAt_extendFamily,
    valueAt_extendFamily, comp_lift_assoc, lift_snd]

/-- **The extension preserves identities.** -/
theorem extendFamily_id :
    hM.extendFamily hB hB (fst (hM.idealPoints B).carrier Γ) =
      toUnit Γ ≫ homName (𝟙 (hM.idealDomain B)) := by
  refine (hM.extendFamily_unique hB hB fun T γ x => ?_).symm
  rw [← Category.assoc, ObservedDcpo.valueAt_homName, lift_fst]
  exact Category.comp_id _

end Internal

/-! ## Corollary 36.4 -/

/-- **Corollary 36.4 (Automatic effective extension).** Every internal map `P → P` extends
uniquely to an effective Scott map `F → F`. -/
theorem automatic_extension
    (f : ((underlying (FunctionObject.observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (FunctionObject.observed σ 𝒩 hM.dominance)).points : C)) :
    ∃! F : FunctionObject.observed σ 𝒩 hM.dominance ⟶ FunctionObject.observed σ 𝒩 hM.dominance,
      ptMap' F = f :=
  hM.exists_unique_extension 𝒩.isFiniteData_graphs 𝒩.isFiniteData_graphs f

/-- **Corollary 36.4** for `W → W`. -/
theorem automatic_extension_subsets
    (f : ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C)) :
    ∃! F : EnumerableSubsets.observed σ 𝒩 hM.dominance ⟶
      EnumerableSubsets.observed σ 𝒩 hM.dominance, ptMap' F = f :=
  hM.exists_unique_extension 𝒩.isFiniteData_subsets 𝒩.isFiniteData_subsets f

/-- **Corollary 36.4** for `P → W`. -/
theorem automatic_extension_computation_subsets
    (f : ((underlying (FunctionObject.observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C)) :
    ∃! F : FunctionObject.observed σ 𝒩 hM.dominance ⟶
      EnumerableSubsets.observed σ 𝒩 hM.dominance, ptMap' F = f :=
  hM.exists_unique_extension 𝒩.isFiniteData_graphs 𝒩.isFiniteData_subsets f

/-- **Corollary 36.4** for `W → P`. -/
theorem automatic_extension_subsets_computation
    (f : ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (FunctionObject.observed σ 𝒩 hM.dominance)).points : C)) :
    ∃! F : EnumerableSubsets.observed σ 𝒩 hM.dominance ⟶
      FunctionObject.observed σ 𝒩 hM.dominance, ptMap' F = f :=
  hM.exists_unique_extension 𝒩.isFiniteData_subsets 𝒩.isFiniteData_graphs f

end ModelPrinciples

end EffectiveDomainTheory
