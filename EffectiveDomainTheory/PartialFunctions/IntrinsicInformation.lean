import EffectiveDomainTheory.PartialFunctions.IntrinsicHalting
import EffectiveDomainTheory.PartialFunctions.ChuRepresentation

/-!
# Intrinsic finite information (§36.2, Theorem 36.3 and Corollary 36.5)

Let `B` be a pointed poset with an enumeration `N ↠ B` and decidable order
(`NumeralObject.IsFiniteData`), and let `P_B = PtΣ(Idl B)` be the effective points of its ideal
completion, `β : B → P_B` the principal ideals. Assume the model principles of §35.2.

* Every `I ∈ P_B` is, locally, the supremum `⋁ₙ ↓gₙ` of an increasing sequence of principal ideals
  (`ModelPrinciples.exists_basic_chain`).
* **Basis-independent form.** A `Σ`-predicate `u` on `P_B`, with parameters, satisfies
  `u(I) ⇔ ∃g [I(g) ∧ u(↓g)]` (`ModelPrinciples.factors_iff_principal`).
* **Theorem 36.3.** Restriction `R : O_{Idl B} → Σ^{P_B}` is an isomorphism
  (`ModelPrinciples.observationIso`). The inverse of `u` has trace `S_u(g) = u(↓g)`
  (`ModelPrinciples.mem_inverseTrace_basic`) and is `U_u(J) = ∃g [J(g) ∧ S_u(g)]`
  (`ModelPrinciples.mem_inverseTrace`). It is an isomorphism of objects, so it is internal and
  natural in every parameter (`ModelPrinciples.exists_unique_observation`).
* The instances are `R_F : O_F ≅ Σ^P` (`ModelPrinciples.computationObsIso`) and
  `O_W ≅ Σ^W` (`ModelPrinciples.subsetsObsIso`).
* **Corollary 36.5.** Totality (`ModelPrinciples.totality_not_admissible`) and the property of
  being the nowhere-defined element (`ModelPrinciples.undefined_not_admissible`) are not
  `Σ`-classified on `P`. The first is the last assertion of Example 30.6.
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

/-! ## Finite data -/

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-- The finite data of Proposition 35.9: a pointed poset with an enumeration `N ↠ B` and
decidable order. -/
structure IsFiniteData (B : OmegaCat ρ) : Prop where
  /-- There is a regular-epimorphic enumeration. -/
  enumerated : ∃ ν : 𝒩.N ⟶ B.carrier, IsRegularEpi ν
  /-- The order is antisymmetric. -/
  separated : B.IsSeparated
  /-- The order is decidable. -/
  decidable : Truth.IsDecidable ρ B.matrix
  /-- There is a least element. -/
  pointed : IsPointed B

/-- The finite partial graphs. -/
theorem isFiniteData_graphs : 𝒩.IsFiniteData (FiniteGraph.obj ρ 𝒩) :=
  ⟨⟨FiniteGraph.enumerate ρ 𝒩, inferInstance⟩, FiniteGraph.obj_separated 𝒩,
    FiniteGraph.isDecidable_matrix 𝒩, ⟨FiniteGraph.empty ρ 𝒩, fun _ => FiniteGraph.empty_le 𝒩⟩⟩

/-- The finite decidable subsets of `N`. -/
theorem isFiniteData_subsets : 𝒩.IsFiniteData (EnumerableSubsets.basis ρ 𝒩) :=
  ⟨⟨EnumerableSubsets.enumerate ρ 𝒩, inferInstance⟩, EnumerableSubsets.basis_separated 𝒩,
    EnumerableSubsets.isDecidable_matrix 𝒩,
    ⟨EnumerableSubsets.bot ρ 𝒩, fun _ => EnumerableSubsets.bot_le 𝒩⟩⟩

end NumeralObject

namespace ModelPrinciples

open NumeralObject AbstractBasis ObservedPreorder

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) {B : OmegaCat ρ}
include hM

theorem isSemidecidableBasis_of_data (hB : 𝒩.IsFiniteData B) : IsSemidecidableBasis σ B := by
  obtain ⟨ν, hν⟩ := hB.enumerated
  exact hM.isSemidecidableBasis ν hB.decidable

theorem isEffective (hB : 𝒩.IsFiniteData B) : (algebraic ρ B).IsEffective σ :=
  (algebraic_isEffective_iff B).mpr
    ⟨(hM.isSemidecidableBasis_of_data hB).overt, (hM.isSemidecidableBasis_of_data hB).classified⟩

variable (B) in
/-- The effective domain `FΣ B` of all ideals of `B`. -/
abbrev idealDomain : ObservedDcpo ρ σ := (algebraic ρ B).observedCompletion hM.dominance

variable (B) in
/-- Its effective points `P_B = PtΣ(FΣ B)`, ordered by inclusion. -/
abbrev idealPoints : OmegaCat ρ := ptCat (underlying (hM.idealDomain B))

/-- The principal ideals `β : B → P_B`, `g ↦ ↓g`. -/
def principal (hB : 𝒩.IsFiniteData B) : B.carrier ⟶ (hM.idealPoints B).carrier :=
  basicPointArrow (hD := hM.dominance) (hM.isEffective hB)

@[reassoc (attr := simp)] theorem principal_arrow (hB : 𝒩.IsFiniteData B) :
    hM.principal hB ≫ (underlying (hM.idealDomain B)).points.arrow =
      (algebraic ρ B).basic.arrow :=
  basicPointArrow_points (hD := hM.dominance) (hM.isEffective hB)

/-- `g ∈ I` gives `↓g ⊆ I`. -/
theorem principal_le (hB : 𝒩.IsFiniteData B) {g : T ⟶ B.carrier}
    {I : T ⟶ (hM.idealPoints B).carrier}
    (h : (algebraic ρ B).Mem g (I ≫ (underlying (hM.idealDomain B)).points.arrow)) :
    (hM.idealPoints B).relates (g ≫ hM.principal hB) I := by
  refine (OmegaCat.induced_relates ..).mpr ?_
  rw [Category.assoc, principal_arrow]
  exact (algebraic ρ B).basic_le h

/-- `↓g ⊆ I` gives `g ∈ I`. -/
theorem mem_of_principal_le (hB : 𝒩.IsFiniteData B) {g : T ⟶ B.carrier}
    {I : T ⟶ (hM.idealPoints B).carrier}
    (h : (hM.idealPoints B).relates (g ≫ hM.principal hB) I) :
    (algebraic ρ B).Mem g (I ≫ (underlying (hM.idealDomain B)).points.arrow) := by
  have h' := (OmegaCat.induced_relates ..).mp h
  rw [Category.assoc, principal_arrow] at h'
  have k := ((algebraic ρ B).rounded_relates _ _).mp h' (𝟙 T) g
  rw [Category.id_comp, Category.id_comp] at k
  exact k (((algebraic ρ B).mem_basic g g).mpr ((Ideal.mem_yoneda B g g).mpr (B.refl g)))

variable [HasFiniteCoproducts C]

/-- `P_B` is a domain (Proposition 35.9). -/
theorem isDomain_idealPoints (hB : 𝒩.IsFiniteData B) : 𝒩.IsDomain (hM.idealPoints B) := by
  obtain ⟨ν, hν⟩ := hB.enumerated
  exact (hM.isDomain_admitted ν hB.separated hB.decidable hB.pointed).of_iso
    (algebraicPointsIso hM.dominance (hM.isSemidecidableBasis_of_data hB)).symm

/-- **Every `I ∈ P_B` is locally the supremum of an increasing sequence `↓g₀ ⊆ ↓g₁ ⊆ ⋯`.** -/
theorem exists_basic_chain (hB : 𝒩.IsFiniteData B) (I : Γ ⟶ (hM.idealPoints B).carrier) :
    Locally Γ (fun S e => ∃ a : 𝒩.N ⊗ S ⟶ B.carrier, 𝒩.IsIncreasing B a ∧
      𝒩.IsChainSup (hM.idealPoints B) (a ≫ hM.principal hB) (e ≫ I)) := by
  obtain ⟨ν, hν⟩ := hB.enumerated
  have hb := hM.isSemidecidableBasis_of_data hB
  let θ : hM.idealPoints B ≅ (Admitted.submonad ρ σ).obj B := algebraicPointsIso hM.dominance hb
  have hθ : θ.hom.arrow ≫ (Admitted.locus σ B).arrow =
      (underlying (hM.idealDomain B)).points.arrow ≫ (algebraic ρ B).incl.arrow :=
    algebraicPointsIso_hom_arrow hM.dominance hb
  have hu : ((Admitted.submonad ρ σ).unit B).arrow ≫ (Admitted.locus σ B).arrow =
      (Ideal.yoneda B).arrow := congrArg OmegaFunctor.arrow ((Admitted.submonad ρ σ).unit_incl B)
  have h₁ : hM.principal hB ≫ θ.hom.arrow = ((Admitted.submonad ρ σ).unit B).arrow := by
    apply (cancel_mono (Admitted.locus σ B).arrow).mp
    rw [Category.assoc, hθ, hu, ← Category.assoc, principal_arrow]
    exact congrArg OmegaFunctor.arrow (algebraic ρ B).basic_incl
  have h₂ : θ.hom.arrow ≫ θ.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow θ.hom_inv_id
  have h₃ : ((Admitted.submonad ρ σ).unit B).arrow ≫ θ.inv.arrow = hM.principal hB := by
    rw [← h₁, Category.assoc, h₂, Category.comp_id]
  refine (hM.exists_principal_chain ν hB.decidable
    (isDecidable_graph_of_order hB.separated hB.decidable) (I ≫ θ.hom.arrow)).map
      fun S e ⟨a, ha, _, hs⟩ => ⟨a, ha, ?_⟩
  have k := hs.iso θ.symm
  rw [Iso.symm_hom, Category.assoc, h₃, Category.assoc, Category.assoc, h₂, Category.comp_id] at k
  exact k

/-- **The basis-independent form**: for a `Σ`-predicate `u` on `P_B` with parameters,
`u(I) ⇔ ∃g [I(g) ∧ u(↓g)]`. The forward direction uses continuity along a cofinal sequence, the
converse uses monotonicity. -/
theorem factors_iff_principal (hB : 𝒩.IsFiniteData B)
    {U : Subobject ((hM.idealPoints B).carrier ⊗ Γ)} (hU : Admissible ρ σ U)
    (I : T ⟶ (hM.idealPoints B).carrier) (γ : T ⟶ Γ) :
    U.Factors (lift I γ) ↔ Locally T (fun S e => ∃ g : S ⟶ B.carrier,
      (algebraic ρ B).Mem g (e ≫ I ≫ (underlying (hM.idealDomain B)).points.arrow) ∧
        U.Factors (lift (g ≫ hM.principal hB) (e ≫ γ))) := by
  have hX := (hM.isDomain_idealPoints hB).cpo
  constructor
  · intro h
    refine (hM.exists_basic_chain hB I).bind fun S e ⟨a, ha, hs⟩ => ?_
    have hm : 𝒩.IsIncreasing (hM.idealPoints B) (a ≫ hM.principal hB) := fun V n s => by
      refine (OmegaCat.induced_relates ..).mpr ?_
      simp only [Category.assoc, principal_arrow]
      rw [← Category.assoc, ← Category.assoc (lift (n ≫ 𝒩.succ) s)]
      exact (algebraic ρ B).basic.map_rel (ha n s)
    have h' : U.Factors (lift (e ≫ I) (e ≫ γ)) := by
      rw [← comp_lift]
      exact holds_precomp h e
    refine ((hM.sigma_sup_iff hX hU hm hs (e ≫ γ)).mp h').map fun V d ⟨n, hn⟩ =>
      ⟨lift n d ≫ a, ?_, by simpa only [Category.assoc] using hn⟩
    have k := hM.mem_of_principal_le hB (g := lift n d ≫ a) (I := d ≫ e ≫ I) (by
      have k := (hs (𝟙 S) (𝟙 S ≫ e ≫ I)).mp ((hM.idealPoints B).refl _) d n
      rw [Category.comp_id, Category.id_comp] at k
      simpa only [Category.assoc] using k)
    simpa only [Category.assoc] using k
  · rintro ⟨S, q, hq, g, hg, hU'⟩
    refine holds_of_cover q ?_
    rw [comp_lift]
    exact hM.sigma_upper hX hU (hM.principal_le hB (by simpa only [Category.assoc] using hg)) _ hU'

/-! ## Theorem 36.3 -/

section Restriction

variable (B) in
/-- The universal `Σ`-predicate `{(I, u) | u(I)}` on `P_B`, with parameter `u ∈ Σ^{P_B}`. -/
def applied : Subobject ((hM.idealPoints B).carrier ⊗ (ihom (hM.idealPoints B).carrier).obj σ) :=
  ρ.homEquiv ((ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫ σ.arrow)

omit [HasFiniteCoproducts C] in
theorem applied_admissible : Admissible ρ σ (hM.applied B) :=
  (SemidecidableUpper.admissible_homEquiv_iff _).mpr (Subobject.factors_comp_arrow _)

omit [HasFiniteCoproducts C] in
theorem holds_applied
    (x : T ⟶ (hM.idealPoints B).carrier ⊗ (ihom (hM.idealPoints B).carrier).obj σ) :
    (hM.applied B).Factors x ↔
      Truth.Holds ρ (x ≫ (ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫ σ.arrow) :=
  holds_homEquiv_iff _ x

private theorem trace_monotone (hB : 𝒩.IsFiniteData B) : SemidecidableUpper.IsMonotoneFamily σ B
    ((hM.principal hB ▷ (ihom (hM.idealPoints B).carrier).obj (σ : C)) ≫
      (ihom.ev (hM.idealPoints B).carrier).app (σ : C)) := by
  intro T e p q hpq
  refine (Truth.relates_iff ρ _ _).mpr fun S d hd => ?_
  have k : ∀ r : T ⟶ B.carrier, d ≫ lift r e ≫
      ((hM.principal hB ▷ (ihom (hM.idealPoints B).carrier).obj (σ : C)) ≫
        (ihom.ev (hM.idealPoints B).carrier).app (σ : C)) ≫ σ.arrow =
      lift (d ≫ r ≫ hM.principal hB) (d ≫ e) ≫
        (ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫ σ.arrow := fun r => by
    rw [Category.assoc, lift_whiskerRight_assoc, comp_lift_assoc]
  rw [k, ← holds_applied] at hd ⊢
  refine hM.sigma_upper (hM.isDomain_idealPoints hB).cpo hM.applied_admissible ?_ _ hd
  refine (OmegaCat.induced_relates ..).mpr ?_
  simp only [Category.assoc, principal_arrow]
  rw [← Category.assoc, ← Category.assoc d]
  exact (algebraic ρ B).basic.map_rel (B.reindex d hpq)

/-- **The trace `S_u(g) = u(↓g)`**, a `Σ`-valued upper predicate on `B`. -/
def trace (hB : 𝒩.IsFiniteData B) :
    (ihom (hM.idealPoints B).carrier).obj (σ : C) ⟶ (SemidecidableUpper.obj σ B).carrier :=
  SemidecidableUpper.encode σ B _ (hM.trace_monotone hB)

theorem value_trace (hB : 𝒩.IsFiniteData B) (u : T ⟶ (ihom (hM.idealPoints B).carrier).obj (σ : C))
    (g : T ⟶ B.carrier) :
    SemidecidableUpper.value σ (u ≫ hM.trace hB) g =
      lift (g ≫ hM.principal hB) u ≫ (ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫
        σ.arrow := by
  rw [trace, SemidecidableUpper.value_encode, Category.assoc, lift_whiskerRight_assoc]

omit hM [HasFiniteCoproducts C] in
/-- For an algebraic presentation every semidecidable upper predicate is rounded. -/
theorem factors_roundedObs (w : T ⟶ (SemidecidableUpper.obj σ B).carrier) :
    ((algebraic ρ B).roundedObs σ).Factors w := by
  rw [roundedObs, holds_pull, algebraic_roundedLocus]
  exact holds_top _

/-- **The inverse of restriction**, `u ↦ U_u`, the ideal extension (30.3) of the trace. -/
def inverseTrace (hB : 𝒩.IsFiniteData B) :
    (ihom (hM.idealPoints B).carrier).obj (σ : C) ⟶ ((hM.idealDomain B).obs : C) :=
  ((algebraic ρ B).roundedObs σ).factorThru (hM.trace hB) (factors_roundedObs _) ≫
    (finiteInfoIso hM.dominance (hM.isEffective hB)).inv.arrow

/-- **`U_u(J) ⇔ ∃g [J(g) ∧ u(↓g)]`** for every ideal `J`. -/
theorem mem_inverseTrace (hB : 𝒩.IsFiniteData B)
    (u : T ⟶ (ihom (hM.idealPoints B).carrier).obj (σ : C))
    (J : T ⟶ (algebraic ρ B).rounded.carrier) :
    Upper.Mem (algebraic ρ B).rounded J
        (u ≫ hM.inverseTrace hB ≫ ((algebraic ρ B).obs σ).arrow) ↔
      Locally T (fun S e => ∃ g : S ⟶ B.carrier, (algebraic ρ B).Mem g (e ≫ J) ∧
        Truth.Holds ρ (lift (g ≫ hM.principal hB) (e ≫ u) ≫
          (ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫ σ.arrow)) := by
  have h := mem_finiteInfoIso_inv (hD := hM.dominance) (hM.isEffective hB)
    (u ≫ ((algebraic ρ B).roundedObs σ).factorThru (hM.trace hB) (factors_roundedObs _)) J
  have e : ∀ {S : C} (e : S ⟶ T), e ≫ (u ≫ ((algebraic ρ B).roundedObs σ).factorThru
      (hM.trace hB) (factors_roundedObs _)) ≫ ((algebraic ρ B).roundedObs σ).arrow =
        (e ≫ u) ≫ hM.trace hB := fun e => by
    rw [Category.assoc, Subobject.factorThru_arrow, Category.assoc]
  simp only [e, hM.value_trace hB] at h
  rw [inverseTrace, Category.assoc, ← Category.assoc u]
  exact h

/-- **The trace of `U_u` is `S_u`**: `U_u(↓g) ⇔ u(↓g)`. -/
theorem mem_inverseTrace_basic (hB : 𝒩.IsFiniteData B)
    (u : T ⟶ (ihom (hM.idealPoints B).carrier).obj (σ : C)) (g : T ⟶ B.carrier) :
    Upper.Mem (algebraic ρ B).rounded (g ≫ (algebraic ρ B).basic.arrow)
        (u ≫ hM.inverseTrace hB ≫ ((algebraic ρ B).obs σ).arrow) ↔
      Truth.Holds ρ (lift (g ≫ hM.principal hB) u ≫
        (ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫ σ.arrow) := by
  rw [mem_inverseTrace, ← holds_applied,
    hM.factors_iff_principal hB hM.applied_admissible (g ≫ hM.principal hB) u]
  simp only [holds_applied, Category.assoc, principal_arrow]

/-- `U_u` restricts to `u` on effective points. -/
theorem inverseTrace_restrictObs (hB : 𝒩.IsFiniteData B) :
    hM.inverseTrace hB ≫ restrictObs (underlying (hM.idealDomain B)) = 𝟙 _ := by
  refine Code.ext fun T u I => ?_
  rw [← Category.assoc, restrictObs_ev, Category.comp_id]
  refine Partial.sigma_ext (ρ := ρ) fun S x => ?_
  have h₁ : x ≫ (lift (u ≫ hM.inverseTrace hB) I ≫ Points.observe σ _ _) ≫ σ.arrow =
      lift ((x ≫ u) ≫ hM.inverseTrace hB) (x ≫ I) ≫ Points.observe σ
        (underlying (hM.idealDomain B)).carrier (underlying (hM.idealDomain B)).obs ≫ σ.arrow := by
    rw [Category.assoc, comp_lift_assoc, Category.assoc]
  have h₂ : Truth.Holds ρ (lift ((x ≫ u) ≫ hM.inverseTrace hB) (x ≫ I) ≫ Points.observe σ
      (underlying (hM.idealDomain B)).carrier (underlying (hM.idealDomain B)).obs ≫ σ.arrow) ↔
      Upper.Mem (algebraic ρ B).rounded
        ((x ≫ I) ≫ (underlying (hM.idealDomain B)).points.arrow)
        ((x ≫ u) ≫ hM.inverseTrace hB ≫ ((algebraic ρ B).obs σ).arrow) := by
    rw [Points.observe_value]
    have k := Truth.holds_name (ρ := ρ) (Points.value (algebraic ρ B).rounded
      ((x ≫ I) ≫ (underlying (hM.idealDomain B)).points.arrow)
      ((x ≫ u) ≫ hM.inverseTrace hB ≫ ((algebraic ρ B).obs σ).arrow)) (𝟙 S)
    rw [Category.id_comp, Points.factors_value, Category.id_comp, Category.id_comp] at k
    rw [Category.assoc (x ≫ u)]
    exact k
  have h₃ : x ≫ (lift I u ≫ (ihom.ev _).app _) ≫ σ.arrow = lift (x ≫ I) (x ≫ u) ≫
      (ihom.ev (hM.idealPoints B).carrier).app (σ : C) ≫ σ.arrow := by
    rw [Category.assoc, comp_lift_assoc]
  rw [h₁, h₂, h₃, ← holds_applied, mem_inverseTrace,
    hM.factors_iff_principal hB hM.applied_admissible]
  simp only [holds_applied, Category.assoc]

/-- **Theorem 36.3 (Intrinsic finite information).** Restriction to effective points is an
isomorphism `O_{Idl B} ≅ Σ^{P_B}`; its inverse is `u ↦ U_u`. -/
@[simps] def observationIso (hB : 𝒩.IsFiniteData B) :
    ((hM.idealDomain B).obs : C) ≅ (ihom (hM.idealPoints B).carrier).obj (σ : C) where
  hom := restrictObs (underlying (hM.idealDomain B))
  inv := hM.inverseTrace hB
  hom_inv_id := by
    have := restrictObs_mono (hD := hM.dominance) (hM.isEffective hB)
    apply (cancel_mono (restrictObs (underlying (hM.idealDomain B)))).mp
    rw [Category.assoc, inverseTrace_restrictObs, Category.comp_id, Category.id_comp]
  inv_hom_id := hM.inverseTrace_restrictObs hB

/-- **Theorem 36.3 with parameters**: a `Σ`-predicate `u : P_B × Γ → Σ` is the restriction of a
unique family of observations. -/
theorem exists_unique_observation (hB : 𝒩.IsFiniteData B)
    (u : (hM.idealPoints B).carrier ⊗ Γ ⟶ (σ : C)) :
    ∃! U : Γ ⟶ ((hM.idealDomain B).obs : C), ∀ ⦃T : C⦄ (I : T ⟶ (hM.idealPoints B).carrier)
      (γ : T ⟶ Γ), lift (γ ≫ U) I ≫ Points.observe σ (underlying (hM.idealDomain B)).carrier
        (underlying (hM.idealDomain B)).obs = lift I γ ≫ u := by
  refine ⟨MonoidalClosed.curry u ≫ hM.inverseTrace hB, fun T I γ => ?_, fun U hU => ?_⟩
  · refine (restrictObs_ev (underlying (hM.idealDomain B))
      (γ ≫ MonoidalClosed.curry u ≫ hM.inverseTrace hB) I).symm.trans ?_
    have k : (γ ≫ MonoidalClosed.curry u ≫ hM.inverseTrace hB) ≫
        restrictObs (underlying (hM.idealDomain B)) = γ ≫ MonoidalClosed.curry u := by
      rw [Category.assoc, Category.assoc, inverseTrace_restrictObs, Category.comp_id]
    rw [k]
    exact Code.curry_ev u I γ
  · rw [← cancel_mono (hM.observationIso hB).hom, observationIso_hom, Category.assoc,
      inverseTrace_restrictObs, Category.comp_id]
    refine Code.ext fun T γ I => ?_
    rw [← Category.assoc γ U]
    exact (restrictObs_ev (underlying (hM.idealDomain B)) (γ ≫ U) I).trans
      ((hU I γ).trans (Code.curry_ev u I γ).symm)

end Restriction

/-! ### The function object and the enumerable subsets -/

open ObservedDcpo (pts)

/-- **Theorem 36.3: `R_F : O_F ≅ Σ^P`.** -/
def computationObsIso : ((FunctionObject.observed σ 𝒩 hM.dominance).obs : C) ≅
    (ihom (pts (FunctionObject.observed σ 𝒩 hM.dominance) : C)).obj (σ : C) :=
  hM.observationIso 𝒩.isFiniteData_graphs

theorem computationObsIso_hom : hM.computationObsIso.hom =
    restrictObs (underlying (FunctionObject.observed σ 𝒩 hM.dominance)) := rfl

/-- **`U_u(I) ⇔ ∃g : G [I(g) ∧ u(↓g)]`** on all ideals of finite graphs. -/
theorem mem_computationObsIso_inv
    (u : T ⟶ (ihom (pts (FunctionObject.observed σ 𝒩 hM.dominance) : C)).obj (σ : C))
    (J : T ⟶ FunctionObject.carrier ρ 𝒩) :
    Upper.Mem (FunctionObject.pres ρ 𝒩).rounded J (u ≫ hM.computationObsIso.inv ≫
        (FunctionObject.observed σ 𝒩 hM.dominance).obs.arrow) ↔
      Locally T (fun S e => ∃ g : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier,
        (FunctionObject.pres ρ 𝒩).Mem g (e ≫ J) ∧
          Truth.Holds ρ (lift (g ≫ hM.principal 𝒩.isFiniteData_graphs) (e ≫ u) ≫
            (ihom.ev (pts (FunctionObject.observed σ 𝒩 hM.dominance) : C)).app (σ : C) ≫
              σ.arrow)) :=
  hM.mem_inverseTrace 𝒩.isFiniteData_graphs u J

/-- **Theorem 36.3: `O_W ≅ Σ^W`.** -/
def subsetsObsIso : ((EnumerableSubsets.observed σ 𝒩 hM.dominance).obs : C) ≅
    (ihom (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)).obj (σ : C) :=
  hM.observationIso 𝒩.isFiniteData_subsets

theorem subsetsObsIso_hom : hM.subsetsObsIso.hom =
    restrictObs (underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)) := rfl

/-- **`U_u(I) ⇔ ∃F : Fin(N) [I(F) ∧ u(↓F)]`** on all ideals of finite subsets. -/
theorem mem_subsetsObsIso_inv
    (u : T ⟶ (ihom (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)).obj (σ : C))
    (J : T ⟶ EnumerableSubsets.carrier ρ 𝒩) :
    Upper.Mem (EnumerableSubsets.pres ρ 𝒩).rounded J (u ≫ hM.subsetsObsIso.inv ≫
        (EnumerableSubsets.observed σ 𝒩 hM.dominance).obs.arrow) ↔
      Locally T (fun S e => ∃ F : S ⟶ (EnumerableSubsets.basis ρ 𝒩).carrier,
        (EnumerableSubsets.pres ρ 𝒩).Mem F (e ≫ J) ∧
          Truth.Holds ρ (lift (F ≫ hM.principal 𝒩.isFiniteData_subsets) (e ≫ u) ≫
            (ihom.ev (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)).app (σ : C) ≫
              σ.arrow)) :=
  hM.mem_inverseTrace 𝒩.isFiniteData_subsets u J

/-! ## Corollary 36.5 -/

section NotObservable

open FunctionObject

omit [HasFiniteCoproducts C] in
/-- The total identity function is an effective point of `F`. -/
theorem chainSup_points : (pts (observed σ 𝒩 hM.dominance)).Factors (chainSup ρ 𝒩) := by
  rw [chainSup_eq_idPoint 𝒩 hM.dominance hM.bot_mem hM.overt, ← Category.id_comp
    (idPoint σ 𝒩 hM.dominance hM.bot_mem hM.overt).map.f.arrow]
  refine factors_pts_comp _ ?_
  have k := ObservedDcpo.terminal_point_effective (ρ := ρ) (σ := σ) (T := 𝟙_ C) hM.dominance
  rw [toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C))] at k
  exact k

/-- **Corollary 36.5: totality is not a `Σ`-predicate on `P`**, which is the last assertion of
Example 30.6. By Theorem 36.3, if it held at the total identity function it would hold at a finite
graph below some `g_k`. -/
theorem totality_not_admissible (h : Admissible ρ σ
    (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ)
      (pull (pts (observed σ 𝒩 hM.dominance)).arrow (totalLocus ρ 𝒩)))) :
    Truth.Degenerate ρ Γ := by
  let i : Γ ⟶ (pts (observed σ 𝒩 hM.dominance) : C) :=
    toUnit Γ ≫ (pts (observed σ 𝒩 hM.dominance)).factorThru _ hM.chainSup_points
  have hi : i ≫ (pts (observed σ 𝒩 hM.dominance)).arrow = toUnit Γ ≫ chainSup ρ 𝒩 := by
    rw [Category.assoc, Subobject.factorThru_arrow]
  have hT : (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ)
      (pull (pts (observed σ 𝒩 hM.dominance)).arrow (totalLocus ρ 𝒩))).Factors
        (lift i (𝟙 Γ)) := by
    rw [holds_pull, holds_pull, lift_fst, hi]
    exact holds_precomp (total_chainSup 𝒩) _
  refine degenerate_of_locally (((hM.factors_iff_principal 𝒩.isFiniteData_graphs h i (𝟙 Γ)).mp
    hT).bind fun S e ⟨g, hg, hg'⟩ => ?_)
  have hg₁ : (pres ρ 𝒩).Mem g ((e ≫ toUnit Γ ≫ chainIdeal ρ 𝒩) ≫ (pres ρ 𝒩).sup.arrow) := by
    have k : e ≫ i ≫ (pts (observed σ 𝒩 hM.dominance)).arrow =
        (e ≫ toUnit Γ ≫ chainIdeal ρ 𝒩) ≫ (pres ρ 𝒩).sup.arrow := by
      rw [hi]
      simp only [Category.assoc]
    rw [← k]
    exact hg
  have hg₂ : (totalLocus ρ 𝒩).Factors (g ≫ (pres ρ 𝒩).basic.arrow) := by
    rw [holds_pull, holds_pull, lift_fst, Category.assoc] at hg'
    have k := hM.principal_arrow 𝒩.isFiniteData_graphs
    exact (congrArg (fun f => (totalLocus ρ 𝒩).Factors (g ≫ f)) k).mp hg'
  refine (((pres ρ 𝒩).mem_sup _ g).mp hg₁).bind fun V d ⟨J, hJ, hgJ⟩ => ?_
  rw [← Category.assoc e, ← Category.assoc d, FunctionObject.mem_chainIdeal,
    factors_chainLocus] at hJ
  refine hJ.map fun W c ⟨k, hk⟩ => degenerate_of_total_le 𝒩 (k := k)
    (J := (c ≫ d ≫ g) ≫ (pres ρ 𝒩).basic.arrow) ?_ ?_
  · have hle : (pres ρ 𝒩).rounded.relates ((c ≫ d ≫ g) ≫ (pres ρ 𝒩).basic.arrow) (c ≫ J) :=
      (pres ρ 𝒩).basic_le (hgJ.reindex c)
    exact (pres ρ 𝒩).rounded.trans hle hk
  · rw [Category.assoc, Category.assoc]
    exact holds_precomp (holds_precomp hg₂ d) c

variable (𝒩) in
/-- The property of being the nowhere-defined element of `P`. -/
def isUndefined : Subobject (pts (observed σ 𝒩 hM.dominance) : C) :=
  pull (lift (𝟙 _) (toUnit _ ≫ undefined σ 𝒩 hM.dominance hM.bot_mem hM.overt)) (graph (𝟙 _))

omit [HasFiniteCoproducts C] in
theorem holds_isUndefined (I : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) :
    (hM.isUndefined 𝒩).Factors I ↔
      I = toUnit T ≫ undefined σ 𝒩 hM.dominance hM.bot_mem hM.overt := by
  rw [isUndefined, holds_pull, comp_lift, factors_graph_id, Category.comp_id, comp_toUnit_assoc]

/-- **Corollary 36.5: being the nowhere-defined element is not a `Σ`-predicate on `P`.** It would
be an upper predicate containing the least element, hence would hold at a total constant
function. -/
theorem undefined_not_admissible (L : ∀ A : C, PartialMapClassifier ρ σ A) (h : Admissible ρ σ
    (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ) (hM.isUndefined 𝒩))) :
    Truth.Degenerate ρ Γ := by
  have k := hM.sigma_upper hM.isDomain_computation.cpo h
    (undefined_le 𝒩 hM.dominance hM.bot_mem hM.overt
      (𝒩.zeroAt Γ ≫ constantFn σ 𝒩 hM.dominance hM.bot_mem hM.overt L)) (𝟙 Γ)
    (by rw [holds_pull, lift_fst, holds_isUndefined])
  rw [holds_pull, lift_fst, holds_isUndefined] at k
  have hm := (mem_constantFn 𝒩 hM.dominance hM.bot_mem hM.overt L (𝒩.zeroAt Γ) (𝒩.zeroAt Γ)
    (𝒩.zeroAt Γ)).mpr rfl
  rw [k] at hm
  exact (mem_undefined ..).mp hm

end NotObservable

end ModelPrinciples

end EffectiveDomainTheory
