import EffectiveDomainTheory.PartialFunctions.IdealDomains
import EffectiveDomainTheory.PartialFunctions.FiniteEnumerations
import EffectiveDomainTheory.PartialFunctions.FunctionPoints
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain

/-!
# Identification of the intrinsic function domain (Proposition 35.9)

* The effective points of the algebraic dcpo `Idl(B)` are `JΣ B`, as Ω-categories
  (`AbstractBasis.algebraicPointsIso`).
* `FunctionObject.computation` is `P = P_C = PtΣ(F)` with the inclusion order. It is `JΣ G`
  (`FunctionObject.computationIso`) and `(LΣ N)^N` ordered by graph inclusion
  (`FunctionObject.partialFunctionsIso`, the order form of (30.2)).
* `EnumerableSubsets.computation` is `W = PtΣ(W)`. It is `JΣ Fin(N)`
  (`EnumerableSubsets.computationIso`) and `Σ^N` ordered by inclusion
  (`EnumerableSubsets.sigmaSubsetsIso`).
* **Proposition 35.9.** Under the model principles of §35.2, `P = JΣ G ≅ (LΣ N)^N` is the
  countable-ideal completion `ω Idl(G)` (`ModelPrinciples.computationCountableIso`) and is a domain
  (`ModelPrinciples.isDomain_computation`, `ModelPrinciples.isDomain_partialFunctions`). The same
  holds for `W = JΣ Fin(N) ≅ Σ^N` (`ModelPrinciples.subsetsCountableIso`,
  `ModelPrinciples.isDomain_subsets`, `ModelPrinciples.isDomain_sigmaSubsets`), and
  `Σ ≅ JΣ 2 = ω Idl(2)` is a domain (`ModelPrinciples.sigmaCountableIso`,
  `ModelPrinciples.isDomain_sigma`).

All the identifications are isomorphisms of internal Ω-categories, so they hold in every parameter
context.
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

/-! ## Effective points of an algebraic presentation -/

namespace AbstractBasis

private theorem algebraic_incl_proj (B : OmegaCat ρ) :
    (algebraic ρ B).incl.arrow ≫ (algebraic ρ B).proj.arrow = 𝟙 (algebraic ρ B).rounded.carrier :=
  congrArg (fun f => f.f.arrow) (algebraic ρ B).inclScott_projScott

private theorem algebraic_proj_incl (B : OmegaCat ρ) :
    (algebraic ρ B).proj.arrow ≫ (algebraic ρ B).incl.arrow = 𝟙 (Ideal.obj B).carrier :=
  congrArg OmegaFunctor.arrow ((algebraic ρ B).proj_incl.trans (algebraic_ext B))

/-- An element of `Idl(B)` is an effective point exactly when it is an admitted ideal. -/
theorem factors_algebraic_points (hD : IsDominance ρ σ) {B : OmegaCat ρ}
    (hB : IsSemidecidableBasis σ B)
    (I : T ⟶ (algebraic ρ B).rounded.carrier) :
    (Points.points σ (algebraic ρ B).rounded ((algebraic ρ B).obs σ)).Factors I ↔
      (Admitted.locus σ B).Factors (I ≫ (algebraic ρ B).incl.arrow) := by
  rw [algebraic_points hD ((algebraic_isEffective_iff B).mpr ⟨hB.overt, hB.classified⟩),
    factors_sigmaRounded_iff, Admitted.factors_locus_iff hD hB]
  rfl

/-- **`PtΣ(Idl B) ≅ JΣ B`** for an overt poset `B` with `Σ`-classified order: both are the ideals
with semidecidable membership. -/
def algebraicPointsIso (hD : IsDominance ρ σ) {B : OmegaCat ρ} (hB : IsSemidecidableBasis σ B) :
    (algebraic ρ B).rounded.induced
        (Points.points σ (algebraic ρ B).rounded ((algebraic ρ B).obs σ)).arrow ≅
      (Admitted.submonad ρ σ).obj B :=
  OmegaCat.inducedIsoOfInverse (Q := Ideal.obj B)
    (Points.points σ (algebraic ρ B).rounded ((algebraic ρ B).obs σ)) (Admitted.locus σ B)
    (algebraic ρ B).incl (algebraic ρ B).proj
    ((factors_algebraic_points hD hB _).mp (Subobject.factors_self _))
    ((factors_algebraic_points hD hB _).mpr (by
      rw [Category.assoc, algebraic_proj_incl, Category.comp_id]
      exact Subobject.factors_self _))
    (by rw [algebraic_incl_proj, Category.comp_id])
    (by rw [algebraic_proj_incl, Category.comp_id])

/-- The comparison does not change the underlying ideal. -/
theorem algebraicPointsIso_hom_arrow (hD : IsDominance ρ σ) {B : OmegaCat ρ}
    (hB : IsSemidecidableBasis σ B) :
    (algebraicPointsIso hD hB).hom.arrow ≫ (Admitted.locus σ B).arrow =
      (Points.points σ (algebraic ρ B).rounded ((algebraic ρ B).obs σ)).arrow ≫
        (algebraic ρ B).incl.arrow :=
  OmegaCat.inducedIsoOfInverse_hom_arrow (Q := Ideal.obj B) ..

end AbstractBasis

/-! ## The function object -/

namespace FunctionObject

open FiniteGraph FinitePower
open ObservedDcpo (pts)

variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ)

variable (σ) in
/-- **The computation object** `P = P_C = PtΣ(F)` with the inclusion order. -/
abbrev computation : OmegaCat ρ := (pres ρ 𝒩).rounded.induced (pts (observed σ 𝒩 hD)).arrow

theorem rounded_relates_iff_graph (I J : T ⟶ carrier ρ 𝒩) :
    (pres ρ 𝒩).rounded.relates I J ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p ((e ≫ I) ≫ graph ρ 𝒩) → Mem ρ p ((e ≫ J) ≫ graph ρ 𝒩) := by
  constructor
  · exact fun h S e p hp => graph_mono 𝒩 ((pres ρ 𝒩).rounded.reindex e h) hp
  · intro h
    refine ((pres ρ 𝒩).rounded_relates I J).mpr fun S e b hb => ?_
    rw [mem_iff_le_graph] at hb ⊢
    intro V v p hp
    have k := h (v ≫ e) p (by simpa only [Category.assoc] using hb v p hp)
    simpa only [Category.assoc] using k

variable (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **`P = JΣ G`.** -/
def computationIso : computation σ 𝒩 hD ≅ (Admitted.submonad ρ σ).obj (FiniteGraph.obj ρ 𝒩) :=
  AbstractBasis.algebraicPointsIso hD (FiniteGraph.isSemidecidableBasis 𝒩 hD hbot hN)

variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- The graphs `{((n, m), φ) | φ(n) = η m}` of the `Σ`-partial functions. -/
def functionGraphs : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (ihom 𝒩.N).obj (L 𝒩.N).obj) :=
  partialFamily 𝒩 (L := L) (MonoidalClosed.uncurry (𝟙 ((ihom 𝒩.N).obj (L 𝒩.N).obj)))

theorem holds_functionGraphs (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (φ : T ⟶ (ihom 𝒩.N).obj (L 𝒩.N).obj) :
    Family.Holds (functionGraphs 𝒩 L) p φ ↔
      lift (p ≫ fst _ _) φ ≫ MonoidalClosed.uncurry (𝟙 _) = (p ≫ snd _ _) ≫ (L 𝒩.N).defined :=
  holds_partialFamily 𝒩 _ p φ

/-- **The object `(LΣ N)^N` of `Σ`-partial functions**, ordered by graph inclusion. -/
abbrev partialFunctions : OmegaCat ρ := Family.inclusionCategory ρ (functionGraphs 𝒩 L)

private theorem holds_pointsHom (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (I : T ⟶ (pts (observed σ 𝒩 hD) : C)) :
    Family.Holds (functionGraphs 𝒩 L) p (I ≫ pointsHom σ 𝒩 hD L hbot hN) ↔
      Mem ρ p ((I ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) := by
  rw [holds_functionGraphs, ← lift_uncurry_comp, Category.comp_id, pointsHom_value,
    lift_comp_fst_snd]

private theorem mem_pointsInv (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (φ : T ⟶ (ihom 𝒩.N).obj (L 𝒩.N).obj) :
    Mem ρ p ((φ ≫ pointsInv σ 𝒩 hD L hbot hN ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) ↔
      Family.Holds (functionGraphs 𝒩 L) p φ := by
  rw [holds_functionGraphs, ← mem_graph_pointsInv 𝒩 hD L hbot hN, lift_comp_fst_snd]

/-- **(30.2) with its order: `P ≅ (LΣ N)^N`** as internal posets. -/
def partialFunctionsIso : computation σ 𝒩 hD ≅ partialFunctions 𝒩 L where
  hom := OmegaFunctor.ofArrow (pointsHom σ 𝒩 hD L hbot hN) fun T I J h => by
    refine (Family.inclusion_relates ..).mpr fun S e p hp => ?_
    have h := (rounded_relates_iff_graph 𝒩 _ _).mp ((OmegaCat.induced_relates ..).mp h) e p
    rw [← Category.assoc, holds_pointsHom] at hp ⊢
    simpa only [Category.assoc] using h (by simpa only [Category.assoc] using hp)
  inv := OmegaFunctor.ofArrow (pointsInv σ 𝒩 hD L hbot hN) fun T φ ψ h => by
    refine (OmegaCat.induced_relates ..).mpr
      ((rounded_relates_iff_graph 𝒩 _ _).mpr fun S e p hp => ?_)
    have k := (Family.inclusion_relates ..).mp h e p
    rw [← mem_pointsInv 𝒩 hD hbot hN, ← mem_pointsInv 𝒩 hD hbot hN] at k
    simpa only [Category.assoc] using k (by simpa only [Category.assoc] using hp)
  hom_inv_id := OmegaFunctor.ext (pointsIso σ 𝒩 hD L hbot hN).hom_inv_id
  inv_hom_id := OmegaFunctor.ext (pointsIso σ 𝒩 hD L hbot hN).inv_hom_id

end FunctionObject

/-! ## The object of enumerable subsets -/

namespace EnumerableSubsets

open FinitePower
open ObservedDcpo (pts)

variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ)

variable (σ) in
/-- **The computation object** `W = PtΣ(W)` with the inclusion order. -/
abbrev computation : OmegaCat ρ := (pres ρ 𝒩).rounded.induced (pts (observed σ 𝒩 hD)).arrow

variable (ρ σ) in
/-- **`Σ^N`**, as the enumerable subsets inside `Ω^N`, ordered by inclusion. -/
abbrev sigmaSubsets : OmegaCat ρ := (subsets ρ 𝒩).induced (sigmaPower σ 𝒩.N).arrow

variable (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **`W = JΣ Fin(N)`.** -/
def computationIso : computation σ 𝒩 hD ≅ (Admitted.submonad ρ σ).obj (basis ρ 𝒩) :=
  AbstractBasis.algebraicPointsIso hD (isSemidecidableBasis 𝒩 hD hbot hN)

private theorem union_finSubsets : union ρ 𝒩 ≫ finSubsets ρ 𝒩 = 𝟙 (carrier ρ 𝒩) :=
  congrArg OmegaFunctor.arrow (unionIso ρ 𝒩).hom_inv_id

private theorem finSubsets_union :
    finSubsets ρ 𝒩 ≫ union ρ 𝒩 = 𝟙 (Power (Ω := Ω) 𝒩.N) :=
  congrArg OmegaFunctor.arrow (unionIso ρ 𝒩).inv_hom_id

/-- **`W ≅ Σ^N`** as internal posets, by union. -/
def sigmaSubsetsIso : computation σ 𝒩 hD ≅ sigmaSubsets ρ σ 𝒩 :=
  OmegaCat.inducedIsoOfInverse (P := (pres ρ 𝒩).rounded) (Q := subsets ρ 𝒩)
    (pts (observed σ 𝒩 hD)) (sigmaPower σ 𝒩.N) (unionIso ρ 𝒩).hom (unionIso ρ 𝒩).inv
    (by
      rw [unionIso_hom_arrow]
      exact union_sigma 𝒩 hD hbot hN _ (Subobject.factors_self _))
    (by
      rw [unionIso_inv_arrow]
      exact finSubsets_points 𝒩 hD hbot hN _ (Subobject.factors_self _))
    (by rw [unionIso_hom_arrow, unionIso_inv_arrow, union_finSubsets, Category.comp_id])
    (by rw [unionIso_hom_arrow, unionIso_inv_arrow, finSubsets_union, Category.comp_id])

end EnumerableSubsets

/-! ## The two-element chain -/

namespace Two

private theorem holds_iff (x : T ⟶ (obj ρ).carrier) :
    Truth.Holds ρ (x ≫ (Truth.decidable ρ).arrow) ↔ x = toUnit T ≫ one ρ :=
  ⟨eq_one_of_holds, fun h => by rw [h, Category.assoc]; exact holds_one _⟩

/-- The order of the two-element chain is decidable. -/
theorem isDecidable_matrix : Truth.IsDecidable ρ (obj ρ).matrix := by
  refine ((isDecidable_support (ρ := ρ) (fst (obj ρ).carrier (obj ρ).carrier)).implies
    (isDecidable_support (ρ := ρ) (snd _ _))).of_eq (Matrix.eq_of_pairs fun T x y => ?_)
  rw [holds_implies]
  refine Iff.trans ?_ (relates_iff x y).symm
  simp only [holds_support, comp_lift, lift_fst, lift_snd, ← Category.assoc, holds_iff]

theorem obj_separated : (obj ρ).IsSeparated := OmegaCat.induced_separated (Truth.separated ρ) _

end Two

/-! ## Proposition 35.9 -/

namespace ModelPrinciples

open NumeralObject

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]
include hM

/-- The finite partial graphs: `JΣ G` is a domain. -/
theorem isDomain_graphs : 𝒩.IsDomain ((Admitted.submonad ρ σ).obj (FiniteGraph.obj ρ 𝒩)) :=
  hM.isDomain_admitted (FiniteGraph.enumerate ρ 𝒩) (FiniteGraph.obj_separated 𝒩)
    (FiniteGraph.isDecidable_matrix 𝒩) ⟨FiniteGraph.empty ρ 𝒩, fun _ => FiniteGraph.empty_le 𝒩⟩

/-- **Proposition 35.9: `P = ω Idl(G)`.** -/
def computationCountableIso : FunctionObject.computation σ 𝒩 hM.dominance ≅
    𝒩.countableCompletion (FiniteGraph.obj ρ 𝒩) :=
  FunctionObject.computationIso 𝒩 hM.dominance hM.bot_mem hM.overt ≪≫
    hM.countableIso (FiniteGraph.enumerate ρ 𝒩) (FiniteGraph.isDecidable_matrix 𝒩)
      (isDecidable_graph_of_order (FiniteGraph.obj_separated 𝒩) (FiniteGraph.isDecidable_matrix 𝒩))

/-- **Proposition 35.9 (Identification of the intrinsic function domain).** The computation object
`P = P_C` is a domain. -/
theorem isDomain_computation : 𝒩.IsDomain (FunctionObject.computation σ 𝒩 hM.dominance) :=
  hM.isDomain_graphs.of_iso
    (FunctionObject.computationIso 𝒩 hM.dominance hM.bot_mem hM.overt).symm

/-- **Proposition 35.9**: the object `(LΣ N)^N` of effective partial functions is a domain. -/
theorem isDomain_partialFunctions (L : ∀ A : C, PartialMapClassifier ρ σ A) :
    𝒩.IsDomain (FunctionObject.partialFunctions 𝒩 L) :=
  hM.isDomain_computation.of_iso
    (FunctionObject.partialFunctionsIso 𝒩 hM.dominance hM.bot_mem hM.overt L)

/-- The finite subsets: `JΣ Fin(N)` is a domain. -/
theorem isDomain_finiteSubsets :
    𝒩.IsDomain ((Admitted.submonad ρ σ).obj (EnumerableSubsets.basis ρ 𝒩)) :=
  hM.isDomain_admitted (EnumerableSubsets.enumerate ρ 𝒩) (EnumerableSubsets.basis_separated 𝒩)
    (EnumerableSubsets.isDecidable_matrix 𝒩)
    ⟨EnumerableSubsets.bot ρ 𝒩, fun _ => EnumerableSubsets.bot_le 𝒩⟩

/-- **Proposition 35.9: `W = ω Idl(Fin N)`.** -/
def subsetsCountableIso : EnumerableSubsets.computation σ 𝒩 hM.dominance ≅
    𝒩.countableCompletion (EnumerableSubsets.basis ρ 𝒩) :=
  EnumerableSubsets.computationIso 𝒩 hM.dominance hM.bot_mem hM.overt ≪≫
    hM.countableIso (EnumerableSubsets.enumerate ρ 𝒩) (EnumerableSubsets.isDecidable_matrix 𝒩)
      (isDecidable_graph_of_order (EnumerableSubsets.basis_separated 𝒩)
        (EnumerableSubsets.isDecidable_matrix 𝒩))

/-- **Proposition 35.9**: the computation object `W` is a domain. -/
theorem isDomain_subsets : 𝒩.IsDomain (EnumerableSubsets.computation σ 𝒩 hM.dominance) :=
  hM.isDomain_finiteSubsets.of_iso
    (EnumerableSubsets.computationIso 𝒩 hM.dominance hM.bot_mem hM.overt).symm

/-- **Proposition 35.9**: `Σ^N` is a domain. -/
theorem isDomain_sigmaSubsets : 𝒩.IsDomain (EnumerableSubsets.sigmaSubsets ρ σ 𝒩) :=
  hM.isDomain_subsets.of_iso
    (EnumerableSubsets.sigmaSubsetsIso 𝒩 hM.dominance hM.bot_mem hM.overt)

/-- The two-element chain: `JΣ 2` is a domain. -/
theorem isDomain_two : 𝒩.IsDomain ((Admitted.submonad ρ σ).obj (Two.obj ρ)) :=
  hM.isDomain_admitted (𝒩.isZero ρ) Two.obj_separated Two.isDecidable_matrix
    ⟨Two.zero ρ, fun _ => Two.zero_le⟩

/-- **Proposition 35.9: `Σ ≅ ω Idl(2)`**, where `2` is ordered as a chain. -/
def sigmaCountableIso : SemidecidableUpper.sigma ρ σ ≅ 𝒩.countableCompletion (Two.obj ρ) :=
  (Two.freeSigmaIso hM.dominance hM.bot_mem hM.overt_two).symm ≪≫
    hM.countableIso (𝒩.isZero ρ) Two.isDecidable_matrix
      (isDecidable_graph_of_order Two.obj_separated Two.isDecidable_matrix)

/-- **Proposition 35.9**: the object `Σ` of Rosolini truth values is a domain. -/
theorem isDomain_sigma : 𝒩.IsDomain (SemidecidableUpper.sigma ρ σ) :=
  hM.isDomain_two.of_iso (Two.freeSigmaIso hM.dominance hM.bot_mem hM.overt_two)

end ModelPrinciples

end EffectiveDomainTheory
