import EffectiveDomainTheory.AdmissibilityCoreflection
import EffectiveDomainTheory.Compactness
import EffectiveDomainTheory.InitialObservations
import EffectiveDomainTheory.PartialityComparisons
import EffectiveDomainTheory.GlobalEffectivePoints
import EffectiveDomainTheory.PartialObservations
import EffectiveDomainTheory.CompositionRows
import EffectiveDomainTheory.ExecutionCertificates
import EffectiveDomainTheory.RawApplication
import EffectiveDomainTheory.ParameterTraces
import EffectiveDomainTheory.RationalPoints
import EffectiveDomainTheory.NativeRegisters
import EffectiveDomainTheory.RelativeNative

/-!
# The smaller comparisons in `Eff`

The standalone manuscript states Theorem 2.3, Lemma 6.3, Propositions 5.4, 6.5, 6.7, 14.4, 33.1,
40.10 and 43.4, Remark 5.3, Lemma 6.6, Example 19.13, display (41.4) and Theorem 4.16 in the
effective topos. Their proofs are generic: in any category with pullbacks, in any topos with a
dominance or with the model principles, or for every register realization. This file states them in
`Eff = RT(K₁, K₁)` and proves them from those results.

`Σ` is the `Σ` of `RT(K₁, K₁)`, the semidecidable truth values of `Eff`
(`NativeComparison.sigmaTruth_native`), with the dominance `rosoliniDominance`. Its members are the
countable disjunctions of decidable truth values (`isRosolini`). The model principles of `Eff` are
`IsNumerical.modelPrinciples` at `NativeComparison.isNumerical_native`. The `Σ`-partial map
classifiers are the constructed `PartialSingleton.classifier` (`partialClassifier_eff`). Register
computability in `Eff` is `NativeComparison.registerRealization`.

* Theorem 2.3: `coreflection_adj_eff`, `coreflection_fullyFaithful_eff`, `coreflection_counit_eff`,
  `coreflection_domain_eff`, `coreflection_le_domain_eff`, `coreflection_substitute_eff`,
  `coreflection_iterated_eff`, `coreflection_domain_comp_eff`, `coreflection_iterated_assoc_eff`,
  `coreflection_iterated_unit_eff`.
* Proposition 6.5, maximal positive domains: `positiveDomain_existsOn_eff`,
  `positiveDomain_forallOn_eff`, `positiveDomain_substitute_eff`.
* Lemma 6.3 and Proposition 6.5, compact half: `positiveForall_substitute_eff`,
  `relativelyCompact_comp_eff`, `relativelyCompact_of_isPullback_eff`,
  `relativelyCompact_of_cover_eff`, `compact_of_cover_eff`.
* Lemma 6.6 and Proposition 6.7: `admissible_boundedForall_eff`, `admissible_boundedExists_eff`,
  `relativelyCompact_fin_eff`, `relativelyOvert_fin_eff`, `relativelyCompact_finite_eff`,
  `relativelyOvert_finite_eff`, `overt_listProduct_eff`, `compact_listProduct_eff`,
  `relativelyOvert_tower_eff`, `relativelyCompact_tower_eff`.
* Remark 5.3: `not_isDisjointUnion_eff`, `not_optionIso_eff`.
* Proposition 5.4: `parRestriction_eff`, `parHomEquiv_eff`.
* Proposition 14.4: `initial_isPullback_eff`, `initial_homOfComponents_eff`.
* Example 19.13: `lowerRealGlobalPoints_eff`, through `globalSubobjectEquiv`.
* Proposition 33.1: `outputTest_eq_eff`, `admissible_outputTest_eff`, `outputTest_comp_eff`,
  `outputTest_comp_top_eff`.
* Display (41.4): `compMatrix_row_principal_eff`, `compMatrix_mono_eff`.
* Theorem 4.16: `exists_V_iff_eff`, `primrec_V_eff`, `isDecidable_certFamily_eff`,
  `existsOn_certFamily_eff`, `existsOn_certFamily_pair_eff`, `certDomain_eq_domFamily_eff`.
* Proposition 40.10: `rawApplication_domain` is stated in `Eff` (RawApplication);
  `implemented_domain_eff`.
* Proposition 43.4: `exists_namedStages_eff`, `parameterImplementation_eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic Descent

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "𝒩ₑ" => modelNumerals.{0, v} K₁
local notation "R₀" => NativeComparison.registerRealization

/-! ## Theorem 2.3 -/

/-- **Theorem 2.3 in `Eff`**: composition with `m` is left adjoint to pullback along `m`. -/
abbrev coreflection_adj_eff {M H : Effₑ} (m : M ⟶ H) : Over.map m ⊣ Over.pullback m :=
  Coreflection.adj m

/-- **Theorem 2.3 in `Eff`**: for a mono `m`, `Σ_m` is fully faithful. -/
def coreflection_fullyFaithful_eff {M H : Effₑ} (m : M ⟶ H) [Mono m] :
    (Over.map m).FullyFaithful :=
  Coreflection.mapFullyFaithful m

/-- **Theorem 2.3 in `Eff`**: the counit at `f : T → H` is the mono `T ×_H M ↪ T`. -/
theorem coreflection_counit_eff {M H : Effₑ} (m : M ⟶ H) [Mono m] (f : Over H) :
    ((Coreflection.adj m).counit.app f).left = pullback.fst f.hom m ∧
      Mono ((Coreflection.adj m).counit.app f).left :=
  ⟨Coreflection.counit_left m f, inferInstance⟩

/-- **Theorem 2.3 in `Eff`**: the counit is the largest subobject of `T` on which `f` admits an
`M`-representative. -/
theorem coreflection_domain_eff {M H T S : Effₑ} (m : M ⟶ H) [Mono m] (f : T ⟶ H) (i : S ⟶ T) :
    (Coreflection.domain m f).Factors i ↔ ∃ u : S ⟶ M, u ≫ m = i ≫ f :=
  Coreflection.factors_domain_iff m f i

/-- **Theorem 2.3 in `Eff`**: maximality, among subobjects of `T`. -/
theorem coreflection_le_domain_eff {M H T : Effₑ} (m : M ⟶ H) [Mono m] (f : T ⟶ H)
    (P : Subobject T) :
    P ≤ Coreflection.domain m f ↔ ∃ u : (P : Effₑ) ⟶ M, u ≫ m = P.arrow ≫ f :=
  Coreflection.le_domain_iff m f P

/-- **Theorem 2.3 in `Eff`**: the construction is stable under substitution. -/
theorem coreflection_substitute_eff {M H T T' : Effₑ} (m : M ⟶ H) [Mono m] (g : T' ⟶ T)
    (f : T ⟶ H) :
    (Subobject.pullback g).obj (Coreflection.domain m f) = Coreflection.domain m (g ≫ f) :=
  Coreflection.domain_substitute m g f

/-- **Theorem 2.3 in `Eff`**: iterated admissibility is the one-step pullback, by the canonical
pullback-pasting isomorphism with the same specified projections. -/
theorem coreflection_iterated_eff {M₁ M₂ H : Effₑ} (m₁ : M₁ ⟶ H) (m₂ : M₂ ⟶ M₁) (f : Over H) :
    ((Coreflection.iterated m₁ m₂).hom.app f).left ≫ pullback.fst _ m₂ ≫ pullback.fst f.hom m₁ =
        pullback.fst f.hom (m₂ ≫ m₁) ∧
      ((Coreflection.iterated m₁ m₂).hom.app f).left ≫ pullback.snd _ m₂ =
        pullback.snd f.hom (m₂ ≫ m₁) :=
  ⟨Coreflection.iterated_fst m₁ m₂ f, Coreflection.iterated_snd m₁ m₂ f⟩

/-- **Theorem 2.3 in `Eff`**: the iterated counit and the one-step counit are the same subobject. -/
theorem coreflection_domain_comp_eff {M₁ M₂ H T : Effₑ} (m₁ : M₁ ⟶ H) (m₂ : M₂ ⟶ M₁)
    [Mono m₁] [Mono m₂] (f : T ⟶ H) :
    Subobject.mk (pullback.fst (pullback.snd f m₁) m₂ ≫ pullback.fst f m₁) =
      Coreflection.domain (m₂ ≫ m₁) f :=
  Coreflection.domain_comp m₁ m₂ f

/-- **Theorem 2.3 in `Eff`**: the pasting isomorphisms are coherently associative. -/
theorem coreflection_iterated_assoc_eff {M₁ M₂ M₃ H : Effₑ} (m₁ : M₁ ⟶ H) (m₂ : M₂ ⟶ M₁)
    (m₃ : M₃ ⟶ M₂) (f : Over H) :
    (Coreflection.iterated (m₂ ≫ m₁) m₃).hom.app f ≫
        (Over.pullback m₃).map ((Coreflection.iterated m₁ m₂).hom.app f) ≫
        (Coreflection.iterated m₂ m₃).inv.app ((Over.pullback m₁).obj f) ≫
        (Coreflection.iterated m₁ (m₃ ≫ m₂)).inv.app f =
      eqToHom (by simp) :=
  Coreflection.iterated_assoc m₁ m₂ m₃ f

/-- **Theorem 2.3 in `Eff`**: the pasting isomorphisms are unital. -/
theorem coreflection_iterated_unit_eff {M₁ H : Effₑ} (m₁ : M₁ ⟶ H) (f : Over H) :
    ((Coreflection.iterated (𝟙 H) m₁).hom.app f ≫
        (Over.pullback m₁).map ((Slice.reindexId H).hom.app f) = eqToHom (by simp)) ∧
      ((Coreflection.iterated m₁ (𝟙 M₁)).hom.app f ≫
        (Slice.reindexId M₁).hom.app ((Over.pullback m₁).obj f) = eqToHom (by simp)) :=
  ⟨Coreflection.iterated_leftUnit m₁ f, Coreflection.iterated_rightUnit m₁ f⟩

/-! ## Proposition 6.5: maximal positive domains -/

/-- **Proposition 6.5 in `Eff`**: a subfamily admits a `Σ`-valued restriction of `∃` exactly when
it factors through the maximal positive domain. -/
theorem positiveDomain_existsOn_eff {X F S : Effₑ} (P : Subobject (X ⊗ F)) (s : S ⟶ F) :
    (Coreflection.positiveDomain σₑ ((ρₑ).homEquiv.symm (existsOn X P))).Factors s ↔
      Admissible ρₑ σₑ (existsOn X ((Subobject.pullback (X ◁ s)).obj P)) :=
  Coreflection.factors_positiveDomain_existsOn σₑ P s

/-- **Proposition 6.5 in `Eff`**: the same for `∀`. -/
theorem positiveDomain_forallOn_eff {X F S : Effₑ} (P : Subobject (X ⊗ F)) (s : S ⟶ F) :
    (Coreflection.positiveDomain σₑ ((ρₑ).homEquiv.symm (forallOn ρₑ X P))).Factors s ↔
      Admissible ρₑ σₑ (forallOn ρₑ X ((Subobject.pullback (X ◁ s)).obj P)) :=
  Coreflection.factors_positiveDomain_forallOn σₑ P s

/-- **Proposition 6.5 in `Eff`**: pointwise in any remaining variables. -/
theorem positiveDomain_substitute_eff {F F' : Effₑ} (g : F' ⟶ F)
    (q : F ⟶ truthValues.{0, v} K₁) :
    (Subobject.pullback g).obj (Coreflection.positiveDomain σₑ q) =
      Coreflection.positiveDomain σₑ (g ≫ q) :=
  Coreflection.positiveDomain_substitute σₑ g q

/-! ## Lemma 6.3 and Proposition 6.5: relative compactness -/

/-- **Lemma 6.3 in `Eff`**: the restricted universal quantifiers satisfy Beck–Chevalley. -/
theorem positiveForall_substitute_eff {U V X Y : Effₑ} {a : U ⟶ X} {b : U ⟶ V} {f : X ⟶ Y}
    {g : V ⟶ Y} (sq : IsPullback a b f g) (hf : PreservesPositiveForall ρₑ σₑ f)
    (hb : PreservesPositiveForall ρₑ σₑ b) (P : PositivePredicate ρₑ σₑ X) :
    positivePullback g (positiveForall f hf P) = positiveForall b hb (positivePullback a P) :=
  EffectiveDomainTheory.positiveForall_substitute sq hf hb P

/-- **Proposition 6.5 in `Eff`**: relatively compact maps are closed under composition. -/
theorem relativelyCompact_comp_eff {X Y Z : Effₑ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : RelativelyCompact ρₑ σₑ f) (hg : RelativelyCompact ρₑ σₑ g) :
    RelativelyCompact ρₑ σₑ (f ≫ g) :=
  hf.comp hg

/-- **Proposition 6.5 in `Eff`**: relatively compact maps are closed under pullback. -/
theorem relativelyCompact_of_isPullback_eff {P X Y Z : Effₑ} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback a b f g) (hf : RelativelyCompact ρₑ σₑ f) :
    RelativelyCompact ρₑ σₑ b :=
  hf.of_isPullback sq

/-- **Proposition 6.5 in `Eff`**: relatively over a base, a regular epimorphism with compact domain
has compact codomain. -/
theorem relativelyCompact_of_cover_eff {X Y Z : Effₑ} (q : X ⟶ Y) [IsRegularEpi q] {f : Y ⟶ Z}
    (h : RelativelyCompact ρₑ σₑ (q ≫ f)) : RelativelyCompact ρₑ σₑ f :=
  RelativelyCompact.of_cover q h

/-- **Proposition 6.5 in `Eff`**: a regular epimorphism with compact domain has compact codomain,
with the quantifier of the codomain computed on the domain. -/
theorem compact_of_cover_eff {X Y : Effₑ} (q : X ⟶ Y) [IsRegularEpi q]
    (hX : Compact ρₑ σₑ X) : Compact ρₑ σₑ Y ∧ ∀ {T : Effₑ} (P : Subobject (Y ⊗ T)),
      forallOn ρₑ Y P = forallOn ρₑ X ((Subobject.pullback (q ▷ T)).obj P) :=
  ⟨Compact.of_cover q hX, fun P => Compact.forallOn_cover q P⟩

/-! ## Lemma 6.6 and Proposition 6.7 -/

/-- **Lemma 6.6 in `Eff`**: `∀ i < k` of a `Σ`-valued family is `Σ`-valued, uniformly in `k` and in
the parameters. -/
theorem admissible_boundedForall_eff {Γ : Effₑ} {D : Subobject ((𝒩ₑ).N ⊗ Γ)}
    (hD : Admissible ρₑ σₑ D) : Admissible ρₑ σₑ ((𝒩ₑ).boundedForall ρₑ D) :=
  NumeralObject.admissible_boundedForall isRosolini hD

/-- **Proposition 6.7 in `Eff`**: the same for `∃ i < k`. -/
theorem admissible_boundedExists_eff {Γ : Effₑ} {D : Subobject ((𝒩ₑ).N ⊗ Γ)}
    (hD : Admissible ρₑ σₑ D) : Admissible ρₑ σₑ ((𝒩ₑ).boundedExists D) :=
  NumeralObject.admissible_boundedExists isRosolini hD

/-- **Lemma 6.6 in `Eff`**: for `Fin(n) → 1`, uniformly for `n` varying in any context, universal
quantification restricts to `Σ`. -/
theorem relativelyCompact_fin_eff : RelativelyCompact ρₑ σₑ (𝒩ₑ).finFamily :=
  NumeralObject.relativelyCompact_fin isRosolini

/-- **Proposition 6.7 in `Eff`**: existential quantification along `Fin(n)` is positive, uniformly
in `n`. -/
theorem relativelyOvert_fin_eff : RelativelyOvert ρₑ σₑ (𝒩ₑ).finFamily :=
  NumeralObject.relativelyOvert_fin isRosolini

/-- **Lemma 6.6 in `Eff`**: finite decidable families are `Σ`-compact, uniformly in their length. -/
theorem relativelyCompact_finite_eff {Γ : Effₑ} {D : Subobject ((𝒩ₑ).N ⊗ Γ)} {n : Γ ⟶ (𝒩ₑ).N}
    (hdec : Truth.IsDecidable ρₑ D) (hb : (𝒩ₑ).IsBounded D n) :
    RelativelyCompact ρₑ σₑ (D.arrow ≫ snd (𝒩ₑ).N Γ) :=
  NumeralObject.relativelyCompact_finite isRosolini hdec hb

/-- **Proposition 6.7 in `Eff`**: both quantifiers of a displayed finite decidable family are
positive, uniformly in its length. -/
theorem relativelyOvert_finite_eff {Γ : Effₑ} {D : Subobject ((𝒩ₑ).N ⊗ Γ)} {n : Γ ⟶ (𝒩ₑ).N}
    (hdec : Truth.IsDecidable ρₑ D) (hb : (𝒩ₑ).IsBounded D n) :
    RelativelyOvert ρₑ σₑ (D.arrow ≫ snd (𝒩ₑ).N Γ) :=
  NumeralObject.relativelyOvert_finite isRosolini hdec hb

/-- **Proposition 6.7 in `Eff`**: finite products of overt objects are overt. -/
theorem overt_listProduct_eff (L : List Effₑ) (h : ∀ X ∈ L, Overt ρₑ σₑ X) :
    Overt ρₑ σₑ (listProduct L) :=
  Overt.listProduct L h

/-- **Lemma 6.6 in `Eff`**: finite products of compact objects are compact. -/
theorem compact_listProduct_eff (L : List Effₑ) (h : ∀ X ∈ L, Compact ρₑ σₑ X) :
    Compact ρₑ σₑ (listProduct L) :=
  Compact.listProduct L h

/-- **Proposition 6.7 in `Eff`**: finite iterated dependent sums of relatively overt families are
relatively overt, by successive existential projection. -/
theorem relativelyOvert_tower_eff (X : ℕ → Effₑ) (f : ∀ i, X (i + 1) ⟶ X i)
    (hf : ∀ i, RelativelyOvert ρₑ σₑ (f i)) (n : ℕ) : RelativelyOvert ρₑ σₑ (towerMap X f n) :=
  RelativelyOvert.tower X f hf n

/-- **Proposition 6.5 in `Eff`**: the same for relatively compact families. -/
theorem relativelyCompact_tower_eff (X : ℕ → Effₑ) (f : ∀ i, X (i + 1) ⟶ X i)
    (hf : ∀ i, RelativelyCompact ρₑ σₑ (f i)) (n : ℕ) :
    RelativelyCompact ρₑ σₑ (towerMap X f n) :=
  RelativelyCompact.tower X f hf n

/-! ## Remark 5.3 and Proposition 5.4 -/

/-- The `Σ`-partial map classifiers of `Eff` (Proposition 5.1). -/
abbrev partialClassifier_eff (A : Effₑ) : PartialMapClassifier ρₑ σₑ A :=
  PartialSingleton.classifier hDₑ A

/-- **Remark 5.3 in `Eff`**: the defined part `N ↪ LΣ N` has no complementary summand. -/
theorem not_isDisjointUnion_eff {X : Effₑ} (i : X ⟶ (partialClassifier_eff (𝒩ₑ).N).obj) :
    ¬ FiniteSums.IsDisjointUnion ρₑ i (partialClassifier_eff (𝒩ₑ).N).defined := fun h =>
  not_degenerate_unit.{0, v} K₁
    (ModelPrinciples.degenerate_of_isDisjointUnion
      (IsNumerical.modelPrinciples.{v} NativeComparison.isNumerical_native)
      partialClassifier_eff h _)

/-- **Remark 5.3 in `Eff`**: `LΣ N` is not `1 + N` with the defined part as the right summand. -/
theorem not_optionIso_eff :
    ¬ ∃ e : (partialClassifier_eff (𝒩ₑ).N).obj ≅ 𝟙_ Effₑ ⨿ (𝒩ₑ).N,
      (partialClassifier_eff (𝒩ₑ).N).defined ≫ e.hom = coprod.inr := fun ⟨e, he⟩ =>
  not_degenerate_unit.{0, v} K₁
    (ModelPrinciples.degenerate_of_optionIso
      (IsNumerical.modelPrinciples.{v} NativeComparison.isNumerical_native)
      partialClassifier_eff e he _)

/-- **Proposition 5.4 in `Eff`**: the restriction equations hold in `Par(Eff)`, the partial maps
with arbitrary mono domains. -/
def parRestriction_eff : Restriction (PartialMapClassifier.Par ρₑ) :=
  PartialMapClassifier.parRestriction ρₑ

/-- **Proposition 5.4 in `Eff`**: the arrows of `Par(Eff)` are the spans with a mono domain. -/
def parHomEquiv_eff (X Y : Effₑ) :
    (Σ D : Subobject X, (D : Effₑ) ⟶ Y) ≃
      ((Kleisli.mk (PartialMapClassifier.liftingMonad (isDominance_top (ρ := ρₑ))
          (fun A => PartialSingleton.classifier isDominance_top A)) X) ⟶
        (Kleisli.mk (PartialMapClassifier.liftingMonad (isDominance_top (ρ := ρₑ))
          (fun A => PartialSingleton.classifier isDominance_top A)) Y)) :=
  PartialMapClassifier.parHomEquiv X Y

/-! ## Proposition 14.4 -/

section Initial

variable {n : ℕ} {D : Ideal.Algebra ρₑ} (E : Fin n → ObservedDcpo ρₑ σₑ)
  (f : ∀ i, D ⟶ (E i).dcpo)

/-- **Proposition 14.4 in `Eff`**: the square `Pt D → ∏ Pt E_i` over `D → ∏ E_i` is cartesian, for
every finite family, including the empty one. -/
theorem initial_isPullback_eff :
    IsPullback (Initial.pointsTop E f) (ObservedDcpo.pts (Initial.observed E f)).arrow
      (Initial.pointsRight E) (Initial.carrierBottom E f) :=
  Initial.isPullback E f hDₑ

/-- **Proposition 14.4 in `Eff`**: `O_D` is the initial structure making the `f_i` effective. -/
def initial_homOfComponents_eff {X : ObservedDcpo ρₑ σₑ} (g : X.dcpo ⟶ D)
    (hg : ∀ i, ∃ k : X ⟶ E i, k.map = g ≫ f i) : X ⟶ Initial.observed E f :=
  Initial.homOfComponents g hg

end Initial

/-! ## Example 19.13 -/

/-- Global elements of a subobject are the global elements of the object that factor through
it, with the global element `1` of the realizability topos for the monoidal unit. -/
def globalSubobjectEquiv {p : RelativePCA ℕ} {X : RealizabilityObject.{0, v} p}
    (P : Subobject X) :
    (𝟙_ (RealizabilityObject.{0, v} p) ⟶ (P : RealizabilityObject.{0, v} p)) ≃
      {I : globalOne.{0, v} p ⟶ X // P.Factors I} where
  toFun x := ⟨(toUnit _ ≫ x) ≫ P.arrow, Subobject.factors_comp_arrow _⟩
  invFun I := globalOneIsTerminal.from _ ≫ P.factorThru I.val I.property
  left_inv x := by
    refine (cancel_mono P.arrow).mp ?_
    simp only [Category.assoc, Subobject.factorThru_arrow]
    rw [← Category.assoc, ← Category.assoc,
      toUnit_unique (globalOneIsTerminal.from _ ≫ toUnit _) (𝟙 _), Category.id_comp]
  right_inv I := Subtype.ext (by
    simp only [Category.assoc, Subobject.factorThru_arrow]
    rw [← Category.assoc, globalOneIsTerminal.hom_ext (toUnit _ ≫ globalOneIsTerminal.from _) (𝟙 _),
      Category.id_comp])

/-- **Example 19.13 in `Eff`**: `ED(Eff)(1, D) ≅ Eff(1, Pt D)` for the rational-cut domain `D`,
and these global effective points are the lower semicomputable extended reals with nonempty
rational lower cut. -/
def lowerRealGlobalPoints_eff :
    (ObservedDcpo.terminal (ρ := truthRepresentation.{0, 0} (p := K₁))
        (σ := sigmaTruth.{0, 0} K₁) ⟶
        (ratOrder.{0, 0} K₁).presentation.observed rosoliniDominance) ≃
      {x : EReal // x ≠ ⊥ ∧ LowerSemicomputable none x} :=
  ((ObservedDcpo.globalPointsEquiv rosoliniDominance _).trans
    (globalSubobjectEquiv (ObservedDcpo.pts
      ((ratOrder.{0, 0} K₁).presentation.observed rosoliniDominance)))).trans effGlobalPoints

/-! ## Proposition 33.1 -/

section Output

variable {T U U' X Y Z : Effₑ}

/-- **Proposition 33.1 in `Eff`**: the output test of `f : X ⇀ Y` at `V` is
`x ↦ ∃a:[p(x)] V(u_x(a))`. -/
theorem outputTest_eq_eff {f : X ⟶ (partialClassifier_eff Y).obj} {p : U ⟶ X} {u : U ⟶ Y}
    (s : IsPullback u p (partialClassifier_eff Y).defined f) (V : Subobject Y) :
    PartialMapClassifier.outputTest partialClassifier_eff f V =
      (Subobject.«exists» p).obj ((Subobject.pullback u).obj V) :=
  PartialMapClassifier.outputTest_eq partialClassifier_eff s V

/-- **Proposition 33.1 in `Eff`**: the output test of a positive `V` is positive. -/
theorem admissible_outputTest_eff (f : X ⟶ (partialClassifier_eff Y).obj) {V : Subobject Y}
    (hV : Admissible ρₑ σₑ V) :
    Admissible ρₑ σₑ (PartialMapClassifier.outputTest partialClassifier_eff f V) :=
  PartialMapClassifier.admissible_outputTest partialClassifier_eff hDₑ f hV

/-- **Proposition 33.1 in `Eff`**: the output test of `gf` is the substitution into `f` of the
output test of `g`. -/
theorem outputTest_comp_eff (f : X ⟶ (partialClassifier_eff Y).obj)
    (g : Y ⟶ (partialClassifier_eff Z).obj) (W : Subobject Z) :
    PartialMapClassifier.outputTest partialClassifier_eff
        (f ≫ PartialMapClassifier.bind hDₑ partialClassifier_eff g) W =
      PartialMapClassifier.outputTest partialClassifier_eff f
        (PartialMapClassifier.outputTest partialClassifier_eff g W) :=
  PartialMapClassifier.outputTest_comp partialClassifier_eff hDₑ f g W

/-- **Proposition 33.1 in `Eff`**: the extent of `gf` is exactly the composite extent (5.2). -/
theorem outputTest_comp_top_eff {f : X ⟶ (partialClassifier_eff Y).obj}
    {g : Y ⟶ (partialClassifier_eff Z).obj} {p : U ⟶ X} {u : U ⟶ Y} {q : U' ⟶ Y} {w : U' ⟶ Z}
    (s : IsPullback u p (partialClassifier_eff Y).defined f)
    (t : IsPullback w q (partialClassifier_eff Z).defined g) :
    PartialMapClassifier.outputTest partialClassifier_eff
        (f ≫ PartialMapClassifier.bind hDₑ partialClassifier_eff g) ⊤ =
      (Subobject.«exists» p).obj ((Subobject.pullback u).obj ((Subobject.«exists» q).obj ⊤)) :=
  PartialMapClassifier.outputTest_comp_top partialClassifier_eff hDₑ s t

end Output

/-! ## Display (41.4) -/

/-- **Display (41.4) in `Eff`**: `M((a, b), c) ⇔ c ⊆ a ∘ b`, and each row is the principal ideal
`↓(a ∘ b)` of finite graphs. -/
theorem compMatrix_row_principal_eff {T : Effₑ}
    (c : T ⟶ (FiniteGraph.obj ρₑ 𝒩ₑ).carrier)
    (w : T ⟶ (FunctionObject.witnessCat ρₑ 𝒩ₑ).carrier) :
    ((FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w) ↔
      (FiniteGraph.obj ρₑ 𝒩ₑ).relates c (w ≫ FunctionObject.compGraph ρₑ 𝒩ₑ)) ∧
    ((FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w) ↔
      Ideal.Mem (FiniteGraph.obj ρₑ 𝒩ₑ) c
        ((w ≫ FunctionObject.compGraph ρₑ 𝒩ₑ) ≫
          (Ideal.yoneda (FiniteGraph.obj ρₑ 𝒩ₑ)).arrow)) :=
  ⟨FunctionObject.factors_compMatrix_iff 𝒩ₑ c w, FunctionObject.compMatrix_row_principal 𝒩ₑ c w⟩

/-- **Display (41.4) in `Eff`**: the matrix is monotone in both input graphs. -/
theorem compMatrix_mono_eff {T : Effₑ} (c : T ⟶ (FiniteGraph.obj ρₑ 𝒩ₑ).carrier)
    {w w' : T ⟶ (FunctionObject.witnessCat ρₑ 𝒩ₑ).carrier}
    (h : (FunctionObject.witnessCat ρₑ 𝒩ₑ).relates w w')
    (hw : (FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w)) :
    (FunctionObject.compMatrix ρₑ 𝒩ₑ).Factors (lift c w') :=
  FunctionObject.compMatrix_mono 𝒩ₑ c h hw

/-! ## Theorem 4.16 -/

/-- **Theorem 4.16 for the registers of `Eff`**: the existential support of the verifier is the
graph of universal evaluation. -/
theorem exists_V_iff_eff {e x y : ℕ} :
    (∃ t, Registers.V none e x y t = 1) ↔ Registers.Eval none e x y :=
  Registers.exists_V_iff

/-- **Theorem 4.16 for the registers of `Eff`**: the verifier is primitive recursive. -/
theorem primrec_V_eff : Oracle.PrimrecIn (Registers.Syntax.oracle none) fun w =>
    Registers.V none (Oracle.fstN w) (Oracle.fstN (Oracle.sndN w))
      (Oracle.fstN (Oracle.sndN (Oracle.sndN w))) (Oracle.sndN (Oracle.sndN (Oracle.sndN w))) :=
  Registers.primrec_V none

/-- **Theorem 4.16 in `Eff`**: the verifier is a decidable predicate on `N⁴`. -/
theorem isDecidable_certFamily_eff : Truth.IsDecidable ρₑ (certFamily.{v} R₀) :=
  isDecidable_certFamily R₀

/-- **Theorem 4.16 in `Eff`**: `∃t V(e, x, y, t)` is the graph `U(x, e, y)` of universal
evaluation. -/
theorem existsOn_certFamily_eff :
    existsOn (𝒩ₑ).N (pull (certShape.{v} K₁) (certFamily.{v} R₀)) = universalFamily.{v} R₀ :=
  existsOn_certFamily R₀

/-- **Theorem 4.16 in `Eff`**: `∃y, t V(e, x, y, t)` is the domain of universal evaluation. -/
theorem existsOn_certFamily_pair_eff :
    existsOn ((𝒩ₑ).N ⊗ (𝒩ₑ).N) (pull (supportShape.{v} K₁) (certFamily.{v} R₀)) =
      domFamily.{v} R₀ :=
  existsOn_certFamily_pair R₀

/-- **Theorem 4.16 in `Eff`**: the semidecision searching the certificates `⟨y, t⟩` has exactly the
domain of universal evaluation as its support. -/
theorem certDomain_eq_domFamily_eff : certDomain.{v} R₀ = domFamily.{v} R₀ :=
  certDomain_eq_domFamily R₀

/-! ## Proposition 40.10 -/

/-- **Proposition 40.10 in `Eff`, second sentence.** For `q : N → X` with projective source and a
cover `r : D ↠ Y`, a presented semantic operation `U : X ⇀ Y` has an implementation `f : N ⇀ D`
whose domain is the pullback of the operation's domain, separately from raw convergence. -/
theorem implemented_domain_eff {N X D Y : Effₑ} (hN : RegularProjective N) (q : N ⟶ X)
    (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (partialClassifier_eff Y).obj) :
    ∃ f : N ⟶ (partialClassifier_eff D).obj, Adequate hDₑ partialClassifier_eff q r U f ∧
      domainOf partialClassifier_eff f =
        (Subobject.pullback q).obj (domainOf partialClassifier_eff U) ∧
      ∀ ⦃W : Effₑ⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y),
        n ≫ f = d ≫ (partialClassifier_eff D).defined →
          (n ≫ q) ≫ U = y ≫ (partialClassifier_eff Y).defined → d ≫ r = y :=
  implemented_domain partialClassifier_eff hN q r U

/-! ## Proposition 43.4 -/

/-- A fixed choice of the recursive tests on codes of finite graphs for the registers of `Eff`. -/
def codeData_eff : CodeData.{v} R₀ := (nonempty_codeData R₀).some

/-- **Proposition 43.4 in `Eff`, the stream on names**: a `Σ`-predicate on indices and a
partitioned parameter object has one total recursive staged semidecision `θ(ε(x), e, s)` on
parameter names, extensional at every name when the predicate is saturated along `q`. -/
theorem exists_namedStages_eff {V : Assembly.{0, v} K₁} [V.IsPartitioned]
    {K : Subobject ((𝒩ₑ).N ⊗ Assembly.quotientObject V)} (hK : Admissible ρₑ σₑ K)
    (hs : Saturated (programCover.{v} R₀) K) :
    ∃ θ : ℕ → ℕ, Oracle.TotalIn (Registers.Syntax.oracle none) θ ∧ NamedStages K θ ∧
      ∀ x : V, Extensional none θ (Assembly.realizer V x) := by
  obtain ⟨θ, hθ, hθK⟩ := exists_namedStages R₀ hK
  exact ⟨θ, hθ, hθK, fun x => hθK.extensional R₀ hs x⟩

/-- **Proposition 43.4 in `Eff`.** A `Σ`-predicate `K` on `N × Γ` saturated along `q` has a
partitioned parameter cover `c` and a single total recursive stream on its names for the pullback
of `K`. The trace and its extension implement the parameterized instance of Theorem 36.3
(`CodeData.factors_iff_trace`, `CodeData.factors_trace_enum`), and the construction descends
along `c`. -/
theorem parameterImplementation_eff {Γ : Effₑ} {K : Subobject ((𝒩ₑ).N ⊗ Γ)}
    (hK : Admissible ρₑ σₑ K) (hs : Saturated (programCover.{v} R₀) K) :
    ∃ (V : Assembly.{0, v} K₁) (_ : V.IsPartitioned) (c : Assembly.quotientObject V ⟶ Γ)
      (_ : IsRegularEpi c) (θ : ℕ → ℕ), Oracle.TotalIn (Registers.Syntax.oracle none) θ ∧
        NamedStages (pull ((𝒩ₑ).N ◁ c) K) θ ∧
        (∀ x : V, Extensional none θ (Assembly.realizer V x)) ∧
        codeData_eff.trace (pull ((𝒩ₑ).N ◁ c) K) =
          pull (Gr.{v} K₁ ◁ c) (codeData_eff.trace K) ∧
        K = (Subobject.«exists» ((𝒩ₑ).N ◁ c)).obj (pull ((𝒩ₑ).N ◁ c) K) ∧
        codeData_eff.trace K = (Subobject.«exists» (Gr.{v} K₁ ◁ c)).obj
          (codeData_eff.trace (pull ((𝒩ₑ).N ◁ c) K)) :=
  codeData_eff.exists_parameterImplementation hK hs

end EffectiveDomainTheory.Relative
