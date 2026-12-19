import EffectiveDomainTheory.AutomaticExtension
import EffectiveDomainTheory.OracleEnumeration
import EffectiveDomainTheory.FiniteSums

/-!
# The intrinsic theorems in the effective and oracle-effective toposes (§§6.6–6.8)

The model theorems of §§6.6–6.8 are proved from the model principles in the files before this one.
Here they are stated in the models, with no hypothesis left.

* `SyntheticModel ρ 𝒩` is the statement of Theorem 6.32: fixed points of maps and of total
  relations on countably generated ω-cppos, and continuity of maps into domains, in every
  parameter context.
* `IntrinsicTheory hM L` lists the further statements about the function object
  `P = PtΣ(F) ≅ (LΣ N)ᴺ` and the enumerable subsets `W ≅ Σᴺ`: Lemma 6.33, Proposition 6.35,
  Theorems 6.37 and 6.38, Corollaries 6.39 and 6.40, and Proposition 6.41 for every presentation
  of `P` and of `W`.
* `NativeComparison.syntheticModel` and `NativeComparison.intrinsicTheory` are the instances in the
  effective topos, `Oracle.syntheticModel` and `Oracle.intrinsicTheory` those in
  `RT(K₁^Z, K₁^Z)`, for every `Z ⊆ ℕ`.

A statement "there is no such arrow" is internal: if it exists in a context, the context is
degenerate. The global context of a realizability topos is not (`Relative.not_degenerate_unit`), so
the plain forms follow: `NativeComparison.halting_undecidable` and `Oracle.halting_undecidable`.

Theorem 6.31 (`FixedPoints.lawvere`), Lemma 6.34 (`NumeralObject.IsCofinalSearch`), Lemma 6.36
(`FixedPoints.decision_constant`) and Proposition 6.41 (`Relational.transport`) hold in every topos
and need no instance.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic

section General

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C]

open ObservedPreorder (underlying restrictObs)
open ObservedDcpo (pts ptMap')
open FunctionObject

/-! ## The statements -/

variable (ρ) in
/-- **Theorem 6.32 (Synthetic model theorem)**, as a statement about a topos with numerals. The
parameters are the objects `Γ`. -/
structure SyntheticModel (𝒩 : NumeralObject C) : Prop where
  /-- Every countably generated ω-cppo has the fixed-point property. -/
  fixedPoints : ∀ ⦃D : OmegaCat ρ⦄, 𝒩.IsCountablyGenerated D → FixedPoints.HasFixedPoints D.carrier
  /-- Every total relation on it has a fixed point. -/
  relational : ∀ ⦃D : OmegaCat ρ⦄, 𝒩.IsCountablyGenerated D → Relational.HasFixedPoints D.carrier
  /-- Every map from an ω-cpo to a domain is monotone. -/
  monotone : ∀ ⦃X D : OmegaCat ρ⦄, 𝒩.IsOmegaCpo X → 𝒩.IsDomain D →
    ∀ ⦃Γ : C⦄ (f : X.carrier ⊗ Γ ⟶ D.carrier) ⦃T : C⦄ (x x' : T ⟶ X.carrier) (γ : T ⟶ Γ),
      X.relates x x' → D.relates (lift x γ ≫ f) (lift x' γ ≫ f)
  /-- It preserves increasing sequential suprema. -/
  continuous : ∀ ⦃X D : OmegaCat ρ⦄, 𝒩.IsOmegaCpo X → 𝒩.IsDomain D →
    ∀ ⦃Γ : C⦄ (f : X.carrier ⊗ Γ ⟶ D.carrier) ⦃T : C⦄ (a : 𝒩.N ⊗ T ⟶ X.carrier)
      (s : T ⟶ X.carrier) (γ : T ⟶ Γ), 𝒩.IsIncreasing X a → 𝒩.IsChainSup X a s →
        𝒩.IsIncreasing D (lift a (snd _ _ ≫ γ) ≫ f) ∧
          𝒩.IsChainSup D (lift a (snd _ _ ≫ γ) ≫ f) (lift s γ ≫ f)

variable {𝒩 : NumeralObject C}

/-- **Lemma 6.33, Proposition 6.35, Theorems 6.37 and 6.38, Corollaries 6.39 and 6.40 and
Proposition 6.41**, as statements about a model. `P` is the object of effective points of the
function object, `W` that of the enumerable subsets. -/
structure IntrinsicTheory (hM : ModelPrinciples ρ σ 𝒩)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) : Prop where
  /-- **Lemma 6.33**: `JΣ B = ω Idl(B)`. -/
  locus_eq : ∀ ⦃B : OmegaCat ρ⦄ (ν : 𝒩.N ⟶ B.carrier), IsRegularEpi ν →
    Truth.IsDecidable ρ B.matrix → Truth.IsDecidable ρ (graph (𝟙 B.carrier)) →
      Admitted.locus σ B = 𝒩.countableIdeals B
  /-- **Proposition 6.35**: `P ≅ ω Idl(G)`. -/
  computation_iso : Nonempty
    (computation σ 𝒩 hM.dominance ≅ 𝒩.countableCompletion (FiniteGraph.obj ρ 𝒩))
  /-- `P` is a domain. -/
  isDomain_computation : 𝒩.IsDomain (computation σ 𝒩 hM.dominance)
  /-- `(LΣ N)ᴺ`, ordered by inclusion of graphs, is the same domain. -/
  partialFunctions_iso : Nonempty (computation σ 𝒩 hM.dominance ≅ partialFunctions 𝒩 L)
  /-- `W ≅ ω Idl(Fin(N))`. -/
  subsets_iso : Nonempty (EnumerableSubsets.computation σ 𝒩 hM.dominance ≅
    𝒩.countableCompletion (EnumerableSubsets.basis ρ 𝒩))
  /-- `W` is a domain. -/
  isDomain_subsets : 𝒩.IsDomain (EnumerableSubsets.computation σ 𝒩 hM.dominance)
  /-- `Σᴺ`, ordered by inclusion, is the same domain. -/
  sigmaSubsets_iso : Nonempty (EnumerableSubsets.computation σ 𝒩 hM.dominance ≅
    EnumerableSubsets.sigmaSubsets ρ σ 𝒩)
  /-- `Σ ≅ ω Idl(2)`. -/
  sigma_iso : Nonempty (Positive.sigma ρ σ ≅ 𝒩.countableCompletion (Two.obj ρ))
  /-- `Σ` is a domain. -/
  isDomain_sigma : 𝒩.IsDomain (Positive.sigma ρ σ)
  /-- **Theorem 6.37**: decisions on `P` are constant. -/
  decision_computation : ∀ ⦃Γ : C⦄
    (d : (pts (observed σ 𝒩 hM.dominance) : C) ⊗ Γ ⟶ (Two.obj ρ).carrier),
      ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd _ Γ ≫ c
  /-- Decisions on `W` are constant. -/
  decision_subsets : ∀ ⦃Γ : C⦄
    (d : (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C) ⊗ Γ ⟶ (Two.obj ρ).carrier),
      ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd _ Γ ≫ c
  /-- The termination observation `H : P × N → Σ` has no Boolean classifier. -/
  halting_no_classifier : ∀ ⦃Γ : C⦄
    (b : ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) ⊗ Γ ⟶ (Two.obj ρ).carrier),
      (∀ ⦃T : C⦄ (x : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) (γ : T ⟶ Γ),
        lift x γ ≫ b = toUnit T ≫ Two.one ρ ↔
          Truth.Holds ρ (x ≫ halting σ 𝒩 hM.dominance hM.bot_mem hM.overt L ≫ σ.arrow)) →
      Truth.Degenerate ρ Γ
  /-- `H` has no complementary `Σ`-predicate. -/
  halting_no_complement : ∀ ⦃Γ : C⦄
    (K : Subobject (((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) ⊗ Γ)), Admissible ρ σ K →
      Truth.IsComplementary ρ (pull (fst ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) Γ)
        (ρ.homEquiv (halting σ 𝒩 hM.dominance hM.bot_mem hM.overt L ≫ σ.arrow))) K →
      Truth.Degenerate ρ Γ
  /-- Definedness on `LΣ N` has no Boolean classifier. -/
  defined_no_classifier : ∀ ⦃Γ : C⦄ (b : (L 𝒩.N).obj ⊗ Γ ⟶ (Two.obj ρ).carrier),
    Two.support b = pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined) →
      Truth.Degenerate ρ Γ
  /-- Definedness on `LΣ N` has no complementary `Σ`-predicate. -/
  defined_no_complement : ∀ ⦃Γ : C⦄ (K : Subobject ((L 𝒩.N).obj ⊗ Γ)), Admissible ρ σ K →
    Truth.IsComplementary ρ (pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined)) K →
      Truth.Degenerate ρ Γ
  /-- **Theorem 6.38**: restriction `O_F → Σ^P` is an isomorphism. -/
  isIso_restrict : IsIso (restrictObs (underlying (observed σ 𝒩 hM.dominance)))
  /-- Restriction `O_W → Σ^W` is an isomorphism. -/
  isIso_restrict_subsets :
    IsIso (restrictObs (underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)))
  /-- **Corollary 6.39**: every map `P → P` extends uniquely to an effective Scott map. -/
  extension : ∀ f : ((underlying (observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (observed σ 𝒩 hM.dominance)).points : C),
    ∃! F : observed σ 𝒩 hM.dominance ⟶ observed σ 𝒩 hM.dominance, ptMap' F = f
  /-- The same for `W → W`. -/
  extension_subsets :
    ∀ f : ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C),
    ∃! F : EnumerableSubsets.observed σ 𝒩 hM.dominance ⟶
      EnumerableSubsets.observed σ 𝒩 hM.dominance, ptMap' F = f
  /-- The same for `P → W`. -/
  extension_to_subsets : ∀ f : ((underlying (observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C),
    ∃! F : observed σ 𝒩 hM.dominance ⟶ EnumerableSubsets.observed σ 𝒩 hM.dominance, ptMap' F = f
  /-- The same for `W → P`. -/
  extension_from_subsets :
    ∀ f : ((underlying (EnumerableSubsets.observed σ 𝒩 hM.dominance)).points : C) ⟶
      ((underlying (observed σ 𝒩 hM.dominance)).points : C),
    ∃! F : EnumerableSubsets.observed σ 𝒩 hM.dominance ⟶ observed σ 𝒩 hM.dominance, ptMap' F = f
  /-- **Corollary 6.40**: totality is not a `Σ`-predicate on `P`. -/
  totality : ∀ ⦃Γ : C⦄, Admissible ρ σ (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ)
      (pull (pts (observed σ 𝒩 hM.dominance)).arrow (totalLocus ρ 𝒩))) → Truth.Degenerate ρ Γ
  /-- Being the nowhere-defined element is not a `Σ`-predicate on `P`. -/
  undefinedness : ∀ ⦃Γ : C⦄, Admissible ρ σ (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ)
      (hM.isUndefined 𝒩)) → Truth.Degenerate ρ Γ
  /-- **Proposition 6.41** for every presentation `q : C ↠ P`, numerical or not. -/
  transport : ∀ ⦃B : C⦄ (q : B ⟶ (pts (observed σ 𝒩 hM.dominance) : C)), Epi q → ∀ ⦃Γ : C⦄
    (h : B ⊗ Γ ⟶ (pts (observed σ 𝒩 hM.dominance) : C)),
      Locally Γ (fun S e => ∃ c : S ⟶ B, c ≫ q = lift c e ≫ h)
  /-- Proposition 6.41 for every presentation of `W`. -/
  transport_subsets : ∀ ⦃B : C⦄
    (q : B ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)), Epi q → ∀ ⦃Γ : C⦄
    (h : B ⊗ Γ ⟶ (pts (EnumerableSubsets.observed σ 𝒩 hM.dominance) : C)),
      Locally Γ (fun S e => ∃ c : S ⟶ B, c ≫ q = lift c e ≫ h)

namespace ModelPrinciples

variable (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- **Theorem 6.32 from the model principles.** -/
theorem syntheticModel : SyntheticModel ρ 𝒩 where
  fixedPoints _ hD := hM.hasFixedPoints hD
  relational _ hD := hM.relational_hasFixedPoints hD
  monotone _ _ hX hD _ f _ _ _ γ h := hM.monotone hX hD f h γ
  continuous _ _ hX hD _ f _ _ _ γ ha hs := hM.preserves_sup hX hD f ha hs γ

/-- **The intrinsic theory from the model principles.** -/
theorem intrinsicTheory (L : ∀ A : C, PartialMapClassifier ρ σ A) : IntrinsicTheory hM L where
  locus_eq _ ν _ hle heq := hM.locus_eq_countableIdeals ν hle heq
  computation_iso := ⟨hM.computationCountableIso⟩
  isDomain_computation := hM.isDomain_computation
  partialFunctions_iso := ⟨partialFunctionsIso 𝒩 hM.dominance hM.bot_mem hM.overt L⟩
  subsets_iso := ⟨hM.subsetsCountableIso⟩
  isDomain_subsets := hM.isDomain_subsets
  sigmaSubsets_iso := ⟨EnumerableSubsets.sigmaSubsetsIso 𝒩 hM.dominance hM.bot_mem hM.overt⟩
  sigma_iso := ⟨hM.sigmaCountableIso⟩
  isDomain_sigma := hM.isDomain_sigma
  decision_computation _ d := hM.decision_computation d
  decision_subsets _ d := hM.decision_subsets d
  halting_no_classifier _ b h := hM.halting_no_classifier L b h
  halting_no_complement Γ K _ h := by
    refine hM.halting_no_complement L (K := K) ?_
    have e : ρ.homEquiv (halting σ 𝒩 hM.dominance hM.bot_mem hM.overt L ≫ σ.arrow) =
        Partial.extent (L := L) (usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L) :=
      eq_of_holds fun T x => (holds_homEquiv_iff _ x).trans (holds_halting_iff_extent ..)
    rwa [e] at h
  defined_no_classifier _ b h := hM.defined_no_classifier L b h
  defined_no_complement _ _ _ h := hM.defined_no_complement L h
  isIso_restrict := hM.computationObsIso.isIso_hom
  isIso_restrict_subsets := hM.subsetsObsIso.isIso_hom
  extension f := hM.automatic_extension f
  extension_subsets f := hM.automatic_extension_subsets f
  extension_to_subsets f := hM.automatic_extension_computation_subsets f
  extension_from_subsets f := hM.automatic_extension_subsets_computation f
  totality _ h := hM.totality_not_admissible h
  undefinedness _ h := hM.undefined_not_admissible L h
  transport _ q _ _ h := Relational.transport ρ
    (hM.relational_hasFixedPoints hM.isDomain_computation.isCountablyGenerated) q h
  transport_subsets _ q _ _ h := Relational.transport ρ
    (hM.relational_hasFixedPoints hM.isDomain_subsets.isCountablyGenerated) q h

end ModelPrinciples

/-- `b : P × N → 2` decides halting: it is true exactly where the termination observation holds. -/
def IsHaltingDecision (hM : ModelPrinciples ρ σ 𝒩) (L : ∀ A : C, PartialMapClassifier ρ σ A)
    (b : (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N ⟶ (Two.obj ρ).carrier) : Prop :=
  ∀ ⦃T : C⦄ (x : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N),
    x ≫ b = toUnit T ≫ Two.one ρ ↔
      Truth.Holds ρ (x ≫ halting σ 𝒩 hM.dominance hM.bot_mem hM.overt L ≫ σ.arrow)

/-- **Halting is undecidable**, in a topos whose global context is not degenerate: no arrow
`P × N → 2` is the termination observation. -/
theorem IntrinsicTheory.halting_undecidable {hM : ModelPrinciples ρ σ 𝒩}
    {L : ∀ A : C, PartialMapClassifier ρ σ A} (h : IntrinsicTheory hM L)
    (h₁ : ¬ Truth.Degenerate ρ (𝟙_ C)) : ¬ ∃ b, IsHaltingDecision hM L b :=
  fun ⟨b, hb⟩ => h₁ (h.halting_no_classifier (fst _ _ ≫ b) fun T x γ => by
    rw [lift_fst_assoc]
    exact hb x)

end General

/-! ## The realizability toposes -/

namespace Relative

variable {A : Type u} (p : RelativePCA A)

/-- A realizability topos has finite coproducts. -/
instance : HasFiniteCoproducts (RealizabilityObject.{u, max u v} p) :=
  FiniteSums.hasFiniteCoproducts truthRepresentation.{u, v}

/-- **The global context of a realizability topos is not degenerate.** -/
theorem not_degenerate_unit : ¬ Truth.Degenerate truthRepresentation.{u, v}
    (𝟙_ (RealizabilityObject.{u, max u v} p)) := fun h =>
  (degenerate_quotientObject_iff.mp (h.comp
    (toUnit (Assembly.quotientObject (numerals.{u, v} p))))).false (ULift.up 0)

end Relative

namespace NativeComparison

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- The partial-map classifiers of the effective topos. -/
abbrev partialMaps (Y : RealizabilityObject.{0, v} K₁) :
    PartialMapClassifier truthRepresentation semidecidableTruth.{v} Y :=
  PartialSingleton.classifier modelPrinciples.dominance Y

/-- **Theorem 6.32 in the effective topos.** -/
theorem syntheticModel :
    SyntheticModel truthRepresentation.{0, v} (Relative.modelNumerals.{0, v} K₁) :=
  modelPrinciples.syntheticModel

/-- **The intrinsic theory of §§6.6–6.8 in the effective topos.** -/
theorem intrinsicTheory : IntrinsicTheory modelPrinciples.{v} partialMaps :=
  modelPrinciples.intrinsicTheory partialMaps

/-- **Halting is undecidable in the effective topos**, for partial functions themselves and not for
their programs. -/
theorem halting_undecidable :
    ¬ ∃ b, IsHaltingDecision modelPrinciples.{v} partialMaps b :=
  intrinsicTheory.{v}.halting_undecidable (Relative.not_degenerate_unit.{0, v} K₁)

end NativeComparison

namespace Oracle

variable (Z : Set ℕ)

/-- The partial-map classifiers of `RT(K₁^Z, K₁^Z)`. -/
abbrev partialMaps (Y : RealizabilityObject.{0, v} (algebra Z).absolute) :
    PartialMapClassifier truthRepresentation
      (Relative.sigmaTruth.{0, v} (algebra Z).absolute) Y :=
  PartialSingleton.classifier (modelPrinciples Z).dominance Y

/-- **Theorem 6.32 in `RT(K₁^Z, K₁^Z)`.** -/
theorem syntheticModel : SyntheticModel truthRepresentation.{0, v}
    (Relative.modelNumerals.{0, v} (algebra Z).absolute) :=
  (modelPrinciples Z).syntheticModel

/-- **The intrinsic theory of §§6.6–6.8 in `RT(K₁^Z, K₁^Z)`.** -/
theorem intrinsicTheory : IntrinsicTheory (modelPrinciples.{v} Z) (partialMaps Z) :=
  (modelPrinciples Z).intrinsicTheory (partialMaps Z)

/-- **Halting is undecidable in `RT(K₁^Z, K₁^Z)`.** -/
theorem halting_undecidable :
    ¬ ∃ b, IsHaltingDecision (modelPrinciples.{v} Z) (partialMaps Z) b :=
  (intrinsicTheory.{v} Z).halting_undecidable
    (Relative.not_degenerate_unit.{0, v} (algebra Z).absolute)

end Oracle

end EffectiveDomainTheory
