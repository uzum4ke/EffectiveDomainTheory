import EffectiveDomainTheory.MainTheorems.TheoremC
import EffectiveDomainTheory.Programs.CoveredSpanAssemblies
import EffectiveDomainTheory.Programs.ModestSorts
import EffectiveDomainTheory.Programs.OperationTerms
import EffectiveDomainTheory.Programs.SourceRefinements
import EffectiveDomainTheory.Programs.TermsEff
import EffectiveDomainTheory.Programs.UniformInterpretationEff
import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Semidecidability.RelativeNative
import EffectiveDomainTheory.DomainTheory.RoundedSeparation

/-!
# Theorem C in `Eff`

The manuscript, *Synthetic Computability via Effective Domain Theory*, states Theorem C (names,
implementations and terms) in the effective topos, in five parts. This file states the parts in
`Eff`, clause by clause, and proves them from the results of §§34 and 38–40.

A regular epimorphism `q : C ↠ X` presents `X` by names. For presentations `q` and `r : D ↠ Y`, a
map `h : C → D` implements `f : X → Y` when `r h = f q`.

* `TheoremC.Reindexing`: **(1)** presentations by names form a fibration over `Eff`, with reindexing
  by pullback.
* `TheoremC.Implementation L`: **(2)** total and `Σ`-partial maps are implemented on a refinement of
  the source names, and on the given names from a partitioned to a modest assembly. The quotients by
  equality of denotation are the categories of maps.
* `TheoremC.Operations L`: **(3)** evaluation, specialization, least fixed points, iteration and
  feedback are implemented on the domains with modest bases. Maps of these domains are equal when
  they agree on effective points.
* `TheoremC.Terms L`: **(4)** the terms built from these operations have substitution and quotation,
  and their interpretation on names agrees with the interpretation on elements, with domains.
* `TheoremC.SelfReference`: **(5)** the total computable function `rec` with `r x ≃ (t r) x`.
* `TheoremCEff L` contains the five parts and a field `sigma_eq` naming the `Σ` of `Eff`.
  `theoremC_eff` proves it.
* `retained_covered_spans_eff`: **Theorem 38.21(iv) in `Eff`**, the quotient on arbitrary names for
  every full subcategory of effective domains.

`Eff` is `RT(K₁, K₁)`, with the `Σ` of `NativeComparison.sigmaTruth_native` and the dominance
`Relative.rosoliniDominance` (see `TheoremAEff`). `L` is any classifier of `Σ`-partial maps of
`Eff`. A `Σ`-partial map `f : X ⇀ Y` is an arrow `X → L Y`, and `domainOf L f` is its domain. The
carriers of terms are types of the universe of the carriers of `Eff`.

"Without external choice" is a property of proofs. The dependency walks of the declarations used
for these clauses are recorded in [`docs/choice-free-audit.md`](../docs/choice-free-audit.md):
`CovPres.den_isEquivalence`, `PCovPres.den_isEquivalence`, `represents_implementation`,
`isRegularEpi_lifting_map`, `exists_modest_lift`, `ChoiceFree.exists_adequate`,
`exists_total_code` and `exists_partial_code`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w₁ w₂

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic
open ApproximationTheory CoherentSignature EffectiveBasis
open Admitted IdealSubmonad
open Partial (algebraMonad)
open PartialMapClassifier (liftingFunctor)
open PresentedComputation Relative
open Programs RawTree Compilers

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "Asmₑ" => Assembly.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => Relative.rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "hNₑ" => Relative.modelNumerals_overt.{0, v} (p := K₁)
set_option hygiene false in
local notation "Ptₑ" => (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρₑ σₑ ⥤ Effₑ)

/-- **Theorem 38.21(iv) in `Eff`.** For a full subcategory `𝒟` of effective domains, take the
presentations of the point objects `Pt D`, `D ∈ 𝒟`, with arbitrary name covers. Retaining the
semantic arrow together with a class of covered spans that denotes it gives a category equivalent
to `𝒟`, without projectivity of the names. Its quotient agrees with the semantic quotient of the
projective route, and between presentations whose names are assemblies every arrow is the class
of a tracked span, whose apex is a partitioned assembly. -/
theorem retained_covered_spans_eff
    (𝒟 : ObjectProperty (EffectiveDcpo ρₑ σₑ)) :
    (CovPresOver.proj (𝒟.ι ⋙ Ptₑ)).IsEquivalence ∧
    Nonempty (CovPresOver.retainedComparison (𝒟.ι ⋙ Ptₑ) ⋙ CovPresOver.proj (𝒟.ι ⋙ Ptₑ) ≅
      PresOver.semFunctor (𝒟.ι ⋙ Ptₑ)) ∧
    ∀ {X Y : Effₑ} {C D : Asmₑ} (q : Assembly.quotientObject C ⟶ X)
      [IsRegularEpi q] (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
      (φ : (⟨CovPres.assemblyPres C q⟩ : CovPres Effₑ) ⟶ ⟨CovPres.assemblyPres D r⟩),
      (⟦(CovPres.trackedCanonical q r (CovPres.Hom.denote φ)).toCoveredSpan⟧ :
        CovPres.Hom _ _) = φ :=
  ⟨inferInstance, ⟨CovPresOver.retainedComparisonProjIso⟩,
    fun q _ r _ φ => CovPres.mk_trackedCanonical q r φ⟩

namespace TheoremC

/-! ## (1) Reindexing names -/

/-- **Theorem C(1), reindexing names, in `Eff`.** An object of `Pres Eff` is a presentation
`q : C ↠ X`, and an arrow is a map `X → Y` with an implementation of it. -/
structure Reindexing : Prop where
  /-- "Presentations by names form a fibration over `Eff`." -/
  fibration : (PresOver.proj (𝟭 Effₑ)).IsFibered
  /-- "[…] with reindexing by pullback": the reindexing of `r : D ↠ Y` along `f : X → Y` is the
  pullback of `r`, and the projection to `D` is cartesian over `f`. -/
  pullback : ∀ (Q : Pres Effₑ) {X : Effₑ} (f : X ⟶ Q.base),
    (Q.pull f).base = X ∧
    IsPullback (Q.pullHom f).names (Q.pull f).cover Q.cover f ∧
    (PresOver.proj (𝟭 Effₑ)).IsStronglyCartesian f (Q.pullHom f)
  /-- The cartesian arrows are exactly the pullback squares. -/
  cartesian : ∀ {P Q : Pres Effₑ} (φ : P ⟶ Q),
    (PresOver.proj (𝟭 Effₑ)).IsStronglyCartesian φ.base φ ↔
      IsPullback φ.names P.cover Q.cover φ.base
  /-- The same over the effective dcpos and over the domains with modest bases, whose canonical name
  covers reindex cartesianly (Proposition 38.2, Theorem 39.1(1)). Inverse tracked approximable
  relations induce equivalent fibres (Proposition 29.3). -/
  domains :
    (PresOver.proj Ptₑ).IsFibered ∧
    (PresOver.proj (adPoints.{0, v} K₁)).IsFibered ∧
    (∀ {D E : SearchMod.{0, v} K₁} (f : D ⟶ E),
      (PresOver.proj (adPoints.{0, v} K₁)).IsStronglyCartesian f ((nameCover E).pullHom f)) ∧
    (∀ {X Y : TrackedApprox.{0, v} K₁} (f : TrackedApproximableRel X Y)
      (g : TrackedApproximableRel Y X),
      f.interpret ≫ g.interpret = @CategoryStruct.id (ApTrk.{0, v} K₁) _ X →
      g.interpret ≫ f.interpret = @CategoryStruct.id (ApTrk.{0, v} K₁) _ Y →
      Nonempty (Functor.Fiber (PresOver.proj (adPoints.{0, v} K₁)) (canonicalCover X).base ≌
        Functor.Fiber (PresOver.proj (adPoints.{0, v} K₁)) (canonicalCover Y).base))

/-! ## (2) Implementation after refinement -/

/-- `f : X → Y` has an implementation for all presentations of `X` and `Y`: after a refinement of
the names of `X`, and on the given names when they form a partitioned assembly and the names of `Y`
form a modest one. -/
structure Implemented {X Y : Effₑ} (f : X ⟶ Y) : Prop where
  /-- `r h = f q p` for some refinement `p : C' ↠ C` and some `h : C' → D`. -/
  refined : ∀ {C D : Effₑ} (q : C ⟶ X) [IsRegularEpi q] (r : D ⟶ Y) [IsRegularEpi r],
    ∃ (C' : Effₑ) (p : C' ⟶ C) (h : C' ⟶ D), IsRegularEpi p ∧ h ≫ r = p ≫ q ≫ f
  /-- `p = id` when `C` is partitioned and `D` is modest, with a tracked `h`. -/
  tracked : ∀ {C D : Asmₑ} [C.IsPartitioned] [D.IsModest] (q : Assembly.quotientObject C ⟶ X)
    [IsRegularEpi q] (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r],
    ∃ h : C ⟶ D, Assembly.quotientMap h ≫ r = q ≫ f

/-- `f : X ⇀ Y` has an implementation for all presentations of `X` and `Y`, with the same domain:
after a refinement of the names of `X`, and on the given names when they form a partitioned assembly
and the names of `Y` form a modest one. -/
structure PartiallyImplemented (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) {X Y : Effₑ}
    (f : X ⟶ (L Y).obj) : Prop where
  /-- `r h = f q p` and `dom h = (q p)⁻¹(dom f)` for some refinement `p : C' ↠ C` and some
  `h : C' ⇀ D`. -/
  refined : ∀ {C D : Effₑ} (q : C ⟶ X) [IsRegularEpi q] (r : D ⟶ Y) [IsRegularEpi r],
    ∃ (C' : Effₑ) (p : C' ⟶ C) (h : C' ⟶ (L D).obj), IsRegularEpi p ∧
      h ≫ (liftingFunctor hDₑ L).map r = p ≫ q ≫ f ∧
      domainOf L h = (Subobject.pullback (p ≫ q)).obj (domainOf L f)
  /-- `p = id` when `C` is partitioned and `D` is modest. -/
  onNames : ∀ {C D : Asmₑ} [C.IsPartitioned] [D.IsModest] (q : Assembly.quotientObject C ⟶ X)
    [IsRegularEpi q] (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r],
    ∃ h : Assembly.quotientObject C ⟶ (L (Assembly.quotientObject D)).obj,
      h ≫ (liftingFunctor hDₑ L).map r = q ≫ f ∧
      domainOf L h = (Subobject.pullback q).obj (domainOf L f)

/-- **Theorem C(2), implementation after refinement, in `Eff`.** -/
structure Implementation (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) : Prop where
  /-- "Every `f : X → Y` has an implementation on a refinement `p : C' ↠ C` of the source names […]
  For `C` a partitioned assembly and `D` a modest assembly one can take `p = id_C`." -/
  total : ∀ {X Y : Effₑ} (f : X ⟶ Y), Implemented f
  /-- "For `f : X ⇀ Y` with semidecidable domain, there is likewise a refinement and an
  implementation `h : C' ⇀ D` satisfying `r h = f q p` and `dom h = (q p)⁻¹(dom f)`." -/
  partialMaps : ∀ {X Y : Effₑ} (f : X ⟶ (L Y).obj), PartiallyImplemented L f
  /-- "In each case the quotient by equality of denotation recovers the corresponding category of
  maps." A covered span is an implementation on a refinement. Two of them have the same class
  exactly when they have the same denotation, and denotation is an equivalence with `Eff`
  (Theorem 38.4). -/
  quotient :
    (∀ {P Q : Pres Effₑ} {C' : Effₑ} (p : C' ⟶ P.names) [IsRegularEpi p] (h : C' ⟶ Q.names)
      (f : P.base ⟶ Q.base) (e : p ≫ P.cover ≫ f = h ≫ Q.cover),
        (CoveredSpan.ofFactor C' p h f e).denote = f) ∧
    (∀ {P Q : CovPres Effₑ} (s t : CoveredSpan P.pres Q.pres),
      (⟦s⟧ : CovPres.Hom P Q) = ⟦t⟧ ↔ s.denote = t.denote) ∧
    (CovPres.den Effₑ).IsEquivalence
  /-- The same for `Σ`-partial maps. The span of an implementation `h : C' ⇀ D` is its domain, with
  the inclusion into the names of the source and the value of `h` (Theorem 38.5). -/
  partial_quotient :
    (∀ {P Q : Pres Effₑ} {C' : Effₑ} (p : C' ⟶ P.names) [IsRegularEpi p] (h : C' ⟶ (L Q.names).obj)
      (f : P.base ⟶ (L Q.base).obj),
      h ≫ (liftingFunctor hDₑ L).map Q.cover = p ≫ P.cover ≫ f →
        ∃ (k : (domainOf L h : Effₑ) ⟶ Q.names)
          (e : PartialSpan.Represents ((domainOf L h).arrow ≫ p) k f),
          k ≫ (L Q.names).defined = (domainOf L h).arrow ≫ h ∧
            (PartialSpan.ofRepresents (ρ := ρₑ) (σ := σₑ) _ _ e).denote L = f) ∧
    (∀ {P Q : PCovPres hDₑ L} (s t : PartialSpan ρₑ σₑ P.pres Q.pres),
      (⟦s⟧ : PCovPres.Hom P Q) = ⟦t⟧ ↔ s.denote L = t.denote L) ∧
    (PCovPres.den hDₑ L).IsEquivalence
  /-- The quotient over full subcategories of effective domains (Theorem 38.21(iv)). -/
  retained : ∀ 𝒟 : ObjectProperty (EffectiveDcpo ρₑ σₑ),
    (CovPresOver.proj (𝒟.ι ⋙ Ptₑ)).IsEquivalence ∧
    Nonempty (CovPresOver.retainedComparison (𝒟.ι ⋙ Ptₑ) ⋙ CovPresOver.proj (𝒟.ι ⋙ Ptₑ) ≅
      PresOver.semFunctor (𝒟.ι ⋙ Ptₑ))
  /-- On projective names no refinement is needed, and the quotient by equality of denotation is
  again the category of maps: for every full subcategory of effective domains, and for the domains
  with modest bases, where two implementations have the same class exactly when their interpreted
  maps agree (Theorems 38.21(i), (iii) and 39.1(3)). -/
  projective :
    (∀ {P Q : PresOver Ptₑ}, RegularProjective P.names →
      ∀ f : P.base ⟶ Q.base, ∃ φ : P ⟶ Q, φ.base = f) ∧
    (∀ 𝒟 : ObjectProperty (EffectiveDcpo ρₑ σₑ),
      (PresOver.semFunctor (𝒟.ι ⋙ Ptₑ)).IsEquivalence) ∧
    Nonempty (CategoryTheory.Quotient (PresOver.denRel (adPoints.{0, v} K₁)) ≌
      SearchMod.{0, v} K₁) ∧
    (∀ {P Q : PresOver.Proj (adPoints.{0, v} K₁)} (φ ψ : P ⟶ Q),
      (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{0, v} K₁))).map φ =
          (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{0, v} K₁))).map ψ ↔
        φ.hom.names ≫ Q.obj.cover = ψ.hom.names ≫ Q.obj.cover) ∧
    (∀ {N X D Y : Effₑ} (_ : RegularProjective N) (q : N ⟶ X)
      (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (L Y).obj), ∃ u : N ⟶ (L D).obj,
        domainOf L u = (Subobject.pullback q).obj (domainOf L U) ∧
        ∀ ⦃W : Effₑ⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y),
          n ≫ u = d ≫ (L D).defined → (n ≫ q) ≫ U = y ≫ (L Y).defined → d ≫ r = y)
  /-- Different presentations have common projective refinements, on which implementations of the
  same map agree (Theorem 38.21(iii)). -/
  common_refinement :
    (∀ (P Q : PresOver Ptₑ) (e : P.base ≅ Q.base),
      ∃ (R : PresOver.Proj Ptₑ) (h : R.obj.base = P.base) (a : R.obj ⟶ P) (b : R.obj ⟶ Q),
        a.base = eqToHom h ∧ b.base = eqToHom h ≫ e.hom ∧
          IsRegularEpi a.names ∧ IsRegularEpi b.names) ∧
    (∀ {P P' Q Q' : PresOver Ptₑ} (hP : P.base = P'.base) (hQ : Q.base = Q'.base) (φ : P ⟶ Q)
      (φ' : P' ⟶ Q'), φ.base ≫ eqToHom hQ = eqToHom hP ≫ φ'.base →
      ∃ (R S : PresOver.Proj Ptₑ) (hR : R.obj.base = P.base) (hS : S.obj.base = Q.base)
        (a : R.obj ⟶ P) (a' : R.obj ⟶ P') (b : S.obj ⟶ Q) (b' : S.obj ⟶ Q') (ψ : R ⟶ S),
          a.base = eqToHom hR ∧ a'.base = eqToHom hR ≫ eqToHom hP ∧
          b.base = eqToHom hS ∧ b'.base = eqToHom hS ≫ eqToHom hQ ∧
          IsRegularEpi a.names ∧ IsRegularEpi a'.names ∧
          IsRegularEpi b.names ∧ IsRegularEpi b'.names ∧ (ψ.hom ≫ b).base = (a ≫ φ).base ∧
            (ψ.hom ≫ b').base = (a' ≫ φ').base)

/-! ## (3) Implementing the operations -/

/-- **Theorem C(3), implementing the operations, in `Eff`.** The domains of Theorem B(3) are the
structures `X : BasedDcpo`, with basis `X.basis`. `X.algebra` is the algebra of effective points of
`X`, and the operations are the maps of these algebras constructed in §§13 and 34. -/
structure Operations (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) : Prop where
  /-- When the basis is modest, the effective points are covered by the valid names of their rounded
  ideals. These names form a partitioned assembly, and the points form a modest object. -/
  names : ∀ X : BasedDcpo ρₑ σₑ, IsModestObject X.basis →
    IsModestObject (X.algebra hDₑ).A.carrier ∧
    ∃ N : NumericalBasis X, IsRegularEpi N.pointCover ∧ (idealNames.{0, v} N.names).IsPartitioned
  /-- All the sorts of the operations are then modest: the objects of maps, the lifts, the products
  and the sums. So every operation below has an implementation on the given names. -/
  sorts : ∀ {ι κ : Type} {base : ι → Prop} (X : ι → BasedDcpo ρₑ σₑ),
    (∀ i, IsModestObject (X i).basis) →
    ∀ (bottom : ∀ i, base i → AlgebraRecursion.LeastPoint ((X i).algebra hDₑ)) (param : κ → Effₑ),
    (∀ k, IsModestObject (param k)) → ∀ s : CompSort ι κ,
      IsModestObject
        ((signatureModel (BasedDcpo.signatureData hDₑ X bottom param) L).carrier s)
  /-- "[…] such implementations of evaluation": `[X → Y] × X → Y`, and the partial evaluation
  `[X → L Y] × X ⇀ Y`. -/
  evaluation : ∀ X Y : BasedDcpo ρₑ σₑ,
    Implemented ((submonad ρₑ σₑ).eval (X.algebra hDₑ) (Y.algebra hDₑ)).f.arrow ∧
    PartiallyImplemented L (Y := (Y.algebra hDₑ).A.carrier) ((submonad ρₑ σₑ).eval (X.algebra hDₑ)
      ((algebraMonad hDₑ L).obj (Y.algebra hDₑ))).f.arrow
  /-- "[…] specialization": `[X × Y → Z] × X → [Y → Z]`. In `K₁` it is the program
  `x ↦ t ⟨a, x⟩`, which is computed from `t` and `a` (Proposition 40.1). -/
  specialization :
    (∀ X Y Z : BasedDcpo ρₑ σₑ, Implemented (Operations.specialization (X.algebra hDₑ)
      (Y.algebra hDₑ) (Z.algebra hDₑ)).f.arrow) ∧
    ((Compilers.constCode K₁ ∈ (K₁).permitted ∧ Compilers.compCode K₁ ∈ (K₁).permitted ∧
        Compilers.specCode K₁ ∈ (K₁).permitted) ∧
      (∀ a, (K₁).app (Compilers.constCode K₁) a = Part.some (Compilers.constAt K₁ a) ∧
        Compilers.constAt K₁ a = (K₁).kApply a ∧
        ∀ x, (K₁).app (Compilers.constAt K₁ a) x = Part.some a) ∧
      (∀ b a, Compilers.appList K₁ (Compilers.compCode K₁) [b, a] =
          Part.some (Compilers.compAt K₁ b a) ∧
        ∀ x, (K₁).app (Compilers.compAt K₁ b a) x = ((K₁).app a x).bind fun y => (K₁).app b y) ∧
      (∀ t a, Compilers.appList K₁ (Compilers.specCode K₁) [t, a] =
          Part.some (Compilers.specAt K₁ t a) ∧
        ∀ x, (K₁).app (Compilers.specAt K₁ t a) x = (K₁).app t ((K₁).pair a x)) ∧
      ∀ b ∈ (K₁).permitted, ∀ a ∈ (K₁).permitted,
        Compilers.constAt K₁ a ∈ (K₁).permitted ∧ Compilers.compAt K₁ b a ∈ (K₁).permitted ∧
          Compilers.specAt K₁ b a ∈ (K₁).permitted)
  /-- "[…] the least fixed-point operators of Theorem 34.2 and Proposition 34.8". The first sends
  `F : X × D → D` to `F† : X → D`. The second is the map `lfp : [D → D] → D`, with the parametrized
  form `[X × D → D] → [X → D]`. On effective points `F†` is the operator of algebras at `F`. -/
  least_fixed_points :
    (∀ (X D : BasedDcpo ρₑ σₑ) (F : ObservedDcpo.prod (IsScottBasis.observed X.dcpo X.incl hDₑ)
        (IsScottBasis.observed D.dcpo D.incl hDₑ) ⟶ IsScottBasis.observed D.dcpo D.incl hDₑ)
      (hb : ObservedDcpo.HasEffectiveBottom (IsScottBasis.observed D.dcpo D.incl hDₑ)),
      Implemented (ObservedDcpo.pointsFunctor.map (ObservedDcpo.dagger hNₑ F hb)) ∧
      (Partial.pointAlgebra hDₑ).map (ObservedDcpo.dagger hNₑ F hb) =
        AlgebraRecursion.dagger hNₑ (AlgebraRecursion.comparisonMap hDₑ F)
          (AlgebraRecursion.comparisonPoint hDₑ hb)) ∧
    (∀ (D : BasedDcpo ρₑ σₑ) (b : AlgebraRecursion.LeastPoint (D.algebra hDₑ)),
      Implemented (AlgebraRecursion.lfp b hNₑ).f.arrow) ∧
    (∀ (X D : BasedDcpo ρₑ σₑ) (b : AlgebraRecursion.LeastPoint (D.algebra hDₑ)),
      Implemented (Operations.daggerMap hNₑ (X.algebra hDₑ) b).f.arrow)
  /-- "[…] iteration": `[X → L (Y + X)] → [X → L Y]`. -/
  iteration : ∀ X Y : BasedDcpo ρₑ σₑ, Implemented (AlgebraIteration.iterationMap L hDₑ
    (X.algebra hDₑ) (Y.algebra hDₑ) bot_mem_sigma hNₑ).f.arrow
  /-- "[…] and feedback": `[X + U → L (Y + U)] → [X → L Y]`. -/
  feedback : ∀ X Y U : BasedDcpo ρₑ σₑ, Implemented (AlgebraTrace.traceMorphism L hDₑ
    bot_mem_sigma hNₑ (X.algebra hDₑ) (Y.algebra hDₑ) (U.algebra hDₑ)).f.arrow
  /-- All the operations have implementations at once, on one choice of names for the sorts. For
  every computational signature the names can be projective. For the signature `compSignature` of
  the operations above, with domains which have modest bases, they are partitioned modest assemblies
  (Theorems 38.21 and 39.1(2)). -/
  signature :
    (∀ {S : ComputationalSignature.{w₁, w₂}} (M : SemanticModel L S),
      ∃ I : ImplementedPresentation hDₑ L M, ∀ s, RegularProjective (I.names s)) ∧
    (∀ {ι κ : Type} {base : ι → Prop} (X : ι → BasedDcpo ρₑ σₑ),
      (∀ i, IsModestObject (X i).basis) →
      ∀ (bottom : ∀ i, base i → AlgebraRecursion.LeastPoint ((X i).algebra hDₑ))
        (param : κ → Effₑ), (∀ k, IsModestObject (param k)) →
      ∃ I : ImplementedPresentation hDₑ L
          (signatureModel (BasedDcpo.signatureData hDₑ X bottom param) L),
        ∀ s, ∃ V : Asmₑ, V.IsPartitioned ∧ V.IsModest ∧ I.names s = Assembly.quotientObject V)
  /-- Iteration and feedback of presented partial computations: modulo equality of denotation they
  are the partial maps of the algebras, with the same feedback and the same interaction category
  (Theorem 39.2). -/
  presented_computations :
    Nonempty (Presented L hDₑ ≌ Kleisli (algebraMonad hDₑ L)) ∧
    (∀ {X Y U : Presented L hDₑ}
      (f : (sums bot_mem_sigma L hDₑ).sum X U ⟶ (sums bot_mem_sigma L hDₑ).sum Y U),
      (presentedEquivalence L).functor.map
          ((PresentedComputation.iteration bot_mem_sigma L hDₑ hNₑ).tr U f) =
        (AlgebraInteraction.iteration L hDₑ bot_mem_sigma hNₑ).tr
          ((presentedEquivalence L).functor.obj U)
            ((sumComparison bot_mem_sigma L hDₑ).conj f)) ∧
    Nonempty (PresentedInteraction bot_mem_sigma L hDₑ hNₑ ≌
      AlgebraInteraction.InteractionAlgebra L hDₑ bot_mem_sigma hNₑ)
  /-- "Two maps of these domains are equal when they agree on effective points." -/
  effective_points :
    (∀ (X Y : BasedDcpo ρₑ σₑ) (f g : X.effective hDₑ ⟶ Y.effective hDₑ),
      (∀ ⦃T : Effₑ⦄ (x : T ⟶ X.dcpo.A.carrier), (X.effective hDₑ).A.points.Factors x →
        x ≫ f.f.map.arrow = x ≫ g.f.map.arrow) → f = g) ∧
    (∀ {R S : AbstractBasis ρₑ} (_ : R.IsEffective σₑ)
      {f g : R.effective hDₑ ⟶ S.effective hDₑ},
      (effectivePoints ρₑ σₑ).map f = (effectivePoints ρₑ σₑ).map g → f = g) ∧
    (∀ M : ObjectProperty Effₑ,
      (PresOver.denFunctor (EffectiveBasis.searchPoints hDₑ M)).IsEquivalence) ∧
    (∀ (M : ObjectProperty Effₑ) {P Q : PresOver.Proj (EffectiveBasis.searchPoints hDₑ M)}
      (φ ψ : P ⟶ Q), PresOver.denRel _ φ ψ ↔ PresOver.semRel _ φ ψ)

/-! ## (4) Interpreting terms -/

/-- **Theorem C(4), interpreting terms, in `Eff`.** The terms built from the operations `ops r` of
a computational signature are the trees of `ComputationalSignature.terms ops lits`. The variables
stand for parameters, and the constants of sort `lits j` have supplied names. The clauses on trees
hold for all tree signatures. -/
structure Terms (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) : Prop where
  /-- "Terms […] with names as parameters, admit substitution": constructors and substitution are
  computed on names, for raw trees and for typed ones, where one program serves all the sorts. -/
  substitution :
    (∀ {I : Type} {P : I → Type v} {K : Type v} [Named K₁ I] [∀ i, Named K₁ (P i)]
      [Named K₁ K] {b : K → List ℕ}, Tracked K₁ b →
      Tracked K₁ (fun j : ℕ => (.var j : RawTree P K)) ∧
      Tracked K₁ (fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P K)) ∧
      Tracked K₁ (fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) ∧
      Tracked K₁ (fun z : Subst P K × RawTree P K => subst b z.1 z.2)) ∧
    (∀ {I : Type} {R : Type v} {G : TreeSignature I R} {P : I → Type v}
      {V W : G.Srt → Type v} [Named K₁ I] [∀ i, Named K₁ (P i)] [Named K₁ R]
      [∀ s, Named K₁ (V s)] [∀ s, Named K₁ (W s)] {σ : ∀ s, V s → Syn G P W s},
      UniformlyTracked K₁ σ → UniformlyTracked K₁ (fun s (t : Syn G P V s) => Syn.bind σ t)) ∧
    (∀ {I : Type} {R : Type v} {G : TreeSignature I R} {P : I → Type v} [Named K₁ I]
      [∀ i, Named K₁ (P i)] [Named K₁ R] (k : ℕ),
      UniformlyTracked K₁ (fun s (t : Syn G P (fun _ => ℕ) s) => Syn.shift k t))
  /-- "[…] and quotation": a term is turned into data by a program, and the data determine the
  term. -/
  quotation :
    (∀ {I : Type} {P : I → Type v} {K : Type v} [Named K₁ I] [∀ i, Named K₁ (P i)] [Named K₁ K]
      {b : K → List ℕ}, Tracked K₁ b →
      Tracked K₁ (quote : RawTree P K → DataExpr P K .tree) ∧
      (∀ t : RawTree P K, treeValue (quote t) = t)) ∧
    (∀ {I : Type} {R : Type v} {G : TreeSignature I R} {P : I → Type v} {V : G.Srt → Type v}
      [Named K₁ I] [∀ i, Named K₁ (P i)] [Named K₁ R] [∀ s, Named K₁ (V s)],
      Tracked K₁ (fun z : SortedPoint (Syn G P V) =>
        (quote z.val.toRaw : DataExpr (SynLit G P V) R .tree)) ∧
      ∀ {s : G.Srt} (t : Syn G P V s), treeValue (quote t.toRaw) = t.toRaw)
  /-- In `Eff` the object of terms over the objects of names is the object of names of terms, and
  substitution in `Eff` is substitution of names. -/
  presented :
    (∀ {I : Type} {R : Type v} (G : TreeSignature I R) (P : I → Type v) [Named K₁ I]
      [∀ i, Named K₁ (P i)] [Named K₁ R] [Selectable K₁ R] [Selectable K₁ I]
      {X X' : G.Srt → Type v} [∀ s, Named K₁ (X s)] [∀ s, Named K₁ (X' s)]
      (σ : ∀ s, X s → Syn G P X' s) (hσ : ∀ s, Tracked K₁ (σ s)) (s : G.Srt),
      IsIso (presented (p := K₁) P X s) ∧
      presented P X s ≫ mapNames.{0, v} (fun t => Syn.bind σ t) (tracked_synBind hσ s) =
        (termAlgebra (p := K₁) G P).bind
          (fun s => mapNames.{0, v} (σ s) (hσ s) ≫ inv (presented P X' s)) s ≫
            presented P X' s)
  /-- "Terms built from these operations": on defined arguments, a node labelled by an operation has
  the value of the operation, and it is defined where the operation is. -/
  operations : ∀ {S : ComputationalSignature.{w₁, w₂}} (M : SemanticModel L S),
    (∀ (ω : S.Total) ⦃T : Effₑ⦄ (x : T ⟶ ctx M.carrier (S.totalArgs ω)),
      (x ≫ ctxMap (fun s => (L (M.carrier s)).defined) _) ≫
          EffectiveDomainTheory.Terms.sharp hDₑ L M.carrier (M.opValue (.inl ω)) =
        (x ≫ M.total ω) ≫ (L _).defined) ∧
    (∀ (ω : S.Partial) ⦃T : Effₑ⦄ (x : T ⟶ ctx M.carrier (S.partialArgs ω))
      (y : T ⟶ M.carrier (S.partialRes ω)),
      (x ≫ ctxMap (fun s => (L (M.carrier s)).defined) _) ≫
          EffectiveDomainTheory.Terms.sharp hDₑ L M.carrier (M.opValue (.inr ω)) =
            y ≫ (L _).defined ↔
        x ≫ M.partialOp ω = y ≫ (L _).defined)
  /-- "Interpreting a term on names agrees with interpreting it on the elements named, including its
  domain of definition." This holds for every implemented presentation `I` of a signature, every
  family of its operations with selectable names, such as a finite family, and every assignment
  `w` of partial names to the variables. A term contains finitely many operations. The form for all
  operations at once is `interpretation_uniform`. -/
  interpretation : ∀ {S : ComputationalSignature.{w₁, w₂}} {M : SemanticModel L S}
    (I : ImplementedPresentation hDₑ L M) {J : Type} {R : Type v} {P : J → Type v} [Named K₁ J]
    [∀ j, Named K₁ (P j)] [Named K₁ R] [Selectable K₁ R] [Selectable K₁ J] (ops : R → S.Op)
    (lits : J → S.Sorts) (val : ∀ j, Names.{0, v} K₁ (P j) ⟶ I.names (lits j))
    {W : S.Sorts → Effₑ} (w : ∀ s, W s ⟶ (L (I.names s)).obj) (s : S.Sorts),
    let 𝕋 := termAlgebra (p := K₁) (ComputationalSignature.terms ops lits) P
    let onNames := (I.terms ops lits val).eval hDₑ 𝕋 w s
    let onElements := (M.terms ops lits fun j => val j ≫ I.cover (lits j)).eval hDₑ 𝕋
      (fun s => w s ≫ (liftingFunctor hDₑ L).map (I.cover s)) s
    onNames ≫ (liftingFunctor hDₑ L).map (I.cover s) = onElements ∧
    domainOf L onNames = domainOf L onElements ∧
    ∀ ⦃Z : Effₑ⦄ (n : Z ⟶ 𝕋.obj W s) (x : Z ⟶ M.carrier s),
      n ≫ onElements = x ≫ (L _).defined ↔
        ∃ c : Z ⟶ I.names s, n ≫ onNames = c ≫ (L _).defined ∧ c ≫ I.cover s = x
  /-- Interpretation respects substitution, as an equality of partial values (equation (40.3)). -/
  interpretation_substitution : ∀ {J : Type} {R : Type v} {G : TreeSignature J R} {P : J → Type v}
    [Named K₁ J] [∀ j, Named K₁ (P j)] [Named K₁ R] [Selectable K₁ R] [Selectable K₁ J]
    (𝒳 : PartialSemantics L G (fun j => Names.{0, v} K₁ (P j))) {V W : G.Srt → Effₑ}
    (σ : ∀ s, V s ⟶ (termAlgebra (p := K₁) G P).obj W s) (w : ∀ s, W s ⟶ (L (𝒳.X s)).obj)
    (s : G.Srt),
    (termAlgebra (p := K₁) G P).bind σ s ≫ 𝒳.eval hDₑ (termAlgebra (p := K₁) G P) w s =
      𝒳.eval hDₑ (termAlgebra (p := K₁) G P)
        (fun s => σ s ≫ 𝒳.eval hDₑ (termAlgebra (p := K₁) G P) w s) s
  /-- Interpretation on names and on elements, uniformly in the operation: `G` has any number of
  operation symbols, with sorting data computed from their names, and the implementation is one
  partial map on constructors with their arguments (§40.2: "Universal application therefore
  evaluates the supplied implementation uniformly in the operation name"). The two interpretations
  agree with their domains, and both respect substitution. -/
  interpretation_uniform : ∀ {J : Type} {R : Type v} {G : TreeSignature J R} [Named K₁ J]
    [Named K₁ R] [Named K₁ G.Srt] (hG : TrackedSignature K₁ G)
    {Λ X Y V W : Over (sortObject.{0, v} K₁ G)}
    {𝒞 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ Y}
    {𝒳 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ X} {q : Y ⟶ X}
    (_ : PartialModel.Implements 𝒞 𝒳 q) (w : W ⟶ partialFamily hDₑ L Y)
    (s : V ⟶ (familyTerms hG Λ).obj W),
    let onNames := 𝒞.eval (relativelyCompact_positions hG) (familyTerms hG Λ) w
    let onElements := 𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ)
      (w ≫ partialMap hDₑ L q)
    onNames ≫ partialMap hDₑ L q = onElements ∧
    domainOf L (partialVal hDₑ L onNames.left) = domainOf L (partialVal hDₑ L onElements.left) ∧
    (∀ ⦃Z : Effₑ⦄ (n : Z ⟶ ((familyTerms hG Λ).obj W).left) (x : Z ⟶ X.left),
      n ≫ partialVal hDₑ L onElements.left = x ≫ (L X.left).defined ↔
        ∃ c : Z ⟶ Y.left, n ≫ partialVal hDₑ L onNames.left = c ≫ (L Y.left).defined ∧
          c ≫ q.left = x) ∧
    (familyTerms hG Λ).bind s ≫ onNames =
      𝒞.eval (relativelyCompact_positions hG) (familyTerms hG Λ) (s ≫ onNames) ∧
    (familyTerms hG Λ).bind s ≫ onElements =
      𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) (s ≫ onElements)

/-! ## (5) Uniform self-reference -/

/-- **Theorem C(5), uniform self-reference, in `Eff`.** The programs are the natural numbers, and
`(K₁).app r x` is the application of the program with index `r` to `x`. -/
structure SelfReference : Prop where
  /-- "There is a total computable function `rec` on program indices such that `r = rec(t)`
  satisfies `r x ≃ (t r) x`", where "`≃` asserts that both sides are undefined or both are defined
  and equal": the two sides are equal as partial values. -/
  recursion : ∃ rec : ℕ → ℕ,
    (∃ c ∈ (K₁).permitted, ∀ t, (K₁).app c t = Part.some (rec t)) ∧
    ∀ t x, (K₁).app (rec t) x = ((K₁).app t (rec t)).bind fun f => (K₁).app f x
  /-- The compiler of §40.6 is such a function, and it has a form with a parameter `z`
  (Theorem 40.8). -/
  delayed_compiler :
    (∃ c ∈ (K₁).permitted, ∀ t : ℕ, (K₁).app c t = Part.some (Compilers.recAt K₁ t)) ∧
    (∀ t x, (K₁).app (Compilers.recAt K₁ t) x =
      ((K₁).app t (Compilers.recAt K₁ t)).bind fun f => (K₁).app f x) ∧
    (∀ t ∈ (K₁).permitted, Compilers.recAt K₁ t ∈ (K₁).permitted) ∧
    ∃ c ∈ (K₁).permitted, ∀ h z, ∃ r, Compilers.appList K₁ c [h, z] = Part.some r ∧
      ∀ x, (K₁).app r x = ((K₁).app h ((K₁).pair z r)).bind fun f => (K₁).app f x

end TheoremC

/-- **Theorem C (names, implementations and terms) in `Eff`**, in the five parts of the manuscript's
statement. `L` classifies the `Σ`-partial maps of `Eff`. -/
structure TheoremCEff (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) : Prop where
  /-- The `Σ` of `RT(K₁, K₁)` is the `Σ` of `Eff`, the semidecidable truth values. -/
  sigma_eq : σₑ = semidecidableTruth.{v}
  /-- **(1)** "Reindexing names." -/
  reindexing : TheoremC.Reindexing.{v}
  /-- **(2)** "Implementation after refinement." -/
  implementation : TheoremC.Implementation L
  /-- **(3)** "Implementing the operations." -/
  operations : TheoremC.Operations.{v, w₁, w₂} L
  /-- **(4)** "Interpreting terms." -/
  terms : TheoremC.Terms.{v, w₁, w₂} L
  /-- **(5)** "Uniform self-reference." -/
  self_reference : TheoremC.SelfReference

/-! ## Proofs -/

namespace TheoremC

variable (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y)

/-- **Theorem C(1) in `Eff`**: Propositions 29.3 and 38.2 and Theorem 39.1(1). -/
theorem reindexing_eff : Reindexing.{v} := by
  obtain ⟨f₁, f₂, f₃, -, f₅⟩ := theoremC_fibration.{0, v} K₁
  exact
    { fibration := inferInstance
      pullback := fun Q _ f => ⟨rfl, Q.pullHom_isPullback f, Q.pullHom_isStronglyCartesian f⟩
      cartesian := fun φ => PresOver.isStronglyCartesian_iff φ
      domains := ⟨f₁, f₂, f₃, f₅⟩ }

/-- Every map of `Eff` is implemented: the refinement is the pullback of the target names, and the
tracked map is Lemma 4.6. -/
theorem implemented {X Y : Effₑ} (f : X ⟶ Y) : Implemented f where
  refined q _ r _ := ⟨pullback (q ≫ f) r, pullback.fst _ _, pullback.snd _ _,
    inferInstance, pullback.condition.symm⟩
  tracked q _ r _ := ChoiceFree.exists_total_implementation r q f

/-- Every `Σ`-partial map of `Eff` is implemented, with its domain: Theorem 38.5 and
Proposition 27.2. -/
theorem partiallyImplemented {X Y : Effₑ} (f : X ⟶ (L Y).obj) : PartiallyImplemented L f where
  refined {C D} q _ r _ := by
    let P : Pres Effₑ := ⟨X, C, q, inferInstance⟩
    let Q : Pres Effₑ := ⟨Y, D, r, inferInstance⟩
    have : IsRegularEpi ((liftingFunctor hDₑ L).map Q.cover) := isRegularEpi_lifting_map r L hDₑ
    exact ⟨_, refinedLeg hDₑ L (P := P) (Q := Q) f, refinedOut hDₑ L (P := P) (Q := Q) f,
      isRegularEpi_refinedLeg hDₑ L (P := P) (Q := Q) f,
      refinedOut_map hDₑ L (P := P) (Q := Q) f, domainOf_refinedOut hDₑ L (P := P) (Q := Q) f⟩
  onNames q _ r _ := by
    obtain ⟨h, e⟩ := ChoiceFree.exists_adequate r L q f
    exact ⟨h, e, (adequate_iff.mp e).1⟩

/-- **Theorem C(2) in `Eff`**: Lemma 4.6, Proposition 27.2 and Theorems 38.4, 38.5, 38.21 and
39.1. -/
theorem implementation_eff : Implementation L := by
  obtain ⟨-, -, -, f₄, -⟩ := theoremC_fibration.{0, v} K₁
  obtain ⟨-, -, -, -, o₅⟩ := theoremC_operations.{0, v, 0, 0} K₁ L
  obtain ⟨u₁, -, -, u₄, u₅, -, -, -⟩ := theoremC_quotient.{0, v} K₁ L
  obtain ⟨e₁, e₂⟩ := theoremC_refinement.{0, v} K₁
  exact
    { total := implemented
      partialMaps := partiallyImplemented L
      quotient := ⟨fun p _ h f e => CoveredSpan.denote_ofFactor _ p h f e,
        fun s t => Quotient.eq.trans (CoveredSpan.agree_iff s t), inferInstance⟩
      partial_quotient := ⟨fun p _ h f e =>
          ⟨domainValue L h, represents_implementation hDₑ L e, (domainValue_defined L h).symm,
            PartialSpan.denote_ofRepresents L _ _ _⟩,
        fun s t => Quotient.eq.trans (PartialSpan.agree_iff L s t), inferInstance⟩
      retained := fun 𝒟 =>
        ⟨(retained_covered_spans_eff 𝒟).left, (retained_covered_spans_eff 𝒟).right.left⟩
      projective := ⟨f₄, u₁, u₄, u₅, o₅⟩
      common_refinement := ⟨e₁, e₂⟩ }

/-- **Theorem C(3) in `Eff`**: Theorems 24.2, 34.2, 38.21, 39.1 and 39.2 and Propositions 20.5,
34.8 and 40.1. -/
theorem operations_eff : Operations.{v, w₁, w₂} L := by
  obtain ⟨o₁, -, -, -, -⟩ := theoremC_operations.{0, v, w₁, w₂} K₁ L
  obtain ⟨-, u₂, u₃, -, -, u₆, u₇, u₈⟩ := theoremC_quotient.{0, v} K₁ L
  exact
    { names := fun X hX => ⟨modest_points X hX, (exists_numericalBasis X hX).elim fun N =>
        ⟨N, inferInstance, inferInstance⟩⟩
      sorts := fun X hX _ _ hP => modest_carrier L (fun i => modest_points (X i) (hX i)) hP
      evaluation := fun _ _ => ⟨implemented _, partiallyImplemented L _⟩
      specialization := ⟨fun _ _ _ => implemented _, uniform_compilers K₁⟩
      least_fixed_points := ⟨fun _ _ F hb => ⟨implemented _,
          AlgebraRecursion.comparison_dagger hDₑ hNₑ F hb⟩,
        fun _ _ => implemented _, fun _ _ _ => implemented _⟩
      iteration := fun _ _ => implemented _
      feedback := fun _ _ _ => implemented _
      signature := ⟨o₁, fun X hX _ _ hP =>
        exists_modest_implementation L (fun i => modest_points (X i) (hX i)) hP⟩
      presented_computations := ⟨u₆, u₇, u₈⟩
      effective_points := ⟨fun _ _ _ _ h => BasedDcpo.hom_ext_points h,
        fun hR _ _ h => AbstractBasis.effectivePoints_map_injective hDₑ hR h, u₂, u₃⟩ }

/-- **Theorem C(4) in `Eff`**: Propositions 40.3 and 40.5 and Theorem 40.6. -/
theorem terms_eff : Terms.{v, w₁, w₂} L where
  substitution := ⟨fun hb => let h := theoremC_terms K₁ hb
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun hσ => uniformlyTracked_bind _ hσ, fun k => uniformlyTracked_shift k⟩
  quotation := ⟨fun hb => let h := theoremC_terms K₁ hb
      ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, tracked_synQuote⟩
  presented _ _ _ _ _ _ _ _ _ _ _ σ hσ s := ⟨inferInstance, presented_bind σ hσ s⟩
  operations M := ⟨fun ω _ x => M.total_node hDₑ ω x, fun ω _ x y => M.partial_node hDₑ ω x y⟩
  interpretation I _ _ _ _ _ _ _ _ ops lits val _ w s :=
    ⟨I.eval_terms ops lits val _ w s, I.domainOf_eval_terms ops lits val _ w s,
      fun _ n x => I.eval_terms_value ops lits val _ w s n x⟩
  interpretation_substitution 𝒳 _ _ σ w s := (eval_bind_eff L 𝒳 σ w s).left
  interpretation_uniform _ _ _ _ _ _ 𝒞 𝒳 _ hq w s :=
    ⟨hq.eval_square _ _ w, hq.domainOf_eval _ _ w, fun _ n x => hq.eval_value _ _ w n x,
      𝒞.eval_bind _ _ s w, 𝒳.eval_bind _ _ s _⟩

/-- **Theorem C(5) in `Eff`**: Theorem 40.8. -/
theorem selfReference_eff : SelfReference where
  recursion := ⟨Compilers.recAt K₁, (delayed_recursion K₁).left, (delayed_recursion K₁).right.left⟩
  delayed_compiler := delayed_recursion K₁

end TheoremC

/-- **Theorem C in `Eff`.** -/
theorem theoremC_eff (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) :
    TheoremCEff.{v, w₁, w₂} L where
  sigma_eq := NativeComparison.sigmaTruth_native
  reindexing := TheoremC.reindexing_eff
  implementation := TheoremC.implementation_eff L
  operations := TheoremC.operations_eff L
  terms := TheoremC.terms_eff L
  self_reference := TheoremC.selfReference_eff

end EffectiveDomainTheory
