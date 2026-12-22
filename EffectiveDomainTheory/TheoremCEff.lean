import EffectiveDomainTheory.TheoremC
import EffectiveDomainTheory.CoveredSpanAssemblies
import EffectiveDomainTheory.ModestLift
import EffectiveDomainTheory.RoundedSeparation
import EffectiveDomainTheory.DescriptionsEff
import EffectiveDomainTheory.RelativeNative

/-!
# Theorem C in `Eff`

The standalone manuscript, *Synthetic Computability via Effective Domain Theory*, states
Theorem C (names and finite descriptions) in the effective topos. Its clauses are proved in every
relative realizability model (`TheoremC`), for covered spans in any regular category
(`CoveredSpans`, `PartialCoveredSpans`), for modest targets in `RT(B, A)` (`ModestLift`), for
searchable presentations under any dominance (`RoundedSeparation`), and for finite descriptions
over any relative PCA (`TheoremC`, `SubstitutionMonad`, `SyntaxEff`). This file states the theorem
in `Eff`, sentence by sentence, and proves it from those results. Nothing new is constructed
here.

`Eff` is `RT(K₁, K₁)`, with the `Σ` of `NativeComparison.sigmaTruth_native` and the dominance
`Relative.rosoliniDominance` (see `TheoremAEff`). `L` is any classifier of `Σ`-partial maps of
`Eff`. The carriers of finite descriptions are types of the universe of the carriers of `Eff`.

* `theorem_38_18_iv_eff`: **Theorem 38.18(iv) in `Eff`**, over every full subcategory of effective
  domains: retaining the semantic arrow with a class of covered spans gives a category equivalent
  to it, with the same semantic quotient as the projective route, and arrows between assembly
  presentations are classes of tracked spans.
* `TheoremCEff L` has one field for each sentence of Theorem C (two for the fourth, which has two
  clauses), and a field `sigma_eq` naming the `Σ` of `Eff`.
* `theoremC_eff`: Theorem C holds in `Eff`.

The modest-target lift (sentence 4) is proved by unique-value comprehension without selecting an
element of a fibre: [`docs/choice-free-audit.md`](../docs/choice-free-audit.md) records the
dependency walk of `exists_modest_lift`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w₁ w₂

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic
open ApproximationTheory PositiveGeometric SearchablePresentation
open Admitted IdealDoctrine
open Partial (algebraMonad)
open PresentedComputation
open Programs RawTree Compilers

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
local notation "Ptₑ" => (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρₑ σₑ ⥤ Effₑ)

/-- **Theorem 38.18(iv) in `Eff`.** For a full subcategory `𝒟` of effective domains, take the
presentations of the point objects `Pt D`, `D ∈ 𝒟`, with arbitrary name covers. Retaining the
semantic arrow together with a class of covered spans that denotes it gives a category equivalent
to `𝒟`, without projectivity of the names. Its quotient agrees with the semantic quotient of the
projective route, and between presentations whose names are assemblies every arrow is the class
of a tracked span, whose apex is a partitioned assembly. -/
theorem _root_.EffectiveDomainTheory.theorem_38_18_iv_eff
    (𝒟 : ObjectProperty (EffectiveDcpo ρₑ σₑ)) :
    (CovPresOver.proj (𝒟.ι ⋙ Ptₑ)).IsEquivalence ∧
    Nonempty (CovPresOver.retainedComparison (𝒟.ι ⋙ Ptₑ) ⋙ CovPresOver.proj (𝒟.ι ⋙ Ptₑ) ≅
      PresOver.semFunctor (𝒟.ι ⋙ Ptₑ)) ∧
    ∀ {X Y : Effₑ} {C D : Assembly.{0, v} K₁} (q : Assembly.quotientObject C ⟶ X)
      [IsRegularEpi q] (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
      (φ : (⟨CovPres.assemblyPres C q⟩ : CovPres Effₑ) ⟶ ⟨CovPres.assemblyPres D r⟩),
      (⟦(CovPres.trackedCanonical q r (CovPres.Hom.denote φ)).toCoveredSpan⟧ :
        CovPres.Hom _ _) = φ :=
  ⟨inferInstance, ⟨CovPresOver.retainedComparisonProjIso⟩,
    fun q _ r _ φ => CovPres.mk_trackedCanonical q r φ⟩

/-- **Theorem C (names and finite descriptions) in `Eff`**, one field for each sentence of the
manuscript's statement. `L` classifies the `Σ`-partial maps of `Eff`. -/
structure _root_.EffectiveDomainTheory.TheoremCEff
    (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) : Prop where
  /-- The `Σ` of `RT(K₁, K₁)` is the `Σ` of `Eff`, the semidecidable truth values. -/
  sigma_eq : σₑ = semidecidableTruth.{v}
  /-- **Sentence 1.** "Name presentations reindex along semantic arrows." Name presentations form
  a fibration over effective domains and over `C_ad`; the canonical name covers reindex
  cartesianly (Proposition 38.2, Theorem 39.1(1)); and inverse tracked rounded relations induce
  equivalent fibres (Proposition 29.3). -/
  reindex :
    (PresOver.proj Ptₑ).IsFibered ∧
    (PresOver.proj (adPoints.{0, v} K₁)).IsFibered ∧
    (∀ {D E : SearchMod.{0, v} K₁} (f : D ⟶ E),
      (PresOver.proj (adPoints.{0, v} K₁)).IsStronglyCartesian f ((nameCover E).pullHom f)) ∧
    (∀ {X Y : TrackedApprox.{0, v} K₁} (f : TrackedRoundedRel X Y) (g : TrackedRoundedRel Y X),
      f.interpret ≫ g.interpret = @CategoryStruct.id (ApTrk.{0, v} K₁) _ X →
      g.interpret ≫ f.interpret = @CategoryStruct.id (ApTrk.{0, v} K₁) _ Y →
      Nonempty (Functor.Fiber (PresOver.proj (adPoints.{0, v} K₁)) (canonicalCover X).base ≌
        Functor.Fiber (PresOver.proj (adPoints.{0, v} K₁)) (canonicalCover Y).base))
  /-- **Sentence 2.** "Projective presentations implement the computational signature, including
  partial evaluation, specialization, least solutions and feedback, with the specified domains
  and values."
  * On projective names every semantic arrow has an implementation (Lemma 38.7).
  * Every total and `Σ`-partial operation of a computational signature is implemented on
    projective names; `coding` implements the signature `compSignature` of evaluation,
    composition, specialization, constants, Kleisli composition, observations and least fixed
    points (Theorems 38.18 and 39.1(2)).
  * Least solutions (complete Elgot iteration) and coproduct feedback have codes on projective
    covers (Theorem 39.2).
  * A `Σ`-partial map has an implementation with the pulled-back domain and the same values
    (§38.5, (38.4)).
  * Constants, composition and specialization have uniform permitted compilers in `K₁`
    (Proposition 40.2). -/
  implement :
    (∀ {P Q : PresOver Ptₑ}, RegularProjective P.names →
      ∀ f : P.base ⟶ Q.base, ∃ φ : P ⟶ Q, φ.base = f) ∧
    (∀ {S : ComputationalSignature.{w₁, w₂}} (M : SemanticModel L S),
      ∃ I : ImplementedPresentation hDₑ L M, ∀ s, RegularProjective (I.names s)) ∧
    (∀ {ι κ : Type} {base : ι → Prop} (M : SignatureData.{0, v} K₁ κ base) (s : CompSort ι κ),
      RegularProjective ((coding M L).names s)) ∧
    (∀ (X Y : (doctrine ρₑ σₑ).Algebra) {N D : Effₑ} (_ : RegularProjective N)
      (q : N ⟶ (AlgebraIteration.equations L hDₑ X Y).A.carrier)
      (r : D ⟶ (AlgebraIteration.solutions L hDₑ X Y).A.carrier)
      [IsRegularEpi r], ∃ c : N ⟶ D, Denotes q r c (AlgebraIteration.iterationMap L
        hDₑ X Y bot_mem_sigma modelNumerals_overt.{0, v}).f.arrow) ∧
    (∀ (X Y U : (doctrine ρₑ σₑ).Algebra) {N D : Effₑ} (_ : RegularProjective N)
      (q : N ⟶ (AlgebraTrace.entries L hDₑ (X ⨿ U) Y U).A.carrier)
      (r : D ⟶ (AlgebraIteration.solutions L hDₑ X Y).A.carrier)
      [IsRegularEpi r], ∃ c : N ⟶ D, Denotes q r c (AlgebraTrace.traceMorphism L
        hDₑ bot_mem_sigma modelNumerals_overt.{0, v} X Y U).f.arrow) ∧
    (∀ {N X D Y : Effₑ} (_ : RegularProjective N) (q : N ⟶ X)
      (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (L Y).obj), ∃ u : N ⟶ (L D).obj,
        domainOf L u = (Subobject.pullback q).obj (domainOf L U) ∧
        ∀ ⦃W : Effₑ⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y),
          n ≫ u = d ≫ (L D).defined → (n ≫ q) ≫ U = y ≫ (L Y).defined → d ≫ r = y) ∧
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
  /-- **Sentence 3.** "Quotienting implementations over projective covers by equality of their
  semantic arrows recovers the semantic category."
  * For every full subcategory of effective domains the quotient is equivalent to it
    (Theorem 38.18(i)); the canonical coding gives `C_ad`, identifying parallel implementations
    exactly when their interpreted maps agree (Theorem 39.1(3)).
  * Presented partial computations modulo denotation are `KΣ`, preserving the execution trace
    and the interaction categories (Theorem 39.2).
  * Implementations of the same arrow agree on common projective refinements (Theorem 38.18(iii)).
  -/
  quotient :
    (∀ 𝒟 : ObjectProperty (EffectiveDcpo ρₑ σₑ),
      (PresOver.semFunctor (𝒟.ι ⋙ Ptₑ)).IsEquivalence) ∧
    Nonempty (CategoryTheory.Quotient (PresOver.denRel (adPoints.{0, v} K₁)) ≌
      SearchMod.{0, v} K₁) ∧
    (∀ {P Q : PresOver.Proj (adPoints.{0, v} K₁)} (φ ψ : P ⟶ Q),
      (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{0, v} K₁))).map φ =
          (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{0, v} K₁))).map ψ ↔
        φ.hom.names ≫ Q.obj.cover = ψ.hom.names ≫ Q.obj.cover) ∧
    Nonempty (Presented L hDₑ ≌ Kleisli (algebraMonad hDₑ L)) ∧
    (∀ {X Y U : Presented L hDₑ}
      (f : (sums bot_mem_sigma L hDₑ).sum X U ⟶ (sums bot_mem_sigma L hDₑ).sum Y U),
      (presentedEquivalence L).functor.map
          ((iteration bot_mem_sigma L hDₑ modelNumerals_overt.{0, v}).tr U f) =
        (AlgebraInteraction.iteration L hDₑ bot_mem_sigma modelNumerals_overt.{0, v}).tr
          ((presentedEquivalence L).functor.obj U)
            ((sumComparison bot_mem_sigma L hDₑ).conj f)) ∧
    Nonempty (PresentedInteraction bot_mem_sigma L hDₑ modelNumerals_overt.{0, v} ≌
      AlgebraInteraction.InteractionAlgebra L hDₑ bot_mem_sigma modelNumerals_overt.{0, v}) ∧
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
  /-- **Sentence 4, first clause.** "Covered spans and descent give the refinement quotient."
  Denotation of covered spans is an equivalence with `Eff` (Theorem 38.4), and denotation of
  partial covered spans with the `Σ`-partial maps (Theorem 38.5). Over effective domains this is
  Theorem 38.18(iv) (`theorem_38_18_iv_eff`). -/
  covered_spans :
    (CovPres.den Effₑ).IsEquivalence ∧
    (PCovPres.den hDₑ L).IsEquivalence ∧
    ∀ 𝒟 : ObjectProperty (EffectiveDcpo ρₑ σₑ),
      (CovPresOver.proj (𝒟.ι ⋙ Ptₑ)).IsEquivalence ∧
      Nonempty (CovPresOver.retainedComparison (𝒟.ι ⋙ Ptₑ) ⋙ CovPresOver.proj (𝒟.ι ⋙ Ptₑ) ≅
        PresOver.semFunctor (𝒟.ι ⋙ Ptₑ))
  /-- **Sentence 4, second clause.** "A modest target name cover gives a fixed-carrier lift
  without external choice." Every map from a partitioned assembly into an object covered by a
  modest assembly has a tracked lift (Lemma 4.2), defined by unique-value comprehension. -/
  modest_lift :
    ∀ {C D : Assembly.{0, v} K₁} [C.IsPartitioned] [D.IsModest] {Y : Effₑ}
      (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r] (f : Assembly.quotientObject C ⟶ Y),
      ∃ g : C ⟶ D, Assembly.quotientMap g ≫ r = f
  /-- **Sentence 5.** "On the searchable comparison, effective points detect equality." The
  effective-point functor is faithful on searchable completions (Proposition 20.5), and on
  searchable presentations equality of point denotations detects the semantic quotient, which
  is then an equivalence (Theorem 38.18(ii)). -/
  detection :
    (∀ {R S : ApproximationPresentation ρₑ} (_ : R.IsSearchable σₑ)
      {f g : R.effective hDₑ ⟶ S.effective hDₑ},
      (effectivePoints ρₑ σₑ).map f = (effectivePoints ρₑ σₑ).map g → f = g) ∧
    (∀ M : ObjectProperty Effₑ,
      (PresOver.denFunctor (SearchablePresentation.searchPoints hDₑ M)).IsEquivalence) ∧
    (∀ (M : ObjectProperty Effₑ) {P Q : PresOver.Proj (SearchablePresentation.searchPoints hDₑ M)}
      (φ ψ : P ⟶ Q), PresOver.denRel _ φ ψ ↔ PresOver.semRel _ φ ψ)
  /-- **Sentence 6.** "Finite descriptions with supplied parameters admit tracked substitution and
  quotation." (Proposition 40.4.)
  * Raw trees whose literals carry supplied names: the constructors and substitution are tracked,
    and quotation is tracked and evaluates back to the tree.
  * Trees over varying families of variable carriers: substitution and the finite shifts have one
    tracker for all sorts, and quotation is tracked and evaluates back to the encoding.
  * In `Eff`: the trees of the family of name objects are the names of the trees, and
    substitution in `Eff` is substitution of names. -/
  descriptions :
    (∀ {I : Type} {P : I → Type v} {K : Type v} [Named K₁ I] [∀ i, Named K₁ (P i)]
      [Named K₁ K] {b : K → List ℕ}, Tracked K₁ b →
      Tracked K₁ (fun j : ℕ => (.var j : RawTree P K)) ∧
      Tracked K₁ (fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P K)) ∧
      Tracked K₁ (fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) ∧
      Tracked K₁ (fun z : Subst P K × RawTree P K => subst b z.1 z.2) ∧
      Tracked K₁ (quote : RawTree P K → DataExpr P K .tree) ∧
      (∀ t : RawTree P K, treeValue (quote t) = t)) ∧
    (∀ {I : Type} {R : Type v} {G : TreeSignature I R} {P : I → Type v}
      {V W : G.Srt → Type v} [Named K₁ I] [∀ i, Named K₁ (P i)] [Named K₁ R]
      [∀ s, Named K₁ (V s)] [∀ s, Named K₁ (W s)] {σ : ∀ s, V s → Syn G P W s},
      UniformlyTracked K₁ σ → UniformlyTracked K₁ (fun s (t : Syn G P V s) => Syn.bind σ t)) ∧
    (∀ {I : Type} {R : Type v} {G : TreeSignature I R} {P : I → Type v} [Named K₁ I]
      [∀ i, Named K₁ (P i)] [Named K₁ R] (k : ℕ),
      UniformlyTracked K₁ (fun s (t : Syn G P (fun _ => ℕ) s) => Syn.shift k t)) ∧
    (∀ {I : Type} {R : Type v} {G : TreeSignature I R} {P : I → Type v} {V : G.Srt → Type v}
      [Named K₁ I] [∀ i, Named K₁ (P i)] [Named K₁ R] [∀ s, Named K₁ (V s)],
      Tracked K₁ (fun z : SortedPoint (Syn G P V) =>
        (quote z.val.toRaw : DataExpr (SynLit G P V) R .tree)) ∧
      ∀ {s : G.Srt} (t : Syn G P V s), treeValue (quote t.toRaw) = t.toRaw) ∧
    (∀ {I : Type} {R : Type v} (G : TreeSignature I R) (P : I → Type v) [Named K₁ I]
      [∀ i, Named K₁ (P i)] [Named K₁ R] [Selectable K₁ R] [Selectable K₁ I]
      {X X' : G.Srt → Type v} [∀ s, Named K₁ (X s)] [∀ s, Named K₁ (X' s)]
      (σ : ∀ s, X s → Syn G P X' s) (hσ : ∀ s, Tracked K₁ (σ s)) (s : G.Srt),
      IsIso (presented (p := K₁) P X s) ∧
      presented P X s ≫ mapNames.{0, v} (fun t => Syn.bind σ t) (tracked_synBind hσ s) =
        (termAlgebra (p := K₁) G P).bind
          (fun s => mapNames.{0, v} (σ s) (hσ s) ≫ inv (presented P X' s)) s ≫
            presented P X' s)
  /-- **Sentence 7.** "A uniform delayed compiler returns `r` with `rx ≃ (tr)x` in `K₁`." A
  permitted code sends every `t` to `r = recAt t`, and `r x ≃ (t r) x`; the parametrized form
  returns `r` with `r x ≃ (h (z, r)) x` (Theorem 40.9). -/
  delayed_compiler :
    (∃ c ∈ (K₁).permitted, ∀ t : ℕ, (K₁).app c t = Part.some (Compilers.recAt K₁ t)) ∧
    (∀ t x, (K₁).app (Compilers.recAt K₁ t) x =
      ((K₁).app t (Compilers.recAt K₁ t)).bind fun f => (K₁).app f x) ∧
    (∀ t ∈ (K₁).permitted, Compilers.recAt K₁ t ∈ (K₁).permitted) ∧
    ∃ c ∈ (K₁).permitted, ∀ h z, ∃ r, Compilers.appList K₁ c [h, z] = Part.some r ∧
      ∀ x, (K₁).app r x = ((K₁).app h ((K₁).pair z r)).bind fun f => (K₁).app f x

/-- **Theorem C in `Eff`.** Sentences 1–3 are `theoremC_fibration`, `theoremC_operations`,
`theoremC_quotient` and `theoremC_refinement` in `RT(K₁, K₁)`, with the uniform compilers of
`uniform_compilers`. Sentence 4 is `CovPres.den_isEquivalence`, `PCovPres.den_isEquivalence`,
`theorem_38_18_iv_eff` and `exists_modest_lift`. Sentence 5 is
`ApproximationPresentation.effectivePoints_map_injective` with `theoremC_quotient`. Sentence 6
is `Programs.theoremC_descriptions` with `uniformlyTracked_bind`, `uniformlyTracked_shift`,
`tracked_synQuote`, `isIso_presented` and `presented_bind`. Sentence 7 is `delayed_recursion` at
`K₁`. -/
theorem _root_.EffectiveDomainTheory.theoremC_eff
    (L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y) : TheoremCEff L := by
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := theoremC_fibration.{0, v} K₁
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := theoremC_operations.{0, v} K₁ L
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈⟩ := theoremC_quotient.{0, v} K₁ L
  obtain ⟨e₁, e₂⟩ := theoremC_refinement.{0, v} K₁
  refine ⟨NativeComparison.sigmaTruth_native, ⟨f₁, f₂, f₃, f₅⟩,
    ⟨f₄, o₁, o₂, o₃, o₄, o₅, uniform_compilers K₁⟩, ⟨u₁, u₄, u₅, u₆, u₇, u₈, e₁, e₂⟩,
    ⟨inferInstance, inferInstance, fun 𝒟 => ⟨(theorem_38_18_iv_eff 𝒟).1,
      (theorem_38_18_iv_eff 𝒟).2.1⟩⟩,
    fun r _ f => exists_modest_lift r f,
    ⟨fun hR _ _ h => ApproximationPresentation.effectivePoints_map_injective hDₑ hR h, u₂, u₃⟩,
    ⟨fun hb => let h := theoremC_descriptions K₁ hb
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
      fun hσ => uniformlyTracked_bind _ hσ, fun k => uniformlyTracked_shift k,
      tracked_synQuote, fun G P _ _ _ _ _ _ _ _ _ σ hσ s => ⟨inferInstance,
        presented_bind σ hσ s⟩⟩,
    delayed_recursion K₁⟩

end EffectiveDomainTheory.Relative
