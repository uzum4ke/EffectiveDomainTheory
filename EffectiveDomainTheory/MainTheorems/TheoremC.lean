import EffectiveDomainTheory.Programs.RelativeCoding
import EffectiveDomainTheory.Programs.RelativeCompilers
import EffectiveDomainTheory.Programs.TypedTrees

/-!
# Theorem C (names, implementations and terms)

The manuscript, *Synthetic Computability via Effective Domain Theory*, proves the
presentation and compilation clauses of Theorem C in Theorems 38.4, 38.5, 38.21, 39.1 and 39.2,
Proposition 40.3 and Theorem 40.8. This file collects the clauses on projective covers: Theorems
38.21, 39.1 and 39.2, using Theorem 27.1, the description clauses of Propositions 40.1 and 40.3 and
Theorem 40.8, and the fibration of Proposition 38.2. The quotients on arbitrary covers, Theorems
38.4 and 38.5, are in `CoveredSpans` and `PartialCoveredSpans`. Each conjunct restates a
declaration proved earlier. Nothing new is constructed here. The statement is split into five
theorems, one for each group of clauses. The theorem itself, stated in `Eff` part by part, is
`TheoremCEff`.

* `Relative.theoremC_fibration`, in `RT(B, A)`.
  * Name presentations form a fibration over effective domains, and over `C_ad`. The canonical name
    covers and their reindexings are cartesian (Proposition 38.2, Theorem 39.1(1)).
  * An implementation is an arrow of presentations. It retains its semantic arrow (`φ.base`) and
    its tracked name map (`φ.names`). On projective names every arrow has one (Lemma 38.7).
  * The construction is invariant under change of abstract basis
    (Proposition 29.3).
* `Relative.theoremC_refinement`, in `RT(B, A)`. The construction is invariant under common
  refinement of name covers (Theorem 38.21).
* `Relative.theoremC_operations`, in `RT(B, A)`.
  * Projective presentations implement every total and `Σ`-partial operation of a computational
    signature. The signature `compSignature` has evaluation, composition, specialization,
    constants, Kleisli composition, observations and least fixed points, and `coding` implements
    it on projective names (Theorems 38.21 and 39.1(2)).
  * Complete Elgot iteration and coproduct feedback have codes on any projective cover
    (Theorem 39.2).
  * Interpretation preserves domains of definition and values: an implementation of a partial
    map has the pulled-back domain and the same values (§38.5, equation (38.4)).
* `Relative.theoremC_quotient`, in `RT(B, A)`.
  * Quotienting implementations by equality of semantic arrows gives an equivalence with every
    full subcategory of effective domains (Theorem 38.21).
  * On the category of effective bases, equality of effective-point denotations detects the
    quotient (Theorem 38.21). The canonical coding gives `C_ad` (Theorem 39.1(3)).
  * On presented partial computations the quotient is equivalent to `KΣ` and preserves the
    execution trace. Hence the interaction categories are equivalent (Theorem 39.2).
* `Programs.theoremC_terms`, in any relative PCA `B`.
  * Finite trees, with names supplied for the parameters, have tracked constructors, substitution
    and data quotation (Proposition 40.3).
  * There are uniform compilers for constants, composition and specialization (Proposition 40.1).
  * A uniform delayed compiler satisfies the raw application equation `r x ≃ (t r) x` under the
    two-sided pca convention (Theorem 40.8).

Under the weaker convention only the implication `WeakRelativePCA.le_app_recAt` holds. The typed
interpretation of terms in `RT(B, A)`, with its substitution law, is
`Relative.interpretation` and `Relative.interpretation_subst`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w₂ w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

namespace PresOver

variable {C : Type*} [Category* C] {B : Type*} [Category* B] {F : B ⥤ C} [Regular C]

/-- Implementations of the same arrow agree on common projective refinements (Theorem 38.21): the
two refinements lie over the given denotations, their comparison arrows are regular epimorphisms
on names interpreting identities, and one implementation between them interprets both arrows. -/
theorem exists_refinement_implementation (hC : EnoughRegularProjectives C)
    {P P' Q Q' : PresOver F} (hP : P.base = P'.base) (hQ : Q.base = Q'.base) (φ : P ⟶ Q)
    (φ' : P' ⟶ Q') (h : φ.base ≫ eqToHom hQ = eqToHom hP ≫ φ'.base) :
    ∃ (R S : Proj F) (hR : R.obj.base = P.base) (hS : S.obj.base = Q.base)
      (a : R.obj ⟶ P) (a' : R.obj ⟶ P') (b : S.obj ⟶ Q) (b' : S.obj ⟶ Q') (ψ : R ⟶ S),
        a.base = eqToHom hR ∧ a'.base = eqToHom hR ≫ eqToHom hP ∧
        b.base = eqToHom hS ∧ b'.base = eqToHom hS ≫ eqToHom hQ ∧
        IsRegularEpi a.names ∧ IsRegularEpi a'.names ∧
        IsRegularEpi b.names ∧ IsRegularEpi b'.names ∧ (ψ.hom ≫ b).base = (a ≫ φ).base ∧
          (ψ.hom ≫ b').base = (a' ≫ φ').base := by
  obtain ⟨R, hR, a, a', ea, ea', ha, ha'⟩ := exists_common_refinement hC P P' (eqToIso hP)
  obtain ⟨S, hS, b, b', eb, eb', hb, hb'⟩ := exists_common_refinement hC Q Q' (eqToIso hQ)
  obtain ⟨ψ, hψ⟩ := exists_implementation (Q := S.obj) R.property
    (eqToHom hR ≫ φ.base ≫ eqToHom hS.symm)
  rw [eqToIso.hom] at ea' eb'
  refine ⟨R, S, hR, hS, a, a', b, b', ObjectProperty.homMk ψ, ea, ea', eb, eb', ha, ha', hb, hb',
    ?_, ?_⟩
  · change ψ.base ≫ b.base = a.base ≫ φ.base
    rw [hψ, ea, eb]
    simp
  · change ψ.base ≫ b'.base = a'.base ≫ φ'.base
    rw [hψ, ea', eb']
    simp [h]

end PresOver

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open ApproximationTheory CoherentSignature EffectiveBasis
open Admitted IdealSubmonad
open Partial (algebraMonad)
open PresentedComputation

variable {A : Type u} (p : RelativePCA A)
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Theorem C, the presentation fibration**, in `RT(B, A)`.
* Name presentations form a fibration over effective domains and over `C_ad`, and the canonical
  name covers reindex cartesianly (Proposition 38.2, Theorem 39.1(1)).
* An implementation retains its semantic arrow `φ.base` and its tracked name map `φ.names`. On
  projective names every arrow has one (Lemma 38.7).
* The construction is invariant under change of abstract basis: inverse tracked
  approximable relations induce equivalent fibres (Proposition 29.3). Invariance under common
  refinement is `theoremC_refinement`. -/
theorem theoremC_fibration :
    (PresOver.proj (EffectiveDcpo.pointsFunctor :
      EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
        RealizabilityObject.{u, max u v} p)).IsFibered ∧
    (PresOver.proj (adPoints.{u, v} p)).IsFibered ∧
    (∀ {D E : SearchMod.{u, v} p} (f : D ⟶ E),
      (PresOver.proj (adPoints.{u, v} p)).IsStronglyCartesian f ((nameCover E).pullHom f)) ∧
    (∀ {P Q : PresOver (EffectiveDcpo.pointsFunctor :
        EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
          RealizabilityObject.{u, max u v} p)},
      RegularProjective P.names → ∀ f : P.base ⟶ Q.base, ∃ φ : P ⟶ Q, φ.base = f) ∧
    (∀ {X Y : TrackedApprox.{u, v} p} (f : TrackedApproximableRel X Y)
      (g : TrackedApproximableRel Y X),
      f.interpret ≫ g.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ X →
      g.interpret ≫ f.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ Y →
      Nonempty (Functor.Fiber (PresOver.proj (adPoints.{u, v} p)) (canonicalCover X).base ≌
        Functor.Fiber (PresOver.proj (adPoints.{u, v} p)) (canonicalCover Y).base)) :=
  ⟨inferInstance, inferInstance, fun f => nameCover_cartesian f,
    fun hP f => PresOver.exists_implementation hP f, fun f g h₁ h₂ => ⟨changeFibres f g h₁ h₂⟩⟩

set_option maxHeartbeats 400000 in
-- Elaborating the statement runs many `Category` instance searches over `RT(B, A)` and its
-- effective dcpos, which exceed the default budget.
/-- **Theorem C, invariance under common refinement**, in `RT(B, A)` (Theorem 38.21). Any two name
presentations of isomorphic effective domains have a common projective refinement, whose
comparison arrows interpret the identity and the given isomorphism. Implementations of the same
arrow agree on common projective refinements: the refinements lie over the same denotations, their
comparison arrows interpret identities, and one implementation between them interprets the arrow
on both sides. -/
theorem theoremC_refinement :
    (∀ (P Q : PresOver (EffectiveDcpo.pointsFunctor :
        EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
          RealizabilityObject.{u, max u v} p)) (e : P.base ≅ Q.base),
      ∃ (R : PresOver.Proj (EffectiveDcpo.pointsFunctor :
          EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
            RealizabilityObject.{u, max u v} p))
        (h : R.obj.base = P.base) (a : R.obj ⟶ P) (b : R.obj ⟶ Q),
        a.base = eqToHom h ∧ b.base = eqToHom h ≫ e.hom ∧
          IsRegularEpi a.names ∧ IsRegularEpi b.names) ∧
    (∀ {P P' Q Q' : PresOver (EffectiveDcpo.pointsFunctor :
        EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
          RealizabilityObject.{u, max u v} p)}
      (hP : P.base = P'.base) (hQ : Q.base = Q'.base) (φ : P ⟶ Q) (φ' : P' ⟶ Q'),
      φ.base ≫ eqToHom hQ = eqToHom hP ≫ φ'.base →
      ∃ (R S : PresOver.Proj (EffectiveDcpo.pointsFunctor :
          EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
            RealizabilityObject.{u, max u v} p))
        (hR : R.obj.base = P.base) (hS : S.obj.base = Q.base)
        (a : R.obj ⟶ P) (a' : R.obj ⟶ P') (b : S.obj ⟶ Q)
        (b' : S.obj ⟶ Q') (ψ : R ⟶ S),
          a.base = eqToHom hR ∧ a'.base = eqToHom hR ≫ eqToHom hP ∧
          b.base = eqToHom hS ∧ b'.base = eqToHom hS ≫ eqToHom hQ ∧
          IsRegularEpi a.names ∧ IsRegularEpi a'.names ∧
          IsRegularEpi b.names ∧ IsRegularEpi b'.names ∧ (ψ.hom ≫ b).base = (a ≫ φ).base ∧
            (ψ.hom ≫ b').base = (a' ≫ φ').base) :=
  ⟨fun P Q e => PresOver.exists_common_refinement enoughRegularProjectives P Q e,
    fun hP hQ φ φ' h => PresOver.exists_refinement_implementation enoughRegularProjectives hP hQ φ
      φ' h⟩

/-- **Theorem C, implemented operations**, in `RT(B, A)`.
* Projective presentations implement the total and `Σ`-partial operations of every computational
  signature (Theorem 38.21). The computational signature `compSignature` (evaluation, composition,
  specialization, constants, Kleisli composition, observations, least fixed points) is
  implemented on projective names by `coding` (Theorem 39.1(2)).
* Complete Elgot iteration and coproduct feedback have codes on any cover with projective source
  (Theorem 39.2).
* Interpretation preserves domains of definition and values: a `Σ`-partial map has an
  implementation whose domain is the pulled-back domain and whose values are interpreted to the
  values of the map (§38.5, (38.4)). -/
theorem theoremC_operations :
    (∀ {S : ComputationalSignature} (M : SemanticModel L S),
      ∃ I : ImplementedPresentation rosoliniDominance L M, ∀ s, RegularProjective (I.names s)) ∧
    (∀ {ι κ : Type} {base : ι → Prop} (M : SignatureData.{u, v} p κ base) (s : CompSort ι κ),
      RegularProjective ((coding M L).names s)) ∧
    (∀ (X Y : (submonad (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra)
      {N D : RealizabilityObject.{u, max u v} p} (_ : RegularProjective N)
      (q : N ⟶ (AlgebraIteration.equations L rosoliniDominance.{u, v} X Y).A.carrier)
      (r : D ⟶ (AlgebraIteration.solutions L rosoliniDominance.{u, v} X Y).A.carrier)
      [IsRegularEpi r], ∃ c : N ⟶ D, Denotes q r c (AlgebraIteration.iterationMap L
        rosoliniDominance.{u, v} X Y bot_mem_sigma modelNumerals_overt.{u, v}).f.arrow) ∧
    (∀ (X Y U : (submonad (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra)
      {N D : RealizabilityObject.{u, max u v} p} (_ : RegularProjective N)
      (q : N ⟶ (AlgebraTrace.entries L rosoliniDominance.{u, v} (X ⨿ U) Y U).A.carrier)
      (r : D ⟶ (AlgebraIteration.solutions L rosoliniDominance.{u, v} X Y).A.carrier)
      [IsRegularEpi r], ∃ c : N ⟶ D, Denotes q r c (AlgebraTrace.traceMorphism L
        rosoliniDominance.{u, v} bot_mem_sigma modelNumerals_overt.{u, v} X Y U).f.arrow) ∧
    (∀ {N X D Y : RealizabilityObject.{u, max u v} p} (_ : RegularProjective N) (q : N ⟶ X)
      (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (L Y).obj), ∃ u : N ⟶ (L D).obj,
        domainOf L u = (Subobject.pullback q).obj (domainOf L U) ∧
        ∀ ⦃W : RealizabilityObject.{u, max u v} p⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y),
          n ≫ u = d ≫ (L D).defined → (n ≫ q) ≫ U = y ≫ (L Y).defined → d ≫ r = y) :=
  ⟨fun M => nonempty_implementedPresentation L M, fun M s => coding_projective M L s,
    fun X Y _ _ hN q r _ => exists_iterCode L X Y hN q r,
    fun X Y U _ _ hN q r _ => exists_feedbackCode L X Y U hN q r,
    fun hN q r _ U => (exists_adequate L hN q r U).imp fun _ h => adequate_iff.mp h⟩

/-- **Theorem C, the quotient**, in `RT(B, A)`.
* Quotienting implementations by equality of their semantic arrows gives an equivalence with every
  full subcategory of effective domains (Theorem 38.21).
* On the category of effective bases, equality of effective-point denotations already detects
  this quotient, and the quotient by denotation is an equivalence (Theorem 38.21). The
  canonical coding gives `C_ad`, and parallel implementations are identified exactly when their
  interpreted maps agree (Theorem 39.1(3)).
* Presented partial computations modulo denotation are equivalent to `KΣ`. The equivalence
  preserves the execution trace and induces an equivalence of the compact closed interaction
  categories (Theorem 39.2). -/
theorem theoremC_quotient :
    (∀ 𝒟 : ObjectProperty
        (EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)),
      (PresOver.semFunctor (𝒟.ι ⋙ (EffectiveDcpo.pointsFunctor :
        EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
          RealizabilityObject.{u, max u v} p))).IsEquivalence) ∧
    (∀ M : ObjectProperty (RealizabilityObject.{u, max u v} p),
      (PresOver.denFunctor (EffectiveBasis.searchPoints
        (rosoliniDominance.{u, v} (p := p)) M)).IsEquivalence) ∧
    (∀ (M : ObjectProperty (RealizabilityObject.{u, max u v} p))
      {P Q : PresOver.Proj (EffectiveBasis.searchPoints
        (rosoliniDominance.{u, v} (p := p)) M)} (φ ψ : P ⟶ Q),
      PresOver.denRel _ φ ψ ↔ PresOver.semRel _ φ ψ) ∧
    Nonempty (CategoryTheory.Quotient (PresOver.denRel (adPoints.{u, v} p)) ≌ SearchMod.{u, v} p) ∧
    (∀ {P Q : PresOver.Proj (adPoints.{u, v} p)} (φ ψ : P ⟶ Q),
      (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{u, v} p))).map φ =
          (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{u, v} p))).map ψ ↔
        φ.hom.names ≫ Q.obj.cover = ψ.hom.names ≫ Q.obj.cover) ∧
    Nonempty (Presented L rosoliniDominance.{u, v} ≌
      Kleisli (algebraMonad rosoliniDominance.{u, v} L)) ∧
    (∀ {X Y U : Presented L rosoliniDominance.{u, v}}
      (f : (sums bot_mem_sigma L rosoliniDominance.{u, v}).sum X U ⟶
        (sums bot_mem_sigma L rosoliniDominance.{u, v}).sum Y U),
      (presentedEquivalence L).functor.map
          ((iteration bot_mem_sigma L rosoliniDominance.{u, v} modelNumerals_overt.{u, v}).tr U
            f) =
        (AlgebraInteraction.iteration L rosoliniDominance.{u, v} bot_mem_sigma
          modelNumerals_overt.{u, v}).tr ((presentedEquivalence L).functor.obj U)
            ((sumComparison bot_mem_sigma L rosoliniDominance.{u, v}).conj f)) ∧
    Nonempty (PresentedInteraction bot_mem_sigma L rosoliniDominance.{u, v}
        modelNumerals_overt.{u, v} ≌
      AlgebraInteraction.InteractionAlgebra L rosoliniDominance.{u, v} bot_mem_sigma
        modelNumerals_overt.{u, v}) :=
  ⟨fun 𝒟 => semanticEquivalence 𝒟, fun M => denotationEquivalence M,
    fun M _ _ φ ψ => denotation_iff_semantic M φ ψ, ⟨canonicalEquivalence⟩,
    fun φ ψ => canonicalEquivalence_eq_iff φ ψ, ⟨presentedEquivalence L⟩,
    fun f => presentedEquivalence_tr L f, ⟨interactionEquivalence L⟩⟩

end Relative

namespace Programs

open EffectiveTopos.Computability RawTree Compilers

variable {A : Type u} (p : RelativePCA A)

/-- **Theorem C, terms and compilers**, in a relative PCA `B`.
* Finite trees whose parameters carry supplied names have tracked constructors, tracked
  substitution and tracked data quotation, and the quotation of a tree evaluates to the tree
  (Proposition 40.3).
* Constants, composition and specialization have uniform permitted compilers
  (Proposition 40.1).
* A uniform delayed compiler satisfies the raw application equation `r x ≃ (t r) x` exactly under
  the two-sided pca convention, with a parametrized form (Theorem 40.8). -/
theorem theoremC_terms {I : Type} {P : I → Type w₂} {K : Type w₃} [Named p I]
    [∀ i, Named p (P i)] [Named p K] {b : K → List ℕ} (hb : Tracked p b) :
    Tracked p (fun j : ℕ => (.var j : RawTree P K)) ∧
    Tracked p (fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P K)) ∧
    Tracked p (fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) ∧
    Tracked p (fun z : Subst P K × RawTree P K => subst b z.1 z.2) ∧
    Tracked p (quote : RawTree P K → DataExpr P K .tree) ∧
    (∀ t : RawTree P K, treeValue (quote t) = t) ∧
    ((constCode p ∈ p.permitted ∧ compCode p ∈ p.permitted ∧ specCode p ∈ p.permitted) ∧
      (∀ a, p.app (constCode p) a = Part.some (constAt p a) ∧ constAt p a = p.kApply a ∧
        ∀ x, p.app (constAt p a) x = Part.some a) ∧
      (∀ b a, appList p (compCode p) [b, a] = Part.some (compAt p b a) ∧
        ∀ x, p.app (compAt p b a) x = (p.app a x).bind fun y => p.app b y) ∧
      (∀ t a, appList p (specCode p) [t, a] = Part.some (specAt p t a) ∧
        ∀ x, p.app (specAt p t a) x = p.app t (p.pair a x)) ∧
      ∀ b ∈ p.permitted, ∀ a ∈ p.permitted,
        constAt p a ∈ p.permitted ∧ compAt p b a ∈ p.permitted ∧ specAt p b a ∈ p.permitted) ∧
    ((∃ c ∈ p.permitted, ∀ t : A, p.app c t = Part.some (recAt p t)) ∧
      (∀ t x, p.app (recAt p t) x = (p.app t (recAt p t)).bind fun f => p.app f x) ∧
      (∀ t ∈ p.permitted, recAt p t ∈ p.permitted) ∧
      ∃ c ∈ p.permitted, ∀ h z, ∃ r, appList p c [h, z] = Part.some r ∧
        ∀ x, p.app r x = (p.app h (p.pair z r)).bind fun f => p.app f x) :=
  ⟨tracked_var, tracked_lit, tracked_node, tracked_subst hb, quote_tracked, eval_quote,
    uniform_compilers p, delayed_recursion p⟩

end Programs

end EffectiveDomainTheory
