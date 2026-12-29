import EffectiveDomainTheory.MainTheorems.TheoremA
import EffectiveDomainTheory.MainTheorems.TheoremB
import EffectiveDomainTheory.DomainTheory.PosetCompletion
import EffectiveDomainTheory.Realizers.ModestBasedDcpos
import EffectiveDomainTheory.Realizers.SemanticLifting
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# Theorem B in `Eff`

The manuscript, *Synthetic Computability via Effective Domain Theory*, states Theorem B (semantic
and numerical presentations) in the effective topos, in three parts. `TheoremBEff` has one field
for each part, and each part is a structure with one field for each clause. The clause is quoted in
the docstring of its field.

| Part | Structure | Source |
| --- | --- | --- |
| (1) The effective-point adjunction | `TheoremB.Adjunction` | Theorems 18.1 and 18.2 |
| (2) Generators and covers | `TheoremB.Presentations` | Theorems 15.1, 15.5, 16.4, 26.5 |
| (3) Bases and numerical presentations | `TheoremB.Bases` | Theorems 19.10, 19.12, 20.1 |
| (3), data on names | `TheoremB.Numerical` | Proposition 25.6, Corollary 26.6 |
| (3), what is preserved | `TheoremB.Preserved` | Theorems 27.1 and 29.1 |

`Eff` is `RT(K₁, K₁)`, with the `Σ` of `NativeComparison.sigmaTruth_native` and the dominance
`Relative.rosoliniDominance` (see `TheoremAEff`). `J` is the monad of admitted ideals on the
category `Pos(Eff)` of internal posets, and a `J`-algebra is an algebra of
`Admitted.submonad` (`TheoremA.Algebras.posets`).

A continuous dcpo with a basis as in part (3) is a `BasedDcpo`. The modest bases are the objects
`Relative.modest`, which contain `1` and are closed under binary products (Lemma 4.9).

`theoremB_eff` proves the theorem from `theoremB_semantic`, `theoremB_effectiveBases`,
`Relative.theoremB_realizability`, `PosetCompletion`, `BasedDcpos` and `ModestBasedDcpos`.
-/

noncomputable section

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic
open IdealSubmonad (Pos)
open EffectiveBasis AbstractBasis ObservationAlgebra

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => Relative.sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => Relative.rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "Mₑ" => Relative.modest.{0, v} K₁
set_option hygiene false in
local notation "Jₑ" => IdealSubmonad.posMonad (Admitted.submonad ρₑ σₑ)
set_option hygiene false in
local notation "AΣ" => IdealSubmonad.Algebra (Admitted.submonad ρₑ σₑ)
set_option hygiene false in
local notation "Presₑ" => ObservedPresentation.covEquivEffective (ρ := ρₑ) (σ := σₑ)

namespace TheoremB

/-- **Theorem B(1), the effective-point adjunction, in `Eff`.** -/
structure Adjunction : Prop where
  /-- "There is a locally ordered adjunction `F ⊣ Pt` between the internal posets and the effective
  dcpos of `Eff`": the hom-bijection of `posEffectivePointAdj` is an isomorphism of orders. -/
  locally_ordered : ∀ (P : Pos ρₑ) (D : EffectiveDcpo ρₑ σₑ),
    (posEffectivePointAdj hDₑ).homEquiv P D = (posEffectivePointHomIso hDₑ P D).toEquiv
  /-- The same on hom-objects: `ED(F P, D)` and `Pos(P, Pt D)` are isomorphic internal orders. -/
  enriched : ∀ (P : OmegaCat ρₑ) (D : ObservedDcpo ρₑ σₑ),
    Nonempty (ObservedDcpo.homObject
        (ObservedPreorder.freeObs (ObservedPreorder.canonical (σ := σₑ) P)) D ≅
      OmegaCat.functorObject P (ObservedPreorder.ptCat (ObservedPreorder.underlying D)))
  /-- "Its monad is `J`." -/
  monad : Nonempty ((posEffectivePointAdj hDₑ).toMonad ≅ Jₑ)
  /-- "Its comparison functor `D ↦ (Pt D, Pt(ε_D))`": the carrier of the algebra `K D` is `Pt D`,
  and its structure map is `Pt(ε_D)` on `J (Pt D) ≅ Pt F Pt D`. On maps `K f = Pt f`. -/
  comparison :
    (∀ D : EffectiveDcpo ρₑ σₑ,
      ((pointComparison hDₑ).obj D).A = (effectivePoints ρₑ σₑ).obj D ∧
      (pointFreeIso hDₑ ((effectivePoints ρₑ σₑ).obj D)).hom ≫ ((pointComparison hDₑ).obj D).a =
        (effectivePoints ρₑ σₑ).map ((posEffectivePointAdj hDₑ).counit.app D)) ∧
    (∀ {D E : EffectiveDcpo ρₑ σₑ} (f : D ⟶ E),
      ((pointComparison hDₑ).map f).f = (effectivePoints ρₑ σₑ).map f)
  /-- "The retracts of the effective completions `F P`", for internal posets `P`, are the objects
  of `CanonicalRetract`. -/
  retracts : ∀ D : EffectiveDcpo ρₑ σₑ,
    IsCanonicalRetract ρₑ σₑ D ↔ ∃ (P : Pos ρₑ) (s : D ⟶ (posSemanticFree ρₑ σₑ).obj P)
      (q : (posSemanticFree ρₑ σₑ).obj P ⟶ D), s ≫ q = 𝟙 D
  /-- "The `J`-algebras whose structure map has a left adjoint" are the objects of
  `SplitCategory`. -/
  split : ∀ X : AΣ, (Admitted.submonad ρₑ σₑ).IsSplit X ↔
    ∃ t : X.A ⟶ (Admitted.submonad ρₑ σₑ).obj X.A, OmegaFunctor.IsAdjoint t X.a
  /-- The comparison functor "restricts to an equivalence between" these two categories, and the
  equivalence preserves and reflects the order of maps. -/
  equivalence :
    (∀ D : CanonicalRetract ρₑ σₑ,
      ((canonicalComparison hDₑ).obj D).obj = (pointComparison hDₑ).obj D.obj) ∧
    (canonicalComparison hDₑ).IsEquivalence ∧
    (∀ {D E : CanonicalRetract ρₑ σₑ} (f g : D ⟶ E),
      (canonicalComparison hDₑ).map f ≤ (canonicalComparison hDₑ).map g ↔ f ≤ g)

/-- **Theorem B(2), presentations by generators and covers, in `Eff`.** An `ObservedPresentation`
consists of a preorder of generators, a family of relations `c` which place the generator `ℓ(c)`
below the supremum of the ideal of generators `I_c`, and a family of observations on the
generators. -/
structure Presentations : Prop where
  /-- "Every effective dcpo is presented by a preorder of generators, a family of relations […] and
  a family of observations on the generators." -/
  presented : ∀ D : EffectiveDcpo ρₑ σₑ,
    ∃ X : ObservedPresentation ρₑ σₑ, Nonempty ((Presₑ).functor.obj X ≅ D)
  /-- "The maps of effective dcpos are the maps of such presentations", with their order. -/
  maps : ∀ X Y : ObservedPresentation ρₑ σₑ,
    Function.Bijective (fun f : X ⟶ Y => (Presₑ).functor.map f) ∧
    ∀ f g : X ⟶ Y, (Presₑ).functor.map f ≤ (Presₑ).functor.map g ↔ f ≤ g
  /-- "The presentations without covers give exactly the effective dcpos whose underlying dcpo is
  algebraic." -/
  algebraic : ∀ D : EffectiveDcpo ρₑ σₑ, Ideal.IsAlgebraic (EffectiveDcpo.dcpo D) ↔
    ∃ X : ObservedPresentation ρₑ σₑ, X.IsEmptyCover ∧ Nonempty ((Presₑ).functor.obj X ≅ D)
  /-- "The retracts of these are the effective dcpos whose underlying dcpo is continuous." -/
  continuous : ∀ D : EffectiveDcpo ρₑ σₑ, Ideal.IsContinuous (EffectiveDcpo.dcpo D) ↔
    ∃ X : ObservedPresentation ρₑ σₑ, X.IsEmptyCover ∧
      ∃ (s : D ⟶ (Presₑ).functor.obj X) (q : (Presₑ).functor.obj X ⟶ D), s ≫ q = 𝟙 D
  /-- The last two sentences on maps: the locally ordered equivalences `Kl(T̂) ≃ AlgED_Σ` and
  `Kar Kl(T̂) ≃ Cont_Σ` (Theorems 15.3 and 15.8). -/
  completions :
    (∀ {X Y : ObservedKleisli ρₑ σₑ} (f g : X ⟶ Y),
      (algebraicEquiv (ρ := ρₑ) (σ := σₑ)).functor.map f ≤ algebraicEquiv.functor.map g ↔
        f ≤ g) ∧
    (∀ {X Y : Karoubi (ObservedKleisli ρₑ σₑ)} (f g : X ⟶ Y),
      (continuousEquiv (ρ := ρₑ) (σ := σₑ)).functor.map f ≤ continuousEquiv.functor.map g ↔
        f ≤ g)
  /-- The presentations on names (Theorem 26.5): tracked presentations and tracked arrows present
  all effective dcpos and their maps, those without covers present the algebraic ones, and the
  correspondence commutes with substitution in parameters. -/
  tracked :
    Nonempty (Relative.TrackedCov.{0, v} K₁ ≌ Relative.RTEffectiveDcpo.{0, v} K₁) ∧
    Nonempty (Relative.EmptyCoverTrackedCov.{0, v} K₁ ≌
      Relative.RTAlgebraicEffectiveDcpo.{0, v} K₁) ∧
    (∀ (X Y : Relative.TrackedCovPresentation.{0, v} K₁) {Γ Δ : Effₑ}
      (s : Δ ⟶ Γ) (φ : Γ ⟶ (ObservedDcpo.homObject (Relative.interpretCov K₁ X).completion
        (Relative.interpretCov K₁ Y).completion).carrier),
      Relative.trackedFamilyEquiv X Y Δ (s ≫ φ) = s ≫ Relative.trackedFamilyEquiv X Y Γ φ)

/-- **Theorem B(3), data on names, in `Eff`.** The numerical presentation of a dcpo `D` with a
modest basis `κ : B → D`. -/
structure Numerical : Prop where
  /-- "For modest bases, partial equivalence relations on natural numbers present the carriers": a
  basis has a numerical presentation exactly when it is modest. The presentation contains a partial
  equivalence relation on `K₁`, which is the set of natural numbers, and an isomorphism of its
  quotient with `B`. The presented order and approximation are `κa ≤ κb` and `κa ≪ κb`. -/
  carriers :
    (∀ X : BasedDcpo ρₑ σₑ,
      Nonempty (Relative.NumericalBasis X) ↔ Relative.IsModestObject X.basis) ∧
    (∀ (X : BasedDcpo ρₑ σₑ) (N : Relative.NumericalBasis X) ⦃T : Effₑ⦄
      (a b : T ⟶ (Relative.interpretAp K₁ N.names).pres.B.carrier),
      ((Relative.interpretAp K₁ N.names).pres.B.relates a b ↔
        X.dcpo.A.relates (a ≫ N.incl) (b ≫ N.incl)) ∧
      ((Relative.interpretAp K₁ N.names).pres.Approx a b ↔
        (Ideal.wayBelow X.dcpo).Holds (a ≫ N.incl) (b ≫ N.incl)))
  /-- "Proof names present the ordinary preorders": on names the order is the image of the proof
  names. -/
  orders : ∀ Y : Relative.TrackedApprox.{0, v} K₁,
    (Subobject.pullback (Relative.ctxCover K₁ Y.per [(), ()])).obj
        (Relative.TrackedApprox.order Y) =
      imageSubobject (Assembly.quotientMap (Y.relEndpoint (ApproximationTheory.ApRel.le ())))
  /-- "Tracked streams semidecide approximation": on names, approximation is the domain on which the
  tracked binary stream has a hit. -/
  approximation : ∀ Y : Relative.TrackedApprox.{0, v} K₁,
    (Subobject.pullback (Relative.ctxCover K₁ Y.per [(), ()])).obj
        (Relative.TrackedApprox.approx Y) =
      Relative.streamClassifier (Y.posStream (ApproximationTheory.ApPos.approx ()))
  /-- "[…] and the arrow matrices": every map `f : D → E` has a tracked approximable relation, whose
  stream semidecides `κc ≪ f(κb)`, and every tracked approximable relation belongs to exactly one
  map. -/
  matrices : ∀ (X X' : BasedDcpo ρₑ σₑ) (N : Relative.NumericalBasis X)
      (N' : Relative.NumericalBasis X'),
    (∀ f : X.effective hDₑ ⟶ X'.effective hDₑ,
      ∃ t : Relative.TrackedApproximableRel N.names N'.names, ∀ ⦃T : Effₑ⦄
        (c : T ⟶ (Relative.interpretAp K₁ N'.names).pres.B.carrier)
        (b : T ⟶ (Relative.interpretAp K₁ N.names).pres.B.carrier),
        Family.Holds (Relative.pairRelation t.stream t.saturated) c b ↔
          (Ideal.wayBelow X'.dcpo).Holds (c ≫ N'.incl) (b ≫ N.incl ≫ f.f.map.arrow)) ∧
    (∀ t : Relative.TrackedApproximableRel N.names N'.names,
      ∃! f : X.effective hDₑ ⟶ X'.effective hDₑ, ∀ ⦃T : Effₑ⦄
        (c : T ⟶ (Relative.interpretAp K₁ N'.names).pres.B.carrier)
        (b : T ⟶ (Relative.interpretAp K₁ N.names).pres.B.carrier),
        Family.Holds (Relative.pairRelation t.stream t.saturated) c b ↔
          (Ideal.wayBelow X'.dcpo).Holds (c ≫ N'.incl) (b ≫ N.incl ≫ f.f.map.arrow))
  /-- "Computable witnesses realize the laws": the laws of a basis carry tracked transformations of
  proof names, and a saturated stream is an approximable relation exactly when its laws have such
  transformations (Corollary 25.4). -/
  laws :
    (∀ (Y : Relative.TrackedApprox.{0, v} K₁) (a : Relative.approxTheory.Axiom),
      ∃ t : (Y.translate (Relative.approxTheory.premise a)).proofCover.obj ⟶
          (Y.translate (Relative.approxTheory.conclusion a)).proofCover.obj,
        t ≫ (Y.translate (Relative.approxTheory.conclusion a)).proofCover.endpoint =
          (Y.translate (Relative.approxTheory.premise a)).proofCover.endpoint) ∧
    (∀ (Y Y' : Relative.TrackedApprox.{0, v} K₁)
      (θ : Relative.ctxNames K₁ (Relative.pairPer Y Y') [true, false] ⟶ Relative.streams K₁)
      (hθ : Relative.IsSaturated Y Y' θ),
      (Relative.interpretAp K₁ Y).pres.IsApproximableRelation (Relative.interpretAp K₁ Y').pres
          (Relative.pairRelation θ hθ) ↔
        ∀ a : ApproximationTheory.EdgeAxiom,
          ∃ t : ((Relative.pairData Y Y' θ hθ).translate
                (Relative.approximableMapTheory.premise (.edge a ()))).proofCover.obj ⟶
              ((Relative.pairData Y Y' θ hθ).translate
                (Relative.approximableMapTheory.conclusion (.edge a ()))).proofCover.obj,
            t ≫ ((Relative.pairData Y Y' θ hθ).translate
                (Relative.approximableMapTheory.conclusion (.edge a ()))).proofCover.endpoint =
              ((Relative.pairData Y Y' θ hθ).translate
                (Relative.approximableMapTheory.premise (.edge a ()))).proofCover.endpoint)
  /-- "Split search presents overtness": the object presented by a partial equivalence relation is
  overt exactly when it has a split search presentation (Proposition 25.6). -/
  search : ∀ r : Relative.PER ℕ,
    Overt ρₑ σₑ (Assembly.quotientObject (Relative.perAssembly.{0, v} (p := K₁) r)) ↔
      Nonempty (Relative.SplitSearchPresentation.{0, v} (p := K₁) r)

/-- **Theorem B(3), what the correspondence preserves, in `Eff`.** The correspondence is stated for
all effective bases `P` and for the tracked ones. `toEffective` sends a basis to its completion with
its observations and an approximable relation to its map. `kleisliSplitting` sends them to the
algebra of effective points and its homomorphism. -/
structure Preserved : Prop where
  /-- "The correspondence preserves composition": the relation of an identity is approximation, and
  the relation of a composite is `{(b, d) | ∃ c, κc ≪ f(κb) ∧ κd ≪ g(κc)}`. -/
  composition :
    (∀ (X : BasedDcpo ρₑ σₑ) ⦃T : Effₑ⦄ (a b : T ⟶ X.basis),
      Family.Holds (BasedDcpo.mapRelation (𝟙 (X.effective hDₑ))) a b ↔
        (Ideal.wayBelow X.dcpo).Holds (a ≫ X.incl) (b ≫ X.incl)) ∧
    (∀ {X Y Z : BasedDcpo ρₑ σₑ} (f : X.effective hDₑ ⟶ Y.effective hDₑ)
      (g : Y.effective hDₑ ⟶ Z.effective hDₑ) ⦃T : Effₑ⦄ (d : T ⟶ Z.basis) (b : T ⟶ X.basis),
      Family.Holds (BasedDcpo.mapRelation (f ≫ g)) d b ↔
        Locally T (fun V x => ∃ c : V ⟶ Y.basis,
          Family.Holds (BasedDcpo.mapRelation f) c (x ≫ b) ∧
            Family.Holds (BasedDcpo.mapRelation g) (x ≫ d) c))
  /-- The correspondence as a square of categories: completion followed by effective points is
  Kleisli splitting, and on bases in `M` the three edges are equivalences (Theorem 29.1). -/
  square :
    Nonempty (kleisliSplitting hDₑ ≅ toEffective hDₑ ⋙ pointComparison hDₑ) ∧
    (kleisliSplitting hDₑ).Full ∧ (kleisliSplitting hDₑ).Faithful ∧
    (semanticOf hDₑ Mₑ).IsEquivalence ∧ (splittingOf hDₑ Mₑ).IsEquivalence ∧
    (pointsOf hDₑ Mₑ).IsEquivalence ∧
    Nonempty (splittingOf hDₑ Mₑ ≅ semanticOf hDₑ Mₑ ⋙ pointsOf hDₑ Mₑ)
  /-- The same square on names: tracked bases and tracked approximable relations present the
  effective dcpos with a modest basis and their algebras of effective points (Corollary 26.6). An
  algebra whose compact part has a semidecidable modest basis is presented on names
  (Corollary 29.2). -/
  tracked :
    Nonempty (Relative.ApTrk.{0, v} K₁ ≌ Relative.ApMod.{0, v} K₁) ∧
    Nonempty (Relative.ApTrk.{0, v} K₁ ≌ Relative.SearchMod.{0, v} K₁) ∧
    Nonempty (Relative.ApTrk.{0, v} K₁ ≌ Relative.SplitMod.{0, v} K₁) ∧
    Nonempty (Relative.trackedApprox.{0, v} K₁ ⋙ splittingOf _ Mₑ ≅
      (Relative.trackedApprox.{0, v} K₁ ⋙ semanticOf _ Mₑ) ⋙ pointsOf _ Mₑ) ∧
    (∀ {X : (Admitted.submonad ρₑ σₑ).Algebra} {t : X.A ⟶ (Admitted.submonad ρₑ σₑ).obj X.A},
      OmegaFunctor.IsAdjoint t X.a → Admitted.HasSemidecidableBasisIn Mₑ X →
      ∃ Y : Relative.ApTrk.{0, v} K₁,
        Nonempty ((kleisliSplitting hDₑ).obj (Relative.interpretAp K₁ Y) ≅ X))
  /-- Maps and points through their semidecidable observations: approximable relations are the
  homomorphisms of the traces of observations, and effective points are the `Σ`-valued characters
  (Theorem 21.2). -/
  observations :
    (∀ P Q : EffectiveBasis hDₑ, Nonempty ((P ⟶ Q) ≃
      {h : (Q.pres.traceLocus σₑ : Effₑ) ⟶ (P.pres.traceLocus σₑ : Effₑ) //
        IsHom (traceLocus_isObservation hDₑ) (traceLocus_isObservation hDₑ) h})) ∧
    (∀ P : EffectiveBasis hDₑ, Nonempty (((kleisliSplitting hDₑ).obj P).A ≅
      sigmaSpec (traceLocus_isObservation (R := P.pres) hDₑ)))
  /-- "[…] finite products": for all effective bases, for the modest ones and for the tracked
  ones. -/
  products :
    PreservesFiniteProducts (toEffective hDₑ) ∧ PreservesFiniteProducts (kleisliSplitting hDₑ) ∧
    HasFiniteProducts (ApOf hDₑ Mₑ) ∧
    PreservesFiniteProducts (ObjectProperty.ι (fun P : EffectiveBasis hDₑ =>
      Mₑ P.pres.B.carrier) ⋙ toEffective hDₑ) ∧
    PreservesFiniteProducts (ObjectProperty.ι (fun P : EffectiveBasis hDₑ =>
      Mₑ P.pres.B.carrier) ⋙ kleisliSplitting hDₑ) ∧
    HasFiniteProducts (Relative.ApTrk.{0, v} K₁) ∧
    PreservesFiniteProducts (Relative.trackedApprox.{0, v} K₁ ⋙
      ObjectProperty.ι (fun P : Relative.RTEffectiveBasis.{0, v} K₁ =>
        Relative.IsModestObject P.pres.B.carrier) ⋙ toEffective _) ∧
    PreservesFiniteProducts (Relative.trackedApprox.{0, v} K₁ ⋙
      ObjectProperty.ι (fun P : Relative.RTEffectiveBasis.{0, v} K₁ =>
        Relative.IsModestObject P.pres.B.carrier) ⋙ kleisliSplitting _)
  /-- "[…] and partiality": the basis `1 + B` presents the lifted domain `D⊥`, whose algebra of
  effective points is the lift of the algebra of `D`, compatibly with the units. -/
  lifting :
    (∀ P : EffectiveBasis hDₑ, Nonempty ((toEffective hDₑ).obj
        (onePlus hDₑ Relative.bot_mem_sigma Relative.two_overt P) ≅
      EffectiveDcpo.ofObservedDcpo.obj (Partial.observed (P.pres.observed hDₑ)))) ∧
    (∀ (L : ∀ A : Effₑ, PartialMapClassifier ρₑ σₑ A) (P : EffectiveBasis hDₑ),
      Nonempty ((kleisliSplitting hDₑ).obj
          (onePlus hDₑ Relative.bot_mem_sigma Relative.two_overt P) ≅
        (Partial.algebraMonad hDₑ L).obj ((kleisliSplitting hDₑ).obj P)) ∧
      (splittingComparison hDₑ).hom.app P ≫
          (Partial.pointAlgebra hDₑ).map (Partial.etaObs (P.pres.observed hDₑ)) ≫
            (pointComparison hDₑ).map
              (onePlusEffectiveIso hDₑ Relative.bot_mem_sigma Relative.two_overt P).inv ≫
              (splittingComparison hDₑ).inv.app
                (onePlus hDₑ Relative.bot_mem_sigma Relative.two_overt P) ≫
                (onePlusSplittingIso hDₑ Relative.bot_mem_sigma Relative.two_overt P L).hom =
        (Partial.algebraMonad hDₑ L).η.app ((kleisliSplitting hDₑ).obj P))
  /-- Partiality, as a comparison of monads: the lifting monad on dcpos with observations
  corresponds to the lifted partiality monad on `J`-algebras, with unit and multiplication. -/
  partiality : ∀ L : ∀ A : Effₑ, PartialMapClassifier ρₑ σₑ A,
    Nonempty ((Partial.observedMonad ρₑ σₑ).toFunctor ⋙ Partial.pointAlgebra hDₑ ≅
      Partial.pointAlgebra hDₑ ⋙ (Partial.algebraMonad hDₑ L).toFunctor) ∧
    ∀ X : ObservedDcpo ρₑ σₑ,
      (Partial.pointAlgebra hDₑ).map (Partial.etaObs X) ≫
          (Partial.comparisonIso hDₑ L X).hom =
        (Partial.algebraMonad hDₑ L).η.app ((Partial.pointAlgebra hDₑ).obj X) ∧
      (Partial.pointAlgebra hDₑ).map (Partial.multObs X) ≫
          (Partial.comparisonIso hDₑ L X).hom =
        (Partial.comparisonIso hDₑ L (Partial.observed X)).hom ≫
          (Partial.algebraMonad hDₑ L).map (Partial.comparisonIso hDₑ L X).hom ≫
            (Partial.algebraMonad hDₑ L).μ.app ((Partial.pointAlgebra hDₑ).obj X)
  /-- Partiality on names: the lift of a tracked presentation is tracked, naturally in tracked
  approximable relations, for the algebras and for the completions. Tracked partial maps are the
  `Σ`-partial maps of modest objects (Theorem 27.1). -/
  tracked_partiality :
    (∀ L : ∀ A : Effₑ, PartialMapClassifier ρₑ σₑ A,
      (∀ Y : Relative.ApTrk.{0, v} K₁,
        Nonempty ((kleisliSplitting hDₑ).obj
            (Relative.interpretAp K₁ (Relative.liftedPresentation Y)) ≅
          (Partial.algebraMonad hDₑ L).obj
            ((kleisliSplitting hDₑ).obj (Relative.interpretAp K₁ Y)))) ∧
      Nonempty (Relative.liftTracked.{0, v} L ⋙ (Relative.trackedSplittingEquiv.{0, v} K₁).functor ≅
        (Relative.trackedSplittingEquiv.{0, v} K₁).functor ⋙ Relative.liftSplit L) ∧
      Nonempty (Relative.liftTracked.{0, v} L ⋙ (Relative.trackedSemanticEquiv.{0, v} K₁).functor ≅
        (Relative.trackedSemanticEquiv.{0, v} K₁).functor ⋙ Relative.liftSearch.{0, v} K₁)) ∧
    (Relative.ExternalPartial.realizeModest.{0, v} (p := K₁)).IsEquivalence
  /-- "[…] and is stable under change of parameter": families of maps over `Γ` are families of
  approximable relations over `Γ`, and the correspondence commutes with substitution along every
  `s : Δ → Γ`. -/
  parameters : ∀ P Q : EffectiveBasis hDₑ,
    Nonempty (ObservedDcpo.homObject (observedOf P) (observedOf Q) ≅
      P.pres.approximableMapObject hDₑ P.isEffective (observedOf Q)) ∧
    ∀ {Γ Δ : Effₑ} (s : Δ ⟶ Γ)
      (φ : Γ ⟶ (ObservedDcpo.homObject (observedOf P) (observedOf Q)).carrier),
      familyEquiv P Q Δ (s ≫ φ) = s ≫ familyEquiv P Q Γ φ

/-- **Theorem B(3), bases and numerical presentations, in `Eff`.** "Let a continuous dcpo have a
basis on which approximation is semidecidable and over which existential quantification preserves
semidecidability": this is a `BasedDcpo`, with its basis `κ : B → D`. -/
structure Bases : Prop where
  /-- "Take as observations the Scott opens with semidecidable restriction to the basis." -/
  observations : ∀ (X : BasedDcpo ρₑ σₑ) ⦃Γ : Effₑ⦄
    (U : Γ ⟶ (Upper.obj X.dcpo.A).carrier),
    (X.effective hDₑ).A.obs.Factors U ↔ Upper.IsScott X.dcpo U ∧
      (SemidecidableUpper.uppers σₑ (IsScottBasis.basis X.dcpo X.incl)).Factors
        (U ≫ Upper.comap (X.dcpo.A.inductionMap X.incl))
  /-- "The effective points are the rounded ideals with semidecidable membership." The rounded ideal
  of `x` is `{b | κb ≪ x}`, and `x` is effective exactly when this ideal is semidecidable. -/
  points : ∀ X : BasedDcpo ρₑ σₑ,
    (∃ e : ObservedPreorder.ptCat (X.effective hDₑ).A ≅
        X.presentation.rounded.induced (X.presentation.sigmaRounded σₑ).arrow,
      ∀ ⦃Γ : Effₑ⦄ (x : Γ ⟶ (ObservedPreorder.ptCat (X.effective hDₑ).A).carrier)
        (b : Γ ⟶ X.basis),
        X.presentation.Mem b (x ≫ e.hom.arrow ≫ (X.presentation.sigmaRounded σₑ).arrow) ↔
          (Ideal.wayBelow X.dcpo).Holds (b ≫ X.incl)
            (x ≫ (ObservedPreorder.ptIncl (X.effective hDₑ).A).arrow)) ∧
    (∀ ⦃Γ : Effₑ⦄ (I : Γ ⟶ X.presentation.rounded.carrier),
      (X.presentation.sigmaRounded σₑ).Factors I ↔
        Admissible ρₑ σₑ (X.presentation.memberFamily I)) ∧
    (∀ ⦃Γ : Effₑ⦄ (x : Γ ⟶ X.dcpo.A.carrier),
      (X.effective hDₑ).A.points.Factors x ↔ Admissible ρₑ σₑ (X.approximants x))
  /-- "Maps of effective dcpos between two such domains correspond to semidecidable approximable
  relations between the bases." The relation of `f` holds at `(b, c)` exactly when
  `κc ≪ f(κb)`. -/
  maps : ∀ X Y : BasedDcpo ρₑ σₑ,
    ∃ e : (X.effective hDₑ ⟶ Y.effective hDₑ) ≃
        {F : Subobject (Y.basis ⊗ X.basis) //
          X.presentation.IsApproximableRelation Y.presentation F ∧ Admissible ρₑ σₑ F},
      ∀ (f : X.effective hDₑ ⟶ Y.effective hDₑ) ⦃Γ : Effₑ⦄ (c : Γ ⟶ Y.basis) (b : Γ ⟶ X.basis),
        Family.Holds (e f).val c b ↔
          (Ideal.wayBelow Y.dcpo).Holds (c ≫ Y.incl) (b ≫ X.incl ≫ f.f.map.arrow)
  /-- "For modest bases, partial equivalence relations on natural numbers present the carriers, and
  proof names present the ordinary preorders. Tracked streams semidecide approximation and the arrow
  matrices. Computable witnesses realize the laws, and split search presents overtness." -/
  numerical : Numerical.{v}
  /-- "The correspondence preserves composition, finite products and partiality and is stable under
  change of parameter." -/
  preserved : Preserved.{v}

/-! ## Proofs -/

/-- **Theorem B(1) in `Eff`**: Theorems 18.1 and 18.2. -/
theorem adjunction_eff : Adjunction.{v} where
  locally_ordered := posEffectivePointAdj_homEquiv hDₑ
  enriched P D := ⟨ObservedDcpo.effectivePointHomIso hDₑ P D⟩
  monad := ⟨posPointMonadIso hDₑ⟩
  comparison := ⟨fun D => ⟨rfl, pointComparison_a_counit hDₑ D⟩, fun _ => rfl⟩
  retracts := isCanonicalRetract_iff_poset hDₑ
  split := (Admitted.submonad ρₑ σₑ).isSplit_iff_adjoint
  equivalence := ⟨fun _ => rfl,
    inferInstanceAs (canonicalEquiv hDₑ).functor.IsEquivalence,
    fun f g => canonicalComparison_order hDₑ f g⟩

/-- **Theorem B(2) in `Eff`**: Theorems 15.1, 15.5, 16.4 and 26.5. -/
theorem presentations_eff : Presentations.{v} where
  presented D := ⟨_, ⟨(Presₑ).functor.objObjPreimageIso D⟩⟩
  maps X Y := ⟨(Presₑ).fullyFaithfulFunctor.map_bijective X Y,
    fun f g => ObservedPresentation.covEquivEffective_order f g⟩
  algebraic := ObservedPresentation.isAlgebraic_iff_emptyCover (Relative.isInitialEmpty.{0, v} K₁)
  continuous := ObservedPresentation.isContinuous_iff_emptyCover
    (Relative.isInitialEmpty.{0, v} K₁)
  completions := by
    obtain ⟨s₁, s₂, -⟩ := theoremB_semantic hDₑ
    exact ⟨s₁, s₂⟩
  tracked := ⟨⟨Relative.trackedCovEquiv.{0, v} K₁⟩, ⟨Relative.emptyCoverEquiv.{0, v} K₁⟩,
    fun X Y _ _ s φ => Relative.trackedFamilyEquiv_subst X Y s φ⟩

/-- **Theorem B(3), data on names, in `Eff`**: Proposition 25.6 and Corollary 26.6. -/
theorem numerical_eff : Numerical.{v} where
  carriers := ⟨Relative.nonempty_numericalBasis_iff,
    fun _ N _ a b => ⟨N.order_iff a b, N.approx_iff_wayBelow a b⟩⟩
  orders := Relative.TrackedApprox.pullback_order
  approximation := Relative.TrackedApprox.pullback_approx
  matrices _ _ N N' := ⟨N.exists_tracked N', N.existsUnique_map N'⟩
  laws := ⟨fun Y a => ⟨Y.axiomProof a, Y.axiomProof_endpoint a⟩, fun _ _ θ hθ =>
    (Relative.edgeLaws_iff_isApproximableRelation θ hθ).symm.trans
      (Relative.edgeLaws_iff_proofs θ hθ)⟩
  search r := Relative.overt_iff_splitSearchPresentation r

/-- **Theorem B(3), what is preserved, in `Eff`**: Theorems 27.1 and 29.1. -/
theorem preserved_eff : Preserved.{v} := by
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂, q₁₃, q₁₄, q₁₅⟩ :=
    theoremB_effectiveBases hDₑ Mₑ
  obtain ⟨-, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, -, -, -, -, -, r₁₆⟩ :=
    Relative.theoremB_realizability.{0, v} K₁
  obtain ⟨c₁, c₂, c₃⟩ := q₁₀ (Relative.modest_closedUnderFiniteProducts.{0, v} K₁)
  exact
    { composition := ⟨fun _ _ a b => BasedDcpo.holds_mapRelation_id a b,
        fun f g _ d b => BasedDcpo.holds_mapRelation_comp f g d b⟩
      square := ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩
      tracked := ⟨r₃, r₄, r₅, r₆, r₁₀⟩
      observations := ⟨q₁₁, q₁₂⟩
      products := ⟨q₈, q₉, c₁, c₂, c₃, r₇, r₈, r₉⟩
      lifting := ⟨fun P => ⟨onePlusEffectiveIso hDₑ Relative.bot_mem_sigma Relative.two_overt P⟩,
        fun L P => q₁₃ Relative.bot_mem_sigma Relative.two_overt L P⟩
      partiality := q₁₄
      tracked_partiality := ⟨fun L => ⟨(r₁₆ L).1, (r₁₆ L).2, ⟨Relative.trackedSemanticLift L⟩⟩, r₂⟩
      parameters := q₁₅ }

/-- **Theorem B(3) in `Eff`**: Theorems 19.10, 19.12 and 20.1. -/
theorem bases_eff : Bases.{v} where
  observations X _ U := IsScottBasis.factors_obs_iff X.dcpo X.incl U
  points X := ⟨⟨X.pointsIso hDₑ, fun _ x b => X.mem_pointsIso hDₑ x b⟩,
    fun _ I => X.presentation.factors_sigmaRounded_iff I,
    fun _ x => X.factors_points_iff hDₑ x⟩
  maps X Y := ⟨BasedDcpo.mapEquiv hDₑ X Y, fun f _ c b => BasedDcpo.holds_mapRelation f c b⟩
  numerical := numerical_eff
  preserved := preserved_eff

end TheoremB

/-- **Theorem B (semantic and numerical presentations) in `Eff`**, with one field for each part of
the manuscript's statement. -/
structure TheoremBEff : Prop where
  /-- The `Σ` of `RT(K₁, K₁)` is the `Σ` of `Eff`, the semidecidable truth values. -/
  sigma_eq : σₑ = semidecidableTruth.{v}
  /-- **(1) The effective-point adjunction.** -/
  adjunction : TheoremB.Adjunction.{v}
  /-- **(2) Presentations by generators and covers.** -/
  presentations : TheoremB.Presentations.{v}
  /-- **(3) Bases and numerical presentations.** -/
  bases : TheoremB.Bases.{v}

/-- **Theorem B in `Eff`.** -/
theorem theoremB_eff : TheoremBEff.{v} where
  sigma_eq := NativeComparison.sigmaTruth_native
  adjunction := TheoremB.adjunction_eff
  presentations := TheoremB.presentations_eff
  bases := TheoremB.bases_eff

end EffectiveDomainTheory
