import EffectiveDomainTheory.Realizers.RelativeApproximation
import EffectiveDomainTheory.Realizers.EffectiveBasisRecognition

/-!
# The adequacy characterization in `RT(B, A)` (Corollary 26.6, Theorem 29.1)

The general square (`EffectiveBasis.squareComparison`), applied to the Rosolini
dominance of `RT(B, A)` and to modest bases, together with the upper equivalence
`trackedApproxEquiv`:

```
  Ap_trk  ──≃──▶  Ap_Σ,mod
    │                │ Kleisli splitting
   D(-)              ▼
    ▼               A_Σ,sp
  Search_Σ,mod ─PtΣ─▶
```

* `SearchMod p` is `Search_Σ,mod`: the full subcategory of `EDcpoΣ` on the completions of
  effective bases with modest basis. `SplitMod p` is `A_Σ,sp`: the full subcategory of
  `AΣ` on their Kleisli splittings `A_r`.
* **Corollary 26.6** (`trackedSemanticEquiv`): tracked presentations and tracked approximable
  relations present `Search_Σ,mod`, up to isomorphism. An equivalence preserves and reflects
  equality of the represented maps and preserves composition.
* **Theorem 29.1** (`trackedSquare`): Kleisli splitting of the internalization is the composite
  through `D_(-)` and `PtΣ`, up to the canonical comparison `A_r ≅ PtΣ D_r`. The four edges are
  equivalences (`trackedApproxEquiv`, `semanticEquiv`, `splittingEquiv`, `pointsEquiv`).
* *Finite products.* Modest objects contain `1` (`IsModestObject.tensorUnit`, the singleton
  assembly) and are closed under binary products (Lemma 4.9). So `Ap_Σ,mod` and `Ap_trk` have
  finite products. All four edges preserve them, and so do completion into `EDcpoΣ`, Kleisli
  splitting into `AΣ`, and the inclusions of `Search_Σ,mod` and `A_Σ,sp`. On objects they
  are the product presentations of §20.1.
* **Corollary 29.2** (`exists_tracked_canonical`): an algebraic computational domain with an
  overt, modest, semidecidably ordered algebraic basis is the Kleisli splitting of a tracked
  presentation. Theorem 26.1 (the finite-hit and search comparisons) is applied to the
  canonical compact part `K(A)`.
* **Proposition 29.3** (`trackedChangeIso`): inverse tracked approximable relations, inverse after
  interpretation, induce inverse semantic, computational and semidecidable-observation maps. The
  hypotheses are equations of interpreted matrices, so the conclusion does not depend on the
  tracker representatives (`TrackedApproximableRel.interpret_eq_iff`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality
open EffectiveBasis

variable {A : Type u} (p : RelativePCA A)

/-! ## Modest bases are closed under finite products -/

/-- The terminal object of `RT(B, A)` is modest: it is the singleton assembly. -/
theorem IsModestObject.tensorUnit :
    IsModestObject (𝟙_ (RealizabilityObject.{u, max u v} p)) :=
  ⟨Assembly.unit p, ⟨fun _ _ _ _ _ => @Subsingleton.elim PUnit _ _ _⟩,
    ⟨RealizabilityObject.terminalIsTerminal.uniqueUpToIso isTerminalTensorUnit⟩⟩

/-- Modesty as a property of objects of `RT(B, A)`. -/
abbrev modest : ObjectProperty (RealizabilityObject.{u, max u v} p) := fun X => IsModestObject X

/-- **Lemma 4.9**, finite products: modest objects contain `1` and are closed under binary
products. -/
theorem modest_closedUnderFiniteProducts : ClosedUnderFiniteProducts (modest.{u, v} p) where
  unit := IsModestObject.tensorUnit p
  tensor hX hY := IsModestObject.prod hX hY

/-! ## The four corners -/

/-- **`Search_Σ,mod`**: the full subcategory of `EDcpoΣ` on the completions `D_r` of effective
bases with modest basis. -/
abbrev SearchMod := SearchOf (rosoliniDominance.{u, v} (p := p)) (modest.{u, v} p)

/-- **`A_Σ,sp`**: the full subcategory of `AΣ` on the Kleisli splittings `A_r` of effective
bases with modest basis. -/
abbrev SplitMod := SplitOf (rosoliniDominance.{u, v} (p := p)) (modest.{u, v} p)

/-- **Corollary 26.6**: tracked effective bases and tracked approximable
relations present the full category of their effective continuous dcpos, up to isomorphism.
The equivalence preserves and reflects equality of the represented maps. -/
def trackedSemanticEquiv : ApTrk.{u, v} p ≌ SearchMod.{u, v} p :=
  (trackedApproxEquiv.{u, v} p).trans (semanticEquiv _ (modest.{u, v} p))

/-- The computational counterpart of Corollary 26.6: tracked presentations present `A_Σ,sp`. -/
def trackedSplittingEquiv : ApTrk.{u, v} p ≌ SplitMod.{u, v} p :=
  (trackedApproxEquiv.{u, v} p).trans (splittingEquiv _ (modest.{u, v} p))

/-- **Theorem 29.1**: in `RT(B, A)`, the square of tracked presentations commutes up to its
canonical comparison isomorphism. Kleisli splitting of the internalization is `PtΣ` of the
completion. -/
def trackedSquare :
    trackedApprox.{u, v} p ⋙ splittingOf _ (modest.{u, v} p) ≅
      (trackedApprox.{u, v} p ⋙ semanticOf _ (modest.{u, v} p)) ⋙
        pointsOf _ (modest.{u, v} p) :=
  Functor.isoWhiskerLeft _ (squareComparison _ (modest.{u, v} p)) ≪≫
    (Functor.associator _ _ _).symm

/-- The components of the square are the comparisons `A_r ≅ PtΣ D_r` of Lemma 19.11. -/
theorem trackedSquare_hom_app (X : ApTrk.{u, v} p) :
    ((trackedSquare p).hom.app X).hom =
      (AbstractBasis.fixedAlgebraIso (rosoliniDominance.{u, v} (p := p))
        (interpretAp p X).isEffective).hom := by
  simp [trackedSquare, squareComparison, splittingComparison]
  rfl

/-! ## Finite products -/

instance : HasFiniteProducts (ApMod.{u, v} p) :=
  ApOf.hasFiniteProducts (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)

instance : HasFiniteProducts (ApTrk.{u, v} p) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (trackedApprox.{u, v} p)⟩

/-- **Theorem 29.1**, finite products: completion of tracked presentations into `EDcpoΣ`
preserves finite products. -/
instance preservesFiniteProducts_trackedSemantic :
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTEffectiveBasis.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        toEffective _) := by
  have := ApOf.preservesFiniteProducts_semantic (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)
  infer_instance

/-- **Theorem 29.1**, finite products: Kleisli splitting of tracked presentations into `AΣ`
preserves finite products. -/
instance preservesFiniteProducts_trackedSplitting :
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTEffectiveBasis.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        kleisliSplitting _) := by
  have := ApOf.preservesFiniteProducts_splitting (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)
  infer_instance

/-- Finite products in `Search_Σ,mod` are those of `EDcpoΣ`. -/
instance : PreservesFiniteProducts (ObjectProperty.ι fun D : EffectiveDcpo _
    (sigmaTruth.{u, v} p) =>
    ∃ P : RTEffectiveBasis.{u, v} p, IsModestObject P.pres.B.carrier ∧
      Nonempty ((toEffective _).obj P ≅ D)) :=
  ApOf.preservesFiniteProducts_searchι (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)

/-- Finite products in `A_Σ,sp` are those of `AΣ`. -/
instance : PreservesFiniteProducts (ObjectProperty.ι fun X : (Admitted.monad _
    (sigmaTruth.{u, v} p)).Algebra =>
    ∃ P : RTEffectiveBasis.{u, v} p, IsModestObject P.pres.B.carrier ∧
      Nonempty ((kleisliSplitting _).obj P ≅ X)) :=
  ApOf.preservesFiniteProducts_splitι (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)

/-! ## Corollary 29.2 and Proposition 29.3 -/

/-- Modesty is invariant under isomorphism. -/
theorem modest_of_iso {Y Z : RealizabilityObject.{u, max u v} p} (e : Y ≅ Z)
    (h : modest.{u, v} p Y) : modest.{u, v} p Z :=
  IsModestObject.of_iso h e

/-- **Corollary 29.2** in `RT(B, A)`: an algebraic computational domain whose canonical compact
part is overt, modest and semidecidably ordered is the Kleisli splitting of a tracked effective
basis. This applies Theorem 26.1 to `K(A)`. -/
theorem exists_tracked_canonical
    {X : (Admitted.submonad (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra}
    {t : X.A ⟶ (Admitted.submonad _ (sigmaTruth.{u, v} p)).obj X.A}
    (h : OmegaFunctor.IsAdjoint t X.a) (hX : Admitted.HasSemidecidableBasisIn (modest.{u, v} p) X) :
    ∃ Y : ApTrk.{u, v} p,
      Nonempty ((kleisliSplitting (rosoliniDominance.{u, v} (p := p))).obj (interpretAp p Y) ≅
        X) := by
  let Z : ApMod.{u, v} p := ⟨canonical (rosoliniDominance.{u, v} (p := p)) h hX,
    ((Admitted.hasSemidecidableBasisIn_iff (M := modest.{u, v} p) (modest_of_iso p) h).mp
      hX).2.2⟩
  let Y := (trackedApprox.{u, v} p).objPreimage Z
  exact ⟨Y, ⟨(kleisliSplitting _).mapIso ((ObjectProperty.ι _).mapIso
    ((trackedApprox.{u, v} p).objObjPreimageIso Z)) ≪≫ canonicalSplittingIso _ h hX⟩⟩

/-- **Proposition 29.3** in `RT(B, A)`: tracked approximable relations that are inverse after
interpretation give an isomorphism of tracked presentations. It induces inverse semantic maps
(`semanticIsoOfIso`), computational maps (`splittingIsoOfIso`) and semidecidable-observation maps
(`traceIsoOfIso`). -/
def trackedChangeIso {X Y : TrackedApprox.{u, v} p} (f : TrackedApproximableRel X Y)
    (g : TrackedApproximableRel Y X)
    (h₁ : f.interpret ≫ g.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ X)
    (h₂ : g.interpret ≫ f.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ Y) :
    interpretAp p X ≅ interpretAp p Y :=
  (inducedFunctor (interpretAp.{u, v} p)).mapIso ⟨f.interpret, g.interpret, h₁, h₂⟩

end EffectiveDomainTheory.Relative
