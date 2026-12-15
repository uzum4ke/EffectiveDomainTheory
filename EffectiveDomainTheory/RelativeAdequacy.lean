import EffectiveDomainTheory.RelativeApproximation
import EffectiveDomainTheory.SearchableRecognition

/-!
# The adequacy characterization in `RT(B, A)` (Corollary 5.18, Theorem 5.22)

The general square (`SearchablePresentation.squareComparison`), applied to the Rosolini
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
  searchable presentations with modest basis. `SplitMod p` is `A_Σ,sp`: the full subcategory of
  `AΣ` on their Kleisli splittings `A_r`.
* **Corollary 5.18** (`trackedSemanticEquiv`): tracked presentations and tracked rounded
  relations present `Search_Σ,mod`, up to isomorphism. An equivalence preserves and reflects
  equality of the represented maps and preserves composition.
* **Theorem 5.22** (`trackedSquare`): Kleisli splitting of the internalization is the composite
  through `D_(-)` and `PtΣ`, up to the canonical comparison `A_r ≅ PtΣ D_r`. The four edges are
  equivalences (`trackedApproxEquiv`, `semanticEquiv`, `splittingEquiv`, `pointsEquiv`).
* *Finite products.* Modest objects contain `1` (`IsModestObject.tensorUnit`, the singleton
  assembly) and are closed under binary products (Lemma 5.6). So `Ap_Σ,mod` and `Ap_trk` have
  finite products. All four edges preserve them, and so do completion into `EDcpoΣ`, Kleisli
  splitting into `AΣ`, and the inclusions of `Search_Σ,mod` and `A_Σ,sp`. On objects they
  are the product presentations of Appendix C.4.
* **Corollary 5.23** (`exists_tracked_canonical`): an algebraic computational domain with an
  overt, modest, positively ordered algebraic basis is the Kleisli splitting of a tracked
  presentation. Theorem 5.14 (the finite-hit and search comparisons) is applied to the
  canonical compact part `K(A)`.
* **Proposition 5.24** (`trackedChangeIso`): inverse tracked rounded relations, inverse after
  interpretation, induce inverse semantic, computational and positive-observation maps. The
  hypotheses are equations of interpreted matrices, so the conclusion does not depend on the
  tracker representatives (`TrackedRoundedRel.interpret_eq_iff`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality
open SearchablePresentation

variable {A : Type u} (p : RelativePCA A)

/-! ## Modest bases are closed under finite products -/

/-- The terminal object of `RT(B, A)` is modest: it is the singleton assembly. -/
theorem IsModestObject.tensorUnit :
    IsModestObject (𝟙_ (RealizabilityObject.{u, max u v} p)) :=
  ⟨Assembly.unit p, ⟨fun _ _ _ _ _ => @Subsingleton.elim PUnit _ _ _⟩,
    ⟨RealizabilityObject.terminalIsTerminal.uniqueUpToIso isTerminalTensorUnit⟩⟩

/-- Modesty as a property of objects of `RT(B, A)`. -/
abbrev modest : ObjectProperty (RealizabilityObject.{u, max u v} p) := fun X => IsModestObject X

/-- **Lemma 5.6**, finite products: modest objects contain `1` and are closed under binary
products. -/
theorem modest_closedUnderFiniteProducts : ClosedUnderFiniteProducts (modest.{u, v} p) where
  unit := IsModestObject.tensorUnit p
  tensor hX hY := IsModestObject.prod hX hY

/-! ## The four corners -/

/-- **`Search_Σ,mod`**: the full subcategory of `EDcpoΣ` on the completions `D_r` of searchable
presentations with modest basis. -/
abbrev SearchMod := SearchOf (rosoliniDominance.{u, v} (p := p)) (modest.{u, v} p)

/-- **`A_Σ,sp`**: the full subcategory of `AΣ` on the Kleisli splittings `A_r` of searchable
presentations with modest basis. -/
abbrev SplitMod := SplitOf (rosoliniDominance.{u, v} (p := p)) (modest.{u, v} p)

/-- **Corollary 5.18**: tracked searchable approximation presentations and tracked rounded
relations present the full category of their effective continuous dcpos, up to isomorphism.
The equivalence preserves and reflects equality of the represented maps. -/
def trackedSemanticEquiv : ApTrk.{u, v} p ≌ SearchMod.{u, v} p :=
  (trackedApproxEquiv.{u, v} p).trans (semanticEquiv _ (modest.{u, v} p))

/-- The computational counterpart of Corollary 5.18: tracked presentations present `A_Σ,sp`. -/
def trackedSplittingEquiv : ApTrk.{u, v} p ≌ SplitMod.{u, v} p :=
  (trackedApproxEquiv.{u, v} p).trans (splittingEquiv _ (modest.{u, v} p))

/-- **Theorem 5.22**: in `RT(B, A)`, the square of tracked presentations commutes up to its
canonical comparison isomorphism. Kleisli splitting of the internalization is `PtΣ` of the
completion. -/
def trackedSquare :
    trackedApprox.{u, v} p ⋙ splittingOf _ (modest.{u, v} p) ≅
      (trackedApprox.{u, v} p ⋙ semanticOf _ (modest.{u, v} p)) ⋙
        pointsOf _ (modest.{u, v} p) :=
  Functor.isoWhiskerLeft _ (squareComparison _ (modest.{u, v} p)) ≪≫
    (Functor.associator _ _ _).symm

/-- The components of the square are the comparisons `A_r ≅ PtΣ D_r` of Lemma 4.42. -/
theorem trackedSquare_hom_app (X : ApTrk.{u, v} p) :
    ((trackedSquare p).hom.app X).hom =
      (ApproximationPresentation.fixedAlgebraIso (rosoliniDominance.{u, v} (p := p))
        (interpretAp p X).searchable).hom := by
  simp [trackedSquare, squareComparison, splittingComparison]
  rfl

/-! ## Finite products -/

instance : HasFiniteProducts (ApMod.{u, v} p) :=
  ApOf.hasFiniteProducts (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)

instance : HasFiniteProducts (ApTrk.{u, v} p) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (trackedApprox.{u, v} p)⟩

/-- **Theorem 5.22**, finite products: completion of tracked presentations into `EDcpoΣ`
preserves finite products. -/
instance preservesFiniteProducts_trackedSemantic :
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTSearchable.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        toEffective _) := by
  have := ApOf.preservesFiniteProducts_semantic (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)
  infer_instance

/-- **Theorem 5.22**, finite products: Kleisli splitting of tracked presentations into `AΣ`
preserves finite products. -/
instance preservesFiniteProducts_trackedSplitting :
    PreservesFiniteProducts (trackedApprox.{u, v} p ⋙
      ObjectProperty.ι (fun P : RTSearchable.{u, v} p => IsModestObject P.pres.B.carrier) ⋙
        kleisliSplitting _) := by
  have := ApOf.preservesFiniteProducts_splitting (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)
  infer_instance

/-- Finite products in `Search_Σ,mod` are those of `EDcpoΣ`. -/
instance : PreservesFiniteProducts (ObjectProperty.ι fun D : EffectiveDcpo _
    (sigmaTruth.{u, v} p) =>
    ∃ P : RTSearchable.{u, v} p, IsModestObject P.pres.B.carrier ∧
      Nonempty ((toEffective _).obj P ≅ D)) :=
  ApOf.preservesFiniteProducts_searchι (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)

/-- Finite products in `A_Σ,sp` are those of `AΣ`. -/
instance : PreservesFiniteProducts (ObjectProperty.ι fun X : (Admitted.monad _
    (sigmaTruth.{u, v} p)).Algebra =>
    ∃ P : RTSearchable.{u, v} p, IsModestObject P.pres.B.carrier ∧
      Nonempty ((kleisliSplitting _).obj P ≅ X)) :=
  ApOf.preservesFiniteProducts_splitι (rosoliniDominance.{u, v} (p := p))
    (modest_closedUnderFiniteProducts.{u, v} p)

/-! ## Corollary 5.23 and Proposition 5.24 -/

/-- Modesty is invariant under isomorphism. -/
theorem modest_of_iso {Y Z : RealizabilityObject.{u, max u v} p} (e : Y ≅ Z)
    (h : modest.{u, v} p Y) : modest.{u, v} p Z :=
  IsModestObject.of_iso h e

/-- **Corollary 5.23** in `RT(B, A)`: an algebraic computational domain whose canonical compact
part is overt, modest and positively ordered is the Kleisli splitting of a tracked searchable
presentation. This applies Theorem 5.14 to `K(A)`. -/
theorem exists_tracked_canonical
    {X : (Admitted.doctrine (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra}
    {t : X.A ⟶ (Admitted.doctrine _ (sigmaTruth.{u, v} p)).obj X.A}
    (h : OmegaFunctor.IsAdjoint t X.a) (hX : Admitted.HasPositiveBasisIn (modest.{u, v} p) X) :
    ∃ Y : ApTrk.{u, v} p,
      Nonempty ((kleisliSplitting (rosoliniDominance.{u, v} (p := p))).obj (interpretAp p Y) ≅
        X) := by
  let Z : ApMod.{u, v} p := ⟨canonical (rosoliniDominance.{u, v} (p := p)) h hX,
    ((Admitted.hasPositiveBasisIn_iff (M := modest.{u, v} p) (modest_of_iso p) h).mp
      hX).2.2⟩
  let Y := (trackedApprox.{u, v} p).objPreimage Z
  exact ⟨Y, ⟨(kleisliSplitting _).mapIso ((ObjectProperty.ι _).mapIso
    ((trackedApprox.{u, v} p).objObjPreimageIso Z)) ≪≫ canonicalSplittingIso _ h hX⟩⟩

/-- **Proposition 5.24** in `RT(B, A)`: tracked rounded relations that are inverse after
interpretation give an isomorphism of tracked presentations. It induces inverse semantic maps
(`semanticIsoOfIso`), computational maps (`splittingIsoOfIso`) and positive-observation maps
(`traceIsoOfIso`). -/
def trackedChangeIso {X Y : TrackedApprox.{u, v} p} (f : TrackedRoundedRel X Y)
    (g : TrackedRoundedRel Y X)
    (h₁ : f.interpret ≫ g.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ X)
    (h₂ : g.interpret ≫ f.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ Y) :
    interpretAp p X ≅ interpretAp p Y :=
  (inducedFunctor (interpretAp.{u, v} p)).mapIso ⟨f.interpret, g.interpret, h₁, h₂⟩

end EffectiveDomainTheory.Relative
