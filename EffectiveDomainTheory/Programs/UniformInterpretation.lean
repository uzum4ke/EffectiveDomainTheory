import EffectiveDomainTheory.Programs.UniformTermMonad
import EffectiveDomainTheory.Programs.FinitePositions
import EffectiveDomainTheory.Programs.DisplayedInterpretation

/-!
# Interpretation and refinement, uniformly in the operation name (40.4–40.7)

"The name of an operation supplies its sorting data and the selected implementation. Universal
application therefore evaluates the supplied implementation uniformly in the operation name. When
comparing implementations, a common refinement carries both sets of data over the same operation
symbol."

The signature is a named signature with tracked sorting data and any number of constructors. A
primitive is one partial operation on the object of all nodes, that is of pairs of a constructor and
a tuple of arguments of its sorts. `DisplayedInterpretation` proves the statements 40.4 to 40.7 from
such data in a regular category. This module gives the data in `RT(B, A)`.

* `familyTerms hG Λ`: the term monad with an arbitrary family `Λ` of literals.
* `modelOfNodes`: a partial model on names from one partial map on the names of nodes.
* `exists_sortedLift`: first-hit lifts of partial maps of families along covers;
  `exists_sortedPairing`: the pair of two partial maps with the same denotation.
* `exists_implementation`: every partial model has an exact implementation on the names of a cover.
* `exists_uniformRefinement`: **paired primitive implementations lift to the common refinements**,
  which are partitioned covers of `C ×_X C'` and of the pairs of names of the literals.
* `interp_uniform`, `eval_bind_uniform`, `interp_square_uniform`, `invariance_uniform`: the
  equations (40.2)–(40.5) for the terms of `RT(B, A)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v₁ u₁ w u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Partiality Partial
open PartialMapClassifier (liftingFunctor)
open TermSignature

/-! ## Pairs of partial maps of families -/

section Pairs

variable {C : Type u₁} [Category.{v₁} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable {B : C} {X Y Y' N P Q : Over B}

/-- The fibre product of two maps of families. -/
def fibre (q : Y ⟶ X) (q' : Y' ⟶ X) : Over B := Over.mk (pullback.fst q.left q'.left ≫ Y.hom)

/-- The first projection of the fibre product. -/
def fibreFst (q : Y ⟶ X) (q' : Y' ⟶ X) : fibre q q' ⟶ Y := Over.homMk (pullback.fst _ _)

/-- The second projection of the fibre product. -/
def fibreSnd (q : Y ⟶ X) (q' : Y' ⟶ X) : fibre q q' ⟶ Y' := Over.homMk (pullback.snd _ _) (by
  change _ = pullback.fst q.left q'.left ≫ Y.hom
  rw [← Over.w q, ← Over.w q', ← Category.assoc, ← Category.assoc, pullback.condition])

omit [CartesianMonoidalCategory C] in
theorem fibre_condition (q : Y ⟶ X) (q' : Y' ⟶ X) :
    fibreFst q q' ≫ q = fibreSnd q q' ≫ q' := Over.OverMorphism.ext pullback.condition

/-- A partial map with the denotation of a map of families is a map of families. -/
theorem exists_partialHom (ξ : N.left ⟶ (L P.left).obj) (r : P ⟶ Q) (U : N ⟶ partialFamily D L Q)
    (h : ξ ≫ (liftingFunctor D L).map r.left = partialVal D L U.left) :
    ∃ u : N ⟶ partialFamily D L P, partialVal D L u.left = ξ ∧ u ≫ partialMap D L r = U := by
  have hs : HasPartialSort L (X := P) N.hom ξ := fun {S} e y hy => by
    have k : e ≫ partialVal D L U.left = (y ≫ r.left) ≫ (L Q.left).defined := by
      rw [← h, ← Category.assoc, hy, Category.assoc, defined_map, Category.assoc]
    have k' := partialVal_sort U.left e _ k
    rwa [Category.assoc, Over.w, Over.w] at k'
  let u : N ⟶ partialFamily D L P :=
    Over.homMk (partialMk D L N.hom ξ hs) (partialMk_sort (D := D) (L := L) N.hom ξ hs)
  have hu : partialVal D L u.left = ξ := partialVal_mk N.hom ξ hs
  refine ⟨u, hu, Over.OverMorphism.ext (partial_ext (by rw [Over.w, Over.w]) ?_)⟩
  rw [Over.comp_left, partialVal_map, ← h, hu]

/-- **Pairing**: two partial maps of families with the same denotation are the projections of one
partial map into the fibre product. -/
theorem exists_sortedPairing (q : Y ⟶ X) (q' : Y' ⟶ X) (u : N ⟶ partialFamily D L Y)
    (u' : N ⟶ partialFamily D L Y') (h : u ≫ partialMap D L q = u' ≫ partialMap D L q') :
    ∃ U : N ⟶ partialFamily D L (fibre q q'),
      U ≫ partialMap D L (fibreFst q q') = u ∧ U ≫ partialMap D L (fibreSnd q q') = u' := by
  have k := congrArg (fun z => partialVal D L (Over.Hom.left z)) h
  simp only [Over.comp_left, partialVal_map] at k
  obtain ⟨U₀, h₁, h₂⟩ := exists_pairing D q.left q'.left _ _ k
  obtain ⟨U, e, h₁'⟩ := exists_partialHom D L U₀ (fibreFst q q') u h₁
  refine ⟨U, h₁', Over.OverMorphism.ext (partial_ext (by rw [Over.w, Over.w]) ?_)⟩
  rw [Over.comp_left, partialVal_map, e]
  exact h₂

end Pairs

namespace Relative

open EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs PartialModel

variable {A : Type u} {p : RelativePCA A}

/-! ## First-hit lifts -/

section Lifts

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **First-hit lifts of partial maps of families** along a cover. -/
theorem exists_sortedLift {B : RealizabilityObject.{u, max u v} p} {N P Q : Over B}
    (hN : RegularProjective N.left) (r : P ⟶ Q) [IsRegularEpi r.left]
    (U : N ⟶ partialFamily rosoliniDominance L Q) :
    ∃ u : N ⟶ partialFamily rosoliniDominance L P, u ≫ partialMap rosoliniDominance L r = U := by
  obtain ⟨u₀, h⟩ := exists_adequate L hN (𝟙 _) r.left (partialVal rosoliniDominance L U.left)
  obtain ⟨u, _, hu⟩ := exists_partialHom rosoliniDominance L u₀ r U
    (Eq.trans h (Category.id_comp _))
  exact ⟨u, hu⟩

end Lifts

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R}
variable [Named p I] [Named p R] [Named p G.Srt] (hG : TrackedSignature p G)

/-! ## Arbitrary families of literals -/

section Literals

/-- The signature without its literals. -/
@[reducible] def withoutLiterals {R : Type w} (G : TreeSignature I R) : TreeSignature Empty R where
  Srt := G.Srt
  dom := G.dom
  cod := G.cod
  litSort := Empty.elim

/-- The empty type has names. -/
instance namedEmpty : Named p Empty := ⟨Empty.elim⟩

/-- The empty type has names. -/
instance namedPEmpty : Named p PEmpty.{w + 1} := ⟨PEmpty.elim⟩

theorem tracked_withoutLiterals {R : Type w} {G : TreeSignature I R} [Named p R] [Named p G.Srt]
    (hG : TrackedSignature p G) :
    TrackedSignature p (withoutLiterals G) :=
  ⟨hG.dom, hG.cod, ⟨p.k, p.k_mem, fun x => x.elim⟩⟩

omit [Named p I] [Named p R] in
/-- A family without elements is initial. -/
theorem nonempty_isInitial {W : Type (max u v)} [Named p W] [IsEmpty W] {srt : W → G.Srt}
    (hs : Tracked p srt) : Nonempty (IsInitial (displayed.{u, v} srt hs)) := by
  have uniq : ∀ {Z : RealizabilityObject.{u, max u v} p} (f g : Names.{u, v} p W ⟶ Z), f = g := by
    intro Z f g
    obtain ⟨V, _, c, _⟩ := exists_names.{u, v} Z
    obtain ⟨f', hf⟩ := names_projective c f
    obtain ⟨g', hg⟩ := names_projective c g
    obtain ⟨f', tf, rfl⟩ := exists_mapNames.{u, v} f'
    obtain ⟨g', tg, rfl⟩ := exists_mapNames.{u, v} g'
    rw [← hf, ← hg, mapNames_congr tf tg isEmptyElim]
  have ex : ∀ Z : RealizabilityObject.{u, max u v} p, Nonempty (Names.{u, v} p W ⟶ Z) := by
    intro Z
    obtain ⟨V, _, c, _⟩ := exists_names.{u, v} Z
    exact ⟨mapNames.{u, v} (fun w : W => (isEmptyElim w : V)) ⟨p.k, p.k_mem, isEmptyElim⟩ ≫ c⟩
  exact ⟨IsInitial.ofUniqueHom (fun Z => Over.homMk (ex Z.left).some (uniq _ _))
    fun Z m => Over.OverMorphism.ext (uniq _ _)⟩

/-- **The term monad on the families of `RT(B, A)`**, for a named signature and an arbitrary family
`Λ` of literals. Its monad is `(familyTerms hG Λ).monad`. For the literals of a signature it is the
monad of `namedTerms`, by `Terms.uniqueIso`. -/
def familyTerms (Λ : Over (sortObject.{u, v} p G)) : Terms (namedSignature.{u, v} hG) Λ :=
  Terms.withLiterals Λ
    (namedTerms (tracked_withoutLiterals hG) (fun _ => PEmpty.{max u v + 1}))
    (nonempty_isInitial _).some

end Literals

/-! ## Models on names -/

section Nodes

variable {L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y}
variable {D : IsDominance truthRepresentation (sigmaTruth.{u, v} p)}
variable {W : Type (max u v)} [Named p W] {srt : W → G.Srt} {hs : Tracked p srt}
variable {Λ X Y Y' : Over (sortObject.{u, v} p G)}

variable (srt) in
/-- The family of all nodes: a constructor and a tuple of arguments of its sorts, over the sort of
the constructor. -/
abbrev nodeFamily : Over (sortObject.{u, v} p G) :=
  Over.mk (nodeOp.{u, v} hG srt ≫ (namedSignature.{u, v} hG).cod)

/-- **A partial model on names from one partial map on the nodes**: the name of the constructor is
part of the input. -/
def modelOfNodes (lit : Λ ⟶ partialFamily D L (displayed.{u, v} srt hs))
    (n : nodeFamily.{u, v} hG srt ⟶ partialFamily D L (displayed.{u, v} srt hs)) :
    PartialModel D L (namedSignature.{u, v} hG) Λ (displayed.{u, v} srt hs) where
  lit := lit
  op r a h := toNode hG hs r a h ≫ n.left
  op_sort r a h := by
    rw [Category.assoc, Over.w]
    change toNode hG hs r a h ≫ nodeOp.{u, v} hG srt ≫ _ = _
    rw [← Category.assoc, ← toNode_op]
  op_comp e r r' hr a h h' := by rw [← Category.assoc, comp_toNode hG hs r a h e r' hr h']

/-- The value of a model at the universal node, along `q : C → X`. -/
def nodeValue (𝒳 : PartialModel D L (namedSignature.{u, v} hG) Λ X)
    (q : displayed.{u, v} srt hs ⟶ X) : nodeFamily.{u, v} hG srt ⟶ partialFamily D L X :=
  Over.homMk (𝒳.op (nodeOp.{u, v} hG srt) (nodeArg.{u, v} hG srt ≫ q.left)
    (sort_comp q (nodeArg_sort hG hs))) (𝒳.op_sort _ _ _)

theorem nodeValue_comp {𝒞 : PartialModel D L (namedSignature.{u, v} hG) Λ Y}
    {𝒳 : PartialModel D L (namedSignature.{u, v} hG) Λ X} {q : Y ⟶ X} (hq : Implements 𝒞 𝒳 q)
    (r : displayed.{u, v} srt hs ⟶ Y) :
    nodeValue hG 𝒞 r ≫ partialMap D L q = nodeValue hG 𝒳 (r ≫ q) :=
  Over.OverMorphism.ext ((hq.op _ _ _).trans (𝒳.op_congr (Category.assoc ..) _ _))

/-- The model of a partial map on the nodes implements `𝒳` when it does at the universal node. -/
theorem implements_modelOfNodes {𝒳 : PartialModel D L (namedSignature.{u, v} hG) Λ X}
    {q : displayed.{u, v} srt hs ⟶ X} {lit : Λ ⟶ partialFamily D L (displayed.{u, v} srt hs)}
    {n : nodeFamily.{u, v} hG srt ⟶ partialFamily D L (displayed.{u, v} srt hs)}
    (hl : lit ≫ partialMap D L q = 𝒳.lit) (hn : n ≫ partialMap D L q = nodeValue hG 𝒳 q) :
    Implements (modelOfNodes hG lit n) 𝒳 q where
  lit := hl
  op r a h := by
    have k := congrArg Over.Hom.left hn
    rw [Over.comp_left] at k
    change (toNode hG hs r a h ≫ n.left) ≫ (partialMap D L q).left = _
    rw [Category.assoc, k]
    refine (𝒳.op_comp _ _ r (toNode_op hG hs r a h) _ _ (by
      rw [Category.assoc, sort_comp q (nodeArg_sort hG hs), childMap_sort])).trans ?_
    exact 𝒳.op_congr (by rw [← Category.assoc, childMap_toNode]) _ _

end Nodes

/-! ## Implementations and refinements -/

section Implementations

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
variable {W : Type (max u v)} [Named p W] {srt : W → G.Srt} {hs : Tracked p srt}
variable {Λ ΛC ΛC' ΛX X Y Y' : Over (sortObject.{u, v} p G)}

/-- **Every partial model has an exact implementation on the names of a cover.** One first-hit
search on the names of all nodes serves every constructor. -/
theorem exists_implementation (𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ X)
    (q : displayed.{u, v} srt hs ⟶ X) [IsRegularEpi q.left] (hΛ : RegularProjective Λ.left) :
    ∃ 𝒞 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ (displayed.{u, v} srt hs),
      Implements 𝒞 𝒳 q := by
  obtain ⟨n, hn⟩ := exists_sortedLift L (N := nodeFamily.{u, v} hG srt) names_projective q
    (nodeValue hG 𝒳 q)
  obtain ⟨lit, hl⟩ := exists_sortedLift L hΛ q 𝒳.lit
  exact ⟨modelOfNodes hG lit n, implements_modelOfNodes hG hl hn⟩

/-- **Paired primitive implementations lift to a common refinement**, with shared literal names. The
partial domains are found by first-hit search, once for all constructors. -/
theorem exists_refinedModel {𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ X}
    {𝒞 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ Y}
    {𝒞' : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ Y'} {q : Y ⟶ X}
    {q' : Y' ⟶ X}
    (hq : Implements 𝒞 𝒳 q) (hq' : Implements 𝒞' 𝒳 q') (r : displayed.{u, v} srt hs ⟶ fibre q q')
    [IsRegularEpi r.left] (hΛ : RegularProjective Λ.left) :
    ∃ 𝔐 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ (displayed.{u, v} srt hs),
      Implements 𝔐 𝒞 (r ≫ fibreFst q q') ∧ Implements 𝔐 𝒞' (r ≫ fibreSnd q q') ∧
        Implements 𝔐 𝒳 ((r ≫ fibreFst q q') ≫ q) := by
  obtain ⟨U, h₁, h₂⟩ := exists_sortedPairing rosoliniDominance L q q'
    (nodeValue hG 𝒞 (r ≫ fibreFst q q')) (nodeValue hG 𝒞' (r ≫ fibreSnd q q')) (by
      rw [nodeValue_comp hG hq, nodeValue_comp hG hq', Category.assoc, Category.assoc,
        fibre_condition])
  obtain ⟨V, k₁, k₂⟩ := exists_sortedPairing rosoliniDominance L q q' 𝒞.lit 𝒞'.lit
    (hq.lit.trans hq'.lit.symm)
  obtain ⟨n, hn⟩ := exists_sortedLift L (N := nodeFamily.{u, v} hG srt) names_projective r U
  obtain ⟨lit, hl⟩ := exists_sortedLift L hΛ r V
  have i₁ : Implements (modelOfNodes hG lit n) 𝒞 (r ≫ fibreFst q q') :=
    implements_modelOfNodes hG (by rw [partialMap_comp, ← Category.assoc, hl, k₁])
      (by rw [partialMap_comp, ← Category.assoc, hn, h₁])
  have i₂ : Implements (modelOfNodes hG lit n) 𝒞' (r ≫ fibreSnd q q') :=
    implements_modelOfNodes hG (by rw [partialMap_comp, ← Category.assoc, hl, k₂])
      (by rw [partialMap_comp, ← Category.assoc, hn, h₂])
  exact ⟨_, i₁, i₂, i₁.comp hq⟩

/-- **Theorem 40.7, the refinement**, uniformly in the operation name. Two implementations over
covers `q : C ↠ X`, `q' : C' ↠ X` name the literals by `l : Λ_C ↠ Λ_X` and `l' : Λ_{C'} ↠ Λ_X`.
There are partitioned covers `P ↠ C ×_X C'` and `M ↠ Λ_C ×_{Λ_X} Λ_{C'}`, displayed over the names
of the sorts, and an implementation on `P` with the common labels `M` whose two projections are the
given ones. -/
theorem exists_uniformRefinement
    {𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) ΛX X}
    {𝒞 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) ΛC Y}
    {𝒞' : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) ΛC' Y'}
    {q : Y ⟶ X} {q' : Y' ⟶ X} {l : ΛC ⟶ ΛX} {l' : ΛC' ⟶ ΛX}
    (hq : Implements 𝒞 (𝒳.relabel l) q) (hq' : Implements 𝒞' (𝒳.relabel l') q') :
    ∃ (V M : G.Srt → Type (max u v)) (_ : ∀ s, Named p (V s)) (_ : ∀ s, Named p (M s))
      (hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt))
      (hM : Tracked p (SortedPoint.sort : SortedPoint M → G.Srt))
      (r : displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV ⟶ fibre q q')
      (t : displayed.{u, v} (SortedPoint.sort : SortedPoint M → G.Srt) hM ⟶ fibre l l')
      (𝔐 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG)
        (displayed.{u, v} (SortedPoint.sort : SortedPoint M → G.Srt) hM)
        (displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV)),
      IsRegularEpi r.left ∧ IsRegularEpi t.left ∧
        Implements 𝔐 (𝒞.relabel (t ≫ fibreFst l l')) (r ≫ fibreFst q q') ∧
        Implements 𝔐 (𝒞'.relabel (t ≫ fibreSnd l l')) (r ≫ fibreSnd q q') ∧
        Implements 𝔐 (𝒳.relabel ((t ≫ fibreFst l l') ≫ l)) ((r ≫ fibreFst q q') ≫ q) := by
  obtain ⟨V, iV, hV, r, hr⟩ := exists_displayedCover (fibre q q')
  obtain ⟨M, iM, hM, t, ht⟩ := exists_displayedCover (fibre l l')
  obtain ⟨𝔐, h₁, h₂, h₃⟩ := exists_refinedModel hG L
    (Refinement.implements_labels hq (t ≫ fibreFst l l') rfl)
    (Refinement.implements_labels hq' (t ≫ fibreSnd l l') (n := (t ≫ fibreFst l l') ≫ l) (by
      rw [Category.assoc, Category.assoc, fibre_condition])) r names_projective
  exact ⟨V, M, iV, iM, hV, hM, r, t, 𝔐, hr, ht, h₁, h₂, h₃⟩

end Implementations

/-! ## The theorems -/

section Theorems

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
variable {Λ ΛC ΛC' ΛX X Y Y' U V Z : Over (sortObject.{u, v} p G)}

variable {L}

/-- **(40.2)**, uniformly in the operation name: `α_X ∘ η^Syn = id`, `α_X ∘ μ^Syn = α_X ∘
Syn(α_X)`. -/
theorem interp_uniform (𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ X) :
    (familyTerms hG Λ).var _ ≫ 𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) = 𝟙 _ ∧
      (familyTerms hG Λ).join _ ≫ 𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) =
        (familyTerms hG Λ).map (𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ)) ≫
          𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) :=
  ⟨𝒳.var_interp _ _, 𝒳.join_interp _ _⟩

/-- **(40.3)**, uniformly in the operation name, as an equality of partial results: `eval_v ∘ σ^#`
and `eval_{eval_v ∘ σ}` have the same extent and the same value on it. -/
theorem eval_bind_uniform (𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ X)
    (s : U ⟶ (familyTerms hG Λ).obj V) (v : V ⟶ partialFamily rosoliniDominance L X) :
    (familyTerms hG Λ).bind s ≫ 𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) v =
        𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ)
          (s ≫ 𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) v) ∧
      domainOf L (partialVal rosoliniDominance L ((familyTerms hG Λ).bind s ≫
          𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) v).left) =
        domainOf L (partialVal rosoliniDominance L (𝒳.eval (relativelyCompact_positions hG)
          (familyTerms hG Λ) (s ≫ 𝒳.eval (relativelyCompact_positions hG)
            (familyTerms hG Λ) v)).left) := by
  have h := 𝒳.eval_bind (relativelyCompact_positions hG) (familyTerms hG Λ) s v
  exact ⟨h, by rw [h]⟩

/-- **(40.4)** and its consequences, uniformly in the operation name: for an exact implementation
`𝒞` of `𝒳` along `q`, `L q ∘ α_C = α_X ∘ Syn(L q)`; every term has the same domain in both, and the
values agree there. -/
theorem interp_square_uniform {𝒞 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ Y}
    {𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) Λ X} {q : Y ⟶ X}
    (hq : Implements 𝒞 𝒳 q) :
    𝒞.interp (relativelyCompact_positions hG) (familyTerms hG Λ) ≫
          partialMap rosoliniDominance L q =
        (familyTerms hG Λ).map (partialMap rosoliniDominance L q) ≫
          𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) ∧
      ∀ {V : Over (sortObject.{u, v} p G)} (w : V ⟶ partialFamily rosoliniDominance L Y),
        domainOf L (partialVal rosoliniDominance L (𝒞.eval (relativelyCompact_positions hG)
            (familyTerms hG Λ) w).left) =
          domainOf L (partialVal rosoliniDominance L (𝒳.eval (relativelyCompact_positions hG)
            (familyTerms hG Λ) (w ≫ partialMap rosoliniDominance L q)).left) ∧
        ∀ {T : RealizabilityObject.{u, max u v} p} (n : T ⟶ ((familyTerms hG Λ).obj V).left)
          (x : T ⟶ X.left),
          n ≫ partialVal rosoliniDominance L (𝒳.eval (relativelyCompact_positions hG)
              (familyTerms hG Λ) (w ≫ partialMap rosoliniDominance L q)).left =
                x ≫ (L X.left).defined ↔
            ∃ c : T ⟶ Y.left, n ≫ partialVal rosoliniDominance L
              (𝒞.eval (relativelyCompact_positions hG) (familyTerms hG Λ) w).left =
                c ≫ (L Y.left).defined ∧ c ≫ q.left = x :=
  ⟨hq.interp_square _ _, fun w => ⟨hq.domainOf_eval _ _ w, fun n x => hq.eval_value _ _ w n x⟩⟩

/-- **Theorem 40.7**, uniformly in the operation name. Two exact implementations over projective
presentations `q : C ↠ X`, `q' : C' ↠ X`, with their own names of the interpreted literals, have a
partitioned projective common refinement `P ↠ C ×_X C'` with common labels `M`. The paired
implementations lift to `P`. For every partial-value environment `v : V → L P` the evaluations of
the terms with the common labels agree, through the projections `R_V`, `R^X_V`, `R'_V`:
`L q eval^C_{L p v} R_V = eval^X_{L q̄ v} R^X_V = L q' eval^{C'}_{L p' v} R'_V` (40.5), domains
included. -/
theorem invariance_uniform
    {𝒳 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) ΛX X}
    {𝒞 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) ΛC Y}
    {𝒞' : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) ΛC' Y'}
    {q : Y ⟶ X} {q' : Y' ⟶ X} [IsRegularEpi q.left] [IsRegularEpi q'.left]
    {l : ΛC ⟶ ΛX} {l' : ΛC' ⟶ ΛX} [IsRegularEpi l.left] [IsRegularEpi l'.left]
    (hq : Implements 𝒞 (𝒳.relabel l) q) (hq' : Implements 𝒞' (𝒳.relabel l') q') :
    ∃ (𝔓 : Refinement q q') (M : Over (sortObject.{u, v} p G)) (m : M ⟶ ΛC) (m' : M ⟶ ΛC')
      (𝔐 : PartialModel rosoliniDominance L (namedSignature.{u, v} hG) M 𝔓.P),
      m ≫ l = m' ≫ l' ∧ (RegularProjective 𝔓.P.left ∧ RegularProjective M.left) ∧
      (IsRegularEpi 𝔓.p.left ∧ IsRegularEpi 𝔓.p'.left ∧ IsRegularEpi 𝔓.qbar.left) ∧
      (IsRegularEpi m.left ∧ IsRegularEpi m'.left ∧ IsRegularEpi (m ≫ l).left) ∧
      (Implements 𝔐 (𝒞.relabel m) 𝔓.p ∧ Implements 𝔐 (𝒞'.relabel m') 𝔓.p' ∧
        Implements 𝔐 (𝒳.relabel (m ≫ l)) 𝔓.qbar) ∧
      ∀ {V : Over (sortObject.{u, v} p G)} (v : V ⟶ partialFamily rosoliniDominance L 𝔓.P),
        ((familyTerms hG M).relabel (familyTerms hG ΛC) m V ≫
              𝒞.eval (relativelyCompact_positions hG) (familyTerms hG ΛC)
                (v ≫ partialMap rosoliniDominance L 𝔓.p) ≫ partialMap rosoliniDominance L q =
            (familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
              𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                (v ≫ partialMap rosoliniDominance L 𝔓.qbar) ∧
          (familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
              𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                (v ≫ partialMap rosoliniDominance L 𝔓.qbar) =
            (familyTerms hG M).relabel (familyTerms hG ΛC') m' V ≫
              𝒞'.eval (relativelyCompact_positions hG) (familyTerms hG ΛC')
                (v ≫ partialMap rosoliniDominance L 𝔓.p') ≫ partialMap rosoliniDominance L q') ∧
        (domainOf L (partialVal rosoliniDominance L
              ((familyTerms hG M).relabel (familyTerms hG ΛC) m V ≫
                𝒞.eval (relativelyCompact_positions hG) (familyTerms hG ΛC)
                  (v ≫ partialMap rosoliniDominance L 𝔓.p)).left) =
            domainOf L (partialVal rosoliniDominance L
              ((familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
                𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                  (v ≫ partialMap rosoliniDominance L 𝔓.qbar)).left) ∧
          domainOf L (partialVal rosoliniDominance L
              ((familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
                𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                  (v ≫ partialMap rosoliniDominance L 𝔓.qbar)).left) =
            domainOf L (partialVal rosoliniDominance L
              ((familyTerms hG M).relabel (familyTerms hG ΛC') m' V ≫
                𝒞'.eval (relativelyCompact_positions hG) (familyTerms hG ΛC')
                  (v ≫ partialMap rosoliniDominance L 𝔓.p')).left)) := by
  obtain ⟨V, M, _, _, hV, hM, r, t, 𝔐, _, _, h₁, h₂, h₃⟩ := exists_uniformRefinement hG L hq hq'
  have cov : ∀ {Y₁ Y₂ X₁ : Over (sortObject.{u, v} p G)} (a : Y₁ ⟶ X₁) (b : Y₂ ⟶ X₁)
      [IsRegularEpi a.left] [IsRegularEpi b.left] {P : Over (sortObject.{u, v} p G)}
      (s : P ⟶ fibre a b) [IsRegularEpi s.left], IsRegularEpi (s ≫ fibreFst a b).left ∧
        IsRegularEpi (s ≫ fibreSnd a b).left ∧
        IsRegularEpi ((s ≫ fibreFst a b) ≫ a).left := by
    intro Y₁ Y₂ X₁ a b _ _ P s _
    have e₁ : IsRegularEpi (fibreFst a b).left :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback a.left b.left).flip ‹IsRegularEpi b.left›
    have e₂ : IsRegularEpi (fibreSnd a b).left :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback a.left b.left) ‹IsRegularEpi a.left›
    have k₁ : IsRegularEpi (s ≫ fibreFst a b).left :=
      (inferInstance : IsRegularEpi (s.left ≫ (fibreFst a b).left))
    exact ⟨k₁, (inferInstance : IsRegularEpi (s.left ≫ (fibreSnd a b).left)),
      (inferInstance : IsRegularEpi ((s ≫ fibreFst a b).left ≫ a.left))⟩
  let 𝔓 : Refinement q q' := ⟨_, r ≫ fibreFst q q', r ≫ fibreSnd q q', by
    rw [Category.assoc, Category.assoc, fibre_condition]⟩
  have hm : (t ≫ fibreFst l l') ≫ l = (t ≫ fibreSnd l l') ≫ l' := by
    rw [Category.assoc, Category.assoc, fibre_condition]
  exact ⟨𝔓, _, t ≫ fibreFst l l', t ≫ fibreSnd l l', 𝔐, hm, ⟨names_projective, names_projective⟩,
    cov q q' r, cov l l' t, ⟨h₁, h₂, h₃⟩, fun v =>
      ⟨𝔓.labels_eq _ hq hq' _ _ hm _ _ _ _ v, 𝔓.labels_domainOf _ hq hq' _ _ hm _ _ _ _ v⟩⟩

end Theorems

end Relative

end EffectiveDomainTheory
