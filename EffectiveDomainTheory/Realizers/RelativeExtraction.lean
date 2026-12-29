import EffectiveDomainTheory.Realizers.ProjectiveExtraction
import EffectiveDomainTheory.Semidecidability.RelativeModel

/-!
# Projective extraction of witnesses in `RT(B, A)` (§25)

This file specializes the categorical results of `ProjectiveExtraction`
to the relative realizability topos. Embedded partitioned assemblies are projective. For carriers
given by assemblies, the transport domain `P_R ×_{∂,P,d₀} E_P` is itself a partitioned assembly,
so the equality transport of Proposition 25.1 is a map of assemblies with a permitted tracker.

* `regularProjective_quotientObject`: partitioned assemblies are projective in `RT(B, A)`.
* `equalityNames`, `transportNames`: the equality-name object `E_P` (tuples of pairs with equal
  denotations) and the transport domain.
* `EqualityTransport`: a tracked equality-transport operation `tr` with `∂ ∘ tr = d₁ ∘ π₂`.
* `relative_extensional_cover_criterion`: **Proposition 25.1** in `RT(B, A)`.
* `partitionedProofNames`: a selected partitioned proof-name cover of any subobject.
* `relative_witness_extraction`: **Lemma 25.2** in `RT(B, A)`, with tracked transformations.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : RelativePCA A}

/-- Embedded partitioned assemblies are projective for regular epimorphisms. -/
theorem regularProjective_quotientObject (P : Assembly.{u, max u v} p)
    [Assembly.IsPartitioned P] : RegularProjective (Assembly.quotientObject P) :=
  fun _ _ e _ f => exists_lift_of_partitioned e f

instance Assembly.isPartitioned_restrict (X : Assembly.{u, max u v} p) [Assembly.IsPartitioned X]
    (P : X → Prop) : Assembly.IsPartitioned (Assembly.restrict X P) where
  unique_realizer x a b ha hb := Assembly.IsPartitioned.unique_realizer x.val a b ha hb

instance Assembly.isPartitioned_fiber {X Y Z : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned X] [Assembly.IsPartitioned Y] (f : X ⟶ Z) (g : Y ⟶ Z) :
    Assembly.IsPartitioned (Assembly.fiber f g) :=
  Assembly.isPartitioned_restrict _ _

/-- Pullback squares of assemblies are pullback squares in `RT(B, A)`. -/
theorem isPullback_quotientMap_fiber {X Y Z : Assembly.{u, max u v} p} (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    IsPullback (Assembly.quotientMap (Assembly.fiberFst f g))
      (Assembly.quotientMap (Assembly.fiberSnd f g)) (Assembly.quotientMap f)
      (Assembly.quotientMap g) :=
  (Assembly.fiberIsPullback f g).map Assembly.embedding

/-! ### Proposition 25.1 in `RT(B, A)` -/

section Criterion

variable {PR P X : Assembly.{u, max u v} p} (q : P ⟶ X) (d : PR ⟶ P)

/-- The equality-name object `E_P`: pairs of names with equal denotations. -/
abbrev equalityNames : Assembly.{u, max u v} p := Assembly.fiber q q

/-- The transport domain `T = P_R ×_{∂,P,d₀} E_P`: a proof over a name `a`, together with an
equality of `a` with a second name `a'`. -/
abbrev transportNames : Assembly.{u, max u v} p :=
  Assembly.fiber d (Assembly.fiberFst q q)

/-- A tracked equality-transport operation. It moves a proof over `a` to a proof over any `a'`
with the same denotation. Its endpoint equation is `∂ ∘ tr = d₁ ∘ π₂`. No uniqueness or
equations on proof names are required. -/
structure EqualityTransport where
  /-- The transport map, with a permitted tracker. -/
  map : transportNames q d ⟶ PR
  endpoint : ∀ t, d (map t) = t.val.2.val.2

/-- **Proposition 25.1** (Extensional cover criterion) in `RT(B, A)`. The comparison
`∂̄ : P_R → P ×_X R` is regular epic iff there is a tracked equality-transport operation. -/
theorem relative_extensional_cover_criterion [Assembly.IsPartitioned PR]
    [Assembly.IsPartitioned P] :
    IsRegularEpi (coverComparison (Assembly.quotientMap q) (Assembly.quotientMap d)) ↔
      Nonempty (EqualityTransport q d) := by
  have hE := isPullback_quotientMap_fiber q q
  have hT := isPullback_quotientMap_fiber d (Assembly.fiberFst q q)
  rw [extensional_cover_criterion _ _ hE hT
    (regularProjective_quotientObject (transportNames q d))]
  constructor
  · rintro ⟨tr, htr⟩
    obtain ⟨m, rfl⟩ := Assembly.embedding_full tr
    have key : m ≫ d = Assembly.fiberSnd d (Assembly.fiberFst q q) ≫ Assembly.fiberSnd q q :=
      Assembly.embedding.map_injective (by rw [Functor.map_comp, Functor.map_comp]; exact htr)
    exact ⟨⟨m, fun t => congrArg (fun k => k t) key⟩⟩
  · rintro ⟨tr, htr⟩
    refine ⟨Assembly.quotientMap tr, ?_⟩
    change Assembly.embedding.map tr ≫ Assembly.embedding.map d =
      Assembly.embedding.map _ ≫ Assembly.embedding.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Assembly.Hom.ext htr)

end Criterion

/-! ### Lemma 25.2 in `RT(B, A)` -/

section Extraction

variable {P : Assembly.{u, max u v} p} {X : RealizabilityObject.{u, max u v} p}

/-- A selected partitioned proof-name cover of any subobject `R` of a context covered by a
partitioned assembly. Choose a partitioned cover `P_R ↠ P ×_X R`. -/
def partitionedProofNames (q : Assembly.quotientObject P ⟶ X) (R : Subobject X) :
    ProofNames q R :=
  let c := (exists_partitionedPresentation ((Subobject.pullback q).obj R : _)).some
  ⟨Assembly.quotientObject c.base, regularProjective_quotientObject c.base, c.quotient,
    c.regularEpi⟩

/-- The proof-name assembly of `partitionedProofNames`. -/
def partitionedProofNames_base (q : Assembly.quotientObject P ⟶ X) (R : Subobject X) :
    Σ' (B : Assembly.{u, max u v} p), Assembly.IsPartitioned B ∧
      (partitionedProofNames q R).obj = Assembly.quotientObject B :=
  let c := (exists_partitionedPresentation ((Subobject.pullback q).obj R : _)).some
  ⟨c.base, c.partitioned, rfl⟩

/-- **Lemma 25.2** (Witness extraction) in `RT(B, A)`. For proof-name presentations by
assemblies, an internal implication `R ⇒ S` holds exactly when there is a map of assemblies
between the proof names over the context names. Its tracker is permitted. -/
theorem relative_witness_extraction (q : Assembly.quotientObject P ⟶ X) [IsRegularEpi q]
    {R S : Subobject X} {PR PS : Assembly.{u, max u v} p} (NR : ProofNames q R)
    (NS : ProofNames q S) (eR : NR.obj = Assembly.quotientObject PR)
    (eS : NS.obj = Assembly.quotientObject PS) :
    R ≤ S ↔ ∃ t : PR ⟶ PS,
      Assembly.quotientMap t ≫ eqToHom eS.symm ≫ NS.endpoint = eqToHom eR.symm ≫ NR.endpoint := by
  rw [witness_extraction NR NS]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨m, hm⟩ := Assembly.embedding_full (eqToHom eR.symm ≫ t ≫ eqToHom eS)
    refine ⟨m, ?_⟩
    rw [hm]
    simp [ht]
  · rintro ⟨t, ht⟩
    refine ⟨eqToHom eR ≫ Assembly.quotientMap t ≫ eqToHom eS.symm, ?_⟩
    simp [ht]

end Extraction

end EffectiveDomainTheory.Relative
