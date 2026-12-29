import EffectiveDomainTheory.Realizers.RelativeSigma
import EffectiveDomainTheory.Realizers.RelativeLifting
import EffectiveDomainTheory.Realizers.RelativeRoundedPoints

/-!
# The one-element algebra

This file is an extension (see the Extensions section of `docs/standalone-index.md`). It is the
one-element case of Lemma 5.7 of the earlier manuscript, *Synthetic Algorithmic Information and
Randomness*; Lemma 24.1 of the manuscript has no such case, since `K₁` has two distinct elements.

`unitPCA` is the one-element PCA. Over a subsingleton algebra every function of assemblies is
tracked (`tracked_of_subsingleton`). Modest objects are subterminal
(`IsModestObject.subterminal`), and `Σ ≅ 2` (`sigmaIsoBits`). So `1 + B` is not modest when `B` has
a global point (`not_modest_onePlus`), and the hypothesis `[Nontrivial A]` of the lifting clauses of
Corollary 26.6 and Theorem 29.1 cannot be dropped (`not_modest_onePlus_unit`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open Programs
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} {p : RelativePCA A}

/-! ## The one-element algebra -/

/-- The one-element partial combinatory algebra. -/
def unitPCA : PartialCombinatoryAlgebra PUnit.{u + 1} where
  app _ _ := Part.some PUnit.unit
  k := PUnit.unit
  s := PUnit.unit
  k_total _ := trivial
  s_total₁ _ := trivial
  s_total₂ _ _ := ⟨trivial, trivial⟩
  k_rule _ _ := by simp
  s_rule _ _ _ := by simp

section Subsingleton

variable [Subsingleton A]

/-- Application is total in a one-element algebra, because `K a` is defined. -/
theorem app_dom_of_subsingleton (a b : A) : (p.app a b).Dom := by
  rw [Subsingleton.elim a p.k]
  exact p.k_total b

/-- Over a one-element algebra every function of assemblies is tracked by `K`. -/
theorem tracked_of_subsingleton {X Y : Assembly.{u, v} p} (f : X → Y) :
    Assembly.Tracks p.k f := by
  intro a x _
  obtain ⟨b, hb⟩ := Y.inhabited (f x)
  refine ⟨b, ?_, hb⟩
  obtain ⟨c, hc⟩ := Part.dom_iff_mem.mp (app_dom_of_subsingleton (p := p) p.k a)
  rwa [Subsingleton.elim b c]

/-- Every function of assemblies is a map. -/
def homOfSubsingleton {X Y : Assembly.{u, v} p} (f : X → Y) : X ⟶ Y where
  toFun := f
  tracked := ⟨p.k, p.k_mem, tracked_of_subsingleton f⟩

/-- Over a one-element algebra the hit values are the two Booleans. -/
def sigmaAssemblyIsoBits : sigmaAssembly.{u, v} p ≅ bits.{u, v} p where
  hom := homOfSubsingleton fun P => ULift.up (@decide P.down (Classical.dec _))
  inv := homOfSubsingleton fun b => ULift.up (b.down = true)
  hom_inv_id := Assembly.Hom.ext fun P => ULift.ext (propext (by
    change (@decide P.down (Classical.dec _) = true) ↔ P.down
    simp))
  inv_hom_id := Assembly.Hom.ext fun b => ULift.ext (by
    change @decide (b.down = true) (Classical.dec _) = b.down
    cases b.down <;> simp)

/-- The one-element case of the earlier Lemma 5.7 (an extension): `Σ ≅ 2`, and `2 ≅ 1 + 1` by
`bitCoproduct`. -/
def sigmaIsoBits : sigmaObject.{u, v} p ≅ bitObject.{u, v} p :=
  sigmaIso ≪≫ Assembly.embedding.mapIso sigmaAssemblyIsoBits

end Subsingleton

/-! ## Lifted bases -/

section Lifting

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

/-- Over the one-element algebra, `1 + B` is not modest when `B` has a global point: the new
point and the old one are distinct, while a modest object is subterminal (Lemma 24.1). -/
theorem not_modest_onePlus [Subsingleton A] {P : OmegaCat (truthRepresentation.{u, v} (p := p))}
    (b : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ P.carrier) :
    ¬ IsModestObject (OnePlus.obj P).carrier := fun h =>
  not_degenerate_tensorUnit ((OnePlus.isDisjointUnion P).disjoint (𝟙 _) b
    (IsModestObject.subterminal h _ _))

/-- **The lifting clause of Corollary 26.6 and Theorem 29.1 needs a nondegenerate pca.** Over the
one-element algebra the one-point basis is modest, but its lift `1 + 1` is not. So `A_Σ,sp` is not
closed under `L̃Σ` there, and the hypothesis `[Nontrivial A]` of the lifting clause cannot be
dropped. -/
theorem not_modest_onePlus_unit [Subsingleton A] :
    IsModestObject (OmegaCat.unitCategory (truthRepresentation.{u, v} (p := p))).carrier ∧
      ¬ IsModestObject
        (OnePlus.obj (OmegaCat.unitCategory (truthRepresentation.{u, v} (p := p)))).carrier :=
  ⟨IsModestObject.tensorUnit p, not_modest_onePlus (𝟙 _)⟩

end Lifting

end EffectiveDomainTheory.Relative
