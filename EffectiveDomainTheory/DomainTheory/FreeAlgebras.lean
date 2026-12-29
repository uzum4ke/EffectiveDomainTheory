import EffectiveDomainTheory.DomainTheory.SplitKaroubi
import EffectiveDomainTheory.DomainTheory.CompactAlgebras

/-!
# The computational free-algebra equivalence (§14, after Theorem 15.3)

For the computational submonad the free-algebra equivalence is

  `Kl(JΣ) ≃ FreeAlg(JΣ)`,

with the canonical compact comparison `JΣ K(A) ≅ A` of Proposition 11.4. This is the
computational counterpart of `Kl(T̂) ≃ AlgED_Σ` (Theorem 15.3, `algebraicEquiv`).

`FreeAlg(D)` is the full subcategory of algebras isomorphic to a free algebra. Extension
`f ↦ f#` embeds the Kleisli category into it fully faithfully, and locally as an order
isomorphism (`kleisliToFree_fullyFaithful`, `kleisliToFree_order`). An algebraic algebra
(Definition 11.1) is free, and a free algebra on a separated `B` has compact part `B`, with
`JΣ K(JΣ B) ≅ JΣ B` the compact comparison (`freeCompactsIso`, `free_compactJoin_isIso`).
The statements hold for any ideal submonad; `Admitted.submonad` gives `JΣ`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ)

/-- An algebra is free when it is isomorphic to a free algebra. -/
def IsFree (X : D.Algebra) : Prop := ∃ P : OmegaCat ρ, Nonempty (D.monad.free.obj P ≅ X)

/-- `FreeAlg(D)`, with the pointwise order on maps. -/
abbrev FreeAlgebraCategory := ObjectProperty.FullSubcategory D.IsFree

instance {A B : D.FreeAlgebraCategory} : Preorder (A ⟶ B) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_refl f.hom
  le_trans _ _ _ h k := le_trans h k

/-- An algebraic algebra (Definition 11.1) is free. -/
theorem IsAlgebraic.isFree {X : D.Algebra} (h : D.IsAlgebraic X) : D.IsFree X :=
  let ⟨P, _, e⟩ := h
  ⟨P, e⟩

/-- A free algebra on a separated Ω-category is algebraic. -/
theorem isAlgebraic_free {P : OmegaCat ρ} (sep : P.IsSeparated) :
    D.IsAlgebraic (D.monad.free.obj P) :=
  ⟨P, sep, ⟨Iso.refl _⟩⟩

/-- The extension functor `Kl(D) → FreeAlg(D)`. -/
abbrev kleisliToFreeAlgebra : D.KleisliCategory ⥤ D.FreeAlgebraCategory :=
  ObjectProperty.lift _ D.kleisliToFree fun P => ⟨P.of, ⟨Iso.refl _⟩⟩

/-- Extension is fully faithful into `FreeAlg(D)`. -/
def kleisliToFreeAlgebraFullyFaithful : D.kleisliToFreeAlgebra.FullyFaithful where
  preimage g := D.kleisliToFree_fullyFaithful.preimage g.hom
  map_preimage g :=
    ObjectProperty.hom_ext _ (D.kleisliToFree_fullyFaithful.map_preimage g.hom)
  preimage_map f := D.kleisliToFree_fullyFaithful.preimage_map f

instance : D.kleisliToFreeAlgebra.EssSurj where
  mem_essImage X := ⟨Kleisli.mk _ X.property.choose,
    ⟨ObjectProperty.isoMk _ X.property.choose_spec.some⟩⟩

/-- **`Kl(JΣ) ≃ FreeAlg(JΣ)`**, for any ideal submonad. -/
def kleisliFreeEquiv : D.KleisliCategory ≌ D.FreeAlgebraCategory := by
  letI : D.kleisliToFreeAlgebra.IsEquivalence :=
    ⟨D.kleisliToFreeAlgebraFullyFaithful.faithful, D.kleisliToFreeAlgebraFullyFaithful.full,
      inferInstance⟩
  exact D.kleisliToFreeAlgebra.asEquivalence

@[simp] theorem kleisliFreeEquiv_functor :
    D.kleisliFreeEquiv.functor = D.kleisliToFreeAlgebra := rfl

/-- The equivalence is locally ordered. -/
theorem kleisliToFreeAlgebra_order {A B : D.KleisliCategory} (f g : A ⟶ B) :
    D.kleisliToFreeAlgebra.map f ≤ D.kleisliToFreeAlgebra.map g ↔ f ≤ g :=
  D.kleisliToFree_order f g

end EffectiveDomainTheory.IdealSubmonad
