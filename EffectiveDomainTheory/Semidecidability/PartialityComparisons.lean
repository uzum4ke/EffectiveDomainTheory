import EffectiveDomainTheory.Semidecidability.Restriction
import EffectiveDomainTheory.DomainTheory.LiftOrder
import EffectiveDomainTheory.PartialFunctions.IntrinsicHalting

/-!
# Partiality versus an option object, and `Par(E)` (Remark 5.3, Proposition 5.4)

*Remark 5.3.* "The defined part of `LY` is canonically `Y`, but the whole object is not generally
`1 + Y`. A partial element can have an extent for which neither truth nor falsity is known."

The defined part is the classified mono `(L Y).defined : Y ↪ LY`. An *extent-preserving* option
representation of `LΣ N` is a disjoint union `X + N ≅ LΣ N` whose right summand is the defined
part. It would make definedness decidable, its complement being the left summand. Under the model
principles definedness on `LΣ N` is not decidable (Theorem 36.2,
`ModelPrinciples.defined_not_decidable`), so every context is degenerate:

* `ModelPrinciples.degenerate_of_isDisjointUnion`: a complementary summand to the defined part;
* `ModelPrinciples.degenerate_of_optionIso`: an isomorphism `LΣ N ≅ 1 + N` carrying the defined
  part to the right summand.

*Proposition 5.4*, second sentence. "The same restriction equations hold in `Par(E)` for arbitrary
mono domains." `Par(E)` is the Kleisli category of the lift at `σ = ⊤`, whose admissible domains
are all monos (`Partiality.admissible_all`):

* `PartialMapClassifier.Par`, `PartialMapClassifier.parRestriction`: the restriction category;
* `PartialMapClassifier.parHomEquiv`: its arrows are the spans `X ↩ D → Y` with an arbitrary mono
  domain.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Remark 5.3 -/

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]
variable (L : ∀ A : C, PartialMapClassifier ρ σ A)
include hM

/-- **Remark 5.3**: if the defined part of `LΣ N` is a summand of a disjoint union, definedness is
decidable, so every context is degenerate. -/
theorem degenerate_of_isDisjointUnion {X : C} {i : X ⟶ (L 𝒩.N).obj}
    (h : FiniteSums.IsDisjointUnion ρ i (L 𝒩.N).defined) (Γ : C) : Truth.Degenerate ρ Γ := by
  have := h.mono_left
  have := h.mono_right
  have hc : Truth.IsComplementary ρ (Subobject.mk (L 𝒩.N).defined) (Subobject.mk i) :=
    { disjoint := fun T x hx hi => by
        obtain ⟨a, ha⟩ := (Subobject.mk_factors_iff _ _).mp hx
        obtain ⟨b, hb⟩ := (Subobject.mk_factors_iff _ _).mp hi
        exact h.disjoint b a (hb.trans ha.symm)
      cover := h.cover _
        (Truth.disj_inr _ ((Subobject.mk_factors_iff _ _).mpr ⟨𝟙 _, Category.id_comp _⟩))
        (Truth.disj_inl _ ((Subobject.mk_factors_iff _ _).mpr ⟨𝟙 _, Category.id_comp _⟩)) }
  exact hM.defined_not_decidable L (hc.isDecidable.pull _)

/-- **Remark 5.3**: `LΣ N` is not `1 + N` by an isomorphism carrying the defined part to the right
summand, unless every context is degenerate. -/
theorem degenerate_of_optionIso (e : (L 𝒩.N).obj ≅ 𝟙_ C ⨿ 𝒩.N)
    (he : (L 𝒩.N).defined ≫ e.hom = coprod.inr) (Γ : C) : Truth.Degenerate ρ Γ := by
  have k := (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) 𝒩.N).of_iso e.symm
  have he' : coprod.inr ≫ e.symm.hom = (L 𝒩.N).defined := by
    rw [← he, Iso.symm_hom, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [he'] at k
  exact hM.degenerate_of_isDisjointUnion L k Γ

end ModelPrinciples

/-! ## Proposition 5.4 for `Par(E)` -/

namespace PartialMapClassifier

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
variable (ρ) in
/-- `Par(E)`: the partial maps with an arbitrary mono domain, the Kleisli category of the lift
of `Ω`-extents (`σ = ⊤`). -/
abbrev Par : Type u :=
  PartialCategory (isDominance_top (ρ := ρ))
    (fun A => PartialSingleton.classifier isDominance_top A)

variable (ρ) in
/-- **Proposition 5.4**: the restriction equations hold in `Par(E)` for arbitrary mono domains. -/
def parRestriction : Restriction (Par ρ) := restriction _ _

/-- The arrows of `Par(E)` are the spans `X ↩ D → Y` with an arbitrary mono domain `D`. -/
def parHomEquiv (X Y : C) :
    (Σ D : Subobject X, (D : C) ⟶ Y) ≃
      ((Kleisli.mk (liftingMonad (isDominance_top (ρ := ρ))
          (fun A => PartialSingleton.classifier isDominance_top A)) X) ⟶
        (Kleisli.mk (liftingMonad (isDominance_top (ρ := ρ))
          (fun A => PartialSingleton.classifier isDominance_top A)) Y)) :=
  ({ toFun := fun p => ⟨p.1, admissible_all ρ p.1, p.2⟩
     invFun := fun p => ⟨p.domain, p.value⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : (Σ D : Subobject X, (D : C) ⟶ Y) ≃ PartialMap ρ ⊤ X Y).trans
    (partialHomEquiv _ _ X Y)

end PartialMapClassifier

end EffectiveDomainTheory
