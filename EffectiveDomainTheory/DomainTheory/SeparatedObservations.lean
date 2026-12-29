import EffectiveDomainTheory.DomainTheory.PreorderPresentations
import EffectiveDomainTheory.DomainTheory.EffectivePointAdjunction

/-!
# `F B` for a preorder `B` (§18)

The construction `F P` accepts an internal preorder. Let `π : B ↠ B_sep` be the quotient by mutual
comparison. Pullback along `π` identifies the ideals (`Ideal.separationIso`, Lemma 10.4) and the
semidecidable upper predicates, and since `π` is epic the pairing of an ideal with an upper
predicate is unchanged (`Admitted.pairing_pullSeparation`).

* `isIso_semanticFree_separation`, `semanticFree_separation`: **`F π : F B ≅ F (B_sep)` is an
  isomorphism of effective dcpos** whose underlying map is the isomorphism `Ideal.separationIso` of
  ideals.
* `semanticFree_observations`: **the extended observations agree**: `V` is an observation of
  `F (B_sep)` exactly when its inverse image is an observation of `F B`.
* `semanticFree_separation_principal`: the identification sends `↓b` to `↓[b]`;
  `semanticFree_separation_natural`: it is natural in monotone maps.
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Partiality
open IndexedLogic InternalLogic ObservedPreorder OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- The effective points of an effective dcpo are separated. -/
theorem effectivePoints_separated (D : EffectiveDcpo ρ σ) :
    ((effectivePoints ρ σ).obj D).IsSeparated :=
  OmegaCat.induced_separated (Ideal.algebra_separated (EffectiveDcpo.dcpo D)) _

/-- **`F B ≅ F (B_sep)`** for a preorder `B`. -/
theorem isIso_semanticFree_separation (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    IsIso ((semanticFree ρ σ).map (separationFunctor P)) := by
  refine isIso_of_coyoneda_map_bijective _ fun D => ?_
  have k (g : (semanticFree ρ σ).obj (separation P) ⟶ D) :
      (effectivePointAdj hD).homEquiv P D ((semanticFree ρ σ).map (separationFunctor P) ≫ g) =
        separationFunctor P ≫ (effectivePointAdj hD).homEquiv (separation P) D g :=
    (effectivePointAdj hD).homEquiv_naturality_left _ _
  constructor
  · intro g h hgh
    have e := congrArg ((effectivePointAdj hD).homEquiv P D) hgh
    rw [k, k] at e
    exact ((effectivePointAdj hD).homEquiv _ _).injective
      ((separation_universal _ (effectivePoints_separated D)).unique e rfl)
  · intro f
    obtain ⟨g, hg, -⟩ := separation_universal ((effectivePointAdj hD).homEquiv P D f)
      (effectivePoints_separated D)
    refine ⟨((effectivePointAdj hD).homEquiv _ _).symm g, ?_⟩
    apply ((effectivePointAdj hD).homEquiv P D).injective
    dsimp only
    rw [k, Equiv.apply_symm_apply, hg]

/-- The underlying map of `F π` is the identification of the ideals of Lemma 10.4. -/
theorem semanticFree_separation (P : OmegaCat ρ) :
    ((semanticFree ρ σ).map (separationFunctor P)).f.map = (Ideal.separationIso P).hom := rfl

/-- **The extended observations agree.** A family of upper predicates on the ideals of `B_sep` is
an observation of `F (B_sep)` exactly when its inverse image on the ideals of `B` is an observation
of `F B`. -/
theorem semanticFree_observations (hD : IsDominance ρ σ) (P : OmegaCat ρ)
    (V : Γ ⟶ (Upper.obj (Ideal.obj (separation P))).carrier) :
    ((semanticFree ρ σ).obj (separation P)).A.obs.Factors V ↔
      ((semanticFree ρ σ).obj P).A.obs.Factors
        (V ≫ Upper.comap (Ideal.separationIso P).hom) := by
  have := isIso_semanticFree_separation hD P
  let f := (semanticFree ρ σ).map (separationFunctor P)
  refine ⟨fun h => f.f.preserves V h, fun h => ?_⟩
  have k := (inv f).f.preserves _ h
  have e : (inv f).f.map ≫ (Ideal.separationIso P).hom = 𝟙 _ :=
    congrArg (fun g => g.f.map) (IsIso.inv_hom_id f)
  have k' : V ≫ Upper.comap (Ideal.separationIso P).hom ≫ Upper.comap (inv f).f.map = V := by
    rw [← Upper.comap_comp, e]
    exact (congrArg (V ≫ ·) (Upper.comap_id _)).trans (Category.comp_id V)
  rw [Category.assoc] at k
  exact k'.symm ▸ k

/-- The identification sends `↓b` to `↓[b]`. -/
theorem semanticFree_separation_principal (P : OmegaCat ρ) :
    Ideal.yoneda P ≫ ((semanticFree ρ σ).map (separationFunctor P)).f.map =
      separationFunctor P ≫ Ideal.yoneda (separation P) :=
  (Ideal.completionMonad.η.naturality (separationFunctor P)).symm

/-- The identification is natural: a monotone map `f` induces a unique map `f'` of the separated
quotients, and `F f` and `F f'` correspond. -/
theorem semanticFree_separation_natural {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    ∃! f' : separation P ⟶ separation Q,
      separationFunctor P ≫ f' = f ≫ separationFunctor Q ∧
        (semanticFree ρ σ).map (separationFunctor P) ≫ (semanticFree ρ σ).map f' =
          (semanticFree ρ σ).map f ≫ (semanticFree ρ σ).map (separationFunctor Q) := by
  obtain ⟨g, hg, hu⟩ := separation_universal (f ≫ separationFunctor Q) (separation_separated Q)
  refine ⟨g, ⟨hg, ?_⟩, fun h hh => hu h hh.1⟩
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ hg

end EffectiveDomainTheory
