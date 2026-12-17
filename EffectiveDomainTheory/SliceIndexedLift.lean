import EffectiveDomainTheory.SliceIndexedFunctors
import EffectiveDomainTheory.PredicateTransformers

/-!
# Lifting and positive predicate transformers under reindexing (§6.4.1, Proposition 6.10)

The lifting `L : EDcpoΣ → EDcpoΣ` is an indexed functor over `E`, with comparison
`u* L_S D ≅ L_T(u* D)` (`liftObsIso`), compatible with the identity and composition
constraints by `partialIso_id` and `partialIso_comp`.

The positive predicate transformers of Proposition 6.9 commute with the comparisons. A Kleisli
arrow `f : D → L E` over `S` is transported to the Kleisli arrow
`u♯ f = (u* f) ≫ (u* L_S E ≅ L_T(u* E))` over `T`. Then
* `u♯` preserves Kleisli units and composites (`kleisliMap_eta`, `kleisliMap_comp`), because the
  lifting comparison commutes with unit and multiplication;
* positive extension commutes with the observation comparison (`positiveObsMap_comparison`),
  that is `u*(U⁺) = (u* U)⁺`;
* hence `u*(f⋄) = (u♯ f)⋄` up to the observation comparisons (`diamond_comparison`).

So the comparison equations `(g ⋆ f)⋄ = f⋄ g⋄` and `(η_D)⋄ = id` over `S` and over `T`
correspond under `u*`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos.Partiality IndexedLogic InternalLogic Partial PartialMapClassifier
open ObservedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T R : C}

/-! ## Functoriality -/

section Functoriality

theorem observedMap_comp (u : T ⟶ S) {X Y Z : ObservedDcpo (rho ρ S) (sigma σ S)} (f : X ⟶ Y)
    (g : Y ⟶ Z) : observedMap u (f ≫ g) = observedMap u f ≫ observedMap u g :=
  ObservedDcpo.hom_ext (omegaMap_comp f.map.f g.map.f)

theorem mapObs_comp {X Y Z : ObservedDcpo (rho ρ S) (sigma σ S)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapObs (f ≫ g) = mapObs f ≫ mapObs g :=
  ObservedDcpo.hom_ext (OmegaFunctor.ext
    ((liftingFunctor isDominance_top (omegaLift (rho ρ S))).map_comp f.map.f.arrow g.map.f.arrow))

end Functoriality

/-! ## The lifting comparison is coherent -/

section Coherence

@[simp] theorem observedIdIso_inv_map_f (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedIdIso X).inv.map.f = (omegaIdIso X.dcpo.A).inv :=
  rfl

/-- `u* L_S D ≅ L_T(u* D)` at the identity. -/
theorem liftObsIso_id (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedIdIso (observed X)).inv ≫ (liftObsIso (𝟙 S) X).hom =
      mapObs (observedIdIso X).inv := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  simp only [ObservedDcpo.comp_map, Monad.Algebra.comp_f, OmegaFunctor.arrow_comp,
    liftObsIso_hom_arrow, mapObs_arrow, observedIdIso_inv_map_f, omegaIdIso_inv_arrow]
  exact partialIso_id X.dcpo.A.carrier

/-- `u* L_S D ≅ L_T(u* D)` along a composite. -/
theorem liftObsIso_comp (u : T ⟶ S) (v : R ⟶ T) (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedCompIso u v (observed X)).inv ≫ (liftObsIso (v ≫ u) X).hom =
      observedMap v (liftObsIso u X).hom ≫ (liftObsIso v (observedObj u X)).hom ≫
        mapObs (observedCompIso u v X).inv := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  simp only [ObservedDcpo.comp_map, Monad.Algebra.comp_f, OmegaFunctor.arrow_comp,
    liftObsIso_hom_arrow, mapObs_arrow, observedCompIso_inv_map_f, omegaCompIso_inv_arrow,
    observedMap_map, dcpoMap_f, omegaMap_arrow]
  exact partialIso_comp u v X.dcpo.A.carrier

end Coherence

/-! ## Lifting as an indexed functor -/

section Indexed

variable (ρ σ)

/-- The lifting `L_S : EDcpoΣ(E/S) → EDcpoΣ(E/S)`. -/
def liftApp (S : C) : (observedIndexed ρ σ).Fib S ⥤ (observedIndexed ρ σ).Fib S :=
  (observedMonad (rho ρ S) (sigma σ S)).toFunctor

/-- The comparison `u* L_S ≅ L_T u*`. -/
def liftCmp {S T : C} (u : T ⟶ S) :
    liftApp ρ σ S ⋙ (observedIndexed ρ σ).map u ≅ (observedIndexed ρ σ).map u ⋙ liftApp ρ σ T :=
  NatIso.ofComponents (liftObsIso u) (fun f => liftObsIso_natural f)

theorem lift_cmpId : IndexedFunctor.CmpIdLaw (liftApp ρ σ) (@liftCmp _ _ _ _ _ _ ρ σ) := by
  intro S X
  exact liftObsIso_id X

theorem lift_cmpComp : IndexedFunctor.CmpCompLaw (liftApp ρ σ) (@liftCmp _ _ _ _ _ _ ρ σ) := by
  intro S T R u v X
  exact liftObsIso_comp u v X

/-- **Proposition 6.10, lifting**: `L` is an indexed endofunctor of `EDcpoΣ` over `E`, with
comparison `u* L_S D ≅ L_T(u* D)`. -/
def liftIndexed : IndexedFunctor (observedIndexed ρ σ) (observedIndexed ρ σ) :=
  IndexedFunctor.ofComparison (liftApp ρ σ) (@liftCmp _ _ _ _ _ _ ρ σ)
    (@lift_cmpId _ _ _ _ _ _ ρ σ) (@lift_cmpComp _ _ _ _ _ _ ρ σ)

end Indexed

/-! ## Kleisli arrows under reindexing -/

section Kleisli

variable {D E F : ObservedDcpo (rho ρ S) (sigma σ S)}

variable (u : T ⟶ S)

/-- A Kleisli arrow `f : D → L_S E` transported to `u♯ f : u* D → L_T(u* E)`. -/
def kleisliMap (f : D ⟶ observed E) : observedObj u D ⟶ observed (observedObj u E) :=
  observedMap u f ≫ (liftObsIso u E).hom

/-- `u♯` preserves Kleisli units: `u♯ η_D = η_{u* D}`. -/
theorem kleisliMap_eta : kleisliMap u (etaObs D) = etaObs (observedObj u D) :=
  liftObsIso_eta D

/-- `u♯` preserves Kleisli composites: `u♯(g ⋆ f) = u♯ g ⋆ u♯ f`. -/
theorem kleisliMap_comp (f : D ⟶ observed E) (g : E ⟶ observed F) :
    kleisliMap u (f ≫ mapObs g ≫ multObs F) =
      kleisliMap u f ≫ mapObs (kleisliMap u g) ≫ multObs (observedObj u F) := by
  rw [kleisliMap, kleisliMap, kleisliMap, observedMap_comp, observedMap_comp, Category.assoc,
    Category.assoc, liftObsIso_mult, ← Category.assoc (observedMap u (mapObs g)),
    liftObsIso_natural, mapObs_comp, Category.assoc, Category.assoc, Category.assoc]

end Kleisli

/-! ## Positive predicate transformers under reindexing -/

section Transformers

variable (u : T ⟶ S)

/-- **Positive extension commutes with reindexing**, on objects of upper sets:
`u*(U⁺) = (u* U)⁺` under `u* Up(L P) ≅ Up(u* L P)` and `u* L P ≅ L u* P`. -/
@[reassoc] theorem positive_upperIso (P : OmegaCat (rho ρ S)) :
    (reindex u).map (positive P) ≫ (upperIso u (obj (omegaLift (rho ρ S)) P)).hom.arrow =
      (upperIso u P).hom.arrow ≫ positive (omegaObj u P) ≫
        Upper.comap (liftOmegaIso u P).hom := by
  have h : (reindex u).map (positive P) =
      ((upperIso u P).hom.arrow ≫ positive (omegaObj u P) ≫
        Upper.comap (liftOmegaIso u P).hom) ≫
          (upperIso u (obj (omegaLift (rho ρ S)) P)).inv.arrow := by
    apply toS_injective
    change _ = upS u _
    rw [← Category.assoc, upS_positive, ← Category.id_comp (upperIso u P).hom.arrow, upS_ofS,
      ← toS_comp_map]
    exact congrArg toS (Category.id_comp _).symm
  rw [h, Category.assoc, upperIso_inv_hom_arrow, Category.comp_id]

/-- **Positive extension commutes with the observation comparison**:
`u*(U ↦ U⁺) = (V ↦ V⁺)` under `u* O_S ≅ O_T u*` and `u* L_S ≅ L_T u*`. -/
theorem positiveObsMap_comparison (E : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (reindex u).map (positiveObsMap E) ≫ (obsIsoD u (observed E)).hom =
      (obsIsoD u E).hom ≫ positiveObsMap (observedObj u E) ≫ obsMap (liftObsIso u E).hom := by
  have h1 : (obsIsoD u (observed E)).hom ≫ (observedObj u (observed E)).obs.arrow =
      (reindex u).map (observed E).obs.arrow ≫
        (upperIso u (obj (omegaLift (rho ρ S)) E.dcpo.A)).hom.arrow :=
    obsIsoD_hom_arrow (observed E)
  have h2 : positiveObsMap E ≫ (observed E).obs.arrow = E.obs.arrow ≫ positive E.dcpo.A :=
    positiveObsMap_arrow
  have h3 : obsMap (liftObsIso u E).hom ≫ (observedObj u (observed E)).obs.arrow =
      (observed (observedObj u E)).obs.arrow ≫ Upper.comap (liftOmegaIso u E.dcpo.A).hom :=
    obsMap_arrow _
  have h4 : positiveObsMap (observedObj u E) ≫ (observed (observedObj u E)).obs.arrow =
      (observedObj u E).obs.arrow ≫ positive (omegaObj u E.dcpo.A) :=
    positiveObsMap_arrow
  have h5 : (obsIsoD u E).hom ≫ (observedObj u E).obs.arrow =
      (reindex u).map E.obs.arrow ≫ (upperIso u E.dcpo.A).hom.arrow :=
    obsIsoD_hom_arrow E
  rw [← cancel_mono (observedObj u (observed E)).obs.arrow, Category.assoc, h1,
    ← Functor.map_comp_assoc, h2, Functor.map_comp, Category.assoc, positive_upperIso,
    Category.assoc, Category.assoc, h3, ← Category.assoc (positiveObsMap _), h4, Category.assoc,
    ← Category.assoc (obsIsoD u E).hom, h5, Category.assoc]

/-- **The positive predicate transformers commute with the comparisons**:
`u*(f⋄) = (u♯ f)⋄` under `u* O_S ≅ O_T u*`. -/
theorem diamond_comparison {D E : ObservedDcpo (rho ρ S) (sigma σ S)} (f : D ⟶ observed E) :
    (reindex u).map (diamond f) ≫ (obsIsoD u D).hom =
      (obsIsoD u E).hom ≫ diamond (kleisliMap u f) := by
  rw [diamond, diamond, kleisliMap, Functor.map_comp, Category.assoc, obsIsoD_natural,
    ← Category.assoc, positiveObsMap_comparison, obsMap_comp, Category.assoc, Category.assoc]

end Transformers

end EffectiveDomainTheory.Slice
