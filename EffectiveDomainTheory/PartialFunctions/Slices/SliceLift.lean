import EffectiveDomainTheory.PartialFunctions.Slices.SliceClosure
import EffectiveDomainTheory.DomainTheory.LiftedObservations

/-!
# Lifting under reindexing (§33.2, Proposition 33.3)

For `u : T → S`, pulling back along `u` carries the partial-map classifier of `A` over `S` to
a partial-map classifier of `u* A` over `T`: a partial map into `u* A` with domain `m` is a
partial map into `A` with domain `Σ_u m`, and a square over `T` is a pullback exactly when
its image under `Σ_u`, pasted with the counit square of `u*`, is one. Uniqueness of
classifiers gives the canonical isomorphism `u* L_S A ≅ L_T(u* A)` over the units.

The isomorphism preserves and reflects the extension order, hence is an isomorphism of the
lifted Ω-categories and of the lifted dcpos. Extension to partial values commutes with it, so by the
transfer of the least observation closure it is an isomorphism of effective dcpos

  `u* L_S D ≅ L_T(u* D)`,

natural in `D` and compatible with the units and multiplications of the lifting monads.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Partial PartialMapClassifier

variable {C : Type u} [Category.{v} C] [Regular C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

/-! ## Pullback squares -/

section Square

/-- The counit square of reindexing is a pullback. -/
theorem isPullback_reindex_map {Y Z : Over S} (d : Y ⟶ Z) :
    IsPullback (pullback.fst Y.hom u) ((reindex u).map d).left d.left
      (pullback.fst Z.hom u) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd Z.hom u) (v₂₂ := Z.hom) (h₃₁ := u) ?_ ?_
    (IsPullback.of_hasPullback Z.hom u)
  · have h₁ : ((reindex u).map d).left ≫ pullback.snd Z.hom u = pullback.snd Y.hom u := by
      simp
    rw [h₁, Over.w d]
    exact IsPullback.of_hasPullback Y.hom u
  · simp

/-- A square over `T` is a pullback iff its transpose over `S` is. -/
theorem isPullback_toS_iff {U X : Over T} {Y Z : Over S} (v : U ⟶ (reindex u).obj Y)
    (m : U ⟶ X) (d : Y ⟶ Z) (n : X ⟶ (reindex u).obj Z) :
    IsPullback (toS v) ((push u).map m) d (toS n) ↔ IsPullback v m ((reindex u).map d) n := by
  constructor
  · intro h
    have hw : v ≫ (reindex u).map d = m ≫ n :=
      toS_injective (by rw [toS_comp_map, toS_comp]; exact h.w)
    apply IsPullback.of_map (Over.forget T) hw
    change IsPullback v.left m.left ((reindex u).map d).left n.left
    exact (IsPullback.paste_horiz_iff (isPullback_reindex_map d)
      (congrArg CommaMorphism.left hw)).mp (h.map (Over.forget S))
  · intro h
    have hw : toS v ≫ d = (push u).map m ≫ toS n := by
      rw [← toS_comp_map, ← toS_comp, h.w]
    apply IsPullback.of_map (Over.forget S) hw
    exact (h.map (Over.forget T)).paste_horiz (isPullback_reindex_map d)

end Square

variable [CartesianMonoidalCategory C] [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

/-! ## The partial-map classifier -/

section Classifier

variable (u) in
/-- **`u* L_S A` classifies partial maps into `u* A`.** -/
def reindexLift (A : Over S) : PartialMapClassifier (rho ρ T) ⊤ ((reindex u).obj A) where
  obj := (reindex u).obj (omegaLift (rho ρ S) A).obj
  defined := (reindex u).map (omegaLift (rho ρ S) A).defined
  mono_defined := inferInstance
  admissible := admissible_all _ _
  universal m _ v _ := by
    have : Mono ((push u).map m).left := (inferInstance : Mono m.left)
    have : Mono ((push u).map m) := mono_of_left _
    obtain ⟨n, hn, huniq⟩ := (omegaLift (rho ρ S) A).universal ((push u).map m) (toS v)
      (admissible_all _ _)
    refine ⟨ofS n, (isPullback_toS_iff v m _ (ofS n)).mp (by rwa [toS_ofS]),
      fun n' hn' => toS_injective ?_⟩
    rw [toS_ofS]
    exact huniq _ ((isPullback_toS_iff v m _ n').mpr hn')

variable (u) in
/-- **The lifting comparison** `u* L_S A ≅ L_T(u* A)`. -/
def partialIso (A : Over S) :
    (reindex u).obj (omegaLift (rho ρ S) A).obj ≅ (omegaLift (rho ρ T) ((reindex u).obj A)).obj :=
  (reindexLift u A).comparisonIso (omegaLift (rho ρ T) _)

/-- The comparison lies over the units. -/
@[reassoc (attr := simp)] theorem reindex_defined_partialIso (A : Over S) :
    (reindex u).map (omegaLift (rho ρ S) A).defined ≫ (partialIso u A).hom =
      (omegaLift (rho ρ T) ((reindex u).obj A)).defined := by
  have h := ((reindexLift u A).comparisonIso_pullback (omegaLift (rho ρ T) _)).w
  rw [Category.id_comp] at h
  exact h.symm

/-- A partial element over `T` is defined with value `x` iff it is so over `S`. -/
theorem partialIso_eq_iff {A : Over S} {W : Over T}
    (a : W ⟶ (reindex u).obj (omegaLift (rho ρ S) A).obj) (x : W ⟶ (reindex u).obj A) :
    a ≫ (partialIso u A).hom = x ≫ (omegaLift (rho ρ T) ((reindex u).obj A)).defined ↔
      toS a = toS x ≫ (omegaLift (rho ρ S) A).defined := by
  rw [← reindex_defined_partialIso, ← Category.assoc, cancel_mono, ← toS_comp_map]
  exact ⟨congrArg toS, toS_injective⟩

/-- Naturality of the comparison in the lifted map. -/
@[reassoc] theorem partialIso_natural {A B : Over S} (f : A ⟶ B) :
    (reindex u).map ((liftingFunctor isDominance_top (omegaLift (rho ρ S))).map f) ≫
        (partialIso u B).hom =
      (partialIso u A).hom ≫
        (liftingFunctor isDominance_top (omegaLift (rho ρ T))).map ((reindex u).map f) := by
  apply (omegaLift (rho ρ T) ((reindex u).obj B)).hom_ext
  intro W x y
  rw [← Category.assoc, partialIso_eq_iff, ← Category.assoc, map_value, toS_comp_map, map_value,
    exists_elt]
  refine exists_congr fun a => and_congr ?_ ?_
  · rw [partialIso_eq_iff]
  · rw [← toS_comp_map]
    exact ⟨fun h => toS_injective h, congrArg toS⟩

/-- Compatibility of the comparison with multiplication. -/
@[reassoc] theorem partialIso_mult (A : Over S) :
    (reindex u).map (bind isDominance_top (omegaLift (rho ρ S))
        (𝟙 (omegaLift (rho ρ S) A).obj)) ≫ (partialIso u A).hom =
      (partialIso u (omegaLift (rho ρ S) A).obj).hom ≫
        (liftingFunctor isDominance_top (omegaLift (rho ρ T))).map (partialIso u A).hom ≫
          bind isDominance_top (omegaLift (rho ρ T))
            (𝟙 (omegaLift (rho ρ T) ((reindex u).obj A)).obj) := by
  apply (omegaLift (rho ρ T) ((reindex u).obj A)).hom_ext
  intro W x y
  rw [← Category.assoc, partialIso_eq_iff, ← Category.assoc, ← Category.assoc, mult_value,
    toS_comp_map, mult_value, exists_elt]
  constructor
  · rintro ⟨b, hb, hby⟩
    refine ⟨b ≫ (partialIso u A).hom, ?_, (partialIso_eq_iff b y).mpr hby⟩
    rw [map_value]
    exact ⟨b, (partialIso_eq_iff x b).mpr hb, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    rw [map_value] at hc
    obtain ⟨b, hb, hby⟩ := hc
    exact ⟨b, (partialIso_eq_iff x b).mp hb, (partialIso_eq_iff b y).mp hby.symm⟩

end Classifier

/-! ## The lifted Ω-category and dcpo -/

section Order

/-- An isomorphism of carriers preserving and reflecting the order. -/
def omegaIso {P Q : OmegaCat (rho ρ T)} (e : P.carrier ≅ Q.carrier)
    (h : ∀ ⦃W : Over T⦄ (x y : W ⟶ P.carrier),
      Q.relates (x ≫ e.hom) (y ≫ e.hom) ↔ P.relates x y) : P ≅ Q where
  hom := OmegaFunctor.ofArrow e.hom (fun _ x y hxy => (h x y).mpr hxy)
  inv := OmegaFunctor.ofArrow e.inv (fun _ x y hxy => by
    rw [← h]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hxy)
  hom_inv_id := OmegaFunctor.ext e.hom_inv_id
  inv_hom_id := OmegaFunctor.ext e.inv_hom_id

omit [MonoidalClosed (Over T)] in
@[simp] theorem omegaIso_hom_arrow {P Q : OmegaCat (rho ρ T)} (e : P.carrier ≅ Q.carrier)
    (h : ∀ ⦃W : Over T⦄ (x y : W ⟶ P.carrier),
      Q.relates (x ≫ e.hom) (y ≫ e.hom) ↔ P.relates x y) : (omegaIso e h).hom.arrow = e.hom :=
  rfl

omit [MonoidalClosed (Over T)] in
@[simp] theorem omegaIso_inv_arrow {P Q : OmegaCat (rho ρ T)} (e : P.carrier ≅ Q.carrier)
    (h : ∀ ⦃W : Over T⦄ (x y : W ⟶ P.carrier),
      Q.relates (x ≫ e.hom) (y ≫ e.hom) ↔ P.relates x y) : (omegaIso e h).inv.arrow = e.inv :=
  rfl

variable (u) in
/-- **`u* (L_S P) ≅ L_T(u* P)` as Ω-categories**: the extension order is preserved. -/
def liftOmegaIso (P : OmegaCat (rho ρ S)) :
    omegaObj u (obj (omegaLift (rho ρ S)) P) ≅ obj (omegaLift (rho ρ T)) (omegaObj u P) :=
  omegaIso (partialIso u P.carrier) fun W s t => by
    rw [relates_omegaObj, relates_iff, relates_iff]
    refine Iff.trans ?_ (forall_push (Φ := fun Z e => ∀ x : Z ⟶ P.carrier,
      e ≫ toS s = x ≫ (omegaLift (rho ρ S) P.carrier).defined →
        ∃ y : Z ⟶ P.carrier, e ≫ toS t = y ≫ (omegaLift (rho ρ S) P.carrier).defined ∧
          P.relates x y)).symm
    refine forall_congr' fun W' => forall_congr' fun k => ?_
    refine Iff.trans ?_ forall_elt.symm
    refine forall_congr' fun x => imp_congr ?_ ?_
    · rw [← toS_comp, ← Category.assoc]
      exact partialIso_eq_iff (k ≫ s) x
    · refine Iff.trans ?_ exists_elt.symm
      refine exists_congr fun y => and_congr ?_ (relates_omegaObj P x y)
      rw [← toS_comp, ← Category.assoc]
      exact partialIso_eq_iff (k ≫ t) y

@[simp] theorem liftOmegaIso_hom_arrow (P : OmegaCat (rho ρ S)) :
    (liftOmegaIso u P).hom.arrow = (partialIso u P.carrier).hom :=
  rfl

variable (u) in
/-- **`u* (D⊥) ≅ (u* D)⊥` as dcpos.** -/
def liftDcpoIso (D : Ideal.Algebra (rho ρ S)) :
    dcpoObj u (Partial.dcpo D) ≅ Partial.dcpo (dcpoObj u D) :=
  Ideal.isoOfIso (liftOmegaIso u D.A)

@[simp] theorem liftDcpoIso_hom_f (D : Ideal.Algebra (rho ρ S)) :
    (liftDcpoIso u D).hom.f = (liftOmegaIso u D.A).hom :=
  rfl

end Order

/-! ## Extension to partial values -/

section Semidecidable

theorem upS_injective {P : OmegaCat (rho ρ S)} {W : Over T}
    {V V' : W ⟶ (Upper.obj (omegaObj u P)).carrier} (h : upS u V = upS u V') : V = V' :=
  (cancel_mono (upperIso u P).inv.arrow).mp (toS_injective h)

/-- **Extension to partial values commutes with reindexing**: `u*(U⁺) = (u* U)⁺`. -/
theorem upS_plus (P : OmegaCat (rho ρ S)) {W : Over T}
    (U : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    upS u ((U ≫ plus (omegaObj u P)) ≫ Upper.comap (liftOmegaIso u P).hom) =
      upS u U ≫ plus P := by
  apply upper_ext
  intro W' k a
  rw [upS_comp, mem_upS, ← Category.assoc, Upper.mem_comap, ← Category.assoc, mem_plus,
    ← Category.assoc, upS_comp, mem_plus]
  apply locally_push_iff
  intro V d
  rw [exists_elt]
  refine exists_congr fun x => and_congr ?_ ?_
  · rw [← toS_comp, ← Category.assoc]
    exact partialIso_eq_iff (d ≫ a) x
  · rw [upS_comp, mem_upS]

end Semidecidable

/-! ## The lifted effective dcpo -/

section Observed

/-- Effectiveness into a generated observation structure is tested on generators. -/
theorem preserves_of_generated {σ' : Subobject (omega Ω T)}
    (X : ObservedDcpo (rho ρ T) σ') {P : OmegaCat (rho ρ T)}
    {G : Subobject (Upper.obj P).carrier} (f : X.dcpo.A ⟶ P)
    (hf : ∀ ⦃W : Over T⦄ (V : W ⟶ (Upper.obj P).carrier), G.Factors V →
      X.obs.Factors (V ≫ Upper.comap f))
    {W : Over T} {V : W ⟶ (Upper.obj P).carrier} (hV : (generated σ' P G).Factors V) :
    X.obs.Factors (V ≫ Upper.comap f) :=
  (ObservedPreorder.homOfGenerators ⟨X.dcpo.A, X.obs, X.isObservation⟩ G f hf).preserves V hV

variable (u) in
/-- **The lifting comparison for effective dcpos**: `u* L_S D ≅ L_T(u* D)`. -/
def liftObsIso (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    observedObj u (observed X) ≅ observed (observedObj u X) where
  hom := ⟨(liftDcpoIso u X.dcpo).hom, fun _ V hV => by
    refine preserves_of_generated (observedObj u (observed X)) (liftOmegaIso u X.dcpo.A).hom
      (fun _ V hV => ?_) hV
    obtain ⟨U, hU, rfl⟩ := (factors_plusObs V).mp hV
    change (obsT u (generated (sigma σ S) _ _)).Factors _
    rw [factors_obsT, upS_plus]
    exact Subobject.factors_of_le _ (le_generated _)
      (plus_mem_plusObs ((factors_obsT _ _).mp hU))⟩
  inv := ⟨(liftDcpoIso u X.dcpo).inv, fun _ V hV => by
    change (obsT u (generated (sigma σ S) _ _)).Factors V at hV
    rw [obsT_generated] at hV
    refine preserves_of_generated (observed (observedObj u X)) (liftOmegaIso u X.dcpo.A).inv
      (fun _ V hV => ?_) hV
    rw [factors_obsT, factors_plusObs] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    obtain ⟨U, rfl⟩ := exists_upS U
    rw [← upS_plus] at hUV
    have key : ((U ≫ plus (omegaObj u X.dcpo.A)) ≫
        Upper.comap (liftOmegaIso u X.dcpo.A).hom) ≫ Upper.comap (liftOmegaIso u X.dcpo.A).inv =
          U ≫ plus (omegaObj u X.dcpo.A) := by
      rw [Category.assoc, ← Upper.comap_comp, Iso.inv_hom_id, Upper.comap_id, Category.comp_id]
    rw [← upS_injective hUV, key]
    exact plus_mem_observed (observedObj u X) ((factors_obsT _ _).mpr hU)⟩
  hom_inv_id := ObservedDcpo.hom_ext
    (congrArg Monad.Algebra.Hom.f (liftDcpoIso u X.dcpo).hom_inv_id)
  inv_hom_id := ObservedDcpo.hom_ext
    (congrArg Monad.Algebra.Hom.f (liftDcpoIso u X.dcpo).inv_hom_id)

@[simp] theorem liftObsIso_hom_arrow (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (liftObsIso u X).hom.map.f.arrow = (partialIso u X.dcpo.A.carrier).hom :=
  rfl

@[reassoc] theorem liftObsIso_natural {X Y : ObservedDcpo (rho ρ S) (sigma σ S)} (f : X ⟶ Y) :
    observedMap u (mapObs f) ≫ (liftObsIso u Y).hom =
      (liftObsIso u X).hom ≫ mapObs (observedMap u f) := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  exact partialIso_natural f.map.f.arrow

variable (ρ σ u) in
/-- **Proposition 33.3 for lifting**: `L_S ⋙ u* ≅ u* ⋙ L_T`. -/
def liftComparison :
    (observedMonad (rho ρ S) (sigma σ S)).toFunctor ⋙ observedFunctor ρ σ u ≅
      observedFunctor ρ σ u ⋙ (observedMonad (rho ρ T) (sigma σ T)).toFunctor :=
  NatIso.ofComponents (liftObsIso u) fun f => liftObsIso_natural f

/-- The comparison commutes with the units. -/
theorem liftObsIso_eta (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    observedMap u (etaObs X) ≫ (liftObsIso u X).hom = etaObs (observedObj u X) := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  exact reindex_defined_partialIso X.dcpo.A.carrier

/-- The comparison commutes with the multiplications. -/
theorem liftObsIso_mult (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    observedMap u (multObs X) ≫ (liftObsIso u X).hom =
      (liftObsIso u (observed X)).hom ≫ mapObs (liftObsIso u X).hom ≫
        multObs (observedObj u X) := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  exact partialIso_mult X.dcpo.A.carrier

end Observed

end EffectiveDomainTheory.Slice
