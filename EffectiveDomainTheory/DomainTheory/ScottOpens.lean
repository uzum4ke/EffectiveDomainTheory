import EffectiveDomainTheory.DomainTheory.CoverTrace
import EffectiveDomainTheory.DomainTheory.RoundedTraces

/-!
# The objects of Scott opens (Definition 8.9, Lemma 8.10 and (16.2))

`Sc(D)` is the subobject of `Up(D)` of the predicates inaccessible by directed suprema, with
the inclusion order. Its generalized elements at a parameter object are the Scott-open
predicates in that context, so the two trace correspondences are isomorphisms of internal
posets:

* `Sc(Idl P) ≅ Up(P)`, restriction along `y_P`, with inverse `U ↦ U†` (Lemma 8.10);
* `Sc(D_C(P)) ≅ {u ∈ Up(P) | u satisfies (16.1)}`, restriction along `η_C`, with inverse the
  unique extension `u ↦ ū` (16.2).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace Upper

/-- The object `Sc(D)` of Scott opens of an internal dcpo, ordered by inclusion. -/
abbrev scottObj (D : Ideal.Algebra ρ) : OmegaCat ρ := (obj D.A).induced (scottLocus D).arrow

/-- Maps into `Sc(D)` are the Scott-open predicates in the context of the source. -/
def scottObjHomEquiv (D : Ideal.Algebra ρ) (Γ : C) :
    (Γ ⟶ (scottObj D).carrier) ≃ {U : Γ ⟶ (obj D.A).carrier // IsScott D U} where
  toFun k := ⟨k ≫ (scottLocus D).arrow,
    (factors_scottLocus _).mp (Subobject.factors_comp_arrow k)⟩
  invFun U := (scottLocus D).factorThru U.1 ((factors_scottLocus _).mpr U.2)
  left_inv _ := (cancel_mono (scottLocus D).arrow).mp (Subobject.factorThru_arrow _ _ _)
  right_inv _ := Subtype.ext (Subobject.factorThru_arrow _ _ _)

/-- The inclusion `Sc(D) ↪ Up(D)` is Scott open in its own context. -/
theorem isScott_scottLocus (D : Ideal.Algebra ρ) : IsScott D (scottLocus D).arrow :=
  (factors_scottLocus _).mp (by
    simpa only [Category.id_comp] using
      Subobject.factors_comp_arrow (P := scottLocus D) (𝟙 (scottLocus D : C)))

variable (P : OmegaCat ρ)

variable {P} in
/-- The extension of an upper predicate to the ideal completion is Scott open. -/
theorem isScott_dagger (U : Γ ⟶ (obj P).carrier) :
    IsScott (Scott.free P) (U ≫ dagger P) := by
  change (U ≫ dagger P) ≫ comap (Ideal.completionMonad.μ.app P) =
    (U ≫ dagger P) ≫ dagger (Ideal.obj P)
  rw [Category.assoc, dagger_union, Category.assoc]

/-- Restriction along a retraction and then along its section is the identity. -/
theorem comap_comp_eq_id {A B : OmegaCat ρ} (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A) :
    comap g ≫ comap f = 𝟙 (obj A).carrier := by
  rw [← comap_comp, h, comap_id]

variable {P} in
/-- A Scott open of the ideal completion is the extension of its trace. -/
theorem IsScott.dagger_trace {U : Γ ⟶ (obj (Ideal.obj P)).carrier}
    (h : IsScott (Scott.free P) U) : U ≫ comap (Ideal.yoneda P) ≫ dagger P = U := by
  have h' : U ≫ comap (Ideal.completionMonad.μ.app P) = U ≫ dagger (Ideal.obj P) := h
  have hu := comap_comp_eq_id (Ideal.principalImage P) (Ideal.completionMonad.μ.app P)
    (Ideal.principalImage_union P)
  calc U ≫ comap (Ideal.yoneda P) ≫ dagger P
      = U ≫ dagger (Ideal.obj P) ≫ comap (Ideal.principalImage P) :=
        congrArg (U ≫ ·) (dagger_lowerImage (Ideal.yoneda P)).symm
    _ = (U ≫ dagger (Ideal.obj P)) ≫ comap (Ideal.principalImage P) :=
        (Category.assoc _ _ _).symm
    _ = (U ≫ comap (Ideal.completionMonad.μ.app P)) ≫ comap (Ideal.principalImage P) :=
        congrArg (· ≫ comap (Ideal.principalImage P)) h'.symm
    _ = U := (Category.assoc _ _ _).trans ((congrArg (U ≫ ·) hu).trans (Category.comp_id U))

/-- The upper predicates on `P` as the total subobject of `Up(P)`: `U ↦ U†` lands in the Scott
opens of `Idl P`. -/
theorem factors_daggerHom :
    (scottLocus (Scott.free P)).Factors (daggerHom P).arrow :=
  (factors_scottLocus (D := Scott.free P) (dagger P)).mpr (by
    have h := isScott_dagger (𝟙 (obj P).carrier)
    rwa [Category.id_comp] at h)

/-- The extension of upper predicates, with values in the object of Scott opens. -/
def daggerScott : obj P ⟶ scottObj (Scott.free P) :=
  OmegaCat.inducedLift (obj (Scott.free P).A) (scottLocus (Scott.free P)) (daggerHom P)
    (factors_daggerHom P)

theorem daggerScott_inclusion :
    daggerScott P ≫ (obj (Scott.free P).A).inductionMap (scottLocus (Scott.free P)).arrow =
      daggerHom P :=
  OmegaCat.inducedLift_inductionMap _ _ _ _

/-- The restriction of Scott opens of `Idl P` along `y_P`. -/
def scottTrace : scottObj (Scott.free P) ⟶ obj P :=
  (obj (Scott.free P).A).inductionMap (scottLocus (Scott.free P)).arrow ≫
    comapHom (Ideal.yoneda P)

/-- **Lemma 8.10**: `Sc(Idl P) ≅ Up(P)`, as an isomorphism of internal posets. -/
def scottTraceIso : scottObj (Scott.free P) ≅ obj P where
  hom := scottTrace P
  inv := daggerScott P
  hom_inv_id := by
    apply OmegaCat.inductionMap_cancel
    refine (Category.assoc _ _ _).trans ((congrArg (scottTrace P ≫ ·)
      (daggerScott_inclusion P)).trans ?_)
    apply OmegaFunctor.ext
    refine (Category.assoc (scottLocus (Scott.free P)).arrow (comap (Ideal.yoneda P))
      (dagger P)).trans ?_
    exact (isScott_scottLocus (Scott.free P)).dagger_trace.trans (Category.id_comp _).symm
  inv_hom_id := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ comapHom (Ideal.yoneda P))
      (daggerScott_inclusion P)).trans ?_)
    exact OmegaFunctor.ext (dagger_comap_yoneda' P)

/-- The isomorphism of Lemma 8.10 is restriction along `y_P`. -/
theorem scottTraceIso_hom_arrow : (scottTraceIso P).hom.arrow =
    (scottLocus (Scott.free P)).arrow ≫ comap (Ideal.yoneda P) := rfl

/-- The inverse of the isomorphism of Lemma 8.10 is `U ↦ U†`. -/
theorem scottTraceIso_inv_arrow :
    (scottTraceIso P).inv.arrow ≫ (scottLocus (Scott.free P)).arrow = dagger P :=
  Subobject.factorThru_arrow _ _ (factors_daggerHom P)

end Upper

namespace CoverPresentation

open Upper

variable (X : CoverPresentation ρ)

/-- The extension `u ↦ ū` as a monotone map `Up(P) → Up(D_C(P))`. -/
def traceExtHom : Upper.obj X.base ⟶ Upper.obj X.dcCat :=
  OmegaFunctor.ofArrow X.traceExt fun _ _ _ h => X.traceExt_mono h

/-- The object of upper predicates satisfying (16.1), ordered by inclusion. -/
abbrev compatibleObj : OmegaCat ρ := (Upper.obj X.base).induced X.compatible.arrow

/-- The inclusion of the compatible predicates is compatible in its own context. -/
theorem factors_compatible_arrow : X.compatible.Factors X.compatible.arrow := by
  simpa only [Category.id_comp] using
    Subobject.factors_comp_arrow (P := X.compatible) (𝟙 (X.compatible : C))

/-- **(16.2)**: `Sc(D_C(P)) ≅ {u ∈ Up(P) | u satisfies (16.1)}`, as an isomorphism of internal
posets. -/
def scottTraceIso : scottObj X.dcpo ≅ X.compatibleObj :=
  OmegaCat.inducedIsoOfInverse (P := Upper.obj X.dcCat) (Q := Upper.obj X.base)
    (scottLocus X.dcpo) X.compatible (comapHom X.unitHom) X.traceExtHom
    (X.trace_compatible (isScott_scottLocus X.dcpo))
    ((factors_scottLocus _).mpr (X.traceExt_isScott X.factors_compatible_arrow))
    ((Category.assoc _ _ _).symm.trans (X.scott_eq_traceExt (isScott_scottLocus X.dcpo)))
    ((Category.assoc _ _ _).symm.trans (X.trace_traceExt X.factors_compatible_arrow))

/-- The isomorphism (16.2) is restriction along `η_C`. -/
theorem scottTraceIso_hom_arrow : X.scottTraceIso.hom.arrow ≫ X.compatible.arrow =
    (scottLocus X.dcpo).arrow ≫ Upper.comap X.unitHom :=
  OmegaCat.inducedIsoOfInverse_hom_arrow ..

/-- The inverse of (16.2) is the unique extension `u ↦ ū`. -/
theorem scottTraceIso_inv_arrow : X.scottTraceIso.inv.arrow ≫ (scottLocus X.dcpo).arrow =
    X.compatible.arrow ≫ X.traceExt :=
  OmegaCat.inducedIsoOfInverse_inv_arrow ..

end CoverPresentation

end EffectiveDomainTheory
