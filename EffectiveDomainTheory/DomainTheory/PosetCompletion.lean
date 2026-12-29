import EffectiveDomainTheory.DomainTheory.PreorderPresentations
import EffectiveDomainTheory.DomainTheory.AdmittedUniversal
import EffectiveDomainTheory.DomainTheory.SeparatedObservations
import EffectiveDomainTheory.DomainTheory.ContinuousComparison
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Completion on internal posets (Theorem A(1), Theorem B(1))

Theorems A and B speak of the category `Pos(E)` of internal posets. The library constructs the monad
of admitted ideals and the effective-point adjunction on all internal preorders (Lemma 10.4). This
file restricts them to posets.

*Submonads of ideal completion on posets* (`PosSubmonad`). These have the closure conditions of
`IdealSubmonad`, asked for posets only. Ideal submonads on preorders restrict to them
(`IdealSubmonad.onPosets`). The admitted ideals are the largest one for which `Σ` has the
corresponding suprema, computed in `Ω` (`PosSubmonad.admitsSigmaSups_iff`,
`PosSubmonad.admitted_admitsSigmaSups`, Proposition 10.5).

*The adjunction* `F ⊣ Pt` between `Pos(E)` and effective dcpos (`posEffectivePointAdj`). Its
hom-isomorphism is an order isomorphism (`posEffectivePointHomIso`), and its monad is the monad of
admitted ideals on `Pos(E)` (`posPointMonadIso`, Theorem 18.1). Its comparison functor is
`D ↦ (Pt D, Pt(ε_D))` (`pointComparison_a_counit`).

*Retracts of free algebras* on posets are the algebras whose structure map has a left adjoint
(`IdealSubmonad.free_retract_iff_adjoint`, Proposition 11.2).

*Retracts of completions.* A retract of `F P` for a preorder `P` is a retract of `F (P_sep)`, so the
retracts of canonical completions are the same for posets (`isCanonicalRetract_iff_poset`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality
open IndexedLogic InternalLogic OmegaCat ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

open IdealSubmonad (Pos)

namespace IdealSubmonad.Pos

/-- The order on monotone maps of posets. -/
instance homPreorder {P Q : Pos ρ} : Preorder (P ⟶ Q) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_refl f.hom
  le_trans _ _ _ h k := le_trans h k

/-- The poset `P × disc A`. -/
abbrev productDiscrete (P : Pos ρ) (A : C) : Pos ρ :=
  ⟨P.obj.product (OmegaCat.discrete ρ A), OmegaCat.product_separated P.property
    fun {_ _ _} h _ => (OmegaCat.discrete_relates ..).mp h⟩

/-- The poset of the ideals of `P` in a subobject of the object of ideals. -/
abbrev ideals (P : Pos ρ) (L : Subobject (Ideal.obj P.obj).carrier) : Pos ρ :=
  ⟨(Ideal.obj P.obj).induced L.arrow, OmegaCat.induced_separated (Ideal.separated _) L.arrow⟩

/-- The poset `Σ`, with the order of `Ω`. -/
abbrev sigma (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) : Pos ρ :=
  ⟨SemidecidableUpper.sigma ρ σ, SemidecidableUpper.sigma_separated σ⟩

end IdealSubmonad.Pos

/-! ## Submonads of ideal completion on posets -/

/-- An internal, parameter-stable submonad of ideal completion on `Pos(E)`: a subobject of the
object of ideals of each poset, containing the principal ideals and closed under lower images,
slices by a parameter and unions. All conditions are stated for generalized elements. -/
structure PosSubmonad (ρ : SubobjectRepresentableBy Ω) where
  /-- The selected ideals, as a subobject of the object of ideals. -/
  locus (P : Pos ρ) : Subobject (Ideal.obj P.obj).carrier
  principal (P : Pos ρ) {Γ : C} (p : Γ ⟶ P.obj.carrier) :
    (locus P).Factors (p ≫ (Ideal.yoneda P.obj).arrow)
  lowerImage {P Q : Pos ρ} (f : P ⟶ Q) {Γ : C} (I : Γ ⟶ (Ideal.obj P.obj).carrier) :
    (locus P).Factors I → (locus Q).Factors (I ≫ (Ideal.completionFunctor.map f.hom).arrow)
  slice (P : Pos ρ) {A Γ : C} (I : Γ ⟶ (Ideal.obj P.obj).carrier) (a : Γ ⟶ A) :
    (locus P).Factors I →
      (locus (Pos.productDiscrete P A)).Factors (lift I a ≫ Scott.sliceIdeal P.obj A)
  union (P : Pos ρ) {Γ : C}
    (K : Γ ⟶ (Ideal.obj (Pos.ideals P (locus P)).obj).carrier) :
    (locus (Pos.ideals P (locus P))).Factors K →
      (locus P).Factors (K ≫ (Ideal.completionFunctor.map
        ((Ideal.obj P.obj).inductionMap (locus P).arrow)).arrow ≫ (Ideal.flatten P.obj).arrow)

/-- An ideal submonad on preorders restricts to posets. -/
def IdealSubmonad.onPosets (D : IdealSubmonad ρ) : PosSubmonad ρ where
  locus P := D.locus P.obj
  principal P _ p := D.principal P.obj p
  lowerImage f _ I := D.lowerImage f.hom I
  slice P _ _ I a := D.slice P.obj I a
  union P _ K := D.union P.obj K

namespace PosSubmonad

open SemidecidableUpper

variable (D : PosSubmonad ρ) (σ : Subobject Ω)

/-- `Σ` has the suprema of the selected ideals, computed in `Ω`: for every selected ideal `I` of
`Σ`, in every context, `∃p [I(p) ∧ i(p)]` lies in `Σ`. -/
def AdmitsSigmaSups : Prop :=
  ∀ ⦃Γ : C⦄ (I : Γ ⟶ (Ideal.obj (SemidecidableUpper.sigma ρ σ)).carrier),
    (D.locus (Pos.sigma ρ σ)).Factors I → σ.Factors (omegaSup σ I)

/-- For the restriction of an ideal submonad on preorders this is the condition of
Proposition 10.5. -/
theorem onPosets_admitsSigmaSups_iff (E : IdealSubmonad ρ) :
    E.onPosets.AdmitsSigmaSups σ ↔ E.AdmitsSigmaSups σ := by
  constructor
  · intro h Γ I
    exact h _ (Subobject.factors_comp_arrow I)
  · intro h Γ I hI
    have := h (E.restrict I hI)
    rwa [E.restrict_arrow] at this

theorem admitted_locus (P : Pos ρ) :
    (Admitted.submonad ρ σ).onPosets.locus P = Admitted.locus σ P.obj := rfl

/-- `Σ` has the suprema of admitted ideals, computed in `Ω`. -/
theorem admitted_admitsSigmaSups :
    (Admitted.submonad ρ σ).onPosets.AdmitsSigmaSups σ :=
  (onPosets_admitsSigmaSups_iff σ _).mpr (IdealSubmonad.admitted_admitsSigmaSups σ)

variable {D σ}

/-- Evaluation `(p, u) ↦ u(p)` of semidecidable upper predicates, as a map of posets. -/
def evaluationHom (σ : Subobject Ω) (P : Pos ρ) :
    Pos.productDiscrete P (SemidecidableUpper.obj σ P.obj).carrier ⟶ Pos.sigma ρ σ :=
  ObjectProperty.homMk (evaluation σ P.obj)

/-- The lower image of `I × {u}` under evaluation is a selected ideal of `Σ`. -/
theorem evaluation_mem (P : Pos ρ) {I : Γ ⟶ (Ideal.obj P.obj).carrier}
    (hI : (D.locus P).Factors I) (u : Γ ⟶ (SemidecidableUpper.obj σ P.obj).carrier) :
    (D.locus (Pos.sigma ρ σ)).Factors
      ((lift I u ≫ Scott.sliceIdeal P.obj (SemidecidableUpper.obj σ P.obj).carrier) ≫
        (Ideal.completionFunctor.map (evaluation σ P.obj)).arrow) :=
  D.lowerImage (evaluationHom σ P) _ (D.slice P I u hI)

/-- **Proposition 10.5 on posets.** A submonad for which `Σ` has the corresponding suprema,
computed in `Ω`, selects admitted ideals only. For a selected ideal `I` of `P` and a semidecidable
upper predicate `u`, the lower image of `I × {u}` under evaluation is a selected ideal of `Σ` whose
supremum in `Ω` is the pairing of `I` with `u`. -/
theorem locus_le_admitted (h : D.AdmitsSigmaSups σ) (P : Pos ρ) :
    D.locus P ≤ Admitted.locus σ P.obj := by
  rw [le_iff_holds]
  intro Γ I hI
  apply (Admitted.factors_iff σ P.obj I).mpr
  intro T e u
  have hs := h _ (evaluation_mem P (Subobject.factors_of_factors_right e hI) u)
  rw [omegaSup, Admitted.pairing_lowerImage, Admitted.pairing_slice, sliceAt_evaluation] at hs
  exact hs

/-- **Proposition 10.5 on posets**, maximality: `Σ` has the corresponding suprema, computed in `Ω`,
exactly for the submonads contained in the submonad of admitted ideals. -/
theorem admitsSigmaSups_iff :
    D.AdmitsSigmaSups σ ↔ ∀ P, D.locus P ≤ (Admitted.submonad ρ σ).onPosets.locus P := by
  constructor
  · intro h P
    rw [admitted_locus]
    exact locus_le_admitted h P
  · intro h Γ I hI
    have h' := h (Pos.sigma ρ σ)
    rw [admitted_locus] at h'
    exact Admitted.omegaSup_factors σ I (Subobject.factors_of_le I h' hI)

end PosSubmonad

/-! ## The monad on posets -/

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-- The monad on posets is locally monotone. -/
theorem posMonad_map_monotone {P Q : Pos ρ} {f g : P ⟶ Q} (h : f ≤ g) :
    D.posMonad.map f ≤ D.posMonad.map g :=
  D.map_monotone h

/-- The KZ inequality `J η_P ≤ η_{JP}` on posets. -/
theorem posMonad_kockZoeberlein (P : Pos ρ) :
    D.posMonad.map (D.posMonad.η.app P) ≤ D.posMonad.η.app (D.posMonad.obj P) :=
  D.kockZoeberlein P.obj

/-- An algebra is a retract of a free algebra on a poset precisely when its structure map has a
left adjoint (Proposition 11.2). The poset can be the algebra itself. -/
theorem free_retract_iff_adjoint (X : D.Algebra) :
    (∃ (B : Pos ρ) (s : X ⟶ D.monad.free.obj B.obj) (q : D.monad.free.obj B.obj ⟶ X),
        s ≫ q = 𝟙 X) ↔
      ∃ t : X.A ⟶ D.obj X.A, OmegaFunctor.IsAdjoint t X.a := by
  rw [← D.isSplit_iff_adjoint X]
  constructor
  · rintro ⟨B, s, q, h⟩
    exact D.isSplit_of_free_retract X s q h
  · rintro ⟨t, ht⟩
    exact ⟨⟨X.A, D.algebra_separated X⟩, t, D.supremum X, Monad.Algebra.Hom.ext ht⟩

end IdealSubmonad

/-! ## The effective-point adjunction on posets -/

variable {σ : Subobject Ω}

variable (ρ σ) in
/-- The effective completion `F P` of a poset. -/
abbrev posSemanticFree : Pos ρ ⥤ EffectiveDcpo ρ σ :=
  ObjectProperty.ι _ ⋙ semanticFree ρ σ

variable (ρ σ) in
/-- The poset `Pt D` of effective points. -/
abbrev posEffectivePoints : EffectiveDcpo ρ σ ⥤ Pos ρ :=
  ObjectProperty.lift _ (effectivePoints ρ σ) effectivePoints_separated

/-- **Theorem 18.1 on posets**: `F ⊣ Pt` between `Pos(E)` and the effective dcpos. -/
def posEffectivePointAdj (hD : IsDominance ρ σ) :
    posSemanticFree ρ σ ⊣ posEffectivePoints ρ σ :=
  (effectivePointAdj hD).restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- The hom-isomorphism of `F ⊣ Pt` on posets, an order isomorphism. -/
def posEffectivePointHomIso (hD : IsDominance ρ σ) (P : Pos ρ) (D : EffectiveDcpo ρ σ) :
    ((posSemanticFree ρ σ).obj P ⟶ D) ≃o (P ⟶ (posEffectivePoints ρ σ).obj D) where
  toFun f := ObjectProperty.homMk (effectivePointHomIso hD P.obj D f)
  invFun g := (effectivePointHomIso hD P.obj D).symm g.hom
  left_inv f := (effectivePointHomIso hD P.obj D).symm_apply_apply f
  right_inv g := ObjectProperty.hom_ext _ ((effectivePointHomIso hD P.obj D).apply_symm_apply g.hom)
  map_rel_iff' := (effectivePointHomIso hD P.obj D).map_rel_iff

/-- The unit on posets is the unit on preorders. -/
theorem posEffectivePointAdj_unit (hD : IsDominance ρ σ) (P : Pos ρ) :
    ((posEffectivePointAdj hD).unit.app P).hom = (effectivePointAdj hD).unit.app P.obj := by
  have h := (effectivePointAdj hD).map_restrictFullyFaithful_unit_app
    (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _)
    (L := posSemanticFree ρ σ) (R := posEffectivePoints ρ σ) (Iso.refl _) (Iso.refl _) P
  refine Eq.trans h ?_
  change (effectivePointAdj hD).unit.app P.obj ≫ (effectivePoints ρ σ).map (𝟙 _) ≫ 𝟙 _ = _
  rw [Category.comp_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The counit on posets is the counit on preorders, `ε_D : F Pt D → D`. -/
theorem posEffectivePointAdj_counit (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ) :
    (posEffectivePointAdj hD).counit.app D = (effectivePointAdj hD).counit.app D := by
  have h := (effectivePointAdj hD).map_restrictFullyFaithful_counit_app
    (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _)
    (L := posSemanticFree ρ σ) (R := posEffectivePoints ρ σ) (Iso.refl _) (Iso.refl _) D
  refine Eq.trans h ?_
  change 𝟙 _ ≫ (semanticFree ρ σ).map (𝟙 _) ≫ (effectivePointAdj hD).counit.app D = _
  rw [Category.id_comp, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem posEffectivePointAdj_homEquiv (hD : IsDominance ρ σ) (P : Pos ρ)
    (D : EffectiveDcpo ρ σ) :
    (posEffectivePointAdj hD).homEquiv P D = (posEffectivePointHomIso hD P D).toEquiv := by
  apply Equiv.ext
  intro f
  apply ObjectProperty.hom_ext
  have h : (effectivePointAdj hD).homEquiv P.obj D f = effectivePointHomIso hD P.obj D f := by
    rw [effectivePointAdj_homEquiv]
    rfl
  refine Eq.trans ?_ h
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact congrArg (· ≫ (effectivePoints ρ σ).map f) (posEffectivePointAdj_unit hD P)

/-- **Theorem 18.1 on posets**: the monad of `F ⊣ Pt` is the monad of admitted ideals. -/
def posPointMonadIso (hD : IsDominance ρ σ) :
    (posEffectivePointAdj hD).toMonad ≅ (Admitted.submonad ρ σ).posMonad :=
  MonadIso.mk
    (NatIso.ofComponents (fun P => ObjectProperty.isoMk _ (pointFreeIso hD P.obj)) fun {P Q} f => by
      ext
      exact (pointFreeNatIso hD).hom.naturality f.hom)
    (fun P => by
      ext
      refine Eq.trans ?_ ((pointMonadIso hD).hom.app_η P.obj)
      exact congrArg (· ≫ (pointFreeIso hD P.obj).hom) (posEffectivePointAdj_unit hD P))
    (fun P => by
      ext
      refine Eq.trans ?_ ((pointMonadIso hD).hom.app_μ P.obj)
      exact congrArg (fun e => (effectivePoints ρ σ).map e ≫ (pointFreeIso hD P.obj).hom)
        (posEffectivePointAdj_counit hD _))

/-- The structure map of the comparison algebra of `D` is `Pt(ε_D)`, along the identification of
`Pt F (Pt D)` with `J (Pt D)`. So the comparison functor of the adjunction is
`D ↦ (Pt D, Pt(ε_D))`. -/
theorem pointComparison_a_counit (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ) :
    (pointFreeIso hD ((effectivePoints ρ σ).obj D)).hom ≫ ((pointComparison hD).obj D).a =
      (effectivePoints ρ σ).map ((posEffectivePointAdj hD).counit.app D) := by
  rw [posEffectivePointAdj_counit]
  exact (pointFreeIso hD ((effectivePoints ρ σ).obj D)).hom_inv_id_assoc
    ((effectivePoints ρ σ).map ((effectivePointAdj hD).counit.app D))

/-- The retracts of the canonical completions of posets are those of the canonical completions of
preorders, since `F P ≅ F (P_sep)`. -/
theorem isCanonicalRetract_iff_poset (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ) :
    IsCanonicalRetract ρ σ D ↔ ∃ (P : Pos ρ) (s : D ⟶ (posSemanticFree ρ σ).obj P)
      (q : (posSemanticFree ρ σ).obj P ⟶ D), s ≫ q = 𝟙 D := by
  constructor
  · rintro ⟨P, s, q, h⟩
    have := isIso_semanticFree_separation (σ := σ) hD P
    refine ⟨⟨separation P, separation_separated P⟩,
      s ≫ (semanticFree ρ σ).map (separationFunctor P),
      inv ((semanticFree ρ σ).map (separationFunctor P)) ≫ q, ?_⟩
    rw [Category.assoc, IsIso.hom_inv_id_assoc, h]
  · rintro ⟨P, s, q, h⟩
    exact ⟨P.obj, s, q, h⟩

end EffectiveDomainTheory
