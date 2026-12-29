import EffectiveDomainTheory.Realizers.RelativePresentations
import EffectiveDomainTheory.DomainTheory.EffectiveDcpos

/-!
# Proposition 26.7 for the structure maps of an effective dcpo (§§26.6–26.7)

`RelativePresentations` proves Proposition 26.7 for arbitrary objects and maps of `RT(B, A)`.
This module states its instance for the algebra structure of an effective dcpo, following the
spelled-out form of §26.7. An effective dcpo is a `T̂`-algebra (Definition 13.4): an observed
preorder `X = (D, O_D)` with a supremum map `a : Idl D → D`.

* `AlgebraCovers X`: exact-completion presentations of the carrier `D`, the actual ideal
  object `Idl D` and its iterate `Idl (Idl D)`, the observation object `O_D`, and the objects of
  upper predicates `Up D`, `Up (Idl D)` that inverse image lands in.
* `IsEffective X a`: the unit and multiplication laws of a `T̂`-algebra and preservation of the
  observations. `ofEffective` is the resulting effective dcpo and `isEffective_of` recovers the
  condition from any effective dcpo. `isEffective_iff` restates it on the underlying maps; there,
  given the unit law, preservation of the observations is the observation equation (13.3)
  `U ∘ sup = U†` on `O_D` (Theorem 13.5).
* `StructureLifts`: tracked lifts `ŷ`, `â`, `μ̂`, `T̂a` of the unit, the supremum, the
  multiplication and the lower image of the supremum, and lifts of the two sides of (13.3).
* `isEffective_iff_proofNames`: descent preserves and reflects the unit, multiplication and
  observation equations. `a` is effective iff `(â ŷ, id)` and `(â μ̂, â T̂a)` have tracked proof
  names in a proof cover of the kernel pair of the carrier cover, and the lifted sides of (13.3)
  have them in one of the kernel pair of the cover of `Up (Idl D)`.
* `isEffectiveMap_iff_proofNames`: the same for an effective map `f : D → E`. Its algebra
  equation is the lifted pair `(T̂f ; â_E, â_D ; f̂)`, and its observation component is a lift
  `ĝ : O_E → O_D` of inverse image equalizing the two evaluation maps `O_E → Up D`.
* `effectiveLiftEquiv`, `effectiveLiftEquiv_comp`, `effectiveLiftEquiv_id`: tracked lifts of
  effective maps, modulo equality after the quotient map, are exactly the effective maps, with
  their composition and identities. `effectiveLiftEquiv_transport`: conjugating a lift by
  comparisons of presentations presents the same effective map.

The ideal object is `Ideal.obj`, the actual internal object of ideals, so its universal property
is untouched. Every condition is equivalent to a condition on the interpreted maps, so it does
not depend on the selected presentations or lifts. Two presentations are compared by
`CoverOf.exists_comparison`.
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

namespace TrackedLift

variable {X Y : RealizabilityObject.{u, max u v} p} {PX : CoverOf X} {PY : CoverOf Y}

/-- **Proposition 26.7**, equations: for any lifts `l` of `f` and `l'` of `g`, and any proof cover
`E` of the kernel pair of the target cover, `f = g` iff the lifted pair has tracked proof names in
`E`. -/
theorem eq_iff_proofNames (E : ProofCover (𝟙 _) (TrackedLift.kernelRelation PY)) {f g : X ⟶ Y}
    {l l' : TrackedLift PX PY} (hl : l.interpret = f) (hl' : l'.interpret = g) :
    f = g ↔ ∃ t : PX.names ⟶ E.obj, t ≫ E.endpoint = Assembly.pairLift l.val l'.val := by
  subst hl hl'
  exact interpret_eq_iff_proofNames E l l'

end TrackedLift

/-! ### Effective dcpo structures -/

section Structure

variable (X : ObservedPreorder truthRepresentation (sigmaTruth.{u, v} p))

/-- Exact-completion presentations of the objects an effective dcpo structure on `X` uses: the
carrier `D`, the ideal object `Idl D` and its iterate, the observation object `O_D`, and the
objects `Up D` and `Up (Idl D)` of upper predicates. -/
structure AlgebraCovers where
  carrier : CoverOf X.carrier.carrier
  ideals : CoverOf (Ideal.obj X.carrier).carrier
  ideals₂ : CoverOf (Ideal.obj (Ideal.obj X.carrier)).carrier
  obs : CoverOf (X.obs : RealizabilityObject.{u, max u v} p)
  uppers : CoverOf (Upper.obj X.carrier).carrier
  idealUppers : CoverOf (Upper.obj (Ideal.obj X.carrier)).carrier

theorem AlgebraCovers.nonempty : Nonempty (AlgebraCovers X) := by
  obtain ⟨c₁⟩ := CoverOf.nonempty X.carrier.carrier
  obtain ⟨c₂⟩ := CoverOf.nonempty (Ideal.obj X.carrier).carrier
  obtain ⟨c₃⟩ := CoverOf.nonempty (Ideal.obj (Ideal.obj X.carrier)).carrier
  obtain ⟨c₄⟩ := CoverOf.nonempty (X.obs : RealizabilityObject.{u, max u v} p)
  obtain ⟨c₅⟩ := CoverOf.nonempty (Upper.obj X.carrier).carrier
  obtain ⟨c₆⟩ := CoverOf.nonempty (Upper.obj (Ideal.obj X.carrier)).carrier
  exact ⟨⟨c₁, c₂, c₃, c₄, c₅, c₆⟩⟩

/-- A candidate supremum `a : Idl D → D` makes `X` an effective dcpo (Definition 13.4): the unit
and multiplication laws of a `T̂`-algebra, and preservation of the observations. -/
def IsEffective (a : Ideal.obj X.carrier ⟶ X.carrier) : Prop :=
  Ideal.yoneda X.carrier ≫ a = 𝟙 _ ∧
    Ideal.completionMonad.μ.app X.carrier ≫ a = Ideal.completionFunctor.map a ≫ a ∧
    ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (V : T ⟶ (Upper.obj X.carrier).carrier),
      X.obs.Factors V → (Upper.daggerObs X.carrier X.obs).Factors (V ≫ Upper.comap a)

/-- The effective dcpo with carrier `X` and supremum `a`. -/
def ofEffective (a : Ideal.obj X.carrier ⟶ X.carrier) (h : IsEffective X a) :
    EffectiveDcpo truthRepresentation (sigmaTruth.{u, v} p) where
  A := X
  a := ⟨a, h.2.2⟩
  unit := ObservedPreorder.hom_ext h.1
  assoc := ObservedPreorder.hom_ext h.2.1

theorem ofEffective_A (a : Ideal.obj X.carrier ⟶ X.carrier) (h : IsEffective X a) :
    (ofEffective X a h).A = X := rfl

theorem ofEffective_a (a : Ideal.obj X.carrier ⟶ X.carrier) (h : IsEffective X a) :
    (ofEffective X a h).a.map = a := rfl

/-- Every effective dcpo satisfies the condition. -/
theorem isEffective_of (D : EffectiveDcpo truthRepresentation (sigmaTruth.{u, v} p)) :
    IsEffective D.A D.a.map :=
  ⟨congrArg ObservedPreorder.Hom.map D.unit, congrArg ObservedPreorder.Hom.map D.assoc,
    D.a.preserves⟩

/-- Definition 13.4 on the underlying maps. Given the unit law, preservation of the observations
is the observation equation (13.3), `U ∘ sup = U†` for the generic observation `U` (Theorem 13.5).
-/
theorem isEffective_iff (a : Ideal.obj X.carrier ⟶ X.carrier) :
    IsEffective X a ↔
      (Ideal.yoneda X.carrier).arrow ≫ a.arrow = 𝟙 _ ∧
      (Ideal.completionMonad.μ.app X.carrier).arrow ≫ a.arrow =
        (Ideal.completionFunctor.map a).arrow ≫ a.arrow ∧
      X.obs.arrow ≫ Upper.comap a = X.obs.arrow ≫ Upper.dagger X.carrier := by
  have hu : Ideal.yoneda X.carrier ≫ a = 𝟙 _ ↔ (Ideal.yoneda X.carrier).arrow ≫ a.arrow = 𝟙 _ :=
    ⟨fun h => congrArg OmegaFunctor.arrow h, fun h => OmegaFunctor.ext h⟩
  have hm : Ideal.completionMonad.μ.app X.carrier ≫ a = Ideal.completionFunctor.map a ≫ a ↔
      (Ideal.completionMonad.μ.app X.carrier).arrow ≫ a.arrow =
        (Ideal.completionFunctor.map a).arrow ≫ a.arrow :=
    ⟨fun h => congrArg OmegaFunctor.arrow h, fun h => OmegaFunctor.ext h⟩
  rw [IsEffective, hu, hm]
  refine and_congr_right fun hunit => and_congr_right fun _ => ⟨fun hpres => ?_, fun h => ?_⟩
  · -- effectiveness of the supremum gives `V` with `U ∘ sup = V†`; restricting along `y` gives
    -- `V = U` by the unit law and (13.2)
    obtain ⟨V, _, hV⟩ := (Upper.factors_daggerObs _).mp
      (hpres X.obs.arrow ((Subobject.factors_iff _ _).mpr ⟨𝟙 _, Category.id_comp _⟩))
    have hunit' : Ideal.yoneda X.carrier ≫ a = 𝟙 _ := OmegaFunctor.ext hunit
    have hVU : V = X.obs.arrow := by
      have h := congrArg (· ≫ Upper.comap (Ideal.yoneda X.carrier)) hV
      simp only [Category.assoc, Upper.dagger_comap_yoneda', Category.comp_id] at h
      rw [h, ← Upper.comap_comp, hunit', Upper.comap_id, Category.comp_id]
    rw [← hV, hVU]
  · intro T V hV
    obtain ⟨k, rfl⟩ : ∃ k, k ≫ X.obs.arrow = V :=
      ⟨X.obs.factorThru V hV, Subobject.factorThru_arrow _ _ _⟩
    rw [Category.assoc, h, ← Category.assoc]
    exact Upper.dagger_mem_daggerObs (Subobject.factors_comp_arrow k)

variable {X}

/-- §26.7: tracked lifts of the structure maps of a candidate supremum `a`: the unit `ŷ`, the
supremum `â`, the multiplication `μ̂`, the lower image `T̂a` of the supremum, and the two sides
`O_D → Up (Idl D)` of the observation equation (13.3). -/
structure StructureLifts (P : AlgebraCovers X) (a : Ideal.obj X.carrier ⟶ X.carrier) where
  unit : TrackedLift P.carrier P.ideals
  unit_spec : unit.interpret = (Ideal.yoneda X.carrier).arrow
  sup : TrackedLift P.ideals P.carrier
  sup_spec : sup.interpret = a.arrow
  mult : TrackedLift P.ideals₂ P.ideals
  mult_spec : mult.interpret = (Ideal.completionMonad.μ.app X.carrier).arrow
  lowerSup : TrackedLift P.ideals₂ P.ideals
  lowerSup_spec : lowerSup.interpret = (Ideal.completionFunctor.map a).arrow
  obsSup : TrackedLift P.obs P.idealUppers
  obsSup_spec : obsSup.interpret = X.obs.arrow ≫ Upper.comap a
  obsDagger : TrackedLift P.obs P.idealUppers
  obsDagger_spec : obsDagger.interpret = X.obs.arrow ≫ Upper.dagger X.carrier

/-- Every structure map lifts on its projective source through its target cover. -/
theorem StructureLifts.nonempty (P : AlgebraCovers X)
    (a : Ideal.obj X.carrier ⟶ X.carrier) : Nonempty (StructureLifts P a) := by
  obtain ⟨l₁, h₁⟩ := TrackedLift.exists_interpret_eq P.carrier P.ideals
    (Ideal.yoneda X.carrier).arrow
  obtain ⟨l₂, h₂⟩ := TrackedLift.exists_interpret_eq P.ideals P.carrier a.arrow
  obtain ⟨l₃, h₃⟩ := TrackedLift.exists_interpret_eq P.ideals₂ P.ideals
    (Ideal.completionMonad.μ.app X.carrier).arrow
  obtain ⟨l₄, h₄⟩ := TrackedLift.exists_interpret_eq P.ideals₂ P.ideals
    (Ideal.completionFunctor.map a).arrow
  obtain ⟨l₅, h₅⟩ := TrackedLift.exists_interpret_eq P.obs P.idealUppers
    (X.obs.arrow ≫ Upper.comap a)
  obtain ⟨l₆, h₆⟩ := TrackedLift.exists_interpret_eq P.obs P.idealUppers
    (X.obs.arrow ≫ Upper.dagger X.carrier)
  exact ⟨⟨l₁, h₁, l₂, h₂, l₃, h₃, l₄, h₄, l₅, h₅, l₆, h₆⟩⟩

/-- **Proposition 26.7** for the algebra structure (§26.7): descent preserves and reflects the
unit, multiplication and observation equations. A candidate supremum `a` makes `X` an effective
dcpo iff `(â ŷ, id)` and `(â μ̂, â T̂a)` have tracked proof names in a proof cover `E` of the kernel
pair of the carrier cover, and the lifted sides of (13.3) have tracked proof names in a proof cover
`E'` of the kernel pair of the cover of `Up (Idl D)`. -/
theorem isEffective_iff_proofNames {P : AlgebraCovers X}
    {a : Ideal.obj X.carrier ⟶ X.carrier} (L : StructureLifts P a)
    (E : ProofCover (𝟙 _) (TrackedLift.kernelRelation P.carrier))
    (E' : ProofCover (𝟙 _) (TrackedLift.kernelRelation P.idealUppers)) :
    IsEffective X a ↔
      (∃ t : P.carrier.names ⟶ E.obj,
        t ≫ E.endpoint = Assembly.pairLift (L.unit.val ≫ L.sup.val) (𝟙 _)) ∧
      (∃ t : P.ideals₂.names ⟶ E.obj,
        t ≫ E.endpoint =
          Assembly.pairLift (L.mult.val ≫ L.sup.val) (L.lowerSup.val ≫ L.sup.val)) ∧
      ∃ t : P.obs.names ⟶ E'.obj,
        t ≫ E'.endpoint = Assembly.pairLift L.obsSup.val L.obsDagger.val := by
  rw [isEffective_iff]
  exact and_congr
    (TrackedLift.eq_iff_proofNames E (l := L.unit.comp L.sup) (l' := TrackedLift.id P.carrier)
      (by rw [TrackedLift.interpret_comp, L.unit_spec, L.sup_spec]) TrackedLift.interpret_id)
    (and_congr
      (TrackedLift.eq_iff_proofNames E (l := L.mult.comp L.sup) (l' := L.lowerSup.comp L.sup)
        (by rw [TrackedLift.interpret_comp, L.mult_spec, L.sup_spec])
        (by rw [TrackedLift.interpret_comp, L.lowerSup_spec, L.sup_spec]))
      (TrackedLift.eq_iff_proofNames E' L.obsSup_spec L.obsDagger_spec))

/-- In particular the structure maps of every effective dcpo have these proof names, for any
presentation and any lifts. -/
theorem exists_structureProofNames (D : EffectiveDcpo truthRepresentation (sigmaTruth.{u, v} p))
    {P : AlgebraCovers D.A} (L : StructureLifts P D.a.map)
    (E : ProofCover (𝟙 _) (TrackedLift.kernelRelation P.carrier))
    (E' : ProofCover (𝟙 _) (TrackedLift.kernelRelation P.idealUppers)) :
    (∃ t : P.carrier.names ⟶ E.obj,
        t ≫ E.endpoint = Assembly.pairLift (L.unit.val ≫ L.sup.val) (𝟙 _)) ∧
      (∃ t : P.ideals₂.names ⟶ E.obj,
        t ≫ E.endpoint =
          Assembly.pairLift (L.mult.val ≫ L.sup.val) (L.lowerSup.val ≫ L.sup.val)) ∧
      ∃ t : P.obs.names ⟶ E'.obj,
        t ≫ E'.endpoint = Assembly.pairLift L.obsSup.val L.obsDagger.val :=
  (isEffective_iff_proofNames L E E').mp (isEffective_of D)

end Structure

/-! ### Effective maps -/

section Maps

variable {D E : EffectiveDcpo truthRepresentation (sigmaTruth.{u, v} p)}

variable (D E) in
/-- A monotone map of carriers is effective: it commutes with the suprema and preserves the
observations by inverse image. -/
def IsEffectiveMap (f : D.A.carrier ⟶ E.A.carrier) : Prop :=
  Ideal.completionFunctor.map f ≫ E.a.map = D.a.map ≫ f ∧
    ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (V : T ⟶ (Upper.obj E.A.carrier).carrier),
      E.A.obs.Factors V → D.A.obs.Factors (V ≫ Upper.comap f)

/-- Effective maps are exactly the monotone maps satisfying `IsEffectiveMap`. -/
def effectiveHomEquiv : (D ⟶ E) ≃ {f : D.A.carrier ⟶ E.A.carrier // IsEffectiveMap D E f} where
  toFun g := ⟨g.f.map, congrArg ObservedPreorder.Hom.map g.h, g.f.preserves⟩
  invFun f := ⟨⟨f.val, f.property.2⟩, ObservedPreorder.hom_ext f.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Effective maps are determined by their underlying arrows. -/
theorem hom_ext_arrow {f g : D ⟶ E} (h : f.f.map.arrow = g.f.map.arrow) : f = g :=
  Monad.Algebra.Hom.ext (ObservedPreorder.hom_ext (OmegaFunctor.ext h))

/-- `IsEffectiveMap` on the underlying maps: the algebra equation, and an inverse-image map
`O_E → O_D` equalizing the two evaluation maps `O_E → Up D`. -/
theorem isEffectiveMap_iff (f : D.A.carrier ⟶ E.A.carrier) :
    IsEffectiveMap D E f ↔
      (Ideal.completionFunctor.map f).arrow ≫ E.a.map.arrow = D.a.map.arrow ≫ f.arrow ∧
      ∃ g : (E.A.obs : RealizabilityObject.{u, max u v} p) ⟶ D.A.obs,
        g ≫ D.A.obs.arrow = E.A.obs.arrow ≫ Upper.comap f := by
  refine and_congr ⟨fun h => congrArg OmegaFunctor.arrow h, fun h => OmegaFunctor.ext h⟩
    ⟨fun h => ?_, ?_⟩
  · have hf := h E.A.obs.arrow ((Subobject.factors_iff _ _).mpr ⟨𝟙 _, Category.id_comp _⟩)
    exact ⟨D.A.obs.factorThru _ hf, Subobject.factorThru_arrow _ _ _⟩
  · rintro ⟨g, hg⟩ T V hV
    obtain ⟨k, rfl⟩ : ∃ k, k ≫ E.A.obs.arrow = V :=
      ⟨E.A.obs.factorThru V hV, Subobject.factorThru_arrow _ _ _⟩
    rw [Category.assoc, ← hg, ← Category.assoc]
    exact Subobject.factors_comp_arrow _

/-- §26.7: tracked lifts for a candidate effective map `f`: of `f`, of its lower image `Tf`, of
inverse image `O_E → Up D`, `V ↦ f* V`, and of the inclusion `O_D → Up D`. -/
structure MapLifts (PD : AlgebraCovers D.A) (PE : AlgebraCovers E.A)
    (f : D.A.carrier ⟶ E.A.carrier) where
  map : TrackedLift PD.carrier PE.carrier
  map_spec : map.interpret = f.arrow
  lower : TrackedLift PD.ideals PE.ideals
  lower_spec : lower.interpret = (Ideal.completionFunctor.map f).arrow
  inverseImage : TrackedLift PE.obs PD.uppers
  inverseImage_spec : inverseImage.interpret = E.A.obs.arrow ≫ Upper.comap f
  obsIncl : TrackedLift PD.obs PD.uppers
  obsIncl_spec : obsIncl.interpret = D.A.obs.arrow

theorem MapLifts.nonempty (PD : AlgebraCovers D.A) (PE : AlgebraCovers E.A)
    (f : D.A.carrier ⟶ E.A.carrier) : Nonempty (MapLifts PD PE f) := by
  obtain ⟨l₁, h₁⟩ := TrackedLift.exists_interpret_eq PD.carrier PE.carrier f.arrow
  obtain ⟨l₂, h₂⟩ := TrackedLift.exists_interpret_eq PD.ideals PE.ideals
    (Ideal.completionFunctor.map f).arrow
  obtain ⟨l₃, h₃⟩ := TrackedLift.exists_interpret_eq PE.obs PD.uppers
    (E.A.obs.arrow ≫ Upper.comap f)
  obtain ⟨l₄, h₄⟩ := TrackedLift.exists_interpret_eq PD.obs PD.uppers D.A.obs.arrow
  exact ⟨⟨l₁, h₁, l₂, h₂, l₃, h₃, l₄, h₄⟩⟩

/-- **Proposition 26.7** for effective maps (§26.7): descent preserves and reflects the algebra
equation and the observation component. `f` is effective iff `(T̂f ; â_E, â_D ; f̂)` has tracked
proof names in a proof cover `K` of the kernel pair of the cover of `E`, and some tracked lift
`ĝ : O_E → O_D` of inverse image equalizes the two evaluation maps, with tracked proof names in a
proof cover `K'` of the kernel pair of the cover of `Up D`. -/
theorem isEffectiveMap_iff_proofNames {PD : AlgebraCovers D.A}
    {PE : AlgebraCovers E.A} (LD : StructureLifts PD D.a.map)
    (LE : StructureLifts PE E.a.map) {f : D.A.carrier ⟶ E.A.carrier} (H : MapLifts PD PE f)
    (K : ProofCover (𝟙 _) (TrackedLift.kernelRelation PE.carrier))
    (K' : ProofCover (𝟙 _) (TrackedLift.kernelRelation PD.uppers)) :
    IsEffectiveMap D E f ↔
      (∃ t : PD.ideals.names ⟶ K.obj,
        t ≫ K.endpoint = Assembly.pairLift (H.lower.val ≫ LE.sup.val) (LD.sup.val ≫ H.map.val)) ∧
      ∃ (g : TrackedLift PE.obs PD.obs) (t : PE.obs.names ⟶ K'.obj),
        t ≫ K'.endpoint = Assembly.pairLift (g.val ≫ H.obsIncl.val) H.inverseImage.val := by
  rw [isEffectiveMap_iff]
  refine and_congr
    (TrackedLift.eq_iff_proofNames K (l := H.lower.comp LE.sup) (l' := LD.sup.comp H.map)
      (by rw [TrackedLift.interpret_comp, H.lower_spec, LE.sup_spec])
      (by rw [TrackedLift.interpret_comp, LD.sup_spec, H.map_spec])) ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    obtain ⟨ĝ, hĝ⟩ := TrackedLift.exists_interpret_eq PE.obs PD.obs g
    exact ⟨ĝ, (TrackedLift.eq_iff_proofNames K' (l := ĝ.comp H.obsIncl) (l' := H.inverseImage)
      (by rw [TrackedLift.interpret_comp, hĝ, H.obsIncl_spec]) H.inverseImage_spec).mp hg⟩
  · rintro ⟨ĝ, ht⟩
    exact ⟨ĝ.interpret, (TrackedLift.eq_iff_proofNames K' (l := ĝ.comp H.obsIncl)
      (l' := H.inverseImage) (by rw [TrackedLift.interpret_comp, H.obsIncl_spec])
      H.inverseImage_spec).mpr ht⟩

variable (D E) in
/-- Tracked lifts, on the carrier covers, of the underlying maps of effective maps `D → E`. -/
def EffectiveLift (PD : AlgebraCovers D.A) (PE : AlgebraCovers E.A) : Type _ :=
  {l : TrackedLift PD.carrier PE.carrier // ∃ f : D ⟶ E, l.interpret = f.f.map.arrow}

variable (D E) in
/-- Effective lifts modulo equality after the target quotient. -/
def EffectiveLift.setoid (PD : AlgebraCovers D.A) (PE : AlgebraCovers E.A) :
    Setoid (EffectiveLift D E PD PE) :=
  Setoid.comap Subtype.val (TrackedLift.setoid PD.carrier PE.carrier)

/-- The effective map a lift interprets. -/
def EffectiveLift.toHom {PD : AlgebraCovers D.A} {PE : AlgebraCovers E.A}
    (l : EffectiveLift D E PD PE) : D ⟶ E :=
  l.property.choose

theorem EffectiveLift.interpret_toHom {PD : AlgebraCovers D.A}
    {PE : AlgebraCovers E.A} (l : EffectiveLift D E PD PE) :
    l.val.interpret = l.toHom.f.map.arrow :=
  l.property.choose_spec

/-- **Proposition 26.7**, the algebra category: tracked lifts of effective maps, modulo equality
after the quotient map, are exactly the effective maps `D → E`. -/
def effectiveLiftEquiv (PD : AlgebraCovers D.A) (PE : AlgebraCovers E.A) :
    Quotient (EffectiveLift.setoid D E PD PE) ≃ (D ⟶ E) where
  toFun := Quotient.lift EffectiveLift.toHom fun l l' h => hom_ext_arrow (by
    rw [← l.interpret_toHom, ← l'.interpret_toHom]
    exact (TrackedLift.interpret_eq_iff _ _).mpr h)
  invFun f := Quotient.mk _ ⟨_, f,
    (TrackedLift.exists_interpret_eq PD.carrier PE.carrier f.f.map.arrow).choose_spec⟩
  left_inv := by
    rintro ⟨l⟩
    apply Quotient.sound
    change Assembly.quotientMap _ ≫ PE.carrier.cover = Assembly.quotientMap _ ≫ PE.carrier.cover
    rw [← TrackedLift.interpret_eq_iff, l.interpret_toHom]
    exact (TrackedLift.exists_interpret_eq PD.carrier PE.carrier _).choose_spec
  right_inv f := hom_ext_arrow ((EffectiveLift.interpret_toHom _).symm.trans
    (TrackedLift.exists_interpret_eq PD.carrier PE.carrier f.f.map.arrow).choose_spec)

variable {F : EffectiveDcpo truthRepresentation (sigmaTruth.{u, v} p)}

/-- The composite of effective lifts. -/
def EffectiveLift.comp {PD : AlgebraCovers D.A} {PE : AlgebraCovers E.A}
    {PF : AlgebraCovers F.A} (l : EffectiveLift D E PD PE) (m : EffectiveLift E F PE PF) :
    EffectiveLift D F PD PF :=
  ⟨l.val.comp m.val, l.toHom ≫ m.toHom, by
    rw [TrackedLift.interpret_comp, l.interpret_toHom, m.interpret_toHom]
    rfl⟩

/-- The identity effective lift. -/
def EffectiveLift.id (PD : AlgebraCovers D.A) : EffectiveLift D D PD PD :=
  ⟨TrackedLift.id PD.carrier, 𝟙 D, TrackedLift.interpret_id⟩

/-- Composition of lifts represents composition of effective maps. -/
theorem effectiveLiftEquiv_comp {PD : AlgebraCovers D.A} {PE : AlgebraCovers E.A}
    {PF : AlgebraCovers F.A} (l : EffectiveLift D E PD PE) (m : EffectiveLift E F PE PF) :
    effectiveLiftEquiv PD PF (Quotient.mk _ (l.comp m)) =
      effectiveLiftEquiv PD PE (Quotient.mk _ l) ≫ effectiveLiftEquiv PE PF (Quotient.mk _ m) :=
  hom_ext_arrow (by
    change (l.comp m).toHom.f.map.arrow = l.toHom.f.map.arrow ≫ m.toHom.f.map.arrow
    rw [← EffectiveLift.interpret_toHom (l.comp m), ← l.interpret_toHom, ← m.interpret_toHom]
    exact TrackedLift.interpret_comp _ _)

/-- The identity lift represents the identity. -/
theorem effectiveLiftEquiv_id (PD : AlgebraCovers D.A) :
    effectiveLiftEquiv PD PD (Quotient.mk _ (EffectiveLift.id PD)) = 𝟙 D :=
  hom_ext_arrow ((EffectiveLift.interpret_toHom _).symm.trans TrackedLift.interpret_id)

/-- §26.7, refinement: conjugating a lift by comparisons of presentations, tracked lifts of the
identity (`CoverOf.exists_comparison`), gives a lift on the other presentations. -/
def EffectiveLift.transport {PD PD' : AlgebraCovers D.A}
    {PE PE' : AlgebraCovers E.A} (cD : TrackedLift PD'.carrier PD.carrier)
    (hcD : cD.interpret = 𝟙 _) (cE : TrackedLift PE.carrier PE'.carrier)
    (hcE : cE.interpret = 𝟙 _) (l : EffectiveLift D E PD PE) : EffectiveLift D E PD' PE' :=
  ⟨cD.comp (l.val.comp cE), l.toHom, by
    rw [TrackedLift.interpret_comp, TrackedLift.interpret_comp, hcD, hcE, l.interpret_toHom,
      Category.id_comp, Category.comp_id]⟩

/-- **Proposition 26.7**, independence for the algebra category: refining the selected covers
changes the lifts but not the effective maps they present. -/
theorem effectiveLiftEquiv_transport {PD PD' : AlgebraCovers D.A}
    {PE PE' : AlgebraCovers E.A} (cD : TrackedLift PD'.carrier PD.carrier)
    (hcD : cD.interpret = 𝟙 _) (cE : TrackedLift PE.carrier PE'.carrier)
    (hcE : cE.interpret = 𝟙 _) (l : EffectiveLift D E PD PE) :
    effectiveLiftEquiv PD' PE' (Quotient.mk _ (l.transport cD hcD cE hcE)) =
      effectiveLiftEquiv PD PE (Quotient.mk _ l) :=
  hom_ext_arrow (by
    change (l.transport cD hcD cE hcE).toHom.f.map.arrow = l.toHom.f.map.arrow
    rw [← EffectiveLift.interpret_toHom (l.transport cD hcD cE hcE)]
    change (cD.comp (l.val.comp cE)).interpret = _
    rw [TrackedLift.interpret_comp, TrackedLift.interpret_comp, hcD, hcE, l.interpret_toHom,
      Category.id_comp, Category.comp_id])

end Maps

end EffectiveDomainTheory.Relative
