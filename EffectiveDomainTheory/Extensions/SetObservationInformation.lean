import EffectiveDomainTheory.DomainTheory.ObservationInformation
import EffectiveDomainTheory.Extensions.SetModel

/-!
# Observation information beyond effective points, in sets

This file works in the model in sets, which the manuscript does not use. It is an extension (see the
Extensions section of `docs/standalone-index.md`), and its numbers refer to the earlier manuscript,
*Synthetic Algorithmic Information and Randomness*.
Example 16.3 of the earlier manuscript is the case `D = Ω = 2` of `ObservationInformation`. In Set
`Σ = Ω`, so every point is effective. The identity from all Scott opens of the two-element chain to
its constant observations is sent to an isomorphism by `K`
(`SetModel.isIso_pointComparison_chainIdentity`), but it is not an isomorphism of effective dcpos
(`SetModel.not_isIso_chainIdentity`): `K` is not conservative. Example 15.4 of the manuscript shows
this in `Eff` with the discrete object `2`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points ObservedPreorder
open Upper

/-! ## Example 15.4 in Set -/

namespace SetModel

/-- In Set, the truth value `⊥` does not hold. -/
theorem not_holds_bot :
    ¬ Truth.Holds truthRepresentation.{u}
      (Truth.name truthRepresentation.{u} (⊥ : Subobject (𝟙_ (Type u)))) := by
  intro h
  have h' : (⊥ : Subobject (𝟙_ (Type u))).Factors (𝟙 _) :=
    (Truth.holds_name truthRepresentation ⊥ (𝟙 _)).mp (by rwa [Category.id_comp])
  let g := (⊥ : Subobject (𝟙_ (Type u))).factorThru (𝟙 _) h'
  exact PEmpty.elim ((Subobject.botCoeIsoInitial.hom ≫ Types.initialIso.hom) (g PUnit.unit))

/-- The two-element chain `Ω = 2` with all Scott opens as observations. -/
abbrev chainScott : EffectiveDcpo truthRepresentation.{u} sigma.{u} :=
  EffectiveDcpo.ofObservedDcpo.obj (ObservedDcpo.allScott (Truth.dcpo truthRepresentation))

/-- The two-element chain with only the constant observations. -/
abbrev chainConstant : EffectiveDcpo truthRepresentation.{u} sigma.{u} :=
  EffectiveDcpo.ofObservedDcpo.obj (ObservedDcpo.least (Truth.dcpo truthRepresentation))

/-- The effective identity from all Scott opens to the constant observations. -/
abbrev chainIdentity : chainScott.{u} ⟶ chainConstant.{u} :=
  EffectiveDcpo.ofObservedDcpo.map (ObservedDcpo.scottToLeast _)

/-- **Example 15.4**, points: every point of each structure is effective. -/
theorem chain_points :
    chainScott.{u}.A.points = ⊤ ∧ chainConstant.{u}.A.points = ⊤ :=
  ⟨points_eq_top sigma_eq_top _, points_eq_top sigma_eq_top _⟩

/-- **Example 15.4**, algebras: the effective-point algebras agree, through `K` of the
identity. -/
theorem isIso_pointComparison_chainIdentity :
    IsIso ((pointComparison dominance.{u}).map chainIdentity.{u}) :=
  isIso_pointComparison_scottToLeast dominance sigma_eq_top _

/-- **Example 15.4**, observations: the identity from the constant observations to all
Scott opens is not effective. So the two effective dcpos are not isomorphic through the
identity, although `K` identifies them. -/
theorem not_isIso_chainIdentity : ¬ IsIso chainIdentity.{u} := by
  intro h
  obtain ⟨g, _, hg⟩ := h.out
  have hmap : g.f.map = 𝟙 _ := by
    have h' := congrArg (fun k => k.f.map) hg
    exact (Category.comp_id g.f.map).symm.trans h'
  have hU := g.f.preserves (Truth.holdsPredicate truthRepresentation)
    ((factors_scottLocus _).mpr Truth.isScott_holdsPredicate)
  have e : Truth.holdsPredicate truthRepresentation.{u} ≫ comap g.f.map =
      Truth.holdsPredicate truthRepresentation := by
    rw [hmap]
    exact (congrArg (Truth.holdsPredicate truthRepresentation ≫ ·)
      (Upper.comap_id (Truth.obj truthRepresentation))).trans (Category.comp_id _)
  exact holdsPredicate_not_least (σ := sigma) _ not_holds_bot
    ((congrArg chainConstant.{u}.A.obs.Factors e).mp hU)

end SetModel

end EffectiveDomainTheory
