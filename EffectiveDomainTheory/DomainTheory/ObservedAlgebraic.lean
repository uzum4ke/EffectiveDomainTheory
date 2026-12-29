import EffectiveDomainTheory.DomainTheory.EffectiveDcpos
import EffectiveDomainTheory.OrderTheory.AlgebraicCompletion
import EffectiveDomainTheory.DomainTheory.CompactAlgebras
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Algebraic effective dcpos (§15.1: Theorems 15.1 and 15.3)

A semantic dcpo is algebraic when the canonical ideal-completion map
`c_D = sup ∘ Idl(k) : Idl K(D) → D` on its compact part is an isomorphism (§15, with the
inverse `x ↦ {k ∈ K(D) | k ≤ x}` of `AlgebraicCompletion`).

*Theorem 15.1.* In `Idl P` the compact elements are the principal ideals, and a compact ideal
is principal, so `Idl(p ↦ ↓p)` inverts `c_{Idl P}`: free algebras are algebraic. Algebraicity
is invariant under isomorphism of dcpos. Conversely, for algebraic `D`, let
`O_K = {U|K(D) | U ∈ O_D}` be the restrictions of the observations. Every Scott open is
determined by its restriction, `U(x) ⇔ ∃k ∈ K(D) [k ≤ x ∧ U(k)]`, so restriction is monic on
`O_D` with inverse `V ↦ V†` read along `D ≅ Idl K(D)`. Hence `O_K` is an observation
structure, both maps preserve the specified observations, and `(D, O_D) ≅ T̂(K(D), O_K)`.

*Theorem 15.3.* The comparison `Kl(T) → Alg(T)`, `f ↦ μ ∘ T f`, is fully faithful for any
monad (Proposition 13.6 for `T̂`, including the pointwise order). It lands in `AlgED_Σ` and is
essentially surjective there by Theorem 15.1, giving `Kl(T̂) ≃ AlgED_Σ`, locally ordered.
A Kleisli arrow is a monotone ideal-valued `m : P → Idl Q` with
`m*V(p) = ∃q [q ∈ m(p) ∧ V(q)] ∈ O_P` for `V ∈ O_Q` (15.1). No search operation or positivity
is required.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
private theorem factors_arrow {A : C} (S : Subobject A) : S.Factors S.arrow := by
  simpa only [Category.id_comp] using S.factors_comp_arrow (𝟙 _)

/-! ## Compact parts of internal dcpos -/

namespace Ideal

/-- On principal ideals the comparison `c_D` is the compact inclusion. -/
theorem yoneda_compactJoin (D : Algebra ρ) :
    yoneda (compacts D) ≫ compactJoin D = compactInclusion D := by
  have hu : yoneda D.A ≫ D.a = 𝟙 D.A := D.unit
  change yoneda (compacts D) ≫ extend (compactInclusion D ≫ yoneda D.A) ≫ D.a = _
  rw [← Category.assoc, yoneda_extend, Category.assoc, hu, Category.comp_id]

/-- For algebraic `D`, the basis ideal `{k' | k' ≤ k}` of a compact `k` is principal in
`K(D)`. -/
theorem compactInclusion_basis {D : Algebra ρ} (h : IsAlgebraic D) :
    compactInclusion D ≫ compactBasis D h.ideal = yoneda (compacts D) := by
  have : IsIso (compactJoin D) := (isAlgebraic_iff_isIso D).mp h
  apply (cancel_mono (compactJoin D)).mp
  rw [Category.assoc, h.reconstruct, Category.comp_id, yoneda_compactJoin]

section Free

variable (P : OmegaCat ρ)

/-- On a free algebra the comparison is the extension of the compact inclusion. -/
theorem compactJoin_free :
    compactJoin (completionMonad.free.obj P) =
      extend (compactInclusion (completionMonad.free.obj P)) := by
  show extend (compactInclusion (completionMonad.free.obj P) ≫ yoneda (obj P)) ≫
    extend (𝟙 (obj P)) = _
  rw [extend_assoc, Category.assoc]
  erw [yoneda_extend]
  exact congrArg extend (Category.comp_id _)

/-- `p ↦ ↓p`, corestricted to the compact part of `Idl P`: principal ideals are compact. -/
abbrev principalCompact : P ⟶ compacts (completionMonad.free.obj P) :=
  OmegaCat.inducedLift (obj P) (compactLocus (completionMonad.free.obj P)) (yoneda P)
    (by simpa only [Category.id_comp] using principal_compact P (𝟙 P.carrier))

theorem principalCompact_inclusion :
    principalCompact P ≫ compactInclusion (completionMonad.free.obj P) = yoneda P :=
  OmegaCat.inducedLift_inductionMap _ _ _ _

/-- A compact ideal is principal: `Idl(p ↦ ↓p)` sends a compact `k` to `↓k`. -/
theorem compactInclusion_principal :
    compactInclusion (completionMonad.free.obj P) ≫ completionFunctor.map (principalCompact P) =
      yoneda (compacts (completionMonad.free.obj P)) := by
  let F := completionMonad.free.obj P
  obtain ⟨S, e, he, p, hp⟩ := compact_locally_principal P _ (factors_arrow (compactLocus F))
  have hi : (compactInclusion F).arrow = (compactLocus F).arrow := rfl
  have hpe : e = p ≫ (principalCompact P).arrow := by
    apply (cancel_mono (compactLocus F).arrow).mp
    rw [hp, Category.assoc, ← hi, ← OmegaFunctor.arrow_comp, principalCompact_inclusion]
  apply OmegaFunctor.ext
  apply (cancel_epi e).mp
  calc e ≫ (compactInclusion F ≫ completionFunctor.map (principalCompact P)).arrow
      = (e ≫ (compactLocus F).arrow) ≫ (completionFunctor.map (principalCompact P)).arrow := by
        rw [OmegaFunctor.arrow_comp, hi, Category.assoc]
    _ = p ≫ (yoneda P ≫ completionFunctor.map (principalCompact P)).arrow := by
        rw [hp, OmegaFunctor.arrow_comp, Category.assoc]
    _ = p ≫ (principalCompact P ≫ yoneda (compacts F)).arrow := by
        rw [← yoneda_naturality]
    _ = e ≫ (yoneda (compacts F)).arrow := by
        rw [OmegaFunctor.arrow_comp, ← Category.assoc, ← hpe]

/-- Theorem 15.1, first half: free algebras are algebraic, with `c_{Idl P}` inverse to
`Idl(p ↦ ↓p)`. -/
theorem isAlgebraic_free : IsAlgebraic (completionMonad.free.obj P) := by
  let F := completionMonad.free.obj P
  apply (isAlgebraic_iff_isIso F).mpr
  refine ⟨⟨completionFunctor.map (principalCompact P), ?_, ?_⟩⟩
  · rw [compactJoin_free]
    change extend (compactInclusion F) ≫ extend (principalCompact P ≫ yoneda (compacts F)) = _
    rw [extend_assoc]
    change extend (compactInclusion F ≫ completionFunctor.map (principalCompact P)) = _
    rw [compactInclusion_principal, extend_yoneda]
  · rw [compactJoin_free]
    change extend (principalCompact P ≫ yoneda (compacts F)) ≫ extend (compactInclusion F) = _
    rw [extend_assoc, Category.assoc, yoneda_extend, principalCompact_inclusion, extend_yoneda]
    rfl

end Free

section Transport

variable {D E : Algebra ρ} (φ : D ≅ E)

theorem hom_inv_f : φ.hom.f ≫ φ.inv.f = 𝟙 D.A := by
  rw [← Monad.Algebra.comp_f, φ.hom_inv_id, Monad.Algebra.id_f]

theorem inv_hom_f : φ.inv.f ≫ φ.hom.f = 𝟙 E.A := by
  rw [← Monad.Algebra.comp_f, φ.inv_hom_id, Monad.Algebra.id_f]

/-- Isomorphisms of dcpos preserve compactness. -/
theorem compact_transport {x : Γ ⟶ D.A.carrier} (hx : (compactLocus D).Factors x) :
    (compactLocus E).Factors (x ≫ φ.hom.f.arrow) := by
  have hfg : φ.hom.f.arrow ≫ φ.inv.f.arrow = 𝟙 D.A.carrier := by
    rw [← OmegaFunctor.arrow_comp, hom_inv_f, OmegaFunctor.arrow_id]
  have hgf : φ.inv.f.arrow ≫ φ.hom.f.arrow = 𝟙 E.A.carrier := by
    rw [← OmegaFunctor.arrow_comp, inv_hom_f, OmegaFunctor.arrow_id]
  have hg : (completionFunctor.map φ.inv.f).arrow ≫ D.a.arrow = E.a.arrow ≫ φ.inv.f.arrow := by
    rw [← OmegaFunctor.arrow_comp, ← OmegaFunctor.arrow_comp]
    exact congrArg OmegaFunctor.arrow φ.inv.h
  apply (compact_iff ..).mpr
  apply (wayBelow_iff ..).mpr
  intro T e J hJ
  have hw := (wayBelow_iff ..).mp ((compact_iff ..).mp hx) e
    (J ≫ (completionFunctor.map φ.inv.f).arrow) (by
      have h' := φ.inv.f.map_rel hJ
      simp only [Category.assoc, hfg, Category.comp_id] at h'
      simpa only [Category.assoc, hg] using h')
  obtain ⟨S, d, _, q, hq, hxq⟩ := (mem_lowerImage ..).mp hw
  apply mem_reflect E.A d
  have h' := φ.hom.f.map_rel hxq
  simp only [Category.assoc, hgf, Category.comp_id] at h'
  exact lower E.A (by simpa only [Category.assoc] using h') hq

/-- `K(φ) : K(D) → K(E)`. -/
def compactsMap : compacts D ⟶ compacts E :=
  OmegaCat.inducedLift E.A (compactLocus E) (compactInclusion D ≫ φ.hom.f) (by
    rw [OmegaFunctor.arrow_comp]
    exact compact_transport φ (factors_arrow (compactLocus D)))

@[reassoc] theorem compactsMap_inclusion :
    compactsMap φ ≫ compactInclusion E = compactInclusion D ≫ φ.hom.f :=
  OmegaCat.inducedLift_inductionMap _ _ _ _

theorem compactsMap_comp : compactsMap φ ≫ compactsMap φ.symm = 𝟙 _ := by
  apply OmegaCat.inductionMap_cancel D.A (compactLocus D)
  change (compactsMap φ ≫ compactsMap φ.symm) ≫ compactInclusion D = 𝟙 _ ≫ compactInclusion D
  rw [Category.assoc, compactsMap_inclusion, compactsMap_inclusion_assoc, Iso.symm_hom,
    hom_inv_f, Category.comp_id, Category.id_comp]

/-- `c_E ∘ Idl K(φ) = φ ∘ c_D`. -/
theorem compactJoin_natural :
    completionFunctor.map (compactsMap φ) ≫ compactJoin E = compactJoin D ≫ φ.hom.f := by
  have hφ : extend (φ.hom.f ≫ yoneda E.A) ≫ E.a = D.a ≫ φ.hom.f := φ.hom.h
  change extend (compactsMap φ ≫ yoneda (compacts E)) ≫
      extend (compactInclusion E ≫ yoneda E.A) ≫ E.a =
    (extend (compactInclusion D ≫ yoneda D.A) ≫ D.a) ≫ φ.hom.f
  rw [← Category.assoc (extend _), extend_assoc, Category.assoc (compactsMap φ), yoneda_extend,
    ← Category.assoc (compactsMap φ), compactsMap_inclusion, Category.assoc (compactInclusion D),
    yoneda_naturality φ.hom.f, ← Category.assoc (compactInclusion D)]
  change extend ((compactInclusion D ≫ yoneda D.A) ≫ extend (φ.hom.f ≫ yoneda E.A)) ≫ E.a = _
  rw [← extend_assoc, Category.assoc, hφ, Category.assoc]

include φ in
/-- Algebraicity is invariant under isomorphism of dcpos. -/
theorem IsAlgebraic.of_iso (h : IsAlgebraic D) : IsAlgebraic E := by
  have : IsIso (compactJoin D) := (isAlgebraic_iff_isIso D).mp h
  have : IsIso φ.hom.f := ⟨⟨φ.inv.f, hom_inv_f φ, inv_hom_f φ⟩⟩
  have : IsIso (compactsMap φ) :=
    ⟨⟨compactsMap φ.symm, compactsMap_comp φ, compactsMap_comp φ.symm⟩⟩
  have : IsIso (completionFunctor.map (compactsMap φ)) :=
    Functor.map_isIso completionFunctor (compactsMap φ)
  have : IsIso (completionFunctor.map (compactsMap φ) ≫ compactJoin E) := by
    rw [compactJoin_natural]
    infer_instance
  exact (isAlgebraic_iff_isIso E).mpr
    (IsIso.of_isIso_comp_left (completionFunctor.map (compactsMap φ)) (compactJoin E))

end Transport

end Ideal

open Upper

/-! ## The observed compact part -/

namespace EffectiveDcpo

variable (D : EffectiveDcpo ρ σ)

/-- Restriction `U ↦ U|K(D)` of upper predicates to the compact part. -/
abbrev compactRestrict :
    (Upper.obj D.A.carrier).carrier ⟶ (Upper.obj (Ideal.compacts (dcpo D))).carrier :=
  comap (Ideal.compactInclusion (dcpo D))

/-- `O_K = {U|K(D) | U ∈ O_D}`: the restrictions of the observations of `D`. -/
def compactObs : Subobject (Upper.obj (Ideal.compacts (dcpo D))).carrier :=
  (Subobject.«exists» (compactRestrict D)).obj D.A.obs

theorem restrict_mem_compactObs {U : Γ ⟶ (Upper.obj D.A.carrier).carrier}
    (hU : D.A.obs.Factors U) : (compactObs D).Factors (U ≫ compactRestrict D) :=
  (holds_exists ..).mpr (Locally.here ⟨U, (Category.id_comp _).symm, hU⟩)

variable {D} (h : Ideal.IsAlgebraic (dcpo D))

/-- `V ↦ V†`, read along `D ≅ Idl K(D)`: `x ↦ ∃k ∈ K(D) [k ≤ x ∧ V(k)]`. -/
abbrev compactExtend :
    (Upper.obj (Ideal.compacts (dcpo D))).carrier ⟶ (Upper.obj D.A.carrier).carrier :=
  dagger (Ideal.compacts (dcpo D)) ≫ comap (Ideal.compactBasis (dcpo D) h.ideal)

theorem compactExtend_restrict : compactExtend h ≫ compactRestrict D = 𝟙 _ := by
  rw [Category.assoc, ← comap_comp, Ideal.compactInclusion_basis h, dagger_comap_yoneda]

/-- A Scott open is determined by its restriction to the compact part:
`U(x) ⇔ ∃k ∈ K(D) [k ≤ x ∧ U(k)]`. -/
theorem restrict_compactExtend {U : Γ ⟶ (Upper.obj D.A.carrier).carrier}
    (hU : IsScott (dcpo D) U) : U ≫ compactRestrict D ≫ compactExtend h = U := by
  have hj : U ≫ comap (Ideal.compactJoin (dcpo D)) =
      (U ≫ compactRestrict D) ≫ dagger (Ideal.compacts (dcpo D)) := by
    change U ≫ comap (Ideal.completionFunctor.map (Ideal.compactInclusion (dcpo D)) ≫
      (dcpo D).a) = _
    rw [comap_comp, ← Category.assoc, hU, Category.assoc, dagger_lowerImage, ← Category.assoc]
  calc U ≫ compactRestrict D ≫ compactExtend h
      = ((U ≫ compactRestrict D) ≫ dagger (Ideal.compacts (dcpo D))) ≫
          comap (Ideal.compactBasis (dcpo D) h.ideal) := by
        simp only [Category.assoc]
    _ = U ≫ comap (Ideal.compactBasis (dcpo D) h.ideal ≫ Ideal.compactJoin (dcpo D)) := by
        rw [← hj, Category.assoc, ← comap_comp]
    _ = U := by rw [h.reconstruct, comap_id, Category.comp_id]

/-- `V ∈ O_K ⇔ V^ext ∈ O_D`: restriction is a bijection from `O_D` onto `O_K`. -/
theorem factors_compactObs_iff {V : Γ ⟶ (Upper.obj (Ideal.compacts (dcpo D))).carrier} :
    (compactObs D).Factors V ↔ D.A.obs.Factors (V ≫ compactExtend h) := by
  constructor
  · intro hV
    obtain ⟨_, e, _, U, hU, hO⟩ := (holds_exists ..).mp hV
    apply holds_of_cover e
    rw [← Category.assoc, ← hU, Category.assoc, restrict_compactExtend h (scott D hO)]
    exact hO
  · intro hV
    have := restrict_mem_compactObs D hV
    rwa [Category.assoc, compactExtend_restrict, Category.comp_id] at this

include h in
/-- The restrictions form an observation structure on `K(D)`: restriction preserves the
defining operations and identifies the two families. -/
theorem compactObs_isObservation :
    IsObservationStructure σ (Ideal.compacts (dcpo D)) (compactObs D) where
  constant j s := by
    have e : Upper.constant (Ideal.compacts (dcpo D)) ≫ compactExtend h =
        Upper.constant D.A.carrier := by
      rw [← Category.assoc, constant_dagger, constant_comap]
    apply (holds_globalFamily ..).mpr
    apply (factors_compactObs_iff h).mpr
    rw [Category.assoc, Category.assoc, e]
    exact (holds_globalFamily ..).mp (D.A.isObservation.constant j s)
  top j := by
    have e : Upper.top (Ideal.compacts (dcpo D)) ≫ compactExtend h = Upper.top D.A.carrier := by
      rw [← Category.assoc, top_dagger, top_comap]
    apply (holds_globalFamily ..).mpr
    apply (factors_compactObs_iff h).mpr
    rw [Category.assoc, e]
    exact (holds_globalFamily ..).mp (D.A.isObservation.top j)
  meet j U V hU hV := by
    have hU' := (factors_compactObs_iff h).mp ((holds_globalFamily ..).mp hU)
    have hV' := (factors_compactObs_iff h).mp ((holds_globalFamily ..).mp hV)
    have hm := (holds_globalFamily ..).mp (D.A.isObservation.meet j
      ((holds_globalFamily ..).mpr hU') ((holds_globalFamily ..).mpr hV'))
    have e : (lift U V ≫ Upper.meet _) ≫ dagger _ ≫ comap (Ideal.compactBasis (dcpo D) h.ideal) =
        lift (U ≫ compactExtend h) (V ≫ compactExtend h) ≫ Upper.meet D.A.carrier := by
      rw [← Category.assoc, meet_dagger, meet_comap, Category.assoc U, Category.assoc V]
    apply (holds_globalFamily ..).mpr
    apply (factors_compactObs_iff h).mpr
    rw [e]
    exact hm
  union j S hS ho := by
    have mem : ∀ ⦃T' : C⦄ (e : T' ⟶ _) (V : T' ⟶ (Upper.obj (Ideal.compacts (dcpo D))).carrier),
        Family.Holds S V e → D.A.obs.Factors (V ≫ compactExtend h) :=
      fun _ e V hV => (factors_compactObs_iff h).mp ((holds_globalFamily ..).mp (hS e V hV))
    have hS' : ∀ ⦃T' : C⦄ (e : T' ⟶ _) (U : T' ⟶ (Upper.obj D.A.carrier).carrier),
        Family.Holds (Family.image (compactExtend h) S) U e →
          Family.Holds (globalFamily D.A.obs) U (e ≫ j) := by
      intro T' e U hU
      obtain ⟨_, d, _, V, hV, hSV⟩ := (Family.holds_image ..).mp hU
      rw [holds_globalFamily]
      exact holds_of_cover d (by rw [← hV]; exact mem _ _ hSV)
    have hu := (holds_globalFamily ..).mp (D.A.isObservation.union j _ hS' (ho.image _))
    have e : Upper.union _ S ≫ dagger _ ≫ comap (Ideal.compactBasis (dcpo D) h.ideal) =
        Upper.union D.A.carrier (Family.image (compactExtend h) S) := by
      rw [← Category.assoc, union_dagger, union_comap, ← Family.image_comp]
    apply (holds_globalFamily ..).mpr
    apply (factors_compactObs_iff h).mpr
    rw [e]
    exact hu

/-- The observed compact part `(K(D), O_K)`. -/
abbrev compactPart : ObservedPreorder ρ σ :=
  ⟨Ideal.compacts (dcpo D), compactObs D, compactObs_isObservation h⟩

/-- The compact inclusion, effective by definition of `O_K`. -/
def compactInclusionHom : compactPart h ⟶ D.A :=
  ⟨Ideal.compactInclusion (dcpo D), fun _ _ hU => restrict_mem_compactObs D hU⟩

/-- The basis map `x ↦ {k ∈ K(D) | k ≤ x}` preserves observations: `V†(basis x) ⇔ V^ext(x)`. -/
def compactBasisHom : D.A ⟶ (ObservedPreorder.completionMonad.free.obj (compactPart h)).A :=
  ⟨Ideal.compactBasis (dcpo D) h.ideal, fun _ W hW => by
    obtain ⟨V, hV, rfl⟩ := (factors_daggerObs _).mp hW
    rw [Category.assoc]
    exact (factors_compactObs_iff h).mp hV⟩

/-- The free extension `T̂(K(D), O_K) → D` of the compact inclusion, `I ↦ sup I`. -/
def compactJoinHom : ObservedPreorder.completionMonad.free.obj (compactPart h) ⟶ D :=
  (freeExtension (compactPart h) D).symm (compactInclusionHom h)

theorem compactJoinHom_map : (compactJoinHom h).f.map = Ideal.compactJoin (dcpo D) :=
  freeExtension_symm_map _ _ _

/-- Theorem 15.1: an algebraic effective dcpo is the free completion of its observed compact
part, `(D, O_D) ≅ T̂(K(D), O_K)`. -/
def algebraicIso : ObservedPreorder.completionMonad.free.obj (compactPart h) ≅ D :=
  have : IsIso ((Monad.forget _).map (compactJoinHom h)) :=
    ⟨⟨compactBasisHom h,
      ObservedPreorder.hom_ext (by
        rw [ObservedPreorder.comp_map, Monad.forget_map, compactJoinHom_map]
        exact (Ideal.compactCompletionIso (dcpo D) h).hom_inv_id),
      ObservedPreorder.hom_ext (by
        rw [ObservedPreorder.comp_map, Monad.forget_map, compactJoinHom_map]
        exact h.reconstruct)⟩⟩
  have : IsIso (compactJoinHom h) := isIso_of_reflects_iso _ (Monad.forget _)
  asIso (compactJoinHom h)

@[simp] theorem algebraicIso_hom_map :
    (algebraicIso h).hom.f.map = Ideal.compactJoin (dcpo D) :=
  compactJoinHom_map h

variable (X : ObservedPreorder ρ σ)

/-- Free effective dcpos are algebraic. -/
theorem isAlgebraic_free :
    Ideal.IsAlgebraic (dcpo (ObservedPreorder.completionMonad.free.obj X)) :=
  Ideal.isAlgebraic_free X.carrier

/-- Theorem 15.1 (algebraic recognition): an effective dcpo is algebraic if and only if it is
isomorphic to a free `T̂`-algebra. -/
theorem isAlgebraic_iff_free (D : EffectiveDcpo ρ σ) :
    Ideal.IsAlgebraic (dcpo D) ↔
      ∃ X : ObservedPreorder ρ σ, Nonempty (ObservedPreorder.completionMonad.free.obj X ≅ D) :=
  ⟨fun h => ⟨compactPart h, ⟨algebraicIso h⟩⟩,
    fun ⟨X, ⟨φ⟩⟩ => Ideal.IsAlgebraic.of_iso (toDcpo.mapIso φ) (isAlgebraic_free X)⟩

end EffectiveDcpo

/-! ## Kleisli arrows as maps of free algebras -/

section KleisliComparison

variable {𝒜 : Type*} [Category 𝒜] (T : Monad 𝒜)

/-- The comparison `Kl(T) → Alg(T)`: `P ↦ T P` and `f ↦ f♯ = μ ∘ T f`. -/
def kleisliComparison : Kleisli T ⥤ T.Algebra where
  obj X := T.free.obj X.of
  map {X Y} f :=
    { f := T.map f.of ≫ T.μ.app Y.of
      h := by
        change T.map (T.map f.of ≫ T.μ.app Y.of) ≫ T.μ.app Y.of =
          T.μ.app X.of ≫ T.map f.of ≫ T.μ.app Y.of
        rw [Functor.map_comp, Category.assoc, T.assoc, T.mu_naturality_assoc] }
  map_id X := Monad.Algebra.Hom.ext (T.right_unit X.of)
  map_comp {X Y Z} f g := by
    apply Monad.Algebra.Hom.ext
    change T.map (f.of ≫ T.map g.of ≫ T.μ.app Z.of) ≫ T.μ.app Z.of =
      (T.map f.of ≫ T.μ.app Y.of) ≫ T.map g.of ≫ T.μ.app Z.of
    simp only [Functor.map_comp, Category.assoc, T.assoc, T.mu_naturality_assoc]

/-- The comparison acts on arrows by the free-algebra hom equivalence. -/
theorem kleisliComparison_map {X Y : Kleisli T} (f : X ⟶ Y) :
    (kleisliComparison T).map f = (T.adj.homEquiv X.of (T.free.obj Y.of)).symm f.of := by
  apply Monad.Algebra.Hom.ext
  dsimp only [Monad.adj]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The comparison is fully faithful. -/
def kleisliComparisonFullyFaithful : (kleisliComparison T).FullyFaithful where
  preimage {X Y} g := ⟨T.adj.homEquiv X.of (T.free.obj Y.of) g⟩
  map_preimage g := by
    rw [kleisliComparison_map]
    exact Equiv.symm_apply_apply _ _
  preimage_map f := Kleisli.hom_ext (by
    rw [kleisliComparison_map]
    exact Equiv.apply_symm_apply _ _)

instance : (kleisliComparison T).Full := (kleisliComparisonFullyFaithful T).full
instance : (kleisliComparison T).Faithful := (kleisliComparisonFullyFaithful T).faithful

end KleisliComparison

/-! ## Theorem 15.3 -/

variable (ρ σ) in
/-- The Kleisli category `Kl(T̂)` of the observed ideal completion. -/
abbrev ObservedKleisli := Kleisli (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ))

instance {A B : ObservedKleisli ρ σ} : Preorder (A ⟶ B) where
  le f g := f.of ≤ g.of
  le_refl f := le_refl f.of
  le_trans _ _ _ h k := le_trans h k

variable (ρ σ) in
/-- `AlgED_Σ`: effective dcpos whose underlying dcpo is algebraic. -/
abbrev AlgebraicEffectiveDcpo :=
  ObjectProperty.FullSubcategory fun D : EffectiveDcpo ρ σ =>
    Ideal.IsAlgebraic (EffectiveDcpo.dcpo D)

instance {A B : AlgebraicEffectiveDcpo ρ σ} : Preorder (A ⟶ B) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_refl f.hom
  le_trans _ _ _ h k := le_trans h k

/-- `Kl(T̂) → AlgED_Σ`, sending `(P, O_P)` to `(Idl P, O_P†)`. -/
abbrev kleisliToAlgebraic : ObservedKleisli ρ σ ⥤ AlgebraicEffectiveDcpo ρ σ :=
  ObjectProperty.lift _ (kleisliComparison _) fun X => EffectiveDcpo.isAlgebraic_free X.of

/-- The comparison into `AlgED_Σ` is fully faithful (Proposition 13.6). -/
def kleisliToAlgebraicFullyFaithful : (kleisliToAlgebraic (ρ := ρ) (σ := σ)).FullyFaithful where
  preimage g := (kleisliComparisonFullyFaithful _).preimage g.hom
  map_preimage g := ObjectProperty.hom_ext _ ((kleisliComparisonFullyFaithful _).map_preimage g.hom)
  preimage_map f := (kleisliComparisonFullyFaithful _).preimage_map f

instance : (kleisliToAlgebraic (ρ := ρ) (σ := σ)).EssSurj where
  mem_essImage D := ⟨Kleisli.mk _ (EffectiveDcpo.compactPart D.property),
    ⟨ObjectProperty.isoMk _ (EffectiveDcpo.algebraicIso D.property)⟩⟩

/-- Theorem 15.3 (algebraic presentation equivalence): `Kl(T̂) ≃ AlgED_Σ`. Its inverse sends
an algebraic `D` to its observed compact part `(K(D), O_D|K(D))`. -/
def algebraicEquiv : ObservedKleisli ρ σ ≌ AlgebraicEffectiveDcpo ρ σ := by
  letI : (kleisliToAlgebraic (ρ := ρ) (σ := σ)).IsEquivalence :=
    ⟨kleisliToAlgebraicFullyFaithful.faithful, kleisliToAlgebraicFullyFaithful.full,
      inferInstance⟩
  exact kleisliToAlgebraic.asEquivalence

/-- Theorem 15.3: the equivalence is locally ordered (Proposition 13.6). -/
theorem kleisliToAlgebraic_order {A B : ObservedKleisli ρ σ} (f g : A ⟶ B) :
    kleisliToAlgebraic.map f ≤ kleisliToAlgebraic.map g ↔ f ≤ g := by
  change (kleisliComparison _).map f ≤ (kleisliComparison _).map g ↔ f.of ≤ g.of
  rw [kleisliComparison_map, kleisliComparison_map]
  exact (EffectiveDcpo.freeExtension A.of
    (ObservedPreorder.completionMonad.free.obj B.of)).symm.le_iff_le

/-- (15.1): a monotone ideal-valued `m : P → Idl Q` is effective `(P, O_P) → T̂(Q, O_Q)` exactly
when `m*V` lies in `O_P` for every `V ∈ O_Q`, ... -/
theorem kleisli_preserves_iff {X Y : ObservedPreorder ρ σ} (m : X.carrier ⟶ Ideal.obj Y.carrier) :
    (∀ ⦃T : C⦄ (W : T ⟶ (Upper.obj (Ideal.obj Y.carrier)).carrier),
        (daggerObs Y.carrier Y.obs).Factors W → X.obs.Factors (W ≫ comap m)) ↔
      ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj Y.carrier).carrier),
        Y.obs.Factors V → X.obs.Factors ((V ≫ dagger Y.carrier) ≫ comap m) :=
  ⟨fun h _ _ hV => h _ (dagger_mem_daggerObs hV), fun h _ W hW => by
    obtain ⟨V, hV, rfl⟩ := (factors_daggerObs _).mp hW
    exact h _ hV⟩

/-- ... where `m*V(p) ⇔ ∃q [q ∈ m(p) ∧ V(q)]`. -/
theorem mem_kleisliObs {P Q : OmegaCat ρ} (m : P ⟶ Ideal.obj Q) (p : Γ ⟶ P.carrier)
    (V : Γ ⟶ (Upper.obj Q).carrier) :
    Upper.Mem P p ((V ≫ dagger Q) ≫ comap m) ↔ Locally Γ (fun T e =>
      ∃ q : T ⟶ Q.carrier, Ideal.Mem Q q (e ≫ p ≫ m.arrow) ∧ Upper.Mem Q q (e ≫ V)) := by
  rw [mem_comap, mem_dagger]

end EffectiveDomainTheory
