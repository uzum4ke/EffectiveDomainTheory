import EffectiveDomainTheory.ObservationComparison
import EffectiveDomainTheory.EffectiveLimits
import EffectiveDomainTheory.ScottTruth
import EffectiveDomainTheory.SetModel

/-!
# Observation information beyond effective points (Example 16.3)

An internal dcpo `D` can carry several observation structures. Two of them are always
available: the least one, `clΣ(∅)`, and all Scott opens, `Sc(D)` (Proposition 15.5). Both
give effective dcpos (Theorem 14.5). The identity `(D, Sc(D)) → (D, clΣ(∅))` is effective.

When every predicate is admissible (`Σ = Ω`, as in Set), every point of every observed
preorder is effective. So `PtΣ` sends this identity to the identity of `D`, and `K` sends
it to an isomorphism of `JΣ`-algebras.

The reverse identity is effective only if every Scott open is a least observation. The least
observation structure is fixed by inverse image along any monotone endomap `f`: the
predicates with `f* U = U` contain the constants and are closed under meets and unions,
since `f*` preserves them. On the two-element chain `Ω` take `f = ⊥` constant. The Scott
open `{p | p}` would then satisfy `p ⇔ ⊥`. In Set this fails at `p = ⊤`. Thus `K` is not
conservative: effective points alone do not recover the observation structure.

In Set, where `Σ = Ω = 2` and `JΣ = Idl`, the two-element chain is the truth-value dcpo
`Ω` (Theorem 8.4).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Predicates fixed by an inverse image -/

namespace Upper

/-- The upper predicates fixed by inverse image along a monotone endomap. -/
def fixedLocus {P : OmegaCat ρ} (f : P ⟶ P) : Subobject (obj P).carrier :=
  equalizerSubobject (comap f) (𝟙 _)

theorem factors_fixedLocus {P : OmegaCat ρ} (f : P ⟶ P) (U : Γ ⟶ (obj P).carrier) :
    (fixedLocus f).Factors U ↔ U ≫ comap f = U := by
  rw [fixedLocus, equalizerSubobject_factors_iff, Category.comp_id]

/-- Inverse image along a monotone endomap fixes the constants and `⊤`, and preserves meets
and unions. So the predicates it fixes form an observation structure. -/
theorem fixedLocus_isObservation {P : OmegaCat ρ} (f : P ⟶ P) :
    IsObservationStructure σ P (fixedLocus f) where
  constant j s := (holds_globalFamily ..).mpr ((factors_fixedLocus ..).mpr (by
    rw [Category.assoc, Category.assoc, constant_comap]))
  top j := (holds_globalFamily ..).mpr ((factors_fixedLocus ..).mpr (by
    rw [Category.assoc, top_comap]))
  meet j U V hU hV := (holds_globalFamily ..).mpr ((factors_fixedLocus ..).mpr (by
    rw [meet_comap, (factors_fixedLocus ..).mp ((holds_globalFamily ..).mp hU),
      (factors_fixedLocus ..).mp ((holds_globalFamily ..).mp hV)]))
  union j S hS _ := by
    have mem : ∀ ⦃T' : C⦄ (e : T' ⟶ _) (W : T' ⟶ (obj P).carrier),
        Family.Holds S W e → W ≫ comap f = W :=
      fun _ e W h => (factors_fixedLocus ..).mp ((holds_globalFamily ..).mp (hS e W h))
    have hfix : Family.image (comap f) S = S := by
      apply Matrix.eq_of_pairs
      intro T' W t
      change Family.Holds _ W t ↔ Family.Holds S W t
      rw [Family.holds_image]
      constructor
      · rintro ⟨_, d, _, a, ha, hSa⟩
        rw [mem _ _ hSa] at ha
        exact Family.reflect d (by rw [← ha]; exact hSa)
      · intro h
        exact Locally.here ⟨W, by rw [mem _ _ h, Category.id_comp],
          by rwa [Category.id_comp]⟩
    exact (holds_globalFamily ..).mpr ((factors_fixedLocus ..).mpr (by rw [union_comap, hfix]))

/-- Every observation structure contains `⊤`. -/
theorem topGenerator_le {P : OmegaCat ρ} {O : Subobject (obj P).carrier}
    (hO : IsObservationStructure σ P O) : topGenerator P ≤ O := by
  apply le_iff_holds.mpr
  intro T U hU
  rw [factors_topGenerator.mp hU]
  exact (holds_globalFamily ..).mp (hO.top (toUnit T))

end Upper

open Upper

/-! ## Least observations and all Scott opens -/

namespace ObservedDcpo

/-- `D` observed only by the least observation structure `clΣ(∅)`. Every observation
structure contains `⊤`, so `clΣ(∅) = clΣ({⊤})`. -/
abbrev least (D : Ideal.Algebra ρ) : ObservedDcpo ρ σ :=
  ofGenerators D (topGenerator _) fun _ U hU => by
    rw [factors_topGenerator.mp hU]
    exact isScott_top

/-- `D` observed by all its Scott opens `Sc(D)`. -/
abbrev allScott (D : Ideal.Algebra ρ) : ObservedDcpo ρ σ where
  dcpo := D
  obs := scottLocus D
  isObservation := scottLocus_isObservation D
  scott _ U hU := (factors_scottLocus U).mp hU

/-- The identity `(D, Sc(D)) → (D, clΣ(∅))` is effective. -/
def scottToLeast (D : Ideal.Algebra ρ) : allScott (σ := σ) D ⟶ least D :=
  ⟨𝟙 D, fun _ V hV => by
    rw [Monad.Algebra.id_f, comap_id, Category.comp_id]
    exact (factors_scottLocus V).mpr ((least (σ := σ) D).scott V hV)⟩

/-- Every least observation is fixed by inverse image along every monotone endomap. -/
theorem least_obs_fixed (D : Ideal.Algebra ρ) (f : D.A ⟶ D.A) {U : Γ ⟶ (obj D.A).carrier}
    (hU : (least (σ := σ) D).obs.Factors U) : U ≫ comap f = U :=
  (factors_fixedLocus f U).mp (Subobject.factors_of_le U
    (generated_le (fixedLocus_isObservation (σ := σ) f)
      (topGenerator_le (σ := σ) (fixedLocus_isObservation (σ := σ) f))) hU)

end ObservedDcpo

/-! ## When every predicate is admissible -/

/-- If `Σ = Ω`, every point of an observed preorder is effective. -/
theorem points_eq_top (hσ : σ = ⊤) (X : ObservedPreorder ρ σ) : X.points = ⊤ := by
  subst hσ
  apply eq_top_iff.mpr
  apply le_iff_holds.mpr
  intro T x _
  apply (factors_points_iff x).mpr
  intro T' e U _
  exact (admissible_iff_factor ρ ⊤ _).mpr
    ⟨(⊤ : Subobject Ω).factorThru _ (Subobject.top_factors _), Subobject.factorThru_arrow _ _ _⟩

/-- `PtΣ` inverts a map with an inverse on carriers, when every point of the source is
effective. -/
theorem isIso_ptFunctor_map {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) (g : Y.carrier ⟶ X.carrier)
    (hfg : f.map ≫ g = 𝟙 _) (hgf : g ≫ f.map = 𝟙 _) (hX : X.points = ⊤) :
    IsIso (ptFunctor.map f) := by
  have hfac : X.points.Factors (Y.points.arrow ≫ g.arrow) := by
    rw [hX]
    exact Subobject.top_factors _
  have hfg' : f.map.arrow ≫ g.arrow = 𝟙 _ := by
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id] using
      congrArg OmegaFunctor.arrow hfg
  have hgf' : g.arrow ≫ f.map.arrow = 𝟙 _ := by
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id] using
      congrArg OmegaFunctor.arrow hgf
  refine ⟨⟨OmegaFunctor.ofArrow (X.points.factorThru _ hfac) (by
    intro T x y h
    apply (OmegaCat.induced_relates _ _ _ _).mpr
    have h' := g.map_rel ((OmegaCat.induced_relates _ _ _ _).mp h)
    simpa only [Category.assoc, Subobject.factorThru_arrow] using h'), ?_, ?_⟩⟩
  · apply OmegaFunctor.ext
    apply (cancel_mono X.points.arrow).mp
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, ptFunctor_map_arrow,
      Category.assoc, Subobject.factorThru_arrow, pointsFunctor_map_arrow_assoc, hfg',
      Category.comp_id, Category.id_comp]
  · apply OmegaFunctor.ext
    apply (cancel_mono Y.points.arrow).mp
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, ptFunctor_map_arrow,
      Category.assoc, Category.id_comp]
    rw [Subobject.factorThru_arrow, ← Category.assoc, Subobject.factorThru_arrow,
      Category.assoc, hgf', Category.comp_id]

/-- If `Σ = Ω`, `K` inverts the identity `(D, Sc(D)) → (D, clΣ(∅))`. -/
theorem isIso_pointComparison_scottToLeast (hD : IsDominance ρ σ) (hσ : σ = ⊤)
    (D : Ideal.Algebra ρ) :
    IsIso ((pointComparison hD).map
      (EffectiveDcpo.ofObservedDcpo.map (ObservedDcpo.scottToLeast (σ := σ) D))) := by
  have : IsIso ((Monad.forget _).map ((pointComparison hD).map
      (EffectiveDcpo.ofObservedDcpo.map (ObservedDcpo.scottToLeast (σ := σ) D)))) :=
    isIso_ptFunctor_map (EffectiveDcpo.ofObservedDcpo.map (ObservedDcpo.scottToLeast D)).f
      (𝟙 D.A) (Category.id_comp (𝟙 _)) (Category.id_comp (𝟙 _)) (points_eq_top hσ _)
  exact isIso_of_reflects_iso _ (Monad.forget _)

/-! ## The truth-value chain -/

namespace Truth

variable (ρ)

/-- The upper predicate `{p | p}` on `Ω`, the upper set of `⊤`. -/
def holdsPredicate : 𝟙_ C ⟶ (Upper.obj (Truth.obj ρ)).carrier :=
  Truth.top ρ ≫ Upper.principal (Truth.obj ρ)

variable {ρ}

theorem holds_top (e : Γ ⟶ 𝟙_ C) : Truth.Holds ρ (e ≫ Truth.top ρ) :=
  (holds_name ρ ⊤ e).mpr (Subobject.top_factors e)

theorem mem_holdsPredicate (p : Γ ⟶ Ω) (e : Γ ⟶ 𝟙_ C) :
    Upper.Mem (Truth.obj ρ) p (e ≫ holdsPredicate ρ) ↔ Truth.Holds ρ p := by
  rw [holdsPredicate, ← Category.assoc, Upper.mem_principal, Truth.relates_iff]
  constructor
  · intro h
    simpa only [Category.id_comp] using h (𝟙 Γ) (by
      simpa only [Category.id_comp, Category.assoc] using holds_top e)
  · intro h T d _
    exact holds_precomp h d

/-- `{p | p}` is Scott open: `⋁ I` holds iff some member does. -/
theorem isScott_holdsPredicate : IsScott (Truth.dcpo ρ) (holdsPredicate ρ) := by
  rw [isScott_iff_isOpen]
  have h : Family.changeParam (Upper.family (Truth.dcpo ρ).A) (holdsPredicate ρ) =
      Scott.truthPredicate (D := Truth.dcpo ρ) (𝟙 _) := by
    apply Matrix.eq_of_pairs
    intro T x j
    change Family.Holds _ x j ↔ Family.Holds _ x j
    rw [Family.holds_changeParam, Scott.holds_truthPredicate, OmegaFunctor.arrow_id,
      Category.comp_id]
    exact mem_holdsPredicate x j
  rw [h, Scott.open_truth_iff]
  change Ideal.completionFunctor.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The constant map `p ↦ b` on `Ω`. -/
def const (b : 𝟙_ C ⟶ Ω) : Truth.obj ρ ⟶ Truth.obj ρ :=
  OmegaFunctor.ofArrow (toUnit _ ≫ b) (by
    intro T x y _
    rw [comp_toUnit_assoc, comp_toUnit_assoc]
    exact (Truth.obj ρ).refl _)

end Truth

/-- If some global truth value `b` is false, `{p | p}` is not a least observation of `Ω`:
the constant map `p ↦ b` fixes every least observation but not `{p | p}`. -/
theorem holdsPredicate_not_least (b : 𝟙_ C ⟶ Ω) (hb : ¬ Truth.Holds ρ b) :
    ¬ (ObservedDcpo.least (σ := σ) (Truth.dcpo ρ)).obs.Factors (Truth.holdsPredicate ρ) := by
  intro h
  have hfix : Truth.holdsPredicate ρ ≫ comap (Truth.const b) = Truth.holdsPredicate ρ :=
    ObservedDcpo.least_obs_fixed (σ := σ) (Truth.dcpo ρ) (Truth.const b) h
  have hm : Upper.Mem (Truth.obj ρ) (Truth.top ρ) (𝟙 _ ≫ Truth.holdsPredicate ρ) :=
    (Truth.mem_holdsPredicate _ _).mpr (by
      simpa only [Category.id_comp] using Truth.holds_top (ρ := ρ) (𝟙 _))
  rw [← hfix, ← Category.assoc, Upper.mem_comap, Truth.mem_holdsPredicate] at hm
  apply hb
  have hc : Truth.top ρ ≫ (Truth.const (ρ := ρ) b).arrow = b := by
    change Truth.top ρ ≫ toUnit Ω ≫ b = b
    rw [← Category.assoc, toUnit_unique (Truth.top ρ ≫ toUnit Ω) (𝟙 _), Category.id_comp]
  rwa [hc] at hm

/-! ## Example 16.3 in Set -/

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

/-- **Example 16.3**, points: every point of each structure is effective. -/
theorem chain_points :
    chainScott.{u}.A.points = ⊤ ∧ chainConstant.{u}.A.points = ⊤ :=
  ⟨points_eq_top sigma_eq_top _, points_eq_top sigma_eq_top _⟩

/-- **Example 16.3**, algebras: the effective-point algebras agree, through `K` of the
identity. -/
theorem isIso_pointComparison_chainIdentity :
    IsIso ((pointComparison dominance.{u}).map chainIdentity.{u}) :=
  isIso_pointComparison_scottToLeast dominance sigma_eq_top _

/-- **Example 16.3**, observations: the identity from the constant observations to all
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
