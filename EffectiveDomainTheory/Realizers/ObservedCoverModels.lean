import EffectiveDomainTheory.DomainTheory.ObservedCovers
import EffectiveDomainTheory.DomainTheory.ObservedContinuous
import EffectiveDomainTheory.Realizers.Signatures

/-!
# Observed directed-cover presentations as finitary models (§26.3)

The order, cover endpoints, row membership and observation generators of Definition 16.1 form
finitary presentation data. The observed directed-cover theory `ocTheory` has three sorts:
generators `P`, cover indices `C` and observation generators `G`. Its one operation is the
endpoint `ℓ : C → P`. Its three ordinary relations are the order `≤`, row membership
`I_c(p)` and observation evaluation `U(g, p)`. Its axioms are the following sequents:

* reflexivity and transitivity of the order;
* row ideality `⊤ ⊢_c ∃p I_c(p)`, `I_c(p) ∧ q ≤ p ⊢ I_c(q)` and
  `I_c(p) ∧ I_c(q) ⊢ ∃r [I_c(r) ∧ p ≤ r ∧ q ≤ r]`;
* upperness `U(g, p) ∧ p ≤ q ⊢ U(g, q)`;
* cover compatibility `U(g, ℓ(c)) ⊢ ∃p [I_c(p) ∧ U(g, p)]`.

An internal model is interpreted as an observed presentation (`OCModel.toObservedPresentation`).
The rows become the family `I : C → Idl P`. The observation structure is the observation
closure of the generators (Section C.6). The closure consists of compatible predicates,
because compatible predicates form an observation structure (`compatible_isObservation`).
Neither the completed carrier nor its ideal object is a generating sort. They are formed
internally by the completion of Lemma 16.2.

Every observed presentation arises this way up to isomorphism in `Cov_Σ`
(`ofPresentation`, `ofPresentationIso`). Isomorphic models give isomorphic presentations
(`OCModel.isoOfIso`).

*Empty covers.* A presentation without cover indices (`ObservedPresentation.IsEmptyCover`)
completes to the free algebra `T̂(P, O_P)` (`emptyCoverIso`), so its completion is algebraic
(Theorem 15.1, `isAlgebraic_of_isEmptyCover`). Conversely every algebraic effective dcpo is
the completion of an empty-cover presentation (`exists_emptyCover`, Theorem 15.3). So the
presentations without covers give exactly the algebraic effective dcpos
(`isAlgebraic_iff_emptyCover`), and the retracts of these are the continuous ones
(`isContinuous_iff_emptyCover`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace CoverPresentation

variable (X : CoverPresentation ρ)

theorem mem_meet_comp {P : OmegaCat ρ} (t : Δ ⟶ Γ) (U V : Γ ⟶ (Upper.obj P).carrier)
    (r : Δ ⟶ P.carrier) :
    Upper.Mem P r (t ≫ lift U V ≫ Upper.meet P) ↔
      Upper.Mem P r (t ≫ U) ∧ Upper.Mem P r (t ≫ V) := by
  rw [← Category.assoc, comp_lift, Upper.mem_meet]

theorem mem_constant_transfer {P : OmegaCat ρ} (p q : Γ ⟶ P.carrier) (t : Γ ⟶ Ω) :
    Upper.Mem P p (t ≫ Upper.constant P) → Upper.Mem P q (t ≫ Upper.constant P) := by
  rw [Upper.mem_constant, Upper.mem_constant]
  exact id

/-- The compatible predicates (16.1) of a cover presentation form an observation structure:
rows are inhabited (constants, `⊤`), directed (binary meets), and unions are tested on
members. Hence the observation closure of compatible generators is compatible. -/
theorem compatible_isObservation : IsObservationStructure σ X.base X.compatible where
  constant j s := by
    rw [holds_globalFamily, factors_compatible]
    intro T e c h
    refine (Ideal.inhabited X.base (c ≫ X.cover)).map fun V d ⟨p, hp⟩ => ⟨p, hp, ?_⟩
    have h' := Family.reindex d h
    have key := mem_constant_transfer (d ≫ c ≫ X.endpoint) p (d ≫ e ≫ s ≫ σ.arrow)
    simp only [Category.assoc] at key
    exact key (by simpa only [Category.assoc] using h')
  top j := by
    rw [holds_globalFamily, factors_compatible]
    intro T e c _
    refine (Ideal.inhabited X.base (c ≫ X.cover)).map fun V d ⟨p, hp⟩ => ⟨p, hp, ?_⟩
    have := Upper.mem_top X.base p (d ≫ e ≫ toUnit _)
    simpa only [Category.assoc] using this
  meet j U V hU hV := by
    rw [holds_globalFamily] at hU hV ⊢
    rw [factors_compatible]
    intro T e c h
    rw [mem_meet_comp] at h
    have hU' := (X.factors_compatible U).mp hU e c h.1
    refine hU'.bind fun W d ⟨p, hp, hpU⟩ => ?_
    have hV' := (X.factors_compatible V).mp hV (d ≫ e) (d ≫ c)
      (by simpa only [Category.assoc] using Family.reindex d h.2)
    refine hV'.bind fun W' d' ⟨q, hq, hqV⟩ => ?_
    have hp' : Ideal.Mem X.base (d' ≫ p) (d' ≫ d ≫ c ≫ X.cover) := Ideal.mem_reindex X.base hp d'
    refine (Ideal.directed X.base hp' (b := q) (by simpa only [Category.assoc] using hq)).map
      fun W'' d'' ⟨r, hr, hpr, hqr⟩ => ⟨r, by simpa only [Category.assoc] using hr, ?_⟩
    have key := mem_meet_comp (d'' ≫ d' ≫ d ≫ e) U V r
    simp only [Category.assoc] at key ⊢
    rw [key]
    constructor
    · have := Upper.upper X.base hpr (Family.reindex d'' (Family.reindex d' hpU))
      simpa only [Category.assoc] using this
    · have := Upper.upper X.base hqr (Family.reindex d'' hqV)
      simpa only [Category.assoc] using this
  union j S hS _ := by
    rw [holds_globalFamily, factors_compatible]
    intro T e c h
    rw [Upper.mem_union] at h
    refine h.bind fun W d ⟨U, hSU, hU⟩ => ?_
    have hUc : X.compatible.Factors U := (holds_globalFamily ..).mp (hS _ U hSU)
    have hU' := (X.factors_compatible U).mp hUc (𝟙 W) (d ≫ c)
      (by simpa only [Category.id_comp, Category.assoc] using hU)
    refine hU'.map fun W' d' ⟨p, hp, hpU⟩ => ⟨p, by simpa only [Category.assoc] using hp, ?_⟩
    rw [← Category.assoc, Upper.mem_union]
    exact Locally.here ⟨d' ≫ U, by
      simpa only [Category.id_comp, Category.assoc] using Family.reindex d' hSU,
      by simpa only [Category.id_comp, Category.comp_id] using hpU⟩

end CoverPresentation

namespace ObservedPresentation

/-- A presentation map `X → Y`: a monotone map `φ` of generators and a map `k` of cover
indices, with endpoints going below endpoints, target rows below the image of source rows, and
observations of `Y` pulled back into observations of `X`. Followed by `η_C` it is an arrow of
`Cov_Σ`. -/
theorem isObsMap_of_presMap {X Y : ObservedPresentation ρ σ} (φ : X.pres.base ⟶ Y.pres.base)
    (k : X.pres.index ⟶ Y.pres.index)
    (hℓ : ∀ ⦃T : C⦄ (c : T ⟶ X.pres.index),
      Y.pres.base.relates (c ≫ X.pres.endpoint ≫ φ.arrow) (c ≫ k ≫ Y.pres.endpoint))
    (hI : ∀ ⦃T : C⦄ (c : T ⟶ X.pres.index) (q : T ⟶ Y.pres.base.carrier),
      Ideal.Mem Y.pres.base q (c ≫ k ≫ Y.pres.cover) → Locally T (fun _ e =>
        ∃ p : _ ⟶ X.pres.base.carrier, Ideal.Mem X.pres.base p (e ≫ c ≫ X.pres.cover) ∧
          Y.pres.base.relates (e ≫ q) (p ≫ φ.arrow)))
    (hO : ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj Y.pres.base).carrier), Y.obs.Factors V →
      X.obs.Factors (V ≫ Upper.comap φ)) :
    X.IsObsMap Y.completion (φ ≫ Y.pres.unitHom) where
  respects := by
    intro T c
    let D := Y.completion.dcpo
    let η := Y.pres.unitHom
    have h₁ : D.A.relates (c ≫ X.pres.endpoint ≫ (φ ≫ η).arrow)
        (c ≫ k ≫ Y.pres.endpoint ≫ η.arrow) := by
      have := η.map_rel (hℓ c)
      simpa only [OmegaFunctor.arrow_comp, Category.assoc] using this
    have h₂ := Y.pres.respects_unitHom (c ≫ k)
    have h₃ : D.A.relates
        ((c ≫ k ≫ Y.pres.cover ≫ (Ideal.completionFunctor.map η).arrow) ≫ D.a.arrow)
        (c ≫ X.pres.cover ≫ (Ideal.completionFunctor.map (φ ≫ η)).arrow ≫ D.a.arrow) := by
      rw [Ideal.algebra_sup_le]
      intro T' e p hp
      have hp' := (Ideal.mem_lowerImage η (e ≫ c ≫ k ≫ Y.pres.cover) p).mp
        (by simpa only [Category.assoc] using hp)
      apply D.A.relates_of_locally
      refine hp'.bind fun W e' ⟨q, hq, hpq⟩ => ?_
      have hq' := hI (e' ≫ e ≫ c) q (by simpa only [Category.assoc] using hq)
      refine hq'.map fun W' e'' ⟨p', hp'', hqp'⟩ => ?_
      have a₁ := D.A.reindex e'' hpq
      have a₂ := η.map_rel hqp'
      have a₃ := Ideal.le_sup D (Ideal.mem_lowerImage_of_mem (φ ≫ η) hp'')
      have := D.A.trans a₁ (D.A.trans (by simpa only [Category.assoc] using a₂)
        (by simpa only [OmegaFunctor.arrow_comp, Category.assoc] using a₃))
      simpa only [Category.assoc] using this
    have := D.A.trans h₁ (D.A.trans (by simpa only [Category.assoc] using h₂)
      (by simpa only [OmegaFunctor.arrow_comp, Category.assoc] using h₃))
    simpa only [OmegaFunctor.arrow_comp, Category.assoc] using this
  preserves T V hV := by
    have h := ((Y.factors_dcObs V).mp hV).1
    rw [Upper.comap_comp, ← Category.assoc]
    exact hO _ h

/-- Inverse presentation maps give an isomorphism in `Cov_Σ`. -/
def isoOfPresMaps {X Y : ObservedPresentation ρ σ} (φ : X.pres.base ⟶ Y.pres.base)
    (ψ : Y.pres.base ⟶ X.pres.base) (hφψ : φ ≫ ψ = 𝟙 _) (hψφ : ψ ≫ φ = 𝟙 _)
    (hX : X.IsObsMap Y.completion (φ ≫ Y.pres.unitHom))
    (hY : Y.IsObsMap X.completion (ψ ≫ X.pres.unitHom)) : X ≅ Y where
  hom := ⟨φ ≫ Y.pres.unitHom, hX⟩
  inv := ⟨ψ ≫ X.pres.unitHom, hY⟩
  hom_inv_id := Subtype.ext (by
    change (φ ≫ Y.pres.unitHom) ≫ (Y.extend hY).map.f = X.pres.unitHom
    rw [Category.assoc, unit_extend, ← Category.assoc, hφψ, Category.id_comp])
  inv_hom_id := Subtype.ext (by
    change (ψ ≫ X.pres.unitHom) ≫ (X.extend hX).map.f = Y.pres.unitHom
    rw [Category.assoc, unit_extend, ← Category.assoc, hψφ, Category.id_comp])

/-! ## Empty covers: the algebraic case -/

section EmptyCovers

variable (X : ObservedPresentation ρ σ)

/-- A presentation without covers: its object of cover indices is initial. -/
def IsEmptyCover : Prop := Nonempty (IsInitial X.pres.index)

/-- The observed preorder `(P, O_P)` of generators. -/
abbrev toObservedPreorder : ObservedPreorder ρ σ := ⟨X.pres.base, X.obs, X.isObservation⟩

/-- Over a context with a cover index, everything holds when there are no cover indices: an
initial object of a cartesian closed category is strict. -/
theorem factors_of_isEmptyCover {X : ObservedPresentation ρ σ} (h : X.IsEmptyCover) {T Y : C}
    (c : T ⟶ X.pres.index) (S : Subobject Y) (y : T ⟶ Y) : S.Factors y := by
  obtain ⟨hI⟩ := h
  have : IsIso c := strict_initial hI c
  have hT : IsInitial T := hI.ofIso (asIso c).symm
  have := S.factors_comp_arrow (hT.to (S : C))
  rwa [hT.hom_ext (hT.to _ ≫ S.arrow) y] at this

variable {X}

/-- With no covers, the unit `P → Idl P` of the free algebra has the observation property. -/
theorem isObsMap_yoneda (h : X.IsEmptyCover) :
    X.IsObsMap (EffectiveDcpo.toObservedDcpo.obj
      (ObservedPreorder.completionMonad.free.obj X.toObservedPreorder))
      (ObservedPreorder.completionMonad.η.app X.toObservedPreorder).map where
  respects _ c := factors_of_isEmptyCover h c _ _
  preserves := (ObservedPreorder.completionMonad.η.app X.toObservedPreorder).preserves

/-- The unit `η_C : P → D_C(P)` as a map of observed preorders. -/
def unitPreorderHom :
    X.toObservedPreorder ⟶ (EffectiveDcpo.ofObservedDcpo.obj X.completion).A :=
  ⟨X.pres.unitHom, fun _ V hV => ((X.factors_dcObs V).mp hV).1⟩

theorem covEquivEffective_obj :
    covEquivEffective.functor.obj X = EffectiveDcpo.ofObservedDcpo.obj X.completion := rfl

/-- With no covers, the extension `D_C(P) → Idl P` of the unit of the free algebra. -/
def emptyCoverHom (h : X.IsEmptyCover) : EffectiveDcpo.ofObservedDcpo.obj X.completion ⟶
    ObservedPreorder.completionMonad.free.obj X.toObservedPreorder :=
  EffectiveDcpo.ofObservedDcpo.map (X.extend (isObsMap_yoneda h))

/-- The free extension `Idl P → D_C(P)` of `η_C`. -/
def emptyCoverInv : ObservedPreorder.completionMonad.free.obj X.toObservedPreorder ⟶
    EffectiveDcpo.ofObservedDcpo.obj X.completion :=
  (EffectiveDcpo.freeExtension X.toObservedPreorder _).symm unitPreorderHom

theorem yoneda_emptyCoverInv :
    Ideal.yoneda X.pres.base ≫ (emptyCoverInv (X := X)).f.map = X.pres.unitHom := by
  have := congrArg ObservedPreorder.Hom.map
    ((EffectiveDcpo.freeExtension X.toObservedPreorder
      (EffectiveDcpo.ofObservedDcpo.obj X.completion)).apply_symm_apply unitPreorderHom)
  rw [EffectiveDcpo.freeExtension_map] at this
  exact this

theorem unit_emptyCoverHom (h : X.IsEmptyCover) :
    X.pres.unitHom ≫ (emptyCoverHom h).f.map = Ideal.yoneda X.pres.base :=
  unit_extend (isObsMap_yoneda h)

theorem emptyCover_hom_inv (h : X.IsEmptyCover) :
    emptyCoverHom h ≫ emptyCoverInv = 𝟙 _ := by
  have e : X.pres.unitHom ≫ (emptyCoverHom h).f.map ≫ (emptyCoverInv (X := X)).f.map =
      X.pres.unitHom ≫ 𝟙 X.pres.dcCat :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (emptyCoverInv (X := X)).f.map) (unit_emptyCoverHom h)).trans
        (yoneda_emptyCoverInv.trans (Category.comp_id _).symm))
  have key := X.hom_ext_unit (E := X.completion)
    (g := EffectiveDcpo.toObservedDcpo.map (emptyCoverHom h ≫ emptyCoverInv)) (h := 𝟙 _) e
  exact Monad.Algebra.Hom.ext (ObservedPreorder.hom_ext (congrArg (fun g => g.map.f) key))

theorem emptyCover_inv_hom (h : X.IsEmptyCover) :
    emptyCoverInv ≫ emptyCoverHom h = 𝟙 _ := by
  apply (EffectiveDcpo.freeExtension X.toObservedPreorder
    (ObservedPreorder.completionMonad.free.obj X.toObservedPreorder)).injective
  apply ObservedPreorder.hom_ext
  rw [EffectiveDcpo.freeExtension_map, EffectiveDcpo.freeExtension_map]
  have e : Ideal.yoneda X.pres.base ≫ (emptyCoverInv (X := X)).f.map ≫
      (emptyCoverHom h).f.map = Ideal.yoneda X.pres.base :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (emptyCoverHom h).f.map) yoneda_emptyCoverInv).trans
        (unit_emptyCoverHom h))
  rw [Monad.Algebra.id_f, ObservedPreorder.id_map, Category.comp_id, Monad.Algebra.comp_f,
    ObservedPreorder.comp_map]
  exact e

/-- **Empty covers present free algebras**: with no covers, `D_C(P)` with its observations is
the free effective dcpo `T̂(P, O_P)`. -/
def emptyCoverIso (h : X.IsEmptyCover) :
    covEquivEffective.functor.obj X ≅
      ObservedPreorder.completionMonad.free.obj X.toObservedPreorder where
  hom := emptyCoverHom h
  inv := emptyCoverInv
  hom_inv_id := emptyCover_hom_inv h
  inv_hom_id := emptyCover_inv_hom h

/-- With no covers the completion is algebraic (Theorem 15.1). -/
theorem isAlgebraic_of_isEmptyCover (h : X.IsEmptyCover) :
    Ideal.IsAlgebraic (EffectiveDcpo.dcpo (covEquivEffective.functor.obj X)) :=
  (EffectiveDcpo.isAlgebraic_iff_free _).mpr ⟨_, ⟨(emptyCoverIso h).symm⟩⟩

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem factors_of_initial {T Y : C} (hT : IsInitial T) (S : Subobject Y) (y : T ⟶ Y) :
    S.Factors y := by
  have := S.factors_comp_arrow (hT.to (S : C))
  rwa [hT.hom_ext (hT.to _ ≫ S.arrow) y] at this

/-- The cover presentation of a preorder with an initial object of cover indices. -/
abbrev emptyCoverPres (P : OmegaCat ρ) {I : C} (hI : IsInitial I) : CoverPresentation ρ :=
  ⟨P, I, hI.to _, hI.to _⟩

/-- Without covers every upper predicate is compatible. -/
theorem emptyCoverPres_compatible (P : OmegaCat ρ) {I : C} (hI : IsInitial I)
    (U : Γ ⟶ (Upper.obj P).carrier) : (emptyCoverPres P hI).compatible.Factors U := by
  rw [CoverPresentation.factors_compatible]
  intro T _ c _
  have : IsIso c := strict_initial hI c
  have hT : IsInitial T := hI.ofIso (asIso c).symm
  exact Locally.here ⟨hT.to _, factors_of_initial hT _ _, factors_of_initial hT _ _⟩

/-- The empty-cover presentation of an observed preorder on an initial index object. -/
def emptyCoverOf (K : ObservedPreorder ρ σ) {I : C} (hI : IsInitial I) :
    ObservedPresentation ρ σ where
  pres := emptyCoverPres K.carrier hI
  obs := K.obs
  isObservation := K.isObservation
  obs_compatible := le_iff_holds.mpr fun _ U _ => emptyCoverPres_compatible K.carrier hI U

theorem emptyCoverOf_isEmptyCover (K : ObservedPreorder ρ σ) {I : C} (hI : IsInitial I) :
    (emptyCoverOf K hI).IsEmptyCover := ⟨hI⟩

/-- **Every algebraic effective dcpo is presented without covers** (Theorems 15.1 and 15.3),
given an initial object. -/
theorem exists_emptyCover {I : C} (hI : IsInitial I) (D : EffectiveDcpo ρ σ)
    (hD : Ideal.IsAlgebraic (EffectiveDcpo.dcpo D)) :
    ∃ X : ObservedPresentation ρ σ, X.IsEmptyCover ∧
      Nonempty (covEquivEffective.functor.obj X ≅ D) := by
  obtain ⟨K, ⟨φ⟩⟩ := (EffectiveDcpo.isAlgebraic_iff_free D).mp hD
  exact ⟨emptyCoverOf K hI, emptyCoverOf_isEmptyCover K hI,
    ⟨emptyCoverIso (emptyCoverOf_isEmptyCover K hI) ≪≫ φ⟩⟩

/-- **Theorem B(2)**: the presentations without covers give exactly the effective dcpos whose
underlying dcpo is algebraic. -/
theorem isAlgebraic_iff_emptyCover {I : C} (hI : IsInitial I) (D : EffectiveDcpo ρ σ) :
    Ideal.IsAlgebraic (EffectiveDcpo.dcpo D) ↔
      ∃ X : ObservedPresentation ρ σ, X.IsEmptyCover ∧
        Nonempty (covEquivEffective.functor.obj X ≅ D) :=
  ⟨exists_emptyCover hI D, fun ⟨_, h, ⟨φ⟩⟩ =>
    Ideal.IsAlgebraic.of_iso (EffectiveDcpo.toDcpo.mapIso φ) (isAlgebraic_of_isEmptyCover h)⟩

/-- **Theorem B(2)**: the retracts of the effective dcpos presented without covers are the
effective dcpos whose underlying dcpo is continuous. -/
theorem isContinuous_iff_emptyCover {I : C} (hI : IsInitial I) (D : EffectiveDcpo ρ σ) :
    Ideal.IsContinuous (EffectiveDcpo.dcpo D) ↔
      ∃ X : ObservedPresentation ρ σ, X.IsEmptyCover ∧
        ∃ (s : D ⟶ covEquivEffective.functor.obj X) (q : covEquivEffective.functor.obj X ⟶ D),
          s ≫ q = 𝟙 D := by
  constructor
  · intro h
    obtain ⟨K, s, q, hsq, -⟩ := ((EffectiveDcpo.continuous_tfae D).out 1 3).mp h
    let e : covEquivEffective.functor.obj (emptyCoverOf K hI) ≅
        ObservedPreorder.completionMonad.free.obj K :=
      emptyCoverIso (emptyCoverOf_isEmptyCover K hI)
    refine ⟨emptyCoverOf K hI, emptyCoverOf_isEmptyCover K hI, s ≫ e.inv, e.hom ≫ q, ?_⟩
    rw [Category.assoc, Iso.inv_hom_id_assoc, hsq]
  · rintro ⟨X, h, s, q, hsq⟩
    refine EffectiveDcpo.continuous_of_retract D (s := s ≫ (emptyCoverIso h).hom)
      (q := (emptyCoverIso h).inv ≫ q) ?_
    rw [Category.assoc, Iso.hom_inv_id_assoc, hsq]

end EmptyCovers

end ObservedPresentation

/-! ## The observed directed-cover theory -/

namespace ObservedCoverTheory

open CoherentSignature

/-- The sorts of the observed directed-cover theory: generators `P`, cover indices `C` and
observation generators `G`. -/
inductive OCSort
  | gen
  | idx
  | obs

/-- The ordinary relations: the order `p ≤ q`, row membership `I_c(p)` and observation
evaluation `U(g, p)`. -/
inductive OCRel
  | le
  | mem
  | ev

/-- The signature of observed directed-cover presentations. Its one operation is the endpoint
`ℓ : C → P`. It has no semidecidable relations and no designated overt sorts. -/
@[reducible] def ocSignature : Signature where
  Sorts := OCSort
  Op := Unit
  opArity _ := [OCSort.idx]
  opSort _ := OCSort.gen
  Rel := OCRel
  relArity
    | .le => [OCSort.gen, OCSort.gen]
    | .mem => [OCSort.gen, OCSort.idx]
    | .ev => [OCSort.gen, OCSort.obs]
  PosRel := Empty
  posArity := Empty.elim
  overtSort _ := False

/-- The argument of a unary operation. -/
def args₁ {Γ : List OCSort} {s : OCSort} (a : Term ocSignature Γ s) : Args ocSignature Γ [s]
  | _, .zero => a

/-- The arguments `(a, b)` of a binary atom. The head of an arity is its last argument. -/
def args₂ {Γ : List OCSort} {s₁ s₂ : OCSort} (a : Term ocSignature Γ s₁)
    (b : Term ocSignature Γ s₂) : Args ocSignature Γ [s₂, s₁]
  | _, .zero => b
  | _, .succ .zero => a

/-- The endpoint `ℓ(c)`. -/
def endpointT {Γ : List OCSort} (c : Term ocSignature Γ OCSort.idx) :
    Term ocSignature Γ OCSort.gen :=
  Term.op (Sig := ocSignature) () (args₁ c)

/-- `p ≤ q`. -/
def leF {Γ : List OCSort} (p q : Term ocSignature Γ OCSort.gen) : Formula ocSignature Γ :=
  Formula.rel (Sig := ocSignature) OCRel.le (args₂ p q)

/-- `I_c(p)`. -/
def memF {Γ : List OCSort} (c : Term ocSignature Γ OCSort.idx)
    (p : Term ocSignature Γ OCSort.gen) : Formula ocSignature Γ :=
  Formula.rel (Sig := ocSignature) OCRel.mem (args₂ c p)

/-- `U(g, p)`. -/
def evF {Γ : List OCSort} (g : Term ocSignature Γ OCSort.obs)
    (p : Term ocSignature Γ OCSort.gen) : Formula ocSignature Γ :=
  Formula.rel (Sig := ocSignature) OCRel.ev (args₂ g p)

/-- The variable at depth `0`, `1`, `2` or `3`. -/
abbrev v₀ {s : OCSort} {Γ : List OCSort} : Term ocSignature (s :: Γ) s := .var .zero
abbrev v₁ {s t : OCSort} {Γ : List OCSort} : Term ocSignature (t :: s :: Γ) s :=
  .var (.succ .zero)
abbrev v₂ {s t t' : OCSort} {Γ : List OCSort} : Term ocSignature (t' :: t :: s :: Γ) s :=
  .var (.succ (.succ .zero))
abbrev v₃ {s t t' t'' : OCSort} {Γ : List OCSort} :
    Term ocSignature (t'' :: t' :: t :: s :: Γ) s :=
  .var (.succ (.succ (.succ .zero)))

/-- The axiom sequents. -/
inductive OCAxiom
  /-- `⊤ ⊢_p p ≤ p`. -/
  | refl
  /-- `p ≤ q ∧ q ≤ r ⊢ p ≤ r`. -/
  | trans
  /-- `⊤ ⊢_c ∃p I_c(p)`. -/
  | inhabited
  /-- `I_c(p) ∧ q ≤ p ⊢ I_c(q)`. -/
  | lower
  /-- `I_c(p) ∧ I_c(q) ⊢ ∃r [I_c(r) ∧ p ≤ r ∧ q ≤ r]`. -/
  | directed
  /-- `U(g, p) ∧ p ≤ q ⊢ U(g, q)`. -/
  | upper
  /-- `U(g, ℓ(c)) ⊢ ∃p [I_c(p) ∧ U(g, p)]`. -/
  | compat

/-- The contexts of the axioms, head first. -/
def ocCtx : OCAxiom → List OCSort
  | .refl => [OCSort.gen]
  | .trans => [OCSort.gen, OCSort.gen, OCSort.gen]
  | .inhabited => [OCSort.idx]
  | .lower => [OCSort.gen, OCSort.gen, OCSort.idx]
  | .directed => [OCSort.gen, OCSort.gen, OCSort.idx]
  | .upper => [OCSort.gen, OCSort.gen, OCSort.obs]
  | .compat => [OCSort.idx, OCSort.obs]

/-- The premises. In `trans`, `p, q, r` are `v₂, v₁, v₀`. In `lower` and `directed`,
`c, p, q` are `v₂, v₁, v₀`. In `upper`, `g, p, q` are `v₂, v₁, v₀`. In `compat`, `g, c` are
`v₁, v₀`. -/
def ocPremise : (a : OCAxiom) → Formula ocSignature (ocCtx a)
  | .refl => .top
  | .trans => .conj (leF v₂ v₁) (leF v₁ v₀)
  | .inhabited => .top
  | .lower => .conj (memF v₂ v₁) (leF v₀ v₁)
  | .directed => .conj (memF v₂ v₁) (memF v₂ v₀)
  | .upper => .conj (evF v₂ v₁) (leF v₁ v₀)
  | .compat => evF v₁ (endpointT v₀)

/-- The conclusions. Under `∃`, the bound variable is `v₀` and the others shift by one. -/
def ocConclusion : (a : OCAxiom) → Formula ocSignature (ocCtx a)
  | .refl => leF v₀ v₀
  | .trans => leF v₂ v₀
  | .inhabited => .ex OCSort.gen (memF v₁ v₀)
  | .lower => memF v₂ v₀
  | .directed => .ex OCSort.gen (.conj (memF v₃ v₀) (.conj (leF v₂ v₀) (leF v₁ v₀)))
  | .upper => evF v₂ v₀
  | .compat => .ex OCSort.gen (.conj (memF v₁ v₀) (evF v₂ v₀))

/-- The observed directed-cover theory (§26.3). -/
@[reducible] def ocTheory : Theory where
  toSignature := ocSignature
  Axiom := OCAxiom
  axiomCtx := ocCtx
  premise := ocPremise
  conclusion := ocConclusion

/-! ## The axioms at generalized elements -/

section Semantics

omit [MonoidalClosed C]
variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

namespace OCStructure

variable (M : Structure ocSignature C)

/-- `p ≤ q`. -/
def Le {T : C} (p q : T ⟶ M.carrier OCSort.gen) : Prop :=
  (M.rel OCRel.le).Factors
    (show T ⟶ ctx M.carrier [OCSort.gen, OCSort.gen] from lift (lift (toUnit T) p) q)

/-- `I_c(p)`. -/
def Mem {T : C} (c : T ⟶ M.carrier OCSort.idx) (p : T ⟶ M.carrier OCSort.gen) : Prop :=
  (M.rel OCRel.mem).Factors
    (show T ⟶ ctx M.carrier [OCSort.gen, OCSort.idx] from lift (lift (toUnit T) c) p)

/-- `U(g, p)`. -/
def Ev {T : C} (g : T ⟶ M.carrier OCSort.obs) (p : T ⟶ M.carrier OCSort.gen) : Prop :=
  (M.rel OCRel.ev).Factors
    (show T ⟶ ctx M.carrier [OCSort.gen, OCSort.obs] from lift (lift (toUnit T) g) p)

/-- The endpoint `ℓ : C → P`. -/
def endpoint : M.carrier OCSort.idx ⟶ M.carrier OCSort.gen :=
  (show M.carrier OCSort.idx ⟶ ctx M.carrier [OCSort.idx] from lift (toUnit _) (𝟙 _)) ≫
    M.op ()

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[simp] theorem interp_var {Γ : List OCSort} {s : OCSort} (v : Var Γ s) :
    (Term.var v : Term ocSignature Γ s).interp M = v.proj := rfl

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[simp] theorem interp_endpointT {Γ : List OCSort} (c : Term ocSignature Γ OCSort.idx) :
    (endpointT c).interp M = c.interp M ≫ endpoint M := by
  have e : (lift (toUnit _) (c.interp M) : ctx M.carrier Γ ⟶ 𝟙_ C ⊗ M.carrier OCSort.idx) =
      c.interp M ≫ lift (toUnit _) (𝟙 _) := by
    rw [comp_lift, comp_toUnit, Category.comp_id]
  exact (congrArg (fun x => x ≫ M.op ()) e).trans (Category.assoc _ _ _)

@[simp] theorem factors_leF {Γ : List OCSort} (p q : Term ocSignature Γ OCSort.gen) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((leF p q).interp M).Factors w ↔ Le M (w ≫ p.interp M) (w ≫ q.interp M) := by
  simp only [leF, Formula.interp, holds_pull]
  have e : (w ≫ lift (lift (toUnit _) (p.interp M)) (q.interp M) :
      T ⟶ (𝟙_ C ⊗ M.carrier OCSort.gen) ⊗ M.carrier OCSort.gen) =
      lift (lift (toUnit T) (w ≫ p.interp M)) (w ≫ q.interp M) := by
    rw [comp_lift, comp_lift, comp_toUnit]
  exact Iff.of_eq (congrArg (M.rel OCRel.le).Factors e)

@[simp] theorem factors_memF {Γ : List OCSort} (c : Term ocSignature Γ OCSort.idx)
    (p : Term ocSignature Γ OCSort.gen) {T : C} (w : T ⟶ ctx M.carrier Γ) :
    ((memF c p).interp M).Factors w ↔ Mem M (w ≫ c.interp M) (w ≫ p.interp M) := by
  simp only [memF, Formula.interp, holds_pull]
  have e : (w ≫ lift (lift (toUnit _) (c.interp M)) (p.interp M) :
      T ⟶ (𝟙_ C ⊗ M.carrier OCSort.idx) ⊗ M.carrier OCSort.gen) =
      lift (lift (toUnit T) (w ≫ c.interp M)) (w ≫ p.interp M) := by
    rw [comp_lift, comp_lift, comp_toUnit]
  exact Iff.of_eq (congrArg (M.rel OCRel.mem).Factors e)

@[simp] theorem factors_evF {Γ : List OCSort} (g : Term ocSignature Γ OCSort.obs)
    (p : Term ocSignature Γ OCSort.gen) {T : C} (w : T ⟶ ctx M.carrier Γ) :
    ((evF g p).interp M).Factors w ↔ Ev M (w ≫ g.interp M) (w ≫ p.interp M) := by
  simp only [evF, Formula.interp, holds_pull]
  have e : (w ≫ lift (lift (toUnit _) (g.interp M)) (p.interp M) :
      T ⟶ (𝟙_ C ⊗ M.carrier OCSort.obs) ⊗ M.carrier OCSort.gen) =
      lift (lift (toUnit T) (w ≫ g.interp M)) (w ≫ p.interp M) := by
    rw [comp_lift, comp_lift, comp_toUnit]
  exact Iff.of_eq (congrArg (M.rel OCRel.ev).Factors e)

@[simp] theorem factors_conj {Γ : List OCSort} (φ ψ : Formula ocSignature Γ) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((Formula.conj φ ψ).interp M).Factors w ↔ (φ.interp M).Factors w ∧ (ψ.interp M).Factors w :=
  holds_inf ..

@[simp] theorem factors_top {Γ : List OCSort} {T : C} (w : T ⟶ ctx M.carrier Γ) :
    ((Formula.top : Formula ocSignature Γ).interp M).Factors w :=
  holds_top _

/-- The empty generalized element. -/
def nil (T : C) : T ⟶ ctx M.carrier [] := toUnit T

/-- Extension of a generalized element of `ctx Γ` by one of `X s`. -/
def cons {Γ : List OCSort} {s : OCSort} {T : C} (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) :
    T ⟶ ctx M.carrier (s :: Γ) := lift w x

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[reassoc (attr := simp)] theorem cons_proj_zero {Γ : List OCSort} {s : OCSort} {T : C}
    (w : T ⟶ ctx M.carrier Γ)
    (x : T ⟶ M.carrier s) : cons M w x ≫ (Var.zero : Var (s :: Γ) s).proj = x :=
  lift_snd _ _

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[reassoc (attr := simp)] theorem cons_proj_succ {Γ : List OCSort} {s t : OCSort} {T : C}
    (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) (v : Var Γ t) :
    cons M w x ≫ (Var.succ v : Var (s :: Γ) t).proj = w ≫ v.proj :=
  lift_fst_assoc _ _ _

theorem factors_ex {Γ : List OCSort} {s : OCSort} (φ : Formula ocSignature (s :: Γ)) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((Formula.ex s φ).interp M).Factors w ↔
      Locally T (fun _ e => ∃ r : _ ⟶ M.carrier s, (φ.interp M).Factors (cons M (e ≫ w) r)) := by
  simp only [Formula.interp]
  refine (holds_exists (fst _ _)
    (φ.interp M : Subobject (ctx M.carrier Γ ⊗ M.carrier s)) w).trans ?_
  constructor
  · intro h
    refine h.map fun S e ⟨a, ha, hφ⟩ => ⟨a ≫ snd _ _, ?_⟩
    have : cons M (e ≫ w) (a ≫ snd _ _) = a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [cons, ha]
    rwa [this]
  · intro h
    exact h.map fun S e ⟨r, hr⟩ => ⟨lift (e ≫ w) r, lift_fst .., hr⟩

/-- The axioms of `ocTheory` at generalized elements. -/
structure Laws : Prop where
  refl : ∀ ⦃T : C⦄ (p : T ⟶ M.carrier OCSort.gen), Le M p p
  trans : ∀ ⦃T : C⦄ {p q r : T ⟶ M.carrier OCSort.gen}, Le M p q → Le M q r → Le M p r
  inhabited : ∀ ⦃T : C⦄ (c : T ⟶ M.carrier OCSort.idx),
    Locally T (fun _ e => ∃ p, Mem M (e ≫ c) p)
  lower : ∀ ⦃T : C⦄ {c : T ⟶ M.carrier OCSort.idx} {p q : T ⟶ M.carrier OCSort.gen},
    Mem M c p → Le M q p → Mem M c q
  directed : ∀ ⦃T : C⦄ {c : T ⟶ M.carrier OCSort.idx} {p q : T ⟶ M.carrier OCSort.gen},
    Mem M c p → Mem M c q →
      Locally T (fun _ e => ∃ r, Mem M (e ≫ c) r ∧ Le M (e ≫ p) r ∧ Le M (e ≫ q) r)
  upper : ∀ ⦃T : C⦄ {g : T ⟶ M.carrier OCSort.obs} {p q : T ⟶ M.carrier OCSort.gen},
    Ev M g p → Le M p q → Ev M g q
  compat : ∀ ⦃T : C⦄ {g : T ⟶ M.carrier OCSort.obs} {c : T ⟶ M.carrier OCSort.idx},
    Ev M g (c ≫ endpoint M) →
      Locally T (fun _ e => ∃ p, Mem M (e ≫ c) p ∧ Ev M (e ≫ g) p)

/-- The axioms of `ocTheory` are valid exactly when their readings at generalized elements
hold. -/
theorem valid_iff :
    (∀ a, (ocPremise a).interp M ≤ (ocConclusion a).interp M) ↔ Laws M := by
  constructor
  · intro h
    have hrefl : (Formula.top : Formula ocSignature [OCSort.gen]).interp M ≤
        (leF v₀ v₀).interp M := h .refl
    have htrans : (Formula.conj (leF v₂ v₁) (leF v₁ v₀) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.gen]).interp M ≤
        (leF v₂ v₀).interp M := h .trans
    have hinh : (Formula.top : Formula ocSignature [OCSort.idx]).interp M ≤
        (Formula.ex OCSort.gen (memF v₁ v₀)).interp M := h .inhabited
    have hlower : (Formula.conj (memF v₂ v₁) (leF v₀ v₁) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.idx]).interp M ≤
        (memF v₂ v₀).interp M := h .lower
    have hdir : (Formula.conj (memF v₂ v₁) (memF v₂ v₀) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.idx]).interp M ≤
        (Formula.ex OCSort.gen (.conj (memF v₃ v₀) (.conj (leF v₂ v₀) (leF v₁ v₀)))).interp M :=
      h .directed
    have hupper : (Formula.conj (evF v₂ v₁) (leF v₁ v₀) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.obs]).interp M ≤
        (evF v₂ v₀).interp M := h .upper
    have hcompat : (evF v₁ (endpointT v₀) : Formula ocSignature [OCSort.idx, OCSort.obs]).interp M ≤
        (Formula.ex OCSort.gen (.conj (memF v₁ v₀) (evF v₂ v₀))).interp M := h .compat
    refine ⟨fun T p => ?_, fun T p q r hpq hqr => ?_, fun T c => ?_, fun T c p q hp hqp => ?_,
      fun T c p q hp hq => ?_, fun T g p q hp hpq => ?_, fun T g c hc => ?_⟩
    · have := le_iff_holds.mp hrefl (cons M (nil M T) p) (holds_top _)
      simpa only [factors_leF, interp_var, cons_proj_zero] using this
    · have := le_iff_holds.mp htrans (cons M (cons M (cons M (nil M T) p) q) r)
        (by simpa only [factors_conj, factors_leF, interp_var, cons_proj_zero, cons_proj_succ]
          using And.intro hpq hqr)
      simpa only [factors_leF, interp_var, cons_proj_zero, cons_proj_succ] using this
    · have := le_iff_holds.mp hinh (cons M (nil M T) c) (holds_top _)
      rw [factors_ex] at this
      refine this.map fun S e ⟨r, hr⟩ => ⟨r, ?_⟩
      simpa only [factors_memF, interp_var, cons_proj_zero, cons_proj_succ, Category.assoc]
        using hr
    · have := le_iff_holds.mp hlower (cons M (cons M (cons M (nil M T) c) p) q)
        (by simpa only [factors_conj, factors_leF, factors_memF, interp_var, cons_proj_zero,
          cons_proj_succ] using And.intro hp hqp)
      simpa only [factors_memF, interp_var, cons_proj_zero, cons_proj_succ] using this
    · have := le_iff_holds.mp hdir (cons M (cons M (cons M (nil M T) c) p) q)
        (by simpa only [factors_conj, factors_memF, interp_var, cons_proj_zero,
          cons_proj_succ] using And.intro hp hq)
      rw [factors_ex] at this
      refine this.map fun S e ⟨r, hr⟩ => ⟨r, ?_⟩
      simpa only [factors_conj, factors_leF, factors_memF, interp_var, cons_proj_zero,
        cons_proj_succ, Category.assoc] using hr
    · have := le_iff_holds.mp hupper (cons M (cons M (cons M (nil M T) g) p) q)
        (by simpa only [factors_conj, factors_leF, factors_evF, interp_var, cons_proj_zero,
          cons_proj_succ] using And.intro hp hpq)
      simpa only [factors_evF, interp_var, cons_proj_zero, cons_proj_succ] using this
    · have := le_iff_holds.mp hcompat (cons M (cons M (nil M T) g) c)
        (by simpa only [factors_evF, interp_endpointT, interp_var, cons_proj_zero,
          cons_proj_zero_assoc, cons_proj_succ] using hc)
      rw [factors_ex] at this
      refine this.map fun S e ⟨r, hr⟩ => ⟨r, ?_⟩
      simpa only [factors_conj, factors_memF, factors_evF, interp_var, cons_proj_zero,
        cons_proj_succ, Category.assoc] using hr
  · intro L a
    cases a
    · change (Formula.top : Formula ocSignature [OCSort.gen]).interp M ≤ (leF v₀ v₀).interp M
      refine le_iff_holds.mpr fun T w _ => ?_
      simpa only [factors_leF, interp_var] using L.refl (w ≫ Var.zero.proj)
    · change (Formula.conj (leF v₂ v₁) (leF v₁ v₀) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.gen]).interp M ≤
        (leF v₂ v₀).interp M
      refine le_iff_holds.mpr fun T w hw => ?_
      simp only [factors_conj, factors_leF, interp_var] at hw ⊢
      exact L.trans hw.1 hw.2
    · change (Formula.top : Formula ocSignature [OCSort.idx]).interp M ≤
        (Formula.ex OCSort.gen (memF v₁ v₀)).interp M
      refine le_iff_holds.mpr fun T w _ => ?_
      rw [factors_ex]
      refine (L.inhabited (w ≫ Var.zero.proj)).map fun S e ⟨r, hr⟩ => ⟨r, ?_⟩
      simpa only [factors_memF, interp_var, cons_proj_zero, cons_proj_succ, Category.assoc]
        using hr
    · change (Formula.conj (memF v₂ v₁) (leF v₀ v₁) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.idx]).interp M ≤
        (memF v₂ v₀).interp M
      refine le_iff_holds.mpr fun T w hw => ?_
      simp only [factors_conj, factors_leF, factors_memF, interp_var] at hw ⊢
      exact L.lower hw.1 hw.2
    · change (Formula.conj (memF v₂ v₁) (memF v₂ v₀) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.idx]).interp M ≤
        (Formula.ex OCSort.gen (.conj (memF v₃ v₀) (.conj (leF v₂ v₀) (leF v₁ v₀)))).interp M
      refine le_iff_holds.mpr fun T w hw => ?_
      simp only [factors_conj, factors_memF, interp_var] at hw
      rw [factors_ex]
      refine (L.directed hw.1 hw.2).map fun S e ⟨r, hr⟩ => ⟨r, ?_⟩
      simpa only [factors_conj, factors_leF, factors_memF, interp_var, cons_proj_zero,
        cons_proj_succ, Category.assoc] using hr
    · change (Formula.conj (evF v₂ v₁) (leF v₁ v₀) :
        Formula ocSignature [OCSort.gen, OCSort.gen, OCSort.obs]).interp M ≤
        (evF v₂ v₀).interp M
      refine le_iff_holds.mpr fun T w hw => ?_
      simp only [factors_conj, factors_leF, factors_evF, interp_var] at hw ⊢
      exact L.upper hw.1 hw.2
    · change (evF v₁ (endpointT v₀) : Formula ocSignature [OCSort.idx, OCSort.obs]).interp M ≤
        (Formula.ex OCSort.gen (.conj (memF v₁ v₀) (evF v₂ v₀))).interp M
      refine le_iff_holds.mpr fun T w hw => ?_
      simp only [factors_evF, interp_endpointT, interp_var] at hw
      rw [factors_ex]
      have hw' : Ev M (w ≫ (Var.succ Var.zero : Var [OCSort.idx, OCSort.obs] _).proj)
          ((w ≫ (Var.zero : Var [OCSort.idx, OCSort.obs] _).proj) ≫ endpoint M) := by
        simpa only [Category.assoc] using hw
      refine (L.compat hw').map fun S e ⟨r, hr⟩ => ⟨r, ?_⟩
      simpa only [factors_conj, factors_memF, factors_evF, interp_var, cons_proj_zero,
        cons_proj_succ, Category.assoc] using hr

section Homs

variable {M} {N : Structure ocSignature C}

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem nil_ctxMap (h : ∀ s, M.carrier s ⟶ N.carrier s) (T : C) :
    nil M T ≫ ctxMap h [] = nil N T :=
  toUnit_unique _ _

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem cons_ctxMap (h : ∀ s, M.carrier s ⟶ N.carrier s) {Γ : List OCSort} {s : OCSort} {T : C}
    (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) :
    cons M w x ≫ ctxMap h (s :: Γ) = cons N (w ≫ ctxMap h Γ) (x ≫ h s) := by
  refine ctx_hom_ext fun t v => ?_
  rw [Category.assoc, ctxMap_proj]
  cases v with
  | zero => rw [cons_proj_zero_assoc, cons_proj_zero]
  | succ v => rw [cons_proj_succ_assoc, cons_proj_succ, Category.assoc, ctxMap_proj]

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem comp_cons {Γ : List OCSort} {s : OCSort} {S T : C} (e : S ⟶ T)
    (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) :
    e ≫ cons M w x = cons M (e ≫ w) (e ≫ x) :=
  comp_lift _ _ _

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem comp_nil {S T : C} (e : S ⟶ T) : e ≫ nil M T = nil M S :=
  toUnit_unique _ _

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem le_map (f : M ⟶ N) {T : C} {p q : T ⟶ M.carrier OCSort.gen} (hpq : Le M p q) :
    Le N (p ≫ f.map OCSort.gen) (q ≫ f.map OCSort.gen) := by
  have h' : (N.rel OCRel.le).Factors
      (cons M (cons M (nil M T) p) q ≫ ctxMap f.map [OCSort.gen, OCSort.gen]) :=
    (holds_pull _ _ _).mp (Subobject.factors_of_le _ (f.rel OCRel.le) hpq)
  rw [cons_ctxMap, cons_ctxMap, nil_ctxMap] at h'
  exact h'

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem mem_map (f : M ⟶ N) {T : C} {c : T ⟶ M.carrier OCSort.idx}
    {p : T ⟶ M.carrier OCSort.gen} (h : Mem M c p) :
    Mem N (c ≫ f.map OCSort.idx) (p ≫ f.map OCSort.gen) := by
  have h' : (N.rel OCRel.mem).Factors
      (cons M (cons M (nil M T) c) p ≫ ctxMap f.map [OCSort.gen, OCSort.idx]) :=
    (holds_pull _ _ _).mp (Subobject.factors_of_le _ (f.rel OCRel.mem) h)
  rw [cons_ctxMap, cons_ctxMap, nil_ctxMap] at h'
  exact h'

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem ev_map (f : M ⟶ N) {T : C} {g : T ⟶ M.carrier OCSort.obs}
    {p : T ⟶ M.carrier OCSort.gen} (h : Ev M g p) :
    Ev N (g ≫ f.map OCSort.obs) (p ≫ f.map OCSort.gen) := by
  have h' : (N.rel OCRel.ev).Factors
      (cons M (cons M (nil M T) g) p ≫ ctxMap f.map [OCSort.gen, OCSort.obs]) :=
    (holds_pull _ _ _).mp (Subobject.factors_of_le _ (f.rel OCRel.ev) h)
  rw [cons_ctxMap, cons_ctxMap, nil_ctxMap] at h'
  exact h'

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem endpoint_map (f : M ⟶ N) :
    endpoint M ≫ f.map OCSort.gen = f.map OCSort.idx ≫ endpoint N := by
  change (cons M (nil M _) (𝟙 _) ≫ M.op ()) ≫ f.map OCSort.gen =
    f.map OCSort.idx ≫ (cons N (nil N _) (𝟙 _) ≫ N.op ())
  have h : M.op () ≫ f.map OCSort.gen = ctxMap f.map [OCSort.idx] ≫ N.op () :=
    Structure.Hom.op f ()
  rw [Category.assoc, h, ← Category.assoc, cons_ctxMap, nil_ctxMap, ← Category.assoc, comp_cons,
    comp_nil, Category.id_comp, Category.comp_id]

end Homs

end OCStructure

end Semantics

/-! ## Internal models as observed presentations -/

section Interpretation

variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [∀ X : C, Max (Subobject X)]
  [∀ X : C, Bot (Subobject X)] in
theorem factors_imageSubobject {X Y T : C} (f : X ⟶ Y) (x : T ⟶ Y) :
    (imageSubobject f).Factors x ↔ Locally T (fun _ e => ∃ a : _ ⟶ X, a ≫ f = e ≫ x) := by
  have h : (Subobject.«exists» f).obj ⊤ = imageSubobject f := by
    rw [Subobject.top_eq_id, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]
  rw [← h, holds_exists]
  exact ⟨fun h => h.map fun _ _ ⟨a, ha, _⟩ => ⟨a, ha⟩,
    fun h => h.map fun _ _ ⟨a, ha⟩ => ⟨a, ha, holds_top _⟩⟩

namespace OCModel

variable (M : Model (C := C) ρ σ ocTheory)

open OCStructure

omit [MonoidalClosed C] in
theorem laws : Laws M.toStructure := (valid_iff _).mp M.valid

/-- The order matrix `{(p, q) | p ≤ q}` on the generators. -/
def leMatrix : Subobject (M.carrier OCSort.gen ⊗ M.carrier OCSort.gen) :=
  pull (lift (lift (toUnit _) (fst _ _)) (snd _ _) :
    _ ⟶ ctx M.carrier [OCSort.gen, OCSort.gen]) (M.rel OCRel.le)

omit [MonoidalClosed C] in
theorem factors_leMatrix {T : C} (p q : T ⟶ M.carrier OCSort.gen) :
    (leMatrix M).Factors (lift p q) ↔ Le M.toStructure p q := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift p q ≫ lift (lift (toUnit _) (fst _ _)) (snd _ _) :
      T ⟶ (𝟙_ C ⊗ M.carrier OCSort.gen) ⊗ M.carrier OCSort.gen) = lift (lift (toUnit T) p) q := by
    simp
  exact Iff.of_eq (congrArg (M.rel OCRel.le).Factors e)

/-- The internal preorder of generators. -/
@[reducible] def base : OmegaCat ρ :=
  OmegaCat.ofMatrix (leMatrix M) (fun _ x => (factors_leMatrix M x x).mpr ((laws M).refl x))
    (fun _ _ _ _ h₁ h₂ => (factors_leMatrix M _ _).mpr
      ((laws M).trans ((factors_leMatrix M _ _).mp h₁) ((factors_leMatrix M _ _).mp h₂)))

omit [MonoidalClosed C] in
theorem relates_base {T : C} (p q : T ⟶ M.carrier OCSort.gen) :
    (base M).relates p q ↔ Le M.toStructure p q := by
  simp only [base, OmegaCat.relates, OmegaCat.matrix_ofMatrix]
  exact factors_leMatrix M p q

/-- Row membership as a family of subobjects of `P` over `C`. -/
def memFamily : Subobject (M.carrier OCSort.gen ⊗ M.carrier OCSort.idx) :=
  pull (lift (lift (toUnit _) (snd _ _)) (fst _ _) :
    _ ⟶ ctx M.carrier [OCSort.gen, OCSort.idx]) (M.rel OCRel.mem)

omit [MonoidalClosed C] in
theorem holds_memFamily {T : C} (p : T ⟶ M.carrier OCSort.gen) (c : T ⟶ M.carrier OCSort.idx) :
    Family.Holds (memFamily M) p c ↔ Mem M.toStructure c p := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift p c ≫ lift (lift (toUnit _) (snd _ _)) (fst _ _) :
      T ⟶ (𝟙_ C ⊗ M.carrier OCSort.idx) ⊗ M.carrier OCSort.gen) =
      lift (lift (toUnit T) c) p := by
    simp
  exact Iff.of_eq (congrArg (M.rel OCRel.mem).Factors e)

omit [MonoidalClosed C] in
/-- The rows are ideals: lower, inhabited and directed. -/
theorem isIdeal : Ideal.IsIdeal (base M) (memFamily M) where
  lower _ _ _ hab hb := (holds_memFamily M _ _).mpr
    ((laws M).lower ((holds_memFamily M _ _).mp hb) ((relates_base M _ _).mp hab))
  inhabited j := ((laws M).inhabited j).map fun _ _ ⟨p, hp⟩ => ⟨p, (holds_memFamily M _ _).mpr hp⟩
  directed _ _ _ ha hb := ((laws M).directed ((holds_memFamily M _ _).mp ha)
    ((holds_memFamily M _ _).mp hb)).map fun _ _ ⟨r, hr, har, hbr⟩ =>
      ⟨r, (holds_memFamily M _ _).mpr hr, (relates_base M _ _).mpr har,
        (relates_base M _ _).mpr hbr⟩

/-- Observation evaluation as a family of subobjects of `P` over `G`. -/
def evFamily : Subobject (M.carrier OCSort.gen ⊗ M.carrier OCSort.obs) :=
  pull (lift (lift (toUnit _) (snd _ _)) (fst _ _) :
    _ ⟶ ctx M.carrier [OCSort.gen, OCSort.obs]) (M.rel OCRel.ev)

omit [MonoidalClosed C] in
theorem holds_evFamily {T : C} (p : T ⟶ M.carrier OCSort.gen) (g : T ⟶ M.carrier OCSort.obs) :
    Family.Holds (evFamily M) p g ↔ Ev M.toStructure g p := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift p g ≫ lift (lift (toUnit _) (snd _ _)) (fst _ _) :
      T ⟶ (𝟙_ C ⊗ M.carrier OCSort.obs) ⊗ M.carrier OCSort.gen) =
      lift (lift (toUnit T) g) p := by
    simp
  exact Iff.of_eq (congrArg (M.rel OCRel.ev).Factors e)

omit [MonoidalClosed C] in
theorem isUpper : Upper.IsUpper (base M) (evFamily M) := fun _ _ _ _ hpq hp =>
  (holds_evFamily M _ _).mpr ((laws M).upper ((holds_evFamily M _ _).mp hp)
    ((relates_base M _ _).mp hpq))

/-- The upper predicate `U(g, -)` named by an observation generator. -/
def generator : M.carrier OCSort.obs ⟶ (Upper.obj (base M)).carrier :=
  Upper.encode (base M) (evFamily M) (isUpper M)

theorem mem_generator {T : C} (p : T ⟶ M.carrier OCSort.gen) (g : T ⟶ M.carrier OCSort.obs) :
    Upper.Mem (base M) p (g ≫ generator M) ↔ Ev M.toStructure g p := by
  exact (Upper.mem_encode (base M) (evFamily M) (isUpper M) p g).trans (holds_evFamily M p g)

/-- The rows `I : C → Idl P`. -/
def cover : M.carrier OCSort.idx ⟶ (Ideal.obj (base M)).carrier :=
  Ideal.encode (base M) (memFamily M) (isIdeal M)

theorem mem_cover {T : C} (p : T ⟶ M.carrier OCSort.gen) (c : T ⟶ M.carrier OCSort.idx) :
    Ideal.Mem (base M) p (c ≫ cover M) ↔ Mem M.toStructure c p := by
  exact (Ideal.mem_encode (base M) (memFamily M) (isIdeal M) p c).trans (holds_memFamily M p c)

/-- The directed-cover presentation `ℓ(c) ◁ I_c` of a model. -/
abbrev coverPresentation : CoverPresentation ρ where
  base := base M
  index := M.carrier OCSort.idx
  endpoint := endpoint M.toStructure
  cover := cover M

/-- The generating observations `{U(g, -) | g ∈ G}`. -/
def generators : Subobject (Upper.obj (base M)).carrier := imageSubobject (generator M)

/-- Cover compatibility makes every generator compatible (16.1). -/
theorem generators_le_compatible : generators M ≤ (coverPresentation M).compatible := by
  refine le_iff_holds.mpr fun T U hU => ?_
  rw [generators, factors_imageSubobject] at hU
  rw [← locally_holds_iff]
  refine hU.map fun S e ⟨g, hg⟩ => ?_
  rw [← hg, CoverPresentation.factors_compatible]
  intro T' e' c hc
  have hc' : Ev M.toStructure (e' ≫ g) (c ≫ endpoint M.toStructure) :=
    (mem_generator M _ (e' ≫ g)).mp (by rw [Category.assoc]; exact hc)
  refine ((laws M).compat hc').map fun V d ⟨p, hp, hpe⟩ => ⟨p, ?_, ?_⟩
  · have := (mem_cover M p (d ≫ c)).mpr hp
    simpa only [Category.assoc] using this
  · have := (mem_generator M p (d ≫ e' ≫ g)).mpr (by simpa only [Category.assoc] using hpe)
    simpa only [Category.assoc] using this

/-- An internal model of `ocTheory` as an observed directed-cover presentation. Its
observation structure is the observation closure of the generators (Section C.6). -/
@[reducible] def toObservedPresentation : ObservedPresentation ρ σ where
  pres := coverPresentation M
  obs := generated σ (base M) (generators M)
  isObservation := generated_isObservation _
  obs_compatible := generated_le
    (CoverPresentation.compatible_isObservation (coverPresentation M))
    (generators_le_compatible M)

end OCModel

end Interpretation

/-! ## Observed presentations as internal models -/

section Canonical

variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

open OCStructure

variable (X : ObservedPresentation ρ σ)

/-- The carriers of the model of a presentation: `P`, `C` and the observation object `O_P`. -/
@[reducible] def presCarrier : OCSort → C
  | .gen => X.pres.base.carrier
  | .idx => X.pres.index
  | .obs => (X.obs : C)

/-- The structure of a presentation: its endpoint map, order, rows and the evaluation of its
observations. -/
@[reducible] def presStructure : Structure ocSignature C where
  carrier := presCarrier X
  op _ := (snd (𝟙_ C) X.pres.index ≫ X.pres.endpoint :
    𝟙_ C ⊗ X.pres.index ⟶ X.pres.base.carrier)
  rel
    | .le => (pull (lift (fst _ _ ≫ snd _ _) (snd _ _) :
        (𝟙_ C ⊗ X.pres.base.carrier) ⊗ X.pres.base.carrier ⟶ _) X.pres.base.matrix :
        Subobject ((𝟙_ C ⊗ X.pres.base.carrier) ⊗ X.pres.base.carrier))
    | .mem => (pull (lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ X.pres.cover) :
        (𝟙_ C ⊗ X.pres.index) ⊗ X.pres.base.carrier ⟶ _) (Ideal.family X.pres.base) :
        Subobject ((𝟙_ C ⊗ X.pres.index) ⊗ X.pres.base.carrier))
    | .ev => (pull (lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ X.obs.arrow) :
        (𝟙_ C ⊗ (X.obs : C)) ⊗ X.pres.base.carrier ⟶ _) (Upper.family X.pres.base) :
        Subobject ((𝟙_ C ⊗ (X.obs : C)) ⊗ X.pres.base.carrier))
  pos R := Empty.elim R

variable {X}

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem presLe_iff {T : C} (p q : T ⟶ X.pres.base.carrier) :
    Le (presStructure X) p q ↔ X.pres.base.relates p q := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift (lift (toUnit T) p) q ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) :
      T ⟶ X.pres.base.carrier ⊗ X.pres.base.carrier) = lift p q := by
    simp
  exact Iff.of_eq (congrArg X.pres.base.matrix.Factors e)

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem presMem_iff {T : C} (c : T ⟶ X.pres.index) (p : T ⟶ X.pres.base.carrier) :
    Mem (presStructure X) c p ↔ Ideal.Mem X.pres.base p (c ≫ X.pres.cover) := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift (lift (toUnit T) c) p ≫ lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ X.pres.cover) :
      T ⟶ X.pres.base.carrier ⊗ (Ideal.obj X.pres.base).carrier) =
      lift p (c ≫ X.pres.cover) := by
    simp
  exact Iff.of_eq (congrArg (Ideal.family X.pres.base).Factors e)

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem presEv_iff {T : C} (g : T ⟶ (X.obs : C)) (p : T ⟶ X.pres.base.carrier) :
    Ev (presStructure X) g p ↔ Upper.Mem X.pres.base p (g ≫ X.obs.arrow) := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift (lift (toUnit T) g) p ≫ lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ X.obs.arrow) :
      T ⟶ X.pres.base.carrier ⊗ (Upper.obj X.pres.base).carrier) =
      lift p (g ≫ X.obs.arrow) := by
    simp
  exact Iff.of_eq (congrArg (Upper.family X.pres.base).Factors e)

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem presEndpoint : endpoint (presStructure X) = X.pres.endpoint := by
  change lift (toUnit _) (𝟙 _) ≫ snd (𝟙_ C) X.pres.index ≫ X.pres.endpoint = _
  rw [lift_snd_assoc, Category.id_comp]

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
/-- The structure of a presentation satisfies the axioms: its rows are ideals, its
observations are upper and compatible. -/
theorem presLaws : Laws (presStructure X) where
  refl _ p := (presLe_iff p p).mpr (X.pres.base.refl p)
  trans _ _ _ _ h₁ h₂ := (presLe_iff _ _).mpr
    (X.pres.base.trans ((presLe_iff _ _).mp h₁) ((presLe_iff _ _).mp h₂))
  inhabited _ c := (Ideal.inhabited X.pres.base (c ≫ X.pres.cover)).map fun _ e ⟨a, ha⟩ =>
    ⟨a, (presMem_iff _ _).mpr (by simpa only [Category.assoc] using ha)⟩
  lower _ _ _ _ hp hqp := (presMem_iff _ _).mpr
    (Ideal.lower X.pres.base ((presLe_iff _ _).mp hqp) ((presMem_iff _ _).mp hp))
  directed _ _ _ _ hp hq := (Ideal.directed X.pres.base ((presMem_iff _ _).mp hp)
    ((presMem_iff _ _).mp hq)).map fun _ e ⟨r, hr, h₁, h₂⟩ =>
      ⟨r, (presMem_iff _ _).mpr (by simpa only [Category.assoc] using hr),
        (presLe_iff _ _).mpr h₁, (presLe_iff _ _).mpr h₂⟩
  upper _ _ _ _ hp hpq := (presEv_iff _ _).mpr
    (Upper.upper X.pres.base ((presLe_iff _ _).mp hpq) ((presEv_iff _ _).mp hp))
  compat T g c hc := by
    have hc' : Upper.Mem X.pres.base (c ≫ X.pres.endpoint) (g ≫ X.obs.arrow) := by
      rw [← presEndpoint (X := X)]
      exact (presEv_iff _ _).mp hc
    have hcomp : X.pres.compatible.Factors (g ≫ X.obs.arrow) :=
      Subobject.factors_of_le _ X.obs_compatible (Subobject.factors_comp_arrow g)
    refine ((X.pres.factors_compatible _).mp hcomp (𝟙 T) c
      (by simpa only [Category.id_comp] using hc')).map fun _ d ⟨p, hp, hpu⟩ =>
        ⟨p, (presMem_iff _ _).mpr (by simpa only [Category.assoc] using hp),
          (presEv_iff _ _).mpr (by simpa only [Category.assoc, Category.id_comp] using hpu)⟩

variable (X)

/-- An observed presentation as an internal model of `ocTheory`: its generators, cover indices
and observation object, with the evaluation of observations. -/
@[reducible] def ofPresentation : Model (C := C) ρ σ ocTheory where
  toStructure := presStructure X
  pos_admissible R := Empty.elim R
  overt _ h := h.elim
  valid := (valid_iff _).mpr presLaws

end Canonical

section CanonicalIso

variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

open OCStructure OCModel

variable (X : ObservedPresentation ρ σ)

/-- The generators of the model of `X` carry the order of `X`. -/
def presBaseHom : base (ofPresentation X) ⟶ X.pres.base :=
  OmegaFunctor.ofArrow (𝟙 _) fun _ x y h => by
    rw [Category.comp_id, Category.comp_id]
    exact (presLe_iff x y).mp ((relates_base (ofPresentation X) x y).mp h)

/-- The inverse comparison of generators. -/
def presBaseInv : X.pres.base ⟶ base (ofPresentation X) :=
  OmegaFunctor.ofArrow (𝟙 _) fun _ x y h => by
    rw [Category.comp_id, Category.comp_id]
    exact (relates_base (ofPresentation X) x y).mpr ((presLe_iff x y).mpr h)

theorem generator_ofPresentation :
    X.obs.arrow ≫ Upper.comap (presBaseHom X) = generator (ofPresentation X) := by
  refine Upper.ext _ fun T e p => ?_
  rw [← Category.assoc, Upper.mem_comap, mem_generator (ofPresentation X), presEv_iff]
  change Upper.Mem X.pres.base (p ≫ 𝟙 _) _ ↔ _
  rw [Category.comp_id]

theorem generator_comap_presBaseInv :
    generator (ofPresentation X) ≫ Upper.comap (presBaseInv X) = X.obs.arrow := by
  refine Upper.ext _ fun T e p => ?_
  rw [← Category.assoc, Upper.mem_comap, mem_generator (ofPresentation X), presEv_iff]
  change Upper.Mem X.pres.base (p ≫ 𝟙 _) _ ↔ _
  rw [Category.comp_id]

theorem presBaseHom_isObsMap : (toObservedPresentation (ofPresentation X)).IsObsMap
    X.completion (presBaseHom X ≫ X.pres.unitHom) := by
  refine ObservedPresentation.isObsMap_of_presMap (X := toObservedPresentation (ofPresentation X))
    (Y := X) (presBaseHom X) (𝟙 X.pres.index) ?_ ?_ ?_
  · intro T c
    change X.pres.base.relates (c ≫ endpoint (presStructure X) ≫ 𝟙 _) (c ≫ 𝟙 _ ≫ X.pres.endpoint)
    rw [presEndpoint, Category.comp_id, Category.id_comp]
    exact X.pres.base.refl _
  · intro T c q hq
    refine Locally.here ⟨q, ?_, ?_⟩
    · rw [Category.id_comp]
      rw [Category.id_comp] at hq
      exact (mem_cover (ofPresentation X) q c).mpr ((presMem_iff (X := X) c q).mpr hq)
    · change X.pres.base.relates (𝟙 T ≫ q) (q ≫ 𝟙 _)
      rw [Category.id_comp, Category.comp_id]
      exact X.pres.base.refl q
  · intro T V hV
    change (generated σ _ (generators (ofPresentation X))).Factors _
    rw [← Subobject.factorThru_arrow _ _ hV, Category.assoc, generator_ofPresentation]
    exact Subobject.factors_of_le _ (le_generated _) (imageSubobject_factors_comp_self _ _)

theorem presBaseInv_isObsMap : X.IsObsMap (toObservedPresentation (ofPresentation X)).completion
    (presBaseInv X ≫ (toObservedPresentation (ofPresentation X)).pres.unitHom) := by
  refine ObservedPresentation.isObsMap_of_presMap (X := X)
    (Y := toObservedPresentation (ofPresentation X)) (presBaseInv X) (𝟙 X.pres.index) ?_ ?_ ?_
  · intro T c
    refine (relates_base (ofPresentation X) _ _).mpr ((presLe_iff _ _).mpr ?_)
    change X.pres.base.relates (c ≫ X.pres.endpoint ≫ 𝟙 _) (c ≫ 𝟙 _ ≫ endpoint (presStructure X))
    rw [presEndpoint, Category.comp_id, Category.id_comp]
    exact X.pres.base.refl _
  · intro T c q hq
    refine Locally.here ⟨q, ?_, ?_⟩
    · rw [Category.id_comp]
      rw [Category.id_comp] at hq
      exact (presMem_iff (X := X) c q).mp ((mem_cover (ofPresentation X) q c).mp hq)
    · change (base (ofPresentation X)).relates (𝟙 T ≫ q) (q ≫ 𝟙 _)
      rw [Category.id_comp, Category.comp_id]
      exact (base (ofPresentation X)).refl q
  · intro T V hV
    have hV' : Family.Holds (closure σ _ (globalFamily (generators (ofPresentation X)))) V
        (toUnit T) := by
      rw [← globalFamily_generated, holds_globalFamily]
      exact hV
    refine (holds_globalFamily ..).mp (comap_closure (presBaseInv X) X.isObservation
      (fun T' V' j hV' => ?_) hV')
    rw [holds_globalFamily] at hV' ⊢
    rw [generators, factors_imageSubobject] at hV'
    rw [← locally_holds_iff]
    refine hV'.map fun S d ⟨g, hg⟩ => ?_
    rw [← Category.assoc, ← hg, Category.assoc, generator_comap_presBaseInv]
    exact Subobject.factors_comp_arrow g

/-- **Every observed presentation is the interpretation of an internal model of `ocTheory`**,
up to isomorphism in `Cov_Σ`. -/
def ofPresentationIso : toObservedPresentation (ofPresentation X) ≅ X :=
  ObservedPresentation.isoOfPresMaps (presBaseHom X) (presBaseInv X)
    (OmegaFunctor.ext (Category.id_comp _)) (OmegaFunctor.ext (Category.id_comp _))
    (presBaseHom_isObsMap X) (presBaseInv_isObsMap X)

end CanonicalIso

section ModelIso

variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

namespace OCModel

open OCStructure

variable {M N : Model (C := C) ρ σ ocTheory}

/-- A homomorphism of models is monotone on generators. -/
def baseMap (f : M ⟶ N) : base M ⟶ base N :=
  OmegaFunctor.ofArrow (f.map OCSort.gen) fun _ _ _ h =>
    (relates_base N _ _).mpr (le_map f ((relates_base M _ _).mp h))

omit [MonoidalClosed C] in
theorem map_hom_inv (e : M ≅ N) (s : OCSort) : e.hom.map s ≫ e.inv.map s = 𝟙 _ := by
  have := congrArg (fun f : M ⟶ M => f.map s) e.hom_inv_id
  simpa only [Model.comp_map, Model.id_map] using this

omit [MonoidalClosed C] in
theorem map_inv_hom (e : M ≅ N) (s : OCSort) : e.inv.map s ≫ e.hom.map s = 𝟙 _ :=
  map_hom_inv e.symm s

theorem generator_comap_baseMap (e : M ≅ N) :
    generator N ≫ Upper.comap (baseMap e.hom) = e.inv.map OCSort.obs ≫ generator M := by
  refine Upper.ext _ fun T d p => ?_
  rw [← Category.assoc, Upper.mem_comap, mem_generator, ← Category.assoc, mem_generator]
  change Ev N.toStructure d (p ≫ e.hom.map _) ↔ _
  constructor
  · intro h
    have := ev_map e.inv h
    rwa [Category.assoc, map_hom_inv, Category.comp_id] at this
  · intro h
    have := ev_map e.hom h
    rwa [Category.assoc, map_inv_hom, Category.comp_id] at this

theorem isObsMap_of_iso (e : M ≅ N) :
    (toObservedPresentation M).IsObsMap (toObservedPresentation N).completion
      (baseMap e.hom ≫ (toObservedPresentation N).pres.unitHom) := by
  refine ObservedPresentation.isObsMap_of_presMap (X := toObservedPresentation M)
    (Y := toObservedPresentation N) (baseMap e.hom) (e.hom.map OCSort.idx) ?_ ?_ ?_
  · intro T c
    change (base N).relates (c ≫ endpoint M.toStructure ≫ e.hom.map _)
      (c ≫ e.hom.map _ ≫ endpoint N.toStructure)
    rw [endpoint_map]
    exact (base N).refl _
  · intro T c q hq
    refine Locally.here ⟨q ≫ e.inv.map OCSort.gen, ?_, ?_⟩
    · rw [Category.id_comp]
      have hq' := (mem_cover N q (c ≫ e.hom.map _)).mp (by simpa only [Category.assoc] using hq)
      have := mem_map e.inv hq'
      rw [Category.assoc, map_hom_inv, Category.comp_id] at this
      exact (mem_cover M _ c).mpr this
    · change (base N).relates (𝟙 T ≫ q) ((q ≫ e.inv.map _) ≫ e.hom.map _)
      rw [Category.id_comp, Category.assoc, map_inv_hom, Category.comp_id]
      exact (base N).refl q
  · intro T V hV
    have hV' : Family.Holds (closure σ _ (globalFamily (generators N))) V (toUnit T) := by
      rw [← globalFamily_generated, holds_globalFamily]
      exact hV
    refine (holds_globalFamily ..).mp (comap_closure (baseMap e.hom)
      (generated_isObservation (σ := σ) (generators M)) (fun T' V' j hV' => ?_) hV')
    rw [holds_globalFamily] at hV' ⊢
    rw [generators, factors_imageSubobject] at hV'
    rw [← locally_holds_iff]
    refine hV'.map fun S d ⟨g, hg⟩ => ?_
    rw [← Category.assoc, ← hg, Category.assoc, generator_comap_baseMap, ← Category.assoc]
    exact Subobject.factors_of_le _ (le_generated _) (imageSubobject_factors_comp_self _ _)

/-- Isomorphic models give isomorphic presentations in `Cov_Σ`. -/
def isoOfIso (e : M ≅ N) : toObservedPresentation M ≅ toObservedPresentation N :=
  ObservedPresentation.isoOfPresMaps (baseMap e.hom) (baseMap e.inv)
    (OmegaFunctor.ext (map_hom_inv e _)) (OmegaFunctor.ext (map_inv_hom e _))
    (isObsMap_of_iso e) (isObsMap_of_iso e.symm)

end OCModel

end ModelIso

end ObservedCoverTheory

end EffectiveDomainTheory
