import EffectiveDomainTheory.DomainTheory.CoverTrace
import EffectiveDomainTheory.DomainTheory.EffectiveLimits

/-!
# Observed directed-cover presentations (Theorems 16.3 and 16.4)

An observed presentation is a directed-cover presentation `(P, C, ℓ, I)` together with an
observation structure `O_P` consisting of compatible upper predicates (Definition 16.1).
The completion `D_C(P)` carries `O_{D_C(P)} = {ū | u ∈ O_P}`. By the trace isomorphism (16.2)
this is the family of Scott opens of `D_C(P)` whose trace along `η_C` lies in `O_P`; we take
that as the definition and prove the displayed description (`factors_dcObs_iff_ext`).
Extension preserves constants, meets and overt unions because Scott opens and traces do:
`O_{D_C(P)}` is the meet of the inverse image of `O_P` along `η_C` and of `Sc(D_C(P))`, both
observation structures.

Theorem 16.3: restriction along `η_C` is a natural order isomorphism between effective maps
`D_C(P) → E` and monotone `f : P → E` respecting the covers, with `V f ∈ O_P` uniformly for
`V ∈ O_E`. Every clause is stated at generalized elements, so the comparison commutes with
substitution in parameters.

Theorem 16.4: every effective dcpo `D` is recovered from its canonical presentation
`P = D, C = Idl D, I_c = c, ℓ(c) = sup c, O_P = O_D`. For it, respecting covers is Scott
continuity and compatibility is Scott openness. Observed presentations, with arrows the
cover-preserving observation maps of generators into completed targets composed by extension,
form a locally ordered category `Cov_Σ ≃ EDcpo_Σ`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- Observation structures are closed under binary intersection. -/
theorem IsObservation.inf {P : OmegaCat ρ} {O₁ O₂ : Subobject ((Upper.obj P).carrier ⊗ J)}
    (h₁ : IsObservation σ P O₁) (h₂ : IsObservation σ P O₂) :
    IsObservation σ P (O₁ ⊓ O₂) where
  constant j s := (holds_inf ..).mpr ⟨h₁.constant j s, h₂.constant j s⟩
  top j := (holds_inf ..).mpr ⟨h₁.top j, h₂.top j⟩
  meet j _ _ hU hV := (holds_inf ..).mpr
    ⟨h₁.meet j ((holds_inf ..).mp hU).1 ((holds_inf ..).mp hV).1,
      h₂.meet j ((holds_inf ..).mp hU).2 ((holds_inf ..).mp hV).2⟩
  union j S hS ho := (holds_inf ..).mpr
    ⟨h₁.union j S (fun _ e U hU => ((holds_inf ..).mp (hS e U hU)).1) ho,
      h₂.union j S (fun _ e U hU => ((holds_inf ..).mp (hS e U hU)).2) ho⟩

/-- A monotone map between dcpos satisfies `sup f[I] ≤ f(sup I)`. -/
theorem Ideal.map_sup_le {D E : Ideal.Algebra ρ} (f : D.A ⟶ E.A) :
    Ideal.completionFunctor.map f ≫ E.a ≤ D.a ≫ f := by
  intro T I
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp, ← Category.assoc]
  apply (Ideal.algebra_sup_le E _ _).mpr
  intro T' e q hq
  rw [← Category.assoc, Ideal.mem_lowerImage] at hq
  apply E.A.relates_of_locally
  refine hq.map fun _ d ⟨p, hp, hqp⟩ => ?_
  have h1 := f.map_rel (Ideal.le_sup D hp)
  exact E.A.trans hqp (by simpa only [Category.assoc] using h1)

namespace ObservedDcpo

/-- The local order on effective maps: pointwise order of the underlying maps. -/
instance homPreorder (X Y : ObservedDcpo ρ σ) : Preorder (X ⟶ Y) where
  le f g := f.map ≤ g.map
  le_refl f := le_refl f.map
  le_trans _ _ _ h k := le_trans h k

end ObservedDcpo

/-- Definition 16.1: an observed directed-cover presentation. The observation structure
`O_P` consists of compatible upper predicates (16.1). -/
structure ObservedPresentation (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) where
  pres : CoverPresentation ρ
  obs : Subobject (Upper.obj pres.base).carrier
  isObservation : IsObservationStructure σ pres.base obs
  obs_compatible : obs ≤ pres.compatible

namespace ObservedPresentation

variable (X : ObservedPresentation ρ σ)

/-! ## The observations of the completion -/

/-- `O_{D_C(P)}`: the Scott opens of `D_C(P)` whose trace along `η_C` lies in `O_P`. -/
def dcObs : Subobject (Upper.obj X.pres.dcCat).carrier :=
  pull (Upper.comap X.pres.unitHom) X.obs ⊓ Upper.scottLocus X.pres.dcpo

theorem factors_dcObs (V : Γ ⟶ (Upper.obj X.pres.dcCat).carrier) :
    X.dcObs.Factors V ↔
      X.obs.Factors (V ≫ Upper.comap X.pres.unitHom) ∧ Upper.IsScott X.pres.dcpo V := by
  rw [dcObs, holds_inf, holds_pull, Upper.factors_scottLocus]

/-- Theorem 16.3: `O_{D_C(P)} = {ū | u ∈ O_P}`. -/
theorem factors_dcObs_iff_ext (V : Γ ⟶ (Upper.obj X.pres.dcCat).carrier) :
    X.dcObs.Factors V ↔ ∃ u, X.obs.Factors u ∧ u ≫ X.pres.traceExt = V := by
  rw [factors_dcObs]
  constructor
  · rintro ⟨hu, hV⟩
    exact ⟨_, hu, X.pres.scott_eq_traceExt hV⟩
  · rintro ⟨u, hu, rfl⟩
    have hc := Subobject.factors_of_le u X.obs_compatible hu
    refine ⟨?_, X.pres.traceExt_isScott hc⟩
    rw [X.pres.trace_traceExt hc]
    exact hu

theorem traceExt_mem {u : Γ ⟶ (Upper.obj X.pres.base).carrier} (hu : X.obs.Factors u) :
    X.dcObs.Factors (u ≫ X.pres.traceExt) :=
  (X.factors_dcObs_iff_ext _).mpr ⟨u, hu, rfl⟩

theorem globalFamily_dcObs :
    globalFamily X.dcObs = pull (Upper.comap X.pres.unitHom ▷ 𝟙_ C) (globalFamily X.obs) ⊓
      globalFamily (Upper.scottLocus X.pres.dcpo) := by
  apply Matrix.eq_of_pairs
  intro T U j
  simp only [holds_inf, holds_pull, lift_whiskerRight, lift_fst]
  rw [dcObs, holds_inf, holds_pull]

/-- Theorem 16.3: `O_{D_C(P)}` is an observation structure. Extension preserves constants,
finite meets and overt unions, by uniqueness in (16.2). -/
theorem dcObs_isObservation : IsObservationStructure σ X.pres.dcCat X.dcObs := by
  rw [IsObservationStructure, globalFamily_dcObs]
  exact (X.isObservation.comap X.pres.unitHom).inf (Upper.scottLocus_isObservation X.pres.dcpo)

/-- Theorem 16.3: the completion `(D_C(P), O_{D_C(P)})`, an observed dcpo. -/
abbrev completion : ObservedDcpo ρ σ where
  dcpo := X.pres.dcpo
  obs := X.dcObs
  isObservation := X.dcObs_isObservation
  scott _ V hV := ((X.factors_dcObs V).mp hV).2

/-- The completion as an effective dcpo, an algebra of the lifted completion monad. -/
abbrev effCompletion : EffectiveDcpo ρ σ :=
  EffectiveDcpo.ofObservedDcpo.obj X.completion

/-! ## The universal property (Theorem 16.3) -/

variable (E : ObservedDcpo ρ σ)

/-- The right-hand side of Theorem 16.3: a monotone map `P → E` respecting the covers, with
`V f ∈ O_P` uniformly for `V ∈ O_E`. -/
structure IsObsMap (f : X.pres.base ⟶ E.dcpo.A) : Prop where
  respects : X.pres.Respects (D := E.dcpo) f
  preserves : ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj E.dcpo.A).carrier), E.obs.Factors V →
    X.obs.Factors (V ≫ Upper.comap f)

variable {X E}

/-- The restriction of an effective map along `η_C` has the observation property. -/
theorem isObsMap_restrict (g : X.completion ⟶ E) :
    X.IsObsMap E (X.pres.unitHom ≫ g.map.f) where
  respects := X.pres.respects_comp g.map
  preserves _ V hV := by
    have h := ((X.factors_dcObs _).mp (g.preserves V hV)).1
    rwa [Upper.comap_comp, ← Category.assoc]

/-- The extension of a map with the observation property is effective: `V f̄ = (V f)‾`. -/
def extend {f : X.pres.base ⟶ E.dcpo.A} (hf : X.IsObsMap E f) : X.completion ⟶ E :=
  ⟨X.pres.extension f hf.respects, fun _ V hV => by
    apply (X.factors_dcObs _).mpr
    refine ⟨?_, (E.scott V hV).invImage _⟩
    rw [Category.assoc, ← Upper.comap_comp, X.pres.unit_extension]
    exact hf.preserves V hV⟩

@[simp] theorem extend_map {f : X.pres.base ⟶ E.dcpo.A} (hf : X.IsObsMap E f) :
    (X.extend hf).map = X.pres.extension f hf.respects := rfl

@[simp] theorem unit_extend {f : X.pres.base ⟶ E.dcpo.A} (hf : X.IsObsMap E f) :
    X.pres.unitHom ≫ (X.extend hf).map.f = f :=
  X.pres.unit_extension f hf.respects

/-- Effective maps out of the completion agree when they agree on generators. -/
theorem hom_ext_unit {g h : X.completion ⟶ E}
    (e : X.pres.unitHom ≫ g.map.f = X.pres.unitHom ≫ h.map.f) : g = h :=
  ObservedDcpo.Hom.ext (X.pres.hom_ext_unit e)

variable (X E)

/-- **Theorem 16.3 (observed cover universal property).** Restriction along `η_C` is an order
isomorphism between effective maps `D_C(P) → E` and monotone maps `f : P → E` respecting the
covers with `V f ∈ O_P` uniformly for `V ∈ O_E`. -/
def restrictIso : (X.completion ⟶ E) ≃o {f : X.pres.base ⟶ E.dcpo.A // X.IsObsMap E f} where
  toFun g := ⟨X.pres.unitHom ≫ g.map.f, isObsMap_restrict g⟩
  invFun f := X.extend f.property
  left_inv _ := hom_ext_unit (unit_extend _)
  right_inv f := Subtype.ext (unit_extend f.property)
  map_rel_iff' := (X.pres.restrictIso E.dcpo).map_rel_iff'

@[simp] theorem restrictIso_apply (g : X.completion ⟶ E) :
    (X.restrictIso E g).val = X.pres.unitHom ≫ g.map.f := rfl

@[simp] theorem restrictIso_symm_apply (f : {f : X.pres.base ⟶ E.dcpo.A // X.IsObsMap E f}) :
    (X.restrictIso E).symm f = X.extend f.property := rfl

variable {X E}

/-- Naturality of Theorem 16.3 in the target: extension commutes with postcomposition. -/
theorem extend_comp {F : ObservedDcpo ρ σ} {f : X.pres.base ⟶ E.dcpo.A} (hf : X.IsObsMap E f)
    (k : E ⟶ F) (hfk : X.IsObsMap F (f ≫ k.map.f)) : X.extend hfk = X.extend hf ≫ k :=
  hom_ext_unit (by
    rw [unit_extend, ObservedDcpo.comp_map, Monad.Algebra.comp_f, ← Category.assoc,
      unit_extend])

theorem restrictIso_comp {F : ObservedDcpo ρ σ} (g : X.completion ⟶ E) (k : E ⟶ F) :
    (X.restrictIso F (g ≫ k)).val = (X.restrictIso E g).val ≫ k.map.f :=
  (Category.assoc ..).symm

/-! ## The presentation category `Cov_Σ` -/

/-- An arrow `X → Y` of `Cov_Σ`: a cover-preserving observation map from the generators of
`X` into the completed target `D_C'(Q)`. Arrows need not take generators to generators. -/
abbrev CovHom (X Y : ObservedPresentation ρ σ) :=
  {f : X.pres.base ⟶ Y.completion.dcpo.A // X.IsObsMap Y.completion f}

/-- `η_C` is an arrow of `Cov_Σ`, the identity. -/
theorem isObsMap_unit (X : ObservedPresentation ρ σ) :
    X.IsObsMap X.completion X.pres.unitHom := by
  have h := isObsMap_restrict (𝟙 X.completion)
  have e : X.pres.unitHom ≫ (𝟙 X.completion : X.completion ⟶ X.completion).map.f =
      X.pres.unitHom := Category.comp_id _
  rwa [e] at h

/-- Composition by extension: `g ∘ f = ḡ f`. -/
theorem isObsMap_comp {X Y Z : ObservedPresentation ρ σ} (f : CovHom X Y) (g : CovHom Y Z) :
    X.IsObsMap Z.completion (f.val ≫ (Y.extend g.property).map.f) := by
  have h := isObsMap_restrict (X.extend f.property ≫ Y.extend g.property)
  have e : X.pres.unitHom ≫
      (X.extend f.property ≫ Y.extend g.property : X.completion ⟶ Z.completion).map.f =
      f.val ≫ (Y.extend g.property).map.f := by
    rw [ObservedDcpo.comp_map, Monad.Algebra.comp_f, ← Category.assoc, unit_extend]
  rwa [e] at h

theorem extend_unit (X : ObservedPresentation ρ σ) :
    X.extend (isObsMap_unit X) = 𝟙 X.completion :=
  hom_ext_unit (by rw [unit_extend, ObservedDcpo.id_map, Monad.Algebra.id_f, Category.comp_id])

theorem extend_compHom {X Y Z : ObservedPresentation ρ σ} (f : CovHom X Y) (g : CovHom Y Z) :
    X.extend (isObsMap_comp f g) = X.extend f.property ≫ Y.extend g.property :=
  extend_comp f.property (Y.extend g.property) _

/-- **The locally ordered category `Cov_Σ`** of observed presentations. The identity is
`η_C`, and arrows compose by extension. -/
instance : Category (ObservedPresentation ρ σ) where
  Hom := CovHom
  id X := ⟨X.pres.unitHom, isObsMap_unit X⟩
  comp {_ Y _} f g := ⟨f.val ≫ (Y.extend g.property).map.f, isObsMap_comp f g⟩
  id_comp f := Subtype.ext (unit_extend f.property)
  comp_id {_ Y} f := Subtype.ext (by
    change f.val ≫ (Y.extend (isObsMap_unit Y)).map.f = f.val
    rw [extend_unit, ObservedDcpo.id_map, Monad.Algebra.id_f, Category.comp_id])
  assoc {_ X Y _} f g h := Subtype.ext (by
    change (f.val ≫ (X.extend g.property).map.f) ≫ (Y.extend h.property).map.f =
      f.val ≫ (X.extend (isObsMap_comp g h)).map.f
    rw [extend_compHom, ObservedDcpo.comp_map, Monad.Algebra.comp_f, Category.assoc])

@[simp] theorem id_val (X : ObservedPresentation ρ σ) : (𝟙 X : X ⟶ X).val = X.pres.unitHom := rfl

@[simp] theorem comp_val {X Y Z : ObservedPresentation ρ σ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ (Y.extend g.property).map.f := rfl

instance {X Y : ObservedPresentation ρ σ} : Preorder (X ⟶ Y) :=
  inferInstanceAs (Preorder (CovHom X Y))

/-- Completion `Cov_Σ ⥤ EDcpo_Σ` (with effective dcpos as observed dcpos, Theorem 13.5):
`X ↦ D_C(P)`, acting on arrows by extension. -/
def completionFunctor : ObservedPresentation ρ σ ⥤ ObservedDcpo ρ σ where
  obj X := X.completion
  map {X _} f := X.extend f.property
  map_id X := extend_unit X
  map_comp f g := extend_compHom f g

/-- Full faithfulness is the universal property of Theorem 16.3. -/
def completionFullyFaithful : (completionFunctor (ρ := ρ) (σ := σ)).FullyFaithful where
  preimage {X Y} g := X.restrictIso Y.completion g
  map_preimage {X Y} g := (X.restrictIso Y.completion).symm_apply_apply g
  preimage_map {X Y} f := (X.restrictIso Y.completion).apply_symm_apply f

/-- Theorem 16.4: completion preserves and reflects the local order. -/
theorem completionFunctor_order {X Y : ObservedPresentation ρ σ} (f g : X ⟶ Y) :
    completionFunctor.map f ≤ completionFunctor.map g ↔ f ≤ g :=
  (X.restrictIso Y.completion).symm.le_iff_le

end ObservedPresentation

/-! ## The canonical presentation (Theorem 16.4) -/

namespace CoverPresentation

/-- The canonical presentation of a dcpo: `P = D`, `C = Idl D`, `I_c = c`, `ℓ(c) = sup c`. -/
abbrev canonical (D : Ideal.Algebra ρ) : CoverPresentation ρ where
  base := D.A
  index := (Ideal.obj D.A).carrier
  endpoint := D.a.arrow
  cover := 𝟙 _

/-- For the canonical presentation, a monotone map respects the covers precisely when
`f(sup I) ≤ sup f[I]`; with monotonicity this is Scott continuity. -/
theorem canonical_respects_iff {D E : Ideal.Algebra ρ} (f : D.A ⟶ E.A) :
    (canonical D).Respects (D := E) f ↔ Ideal.completionFunctor.map f ≫ E.a = D.a ≫ f := by
  constructor
  · intro h
    refine OmegaFunctor.eq_of_le_of_le (Ideal.algebra_separated E) (Ideal.map_sup_le f) ?_
    intro T I
    have hI : E.A.relates (I ≫ D.a.arrow ≫ f.arrow)
        (I ≫ 𝟙 _ ≫ (Ideal.completionFunctor.map f ≫ E.a).arrow) := h I
    rw [Category.id_comp] at hI
    exact hI
  · intro h T c
    change E.A.relates (c ≫ D.a.arrow ≫ f.arrow)
      (c ≫ 𝟙 _ ≫ (Ideal.completionFunctor.map f ≫ E.a).arrow)
    rw [Category.id_comp, h]
    exact E.A.refl _

/-- For the canonical presentation, compatible upper predicates (16.1) are exactly the Scott
opens (13.3). -/
theorem canonical_compatible_iff {D : Ideal.Algebra ρ} (u : Γ ⟶ (Upper.obj D.A).carrier) :
    (canonical D).compatible.Factors u ↔ Upper.IsScott D u := by
  rw [factors_compatible, Upper.isScott_iff_isOpen]
  constructor
  · intro h
    refine ⟨fun T j p q hpq hp => ?_, fun {T} j I hI => ?_⟩
    · rw [Family.holds_changeParam] at hp ⊢
      exact Upper.upper D.A hpq hp
    · rw [Family.holds_changeParam] at hI
      refine (h j I hI).map fun _ d ⟨p, hp, hpu⟩ => ⟨p, ?_, ?_⟩
      · have hp' : Ideal.Mem D.A p (d ≫ I ≫ 𝟙 _) := hp
        rwa [Category.comp_id] at hp'
      · rw [Family.holds_changeParam]
        simpa only [Category.assoc] using hpu
  · intro h T e c hc
    refine (h.inaccessible e c (by rw [Family.holds_changeParam]; exact hc)).map
      fun _ d ⟨p, hp, hpu⟩ => ⟨p, ?_, ?_⟩
    · change Ideal.Mem D.A p (d ≫ c ≫ 𝟙 _)
      rwa [Category.comp_id]
    · rw [Family.holds_changeParam] at hpu
      simpa only [Category.assoc] using hpu

end CoverPresentation

namespace ObservedPresentation

variable (D : ObservedDcpo ρ σ)

/-- Theorem 16.4: the canonical observed presentation of an effective dcpo, `O_P = O_D`. -/
abbrev canonical : ObservedPresentation ρ σ where
  pres := CoverPresentation.canonical D.dcpo
  obs := D.obs
  isObservation := D.isObservation
  obs_compatible := le_iff_holds.mpr fun _ U hU =>
    (CoverPresentation.canonical_compatible_iff U).mpr (D.scott U hU)

/-- For the canonical presentation, Theorem 16.3 is the universal property of `D` itself,
including its observations: the maps with the observation property are exactly the
underlying maps of effective maps `D → E`. -/
theorem canonical_isObsMap_iff (E : ObservedDcpo ρ σ) (f : D.dcpo.A ⟶ E.dcpo.A) :
    (canonical D).IsObsMap E f ↔ ∃ g : D ⟶ E, g.map.f = f := by
  constructor
  · intro h
    exact ⟨⟨⟨f, (CoverPresentation.canonical_respects_iff f).mp h.respects⟩, h.preserves⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(CoverPresentation.canonical_respects_iff g.map.f).mpr g.map.h, g.preserves⟩

/-- `η_C : D → D_C(D)` is Scott continuous for the canonical presentation. -/
def canonicalUnit : D.dcpo ⟶ (canonical D).pres.dcpo where
  f := (canonical D).pres.unitHom
  h := (CoverPresentation.canonical_respects_iff _).mp (canonical D).pres.respects_unitHom

/-- `η_C` as an effective map `D → D_C(D)`: its inverse image is the trace. -/
def unitMap : D ⟶ (canonical D).completion :=
  ⟨canonicalUnit D, fun _ V hV => (((canonical D).factors_dcObs V).mp hV).1⟩

theorem isObsMap_id : (canonical D).IsObsMap D (𝟙 D.dcpo.A) :=
  (canonical_isObsMap_iff D D _).mpr ⟨𝟙 D, rfl⟩

/-- The extension `D_C(D) → D` of the identity. -/
def counitMap : (canonical D).completion ⟶ D :=
  (canonical D).extend (isObsMap_id D)

/-- **Theorem 16.4.** Every effective dcpo is canonically recovered, with its observations,
from its canonical presentation. -/
def canonicalIso : (canonical D).completion ≅ D where
  hom := counitMap D
  inv := unitMap D
  hom_inv_id := hom_ext_unit (by
    change (canonical D).pres.unitHom ≫ (counitMap D).map.f ≫ (canonical D).pres.unitHom =
      (canonical D).pres.unitHom ≫ 𝟙 _
    rw [← Category.assoc, counitMap, unit_extend, Category.id_comp, Category.comp_id])
  inv_hom_id := ObservedDcpo.hom_ext (by
    change (canonical D).pres.unitHom ≫ ((canonical D).extend (isObsMap_id D)).map.f = 𝟙 _
    exact unit_extend _)

instance : (completionFunctor (ρ := ρ) (σ := σ)).EssSurj where
  mem_essImage D := ⟨canonical D, ⟨canonicalIso D⟩⟩

/-- **Theorem 16.4 (characterization of all effective dcpos).** Completion is a locally
ordered equivalence `Cov_Σ ≃ EDcpo_Σ`, with effective dcpos as observed dcpos. -/
def covEquiv : ObservedPresentation ρ σ ≌ ObservedDcpo ρ σ := by
  letI : (completionFunctor (ρ := ρ) (σ := σ)).IsEquivalence :=
    ⟨completionFullyFaithful.faithful, completionFullyFaithful.full, inferInstance⟩
  exact completionFunctor.asEquivalence

/-- Theorem 16.4 with `EDcpo_Σ` as the algebras of the lifted completion monad. -/
def covEquivEffective : ObservedPresentation ρ σ ≌ EffectiveDcpo ρ σ :=
  covEquiv.trans EffectiveDcpo.equivObservedDcpo.symm

/-- Theorem 16.4: the equivalence is locally ordered. -/
theorem covEquivEffective_order {X Y : ObservedPresentation ρ σ} (f g : X ⟶ Y) :
    covEquivEffective.functor.map f ≤ covEquivEffective.functor.map g ↔ f ≤ g :=
  completionFunctor_order f g

end ObservedPresentation

end EffectiveDomainTheory
