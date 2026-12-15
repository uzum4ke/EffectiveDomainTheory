import EffectiveDomainTheory.ObservedCovers
import EffectiveDomainTheory.Signatures

/-!
# Observed directed-cover presentations as finitary models (§5.4.3)

The order, cover endpoints, row membership and observation generators of Definition 4.27 form
finitary presentation data. The observed directed-cover theory `ocTheory` has three sorts:
generators `P`, cover indices `C` and observation generators `G`. Its one operation is the
endpoint `ℓ : C → P`. Its three ordinary relations are the order `≤`, row membership
`I_c(p)` and observation evaluation `U(g, p)`. Its axioms are the following sequents:

* reflexivity and transitivity of the order;
* row ideality `⊤ ⊢_c ∃p I_c(p)`, `I_c(p) ∧ q ≤ p ⊢ I_c(q)` and
  `I_c(p) ∧ I_c(q) ⊢ ∃r [I_c(r) ∧ p ≤ r ∧ q ≤ r]`;
* upperness `U(g, p) ∧ p ≤ q ⊢ U(g, q)`;
* cover compatibility `U(g, ℓ(c)) ⊢ ∃p [I_c(p) ∧ U(g, p)]`.

An internal model is interpreted as an observed presentation (`Model.toObservedPresentation`).
The rows become the family `I : C → Idl P`. The observation structure is the observation
closure of the generators (Section C.6). The closure consists of compatible predicates,
because compatible predicates form an observation structure (`compatible_isObservation`).
Neither the completed carrier nor its ideal object is a generating sort. They are formed
internally by the completion of Lemma 4.28.

Every observed presentation arises this way up to isomorphism in `Cov_Σ`
(`ObservedPresentation.toModel`, `toModel_iso`). Isomorphic models give isomorphic
presentations (`Model.toObservedPresentationIso`).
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
    Upper.Mem P r (t ≫ lift U V ≫ Upper.meet P) ↔ Upper.Mem P r (t ≫ U) ∧ Upper.Mem P r (t ≫ V) := by
  rw [← Category.assoc, comp_lift, Upper.mem_meet]

theorem mem_constant_transfer {P : OmegaCat ρ} (p q : Γ ⟶ P.carrier) (t : Γ ⟶ Ω) :
    Upper.Mem P p (t ≫ Upper.constant P) → Upper.Mem P q (t ≫ Upper.constant P) := by
  rw [Upper.mem_constant, Upper.mem_constant]
  exact id

/-- The compatible predicates (4.8) of a cover presentation form an observation structure:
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

end ObservedPresentation

end EffectiveDomainTheory
