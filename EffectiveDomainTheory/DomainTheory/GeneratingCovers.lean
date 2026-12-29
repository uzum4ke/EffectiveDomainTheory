import EffectiveDomainTheory.DomainTheory.ObservedCovers

/-!
# Covers which present a given dcpo (§16)

Let `D` be an internal dcpo and let `ℓ : J → D`, `I : J → Idl D` be a family of covers on the
elements of `D`. The canonical presentation of `D` (Theorem 16.4) has all covers `sup I ◁ I`. The
given covers present `D` when they characterize Scott continuity. This depends only on the lower
subsets closed under them:

* `CoverPresentation.respects_mono`: if every lower subset closed under one family of covers is
  closed under a second, then every monotone map respecting the first respects the second. For
  `z = sup f[I]` the lower predicate `K(x) = [f(x) ≤ z]` is closed under the first family.
* `CoverPresentation.compatible_mono`: the same for compatible upper predicates.
* `CoverPresentation.canonical_coverClosed_le`: when `ℓ(c) = sup I_c`, the subsets closed under all
  directed suprema are closed under the covers.
* `Generates`: the converse, that a lower subset closed under the covers is closed under all
  directed suprema. `Generates.respects_iff`: then a monotone map is Scott continuous exactly when
  it respects the covers. `Generates.compatible_iff`: compatible predicates are the Scott opens.
* `Generates.completionIso`: the completion of the presentation, with the observations of `D`, is
  `D` with its specified observations; the inverse is `η_C`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ J J' : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace CoverPresentation

/-- The presentation on a preorder `P` with covers `ℓ(c) ◁ I_c`. -/
abbrev on (P : OmegaCat ρ) (ℓ : J ⟶ P.carrier) (I : J ⟶ (Ideal.obj P).carrier) :
    CoverPresentation ρ := ⟨P, J, ℓ, I⟩

variable {P : OmegaCat ρ} {ℓ : J ⟶ P.carrier} {I : J ⟶ (Ideal.obj P).carrier}
variable {ℓ' : J' ⟶ P.carrier} {I' : J' ⟶ (Ideal.obj P).carrier}

/-- The lower predicate `K(x) = [f(x) ≤ z]`. -/
def boundedBy {Q : OmegaCat ρ} (f : P ⟶ Q) (z : Γ ⟶ Q.carrier) : Γ ⟶ (Lower.obj P).carrier :=
  Lower.encode P (pull (lift (fst _ _ ≫ f.arrow) (snd _ _ ≫ z)) Q.matrix) (by
    intro T j a b hab hb
    change (pull _ _).Factors _ at hb
    change (pull _ _).Factors _
    rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc] at hb ⊢
    exact Q.trans (f.map_rel hab) hb)

theorem mem_boundedBy {Q : OmegaCat ρ} (f : P ⟶ Q) (z : Γ ⟶ Q.carrier) {T : C}
    (x : T ⟶ P.carrier) (e : T ⟶ Γ) :
    Lower.Mem P x (e ≫ boundedBy f z) ↔ Q.relates (x ≫ f.arrow) (e ≫ z) := by
  rw [boundedBy, Lower.mem_encode]
  change (pull _ _).Factors _ ↔ _
  rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

/-- `sup f[I_c] ≤ x` when every `f(p)`, `p ∈ I_c`, lies below `x`. -/
theorem map_sup_le_iff {E : Ideal.Algebra ρ} (f : P ⟶ E.A) (K : Γ ⟶ (Ideal.obj P).carrier)
    (x : Γ ⟶ E.A.carrier) :
    E.A.relates (K ≫ (Ideal.completionFunctor.map f ≫ E.a).arrow) x ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
        Ideal.Mem P p (e ≫ K) → E.A.relates (p ≫ f.arrow) (e ≫ x) := by
  rw [OmegaFunctor.arrow_comp]
  exact Ideal.push_sup_le E f K x

/-- If the lower subsets closed under the first covers are closed under the second, then a
monotone map respecting the first covers respects the second. -/
theorem respects_mono (h : (on P ℓ I).coverClosed ≤ (on P ℓ' I').coverClosed)
    {E : Ideal.Algebra ρ} {f : P ⟶ E.A} (hf : (on P ℓ I).Respects (D := E) f) :
    (on P ℓ' I').Respects (D := E) f := by
  intro T c
  let z : T ⟶ E.A.carrier := c ≫ I' ≫ (Ideal.completionFunctor.map f ≫ E.a).arrow
  have hz : z = (c ≫ I') ≫ (Ideal.completionFunctor.map f ≫ E.a).arrow :=
    (Category.assoc _ _ _).symm
  have hK : (on P ℓ I).coverClosed.Factors (boundedBy f z) := by
    refine ((on P ℓ I).factors_coverClosed _).mpr fun S e c₁ hc => ?_
    refine (mem_boundedBy f z _ e).mpr ?_
    have h1 := hf c₁
    rw [← Category.assoc, ← Category.assoc] at h1
    refine E.A.trans h1 ((map_sup_le_iff f _ _).mpr fun V d p hp => ?_)
    have h2 := hc d p (by simpa only [Category.assoc] using hp)
    rw [← Category.assoc] at h2
    simpa only [Category.assoc] using (mem_boundedBy f z p (d ≫ e)).mp h2
  have h3 := ((on P ℓ' I').factors_coverClosed _).mp (Subobject.factors_of_le _ h hK) (𝟙 T) c
    fun S d p hp => by
      rw [← Category.assoc]
      refine (mem_boundedBy f z p _).mpr ?_
      rw [Category.comp_id, hz]
      exact (map_sup_le_iff f (c ≫ I') _).mp (E.A.refl _) d p hp
  have h4 := (mem_boundedBy f z _ (𝟙 T)).mp h3
  rw [Category.id_comp, Category.assoc] at h4
  exact h4

/-- An ideal as a lower subset. -/
def lowerOf (K : Γ ⟶ (Ideal.obj P).carrier) : Γ ⟶ (Lower.obj P).carrier :=
  Lower.encode P (Family.changeParam (Ideal.family P) K) fun T j a b hab hb => by
    rw [Family.holds_changeParam] at hb ⊢
    exact Ideal.lower P hab hb

theorem mem_lowerOf (K : Γ ⟶ (Ideal.obj P).carrier) {T : C} (x : T ⟶ P.carrier) (e : T ⟶ Γ) :
    Lower.Mem P x (e ≫ lowerOf K) ↔ Ideal.Mem P x (e ≫ K) := by
  rw [lowerOf, Lower.mem_encode, Family.holds_changeParam]

/-- If the lower subsets closed under the first covers are closed under the second, then an upper
predicate compatible with the first covers is compatible with the second. -/
theorem compatible_mono (h : (on P ℓ I).coverClosed ≤ (on P ℓ' I').coverClosed) :
    (on P ℓ I).compatible ≤ (on P ℓ' I').compatible := by
  refine le_iff_holds.mpr fun Γ u hu => ((on P ℓ' I').factors_compatible u).mpr fun T e c hc => ?_
  have hv : (on P ℓ I).compatible.Factors (e ≫ u) := holds_precomp hu e
  have hK := Subobject.factors_of_le _ h
    ((on P ℓ I).residual_coverClosed hv (lowerOf (c ≫ I')))
  have h1 := ((on P ℓ' I').factors_coverClosed _).mp hK (𝟙 T) c fun S d p hp => by
    have h2 := (Lower.relates_iff P _ _).mp
      ((on P ℓ I).le_residual (lowerOf (c ≫ I')) (e ≫ u)) d p ((mem_lowerOf _ p d).mpr hp)
    rwa [Category.id_comp]
  have h3 := (CoverPresentation.holds_residualFamily (on P ℓ I) _ _ _ _).mp
    ((CoverPresentation.mem_residual (on P ℓ I) _ _ _ _).mp h1) (𝟙 T)
    (by simpa only [Category.id_comp] using hc)
  refine h3.map fun S d ⟨q, hq, hqu⟩ => ⟨q, ?_, ?_⟩
  · simp only [Category.id_comp] at hq
    exact (mem_lowerOf (c ≫ I') q d).mp hq
  · simpa only [Category.id_comp] using hqu

/-- When `ℓ(c) = sup I_c`, a lower subset closed under directed suprema is closed under the
covers. -/
theorem canonical_coverClosed_le {D : Ideal.Algebra ρ} {ℓ : J ⟶ D.A.carrier}
    {I : J ⟶ (Ideal.obj D.A).carrier} (hs : I ≫ D.a.arrow = ℓ) :
    (canonical D).coverClosed ≤ (on D.A ℓ I).coverClosed := by
  refine le_iff_holds.mpr fun Γ K hK => ((on D.A ℓ I).factors_coverClosed K).mpr
    fun T e c hc => ?_
  have h := ((canonical D).factors_coverClosed K).mp hK e (c ≫ I) fun S d p hp => by
    have hp' : Ideal.Mem D.A p (d ≫ (c ≫ I) ≫ 𝟙 _) := hp
    exact hc d p (by simpa only [Category.comp_id] using hp')
  have h' : Lower.Mem D.A ((c ≫ I) ≫ D.a.arrow) (e ≫ K) := h
  rwa [Category.assoc, hs] at h'

end CoverPresentation

open CoverPresentation

/-- The covers `ℓ(c) ◁ I_c` on the elements of a dcpo generate its directed suprema: each cover
is a supremum, and a lower subset closed under the covers is closed under directed suprema. -/
structure Generates (D : Ideal.Algebra ρ) (ℓ : J ⟶ D.A.carrier)
    (I : J ⟶ (Ideal.obj D.A).carrier) : Prop where
  sup : I ≫ D.a.arrow = ℓ
  closed : (on D.A ℓ I).coverClosed ≤ (canonical D).coverClosed

namespace Generates

variable {D : Ideal.Algebra ρ} {ℓ : J ⟶ D.A.carrier} {I : J ⟶ (Ideal.obj D.A).carrier}

/-- Generating covers characterize Scott continuity. -/
theorem respects_iff (h : Generates D ℓ I) {E : Ideal.Algebra ρ} (f : D.A ⟶ E.A) :
    (on D.A ℓ I).Respects (D := E) f ↔ Ideal.completionFunctor.map f ≫ E.a = D.a ≫ f :=
  ⟨fun hf => (canonical_respects_iff f).mp (respects_mono h.closed hf),
    fun hf => respects_mono (canonical_coverClosed_le h.sup) ((canonical_respects_iff f).mpr hf)⟩

/-- The predicates compatible with generating covers are the Scott opens. -/
theorem compatible_iff (h : Generates D ℓ I) (u : Γ ⟶ (Upper.obj D.A).carrier) :
    (on D.A ℓ I).compatible.Factors u ↔ Upper.IsScott D u := by
  rw [← canonical_compatible_iff]
  exact ⟨Subobject.factors_of_le u (compatible_mono h.closed),
    Subobject.factors_of_le u (compatible_mono (canonical_coverClosed_le h.sup))⟩

end Generates

namespace Generates

variable {D : ObservedDcpo ρ σ} {ℓ : J ⟶ D.dcpo.A.carrier} {I : J ⟶ (Ideal.obj D.dcpo.A).carrier}

/-- The observed presentation of `D` by generating covers, with `O_P = O_D`. -/
abbrev presentation (h : Generates D.dcpo ℓ I) : ObservedPresentation ρ σ where
  pres := on D.dcpo.A ℓ I
  obs := D.obs
  isObservation := D.isObservation
  obs_compatible := le_iff_holds.mpr fun _ U hU => (h.compatible_iff U).mpr (D.scott U hU)

/-- The maps out of the presentation are the effective maps out of `D`. -/
theorem isObsMap_iff (h : Generates D.dcpo ℓ I) (E : ObservedDcpo ρ σ)
    (f : D.dcpo.A ⟶ E.dcpo.A) : h.presentation.IsObsMap E f ↔ ∃ g : D ⟶ E, g.map.f = f :=
  ⟨fun hf => ⟨⟨⟨f, (h.respects_iff f).mp hf.respects⟩, hf.preserves⟩, rfl⟩, by
    rintro ⟨g, rfl⟩
    exact ⟨(h.respects_iff g.map.f).mpr g.map.h, g.preserves⟩⟩

/-- `η_C : D → D_C(D)` as an effective map. -/
def unitMap (h : Generates D.dcpo ℓ I) : D ⟶ h.presentation.completion :=
  ⟨⟨h.presentation.pres.unitHom, (h.respects_iff _).mp h.presentation.pres.respects_unitHom⟩,
    fun _ V hV => ((h.presentation.factors_dcObs V).mp hV).1⟩

theorem isObsMap_id (h : Generates D.dcpo ℓ I) : h.presentation.IsObsMap D (𝟙 D.dcpo.A) :=
  (h.isObsMap_iff D _).mpr ⟨𝟙 D, rfl⟩

/-- **Generating covers present `D`**, with its specified observations. -/
def completionIso (h : Generates D.dcpo ℓ I) : h.presentation.completion ≅ D where
  hom := h.presentation.extend h.isObsMap_id
  inv := h.unitMap
  hom_inv_id := ObservedPresentation.hom_ext_unit (by
    change h.presentation.pres.unitHom ≫ (h.presentation.extend h.isObsMap_id).map.f ≫
      h.presentation.pres.unitHom = h.presentation.pres.unitHom ≫ 𝟙 _
    rw [← Category.assoc, ObservedPresentation.unit_extend, Category.id_comp, Category.comp_id])
  inv_hom_id := ObservedDcpo.hom_ext (by
    change h.presentation.pres.unitHom ≫ (h.presentation.extend h.isObsMap_id).map.f = 𝟙 _
    exact ObservedPresentation.unit_extend _)

@[simp] theorem completionIso_inv (h : Generates D.dcpo ℓ I) :
    h.completionIso.inv.map.f = h.presentation.pres.unitHom := rfl

end Generates

end EffectiveDomainTheory
