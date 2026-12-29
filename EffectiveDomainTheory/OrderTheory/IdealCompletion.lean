import EffectiveDomainTheory.OrderTheory.Ideals
import Mathlib.CategoryTheory.Monad.Basic

/-!
# The enriched ideal-completion monad

The profunctor of a Kleisli map is its ideal-membership matrix. Extension
is convolution with the universal membership distributor. The ideal locus
is preserved, so the construction gives actual arrows of Ω-categories.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}
variable {P Q R : OmegaCat ρ}

theorem mem_mono {I K : Γ ⟶ (obj P).carrier} {p : Γ ⟶ P.carrier}
    (h : (obj P).relates I K) (hp : Mem P p I) : Mem P p K := by
  have h' := (relates_iff P I K).mp h (𝟙 Γ) p
  simp only [Category.id_comp] at h'
  exact h' hp

def kleisliMatrix (f : P ⟶ obj Q) : Distributor P Q where
  relation := Family.changeParam (family Q) f.arrow
  action h h' k := by
    simp only [Family.holds_iff, Family.holds_changeParam] at h' ⊢
    exact lower Q h (mem_mono (f.map_rel k) h')

@[simp] theorem kleisliMatrix_holds (f : P ⟶ obj Q) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :
    (kleisliMatrix f).Holds q p ↔ Mem Q q (p ≫ f.arrow) :=
  Family.holds_changeParam (family Q) f.arrow q p

def membership (P : OmegaCat ρ) : Distributor (obj P) P where
  relation := family P
  action h h' k := lower P h (mem_mono k h')

private abbrev extensionFamily (f : P ⟶ obj Q) :=
  ((membership P).comp (kleisliMatrix f)).relation

private theorem extensionFamily_holds (f : P ⟶ obj Q)
    (q : Γ ⟶ Q.carrier) (I : Γ ⟶ (obj P).carrier) :
    Family.Holds (extensionFamily f) q I ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Mem P p (e ≫ I) ∧ Mem Q (e ≫ q) (p ≫ f.arrow)) := by
  change ((membership P).comp (kleisliMatrix f)).Holds q I ↔ _
  rw [Distributor.comp_holds]
  simp only [kleisliMatrix_holds]
  rfl

private theorem extensionFamily_intro (f : P ⟶ obj Q)
    {p : Γ ⟶ P.carrier} {q : Γ ⟶ Q.carrier} {I : Γ ⟶ (obj P).carrier}
    (hp : Mem P p I) (hq : Mem Q q (p ≫ f.arrow)) :
    Family.Holds (extensionFamily f) q I :=
  Distributor.comp_intro hp ((kleisliMatrix_holds ..).mpr hq)

private theorem extensionFamily_ideal (f : P ⟶ obj Q) :
    IsIdeal Q (extensionFamily f) where
  lower := by
    intro T I q r h h'
    exact ((membership P).comp (kleisliMatrix f)).lower h h'
  inhabited := by
    intro T I
    refine (inhabited P I).bind ?_
    intro U e ⟨p, hp⟩
    apply (inhabited Q (p ≫ f.arrow)).map
    intro V d h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, extensionFamily_intro f (p := d ≫ p)
      (by simpa only [Category.assoc] using mem_reindex P hp d)
      (by simpa only [Category.assoc] using hq)⟩
  directed := by
    intro W I a b ha hb
    obtain ⟨S, e, he, x, hx, ha'⟩ := (extensionFamily_holds f _ _).mp ha
    obtain ⟨T, d, hd, y, hy, hb'⟩ :=
      (extensionFamily_holds f _ _).mp (Family.reindex e hb)
    have hx' := mem_reindex P hx d
    obtain ⟨U, k, hk, z, hz, hxz, hyz⟩ := directed P hx' hy
    have ha'' := mem_mono (f.map_rel hxz) (by
      simpa only [Category.assoc] using mem_reindex Q (mem_reindex Q ha' d) k)
    have hb'' := mem_mono (f.map_rel hyz) (by
      simpa only [Category.assoc] using mem_reindex Q hb' k)
    obtain ⟨V, l, hl, q, hq, haq, hbq⟩ := directed Q ha'' hb''
    let : IsRegularEpi (l ≫ k) := inferInstance
    let : IsRegularEpi ((l ≫ k) ≫ d) := inferInstance
    refine ⟨V, ((l ≫ k) ≫ d) ≫ e, inferInstance, q, ?_, ?_, ?_⟩
    · apply extensionFamily_intro f (p := l ≫ z)
      · simpa only [Category.assoc] using mem_reindex P hz l
      · simpa only [Category.assoc] using hq
    · simpa only [Category.assoc] using haq
    · simpa only [Category.assoc] using hbq

/-- The enriched left Kan extension of an ideal-valued map along Yoneda. -/
def extend (f : P ⟶ obj Q) : obj P ⟶ obj Q :=
  OmegaFunctor.ofArrow (encode Q (extensionFamily f) (extensionFamily_ideal f)) (by
    intro T I K h
    apply (relates_iff ..).mpr
    intro U e q hq
    simp only [← Category.assoc e, mem_encode, extensionFamily_holds] at hq ⊢
    refine hq.map (fun _ d ⟨p, hp, hqp⟩ => ⟨p, ?_, hqp⟩)
    simpa only [Category.assoc] using (relates_iff P I K).mp h (d ≫ e) p
      (by simpa only [Category.assoc] using hp))

theorem mem_extend (f : P ⟶ obj Q) (I : Γ ⟶ (obj P).carrier) (q : Γ ⟶ Q.carrier) :
    Mem Q q (I ≫ (extend f).arrow) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Mem P p (e ≫ I) ∧ Mem Q (e ≫ q) (p ≫ f.arrow)) :=
  (mem_encode Q (extensionFamily f) (extensionFamily_ideal f) q I).trans
    (extensionFamily_holds f q I)

theorem extend_intro {f : P ⟶ obj Q} {I : Γ ⟶ (obj P).carrier}
    {p : Γ ⟶ P.carrier} {q : Γ ⟶ Q.carrier}
    (h : Mem P p I) (hq : Mem Q q (p ≫ f.arrow)) : Mem Q q (I ≫ (extend f).arrow) :=
  (mem_encode Q (extensionFamily f) (extensionFamily_ideal f) q I).mpr
    (extensionFamily_intro f h hq)

theorem kleisliMatrix_comp (f : P ⟶ obj Q) (g : Q ⟶ obj R) :
    kleisliMatrix (f ≫ extend g) = (kleisliMatrix f).comp (kleisliMatrix g) := by
  apply Distributor.ext_holds
  intro T r p
  rw [kleisliMatrix_holds, Distributor.comp_holds]
  change Mem R r (p ≫ f.arrow ≫ (extend g).arrow) ↔ _
  rw [← Category.assoc, mem_extend]
  simp only [kleisliMatrix_holds, Category.assoc]

theorem kleisliMatrix_extend (f : P ⟶ obj Q) :
    kleisliMatrix (extend f) = (membership P).comp (kleisliMatrix f) := by
  apply Distributor.ext_holds
  intro T q I
  rw [kleisliMatrix_holds, mem_extend, Distributor.comp_holds]
  simp only [kleisliMatrix_holds]
  rfl

theorem kleisliMatrix_injective : Function.Injective (kleisliMatrix (P := P) (Q := Q)) := by
  intro f g h
  apply OmegaFunctor.ext
  apply ext
  intro T e q
  have hh : (kleisliMatrix f).Holds q e ↔ (kleisliMatrix g).Holds q e := by rw [h]
  exact (kleisliMatrix_holds f q e).symm.trans (hh.trans (kleisliMatrix_holds g q e))

@[simp] theorem yoneda_extend (f : P ⟶ obj Q) : yoneda P ≫ extend f = f := by
  apply kleisliMatrix_injective
  rw [kleisliMatrix_comp]
  have h : kleisliMatrix (yoneda P) = Distributor.id P := by
    apply Distributor.ext_holds
    intro T p x
    exact (kleisliMatrix_holds ..).trans (mem_yoneda ..)
  rw [h, Distributor.id_comp]

@[simp] theorem extend_yoneda (P : OmegaCat ρ) : extend (yoneda P) = 𝟙 (obj P) := by
  apply kleisliMatrix_injective
  rw [kleisliMatrix_extend]
  have h : kleisliMatrix (yoneda P) = Distributor.id P := by
    apply Distributor.ext_holds
    intro T p x
    exact (kleisliMatrix_holds ..).trans (mem_yoneda ..)
  rw [h, Distributor.comp_id]
  apply Distributor.ext_holds
  intro T p I
  exact ((kleisliMatrix_holds (𝟙 (obj P)) p I).trans
    (by rw [OmegaFunctor.arrow_id, Category.comp_id]; rfl)).symm

theorem extend_assoc (f : P ⟶ obj Q) (g : Q ⟶ obj R) :
    extend f ≫ extend g = extend (f ≫ extend g) := by
  apply kleisliMatrix_injective
  rw [kleisliMatrix_comp, kleisliMatrix_extend, kleisliMatrix_extend,
    kleisliMatrix_comp, Distributor.assoc]

theorem extend_mono {f g : P ⟶ obj Q} (h : f ≤ g) : extend f ≤ extend g := by
  intro T I
  apply (relates_iff ..).mpr
  intro U e q hq
  simp only [← Category.assoc e, mem_extend] at hq ⊢
  exact hq.map fun _ _ ⟨p, hp, hqp⟩ => ⟨p, hp, mem_mono (h p) hqp⟩

abbrev completionFunctor : OmegaCat ρ ⥤ OmegaCat ρ where
  obj := obj
  map f := extend (f ≫ yoneda _)
  map_id P := by simp
  map_comp f g := by rw [extend_assoc]; simp

/-- Functorial action is the lower image, calculated in every context. -/
theorem mem_lowerImage (f : P ⟶ Q) (I : Γ ⟶ (obj P).carrier) (q : Γ ⟶ Q.carrier) :
    Mem Q q (I ≫ (completionFunctor.map f).arrow) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Mem P p (e ≫ I) ∧ Q.relates (e ≫ q) (p ≫ f.arrow)) := by
  change Mem Q q (I ≫ (extend (f ≫ yoneda Q)).arrow) ↔ _
  rw [mem_extend]
  simp only [OmegaFunctor.arrow_comp, ← Category.assoc _ f.arrow, mem_yoneda]

theorem mem_lowerImage_of_mem (f : P ⟶ Q) {I : Γ ⟶ (obj P).carrier} {p : Γ ⟶ P.carrier}
    (h : Mem P p I) : Mem Q (p ≫ f.arrow) (I ≫ (completionFunctor.map f).arrow) :=
  (mem_lowerImage ..).mpr (Locally.here ⟨p, by
    simpa only [Category.id_comp] using And.intro h (Q.refl (p ≫ f.arrow))⟩)

/-- The ordinary, locally monotone ideal monad. -/
abbrev completionMonad : Monad (OmegaCat ρ) where
  toFunctor := completionFunctor
  η := { app := yoneda, naturality := fun P Q f => by
           change f ≫ yoneda Q = yoneda P ≫ extend _
           rw [yoneda_extend] }
  μ := { app := fun P => extend (𝟙 (obj P)), naturality := fun P Q f => by
           change extend (extend (f ≫ yoneda Q) ≫ yoneda (obj Q)) ≫
             extend (𝟙 (obj Q)) = extend (𝟙 (obj P)) ≫ extend (f ≫ yoneda Q)
           rw [extend_assoc, extend_assoc, Category.assoc, yoneda_extend, Category.id_comp]
           exact congrArg extend (Category.comp_id _) }
  assoc P := by
    change extend (extend (𝟙 (obj P)) ≫ yoneda (obj P)) ≫
      extend (𝟙 (obj P)) = extend (𝟙 (obj (obj P))) ≫ extend (𝟙 (obj P))
    rw [extend_assoc, extend_assoc, Category.assoc, yoneda_extend, Category.id_comp]
    exact congrArg extend (Category.comp_id _)
  left_unit P := yoneda_extend _
  right_unit P := by
    change extend (yoneda P ≫ yoneda (obj P)) ≫ extend (𝟙 _) = 𝟙 (obj P)
    rw [extend_assoc, Category.assoc, yoneda_extend, Category.comp_id, extend_yoneda]

theorem mem_union (P : OmegaCat ρ) (J : Γ ⟶ (obj (obj P)).carrier) (p : Γ ⟶ P.carrier) :
    Mem P p (J ≫ (completionMonad.μ.app P).arrow) ↔ Locally Γ (fun T e =>
      ∃ I : T ⟶ (obj P).carrier, Mem (obj P) I (e ≫ J) ∧ Mem P (e ≫ p) I) := by
  change Mem P p (J ≫ (extend (𝟙 (obj P))).arrow) ↔ _
  rw [mem_extend]
  simp only [OmegaFunctor.arrow_id, Category.comp_id]

theorem map_monotone {f g : P ⟶ Q} (h : f ≤ g) :
    completionFunctor.map f ≤ completionFunctor.map g :=
  extend_mono (OmegaFunctor.comp_mono h le_rfl)

theorem kockZoeberlein (P : OmegaCat ρ) :
    completionFunctor.map (yoneda P) ≤ yoneda (obj P) := by
  intro T I
  apply (relates_iff ..).mpr
  intro U e K hK
  change Mem (obj P) K (e ≫ I ≫ (extend (yoneda P ≫ yoneda (obj P))).arrow) at hK
  rw [← Category.assoc, mem_extend] at hK
  obtain ⟨V, d, hd, p, hp, hK⟩ := hK
  have hsub : (obj P).relates (d ≫ K) (p ≫ (yoneda P).arrow) := by
    simpa only [OmegaFunctor.arrow_comp, ← Category.assoc p, mem_yoneda] using hK
  rw [← Category.assoc, mem_yoneda]
  apply (obj P).reflect d
  exact (obj P).trans hsub ((yoneda_relates ..).mpr (by simpa only [Category.assoc] using hp))

end EffectiveDomainTheory.Ideal
