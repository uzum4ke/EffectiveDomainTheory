import EffectiveDomainTheory.OrderTheory.Approximation

/-!
# Interpolation and compact free generators (§9)

Scott preservation by ⇓ identifies the union of the ideals ⇓b for
b ∈ ⇓x with ⇓x. Taking a member of this union gives a local
interpolation witness. Compactness in a free completion similarly
extracts a local principal generator.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

theorem interpolate (D : Algebra ρ) (h : IsContinuous D)
    {a x : Γ ⟶ D.A.carrier} (hax : (wayBelow D).Holds a x) :
    Locally Γ (fun T e => ∃ b : T ⟶ D.A.carrier,
      (wayBelow D).Holds (e ≫ a) b ∧ (wayBelow D).Holds b (e ≫ x)) := by
  let t := approximation D h.ideal
  let m : obj D.A ⟶ obj (obj D.A) := extend (t ≫ yoneda (obj D.A))
  let u : obj (obj D.A) ⟶ obj D.A := extend (𝟙 (obj D.A))
  let J := (x ≫ t.arrow) ≫ m.arrow
  have hc : m ≫ u = D.a ≫ t := (approximationScott D h).h
  have hta : t.arrow ≫ D.a.arrow = 𝟙 D.A.carrier :=
    congrArg OmegaFunctor.arrow h.reconstruct
  have hcomp : m.arrow ≫ u.arrow = D.a.arrow ≫ t.arrow := congrArg OmegaFunctor.arrow hc
  have union : J ≫ u.arrow = x ≫ t.arrow := by
    change ((x ≫ t.arrow) ≫ m.arrow) ≫ u.arrow = x ≫ t.arrow
    rw [Category.assoc, hcomp, Category.assoc, ← Category.assoc t.arrow, hta, Category.id_comp]
  have ha : Mem D.A a (J ≫ u.arrow) := by
    rw [union]
    exact (mem_approximation D h.ideal a x).mpr hax
  obtain ⟨T, e, he, K, hK, haK⟩ := (mem_union D.A J a).mp ha
  change Mem (obj D.A) K (e ≫ (x ≫ t.arrow) ≫ (extend (t ≫ yoneda (obj D.A))).arrow) at hK
  rw [← Category.assoc e, mem_extend] at hK
  obtain ⟨V, d, hd, b, hb, hsub⟩ := hK
  have hle : (obj D.A).relates (d ≫ K) (b ≫ t.arrow) := by
    simpa only [OmegaFunctor.arrow_comp, ← Category.assoc b, mem_yoneda] using hsub
  refine ⟨V, d ≫ e, inferInstance, b, ?_, ?_⟩
  · rw [Category.assoc]
    exact (mem_approximation D h.ideal (d ≫ e ≫ a) b).mp
      (mem_mono hle (mem_reindex D.A haK d))
  · rw [Category.assoc]
    exact (mem_approximation D h.ideal b (d ≫ e ≫ x)).mp (by
      simpa only [J, t, Category.assoc] using hb)

/-- The predicate a ≪ (-) is inaccessible by ideal suprema, also with a
varying in the parameter context. Its upperness is the distributor action. -/
theorem wayBelow_inaccessible (D : Algebra ρ) (h : IsContinuous D)
    {a : Γ ⟶ D.A.carrier} {I : Γ ⟶ (obj D.A).carrier}
    (ha : (wayBelow D).Holds a (I ≫ D.a.arrow)) :
    Locally Γ (fun T e => ∃ b : T ⟶ D.A.carrier,
      Mem D.A b (e ≫ I) ∧ (wayBelow D).Holds (e ≫ a) b) := by
  refine (interpolate D h ha).map fun T e ⟨b, hab, hb⟩ => ⟨b, ?_, hab⟩
  have hm := (wayBelow_iff ..).mp hb (𝟙 T) (e ≫ I)
  simp only [Category.id_comp, Category.assoc] at hm
  exact hm (D.A.refl _)

/-- The principal subideals of an ideal, closed downwards in the ideal
category. Their union is the original ideal (the right unit law). -/
abbrev principalImage (P : OmegaCat ρ) :
    obj P ⟶ obj (obj P) := completionFunctor.map (yoneda P)

theorem principalImage_union (P : OmegaCat ρ) :
    principalImage P ≫ completionMonad.μ.app P = 𝟙 (obj P) :=
  completionMonad.right_unit P

theorem principal_compact (P : OmegaCat ρ) (p : Γ ⟶ P.carrier) :
    (compactLocus (completionMonad.free.obj P)).Factors (p ≫ (yoneda P).arrow) := by
  apply (compact_iff ..).mpr
  apply (wayBelow_iff ..).mpr
  intro T e J hJ
  change (obj P).relates (e ≫ p ≫ (yoneda P).arrow)
    (J ≫ (completionMonad.μ.app P).arrow) at hJ
  have hp := (yoneda_relates P (e ≫ p) (J ≫ (completionMonad.μ.app P).arrow)).mp
    (by simpa only [Category.assoc] using hJ)
  obtain ⟨V, d, hd, K, hK, hpK⟩ := (mem_union ..).mp hp
  apply mem_reflect (obj P) d
  have hsub := (yoneda_relates P (d ≫ e ≫ p) K).mpr hpK
  exact lower (obj P) (by simpa only [Category.assoc] using hsub) hK

/-- Internally compact elements of the free completion are precisely
principal weights; the generator is obtained on a cover. -/
theorem compact_locally_principal (P : OmegaCat ρ) (K : Γ ⟶ (obj P).carrier)
    (hk : (compactLocus (completionMonad.free.obj P)).Factors K) :
    Locally Γ (fun T e => ∃ p : T ⟶ P.carrier, e ≫ K = p ≫ (yoneda P).arrow) := by
  let J := K ≫ (principalImage P).arrow
  have hJ : J ≫ (completionMonad.μ.app P).arrow = K := by
    dsimp only [J]
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, principalImage_union, OmegaFunctor.arrow_id,
      Category.comp_id]
  have hw := (wayBelow_iff ..).mp ((compact_iff ..).mp hk) (𝟙 Γ) J
  simp only [Category.id_comp] at hw
  have hp : Mem (obj P) K J := hw (by
    change (obj P).relates K (J ≫ (completionMonad.μ.app P).arrow)
    rw [hJ]
    exact (obj P).refl _)
  change Mem (obj P) K (K ≫ (extend (yoneda P ≫ yoneda (obj P))).arrow) at hp
  refine ((mem_extend ..).mp hp).map fun _ e ⟨p, hp, hsub⟩ => ⟨p, ?_⟩
  apply separated P
  · simpa only [OmegaFunctor.arrow_comp, ← Category.assoc p, mem_yoneda] using hsub
  · exact (yoneda_relates ..).mpr hp

end EffectiveDomainTheory.Ideal
