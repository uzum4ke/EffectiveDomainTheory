import EffectiveDomainTheory.OrderTheory.Approximation

/-!
# Continuous dcpos and free retractions (§9)

An arbitrary Scott retraction from a free completion is continuous.
Its ordinary approximation arrow is the lower image of the section's
ideal under the retraction of the principal ideals.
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

def supremumScott (D : Algebra ρ) : completionMonad.free.obj D.A ⟶ D :=
  ⟨D.a, D.assoc.symm⟩

theorem approximation_retract (D : Algebra ρ) (h : IsContinuous D) :
    approximationScott D h ≫ supremumScott D = 𝟙 D :=
  Monad.Algebra.Hom.ext h.reconstruct

private theorem retract_arrow {D E : Algebra ρ} {s : D ⟶ E} {q : E ⟶ D} (h : s ≫ q = 𝟙 D) :
    s.f ≫ q.f = 𝟙 D.A :=
  congrArg Monad.Algebra.Hom.f h

private theorem retract_arrow_context {D E : Algebra ρ} {s : D ⟶ E} {q : E ⟶ D}
    (h : s ≫ q = 𝟙 D) (x : Γ ⟶ D.A.carrier) : (x ≫ s.f.arrow) ≫ q.f.arrow = x := by
  rw [Category.assoc, ← OmegaFunctor.arrow_comp, retract_arrow h, OmegaFunctor.arrow_id,
    Category.comp_id]

/-- Each basis element in the section's ideal gives a way-below element
after evaluating its principal weight under the retraction. -/
theorem retract_basic_wayBelow {D : Algebra ρ} {P : OmegaCat ρ}
    {s : D ⟶ completionMonad.free.obj P} {q : completionMonad.free.obj P ⟶ D}
    (h : s ≫ q = 𝟙 D) {x : Γ ⟶ D.A.carrier} {p : Γ ⟶ P.carrier}
    (hp : Mem P p (x ≫ s.f.arrow)) :
    (wayBelow D).Holds ((p ≫ (yoneda P).arrow) ≫ q.f.arrow) x := by
  apply (wayBelow_iff ..).mpr
  intro T e I hx
  let v : obj D.A ⟶ obj (obj P) := extend (s.f ≫ yoneda (obj P))
  let u : obj (obj P) ⟶ obj P := extend (𝟙 (obj P))
  let J := I ≫ v.arrow
  have hc : v ≫ u = D.a ≫ s.f := s.h
  have hva : v.arrow ≫ u.arrow = D.a.arrow ≫ s.f.arrow := congrArg OmegaFunctor.arrow hc
  have heq : J ≫ u.arrow = I ≫ D.a.arrow ≫ s.f.arrow := by
    change (I ≫ v.arrow) ≫ u.arrow = _
    rw [Category.assoc, hva]
  have hsub : (obj P).relates (e ≫ x ≫ s.f.arrow) (J ≫ u.arrow) := by
    rw [heq]
    have hh := s.f.map_rel hx
    change (obj P).relates ((e ≫ x) ≫ s.f.arrow) ((I ≫ D.a.arrow) ≫ s.f.arrow) at hh
    simpa only [Category.assoc] using hh
  have hu := mem_mono hsub (by simpa only [Category.assoc] using mem_reindex P hp e)
  obtain ⟨V, d, hd, K, hK, hpK⟩ := (mem_union P J (e ≫ p)).mp hu
  change Mem (obj P) K (d ≫ I ≫ (extend (s.f ≫ yoneda (obj P))).arrow) at hK
  rw [← Category.assoc d, mem_extend] at hK
  obtain ⟨W, k, hk, y, hy, hys⟩ := hK
  have hsub' : (obj P).relates (k ≫ K) (y ≫ s.f.arrow) := by
    simpa only [OmegaFunctor.arrow_comp, ← Category.assoc y, mem_yoneda] using hys
  have hpy := mem_mono hsub' (mem_reindex P hpK k)
  have hq := q.f.map_rel ((yoneda_relates ..).mpr hpy)
  rw [retract_arrow_context h y] at hq
  have hm := lower D.A hq hy
  apply mem_reflect D.A (k ≫ d)
  simpa only [Category.assoc] using hm

theorem continuous_of_free_retract {D : Algebra ρ} {P : OmegaCat ρ}
    {s : D ⟶ completionMonad.free.obj P} {q : completionMonad.free.obj P ⟶ D}
    (h : s ≫ q = 𝟙 D) : IsContinuous D := by
  let f := yoneda P ≫ q.f
  let M := completionMonad (ρ := ρ)
  let t := s.f ≫ M.map f
  have hsection : t ≫ D.a = 𝟙 D.A := by
    change (s.f ≫ M.map (yoneda P ≫ q.f)) ≫ D.a = _
    have hq : M.map q.f ≫ D.a = M.μ.app P ≫ q.f := q.h
    have hm := CategoryTheory.Functor.map_comp (M : OmegaCat ρ ⥤ OmegaCat ρ) (yoneda P) q.f
    rw [Category.assoc, hm, Category.assoc, hq,
      ← Category.assoc (M.map (yoneda P)), M.right_unit,
      Category.id_comp, retract_arrow h]
  apply (continuous_iff_adjoint D).mpr
  refine ⟨t, (OmegaFunctor.isAdjoint_iff ..).mpr ?_⟩
  intro T x I
  constructor
  · intro hs
    have ha := D.a.map_rel hs
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, hsection, OmegaFunctor.arrow_id,
      Category.comp_id] at ha
    exact ha
  · intro hx
    apply (relates_iff ..).mpr
    intro V e z hz
    change Mem D.A z (e ≫ x ≫ s.f.arrow ≫ (extend (f ≫ yoneda D.A)).arrow) at hz
    have hz' : Mem D.A z ((e ≫ x ≫ s.f.arrow) ≫ (extend (f ≫ yoneda D.A)).arrow) := by
      simpa only [Category.assoc] using hz
    obtain ⟨W, d, hd, p, hp, hz⟩ := (mem_extend ..).mp hz'
    have hz' : D.A.relates (d ≫ z) (p ≫ f.arrow) := by
      simpa only [OmegaFunctor.arrow_comp, ← Category.assoc p, mem_yoneda] using hz
    have hw := retract_basic_wayBelow h (by
      simpa only [Category.assoc] using hp : Mem P p ((d ≫ e ≫ x) ≫ s.f.arrow))
    have hh := (wayBelow_iff ..).mp hw (𝟙 W) (d ≫ e ≫ I)
    simp only [Category.id_comp, Category.assoc] at hh
    have hb := hh (by simpa only [Category.assoc] using D.A.reindex (d ≫ e) hx)
    apply mem_reflect D.A d
    exact lower D.A hz' (by simpa only [f, OmegaFunctor.arrow_comp, Category.assoc] using hb)

theorem continuous_iff_free_retract (D : Algebra ρ) :
    IsContinuous D ↔ ∃ (P : OmegaCat ρ) (s : D ⟶ completionMonad.free.obj P)
      (q : completionMonad.free.obj P ⟶ D), s ≫ q = 𝟙 D :=
  ⟨fun h => ⟨D.A, approximationScott D h, supremumScott D, approximation_retract D h⟩,
    fun ⟨_, _, _, h⟩ => continuous_of_free_retract h⟩

end EffectiveDomainTheory.Ideal
