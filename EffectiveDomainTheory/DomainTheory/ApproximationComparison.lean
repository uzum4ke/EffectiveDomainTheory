import EffectiveDomainTheory.DomainTheory.ContinuousComparison

/-!
# Comparison of approximation (Proposition 18.3)

For `D ∈ CΣ` the `JΣ`-way-below relation on `PtΣ D` is the restriction of the ordinary
way-below relation of `D`, along the inclusion `j : PtΣ D ↪ D`.

*From ordinary to admitted.* This direction holds for every effective dcpo. If `j b ≪ j x`
in `D` and `I` is an admitted ideal of effective points with `x ≤ sup I`, then the lower
image `j[I]` is an ideal of `D` whose supremum is `j(sup I)` (Theorem 18.1), so it contains
`j b`. Since `j` reflects the order, `b ∈ I`.

*From admitted to ordinary.* Let `s : D → FΣ B` and `q : FΣ B → D` be effective with
`q s = id`. Then `K D` is a retract of the free algebra `JΣ B`. For a retract `s, r` of a
free algebra, the admitted ideal `JΣ(r η)(s x)` has supremum `x`, so `b ≪Σ x` gives, locally,
a basic `c ∈ s(x)` with `b ≤ q(↓c)`. This is the manuscript's description
`b ≤ q(↓c)` for some `c ∈ s(x)`. Now let `J` be any ideal of `D` with `x ≤ sup J`. Since `s`
is Scott continuous, `c ∈ s(x) ⊆ s(sup J) = ⋃_{y ∈ J} s(y)`, so `c ∈ s(y)` for some
`y ∈ J`, locally. Then `q(↓c) ≤ q(s y) = y`, so `b ∈ J`.

Both descriptions use local witnesses on regular covers, so they hold uniformly in the
parameter context.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Retracts of free completions -/

/-- In a dcpo with a retraction `s, q` through `Idl B`, `s` Scott continuous and `q`
monotone: if `x ≤ sup J`, `c ∈ s(x)` and `p ≤ q(↓c)`, then `p ∈ J`. -/
theorem Ideal.mem_of_retract {X : Ideal.Algebra ρ} {B : OmegaCat ρ}
    {s : X.A ⟶ Ideal.obj B} {q : Ideal.obj B ⟶ X.A}
    (hs : Ideal.completionFunctor.map s ≫ Ideal.flatten B = X.a ≫ s)
    (hsq : s ≫ q = 𝟙 X.A) {x : Γ ⟶ X.A.carrier} {J : Γ ⟶ (Ideal.obj X.A).carrier}
    (hx : X.A.relates x (J ≫ X.a.arrow)) {c : Γ ⟶ B.carrier}
    (hc : Ideal.Mem B c (x ≫ s.arrow)) {p : Γ ⟶ X.A.carrier}
    (hp : X.A.relates p (c ≫ (Ideal.yoneda B).arrow ≫ q.arrow)) : Ideal.Mem X.A p J := by
  have hsup : (J ≫ X.a.arrow) ≫ s.arrow =
      J ≫ (Ideal.completionFunctor.map s).arrow ≫ (Ideal.flatten B).arrow := by
    have h := congrArg OmegaFunctor.arrow hs
    simp only [OmegaFunctor.arrow_comp] at h
    rw [Category.assoc, ← h]
  have h1 : (Ideal.obj B).relates (x ≫ s.arrow) ((J ≫ X.a.arrow) ≫ s.arrow) := s.map_rel hx
  rw [hsup] at h1
  have hc' := Ideal.mem_mono h1 hc
  rw [← Category.assoc, Ideal.mem_flatten] at hc'
  obtain ⟨S, d, hd, K, hK, hcK⟩ := hc'
  have := hd
  apply Ideal.mem_reflect _ d
  rw [← Category.assoc, Ideal.mem_lowerImage] at hK
  obtain ⟨S', d', hd', y, hy, hKy⟩ := hK
  have := hd'
  apply Ideal.mem_reflect _ d'
  have hcy : Ideal.Mem B (d' ≫ d ≫ c) (y ≫ s.arrow) :=
    Ideal.mem_mono hKy (Ideal.mem_reindex B hcK d')
  have hyon := (Ideal.yoneda_relates _ _ _).mpr hcy
  have hq := q.map_rel hyon
  have hsq' : s.arrow ≫ q.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow hsq
  have hys : (y ≫ s.arrow) ≫ q.arrow = y := by rw [Category.assoc, hsq', Category.comp_id]
  rw [hys] at hq
  have hp' : X.A.relates (d' ≫ d ≫ p)
      ((d' ≫ d ≫ c) ≫ (Ideal.yoneda B).arrow ≫ q.arrow) := by
    simpa only [Category.assoc] using X.A.reindex (d' ≫ d) hp
  have hpy : X.A.relates (d' ≫ d ≫ p) y :=
    X.A.trans hp' (by simpa only [Category.assoc] using hq)
  exact Ideal.lower X.A hpy (by simpa only [Category.assoc] using hy)

/-- For a retract `s, r` of a free algebra, `b ≪ x` gives, locally, a basic element `c ∈ s(x)`
with `b ≤ r(↓c)`: the admitted ideal `D(r η)(s x)` has supremum `x`. -/
theorem IdealSubmonad.wayBelow_retract (D : IdealSubmonad ρ) (X : D.Algebra) {B : OmegaCat ρ}
    (s : X ⟶ D.monad.free.obj B) (r : D.monad.free.obj B ⟶ X) (hsr : s ≫ r = 𝟙 X)
    {b x : Γ ⟶ X.A.carrier} (h : (D.wayBelow X).Holds b x) :
    Locally Γ (fun T e => ∃ c : T ⟶ B.carrier, D.Mem B c (e ≫ x ≫ s.f.arrow) ∧
      X.A.relates (e ≫ b) (c ≫ (D.unit B).arrow ≫ r.f.arrow)) := by
  have hsup : s.f ≫ D.map (D.unit B ≫ r.f) ≫ X.a = 𝟙 X.A := by
    have hr : D.map r.f ≫ X.a = D.mult B ≫ r.f := r.h
    have ru : D.map (D.unit B) ≫ D.mult B = 𝟙 _ := D.monad.right_unit B
    have hsr' : s.f ≫ r.f = 𝟙 X.A := congrArg Monad.Algebra.Hom.f hsr
    rw [D.map_comp, Category.assoc, hr, ← Category.assoc (D.map _), ru, Category.id_comp, hsr']
  have heq : (x ≫ s.f.arrow ≫ (D.map (D.unit B ≫ r.f)).arrow) ≫ X.a.arrow = x := by
    have h' := congrArg OmegaFunctor.arrow hsup
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id] at h'
    simp only [Category.assoc, h', Category.comp_id]
  have hm := (D.wayBelow_iff X b x).mp h (𝟙 Γ)
    (x ≫ s.f.arrow ≫ (D.map (D.unit B ≫ r.f)).arrow)
    (by rw [Category.id_comp, heq]; exact X.A.refl x)
  rw [Category.id_comp, ← Category.assoc, D.mem_map] at hm
  simpa only [Category.assoc, OmegaFunctor.arrow_comp] using hm

/-! ## Proposition 18.3 -/

/-- Ordinary way-below between effective points is admitted way-below, for every effective
dcpo. -/
theorem pointComparison_wayBelow_of_wayBelow (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ)
    {b x : Γ ⟶ ((pointComparison hD).obj D).A.carrier}
    (h : (Ideal.wayBelow (EffectiveDcpo.dcpo D)).Holds (b ≫ (ptIncl D.A).arrow)
      (x ≫ (ptIncl D.A).arrow)) :
    ((Admitted.submonad ρ σ).wayBelow ((pointComparison hD).obj D)).Holds b x := by
  have ha : ((pointComparison hD).obj D).a.arrow ≫ (ptIncl D.A).arrow =
      ((Admitted.submonad ρ σ).incl ((pointComparison hD).obj D).A).arrow ≫
        (Ideal.completionFunctor.map (ptIncl D.A)).arrow ≫ D.a.map.arrow :=
    congrArg OmegaFunctor.arrow (pointComparison_a hD D)
  rw [IdealSubmonad.wayBelow_iff]
  intro T e I hI
  have hI' : D.A.carrier.relates ((e ≫ x) ≫ (ptIncl D.A).arrow)
      ((I ≫ ((pointComparison hD).obj D).a.arrow) ≫ (ptIncl D.A).arrow) :=
    (OmegaCat.induced_relates _ _ _ _).mp hI
  rw [Category.assoc I, ha] at hI'
  have hm : Ideal.Mem D.A.carrier (e ≫ b ≫ (ptIncl D.A).arrow)
      ((I ≫ ((Admitted.submonad ρ σ).incl ((pointComparison hD).obj D).A).arrow) ≫
        (Ideal.completionFunctor.map (ptIncl D.A)).arrow) :=
    (Ideal.wayBelow_iff _ _ _).mp h e _ (by simpa only [Category.assoc] using hI')
  rw [Ideal.mem_lowerImage] at hm
  obtain ⟨S, d, hd, p, hp, hle⟩ := hm
  have := hd
  apply IdealSubmonad.mem_reflect _ d
  have hle0 : D.A.carrier.relates ((d ≫ e ≫ b) ≫ (ptIncl D.A).arrow)
      (p ≫ (ptIncl D.A).arrow) := by
    simpa only [Category.assoc] using hle
  have hle' : ((pointComparison hD).obj D).A.relates (d ≫ e ≫ b) p :=
    (OmegaCat.induced_relates _ _ _ _).mpr hle0
  have hp' : (Admitted.submonad ρ σ).Mem _ p (d ≫ I) := by
    simpa only [IdealSubmonad.Mem, Category.assoc, IdealSubmonad.incl_arrow] using hp
  exact IdealSubmonad.lower _ hle' hp'

/-- `η^J ≫ φ⁻¹ = η^F`: the unit of `JΣ` read through `PtΣ FΣ ≅ JΣ`. -/
theorem unit_pointFreeIso_inv (hD : IsDominance ρ σ) (B : OmegaCat ρ) :
    (Admitted.submonad ρ σ).unit B ≫ (pointFreeIso hD B).inv =
      (effectivePointAdj hD).unit.app B := by
  rw [Iso.comp_inv_eq]
  exact ((pointMonadIso hD).hom.app_η B).symm

/-- Admitted way-below between effective points of a retract of a canonical completion is
ordinary way-below. -/
theorem wayBelow_of_pointComparison_wayBelow (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) {b x : Γ ⟶ ((pointComparison hD).obj D).A.carrier}
    (h : ((Admitted.submonad ρ σ).wayBelow ((pointComparison hD).obj D)).Holds b x) :
    (Ideal.wayBelow (EffectiveDcpo.dcpo D)).Holds (b ≫ (ptIncl D.A).arrow)
      (x ≫ (ptIncl D.A).arrow) := by
  obtain ⟨B, s, q, hsq⟩ := hDr
  have hsr : ((pointComparison hD).map s ≫ (pointComparisonFreeIso hD B).hom) ≫
      ((pointComparisonFreeIso hD B).inv ≫ (pointComparison hD).map q) = 𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← (pointComparison hD).map_comp, hsq,
      (pointComparison hD).map_id]
  -- `s(x)`, as an admitted ideal of `B`, is `s` applied to `j x`.
  have hS : ((pointComparison hD).map s ≫ (pointComparisonFreeIso hD B).hom).f.arrow ≫
      ((Admitted.submonad ρ σ).locus B).arrow = (ptIncl D.A).arrow ≫ s.f.map.arrow := by
    have h1 : (pointFreeIso hD B).hom.arrow ≫ ((Admitted.submonad ρ σ).locus B).arrow =
        (ptIncl ((semanticFree ρ σ).obj B).A).arrow :=
      congrArg OmegaFunctor.arrow (pointFreeIso_hom_incl hD B)
    have h2 : (ptFunctor.map s.f).arrow ≫ (ptIncl ((semanticFree ρ σ).obj B).A).arrow =
        (ptIncl D.A).arrow ≫ s.f.map.arrow :=
      congrArg OmegaFunctor.arrow (ptFunctor_map_ptIncl s.f)
    change ((ptFunctor.map s.f).arrow ≫ (pointFreeIso hD B).hom.arrow) ≫ _ = _
    rw [Category.assoc, h1, h2]
  -- `r(↓c)` is `q(↓c)`.
  have hQ : ((Admitted.submonad ρ σ).unit B).arrow ≫
      ((pointComparisonFreeIso hD B).inv ≫ (pointComparison hD).map q).f.arrow ≫
        (ptIncl D.A).arrow = (Ideal.yoneda B).arrow ≫ q.f.map.arrow := by
    have h1 : ((Admitted.submonad ρ σ).unit B).arrow ≫ (pointFreeIso hD B).inv.arrow =
        ((effectivePointAdj hD).unit.app B).arrow :=
      congrArg OmegaFunctor.arrow (unit_pointFreeIso_inv hD B)
    have h2 : (ptFunctor.map q.f).arrow ≫ (ptIncl D.A).arrow =
        (ptIncl ((semanticFree ρ σ).obj B).A).arrow ≫ q.f.map.arrow :=
      congrArg OmegaFunctor.arrow (ptFunctor_map_ptIncl q.f)
    have h3 : ((effectivePointAdj hD).unit.app B).arrow ≫
        (ptIncl ((semanticFree ρ σ).obj B).A).arrow = (Ideal.yoneda B).arrow :=
      congrArg OmegaFunctor.arrow (unit_ptIncl hD B)
    change _ ≫ ((pointFreeIso hD B).inv.arrow ≫ (ptFunctor.map q.f).arrow) ≫ _ = _
    rw [Category.assoc, h2, ← Category.assoc, ← Category.assoc, h1, Category.assoc, ← h3,
      Category.assoc]
  have hs : Ideal.completionFunctor.map s.f.map ≫ Ideal.flatten B = D.a.map ≫ s.f.map :=
    congrArg ObservedPreorder.Hom.map s.h
  have hsq' : s.f.map ≫ q.f.map = 𝟙 _ := congrArg (fun k => k.f.map) hsq
  rw [Ideal.wayBelow_iff]
  intro T e J hx
  have h' : ((Admitted.submonad ρ σ).wayBelow ((pointComparison hD).obj D)).Holds
      (e ≫ b) (e ≫ x) := by
    rw [IdealSubmonad.wayBelow_iff] at h ⊢
    intro T' e' I hI
    have hh := h (e' ≫ e) I (by simpa only [Category.assoc] using hI)
    simpa only [Category.assoc] using hh
  obtain ⟨S, d, hd, c, hc, hle⟩ :=
    (Admitted.submonad ρ σ).wayBelow_retract ((pointComparison hD).obj D) _ _ hsr h'
  have := hd
  apply Ideal.mem_reflect _ d
  refine Ideal.mem_of_retract (X := EffectiveDcpo.dcpo D) hs hsq'
    (x := d ≫ e ≫ x ≫ (ptIncl D.A).arrow) ?_ (c := c) ?_ ?_
  · simpa only [Category.assoc] using D.A.carrier.reindex d hx
  · have hc' : Ideal.Mem B c ((d ≫ (e ≫ x) ≫
        ((pointComparison hD).map s ≫ (pointComparisonFreeIso hD B).hom).f.arrow) ≫
        ((Admitted.submonad ρ σ).locus B).arrow) := hc
    simp only [Category.assoc] at hc'
    rw [hS] at hc'
    simpa only [Category.assoc] using hc'
  · have hh : D.A.carrier.relates ((d ≫ e ≫ b) ≫ (ptIncl D.A).arrow)
        ((c ≫ ((Admitted.submonad ρ σ).unit B).arrow ≫
          ((pointComparisonFreeIso hD B).inv ≫ (pointComparison hD).map q).f.arrow) ≫
          (ptIncl D.A).arrow) :=
      (OmegaCat.induced_relates _ _ _ _).mp hle
    simp only [Category.assoc] at hh
    rw [hQ] at hh
    simpa only [Category.assoc] using hh

/-- **Proposition 18.3 (comparison of approximation):** for `D ∈ CΣ`, the `JΣ`-way-below
relation on `PtΣ D` is the restriction of the ordinary way-below relation of `D`. -/
theorem pointComparison_wayBelow_iff (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) (b x : Γ ⟶ ((pointComparison hD).obj D).A.carrier) :
    ((Admitted.submonad ρ σ).wayBelow ((pointComparison hD).obj D)).Holds b x ↔
      (Ideal.wayBelow (EffectiveDcpo.dcpo D)).Holds (b ≫ (ptIncl D.A).arrow)
        (x ≫ (ptIncl D.A).arrow) :=
  ⟨wayBelow_of_pointComparison_wayBelow hD hDr, pointComparison_wayBelow_of_wayBelow hD D⟩

end EffectiveDomainTheory
