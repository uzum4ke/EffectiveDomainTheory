import EffectiveDomainTheory.DomainTheory.ApproximationComparison
import EffectiveDomainTheory.DomainTheory.AdmittedUniversal

/-!
# Observations as algebra maps (§18, after Proposition 18.3)

For `D ∈ CΣ` an observation of `D` is the same thing as a `JΣ`-algebra map `PtΣ D → Σ`:

  `O_D ≅ Alg(JΣ)(PtΣ D, Σ)`        `(D ∈ CΣ)`.

The manuscript reads this off Theorem 18.2 through the semantic Sierpiński domain `FΣ 2`.
Theorem 18.2 is locally ordered, so the identification is an order isomorphism: `O_D` is
ordered by inclusion and algebra maps by the pointwise order. Here it is constructed directly
as restriction to effective points, `U ↦ U|PtΣ D`, and the argument is the
idempotent-completion step of Theorem 18.2 carried out for this one representable.

* An observation is `Σ`-valued on effective points (Definition 14.1), so its restriction is a
  monotone map `PtΣ D → Σ`. It is a `JΣ`-algebra map. Observations are Scott open
  (Theorem 13.5): `U(sup I) ⇔ ∃x ∈ I. U(x)`, and `K` computes the supremum of an admitted
  ideal of effective points in `D` (Theorem 18.1). On the other side the structure map of `Σ`
  is `I ↦ ∃p ∈ I. p` (Proposition 10.5).
* Restriction is natural in effective maps: `(f*V)|PtΣ D = V|PtΣ E ∘ PtΣ f`
  (Proposition 14.2).
* On a canonical completion `FΣ P` restriction is bijective. An observation `W` of `FΣ P` is
  `u†` for its trace `u = W(↓-)` (Theorem 13.3), and principal ideals are effective points,
  so `W` is determined by its restriction. An algebra map out of `K FΣ P ≅ JΣ P` is
  determined by its restriction `v` along `η`. That restriction is a semidecidable upper predicate,
  and the observation `(↑v)†` restricts to it.
* Naturality carries bijectivity to retracts. If `s : D → FΣ B` and `q : FΣ B → D` satisfy
  `q s = 1`, then `U = s*(q*U)`. An algebra map `φ` is the restriction of `s*W`, where `W`
  restricts to `φ ∘ K q`.
* Restriction is monotone, since an inclusion of observations restricts to a pointwise
  implication. It reflects the order on `FΣ P`, because `u ↦ u†` is monotone, and then on
  retracts: `q*` and `s*` are monotone and `U = s*(q*U)`.

Observations are global elements of `O_D`, and algebra maps are global as in Theorem 18.2.
The two-element chain, `Σ ≅ JΣ 2`, and the carrier `Ω` and effective points `Σ` of `FΣ 2` are
in `SierpinskiDomain`.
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

namespace ObservedPreorder

/-! ## Inverse image of observations is functorial -/

theorem obsComap_id (X : ObservedPreorder ρ σ) : obsComap (𝟙 X) = 𝟙 (X.obs : C) :=
  (cancel_mono X.obs.arrow).mp (by
    rw [obsComap_arrow, id_map, Upper.comap_id, Category.comp_id, Category.id_comp])

theorem obsComap_comp {X Y Z : ObservedPreorder ρ σ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    obsComap (f ≫ g) = obsComap g ≫ obsComap f :=
  (cancel_mono X.obs.arrow).mp (by
    rw [obsComap_arrow, Category.assoc, obsComap_arrow, obsComap_arrow_assoc, comp_map,
      Upper.comap_comp])

/-! ## Restriction of an observation to effective points -/

/-- The arrow `x ↦ Obs(U, x)` of a global observation `U`. -/
abbrev obsRestrictArrow (X : ObservedPreorder ρ σ) (U : 𝟙_ C ⟶ (X.obs : C)) :
    (X.points : C) ⟶ (σ : C) :=
  lift (toUnit _ ≫ U) (𝟙 _) ≫ observe σ X.carrier X.obs

theorem holds_obsRestrictArrow (X : ObservedPreorder ρ σ) (U : 𝟙_ C ⟶ (X.obs : C))
    (x : Γ ⟶ (X.points : C)) :
    Truth.Holds ρ (x ≫ obsRestrictArrow X U ≫ σ.arrow) ↔
      Upper.Mem X.carrier (x ≫ X.points.arrow) (toUnit Γ ≫ U ≫ X.obs.arrow) := by
  have h1 : x ≫ lift (toUnit _ ≫ U) (𝟙 _) = lift (toUnit Γ ≫ U) x := by
    rw [comp_lift, Category.comp_id, comp_toUnit_assoc]
  rw [obsRestrictArrow, Category.assoc, ← Category.assoc x, h1, observe_value,
    ← Category.id_comp (ρ.homEquiv.symm _), Truth.holds_comp, Equiv.apply_symm_apply,
    factors_value, Category.id_comp, Category.id_comp, Category.assoc]

/-- The restriction `U|PtΣ X : PtΣ X → Σ` of a global observation, `x ↦ ⟦U(x)⟧ ∈ Σ`. -/
def obsRestrict (X : ObservedPreorder ρ σ) (U : 𝟙_ C ⟶ (X.obs : C)) :
    ptCat X ⟶ SemidecidableUpper.sigma ρ σ :=
  OmegaFunctor.ofArrow (obsRestrictArrow X U) (by
    intro T x y h
    have h' : X.carrier.relates (x ≫ X.points.arrow) (y ≫ X.points.arrow) :=
      (OmegaCat.induced_relates _ _ _ _).mp h
    apply (OmegaCat.induced_relates _ _ _ _).mpr
    apply (Truth.relates_iff ρ _ _).mpr
    intro T' e hx
    have hx' : Truth.Holds ρ ((e ≫ x) ≫ obsRestrictArrow X U ≫ σ.arrow) := by
      simpa only [Category.assoc] using hx
    rw [holds_obsRestrictArrow] at hx'
    have hy : Truth.Holds ρ ((e ≫ y) ≫ obsRestrictArrow X U ≫ σ.arrow) := by
      rw [holds_obsRestrictArrow]
      refine Upper.upper X.carrier ?_ hx'
      simpa only [Category.assoc] using X.carrier.reindex e h'
    simpa only [Category.assoc] using hy)

@[simp] theorem obsRestrict_arrow (X : ObservedPreorder ρ σ) (U : 𝟙_ C ⟶ (X.obs : C)) :
    (obsRestrict X U).arrow = obsRestrictArrow X U := rfl

/-- `⟦U|PtΣ X (x)⟧` holds exactly when `x ∈ U`. -/
theorem holds_obsRestrict (X : ObservedPreorder ρ σ) (U : 𝟙_ C ⟶ (X.obs : C))
    (x : Γ ⟶ (ptCat X).carrier) :
    Truth.Holds ρ (x ≫ (obsRestrict X U).arrow ≫ σ.arrow) ↔
      Upper.Mem X.carrier (x ≫ (ptIncl X).arrow) (toUnit Γ ≫ U ≫ X.obs.arrow) :=
  holds_obsRestrictArrow X U x

theorem holds_obsRestrict_of_eq (X : ObservedPreorder ρ σ) (U : 𝟙_ C ⟶ (X.obs : C))
    (x : Γ ⟶ (ptCat X).carrier) (y : Γ ⟶ X.carrier.carrier) (hy : x ≫ (ptIncl X).arrow = y) :
    Truth.Holds ρ (x ≫ (obsRestrict X U).arrow ≫ σ.arrow) ↔
      Upper.Mem X.carrier y (toUnit Γ ≫ U ≫ X.obs.arrow) := by
  rw [← hy]
  exact holds_obsRestrict X U x

/-- Proposition 14.2 for restriction: `(f*V)|PtΣ X = V|PtΣ Y ∘ PtΣ f`. -/
theorem obsRestrict_comap {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) (V : 𝟙_ C ⟶ (Y.obs : C)) :
    obsRestrict X (V ≫ obsComap f) = ptFunctor.map f ≫ obsRestrict Y V := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, obsRestrict_arrow, obsRestrict_arrow, ptFunctor_map_arrow,
    obsRestrictArrow, obsRestrictArrow, ← Category.assoc (pointsFunctor.map f), comp_lift,
    comp_toUnit_assoc, Category.comp_id]
  have h := observe_map f (toUnit _ ≫ V) (𝟙 _)
  rw [Category.id_comp] at h
  rw [h, Category.assoc]

/-! ## The order of observations -/

/-- `O_X`: the global observations of `X`, ordered by inclusion. -/
abbrev Observation (X : ObservedPreorder ρ σ) : Type v := 𝟙_ C ⟶ (X.obs : C)

instance (X : ObservedPreorder ρ σ) : PartialOrder (Observation X) where
  le U V := (Upper.obj X.carrier).relates ((U : 𝟙_ C ⟶ (X.obs : C)) ≫ X.obs.arrow)
    ((V : 𝟙_ C ⟶ (X.obs : C)) ≫ X.obs.arrow)
  le_refl U := (Upper.obj X.carrier).refl _
  le_trans _ _ _ h k := (Upper.obj X.carrier).trans h k
  le_antisymm _ _ h k := (cancel_mono X.obs.arrow).mp (Upper.separated _ h k)

/-- `U ⊆ V` tested at generalized points. -/
theorem Observation.le_iff {X : ObservedPreorder ρ σ} (U V : Observation X) :
    U ≤ V ↔ ∀ ⦃T : C⦄ (x : T ⟶ X.carrier.carrier),
      Upper.Mem X.carrier x (toUnit T ≫ (U : 𝟙_ C ⟶ (X.obs : C)) ≫ X.obs.arrow) →
        Upper.Mem X.carrier x (toUnit T ≫ (V : 𝟙_ C ⟶ (X.obs : C)) ≫ X.obs.arrow) := by
  refine (Upper.relates_iff _ _ _).trans ⟨fun h T x => h (toUnit T) x, fun h T e x => ?_⟩
  rw [toUnit_unique e (toUnit T)]
  exact h x

theorem mem_obsComap {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) (V : 𝟙_ C ⟶ (Y.obs : C))
    (x : Γ ⟶ X.carrier.carrier) :
    Upper.Mem X.carrier x (toUnit Γ ≫ (V ≫ obsComap f) ≫ X.obs.arrow) ↔
      Upper.Mem Y.carrier (x ≫ f.map.arrow) (toUnit Γ ≫ V ≫ Y.obs.arrow) := by
  have h : toUnit Γ ≫ (V ≫ obsComap f) ≫ X.obs.arrow =
      (toUnit Γ ≫ V ≫ Y.obs.arrow) ≫ Upper.comap f.map := by
    simp only [Category.assoc, obsComap_arrow]
  rw [h, Upper.mem_comap]

/-- Proposition 14.2: inverse image `f* : O_Y → O_X` is monotone. -/
def Observation.comap {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) :
    Observation Y →o Observation X where
  toFun V := (V : 𝟙_ C ⟶ (Y.obs : C)) ≫ obsComap f
  monotone' V V' h := by
    refine (Observation.le_iff _ _).mpr fun T x hx => ?_
    rw [mem_obsComap] at hx ⊢
    exact (Observation.le_iff V V').mp h _ hx

theorem Observation.comap_apply {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) (V : Observation Y) :
    Observation.comap f V = (V : 𝟙_ C ⟶ (Y.obs : C)) ≫ obsComap f := rfl

/-- `U|PtΣ X ≤ V|PtΣ X` iff every effective point of `U` lies in `V`. -/
theorem obsRestrict_le_iff (X : ObservedPreorder ρ σ) (U V : 𝟙_ C ⟶ (X.obs : C)) :
    obsRestrict X U ≤ obsRestrict X V ↔ ∀ ⦃T : C⦄ (x : T ⟶ (ptCat X).carrier),
      Upper.Mem X.carrier (x ≫ (ptIncl X).arrow) (toUnit T ≫ U ≫ X.obs.arrow) →
        Upper.Mem X.carrier (x ≫ (ptIncl X).arrow) (toUnit T ≫ V ≫ X.obs.arrow) := by
  constructor
  · intro h T x hx
    have hr := (Truth.relates_iff ρ _ _).mp ((OmegaCat.induced_relates _ _ _ _).mp (h x)) (𝟙 T)
      (by simpa only [Category.id_comp, Category.assoc] using (holds_obsRestrict X U x).mpr hx)
    exact (holds_obsRestrict X V x).mp (by simpa only [Category.id_comp, Category.assoc] using hr)
  · intro h T x'
    apply (OmegaCat.induced_relates _ _ _ _).mpr
    apply (Truth.relates_iff ρ _ _).mpr
    intro T' e hx
    have hx' : Truth.Holds ρ ((e ≫ x') ≫ (obsRestrict X U).arrow ≫ σ.arrow) := by
      simpa only [Category.assoc] using hx
    have hy := (holds_obsRestrict X V (e ≫ x')).mpr
      (h (e ≫ x') ((holds_obsRestrict X U (e ≫ x')).mp hx'))
    simpa only [Category.assoc] using hy

/-- Restriction to effective points is monotone. -/
theorem obsRestrict_mono (X : ObservedPreorder ρ σ) {U V : Observation X} (h : U ≤ V) :
    obsRestrict X U ≤ obsRestrict X V :=
  (obsRestrict_le_iff X U V).mpr fun _ _ hx => (Observation.le_iff U V).mp h _ hx

end ObservedPreorder

/-! ## Sup-preservation on both sides -/

/-- The structure map of `Σ` on a lower image: `⋁ g[I]` holds iff some `x ∈ I` has `g x`. -/
theorem holds_map_sigmaSup {P : OmegaCat ρ} (g : P ⟶ SemidecidableUpper.sigma ρ σ)
    (I : Γ ⟶ ((Admitted.submonad ρ σ).obj P).carrier) :
    Truth.Holds ρ (I ≫ ((Admitted.submonad ρ σ).map g).arrow ≫ (Admitted.sigmaSup σ ρ).arrow ≫
      σ.arrow) ↔ Locally Γ (fun T e => ∃ x : T ⟶ P.carrier,
        (Admitted.submonad ρ σ).Mem P x (e ≫ I) ∧ Truth.Holds ρ (x ≫ g.arrow ≫ σ.arrow)) := by
  rw [← Category.assoc I, Admitted.sigmaSup_spec, SemidecidableUpper.holds_omegaSup]
  constructor
  · intro h
    refine h.bind fun T e ⟨p, hp, hpσ⟩ => ?_
    have hp₁ : Ideal.Mem (SemidecidableUpper.sigma ρ σ) p
        (((e ≫ I) ≫ ((Admitted.submonad ρ σ).map g).arrow) ≫
          (Admitted.locus σ (SemidecidableUpper.sigma ρ σ)).arrow) := by
      simpa only [Category.assoc] using hp
    have hp' : (Admitted.submonad ρ σ).Mem (SemidecidableUpper.sigma ρ σ) p
        ((e ≫ I) ≫ ((Admitted.submonad ρ σ).map g).arrow) := hp₁
    rw [IdealSubmonad.mem_map] at hp'
    refine hp'.map fun S d ⟨x, hx, hpx⟩ => ⟨x, by simpa only [Category.assoc] using hx, ?_⟩
    have hle := (Truth.relates_iff ρ _ _).mp ((OmegaCat.induced_relates _ _ _ _).mp hpx) (𝟙 S)
      (by simpa only [Category.id_comp, Category.assoc] using
        Subobject.factors_of_factors_right d hpσ)
    simpa only [Category.id_comp, Category.assoc] using hle
  · intro h
    refine h.map fun T e ⟨x, hx, hxσ⟩ => ⟨x ≫ g.arrow, ?_, by simpa only [Category.assoc]⟩
    have hm : (Admitted.submonad ρ σ).Mem (SemidecidableUpper.sigma ρ σ) (x ≫ g.arrow)
        ((e ≫ I) ≫ ((Admitted.submonad ρ σ).map g).arrow) :=
      (IdealSubmonad.mem_map _ _ _ _).mpr (Locally.here ⟨x, by
        simpa only [Category.id_comp] using hx, by
        simpa only [Category.id_comp] using (SemidecidableUpper.sigma ρ σ).refl (x ≫ g.arrow)⟩)
    have hm' : Ideal.Mem (SemidecidableUpper.sigma ρ σ) (x ≫ g.arrow)
        (((e ≫ I) ≫ ((Admitted.submonad ρ σ).map g).arrow) ≫
          (Admitted.locus σ (SemidecidableUpper.sigma ρ σ)).arrow) := hm
    simpa only [Category.assoc] using hm'

/-- The comparison side: an observation holds at the supremum, computed in `D`, of an
admitted ideal of effective points iff it holds at a member. This is Scott openness. -/
theorem holds_sup_obsRestrict (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ)
    (U : 𝟙_ C ⟶ (D.A.obs : C)) (I : Γ ⟶ ((Admitted.submonad ρ σ).obj (ptCat D.A)).carrier) :
    Truth.Holds ρ (I ≫ ((pointComparison hD).obj D).a.arrow ≫ (obsRestrict D.A U).arrow ≫
      σ.arrow) ↔ Locally Γ (fun T e => ∃ x : T ⟶ (ptCat D.A).carrier,
        (Admitted.submonad ρ σ).Mem (ptCat D.A) x (e ≫ I) ∧
          Upper.Mem D.A.carrier (x ≫ (ptIncl D.A).arrow) (toUnit T ≫ U ≫ D.A.obs.arrow)) := by
  have hU : D.A.obs.Factors (toUnit Γ ≫ U ≫ D.A.obs.arrow) := by
    rw [← Category.assoc]
    exact Subobject.factors_comp_arrow _
  have hS : (toUnit Γ ≫ U ≫ D.A.obs.arrow) ≫ Upper.comap D.a.map =
      (toUnit Γ ≫ U ≫ D.A.obs.arrow) ≫ Upper.dagger D.A.carrier :=
    EffectiveDcpo.scott D hU
  -- `U` at `sup I`: the supremum is computed in `D` (Theorem 18.1).
  have e₁ := ObservedPreorder.holds_obsRestrict_of_eq D.A U
    (I ≫ ((pointComparison hD).obj D).a.arrow)
    (I ≫ ((Admitted.submonad ρ σ).incl (ptCat D.A)).arrow ≫
      (Ideal.completionFunctor.map (ptIncl D.A)).arrow ≫ D.a.map.arrow) (by
      rw [Category.assoc]
      exact congrArg (I ≫ ·) (congrArg OmegaFunctor.arrow (pointComparison_a hD D)))
  -- Scott openness: `sup* U = U†`.
  have e₂ : Upper.Mem D.A.carrier (I ≫ ((Admitted.submonad ρ σ).incl (ptCat D.A)).arrow ≫
        (Ideal.completionFunctor.map (ptIncl D.A)).arrow ≫ D.a.map.arrow)
        (toUnit Γ ≫ U ≫ D.A.obs.arrow) ↔
      Upper.Mem (Ideal.obj (ptCat D.A)) (I ≫ ((Admitted.submonad ρ σ).incl (ptCat D.A)).arrow)
        (((toUnit Γ ≫ U ≫ D.A.obs.arrow) ≫ Upper.dagger D.A.carrier) ≫
          Upper.comap (Ideal.completionFunctor.map (ptIncl D.A))) := by
    rw [← hS, Upper.mem_comap, Upper.mem_comap]
    simp only [Category.assoc]
  -- `(Tj)*(U†) = (j*U)†`.
  have e₃ : ((toUnit Γ ≫ U ≫ D.A.obs.arrow) ≫ Upper.dagger D.A.carrier) ≫
        Upper.comap (Ideal.completionFunctor.map (ptIncl D.A)) =
      ((toUnit Γ ≫ U ≫ D.A.obs.arrow) ≫ Upper.comap (ptIncl D.A)) ≫
        Upper.dagger (ptCat D.A) := by
    rw [Category.assoc (toUnit Γ ≫ U ≫ D.A.obs.arrow), Upper.dagger_lowerImage]
    exact (Category.assoc _ _ _).symm
  refine (Iff.of_eq (congrArg (Truth.Holds ρ) (Category.assoc _ _ _).symm)).trans
    (e₁.trans (e₂.trans ((Iff.of_eq (congrArg _ e₃)).trans (Upper.mem_dagger _ _ _)))) |>.trans ?_
  constructor
  · intro h
    refine h.map fun T e ⟨x, hx, hxU⟩ => ⟨x, ?_, ?_⟩
    · simpa only [IdealSubmonad.Mem, IdealSubmonad.incl_arrow, Category.assoc] using hx
    · rw [← Category.assoc, Upper.mem_comap] at hxU
      simpa only [Category.assoc, comp_toUnit_assoc] using hxU
  · intro h
    refine h.map fun T e ⟨x, hx, hxU⟩ => ⟨x, ?_, ?_⟩
    · simpa only [IdealSubmonad.Mem, IdealSubmonad.incl_arrow, Category.assoc] using hx
    · rw [← Category.assoc, Upper.mem_comap]
      simpa only [Category.assoc, comp_toUnit_assoc] using hxU

/-! ## The restriction map `O_D → Alg(JΣ)(K D, Σ)` -/

/-- Restriction of a global observation of an effective dcpo is a `JΣ`-algebra map
`K D → Σ`. -/
def observationRestrict (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ)
    (U : 𝟙_ C ⟶ (D.A.obs : C)) :
    (pointComparison hD).obj D ⟶ Admitted.sigmaAlgebra σ ρ where
  f := obsRestrict D.A U
  h := by
    apply OmegaFunctor.ext
    apply (cancel_mono σ.arrow).mp
    apply Truth.ext (ρ := ρ)
    intro T I
    have e₁ := holds_map_sigmaSup (obsRestrict D.A U) I
    have e₂ := holds_sup_obsRestrict hD D U I
    have l : I ≫ ((Admitted.monad ρ σ).map (obsRestrict D.A U) ≫
        (Admitted.sigmaAlgebra σ ρ).a).arrow ≫ σ.arrow =
        I ≫ ((Admitted.submonad ρ σ).map (obsRestrict D.A U)).arrow ≫
          (Admitted.sigmaSup σ ρ).arrow ≫ σ.arrow := by
      simp only [OmegaFunctor.arrow_comp, Category.assoc]
      rfl
    have r : I ≫ (((pointComparison hD).obj D).a ≫ obsRestrict D.A U).arrow ≫ σ.arrow =
        I ≫ ((pointComparison hD).obj D).a.arrow ≫ (obsRestrict D.A U).arrow ≫ σ.arrow := by
      simp only [OmegaFunctor.arrow_comp, Category.assoc]
    refine (Iff.of_eq (congrArg (Truth.Holds ρ) l)).trans (e₁.trans (Iff.trans ?_
      (e₂.symm.trans (Iff.of_eq (congrArg (Truth.Holds ρ) r.symm)))))
    constructor
    · intro h
      exact h.map fun T e ⟨x, hx, hxU⟩ =>
        ⟨x, hx, (ObservedPreorder.holds_obsRestrict _ _ x).mp hxU⟩
    · intro h
      exact h.map fun T e ⟨x, hx, hxU⟩ =>
        ⟨x, hx, (ObservedPreorder.holds_obsRestrict _ _ x).mpr hxU⟩

@[simp] theorem observationRestrict_f (hD : IsDominance ρ σ) (D : EffectiveDcpo ρ σ)
    (U : 𝟙_ C ⟶ (D.A.obs : C)) : (observationRestrict hD D U).f = obsRestrict D.A U := rfl

/-- Restriction is natural in effective maps. -/
theorem observationRestrict_comap (hD : IsDominance ρ σ) {D E : EffectiveDcpo ρ σ} (f : D ⟶ E)
    (V : 𝟙_ C ⟶ (E.A.obs : C)) :
    observationRestrict hD D (V ≫ obsComap f.f) =
      (pointComparison hD).map f ≫ observationRestrict hD E V :=
  Monad.Algebra.Hom.ext (ObservedPreorder.obsRestrict_comap f.f V)

/-! ## Canonical completions -/

/-- On `FΣ P` an observation is determined by its restriction to effective points: it is the
extension `u†` of its trace on principal ideals. -/
theorem observationRestrict_free_injective (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    Function.Injective (observationRestrict hD ((semanticFree ρ σ).obj P)) := by
  intro U U' h
  have hf : obsRestrict _ U = obsRestrict _ U' := congrArg Monad.Algebra.Hom.f h
  have hU : (Upper.daggerObs P (canonical (σ := σ) P).obs).Factors
      (U ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) := Subobject.factors_comp_arrow U
  have hU' : (Upper.daggerObs P (canonical (σ := σ) P).obs).Factors
      (U' ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) := Subobject.factors_comp_arrow U'
  -- The traces on principal ideals agree, since principal ideals are effective points.
  have key : (U ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) ≫ Upper.comap (Ideal.yoneda P) =
      (U' ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) ≫ Upper.comap (Ideal.yoneda P) := by
    apply Upper.ext
    intro T e p
    have he : e = toUnit T := toUnit_unique _ _
    subst he
    rw [← Category.assoc (toUnit T) (U ≫ ((semanticFree ρ σ).obj P).A.obs.arrow),
      Upper.mem_comap,
      ← Category.assoc (toUnit T) (U' ≫ ((semanticFree ρ σ).obj P).A.obs.arrow), Upper.mem_comap]
    have hy : (p ≫ ((effectivePointAdj hD).unit.app P).arrow) ≫
        (ptIncl ((semanticFree ρ σ).obj P).A).arrow = p ≫ (Ideal.yoneda P).arrow := by
      rw [Category.assoc]
      exact congrArg (p ≫ ·) (congrArg OmegaFunctor.arrow (unit_ptIncl hD P))
    have h₁ := ObservedPreorder.holds_obsRestrict_of_eq _ U _ _ hy
    have h₂ := ObservedPreorder.holds_obsRestrict_of_eq _ U' _ _ hy
    rw [hf] at h₁
    exact h₁.symm.trans h₂
  apply (cancel_mono ((semanticFree ρ σ).obj P).A.obs.arrow).mp
  refine (Upper.daggerObs_fixed hU).symm.trans (Eq.trans ?_ (Upper.daggerObs_fixed hU'))
  have := congrArg (· ≫ Upper.dagger P) key
  simpa only [Category.assoc] using this

/-- The semidecidable upper predicate named by a monotone `v : P → Σ`. -/
def semidecidableOfHom {P : OmegaCat ρ} (v : P ⟶ SemidecidableUpper.sigma ρ σ) :
    𝟙_ C ⟶ (SemidecidableUpper.obj σ P).carrier :=
  SemidecidableUpper.encode σ P (fst _ _ ≫ v.arrow) (by
    intro T e p q h
    have h' := (OmegaCat.induced_relates _ _ _ _).mp (v.map_rel h)
    simpa only [lift_fst_assoc, Category.assoc] using h')

theorem holds_semidecidableOfHom {P : OmegaCat ρ} (v : P ⟶ SemidecidableUpper.sigma ρ σ)
    (p : Γ ⟶ P.carrier) :
    Truth.Holds ρ (SemidecidableUpper.value σ (toUnit Γ ≫ semidecidableOfHom v) p) ↔
      Truth.Holds ρ (p ≫ v.arrow ≫ σ.arrow) := by
  rw [semidecidableOfHom, SemidecidableUpper.value_encode, Category.assoc, lift_fst_assoc]

/-- On `FΣ P` every algebra map `K FΣ P → Σ` is a restriction: of `(↑v)†`, where `v` is its
restriction along `η`. -/
theorem observationRestrict_free_surjective (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    Function.Surjective (observationRestrict hD ((semanticFree ρ σ).obj P)) := by
  intro ψ
  obtain ⟨v, hv⟩ : ∃ v : P ⟶ SemidecidableUpper.sigma ρ σ, v =
    (effectivePointAdj hD).unit.app P ≫ ψ.f :=
    ⟨_, rfl⟩
  have hW : ((semanticFree ρ σ).obj P).A.obs.Factors
      (semidecidableOfHom v ≫ SemidecidableUpper.toUpper σ P ≫ Upper.dagger P) := by
    rw [← Category.assoc]
    change (Upper.daggerObs P (canonical (σ := σ) P).obs).Factors _
    apply Upper.dagger_mem_daggerObs
    exact Subobject.factors_of_le _ (le_generated _)
      ((SemidecidableUpper.factors_uppers _).mpr ⟨_, rfl⟩)
  have hWa := Subobject.factorThru_arrow _ _ hW
  generalize ((semanticFree ρ σ).obj P).A.obs.factorThru _ hW = W at hWa
  refine ⟨W, ?_⟩
  -- Algebra maps out of `K FΣ P ≅ JΣ P` are determined by their restriction along `η`.
  apply (cancel_epi (pointComparisonFreeIso hD P).inv).mp
  apply ((Admitted.monad ρ σ).adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Monad.adj_unit, Monad.forget_map, Monad.Algebra.comp_f]
  change (Admitted.submonad ρ σ).unit P ≫ (pointFreeIso hD P).inv ≫ _ =
    (Admitted.submonad ρ σ).unit P ≫ (pointFreeIso hD P).inv ≫ _
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (unit_pointFreeIso_inv hD P))).trans (Eq.trans ?_
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.f) (unit_pointFreeIso_inv hD P))).trans
        hv.symm).symm)
  apply OmegaFunctor.ext
  apply (cancel_mono σ.arrow).mp
  apply Truth.ext (ρ := ρ)
  intro T p
  have hy : (p ≫ ((effectivePointAdj hD).unit.app P).arrow) ≫
      (ptIncl ((semanticFree ρ σ).obj P).A).arrow = p ≫ (Ideal.yoneda P).arrow := by
    rw [Category.assoc]
    exact congrArg (p ≫ ·) (congrArg OmegaFunctor.arrow (unit_ptIncl hD P))
  have h₁ := ObservedPreorder.holds_obsRestrict_of_eq _ W _ _ hy
  rw [hWa] at h₁
  have h₂ : Upper.Mem (Ideal.obj P) (p ≫ (Ideal.yoneda P).arrow)
      (toUnit T ≫ semidecidableOfHom v ≫ SemidecidableUpper.toUpper σ P ≫ Upper.dagger P) ↔
      Truth.Holds ρ (p ≫ v.arrow ≫ σ.arrow) := by
    rw [← Category.assoc (semidecidableOfHom v), ← Category.assoc (toUnit T), ← Upper.mem_comap,
      Category.assoc _ (Upper.dagger P), Upper.dagger_comap_yoneda, Category.comp_id,
      ← Category.assoc, SemidecidableUpper.mem_toUpper, holds_semidecidableOfHom]
  refine Iff.trans ?_ (h₁.trans h₂) |>.trans ?_
  · simp only [OmegaFunctor.arrow_comp, Category.assoc, observationRestrict_f]
  · rfl

/-! ## Retracts of canonical completions -/

/-- A retraction `q s = 1` makes `s* q* = 1` on observations. -/
theorem obsComap_retract {D B : EffectiveDcpo ρ σ} {s : D ⟶ B} {q : B ⟶ D}
    (hsq : s ≫ q = 𝟙 D) : obsComap q.f ≫ obsComap s.f = 𝟙 (D.A.obs : C) := by
  rw [← ObservedPreorder.obsComap_comp, ← Monad.Algebra.comp_f, hsq, Monad.Algebra.id_f,
    ObservedPreorder.obsComap_id]

theorem observationRestrict_injective (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) : Function.Injective (observationRestrict hD D) := by
  obtain ⟨P, s, q, hsq⟩ := hDr
  intro U U' h
  have h' : U ≫ obsComap q.f = U' ≫ obsComap q.f := by
    apply observationRestrict_free_injective hD P
    rw [observationRestrict_comap, observationRestrict_comap, h]
  calc U = U ≫ obsComap q.f ≫ obsComap s.f := by rw [obsComap_retract hsq, Category.comp_id]
    _ = U' ≫ obsComap q.f ≫ obsComap s.f := by rw [← Category.assoc, h', Category.assoc]
    _ = U' := by rw [obsComap_retract hsq, Category.comp_id]

theorem observationRestrict_surjective (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) : Function.Surjective (observationRestrict hD D) := by
  obtain ⟨P, s, q, hsq⟩ := hDr
  intro φ
  obtain ⟨W, hW⟩ := observationRestrict_free_surjective hD P ((pointComparison hD).map q ≫ φ)
  refine ⟨W ≫ obsComap s.f, ?_⟩
  rw [observationRestrict_comap, hW, ← Category.assoc, ← CategoryTheory.Functor.map_comp, hsq,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-! ## The order -/

open ObservedPreorder in
/-- On `FΣ P` restriction reflects the order: `W ≤ W'` follows from `W|Pt ≤ W'|Pt`, since
`W = u†` for its trace `u` on principal ideals, which are effective points. -/
theorem le_of_observationRestrict_le_free (hD : IsDominance ρ σ) (P : OmegaCat ρ)
    {U U' : Observation ((semanticFree ρ σ).obj P).A}
    (h : observationRestrict hD _ U ≤ observationRestrict hD _ U') : U ≤ U' := by
  have h' := (obsRestrict_le_iff _ U U').mp h
  have hU : (Upper.daggerObs P (canonical (σ := σ) P).obs).Factors
      ((U : 𝟙_ C ⟶ _) ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) := Subobject.factors_comp_arrow _
  have hU' : (Upper.daggerObs P (canonical (σ := σ) P).obs).Factors
      ((U' : 𝟙_ C ⟶ _) ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) :=
    Subobject.factors_comp_arrow _
  -- The traces on principal ideals are ordered, since principal ideals are effective points.
  have key : (Upper.obj P).relates
      (((U : 𝟙_ C ⟶ _) ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) ≫ Upper.comap (Ideal.yoneda P))
      (((U' : 𝟙_ C ⟶ _) ≫ ((semanticFree ρ σ).obj P).A.obs.arrow) ≫
        Upper.comap (Ideal.yoneda P)) := by
    apply (Upper.relates_iff _ _ _).mpr
    intro T e p hp
    rw [toUnit_unique e (toUnit T), ← Category.assoc (toUnit T), Upper.mem_comap] at hp ⊢
    have hy : (p ≫ ((effectivePointAdj hD).unit.app P).arrow) ≫
        (ptIncl ((semanticFree ρ σ).obj P).A).arrow = p ≫ (Ideal.yoneda P).arrow := by
      rw [Category.assoc]
      exact congrArg (p ≫ ·) (congrArg OmegaFunctor.arrow (unit_ptIncl hD P))
    rw [← hy] at hp ⊢
    exact h' _ hp
  -- Extension `u ↦ u†` is monotone.
  change (Upper.obj _).relates _ _
  rw [← Upper.daggerObs_fixed hU, ← Upper.daggerObs_fixed hU']
  apply (Upper.relates_iff _ _ _).mpr
  intro T e I hI
  simp only [← Category.assoc] at hI ⊢
  refine (Upper.mem_dagger P I _).mpr (((Upper.mem_dagger P I _).mp hI).map
    fun T' e' ⟨p, hp, hpU⟩ => ⟨p, hp, ?_⟩)
  have := (Upper.relates_iff _ _ _).mp key (e' ≫ e) p (by simpa only [Category.assoc] using hpU)
  simpa only [Category.assoc] using this

open ObservedPreorder in
/-- For `D ∈ CΣ`, restriction to effective points preserves and reflects the order. -/
theorem observationRestrict_le_iff (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) (U U' : Observation D.A) :
    observationRestrict hD D U ≤ observationRestrict hD D U' ↔ U ≤ U' := by
  refine ⟨fun h => ?_, obsRestrict_mono D.A⟩
  obtain ⟨P, s, q, hsq⟩ := hDr
  have hq : Observation.comap q.f U ≤ Observation.comap q.f U' := by
    apply le_of_observationRestrict_le_free hD P
    change observationRestrict hD _ ((U : 𝟙_ C ⟶ _) ≫ obsComap q.f) ≤
      observationRestrict hD _ ((U' : 𝟙_ C ⟶ _) ≫ obsComap q.f)
    rw [observationRestrict_comap, observationRestrict_comap]
    exact OmegaFunctor.comp_mono (le_refl _) h
  have hs := (Observation.comap s.f).monotone hq
  have e (W : Observation D.A) : Observation.comap s.f (Observation.comap q.f W) = W := by
    change ((W : 𝟙_ C ⟶ _) ≫ obsComap q.f) ≫ obsComap s.f = W
    rw [Category.assoc, obsComap_retract hsq, Category.comp_id]
  rwa [e, e] at hs

/-- **Observation comparison** (the display after Proposition 18.3): for `D ∈ CΣ`,
restriction to effective points is an order isomorphism `O_D ≅ Alg(JΣ)(PtΣ D, Σ)`, with
`O_D` ordered by inclusion and algebra maps by the pointwise order. -/
def observationOrderIso (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) :
    ObservedPreorder.Observation D.A ≃o
      ((pointComparison hD).obj D ⟶ Admitted.sigmaAlgebra σ ρ) where
  toEquiv := Equiv.ofBijective (observationRestrict hD D)
    ⟨observationRestrict_injective hD hDr, observationRestrict_surjective hD hDr⟩
  map_rel_iff' := observationRestrict_le_iff hD hDr _ _

@[simp] theorem observationOrderIso_apply (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) (U : ObservedPreorder.Observation D.A) :
    observationOrderIso hD hDr U = observationRestrict hD D U := rfl

/-- The observation comparison is natural in effective maps between objects of `CΣ`. -/
theorem observationOrderIso_comap (hD : IsDominance ρ σ) {D E : EffectiveDcpo ρ σ}
    (hDr : IsCanonicalRetract ρ σ D) (hEr : IsCanonicalRetract ρ σ E) (f : D ⟶ E)
    (V : ObservedPreorder.Observation E.A) :
    observationOrderIso hD hDr (ObservedPreorder.Observation.comap f.f V) =
      (pointComparison hD).map f ≫ observationOrderIso hD hEr V :=
  observationRestrict_comap hD f V

end EffectiveDomainTheory
