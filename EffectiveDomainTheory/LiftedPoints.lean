import EffectiveDomainTheory.LiftedObservations

/-!
# Effective points of the domain lift (§4.12, Theorem 4.53, (4.21))

For an observed dcpo `D` and a dominance `Σ` with partial map classifier `LΣ`,

  `λ_D : PtΣ(D⊥) ≅ LΣ PtΣ(D)`,

natural in `D` and compatible with units and multiplication.

* `Partial.factors_points_observed_iff`: an Ω-partial element `(p, x)` of `D` is an effective
  point of `D⊥` exactly when `p ∈ Σ` and `x` is an effective point of `D` under `p`. Evaluating
  definedness `⊤⁺` shows `p ∈ Σ`; under `p`, evaluation of `U⁺` is evaluation of `U` at `x`.
  Conversely each `U⁺(p, x)` lies in `Σ` because `Σ` is a dominance, and the observations
  taking a `Σ`-value at a partial element form an observation structure (Lemma 4.18).
* `Partial.lambda`: an effective point `(p, x)` gives the `Σ`-partial element of `PtΣ(D)`
  with the same extent and value (`Partial.lambda_value`). `Partial.lambdaInv` sends a
  `Σ`-partial element to the Ω-partial element with the same extent and value
  (`Partial.lambdaInv_value`). They are inverse (`Partial.lambdaIso`). No Boolean decision
  replaces a partial extent.
* `Partial.lambda_natural`, `Partial.lambda_eta`, `Partial.lambda_mult`: the naturality
  square, and compatibility with the units and multiplications of `D ↦ D⊥` and of `LΣ`.
  Both sides use the same dependent extents and values.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Upper Points

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Partial

open PartialMapClassifier
open ObservedDcpo (pts)

variable (X : ObservedDcpo ρ σ)

/-! ## Effective points of `D⊥` -/

variable {X} in
/-- Under definedness, evaluation of `U⁺` is evaluation of `U` at the value. -/
theorem value_positive {s : Γ ⟶ (omegaLift ρ X.dcpo.A.carrier).obj} {x : Γ ⟶ X.dcpo.A.carrier}
    (h : s = x ≫ (omegaLift ρ X.dcpo.A.carrier).defined) (U : Γ ⟶ (Upper.obj X.dcpo.A).carrier) :
    value X.dcpo.A x U = value (obj (omegaLift ρ) X.dcpo.A) s (U ≫ positive X.dcpo.A) := by
  apply eq_of_holds
  intro T t
  rw [factors_value, factors_value, ← Category.assoc t U, h, ← Category.assoc t x,
    eta_mem_positive]

variable {X} in
/-- Evaluation of definedness `⊤⁺` is the extent. -/
theorem value_top_positive (s : Γ ⟶ (omegaLift ρ X.dcpo.A.carrier).obj) :
    value (obj (omegaLift ρ) X.dcpo.A) s ((toUnit Γ ≫ Upper.top X.dcpo.A) ≫ positive X.dcpo.A) =
      extent (L := omegaLift ρ) s := by
  apply eq_of_holds
  intro T t
  rw [factors_value, factors_extent, ← Category.assoc t, ← Category.assoc t, comp_toUnit,
    mem_top_positive]

/-- An Ω-partial element `(p, x)` is an effective point of `D⊥` exactly when `p ∈ Σ` and `x`
is an effective point of `D` under `p`. -/
theorem factors_points_observed_iff (hD : IsDominance ρ σ)
    (s : Γ ⟶ (omegaLift ρ X.dcpo.A.carrier).obj) :
    (pts (observed X)).Factors s ↔ Admissible ρ σ (extent (L := omegaLift ρ) s) ∧
      ∀ ⦃T : C⦄ (k : T ⟶ Γ) (x : T ⟶ X.dcpo.A.carrier),
        k ≫ s = x ≫ (omegaLift ρ X.dcpo.A.carrier).defined → (pts X).Factors x := by
  constructor
  · intro h
    have hpts := (factors_points_iff (P := (observed X).dcpo.A) (O := (observed X).obs) s).mp h
    refine ⟨?_, fun T k x hx => ?_⟩
    · have k₀ : Admissible ρ σ (value (obj (omegaLift ρ) X.dcpo.A) (𝟙 Γ ≫ s)
          ((toUnit Γ ≫ Upper.top X.dcpo.A) ≫ positive X.dcpo.A)) :=
        hpts (𝟙 Γ) _ (top_positive_mem_observed X Γ)
      rwa [Category.id_comp, value_top_positive] at k₀
    · refine (factors_points_iff (P := X.dcpo.A) (O := X.obs) x).mpr fun T' e U hU => ?_
      have k₀ : Admissible ρ σ (value (obj (omegaLift ρ) X.dcpo.A) ((e ≫ k) ≫ s)
          (U ≫ positive X.dcpo.A)) := hpts (e ≫ k) _ (positive_mem_observed X hU)
      rwa [value_positive (s := (e ≫ k) ≫ s) (x := e ≫ x)
        (by rw [Category.assoc, hx, Category.assoc])]
  · rintro ⟨hext, hval⟩
    refine (factors_points_generated_iff hD (P := (observed X).dcpo.A)
      (G := positiveObs X.dcpo.A X.obs) s).mpr fun T e U' hU' => ?_
    obtain ⟨U, hU, rfl⟩ := (factors_positiveObs U').mp hU'
    obtain ⟨p, hpdef⟩ : ∃ p, p = extent (L := omegaLift ρ) (e ≫ s) := ⟨_, rfl⟩
    have hp : Admissible ρ σ p := by
      rw [hpdef, extent_substitute]
      exact admissible_pullback ρ σ e hext
    have hpf : ∀ ⦃S : C⦄ (t : S ⟶ T), p.Factors t ↔
        ∃ y : S ⟶ X.dcpo.A.carrier, t ≫ e ≫ s = y ≫ (omegaLift ρ X.dcpo.A.carrier).defined :=
      fun S t => by rw [hpdef, factors_extent]
    obtain ⟨x, hx⟩ := (hpf p.arrow).mp (Subobject.factors_self p)
    have hxpt : (pts X).Factors x := hval (p.arrow ≫ e) x (by rw [Category.assoc]; exact hx)
    obtain ⟨Q, hQdef⟩ : ∃ Q, Q = value X.dcpo.A x (p.arrow ≫ U) := ⟨_, rfl⟩
    have hQ : Admissible ρ σ Q := by
      have k₀ := (factors_points_iff (P := X.dcpo.A) (O := X.obs) x).mp hxpt (𝟙 _) (p.arrow ≫ U)
        (Subobject.factors_of_factors_right _ hU)
      rw [hQdef]
      simpa only [Category.id_comp] using k₀
    have key : value (obj (omegaLift ρ) X.dcpo.A) (e ≫ s) (U ≫ positive X.dcpo.A) =
        Subobject.mk (Q.arrow ≫ p.arrow) := by
      apply eq_of_holds
      intro T' t
      rw [factors_value, ← Category.assoc t U, mem_positive]
      constructor
      · rintro ⟨S, d, hd, y, hy, hyU⟩
        have := hd
        apply holds_of_cover d
        have htp : p.Factors (d ≫ t) :=
          (hpf (d ≫ t)).mpr ⟨y, by simpa only [Category.assoc] using hy⟩
        obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ≫ p.arrow = d ≫ t :=
          ⟨p.factorThru (d ≫ t) htp, Subobject.factorThru_arrow _ _ _⟩
        have hyw : y = w₀ ≫ x := value_unique (L := omegaLift ρ) (a := d ≫ t ≫ e ≫ s) hy (by
          rw [Category.assoc w₀, ← hx, ← Category.assoc w₀, hw₀, Category.assoc])
        have hQw : Q.Factors w₀ := by
          rw [hQdef, factors_value, ← hyw, ← Category.assoc, hw₀]
          simpa only [Category.assoc] using hyU
        exact (Subobject.mk_factors_iff _ _).mpr ⟨Q.factorThru w₀ hQw,
          (by rw [Subobject.factorThru_arrow_assoc, hw₀] :
            Q.factorThru w₀ hQw ≫ Q.arrow ≫ p.arrow = d ≫ t)⟩
      · intro ht
        obtain ⟨w, hw⟩ : ∃ w : T' ⟶ (Q : C), w ≫ Q.arrow ≫ p.arrow = t :=
          (Subobject.mk_factors_iff _ _).mp ht
        subst hw
        have hQw : (value X.dcpo.A x (p.arrow ≫ U)).Factors (w ≫ Q.arrow) := by
          rw [← hQdef]
          exact Subobject.factors_comp_arrow w
        rw [factors_value] at hQw
        refine Locally.here ⟨(w ≫ Q.arrow) ≫ x, ?_, ?_⟩
        · simp only [Category.id_comp, Category.assoc, hx]
        · simpa only [Category.id_comp, Category.assoc] using hQw
    change Admissible ρ σ (value (obj (omegaLift ρ) X.dcpo.A) (e ≫ s) (U ≫ positive X.dcpo.A))
    rw [key]
    exact hD.comp Q.arrow p.arrow (by rwa [Subobject.mk_arrow]) (by rwa [Subobject.mk_arrow])

/-! ## The comparison `λ_D` -/

variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- The extent of the generic effective point of `D⊥`. -/
abbrev genExtent : Subobject (pts (observed X) : C) :=
  extent (L := omegaLift ρ) (Y := X.dcpo.A.carrier) (pts (observed X)).arrow

theorem exists_genValue : ∃ x : (genExtent X : C) ⟶ X.dcpo.A.carrier,
    (genExtent X).arrow ≫ (pts (observed X)).arrow =
      x ≫ (omegaLift ρ X.dcpo.A.carrier).defined :=
  (factors_extent (L := omegaLift ρ) (Y := X.dcpo.A.carrier) _ _).mp (Subobject.factors_self _)

/-- The value of the generic effective point of `D⊥` under its extent. -/
def genValue : (genExtent X : C) ⟶ X.dcpo.A.carrier := Classical.choose (exists_genValue X)

theorem genValue_spec : (genExtent X).arrow ≫ (pts (observed X)).arrow =
    genValue X ≫ (omegaLift ρ X.dcpo.A.carrier).defined :=
  Classical.choose_spec (exists_genValue X)

include hD in
theorem genValue_factors : (pts X).Factors (genValue X) :=
  ((factors_points_observed_iff X hD _).mp (Subobject.factors_self _)).2 _ _ (genValue_spec X)

/-- `λ_D : PtΣ(D⊥) → LΣ PtΣ(D)`: the same extent, now in `Σ`, and the same value, now an
effective point. -/
def lambda : (pts (observed X) : C) ⟶ (L (pts X : C)).obj :=
  (L (pts X : C)).name (genExtent X).arrow
    ((pts X).factorThru (genValue X) (genValue_factors X hD))
    (by
      rw [Subobject.mk_arrow]
      exact ((factors_points_observed_iff X hD _).mp (Subobject.factors_self _)).1)

variable {X}

theorem lambda_value (a : T ⟶ (pts (observed X) : C)) (y : T ⟶ (pts X : C)) :
    a ≫ lambda X hD L = y ≫ (L (pts X : C)).defined ↔
      a ≫ (pts (observed X)).arrow =
        (y ≫ (pts X).arrow) ≫ (omegaLift ρ X.dcpo.A.carrier).defined := by
  rw [lambda, (L (pts X : C)).value_iff ((L (pts X : C)).name_pullback ..)]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    simp only [Category.assoc, genValue_spec, Subobject.factorThru_arrow_assoc]
  · intro h
    have ha : (genExtent X).Factors a :=
      (factors_extent (L := omegaLift ρ) (Y := X.dcpo.A.carrier) _ a).mpr ⟨_, h⟩
    refine ⟨(genExtent X).factorThru a ha, Subobject.factorThru_arrow .., ?_⟩
    apply (cancel_mono (pts X).arrow).mp
    rw [Category.assoc, Subobject.factorThru_arrow]
    refine value_unique (L := omegaLift ρ) (a := a ≫ (pts (observed X)).arrow) ?_ h
    conv_lhs => rw [← Subobject.factorThru_arrow _ a ha]
    simp only [Category.assoc, genValue_spec]

variable (X)

theorem lambdaInv_factors :
    (pts (observed X)).Factors
      ((liftingFunctor hD L).map (pts X).arrow ≫ toOmega L X.dcpo.A.carrier) := by
  refine (factors_points_observed_iff X hD _).mpr ⟨?_, fun T k x hx => ?_⟩
  · rw [extent_toOmega]
    exact extent_admissible _
  · rw [← Category.assoc, toOmega_value, map_value] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact Subobject.factors_comp_arrow y

/-- `λ_D⁻¹ : LΣ PtΣ(D) → PtΣ(D⊥)`: a `Σ`-partial effective point as an Ω-partial element. -/
def lambdaInv : (L (pts X : C)).obj ⟶ (pts (observed X) : C) :=
  (pts (observed X)).factorThru _ (lambdaInv_factors X hD L)

variable {X}

theorem lambdaInv_value (b : T ⟶ (L (pts X : C)).obj) (x : T ⟶ X.dcpo.A.carrier) :
    b ≫ lambdaInv X hD L ≫ (pts (observed X)).arrow =
        x ≫ (omegaLift ρ X.dcpo.A.carrier).defined ↔
      ∃ y : T ⟶ (pts X : C), b = y ≫ (L (pts X : C)).defined ∧ x = y ≫ (pts X).arrow := by
  rw [lambdaInv, Subobject.factorThru_arrow, ← Category.assoc, toOmega_value, map_value]

include hD in
/-- A point of `D⊥` defined at `x` has an effective point `x` of `D` as value. -/
theorem factors_of_value {a : T ⟶ (pts (observed X) : C)} {x : T ⟶ X.dcpo.A.carrier}
    (h : a ≫ (pts (observed X)).arrow = x ≫ (omegaLift ρ X.dcpo.A.carrier).defined) :
    (pts X).Factors x :=
  ((factors_points_observed_iff X hD _).mp (Subobject.factors_comp_arrow a)).2 (𝟙 _) x
    (by rw [Category.id_comp]; exact h)

variable (X)

theorem lambda_lambdaInv : lambda X hD L ≫ lambdaInv X hD L = 𝟙 _ := by
  apply (cancel_mono (pts (observed X)).arrow).mp
  apply (omegaLift ρ X.dcpo.A.carrier).hom_ext
  intro T a x
  rw [Category.id_comp, Category.assoc, ← Category.assoc a, lambdaInv_value]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (lambda_value hD L a y).mp hy
  · intro h
    have hx := factors_of_value hD h
    refine ⟨(pts X).factorThru x hx, (lambda_value hD L a _).mpr ?_,
      (Subobject.factorThru_arrow ..).symm⟩
    rw [Subobject.factorThru_arrow]
    exact h

theorem lambdaInv_lambda : lambdaInv X hD L ≫ lambda X hD L = 𝟙 _ := by
  apply (L (pts X : C)).hom_ext
  intro T b y
  rw [Category.comp_id, ← Category.assoc, lambda_value, Category.assoc b, lambdaInv_value]
  constructor
  · rintro ⟨y', hy', hyy⟩
    rw [hy', (cancel_mono (pts X).arrow).mp hyy]
  · intro h
    exact ⟨y, h, rfl⟩

/-- (4.21): `PtΣ(D⊥) ≅ LΣ PtΣ(D)`. -/
@[simps] def lambdaIso : (pts (observed X) : C) ≅ (L (pts X : C)).obj where
  hom := lambda X hD L
  inv := lambdaInv X hD L
  hom_inv_id := lambda_lambdaInv X hD L
  inv_hom_id := lambdaInv_lambda X hD L

/-! ## Naturality and compatibility with the monad structure -/

variable {X}

/-- The naturality square of `λ`. -/
theorem lambda_natural {Y : ObservedDcpo ρ σ} (f : X ⟶ Y) :
    ObservedDcpo.pointsFunctor.map (mapObs f) ≫ lambda Y hD L =
      lambda X hD L ≫ (liftingFunctor hD L).map (ObservedDcpo.pointsFunctor.map f) := by
  apply (L (pts Y : C)).hom_ext
  intro T a y
  have hl : a ≫ ObservedDcpo.pointsFunctor.map (mapObs f) ≫ lambda Y hD L =
        y ≫ (L (pts Y : C)).defined ↔
      ∃ x : T ⟶ X.dcpo.A.carrier, a ≫ (pts (observed X)).arrow =
        x ≫ (omegaLift ρ X.dcpo.A.carrier).defined ∧ y ≫ (pts Y).arrow = x ≫ f.map.f.arrow := by
    rw [← Category.assoc a, lambda_value, Category.assoc a, ObservedDcpo.pointsFunctor_map_arrow,
      mapObs_arrow, ← Category.assoc a]
    exact map_value isDominance_top (L := omegaLift ρ) _ _ _
  have hr : a ≫ lambda X hD L ≫ (liftingFunctor hD L).map (ObservedDcpo.pointsFunctor.map f) =
        y ≫ (L (pts Y : C)).defined ↔
      ∃ y' : T ⟶ (pts X : C), a ≫ lambda X hD L = y' ≫ (L (pts X : C)).defined ∧
        y = y' ≫ ObservedDcpo.pointsFunctor.map f := by
    rw [← Category.assoc a]
    exact map_value hD (L := L) _ _ _
  rw [hl, hr]
  simp only [lambda_value]
  constructor
  · rintro ⟨x, hx, hyx⟩
    have hxpt := factors_of_value hD hx
    refine ⟨(pts X).factorThru x hxpt, by rw [Subobject.factorThru_arrow]; exact hx, ?_⟩
    apply (cancel_mono (pts Y).arrow).mp
    rw [hyx, Category.assoc, ObservedDcpo.pointsFunctor_map_arrow,
      Subobject.factorThru_arrow_assoc]
  · rintro ⟨y', hy', rfl⟩
    refine ⟨y' ≫ (pts X).arrow, hy', ?_⟩
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, Category.assoc]

variable (X)

/-- `λ` carries the unit of domain lifting to the unit of `LΣ`. -/
theorem lambda_eta :
    ObservedDcpo.pointsFunctor.map (etaObs X) ≫ lambda X hD L = (L (pts X : C)).defined := by
  apply (L (pts X : C)).hom_ext
  intro T a y
  rw [← Category.assoc a, lambda_value, Category.assoc a, ObservedDcpo.pointsFunctor_map_arrow,
    etaObs_arrow, ← Category.assoc a]
  constructor
  · intro h
    rw [(cancel_mono (pts X).arrow).mp ((cancel_mono _).mp h)]
  · intro h
    rw [(cancel_mono _).mp h]

/-- `λ` carries the multiplication of domain lifting to the multiplication of `LΣ`. -/
theorem lambda_mult :
    ObservedDcpo.pointsFunctor.map (multObs X) ≫ lambda X hD L =
      lambda (observed X) hD L ≫ (liftingFunctor hD L).map (lambda X hD L) ≫
        bind hD L (𝟙 (L (pts X : C)).obj) := by
  apply (L (pts X : C)).hom_ext
  intro T a y
  have hl : a ≫ ObservedDcpo.pointsFunctor.map (multObs X) ≫ lambda X hD L =
        y ≫ (L (pts X : C)).defined ↔
      ∃ b : T ⟶ (omegaLift ρ X.dcpo.A.carrier).obj,
        a ≫ (pts (observed (observed X))).arrow =
          b ≫ (omegaLift ρ (omegaLift ρ X.dcpo.A.carrier).obj).defined ∧
        b = (y ≫ (pts X).arrow) ≫ (omegaLift ρ X.dcpo.A.carrier).defined := by
    rw [← Category.assoc a, lambda_value, Category.assoc a,
      ObservedDcpo.pointsFunctor_map_arrow, multObs_arrow, ← Category.assoc a]
    exact mult_value isDominance_top (L := omegaLift ρ) _ _
  have hr : a ≫ lambda (observed X) hD L ≫ (liftingFunctor hD L).map (lambda X hD L) ≫
        bind hD L (𝟙 (L (pts X : C)).obj) = y ≫ (L (pts X : C)).defined ↔
      ∃ b : T ⟶ (pts (observed X) : C), a ≫ lambda (observed X) hD L =
        b ≫ (L (pts (observed X) : C)).defined ∧
          b ≫ lambda X hD L = y ≫ (L (pts X : C)).defined := by
    rw [← Category.assoc a, ← Category.assoc]
    refine (mult_value hD (L := L) _ _).trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨b, hb, hcb⟩ := (map_value hD (L := L) _ _ _).mp hc
      exact ⟨b, hb, hcb.symm⟩
    · rintro ⟨b, hb, hbc⟩
      exact ⟨_, (map_value hD (L := L) _ _ _).mpr ⟨b, hb, hbc.symm⟩, rfl⟩
  rw [hl, hr]
  constructor
  · rintro ⟨b', hb', rfl⟩
    have hb'pt := factors_of_value (X := observed X) hD hb'
    refine ⟨(pts (observed X)).factorThru _ hb'pt, (lambda_value hD L _ _).mpr ?_,
      (lambda_value hD L _ _).mpr ?_⟩
    · rw [Subobject.factorThru_arrow]
      exact hb'
    · rw [Subobject.factorThru_arrow]
  · rintro ⟨b, hb, hby⟩
    exact ⟨b ≫ (pts (observed X)).arrow, (lambda_value hD L _ _).mp hb,
      (lambda_value hD L _ _).mp hby⟩

end Partial

end EffectiveDomainTheory
