import EffectiveDomainTheory.DomainTheory.SigmaConstants
import EffectiveDomainTheory.DomainTheory.ApproximableMaps
import EffectiveDomainTheory.DomainTheory.ObservedAlgebraic
import EffectiveDomainTheory.DomainTheory.ObservationInformation
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain
import EffectiveDomainTheory.PartialFunctions.ChuRepresentation
import EffectiveDomainTheory.Foundations.FiniteSubsets

/-!
# Discrete dcpos: observations, continuity and presentations (15.4, 19.5, 31.4)

The manuscript uses discrete objects three times.

* **Example 15.4.** "Give the discrete object `2` either the family of `Σ`-constant observations
  or the family `Σ^2` of all semidecidable predicates. Both are observation structures … A directed
  inhabited ideal of a discrete order is a singleton, so both observed domains are algebraic.
  Every point is effective in both, and both effective-point algebras are the same discrete
  algebra `2`. Nevertheless the identity from the constant-observation domain to the full
  semidecidable-observation domain is not effective. Its inverse image of `b ↦ [b = 1]` is not
  constant, as evaluation at `0` and `1` shows."
* **Remark 31.4.** "For the discrete object `2` with only `Σ`-constant observations …, the map
  `R_D : O_D → Σ^{Pt D}` misses the predicate `b ↦ [b = 1]`."
* **Example 19.5.** A discrete dcpo is continuous, since way-below is equality. In any rounded
  presentation of a discrete dcpo the basic-family map is regular epic, so an effective
  basis would make the dcpo overt. After Proposition 20.2 the same object shows that an
  effective algebraic object need not have the algebraic effective basis.

This file proves them for any dominance in a regular cartesian closed category. The hypotheses
that `Eff` supplies are `⊥ ∈ Σ` and a nondegenerate global context. `ObservationExamplesEff`
instantiates them in `Eff`.

* `DiscreteDcpo.idealIso`, `DiscreteDcpo.freeIso`: the ideals of a discrete order are its
  principal ideals, so the discrete dcpo is the free dcpo on the discrete order.
  `DiscreteDcpo.isAlgebraic` and `DiscreteDcpo.isContinuous` follow, with
  `DiscreteDcpo.wayBelow_iff` (way-below is equality).
* `DiscreteDcpo.overt_of_presentation`: a rounded presentation of a discrete dcpo with an overt
  basis makes the dcpo overt. `DiscreteDcpo.not_presented` and
  `DiscreteDcpo.not_iso_algebraic` give Example 19.5 and the remark after Proposition 20.2.
* `DiscreteDcpo.twoConstant`, `DiscreteDcpo.two`: `2` with its `Σ`-constant observations and with
  `Σ^2`. `DiscreteDcpo.oneUpper` is `b ↦ [b = 1]`. It is `Σ`-valued but not constant
  (`DiscreteDcpo.oneUpper_not_const`), so no effective map `(2, const) → (2, Σ^2)` is the identity
  (`DiscreteDcpo.not_exists_constantToTwo`). `DiscreteDcpo.isIso_pointComparison_twoToConstant`:
  the effective-point algebras agree through the identity.
* `DiscreteDcpo.not_factors_image_restrictObs`: Remark 31.4. Even locally, `b ↦ [b = 1]` is not
  the restriction of a `Σ`-constant observation; `DiscreteDcpo.not_exists_restrictObs_eq` is the
  global form.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace DiscreteDcpo

/-! ## Discrete dcpos are free, algebraic and continuous -/

section Free

variable (ρ) (A : C)

theorem yoneda_sup : (Ideal.yoneda (discrete ρ A)).arrow ≫ sup ρ A = 𝟙 A := by
  have h : Ideal.Mem (discrete ρ A) (𝟙 A) (𝟙 A ≫ (Ideal.yoneda (discrete ρ A)).arrow) :=
    (Ideal.mem_yoneda ..).mpr ((discrete ρ A).refl _)
  simpa only [Category.id_comp] using (eq_sup_of_mem h).symm

theorem sup_yoneda : sup ρ A ≫ (Ideal.yoneda (discrete ρ A)).arrow = 𝟙 _ := by
  apply Ideal.ext
  intro T e a
  rw [← Category.assoc, Ideal.mem_yoneda, discrete_relates, Category.comp_id]
  constructor
  · rintro rfl
    exact sup_mem e
  · exact eq_sup_of_mem

/-- An ideal of a discrete order is principal: `Idl(A) ≅ A`. -/
def idealIso : Ideal.obj (discrete ρ A) ≅ discrete ρ A where
  hom := supHom ρ A
  inv := Ideal.yoneda (discrete ρ A)
  hom_inv_id := OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
    exact sup_yoneda ρ A)
  inv_hom_id := OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
    exact yoneda_sup ρ A)

/-- The discrete dcpo on `A` is the free dcpo on the discrete order. -/
def freeIso : Ideal.completionMonad.free.obj (discrete ρ A) ≅ dcpo ρ A :=
  Monad.Algebra.isoMk (idealIso ρ A)
    (Ideal.leftAdjoint_preservesSup (D := Ideal.completionMonad.free.obj (discrete ρ A))
      (E := dcpo ρ A) (OmegaFunctor.isAdjoint_of_iso (idealIso ρ A)))

/-- **A discrete dcpo is algebraic** (Example 15.4; the remark after Proposition 20.2): it is the
free dcpo on its discrete order, so every element is compact. -/
theorem isAlgebraic : Ideal.IsAlgebraic (dcpo ρ A) :=
  Ideal.IsAlgebraic.of_iso (freeIso ρ A) (Ideal.isAlgebraic_free (discrete ρ A))

/-- **A discrete dcpo is continuous** (Example 19.5): principal ideals are left adjoint to
suprema. -/
theorem isContinuous : Ideal.IsContinuous (dcpo ρ A) :=
  (Ideal.continuous_iff_adjoint _).mpr
    ⟨Ideal.yoneda (discrete ρ A), OmegaFunctor.isAdjoint_of_iso (idealIso ρ A).symm⟩

variable {ρ A}

/-- **Example 19.5**: way-below is equality on a discrete dcpo. -/
theorem wayBelow_iff (p x : Γ ⟶ A) : (Ideal.wayBelow (dcpo ρ A)).Holds p x ↔ p = x := by
  constructor
  · intro h
    exact (discrete_relates ..).mp (Ideal.wayBelow_le _ h)
  · rintro rfl
    apply (Ideal.wayBelow_iff ..).mpr
    intro T e I h
    have h' : e ≫ p = I ≫ sup ρ A := (discrete_relates ..).mp h
    rw [h']
    exact sup_mem I

end Free

/-! ## Example 19.5: no effective basis of a non-overt discrete dcpo -/

section Presentations

variable {A : C}

omit [MonoidalClosed C] in
/-- The semidecidable predicate `(a, e) ↦ [m a = e]` on `A × X`, quantified over `A`, is the
subobject `m : A ↪ X` itself. -/
theorem existsOn_pull_graph {X : C} (m : A ⟶ X) [Mono m] :
    existsOn A (pull (m ▷ X) (graph (𝟙 X))) = Subobject.mk m := by
  refine eq_of_holds fun T x => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, e, he, a, ha⟩ := (holds_existsOn _ x).mp h
    rw [holds_pull, lift_whiskerRight, factors_graph_id] at ha
    exact holds_of_cover e ((Subobject.mk_factors_iff _ _).mpr ⟨a, ha⟩)
  · obtain ⟨a, ha⟩ := (Subobject.mk_factors_iff _ _).mp h
    refine (holds_existsOn _ x).mpr (Locally.here ⟨a, ?_⟩)
    rw [holds_pull, lift_whiskerRight, factors_graph_id, Category.id_comp]
    exact ha

omit [MonoidalClosed C] in
/-- **Example 19.5, first paragraph.** If `m : A ↪ X` is `Σ`-overt and equality on `X` is
`Σ`-classified, the semidecidable predicate `(a, e) ↦ [m a = e]` gives `e ↦ ∃ a : A. [m a = e]`,
which classifies `A` as a `Σ`-subobject of `X`. -/
theorem admissible_mk_of_overt {X : C} (m : A ⟶ X) [Mono m] (hA : Overt ρ σ A)
    (heq : Admissible ρ σ (graph (𝟙 X))) : Admissible ρ σ (Subobject.mk m) :=
  existsOn_pull_graph m ▸ hA X _ (admissible_pullback ρ σ (m ▷ X) heq)

/-- In a rounded presentation of a discrete dcpo the basic-family map is regular epic: every
ideal `I` has a member `b`, (19.2) gives `κ(b) ≤ I`, and discreteness forces equality. -/
theorem isRegularEpi_basic (R : AbstractBasis ρ) (φ : R.completion ≅ dcpo ρ A) :
    IsRegularEpi (R.basic.arrow ≫ φ.hom.f.arrow) := by
  obtain ⟨S, e, he, b, hb⟩ := Ideal.inhabited R.B (φ.inv.f.arrow ≫ R.locus.arrow)
  have hm : R.Mem b (e ≫ φ.inv.f.arrow) := by
    change Ideal.Mem R.B b ((e ≫ φ.inv.f.arrow) ≫ R.locus.arrow)
    rwa [Category.assoc]
  have hle := Ideal.wayBelow_le _ (R.basic_wayBelow hm)
  have hd := φ.hom.f.map_rel hle
  have hinv : φ.inv.f.arrow ≫ φ.hom.f.arrow = 𝟙 _ := by
    have := congrArg OmegaFunctor.arrow (Ideal.inv_hom_f φ)
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id] using this
  have hd' : (discrete ρ A).relates (b ≫ R.basic.arrow ≫ φ.hom.f.arrow)
      ((e ≫ φ.inv.f.arrow) ≫ φ.hom.f.arrow) := by
    have hd2 := hd
    simp only [Category.assoc] at hd2 ⊢
    exact hd2
  have hbk : b ≫ R.basic.arrow ≫ φ.hom.f.arrow = e := by
    rw [(discrete_relates ..).mp hd', Category.assoc, hinv]
    exact Category.comp_id e
  have := he
  have : IsRegularEpi (b ≫ R.basic.arrow ≫ φ.hom.f.arrow) := by
    rw [hbk]
    exact he
  have : StrongEpi (R.basic.arrow ≫ φ.hom.f.arrow) :=
    strongEpi_of_strongEpi b (R.basic.arrow ≫ φ.hom.f.arrow)
  infer_instance

/-- A rounded presentation of a discrete dcpo with an overt basis makes the dcpo overt: the
image of an overt object along a regular epimorphism is overt (Lemma 6.1). -/
theorem overt_of_presentation (R : AbstractBasis ρ) (φ : R.completion ≅ dcpo ρ A)
    (hB : Overt ρ σ R.B.carrier) : Overt ρ σ A :=
  have := isRegularEpi_basic R φ
  Overt.of_cover (R.basic.arrow ≫ φ.hom.f.arrow) hB

/-- **Example 19.5.** If `A` is not overt, no effective basis of the
discrete dcpo on `A` exists. -/
theorem not_presented (hA : ¬ Overt ρ σ A) (R : AbstractBasis ρ)
    (hR : R.IsEffective σ) : IsEmpty (R.completion ≅ dcpo ρ A) :=
  ⟨fun φ => hA (overt_of_presentation R φ hR.overt)⟩

/-- **After Proposition 20.2.** If `A` is not overt, the discrete dcpo on `A`, observed by `Σ^A`,
is an algebraic effective dcpo that is not isomorphic to the completion of any effective
algebraic presentation `r = y_B`. -/
theorem not_iso_algebraic (hD : IsDominance ρ σ) (hA : ¬ Overt ρ σ A) (B : OmegaCat ρ)
    (hB : (AbstractBasis.algebraic ρ B).IsEffective σ) :
    IsEmpty (EffectiveDcpo.ofObservedDcpo.obj (observed σ A hD) ≅
      (AbstractBasis.algebraic ρ B).effective hD) :=
  ⟨fun φ => (not_presented hA _ hB).false (EffectiveDcpo.toDcpo.mapIso φ).symm⟩

end Presentations

/-! ## Example 15.4: `2` with two observation structures -/

section Two

variable (ρ)

/-- The predicate `b ↦ [b = 1]` on the discrete `2`. -/
def oneUpper : 𝟙_ C ⟶ (Upper.obj (discrete ρ (Two.obj ρ).carrier)).carrier :=
  Upper.encode _ (pull (fst _ _) (pull (Truth.decidable ρ).arrow (Truth.value ρ))) (by
    intro T j p q h hp
    rw [(discrete_relates ..).mp h] at hp
    exact hp)

variable {ρ}

theorem mem_oneUpper (x : T ⟶ (Two.obj ρ).carrier) (e : T ⟶ 𝟙_ C) :
    Upper.Mem (discrete ρ (Two.obj ρ).carrier) x (e ≫ oneUpper ρ) ↔
      Truth.Holds ρ (x ≫ (Truth.decidable ρ).arrow) := by
  rw [oneUpper, Upper.mem_encode]
  simp only [Family.Holds, holds_pull, lift_fst]

/-- `b ↦ [b = 1]` is `Σ`-valued when `⊥ ∈ Σ`: it is decidable. -/
theorem oneUpper_mem_uppers (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    (SemidecidableUpper.uppers σ (discrete ρ (Two.obj ρ).carrier)).Factors (oneUpper ρ) := by
  apply (SemidecidableUpper.factors_uppers_iff _).mpr
  intro T e x
  have h : Points.value _ x (e ≫ oneUpper ρ) = ρ.homEquiv (x ≫ (Truth.decidable ρ).arrow) :=
    eq_of_holds fun _ k => by
      rw [Points.factors_value, ← Category.assoc, mem_oneUpper, ← Truth.pull_value,
        holds_pull, Category.assoc]
  rw [h, admissible_homEquiv_iff']
  exact holds_precomp (Two.sigma_factors_decidable hD hbot) x

/-- `b ↦ [b = 1]` is not constant, as evaluation at `0` and `1` shows. -/
theorem oneUpper_not_const (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ (Upper.constLocus σ (discrete ρ (Two.obj ρ).carrier)).Factors (oneUpper ρ) := by
  intro h
  have hc := ((Upper.factors_constLocus_iff (P := discrete ρ (Two.obj ρ).carrier) (Two.zero ρ)
    _).mp h).2 (𝟙 _) (Two.one ρ)
  rw [mem_oneUpper, mem_oneUpper] at hc
  apply hnd
  refine (Two.holds_zero (toUnit (𝟙_ C))).mp ?_
  simpa only [Category.assoc] using
    hc.mp (by simpa only [Category.id_comp] using Two.holds_one (ρ := ρ) (𝟙 _))

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- Precomposition with an arrow equal to an identity does not change factoring. -/
private theorem factors_comp_of_eq_id {X Y : C} {S : Subobject Y} {V : X ⟶ Y} {f : Y ⟶ Y}
    (hf : f = 𝟙 Y) : S.Factors (V ≫ f) ↔ S.Factors V := by
  rw [hf, Category.comp_id]

variable (σ)

/-- **Example 15.4**: `2` with its `Σ`-constant observations. -/
abbrev twoConstant (hD : IsDominance ρ σ) : ObservedDcpo ρ σ :=
  ObservedDcpo.sigmaConstant σ hD (dcpo ρ (Two.obj ρ).carrier) (Two.zero ρ)

variable {σ}

/-- The identity `(2, Σ^2) → (2, const)` is effective: constants are semidecidable predicates. -/
def twoToConstant (hD : IsDominance ρ σ) : two σ hD ⟶ twoConstant σ hD :=
  ⟨𝟙 (dcpo ρ (Two.obj ρ).carrier), fun _ V hV => by
    have hV' : (SemidecidableUpper.uppers σ (discrete ρ (Two.obj ρ).carrier)).Factors V :=
      Subobject.factors_of_le V
        (Upper.constLocus_le_uppers (P := discrete ρ (Two.obj ρ).carrier) (Two.zero ρ)) hV
    exact (factors_comp_of_eq_id (Upper.comap_id (discrete ρ (Two.obj ρ).carrier))).mpr hV'⟩

/-- **Example 15.4**: the identity from the constant-observation domain to the full
semidecidable-observation domain is not effective: its inverse image of `b ↦ [b = 1]` is not
constant. -/
theorem not_exists_constantToTwo (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ ∃ F : twoConstant σ hD ⟶ two σ hD, F.map = 𝟙 (dcpo ρ (Two.obj ρ).carrier) := by
  rintro ⟨F, hF⟩
  have h := F.preserves (oneUpper ρ) (oneUpper_mem_uppers hD hbot)
  refine oneUpper_not_const hnd ((factors_comp_of_eq_id ?_).mp h)
  rw [hF]
  exact Upper.comap_id (discrete ρ (Two.obj ρ).carrier)

/-- **Example 15.4**: every point of either structure is effective. -/
theorem two_points (hD : IsDominance ρ σ) :
    (ObservedPreorder.underlying (two σ hD)).points = ⊤ ∧
      (ObservedPreorder.underlying (twoConstant σ hD)).points = ⊤ :=
  ⟨observed_points hD _, ObservedDcpo.sigmaConstant_points hD _ _⟩

/-- **Example 15.4**: both effective-point algebras are the same discrete algebra `2`: the point
comparison `K` inverts the identity `(2, Σ^2) → (2, const)`. -/
theorem isIso_pointComparison_twoToConstant (hD : IsDominance ρ σ) :
    IsIso ((pointComparison hD).map (EffectiveDcpo.ofObservedDcpo.map (twoToConstant hD))) := by
  have : IsIso ((Monad.forget _).map ((pointComparison hD).map
      (EffectiveDcpo.ofObservedDcpo.map (twoToConstant hD)))) :=
    isIso_ptFunctor_map (EffectiveDcpo.ofObservedDcpo.map (twoToConstant hD)).f
      (𝟙 _) (Category.id_comp (𝟙 _)) (Category.id_comp (𝟙 _)) (observed_points hD _)
  exact isIso_of_reflects_iso _ (Monad.forget _)

/-! ## Remark 31.4: `R_D` misses `b ↦ [b = 1]` -/

/-- `b ↦ [b = 1]` on the effective points of `(2, const)`, a `Σ`-valued predicate. -/
def onePredicate (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    ((ObservedPreorder.underlying (twoConstant σ hD)).points : C) ⟶ (σ : C) :=
  σ.factorThru ((ObservedPreorder.underlying (twoConstant σ hD)).points.arrow ≫
    (Truth.decidable ρ).arrow) (holds_precomp (Two.sigma_factors_decidable hD hbot) _)

/-- If `R_X(u)` is `χ` in context `T`, then `x ∈ u ⇔ χ(x)` for every effective point. -/
theorem mem_iff_of_restrictObs_eq' {X : ObservedPreorder ρ σ} {u : T ⟶ (X.obs : C)}
    {χ : (X.points : C) ⟶ (σ : C)}
    (hu : u ≫ ObservedPreorder.restrictObs X = toUnit T ≫ MonoidalClosed.curry (fst _ _ ≫ χ))
    (x : T ⟶ (X.points : C)) :
    Upper.Mem X.carrier (x ≫ X.points.arrow) (u ≫ X.obs.arrow) ↔
      Truth.Holds ρ (x ≫ χ ≫ σ.arrow) := by
  have e := ObservedPreorder.restrictObs_ev X u x
  rw [hu, Code.curry_ev, lift_fst_assoc] at e
  rw [← Points.holds_observe, ← Category.assoc x χ, e, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
private theorem exists_top_eq_image {X Y : C} (f : X ⟶ Y) :
    (Subobject.«exists» f).obj ⊤ = imageSubobject f := by
  rw [Subobject.top_eq_id, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]

private theorem degenerate_of_locally {T : C} (h : Locally T (fun S _ => Truth.Degenerate ρ S)) :
    Truth.Degenerate ρ T := by
  obtain ⟨S, d, hd, hS⟩ := h
  have := hd
  have k : (Truth.falsum ρ T).Factors (d ≫ 𝟙 T) := (Truth.holds_falsum ρ _).mpr hS
  exact (Truth.holds_falsum ρ (𝟙 T)).mp (holds_of_cover d k)

/-- **Remark 31.4.** For `2` with its `Σ`-constant observations, `R_D : O_D → Σ^{Pt D}` misses
`b ↦ [b = 1]`: its name does not factor through the image of `R_D`, even locally. -/
theorem not_factors_image_restrictObs (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ (imageSubobject (ObservedPreorder.restrictObs
        (ObservedPreorder.underlying (twoConstant σ hD)))).Factors
      (MonoidalClosed.curry (fst _ (𝟙_ C) ≫ onePredicate hD hbot)) := by
  intro h
  have htop := ObservedDcpo.sigmaConstant_points hD (dcpo ρ (Two.obj ρ).carrier) (Two.zero ρ)
  have hpt : ∀ (b : 𝟙_ C ⟶ (Two.obj ρ).carrier),
      (ObservedPreorder.underlying (twoConstant σ hD)).points.Factors b := fun b => by
    rw [htop]
    exact Subobject.top_factors _
  have pt_arrow : ∀ (S : C) (b : 𝟙_ C ⟶ (Two.obj ρ).carrier),
      (toUnit S ≫ (ObservedPreorder.underlying (twoConstant σ hD)).points.factorThru _ (hpt b)) ≫
        (ObservedPreorder.underlying (twoConstant σ hD)).points.arrow = toUnit S ≫ b :=
    fun S b => by rw [Category.assoc, Subobject.factorThru_arrow]
  have pred : ∀ {S : C} (y : S ⟶ ((ObservedPreorder.underlying (twoConstant σ hD)).points : C)),
      y ≫ onePredicate hD hbot ≫ σ.arrow =
        (y ≫ (ObservedPreorder.underlying (twoConstant σ hD)).points.arrow) ≫
          (Truth.decidable ρ).arrow := fun y => by
    rw [onePredicate, Subobject.factorThru_arrow, Category.assoc]
  rw [← exists_top_eq_image, holds_exists] at h
  apply hnd
  apply degenerate_of_locally
  refine h.map fun S e ⟨u, hu, _⟩ => ?_
  have hu' : u ≫ ObservedPreorder.restrictObs (ObservedPreorder.underlying (twoConstant σ hD)) =
      toUnit S ≫ MonoidalClosed.curry (fst _ _ ≫ onePredicate hD hbot) := by
    rw [hu, toUnit_unique e (toUnit S)]
  have h1 := mem_iff_of_restrictObs_eq' hu' (toUnit S ≫
    (ObservedPreorder.underlying (twoConstant σ hD)).points.factorThru _ (hpt (Two.one ρ)))
  have h0 := mem_iff_of_restrictObs_eq' hu' (toUnit S ≫
    (ObservedPreorder.underlying (twoConstant σ hD)).points.factorThru _ (hpt (Two.zero ρ)))
  rw [pred, pt_arrow] at h1 h0
  have hc : (Upper.constLocus σ (discrete ρ (Two.obj ρ).carrier)).Factors
      (u ≫ (ObservedPreorder.underlying (twoConstant σ hD)).obs.arrow) :=
    Subobject.factors_comp_arrow u
  have k := ((Upper.factors_constLocus_iff (P := discrete ρ (Two.obj ρ).carrier) (Two.zero ρ)
    _).mp hc).2 (𝟙 S) (toUnit S ≫ Two.one ρ)
  rw [Category.id_comp] at k
  have hz := h0.mp (k.mp (h1.mpr (by
    simpa only [Category.assoc] using Two.holds_one (ρ := ρ) (toUnit S))))
  rw [Category.assoc] at hz
  exact (Two.holds_zero _).mp hz

/-- **Remark 31.4**, global form: no observation restricts to `b ↦ [b = 1]`. -/
theorem not_exists_restrictObs_eq (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ ∃ u : 𝟙_ C ⟶ ((ObservedPreorder.underlying (twoConstant σ hD)).obs : C),
      u ≫ ObservedPreorder.restrictObs (ObservedPreorder.underlying (twoConstant σ hD)) =
        MonoidalClosed.curry (fst _ _ ≫ onePredicate hD hbot) := by
  rintro ⟨u, hu⟩
  apply not_factors_image_restrictObs hD hbot hnd
  rw [← hu]
  exact imageSubobject_factors_comp_self _ u

end Two

end DiscreteDcpo

end EffectiveDomainTheory
