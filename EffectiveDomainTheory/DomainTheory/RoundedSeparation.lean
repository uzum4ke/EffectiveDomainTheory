import EffectiveDomainTheory.DomainTheory.RoundedComparison

/-!
# Separation and determination by basic points (§20.2: Proposition 20.5), and the remark
after Proposition 18.3

*Proposition 20.5.* For `I, J ∈ D_r`, `I ⊆ J ⇔ ∀U ∈ O_r [U(I) ⇒ U(J)]`, internally and
uniformly in `I, J` (`relates_iff_obs`). The effective-point functor is faithful on
completions of effective bases (`effectivePoints_map_injective`). Every effective map there is
determined by its values on the basic family (`eq_of_basic`) and by its inverse-image map on
observations (`eq_of_obsComap`).

*Remark after Proposition 18.3.* For domains with an effective basis, three properties of a monotone
`f : PtΣ D_r → PtΣ D_s` characterize the same extensions (`extension_tfae`):
- `f` extends to an effective Scott map;
- `f` preserves `Σ`-admissible ideal suprema, i.e. it is a `JΣ`-algebra map;
- `f` satisfies the semantic observation-transpose criterion: some `g : O_s → O_r` has
  `Obs_s(f x, V) = Obs_r(x, g V)`, which is the square (31.2) read at generalized elements.

The extension is unique, and so is the transpose, which equals `F*` (`transpose_unique`).
The construction from a transpose follows the sufficiency proof of Theorem 31.3. Write
`β : B → PtΣ(D_r)` for the basic points. The matrix `m(b, c) = δ_c(f(β b))` has target-
rounded rows. It is source-rounded because it is the trace of the observation `g(δ_c)`.
Theorem 20.1 then gives `F_m`, and `F_m = f` on effective points because
`F_m(I)(c) = g(δ_c)(I) = δ_c(f(I))`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace AbstractBasis

variable {R S : AbstractBasis ρ}

/-! ## Proposition 20.5 -/

/-- **Proposition 20.5**, order recovery: `I ⊆ J ⇔ ∀U ∈ O_r [U(I) ⇒ U(J)]`, internally and
uniformly in `I, J`. The quantifier over observations remains `Ω`-valued. -/
theorem relates_iff_obs (hR : R.IsEffective σ) (I J : Γ ⟶ R.rounded.carrier) :
    R.rounded.relates I J ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (U : T ⟶ (Upper.obj R.rounded).carrier),
      (R.obs σ).Factors U → Upper.Mem R.rounded (e ≫ I) U → Upper.Mem R.rounded (e ≫ J) U := by
  constructor
  · intro h T e U _ hU
    exact Upper.upper R.rounded (R.rounded.reindex e h) hU
  · intro h
    apply (R.rounded_relates I J).mpr
    intro T e b hb
    have hc := h e (b ≫ R.coordinate) (R.coordinate_mem_obs_at hR b)
    rw [mem_coordinate, mem_coordinate] at hc
    exact hc hb

/-- **Proposition 20.5**: an effective map between completions of effective bases is determined by
its values on the basic family. -/
theorem eq_of_basic {hD : IsDominance ρ σ} {f g : R.effective hD ⟶ S.effective hD}
    (h : R.basic ≫ f.f.map = R.basic ≫ g.f.map) : f = g := by
  have hm : R.mapKleisli S (scottMap f).f = R.mapKleisli S (scottMap g).f := by
    change R.basic ≫ f.f.map ≫ S.incl = R.basic ≫ g.f.map ≫ S.incl
    rw [← Category.assoc, h, Category.assoc]
  exact effective_hom_ext (congrArg Monad.Algebra.Hom.f (mapKleisli_injective hm))

/-- **Proposition 20.5**: the effective-point functor is faithful on completions of effective bases.
-/
theorem effectivePoints_map_injective (hD : IsDominance ρ σ) (hR : R.IsEffective σ)
    {f g : R.effective hD ⟶ S.effective hD}
    (h : (effectivePoints ρ σ).map f = (effectivePoints ρ σ).map g) : f = g := by
  apply eq_of_basic
  apply OmegaFunctor.ext
  have hf : ObservedPreorder.pointsFunctor.map f.f ≫ (Points.points σ S.rounded (S.obs σ)).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ (scottMap f).f.arrow :=
    ObservedPreorder.pointsFunctor_map_arrow f.f
  have hg : ObservedPreorder.pointsFunctor.map g.f ≫ (Points.points σ S.rounded (S.obs σ)).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ (scottMap g).f.arrow :=
    ObservedPreorder.pointsFunctor_map_arrow g.f
  have ha : ObservedPreorder.pointsFunctor.map f.f = ObservedPreorder.pointsFunctor.map g.f :=
    congrArg OmegaFunctor.arrow h
  have hb : (Points.points σ R.rounded (R.obs σ)).arrow ≫ (scottMap f).f.arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ (scottMap g).f.arrow := by
    rw [← hf, ← hg, ha]
  have hc := congrArg ((Points.points σ R.rounded (R.obs σ)).factorThru R.basic.arrow
    (basic_mem_points hD hR) ≫ ·) hb
  simp only [← Category.assoc, Subobject.factorThru_arrow] at hc
  exact hc

/-- Proposition 20.5, faithfulness of `PtΣ` into `JΣ`-algebras. -/
theorem pointComparison_map_injective (hD : IsDominance ρ σ) (hR : R.IsEffective σ)
    {f g : R.effective hD ⟶ S.effective hD}
    (h : (pointComparison hD).map f = (pointComparison hD).map g) : f = g :=
  effectivePoints_map_injective hD hR (congrArg Monad.Algebra.Hom.f h)

/-- **Proposition 20.5**: an effective map between completions of effective bases is determined by
its inverse-image map on observations. -/
theorem eq_of_obsComap {hD : IsDominance ρ σ} (hS : S.IsEffective σ)
    {f g : R.effective hD ⟶ S.effective hD}
    (h : ObservedPreorder.obsComap f.f = ObservedPreorder.obsComap g.f) : f = g := by
  apply effective_hom_ext
  apply OmegaFunctor.ext
  have hfa : ObservedPreorder.obsComap f.f ≫ (R.obs σ).arrow =
      (S.obs σ).arrow ≫ Upper.comap (scottMap f).f :=
    ObservedPreorder.obsComap_arrow f.f
  have hga : ObservedPreorder.obsComap g.f ≫ (R.obs σ).arrow =
      (S.obs σ).arrow ≫ Upper.comap (scottMap g).f :=
    ObservedPreorder.obsComap_arrow g.f
  have hc : (S.obs σ).arrow ≫ Upper.comap (scottMap f).f =
      (S.obs σ).arrow ≫ Upper.comap (scottMap g).f := by
    rw [← hfa, ← hga, h]
  have hd : S.coordinate ≫ Upper.comap (scottMap f).f =
      S.coordinate ≫ Upper.comap (scottMap g).f := by
    have e := (S.obs σ).factorThru_arrow S.coordinate (S.coordinate_mem_obs hS)
    rw [← e, Category.assoc, Category.assoc, hc]
  change (scottMap f).f.arrow = (scottMap g).f.arrow
  apply S.rounded_ext
  intro T e c
  have h₁ : Upper.Mem R.rounded e ((c ≫ S.coordinate) ≫ Upper.comap (scottMap f).f) ↔
      S.Mem c (e ≫ (scottMap f).f.arrow) := by
    rw [Upper.mem_comap, mem_coordinate]
  have h₂ : Upper.Mem R.rounded e ((c ≫ S.coordinate) ≫ Upper.comap (scottMap g).f) ↔
      S.Mem c (e ≫ (scottMap g).f.arrow) := by
    rw [Upper.mem_comap, mem_coordinate]
  rw [← h₁, ← h₂, Category.assoc, Category.assoc, hd]

/-! ## The observation-transpose criterion -/

variable (σ) in
/-- The semantic observation-transpose criterion for `f : PtΣ D_r → PtΣ D_s`: a map
`g : O_s → O_r` with `Obs_s(f x, V) = Obs_r(x, g V)`. This is the square (31.2),
`Σ^f ∘ R_s = R_r ∘ g`, read at generalized elements. -/
def IsObsTranspose (f : (Points.points σ R.rounded (R.obs σ) : C) ⟶
      (Points.points σ S.rounded (S.obs σ) : C))
    (g : (S.obs σ : C) ⟶ (R.obs σ : C)) : Prop :=
  ∀ ⦃Γ : C⦄ (V : Γ ⟶ (S.obs σ : C)) (x : Γ ⟶ (Points.points σ R.rounded (R.obs σ) : C)),
    lift V (x ≫ f) ≫ Points.observe σ S.rounded (S.obs σ) =
      lift (V ≫ g) x ≫ Points.observe σ R.rounded (R.obs σ)

/-- The inverse image `F* : O_s → O_r` of an observation-preserving map. -/
def obsTranspose {F : R.completion ⟶ S.completion} (hF : R.IsEffectiveMap S σ F) :
    (S.obs σ : C) ⟶ (R.obs σ : C) :=
  (R.obs σ).factorThru ((S.obs σ).arrow ≫ Upper.comap F.f) (hF _ (Subobject.factors_self _))

@[reassoc] theorem obsTranspose_arrow {F : R.completion ⟶ S.completion}
    (hF : R.IsEffectiveMap S σ F) :
    obsTranspose hF ≫ (R.obs σ).arrow = (S.obs σ).arrow ≫ Upper.comap F.f :=
  Subobject.factorThru_arrow _ _ _

/-- (31.1): an effective map satisfies the transpose square with `g = F*`. -/
theorem isObsTranspose_of_effective {F : R.completion ⟶ S.completion}
    (hF : R.IsEffectiveMap S σ F) {f : (Points.points σ R.rounded (R.obs σ) : C) ⟶
      (Points.points σ S.rounded (S.obs σ) : C)}
    (hf : f ≫ (Points.points σ S.rounded (S.obs σ)).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ F.f.arrow) :
    IsObsTranspose σ f (obsTranspose hF) := by
  intro Γ V x
  apply (cancel_mono σ.arrow).mp
  simp only [Category.assoc]
  rw [Points.observe_value, Points.observe_value, Category.assoc, hf, ← Category.assoc x,
    Points.value_comap, Category.assoc V, ← obsTranspose_arrow hF, ← Category.assoc V]

section Transpose

variable {hD : IsDominance ρ σ}
  {f : ObservedPreorder.ptCat (R.effective hD).A ⟶ ObservedPreorder.ptCat (S.effective hD).A}
  {g : (S.obs σ : C) ⟶ (R.obs σ : C)}

/-- The transpose square, as membership. -/
theorem IsObsTranspose.mem {f : (Points.points σ R.rounded (R.obs σ) : C) ⟶
      (Points.points σ S.rounded (S.obs σ) : C)}
    (hg : IsObsTranspose σ f g) (V : Γ ⟶ (S.obs σ : C))
    (x : Γ ⟶ (Points.points σ R.rounded (R.obs σ) : C)) :
    Upper.Mem R.rounded (x ≫ (Points.points σ R.rounded (R.obs σ)).arrow)
        ((V ≫ g) ≫ (R.obs σ).arrow) ↔
      Upper.Mem S.rounded ((x ≫ f) ≫ (Points.points σ S.rounded (S.obs σ)).arrow)
        (V ≫ (S.obs σ).arrow) := by
  have h := congrArg (· ≫ σ.arrow) (hg V x)
  simp only [Category.assoc] at h
  rw [Points.observe_value, Points.observe_value] at h
  have hv := ρ.homEquiv.symm.injective h
  have e₁ := Points.factors_value (P := R.rounded) (x ≫ (Points.points σ R.rounded (R.obs σ)).arrow)
    ((V ≫ g) ≫ (R.obs σ).arrow) (𝟙 Γ)
  have e₂ := Points.factors_value (P := S.rounded)
    ((x ≫ f) ≫ (Points.points σ S.rounded (S.obs σ)).arrow) (V ≫ (S.obs σ).arrow) (𝟙 Γ)
  simp only [Category.id_comp] at e₁ e₂
  rw [← e₁, ← e₂, hv]

/-- An observation of `D_r` is determined by its trace on the basic points. -/
theorem eq_of_trace {U U' : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : R.scottLocus.Factors U)
    (hU' : R.scottLocus.Factors U') (h : U ≫ R.traceMap.arrow = U' ≫ R.traceMap.arrow) :
    U = U' := by
  rw [← R.traceMap_extensionMap hU, ← R.traceMap_extensionMap hU', ← Category.assoc,
    ← Category.assoc, h]

theorem scottLocus_of_obs {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : (R.obs σ).Factors U) :
    R.scottLocus.Factors U :=
  (Upper.factors_scottLocus (D := R.completion) U).mpr ((R.factors_obs_iff U).mp hU).1

/-- The basic point `β(b) = r(b)` of `PtΣ(D_r)`. -/
abbrev basicPt (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.B.carrier ⟶ (Points.points σ R.rounded (R.obs σ) : C) :=
  (Points.points σ R.rounded (R.obs σ)).factorThru R.basic.arrow (basic_mem_points hD hR)

theorem basicPt_arrow (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    basicPt hD hR ≫ (Points.points σ R.rounded (R.obs σ)).arrow = R.basic.arrow :=
  Subobject.factorThru_arrow _ _ _

variable (f) in
/-- `b ↦ f(β b)`, as rounded ideals of `C`. -/
abbrev transposeBasic (hR : R.IsEffective σ) : R.B.carrier ⟶ S.rounded.carrier :=
  basicPt hD hR ≫ f.arrow ≫ (Points.points σ S.rounded (S.obs σ)).arrow

/-- The generic coordinate observation `δ_c ∈ O_s`, over `c : C`. -/
abbrev coordinateObs (hS : S.IsEffective σ) : S.B.carrier ⟶ (S.obs σ : C) :=
  (S.obs σ).factorThru S.coordinate (S.coordinate_mem_obs hS)

theorem coordinateObs_arrow (hS : S.IsEffective σ) :
    coordinateObs hS ≫ (S.obs σ).arrow = S.coordinate :=
  Subobject.factorThru_arrow _ _ _

/-- `m(b, c) = δ_c(f(β b)) = g(δ_c)(r b)`: the matrix is the trace of `g(δ_c)`. -/
theorem mem_transposeBasic (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) {T : C} (b : T ⟶ R.B.carrier) (c : T ⟶ S.B.carrier) :
    S.Mem c (b ≫ transposeBasic f hR) ↔
      Upper.Mem R.B b (c ≫ (coordinateObs hS ≫ g ≫ (R.obs σ).arrow) ≫ R.traceMap.arrow) := by
  rw [← Category.assoc c, R.mem_traceMap]
  have hx : b ≫ R.basic.arrow =
      (b ≫ basicPt hD hR) ≫ (Points.points σ R.rounded (R.obs σ)).arrow := by
    rw [Category.assoc, basicPt_arrow]
  have hV : c ≫ coordinateObs hS ≫ g ≫ (R.obs σ).arrow =
      ((c ≫ coordinateObs hS) ≫ g) ≫ (R.obs σ).arrow := by
    simp only [Category.assoc]
  rw [hx, hV, hg.mem, Category.assoc c, coordinateObs_arrow, mem_coordinate]
  simp only [Category.assoc]

theorem transposeObs_scott (hS : S.IsEffective σ) :
    R.scottLocus.Factors (coordinateObs hS ≫ g ≫ (R.obs σ).arrow) := by
  rw [← Category.assoc]
  exact scottLocus_of_obs (Subobject.factors_comp_arrow _)

variable (f) in
/-- The Kleisli arrow `m = β ; f ; j_s : B → Idl(C)`, `m(b, c) = δ_c(f(β b))`. -/
def transposeKleisli (hR : R.IsEffective σ) : R.B ⟶ Ideal.obj S.B :=
  basicPoint hD hR ≫ f ≫ ObservedPreorder.ptIncl (S.effective hD).A ≫ S.incl

theorem transposeKleisli_arrow (hR : R.IsEffective σ) :
    (transposeKleisli f hR).arrow = transposeBasic f hR ≫ S.locus.arrow := by
  change basicPt hD hR ≫ f.arrow ≫ (Points.points σ S.rounded (S.obs σ)).arrow ≫ S.locus.arrow = _
  simp only [Category.assoc]

theorem mem_transposeKleisli (hR : R.IsEffective σ) {T : C} (b : T ⟶ R.B.carrier)
    (c : T ⟶ S.B.carrier) :
    Ideal.Mem S.B c (b ≫ (transposeKleisli f hR).arrow) ↔ S.Mem c (b ≫ transposeBasic f hR) := by
  rw [transposeKleisli_arrow]
  simp only [Mem, Category.assoc]

/-- The matrix of a transposable `f` satisfies (20.1): its rows are rounded ideals of `C`,
and it is source-rounded because it is the trace of an observation of `D_r`. -/
theorem transposeKleisli_rounded (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) : R.IsApproximable S (transposeKleisli f hR) := by
  rw [isApproximable_iff]
  constructor
  · have h : S.incl ≫ Ideal.extend S.r = S.incl := S.incl_ext
    simp only [transposeKleisli, Category.assoc, h]
  · apply Ideal.kleisliMatrix_injective
    apply Distributor.ext_holds
    intro T c b
    rw [Ideal.kleisliMatrix_holds, Ideal.kleisliMatrix_holds, OmegaFunctor.arrow_comp,
      ← Category.assoc, Ideal.mem_extend]
    set W := c ≫ (coordinateObs hS ≫ g ≫ (R.obs σ).arrow) ≫ R.traceMap.arrow with hW_def
    have hW : R.roundedLocus.Factors W := by
      rw [hW_def, ← Category.assoc]
      exact R.roundedLocus_traceMap (holds_precomp (transposeObs_scott hS) c)
    have key : ∀ {T' : C} (e : T' ⟶ T) (a : T' ⟶ R.B.carrier),
        Ideal.Mem S.B (e ≫ c) (a ≫ (transposeKleisli f hR).arrow) ↔
          Family.Holds (R.familyOf W) a e := by
      intro T' e a
      rw [mem_transposeKleisli, mem_transposeBasic hR hS hg, Family.holds_changeParam, hW_def]
      simp only [Category.assoc]
    have k₁ := key (𝟙 T) b
    rw [Category.id_comp] at k₁
    rw [k₁, (R.isRounded_iff _).mp ((R.factors_roundedLocus_iff W).mp hW) b (𝟙 T)]
    constructor
    · intro h
      exact h.map fun T' e ⟨a, ha, hm⟩ => ⟨a, by rw [Category.comp_id]; exact (key e a).mp hm,
        by simpa only [Approx, Category.assoc] using ha⟩
    · intro h
      exact h.map fun T' e ⟨a, hm, ha⟩ => ⟨a, by simpa only [Approx, Category.assoc] using ha,
        (key e a).mpr (by rwa [Category.comp_id] at hm)⟩

/-- The matrix of `f` is `Σ`-classified, since `f(β b)` is an effective point of `D_s`. -/
theorem transposeKleisli_classified (hR : R.IsEffective σ) (hS : S.IsEffective σ) :
    Admissible ρ σ (Ideal.kleisliMatrix (transposeKleisli f hR)).relation := by
  have e : (Ideal.kleisliMatrix (transposeKleisli f hR)).relation =
      S.memberFamily (transposeBasic f hR) := by
    change Family.changeParam _ _ = Family.changeParam _ _
    rw [transposeKleisli_arrow]
  rw [e, ← factors_sigmaRounded_iff, ← points_eq hD hS, transposeBasic, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

variable (f) in
/-- The extension `F_m` of a transposable `f`. -/
def transposeExtension (hR : R.IsEffective σ) : R.completion ⟶ S.completion :=
  R.mapOf S (transposeKleisli f hR)

theorem basic_transposeExtension (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) :
    R.basic.arrow ≫ (transposeExtension f hR).f.arrow = transposeBasic f hR := by
  have h := congrArg OmegaFunctor.arrow (mapKleisli_mapOf (transposeKleisli_rounded hR hS hg))
  apply (cancel_mono S.locus.arrow).mp
  rw [transposeKleisli_arrow] at h
  change R.basic.arrow ≫ (transposeExtension f hR).f.arrow ≫ S.locus.arrow = _ at h
  rw [Category.assoc, h]

/-- `g = F*` on observations: both have the trace `(b, c) ↦ m(b, c)`. -/
theorem transpose_eq_comap (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) (V : Γ ⟶ (S.obs σ : C)) :
    (V ≫ g) ≫ (R.obs σ).arrow =
      (V ≫ (S.obs σ).arrow) ≫ Upper.comap (transposeExtension f hR).f := by
  have hscott : R.scottLocus.Factors ((V ≫ (S.obs σ).arrow) ≫
      Upper.comap (transposeExtension f hR).f) :=
    (Upper.factors_scottLocus (D := R.completion) _).mpr
      (Upper.IsScott.invImage (D := R.completion) (E := S.completion) _
        ((S.factors_obs_iff _).mp (Subobject.factors_comp_arrow V)).1)
  apply eq_of_trace (scottLocus_of_obs (Subobject.factors_comp_arrow _)) hscott
  apply Upper.ext
  intro T e b
  have hx : b ≫ R.basic.arrow =
      (b ≫ basicPt hD hR) ≫ (Points.points σ R.rounded (R.obs σ)).arrow := by
    rw [Category.assoc, basicPt_arrow]
  have hL : Upper.Mem R.B b (e ≫ ((V ≫ g) ≫ (R.obs σ).arrow) ≫ R.traceMap.arrow) ↔
      Upper.Mem S.rounded (((b ≫ basicPt hD hR) ≫ f.arrow) ≫
        (Points.points σ S.rounded (S.obs σ)).arrow) ((e ≫ V) ≫ (S.obs σ).arrow) := by
    have e₁ : e ≫ ((V ≫ g) ≫ (R.obs σ).arrow) ≫ R.traceMap.arrow =
        (((e ≫ V) ≫ g) ≫ (R.obs σ).arrow) ≫ R.traceMap.arrow := by
      simp only [Category.assoc]
    rw [e₁, R.mem_traceMap, hx]
    exact hg.mem (e ≫ V) (b ≫ basicPt hD hR)
  have hR' : Upper.Mem R.B b (e ≫ ((V ≫ (S.obs σ).arrow) ≫
      Upper.comap (transposeExtension f hR).f) ≫ R.traceMap.arrow) ↔
      Upper.Mem S.rounded (b ≫ transposeBasic f hR) ((e ≫ V) ≫ (S.obs σ).arrow) := by
    have e₁ : e ≫ ((V ≫ (S.obs σ).arrow) ≫ Upper.comap (transposeExtension f hR).f) ≫
        R.traceMap.arrow = (((e ≫ V) ≫ (S.obs σ).arrow) ≫
          Upper.comap (transposeExtension f hR).f) ≫ R.traceMap.arrow := by
      simp only [Category.assoc]
    rw [e₁, R.mem_traceMap, Upper.mem_comap, Category.assoc b,
      basic_transposeExtension hR hS hg]
  rw [hL, hR']
  simp only [transposeBasic, Category.assoc]

/-- `PtΣ(F_m) = f` on effective points: `F_m(I)(c) = g(δ_c)(I) = δ_c(f(I))`. -/
theorem points_transposeExtension (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) :
    (Points.points σ R.rounded (R.obs σ)).arrow ≫ (transposeExtension f hR).f.arrow =
      f.arrow ≫ (Points.points σ S.rounded (S.obs σ)).arrow := by
  apply S.rounded_ext
  intro T e c
  rw [← mem_coordinate, ← mem_coordinate, ← coordinateObs_arrow hS, ← Category.assoc c]
  have h₁ := hg.mem (c ≫ coordinateObs hS) e
  rw [transpose_eq_comap hR hS hg, Upper.mem_comap] at h₁
  simpa only [Category.assoc] using h₁

/-- The extension of a transposable `f` is effective. -/
theorem transposeExtension_isEffectiveMap (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) :
    R.IsEffectiveMap S σ (transposeExtension f hR) :=
  isEffectiveMap_mapOf hD hS (transposeKleisli_rounded hR hS hg)
    (transposeKleisli_classified hR hS)

theorem effectivePoints_transposeExtension (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) :
    (effectivePoints ρ σ).map (R.effectiveHom hD (transposeExtension f hR)
      (transposeExtension_isEffectiveMap hR hS hg)) = f := by
  apply OmegaFunctor.ext
  apply (cancel_mono (Points.points σ S.rounded (S.obs σ)).arrow).mp
  have h₁ : ObservedPreorder.pointsFunctor.map (R.effectiveHom hD (transposeExtension f hR)
      (transposeExtension_isEffectiveMap hR hS hg)).f ≫
        (Points.points σ S.rounded (S.obs σ)).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ (transposeExtension f hR).f.arrow :=
    ObservedPreorder.pointsFunctor_map_arrow _
  exact h₁.trans (points_transposeExtension hR hS hg)

/-- Theorem 31.3, uniqueness of the transpose: `g = F*`. -/
theorem transpose_unique (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (hg : IsObsTranspose σ f.arrow g) :
    g = ObservedPreorder.obsComap (R.effectiveHom hD (transposeExtension f hR)
      (transposeExtension_isEffectiveMap hR hS hg)).f := by
  apply (cancel_mono (R.obs σ).arrow).mp
  have h₁ : ObservedPreorder.obsComap (R.effectiveHom hD (transposeExtension f hR)
      (transposeExtension_isEffectiveMap hR hS hg)).f ≫ (R.obs σ).arrow =
      (S.obs σ).arrow ≫ Upper.comap (transposeExtension f hR).f :=
    ObservedPreorder.obsComap_arrow _
  rw [h₁]
  have h := transpose_eq_comap hR hS hg (𝟙 _)
  rwa [Category.id_comp, Category.id_comp] at h

end Transpose

/-- **Remark after Proposition 18.3.** For completions `D_r, D_s` of effective bases and a monotone
`f : PtΣ(D_r) → PtΣ(D_s)`, the following are equivalent:
1. `f` extends to an effective Scott map `F : D_r → D_s`, `PtΣ(F) = f`;
2. `f` preserves `Σ`-admissible ideal suprema: it is a `JΣ`-algebra morphism;
3. `f` satisfies the semantic observation-transpose criterion (31.2).
So the semantic observation-transpose criterion and preservation of `Σ`-admissible ideal
suprema characterize the same extensions. -/
theorem extension_tfae (hD : IsDominance ρ σ) (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (f : ObservedPreorder.ptCat (R.effective hD).A ⟶ ObservedPreorder.ptCat (S.effective hD).A) :
    List.TFAE [∃ F : R.effective hD ⟶ S.effective hD, (effectivePoints ρ σ).map F = f,
      ∃ a : (pointComparison hD).obj (R.effective hD) ⟶ (pointComparison hD).obj (S.effective hD),
        a.f = f,
      ∃ g : (S.obs σ : C) ⟶ (R.obs σ : C), IsObsTranspose σ f.arrow g] := by
  tfae_have 1 → 2 := fun ⟨F, hF⟩ =>
    ⟨(pointComparison hD).map F, (pointComparison_map_f hD F).trans hF⟩
  tfae_have 2 → 1 := fun ⟨a, ha⟩ => by
    obtain ⟨F, hF⟩ := (pointComparison_map_bijective hD hR hS).2 a
    have hF' : (pointComparison hD).map F = a := hF
    refine ⟨F, ?_⟩
    rw [← pointComparison_map_f hD, hF']
    exact ha
  tfae_have 1 → 3 := fun ⟨F, hF⟩ => by
    refine ⟨obsTranspose (scottMap_isEffectiveMap F), isObsTranspose_of_effective _ ?_⟩
    have h : ObservedPreorder.pointsFunctor.map F.f ≫ (Points.points σ S.rounded (S.obs σ)).arrow =
        (Points.points σ R.rounded (R.obs σ)).arrow ≫ (scottMap F).f.arrow :=
      ObservedPreorder.pointsFunctor_map_arrow F.f
    subst hF
    exact h
  tfae_have 3 → 1 := fun ⟨g, hg⟩ =>
    ⟨_, effectivePoints_transposeExtension (g := g) hR hS hg⟩
  tfae_finish

/-- Theorem 18.2 / Proposition 20.5: the extension of a map of effective points is unique. -/
theorem extension_unique (hD : IsDominance ρ σ) (hR : R.IsEffective σ)
    {F G : R.effective hD ⟶ S.effective hD}
    (h : (effectivePoints ρ σ).map F = (effectivePoints ρ σ).map G) : F = G :=
  effectivePoints_map_injective hD hR h

end AbstractBasis

end EffectiveDomainTheory
