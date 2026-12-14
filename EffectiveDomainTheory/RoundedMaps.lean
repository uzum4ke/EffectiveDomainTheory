import EffectiveDomainTheory.RoundedPoints

/-!
# Effective maps and rounded distributors (§4.10: Theorem 4.46, Remark 4.47)

Let `(B, r)` and `(C, s)` be searchable. A Scott-continuous `F : D_r → D_s` has the
ideal-valued Kleisli arrow

  `m_F(b, c) ⇔ F(r(b))(c)`,   `m_F = κ_r ; F ; j_s : B → Idl(C)`,

whose rows already lie in `D_s`.

*Theorem 4.46.* The following are equivalent: `F` is an effective dcpo morphism; `m_F` is
`Σ`-classified; `F` restricts to `PtΣ(D_r) → PtΣ(D_s)` (`effective_tfae`). Effective maps
are in bijection with `Σ`-classified `m : B → Idl(C)` satisfying `m = s ⋆ m ⋆ r` (4.16),
with inverse `F_m(I) = m♯ I` (`effectiveEquiv`). Identities correspond to `r` and
composition to `⋆`. The free extensions and the splittings fit into the square
`q_r ; F_m = m♯ ; q_s`, and roundedness is exactly compatibility of `m♯` with both
splittings (`isRoundedArrow_iff_extend`). The trace formula (4.17) is `trace_comap`.

The paragraph after the theorem identifies the searchable presentation category with
the full subcategory of `EDcpoΣ` on the generated objects. We define that category
(`SearchablePresentation`): its arrows are the rounded `Σ`-classified matrices, its
identities are the `r`, and its composition is `⋆`. We prove that `D_(-)` is fully
faithful into effective dcpos (`toEffectiveFullyFaithful`). The algebraic specialization
`r = y_B` is `algebraic`: searchability is overtness plus a `Σ`-classified order; the
completion is `Idl(B)`; the effective observations are the `Σ`-valued upper predicates.

*Remark 4.47.* `I(b) ⇒ r(b) ≪ I` always holds. For an exact presentation,
`ρ(a, b) ⇔ r(a) ≪ r(b)`, the converse also holds, and then `m_F(b, c) ⇔ s(c) ≪ F(r(b))`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Matrix

omit [MonoidalClosed C] in
/-- Convolution over an overt middle object preserves `Σ`-classification. -/
theorem admissible_convolve (hD : IsDominance ρ σ) {A B D : C} (hB : Overt ρ σ B)
    {F : Subobject (B ⊗ A)} {G : Subobject (D ⊗ B)} (hF : Admissible ρ σ F)
    (hG : Admissible ρ σ G) : Admissible ρ σ (convolve F G) :=
  hB _ _ (admissible_inf hD (admissible_pullback ρ σ _ hF) (admissible_pullback ρ σ _ hG))

end Matrix

namespace ApproximationPresentation

variable (R S T : ApproximationPresentation ρ)

/-! ## The Kleisli arrow of a map -/

/-- `m_F(b, c) ⇔ F(r(b))(c)`: the ideal-valued Kleisli arrow `B → Idl(C)` of `F : D_r → D_s`. -/
def mapKleisli (F : R.rounded ⟶ S.rounded) : R.B ⟶ Ideal.obj S.B := R.basic ≫ F ≫ S.incl

theorem mem_mapKleisli (F : R.rounded ⟶ S.rounded) (b : Γ ⟶ R.B.carrier)
    (c : Γ ⟶ S.B.carrier) :
    Ideal.Mem S.B c (b ≫ (R.mapKleisli S F).arrow) ↔ S.Mem c (b ≫ R.basic.arrow ≫ F.arrow) := by
  simp only [mapKleisli, OmegaFunctor.arrow_comp, incl_arrow, Mem, Category.assoc]

/-- The membership matrix of `m_F` is the membership family of `F ∘ κ_r`. -/
theorem kleisliMatrix_mapKleisli (F : R.rounded ⟶ S.rounded) :
    (Ideal.kleisliMatrix (R.mapKleisli S F)).relation =
      S.memberFamily (R.basic.arrow ≫ F.arrow) := by
  change Family.changeParam (Ideal.family S.B) (R.mapKleisli S F).arrow = _
  simp only [mapKleisli, OmegaFunctor.arrow_comp, incl_arrow, memberFamily, Category.assoc]

/-- The rows of `m_F` already lie in `D_s`. -/
theorem mapKleisli_factors (F : R.rounded ⟶ S.rounded) :
    S.locus.Factors (R.mapKleisli S F).arrow := by
  simp only [mapKleisli, OmegaFunctor.arrow_comp, incl_arrow]
  rw [← Category.assoc]
  exact Subobject.factors_comp_arrow _

/-- The identity has matrix `r`. -/
theorem mapKleisli_id : R.mapKleisli R (𝟙 R.rounded) = R.r := by
  rw [mapKleisli, Category.id_comp, basic_incl]

/-! ## (4.16): `m = s ⋆ m ⋆ r` -/

/-- (4.16): `m = s ⋆ m ⋆ r`, the Kleisli composite being `r ; m♯ ; s♯`. -/
def IsRoundedArrow (m : R.B ⟶ Ideal.obj S.B) : Prop :=
  R.r ≫ Ideal.extend m ≫ Ideal.extend S.r = m

variable {R S T}

/-- (4.16) splits into `s ⋆ m = m` and `m ⋆ r = m`. -/
theorem isRoundedArrow_iff (m : R.B ⟶ Ideal.obj S.B) :
    R.IsRoundedArrow S m ↔ m ≫ Ideal.extend S.r = m ∧ R.r ≫ Ideal.extend m = m := by
  constructor
  · intro h
    constructor
    · calc m ≫ Ideal.extend S.r = (R.r ≫ Ideal.extend m ≫ Ideal.extend S.r) ≫ Ideal.extend S.r :=
            by rw [h]
        _ = R.r ≫ Ideal.extend m ≫ Ideal.extend (S.r ≫ Ideal.extend S.r) := by
            simp only [Category.assoc, Ideal.extend_assoc]
        _ = m := by rw [S.idempotent]; exact h
    · calc R.r ≫ Ideal.extend m = R.r ≫ Ideal.extend (R.r ≫ Ideal.extend m ≫ Ideal.extend S.r) :=
            by rw [h]
        _ = (R.r ≫ Ideal.extend R.r) ≫ Ideal.extend m ≫ Ideal.extend S.r := by
            simp only [Category.assoc, Ideal.extend_assoc]
        _ = m := by rw [R.idempotent]; exact h
  · rintro ⟨h₁, h₂⟩
    change R.r ≫ Ideal.extend m ≫ Ideal.extend S.r = m
    rw [Ideal.extend_assoc, h₁, h₂]

/-- Theorem 4.46: roundedness is exactly compatibility of `m♯` with both splittings,
`r♯ ; m♯ ; s♯ = m♯`. -/
theorem isRoundedArrow_iff_extend (m : R.B ⟶ Ideal.obj S.B) :
    R.IsRoundedArrow S m ↔ R.ext ≫ Ideal.extend m ≫ S.ext = Ideal.extend m := by
  have e : R.ext ≫ Ideal.extend m ≫ S.ext = Ideal.extend (R.r ≫ Ideal.extend m ≫ Ideal.extend S.r) := by
    simp only [ext, Ideal.extend_assoc]
  rw [e]
  constructor
  · intro h
    change R.r ≫ Ideal.extend m ≫ Ideal.extend S.r = m at h
    rw [h]
  · intro h
    have h' := congrArg (Ideal.yoneda R.B ≫ ·) h
    simp only [Ideal.yoneda_extend] at h'
    exact h'

/-- Rounded arrows compose under `⋆`. -/
theorem IsRoundedArrow.comp {m : R.B ⟶ Ideal.obj S.B} {n : S.B ⟶ Ideal.obj T.B}
    (hm : R.IsRoundedArrow S m) (hn : S.IsRoundedArrow T n) :
    R.IsRoundedArrow T (m ≫ Ideal.extend n) := by
  rw [isRoundedArrow_iff] at hm hn ⊢
  constructor
  · rw [Category.assoc, Ideal.extend_assoc, hn.1]
  · rw [← Ideal.extend_assoc, ← Category.assoc, hm.2]

theorem isRoundedArrow_r : R.IsRoundedArrow R R.r := by
  rw [isRoundedArrow_iff]
  exact ⟨R.idempotent, R.idempotent⟩

/-! ## Scott-continuous maps and their matrices -/

/-- (4.12) for `F`: `j_r ; m_F♯ = F ; j_s`, from Scott continuity of `F` applied to the
reconstruction of a rounded ideal from its basic elements. -/
theorem incl_extend_mapKleisli (F : R.completion ⟶ S.completion) :
    R.incl ≫ Ideal.extend (R.mapKleisli S F.f) = F.f ≫ S.incl := by
  have h₁ : Ideal.completionFunctor.map R.basic ≫ Ideal.completionFunctor.map F.f ≫
      Ideal.completionFunctor.map S.incl ≫ Ideal.flatten S.B =
      Ideal.extend (R.mapKleisli S F.f) := by
    change Ideal.extend (R.basic ≫ Ideal.yoneda _) ≫ Ideal.extend (F.f ≫ Ideal.yoneda _) ≫
      Ideal.extend (S.incl ≫ Ideal.yoneda _) ≫ Ideal.extend (𝟙 _) = _
    simp only [mapKleisli, Ideal.extend_assoc, Category.assoc, Ideal.yoneda_extend,
      Category.comp_id]
  have h₂ : Ideal.completionFunctor.map S.incl ≫ Ideal.flatten S.B = S.sup ≫ S.incl :=
    S.sup_incl.symm
  have h₃ : Ideal.completionFunctor.map F.f ≫ S.sup = R.sup ≫ F.f := F.h
  rw [← h₁, h₂, reassoc_of% h₃]
  simp only [← Category.assoc]
  rw [Category.assoc R.incl, R.reconstruct, Category.id_comp]

/-- Theorem 4.46: `m_F` satisfies (4.16). -/
theorem mapKleisli_rounded (F : R.completion ⟶ S.completion) :
    R.IsRoundedArrow S (R.mapKleisli S F.f) := by
  rw [isRoundedArrow_iff]
  constructor
  · change (R.basic ≫ F.f ≫ S.incl) ≫ S.ext = _
    rw [Category.assoc, Category.assoc, S.incl_ext]
    rfl
  · rw [← basic_incl, Category.assoc, incl_extend_mapKleisli]
    rfl

/-- Composition corresponds to `⋆`: `m_(F;G) = m_F ; m_G♯`. -/
theorem mapKleisli_comp (F : R.rounded ⟶ S.rounded) (G : S.completion ⟶ T.completion) :
    R.mapKleisli T (F ≫ G.f) = R.mapKleisli S F ≫ Ideal.extend (S.mapKleisli T G.f) := by
  change R.basic ≫ (F ≫ G.f) ≫ T.incl = (R.basic ≫ F ≫ S.incl) ≫ _
  rw [Category.assoc, Category.assoc, Category.assoc, incl_extend_mapKleisli]

variable (R S) in
/-- The inverse correspondence `F_m(I) = m♯ I`: `F_m = j_r ; m♯ ; q_s`. -/
def mapOf (m : R.B ⟶ Ideal.obj S.B) : R.completion ⟶ S.completion :=
  R.inclScott ≫ Ideal.extendScott m ≫ S.projScott

theorem mapOf_f (m : R.B ⟶ Ideal.obj S.B) :
    (R.mapOf S m).f = R.incl ≫ Ideal.extend m ≫ S.proj := by
  rw [mapOf, Monad.Algebra.comp_f, Monad.Algebra.comp_f, Ideal.extendScott_f]
  rfl

/-- `F_m(I) = m♯ I`, as an ideal of `C`, for a rounded `m`. -/
theorem mapOf_incl {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    (R.mapOf S m).f ≫ S.incl = R.incl ≫ Ideal.extend m := by
  rw [mapOf_f, Category.assoc, Category.assoc, proj_incl, ext, Ideal.extend_assoc,
    ((isRoundedArrow_iff m).mp hm).1]

/-- Theorem 4.46, the square: `q_r ; F_m = m♯ ; q_s`. -/
theorem proj_mapOf {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    R.proj ≫ (R.mapOf S m).f = Ideal.extend m ≫ S.proj := by
  apply OmegaCat.inductionMap_cancel
  rw [Category.assoc, mapOf_incl hm, Category.assoc, proj_incl, ← Category.assoc, proj_incl,
    ext, ext, Ideal.extend_assoc, Ideal.extend_assoc, ((isRoundedArrow_iff m).mp hm).1,
    ((isRoundedArrow_iff m).mp hm).2]

/-- Theorem 4.46, the factorization: `m♯ = q_r ; F_m ; j_s` for a rounded `m`. -/
theorem extend_eq_proj_mapOf_incl {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    Ideal.extend m = R.proj ≫ (R.mapOf S m).f ≫ S.incl := by
  rw [mapOf_incl hm, ← Category.assoc, proj_incl, ext, Ideal.extend_assoc,
    ((isRoundedArrow_iff m).mp hm).2]

/-- Theorem 4.46: `F_m(r(b)) = (m ⋆ r)(b) = m(b)`, so `m` is the trace relation of `F_m`. -/
theorem mapKleisli_mapOf {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    R.mapKleisli S (R.mapOf S m).f = m := by
  change R.basic ≫ (R.mapOf S m).f ≫ S.incl = m
  rw [mapOf_incl hm, ← Category.assoc, basic_incl, ((isRoundedArrow_iff m).mp hm).2]

/-- Theorem 4.46: `F_(m_F) = F`, by (4.12). -/
theorem mapOf_mapKleisli (F : R.completion ⟶ S.completion) :
    R.mapOf S (R.mapKleisli S F.f) = F := by
  apply Monad.Algebra.Hom.ext
  apply OmegaCat.inductionMap_cancel
  change (R.mapOf S (R.mapKleisli S F.f)).f ≫ S.incl = F.f ≫ S.incl
  rw [mapOf_incl (mapKleisli_rounded F), incl_extend_mapKleisli]

theorem mapKleisli_injective {F G : R.completion ⟶ S.completion}
    (h : R.mapKleisli S F.f = R.mapKleisli S G.f) : F = G := by
  rw [← mapOf_mapKleisli F, h, mapOf_mapKleisli]

/-- Identities correspond to `r`. -/
theorem mapOf_r : R.mapOf R R.r = 𝟙 R.completion := by
  have h := mapOf_mapKleisli (𝟙 R.completion)
  rwa [Monad.Algebra.id_f, mapKleisli_id] at h

/-- Composition corresponds to `⋆`. -/
theorem mapOf_comp {m : R.B ⟶ Ideal.obj S.B} {n : S.B ⟶ Ideal.obj T.B}
    (hm : R.IsRoundedArrow S m) (hn : S.IsRoundedArrow T n) :
    R.mapOf T (m ≫ Ideal.extend n) = R.mapOf S m ≫ S.mapOf T n := by
  apply mapKleisli_injective
  rw [mapKleisli_mapOf (hm.comp hn), Monad.Algebra.comp_f, mapKleisli_comp,
    mapKleisli_mapOf hm, mapKleisli_mapOf hn]

/-! ## (4.17) and effectivity -/

/-- (4.17): for a Scott open `V` of `D_s`, `tr(F*V)(b) = ∃_C c [m_F(b, c) ∧ tr(V)(c)]`. The
right side is the restricted existential over the basis `C`, in context `B × Γ`. -/
theorem trace_comap (F : R.rounded ⟶ S.rounded) {V : Γ ⟶ (Upper.obj S.rounded).carrier}
    (hV : S.scottLocus.Factors V) :
    R.familyOf (V ≫ Upper.comap F ≫ R.traceMap.arrow) =
      existsOn S.B.carrier (S.memberFamily (fst _ _ ≫ R.basic.arrow ≫ F.arrow) ⊓
        S.familyOf (snd _ _ ≫ V ≫ S.traceMap.arrow)) := by
  have h₁ : R.familyOf (V ≫ Upper.comap F ≫ R.traceMap.arrow) =
      Points.value R.B (fst _ _) (snd _ _ ≫ V ≫ Upper.comap F ≫ R.traceMap.arrow) := by
    rw [Positive.value_eq_pull, lift_fst_snd]
    simp only [pull, Subobject.pullback_id]
  have h₂ : Points.value R.B (fst _ _) (snd _ _ ≫ V ≫ Upper.comap F ≫ R.traceMap.arrow) =
      Points.value S.rounded ((fst _ _ ≫ R.basic.arrow) ≫ F.arrow) (snd _ _ ≫ V) := by
    rw [Points.value_comap, Points.value_comap]
    simp only [Upper.comapHom_arrow, Category.assoc]
  rw [h₁, h₂, S.value_scott _ (holds_precomp hV _)]
  simp only [Category.assoc]

variable (R S) in
/-- `F` preserves the specified observations by inverse image. -/
def IsEffectiveMap (σ : Subobject Ω) (F : R.completion ⟶ S.completion) : Prop :=
  ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj S.rounded).carrier),
    (S.obs σ).Factors V → (R.obs σ).Factors (V ≫ Upper.comap F.f)

/-- The effective map determined by an observation-preserving Scott map. -/
def effectiveHom (hD : IsDominance ρ σ) (F : R.completion ⟶ S.completion)
    (hF : R.IsEffectiveMap S σ F) : R.effective hD ⟶ S.effective hD :=
  EffectiveDcpo.ofObservedDcpo.map (X := R.observed hD) (Y := S.observed hD) ⟨F, hF⟩

@[simp] theorem effectiveHom_map (hD : IsDominance ρ σ) (F : R.completion ⟶ S.completion)
    (hF : R.IsEffectiveMap S σ F) : (R.effectiveHom hD F hF).f.map = F.f := rfl

/-- The Scott map underlying an effective map `D_r → D_s`. -/
def scottMap {hD : IsDominance ρ σ} (f : R.effective hD ⟶ S.effective hD) :
    R.completion ⟶ S.completion where
  f := f.f.map
  h := congrArg ObservedPreorder.Hom.map f.h

@[simp] theorem scottMap_f {hD : IsDominance ρ σ} (f : R.effective hD ⟶ S.effective hD) :
    (scottMap f).f = f.f.map := rfl

theorem scottMap_isEffectiveMap {hD : IsDominance ρ σ} (f : R.effective hD ⟶ S.effective hD) :
    R.IsEffectiveMap S σ (scottMap f) :=
  f.f.preserves

theorem effectiveHom_scottMap {hD : IsDominance ρ σ} (f : R.effective hD ⟶ S.effective hD) :
    R.effectiveHom hD (scottMap f) (scottMap_isEffectiveMap f) = f :=
  Monad.Algebra.Hom.ext (ObservedPreorder.hom_ext rfl)

theorem effective_hom_ext {hD : IsDominance ρ σ} {f g : R.effective hD ⟶ S.effective hD}
    (h : f.f.map = g.f.map) : f = g :=
  Monad.Algebra.Hom.ext (ObservedPreorder.hom_ext h)

/-- Theorem 4.46, item 1: `F` is an effective dcpo morphism. -/
theorem isEffectiveMap_iff_exists (hD : IsDominance ρ σ) (F : R.completion ⟶ S.completion) :
    R.IsEffectiveMap S σ F ↔ ∃ f : R.effective hD ⟶ S.effective hD, f.f.map = F.f := by
  constructor
  · intro hF
    exact ⟨R.effectiveHom hD F hF, rfl⟩
  · rintro ⟨f, hf⟩ T V hV
    have h := f.f.preserves V hV
    rw [hf] at h
    exact h

theorem IsEffectiveMap.comp {F : R.completion ⟶ S.completion} {G : S.completion ⟶ T.completion}
    (hF : R.IsEffectiveMap S σ F) (hG : S.IsEffectiveMap T σ G) :
    R.IsEffectiveMap T σ (F ≫ G) := by
  intro X V hV
  rw [Monad.Algebra.comp_f, Upper.comap_comp, ← Category.assoc]
  exact hF _ (hG V hV)

/-- Theorem 4.46, 1 ⇒ 3: an effective map restricts on effective points. -/
theorem points_of_isEffectiveMap (hD : IsDominance ρ σ) {F : R.completion ⟶ S.completion}
    (hF : R.IsEffectiveMap S σ F) :
    (Points.points σ S.rounded (S.obs σ)).Factors
      ((Points.points σ R.rounded (R.obs σ)).arrow ≫ F.f.arrow) :=
  ObservedPreorder.points_map_factors (R.effectiveHom hD F hF).f

/-- Theorem 4.46, 3 ⇒ 2: the restriction, composed with the effective basic family, makes
`F(r(b))(c)` jointly `Σ`-valued. -/
theorem classified_of_points (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (hS : S.IsSearchable σ) {F : R.rounded ⟶ S.rounded}
    (h : (Points.points σ S.rounded (S.obs σ)).Factors
      ((Points.points σ R.rounded (R.obs σ)).arrow ≫ F.arrow)) :
    Admissible ρ σ (Ideal.kleisliMatrix (R.mapKleisli S F)).relation := by
  rw [kleisliMatrix_mapKleisli, ← factors_sigmaRounded_iff, ← points_eq hD hS]
  have h' := holds_precomp h
    ((Points.points σ R.rounded (R.obs σ)).factorThru R.basic.arrow (basic_mem_points hD hR))
  rwa [← Category.assoc, Subobject.factorThru_arrow] at h'

/-- Theorem 4.46, 2 ⇒ 1: a `Σ`-classified `m_F` preserves observations, by (4.17) and
overtness of `C`. -/
theorem isEffectiveMap_of_classified (hD : IsDominance ρ σ) (hS : S.IsSearchable σ)
    (F : R.completion ⟶ S.completion)
    (h : Admissible ρ σ (Ideal.kleisliMatrix (R.mapKleisli S F.f)).relation) :
    R.IsEffectiveMap S σ F := by
  rw [kleisliMatrix_mapKleisli] at h
  intro X V hV
  have hV' := (S.factors_obs_iff V).mp hV
  have hscott : S.scottLocus.Factors V := (Upper.factors_scottLocus (D := S.completion) V).mpr hV'.1
  have key : (Positive.uppers σ R.B).Factors (V ≫ Upper.comap F.f ≫ R.traceMap.arrow) := by
    rw [← Positive.admissible_changeParam_iff]
    show Admissible ρ σ (R.familyOf (V ≫ Upper.comap F.f ≫ R.traceMap.arrow))
    rw [trace_comap (R := R) (S := S) F.f hscott]
    apply hS.overt
    refine admissible_inf hD ?_ ?_
    · rw [← S.memberFamily_substitute]
      exact admissible_pullback ρ σ _ h
    · exact (Positive.admissible_changeParam_iff _).mpr (holds_precomp hV'.2 _)
  refine (R.factors_obs_iff _).mpr ⟨Upper.IsScott.invImage (D := R.completion) (E := S.completion)
    F hV'.1, ?_⟩
  rw [Category.assoc]
  exact key

/-- **Theorem 4.46 (effective-map recognition).** For a Scott-continuous `F : D_r → D_s`
between searchable completions, the following are equivalent:
1. `F` is an effective dcpo morphism;
2. `m_F` is `Σ`-classified;
3. `F` restricts to a morphism `PtΣ(D_r) → PtΣ(D_s)` over its underlying map. -/
theorem effective_tfae (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)
    (F : R.completion ⟶ S.completion) :
    List.TFAE [∃ f : R.effective hD ⟶ S.effective hD, f.f.map = F.f,
      Admissible ρ σ (Ideal.kleisliMatrix (R.mapKleisli S F.f)).relation,
      (Points.points σ S.rounded (S.obs σ)).Factors
        ((Points.points σ R.rounded (R.obs σ)).arrow ≫ F.f.arrow)] := by
  tfae_have 1 → 3 := fun h =>
    points_of_isEffectiveMap hD ((isEffectiveMap_iff_exists hD F).mpr h)
  tfae_have 3 → 2 := classified_of_points hD hR hS
  tfae_have 2 → 1 := fun h =>
    (isEffectiveMap_iff_exists hD F).mp (isEffectiveMap_of_classified hD hS F h)
  tfae_finish

/-- The restriction `PtΣ(D_r) → PtΣ(D_s)` of item 3. -/
def pointsMap (hD : IsDominance ρ σ) {F : R.completion ⟶ S.completion}
    (hF : R.IsEffectiveMap S σ F) :
    ObservedPreorder.ptCat (R.effective hD).A ⟶ ObservedPreorder.ptCat (S.effective hD).A :=
  (ObservedPreorder.ptFunctor).map (R.effectiveHom hD F hF).f

/-- Theorem 4.46: rounded `Σ`-classified matrices give effective maps. -/
theorem isEffectiveMap_mapOf (hD : IsDominance ρ σ) (hS : S.IsSearchable σ)
    {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m)
    (hc : Admissible ρ σ (Ideal.kleisliMatrix m).relation) :
    R.IsEffectiveMap S σ (R.mapOf S m) :=
  isEffectiveMap_of_classified hD hS _ (by rwa [mapKleisli_mapOf hm])

/-- Theorem 4.46, composition: `(n ⋆ m)(b, d) = ∃^Σ_C c [m(b, c) ∧ n(c, d)]` is
`Σ`-classified. This uses semidecidable approximation and search over the middle
presentation only, not semidecidable inclusion of completed ideals. -/
theorem classified_comp (hD : IsDominance ρ σ) (hS : Overt ρ σ S.B.carrier)
    {m : R.B ⟶ Ideal.obj S.B} {n : S.B ⟶ Ideal.obj T.B}
    (hcm : Admissible ρ σ (Ideal.kleisliMatrix m).relation)
    (hcn : Admissible ρ σ (Ideal.kleisliMatrix n).relation) :
    Admissible ρ σ (Ideal.kleisliMatrix (m ≫ Ideal.extend n)).relation := by
  rw [Ideal.kleisliMatrix_comp]
  exact Matrix.admissible_convolve hD hS hcm hcn

variable (R S) in
/-- **Theorem 4.46.** Effective maps `D_r → D_s` are in bijection with the `Σ`-classified
ideal-valued relations `m : B → Idl(C)` satisfying `m = s ⋆ m ⋆ r`. The inverse
correspondence is `F_m(I) = m♯ I`. -/
def effectiveEquiv (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ) :
    (R.effective hD ⟶ S.effective hD) ≃
      {m : R.B ⟶ Ideal.obj S.B //
        R.IsRoundedArrow S m ∧ Admissible ρ σ (Ideal.kleisliMatrix m).relation} where
  toFun f := ⟨R.mapKleisli S f.f.map, mapKleisli_rounded (scottMap f),
    classified_of_points hD hR hS (ObservedPreorder.points_map_factors f.f)⟩
  invFun m := R.effectiveHom hD (R.mapOf S m.1) (isEffectiveMap_mapOf hD hS m.2.1 m.2.2)
  left_inv f := effective_hom_ext (congrArg Monad.Algebra.Hom.f (mapOf_mapKleisli (scottMap f)))
  right_inv m := Subtype.ext (mapKleisli_mapOf m.2.1)

@[simp] theorem effectiveEquiv_apply (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (hS : S.IsSearchable σ) (f : R.effective hD ⟶ S.effective hD) :
    (R.effectiveEquiv S hD hR hS f).1 = R.mapKleisli S f.f.map := rfl

@[simp] theorem effectiveEquiv_symm_map (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (hS : S.IsSearchable σ) (m) :
    ((R.effectiveEquiv S hD hR hS).symm m).f.map = (R.mapOf S m.1).f := rfl

/-- Theorem 4.46: identities correspond to `r`. -/
theorem effectiveEquiv_id (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (R.effectiveEquiv R hD hR hR (𝟙 _)).1 = R.r :=
  mapKleisli_id R

/-- Theorem 4.46: composition corresponds to `⋆`. -/
theorem effectiveEquiv_comp (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (hS : S.IsSearchable σ) (hT : T.IsSearchable σ) (f : R.effective hD ⟶ S.effective hD)
    (g : S.effective hD ⟶ T.effective hD) :
    (R.effectiveEquiv T hD hR hT (f ≫ g)).1 =
      (R.effectiveEquiv S hD hR hS f).1 ≫ Ideal.extend (S.effectiveEquiv T hD hS hT g).1 :=
  mapKleisli_comp f.f.map (scottMap g)

/-! ## Remark 4.47: exact bases -/

variable (R) in
/-- Remark 4.47: the presentation is exact if `ρ(a, b) ⇔ r(a) ≪ r(b)`. -/
def IsExact : Prop :=
  ∀ ⦃T : C⦄ (a b : T ⟶ R.B.carrier),
    R.Approx a b ↔ (Ideal.wayBelow R.completion).Holds (a ≫ R.basic.arrow) (b ≫ R.basic.arrow)

/-- Remark 4.47: for an exact presentation, `I(b) ⇔ r(b) ≪ I`. The forward direction holds
for every presentation (`basic_wayBelow`). -/
theorem mem_iff_wayBelow (hx : R.IsExact) (b : Γ ⟶ R.B.carrier) (I : Γ ⟶ R.rounded.carrier) :
    R.Mem b I ↔ (Ideal.wayBelow R.completion).Holds (b ≫ R.basic.arrow) I := by
  refine ⟨R.basic_wayBelow, fun hw => ?_⟩
  have hJ : (I ≫ (R.incl ≫ Ideal.completionFunctor.map R.basic).arrow) ≫ R.sup.arrow = I := by
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, Category.assoc]
    exact R.reconstruct_apply I
  have h₁ := (Ideal.wayBelow_iff R.completion _ _).mp hw (𝟙 Γ)
    (I ≫ (R.incl ≫ Ideal.completionFunctor.map R.basic).arrow)
    (by
      change R.rounded.relates _ ((I ≫ (R.incl ≫ Ideal.completionFunctor.map R.basic).arrow) ≫
        R.sup.arrow)
      rw [hJ, Category.id_comp]
      exact R.rounded.refl I)
  change Ideal.Mem R.rounded _ _ at h₁
  rw [OmegaFunctor.arrow_comp, ← Category.assoc I, Ideal.mem_lowerImage] at h₁
  have h₂ : Locally Γ (fun T e => R.Mem (e ≫ b) (e ≫ I)) := by
    refine h₁.bind fun T e ⟨c, hc, hbc⟩ => ?_
    have hc' : R.Mem c (e ≫ I) := by simpa only [Mem, Category.assoc, incl_arrow] using hc
    refine ((R.mem_iff_rounded _ c).mp hc').map fun T' e' ⟨d, hd, hcd⟩ => ?_
    have hw' : (Ideal.wayBelow R.completion).Holds ((e' ≫ c) ≫ R.basic.arrow)
        (d ≫ R.basic.arrow) :=
      R.basic_wayBelow ((R.mem_basic _ _).mpr hcd)
    have hle : R.rounded.relates ((e' ≫ e) ≫ b ≫ R.basic.arrow) ((e' ≫ c) ≫ R.basic.arrow) := by
      have := R.rounded.reindex e' hbc
      simpa only [Category.id_comp, Category.assoc] using this
    have hbd : R.Approx ((e' ≫ e) ≫ b) d :=
      (hx _ _).mpr (by
        simpa only [Category.assoc] using (Ideal.wayBelow R.completion).lower hle hw')
    have hmem : R.Mem ((e' ≫ e) ≫ b) (d ≫ R.basic.arrow) := (R.mem_basic _ _).mpr hbd
    have hdI := (R.rounded_relates _ _).mp (R.basic_le hd) (𝟙 _) _
      (by simpa only [Category.id_comp] using hmem)
    simpa only [Category.id_comp, Category.assoc] using hdI
  obtain ⟨_, e, he, h⟩ := h₂
  have := he
  exact Mem.reflect e h

/-- Remark 4.47: under an exact target presentation, `m_F(b, c) ⇔ s(c) ≪ F(r(b))`. -/
theorem mem_mapKleisli_iff_wayBelow (hx : S.IsExact) (F : R.rounded ⟶ S.rounded)
    (b : Γ ⟶ R.B.carrier) (c : Γ ⟶ S.B.carrier) :
    Ideal.Mem S.B c (b ≫ (R.mapKleisli S F).arrow) ↔
      (Ideal.wayBelow S.completion).Holds (c ≫ S.basic.arrow) (b ≫ R.basic.arrow ≫ F.arrow) := by
  rw [mem_mapKleisli, mem_iff_wayBelow hx]

/-! ## The algebraic specialization `r = y_B` -/

variable (ρ) in
/-- The algebraic presentation `r = y_B` of an Ω-category `B`. -/
def algebraic (B : OmegaCat ρ) : ApproximationPresentation ρ where
  B := B
  r := Ideal.yoneda B
  le_yoneda := le_rfl
  idempotent := Ideal.yoneda_extend _

theorem algebraic_relation (B : OmegaCat ρ) : (algebraic ρ B).relation = B.matrix := by
  have h : Ideal.kleisliMatrix (Ideal.yoneda B) = Distributor.id B := by
    apply Distributor.ext_holds
    intro T p x
    exact (Ideal.kleisliMatrix_holds ..).trans (Ideal.mem_yoneda ..)
  exact congrArg Distributor.relation h

/-- The algebraic specialization: searchability means that `B` is overt and its order is
`Σ`-classified. -/
theorem algebraic_isSearchable_iff (B : OmegaCat ρ) :
    (algebraic ρ B).IsSearchable σ ↔ Overt ρ σ B.carrier ∧ Admissible ρ σ B.matrix := by
  rw [← algebraic_relation]
  exact ⟨fun h => ⟨h.overt, h.classified⟩, fun h => ⟨h.1, h.2⟩⟩

theorem algebraic_ext (B : OmegaCat ρ) : (algebraic ρ B).ext = 𝟙 _ :=
  Ideal.extend_yoneda B

/-- The algebraic specialization: the completion is `Idl(B)`. -/
def algebraicIso (B : OmegaCat ρ) :
    (algebraic ρ B).completion ≅ Ideal.completionMonad.free.obj B where
  hom := (algebraic ρ B).inclScott
  inv := (algebraic ρ B).projScott
  hom_inv_id := (algebraic ρ B).inclScott_projScott
  inv_hom_id := by
    rw [(algebraic ρ B).projScott_inclScott]
    apply Monad.Algebra.Hom.ext
    rw [Ideal.extendScott_f]
    exact Ideal.extend_yoneda B

/-- The algebraic specialization: every ideal of `B` is rounded. -/
theorem algebraic_locus (B : OmegaCat ρ) : (algebraic ρ B).locus = ⊤ := by
  apply eq_of_holds
  intro T I
  simp only [Subobject.top_factors, iff_true]
  rw [factors_locus, algebraic_ext, OmegaFunctor.arrow_id, Category.comp_id]

/-- The algebraic specialization: effective points are the semidecidable ideals. -/
theorem algebraic_points (hD : IsDominance ρ σ) {B : OmegaCat ρ}
    (hB : (algebraic ρ B).IsSearchable σ) :
    Points.points σ (algebraic ρ B).rounded ((algebraic ρ B).obs σ) =
      (algebraic ρ B).sigmaRounded σ :=
  points_eq hD hB

/-- For `r = y_B`, every upper predicate is rounded. -/
theorem algebraic_roundedLocus (B : OmegaCat ρ) : (algebraic ρ B).roundedLocus = ⊤ := by
  apply eq_of_holds
  intro T U
  simp only [Subobject.top_factors, iff_true]
  rw [factors_roundedLocus_iff, isRounded_iff]
  intro X b j
  have hU : Upper.IsUpper B ((algebraic ρ B).familyOf U) := by
    intro X' t a a' hle ha
    rw [Family.holds_changeParam] at ha ⊢
    exact Upper.upper B hle ha
  constructor
  · intro h
    refine Locally.here ⟨b, by simpa only [Category.id_comp] using h, ?_⟩
    change Ideal.Mem B b ((𝟙 X ≫ b) ≫ (Ideal.yoneda B).arrow)
    rw [Category.id_comp, Ideal.mem_yoneda]
    exact B.refl b
  · intro h
    obtain ⟨_, e, he, a, ha, hab⟩ := h
    have := he
    change Ideal.Mem B a ((e ≫ b) ≫ (Ideal.yoneda B).arrow) at hab
    rw [Ideal.mem_yoneda] at hab
    exact Family.reflect e (hU (e ≫ j) a (e ≫ b) hab ha)

/-- The algebraic specialization: the effective observations of `Idl(B)` are its
semidecidable upper traces, `O ≅ UΣ(B)`. -/
def algebraicObsIso (B : OmegaCat ρ) :
    (Upper.obj (algebraic ρ B).rounded).induced ((algebraic ρ B).obs σ).arrow ≅
      (Upper.obj B).induced (Positive.uppers σ B).arrow :=
  (algebraic ρ B).obsTraceIso ≪≫
    (Upper.obj B).inducedIso (by rw [algebraic_roundedLocus, top_inf_eq]; rfl)

end ApproximationPresentation

/-! ## The searchable presentation category -/

/-- A searchable approximation presentation (Definition 4.36, with the dominance fixed). -/
structure SearchablePresentation (hD : IsDominance ρ σ) where
  pres : ApproximationPresentation ρ
  searchable : pres.IsSearchable σ

namespace SearchablePresentation

open ApproximationPresentation

variable {hD : IsDominance ρ σ}

/-- Arrows are the rounded `Σ`-classified ideal-valued relations (4.16). -/
def Hom (P Q : SearchablePresentation hD) :=
  {m : P.pres.B ⟶ Ideal.obj Q.pres.B //
    P.pres.IsRoundedArrow Q.pres m ∧ Admissible ρ σ (Ideal.kleisliMatrix m).relation}

/-- Identities are the `r`, and composition is `⋆`. -/
instance category : Category (SearchablePresentation hD) where
  Hom := Hom
  id P := ⟨P.pres.r, isRoundedArrow_r, P.searchable.classified⟩
  comp {P Q R} m n := ⟨m.1 ≫ Ideal.extend n.1, m.2.1.comp n.2.1,
    classified_comp hD Q.searchable.overt m.2.2 n.2.2⟩
  id_comp {P Q} m := Subtype.ext ((isRoundedArrow_iff m.1).mp m.2.1).2
  comp_id {P Q} m := Subtype.ext ((isRoundedArrow_iff m.1).mp m.2.1).1
  assoc m n k := Subtype.ext (by
    change (m.1 ≫ Ideal.extend n.1) ≫ Ideal.extend k.1 = m.1 ≫ Ideal.extend (n.1 ≫ Ideal.extend k.1)
    rw [Category.assoc, Ideal.extend_assoc])

@[simp] theorem id_val (P : SearchablePresentation hD) : (𝟙 P : P ⟶ P).1 = P.pres.r := rfl

@[simp] theorem comp_val {P Q R : SearchablePresentation hD} (m : P ⟶ Q) (n : Q ⟶ R) :
    (m ≫ n).1 = m.1 ≫ Ideal.extend n.1 := rfl

variable (hD) in
/-- `D_(-)`: each searchable presentation to its effective rounded completion, and each
rounded `Σ`-classified matrix `m` to `F_m`. -/
def toEffective : SearchablePresentation hD ⥤ EffectiveDcpo ρ σ where
  obj P := P.pres.effective hD
  map {P Q} m := P.pres.effectiveHom hD (P.pres.mapOf Q.pres m.1)
    (isEffectiveMap_mapOf hD Q.searchable m.2.1 m.2.2)
  map_id P := effective_hom_ext (congrArg Monad.Algebra.Hom.f P.pres.mapOf_r)
  map_comp m n := effective_hom_ext (congrArg Monad.Algebra.Hom.f (mapOf_comp m.2.1 n.2.1))

/-- **Theorem 4.46** (with the paragraph after it): the searchable presentation category is
identified with the full subcategory of `EDcpoΣ` on its generated objects. -/
def toEffectiveFullyFaithful : (toEffective hD).FullyFaithful where
  preimage {P Q} f := (P.pres.effectiveEquiv Q.pres hD P.searchable Q.searchable f)
  map_preimage {P Q} f := (P.pres.effectiveEquiv Q.pres hD P.searchable Q.searchable).left_inv f
  preimage_map {P Q} m := (P.pres.effectiveEquiv Q.pres hD P.searchable Q.searchable).right_inv m

instance : (toEffective hD).Full := (toEffectiveFullyFaithful).full
instance : (toEffective hD).Faithful := (toEffectiveFullyFaithful).faithful

end SearchablePresentation

end EffectiveDomainTheory
