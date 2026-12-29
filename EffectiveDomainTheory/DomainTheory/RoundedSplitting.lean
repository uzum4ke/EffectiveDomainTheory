import EffectiveDomainTheory.DomainTheory.RoundedTraces
import EffectiveDomainTheory.DomainTheory.ContinuousComparison

/-!
# Splitting in the lifted submonad (§19: Proposition 19.9)

Put `O^Σ_B = Up(B) ∩ Σ^B`. These are the `Σ`-valued upper predicates `UΣ B`. They form an
observation structure, so `(B, O^Σ_B)` is the canonical observed preorder of `B` and
`T̂(B, O^Σ_B) = FΣ B` (§18).

*Proposition 19.9.* The approximation `r` of an effective basis is a subidentity idempotent in the
Kleisli category of `T̂` on `(B, O^Σ_B)`. The induced idempotent on the free algebra splits
effectively,

  `T̂(B, O^Σ_B) --r♯--> (D_r, O_r) --j--> T̂(B, O^Σ_B)`,

with `j` the inclusion and the first arrow the corestriction. The proof computes, for
`U ∈ O^Σ_B`, `r*(U†)(b) = ∃a [ρ(a, b) ∧ U(a)]`, which is again `Σ`-valued and upper. The
restriction of `U†` along `j` has trace `ρ↑U`, so `j` is effective. For a rounded `Σ`-trace
`S`, `⟨S⟩(r♯ I) ⇔ ∃b [I(b) ∧ S(b)] = S†(I)`, so the corestriction of `r♯` is effective.
Moreover every observation of `D_r` is the restriction of `S†` for its own rounded trace `S`.
Thus the splitting carries exactly `O_r`, not some unrelated observation structure.

As in §18, this places every rounded completion of an effective basis in `CΣ`
(`isCanonicalRetract`).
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

namespace SemidecidableUpper

theorem value_eq_pull {P : OmegaCat ρ} (U : Γ ⟶ (Upper.obj P).carrier) (p : Δ ⟶ P.carrier)
    (e : Δ ⟶ Γ) :
    Points.value P p (e ≫ U) = pull (lift p e) (Family.changeParam (Upper.family P) U) :=
  eq_of_holds fun _ k => by
    rw [Points.factors_value, holds_pull, comp_lift]
    change _ ↔ Family.Holds (Family.changeParam (Upper.family P) U) (k ≫ p) (k ≫ e)
    rw [Family.holds_changeParam, Category.assoc]

/-- An upper predicate in context is `Σ`-valued iff its family is `Σ`-classified. -/
theorem admissible_changeParam_iff {P : OmegaCat ρ} (U : Γ ⟶ (Upper.obj P).carrier) :
    Admissible ρ σ (Family.changeParam (Upper.family P) U) ↔ (uppers σ P).Factors U := by
  rw [factors_uppers_iff]
  constructor
  · intro h T e p
    rw [value_eq_pull]
    exact admissible_pullback ρ σ _ h
  · intro h
    have e := value_eq_pull U (fst P.carrier Γ) (snd P.carrier Γ)
    rw [lift_fst_snd] at e
    simp only [pull, Subobject.pullback_id] at e
    rw [← e]
    exact h _ _

/-- `clΣ(UΣ B)` is `O^Σ_B` itself, so the canonical observed preorder is `(B, O^Σ_B)`. -/
theorem canonical_obs (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (ObservedPreorder.canonical (σ := σ) P).obs = uppers σ P :=
  generated_uppers hD P

end SemidecidableUpper

namespace AbstractBasis

variable {R : AbstractBasis ρ}

/-- For an effective basis, `ρ↑ = r*(-)†` preserves `Σ`-valued upper predicates. -/
theorem IsEffective.uppers_roundUpMap (hD : IsDominance ρ σ) (hR : R.IsEffective σ)
    {U : Γ ⟶ (Upper.obj R.B).carrier} (hU : (SemidecidableUpper.uppers σ R.B).Factors U) :
    (SemidecidableUpper.uppers σ R.B).Factors (U ≫ R.roundUpMap.arrow) := by
  rw [← SemidecidableUpper.admissible_changeParam_iff] at hU ⊢
  change Admissible ρ σ (R.familyOf (U ≫ R.roundUpMap.arrow))
  rw [familyOf_roundUpMap]
  exact hR.admissible_roundUp hD hU

variable (R)

/-- Membership in the corestriction `q_r(I) = r♯ I`. -/
theorem mem_proj (I : Γ ⟶ (Ideal.obj R.B).carrier) (b : Γ ⟶ R.B.carrier) :
    R.Mem b (I ≫ R.proj.arrow) ↔ Locally Γ (fun T e =>
      ∃ c : T ⟶ R.B.carrier, Ideal.Mem R.B c (e ≫ I) ∧ R.Approx (e ≫ b) c) := by
  have h : R.proj.arrow ≫ R.locus.arrow = R.ext.arrow := congrArg OmegaFunctor.arrow R.proj_incl
  change Ideal.Mem R.B b ((I ≫ R.proj.arrow) ≫ R.locus.arrow) ↔ _
  rw [Category.assoc, h, mem_extend_iff]

/-- `⟨S⟩ ∘ r♯ = (ρ↑ S)†` on `Idl B`, for every upper predicate `S`. -/
theorem extensionMap_comap_proj (S : Γ ⟶ (Upper.obj R.B).carrier) :
    (S ≫ R.extensionMap.arrow) ≫ Upper.comap R.proj =
      (S ≫ R.roundUpMap.arrow) ≫ Upper.dagger R.B := by
  apply Upper.ext (Ideal.obj R.B)
  intro T e I
  have l1 : Upper.Mem (Ideal.obj R.B) I (e ≫ (S ≫ R.extensionMap.arrow) ≫ Upper.comap R.proj) ↔
      Upper.Mem R.rounded (I ≫ R.proj.arrow) ((e ≫ S) ≫ R.extensionMap.arrow) := by
    rw [← Category.assoc, Upper.mem_comap, Category.assoc]
  have l2 : Upper.Mem (Ideal.obj R.B) I (e ≫ (S ≫ R.roundUpMap.arrow) ≫ Upper.dagger R.B) ↔
      Locally T (fun V d => ∃ c : V ⟶ R.B.carrier, Ideal.Mem R.B c (d ≫ I) ∧
        Upper.Mem R.B c ((d ≫ e ≫ S) ≫ R.roundUpMap.arrow)) := by
    rw [← Category.assoc, Upper.mem_dagger]
    simp only [Category.assoc]
  rw [l1, l2, mem_extensionMap]
  constructor
  · intro h
    refine h.bind fun V d ⟨b, hb, hS⟩ => ?_
    have hb' : R.Mem b ((d ≫ I) ≫ R.proj.arrow) := by simpa only [Mem, Category.assoc] using hb
    rw [mem_proj] at hb'
    refine hb'.map fun W d' ⟨c, hc, hbc⟩ => ⟨c, by simpa only [Category.assoc] using hc, ?_⟩
    apply (R.mem_roundUpMap c _).mpr
    refine Locally.here ⟨d' ≫ b, ?_, by simpa only [Category.id_comp] using hbc⟩
    simpa only [Category.id_comp, Category.assoc] using Family.reindex d' hS
  · intro h
    refine h.bind fun V d ⟨c, hc, hS⟩ => ?_
    rw [mem_roundUpMap] at hS
    refine hS.map fun W d' ⟨b, hb, hbc⟩ => ⟨b, ?_, by simpa only [Category.assoc] using hb⟩
    have hm : R.Mem b (((d' ≫ d) ≫ I) ≫ R.proj.arrow) := (R.mem_proj _ b).mpr
      (Locally.here ⟨d' ≫ c, by
        simpa only [Category.id_comp, Category.assoc] using Ideal.mem_reindex R.B hc d',
        by simpa only [Category.id_comp] using hbc⟩)
    simpa only [Mem, Category.assoc] using hm

/-! ## The canonical observed basis and the Kleisli idempotent -/

/-- `(B, O^Σ_B)`, the canonical observed preorder of the basis. -/
abbrev sigmaBasis (σ : Subobject Ω) : ObservedPreorder ρ σ := ObservedPreorder.canonical R.B

/-- `T̂(B, O^Σ_B) = FΣ B`. -/
abbrev freeAlgebra (σ : Subobject Ω) : EffectiveDcpo ρ σ :=
  ObservedPreorder.completionMonad.free.obj (R.sigmaBasis σ)

theorem freeAlgebra_eq_semanticFree : R.freeAlgebra σ = (semanticFree ρ σ).obj R.B := rfl

theorem factors_sigmaBasis_obs (hD : IsDominance ρ σ) (U : Γ ⟶ (Upper.obj R.B).carrier) :
    (R.sigmaBasis σ).obs.Factors U ↔ (SemidecidableUpper.uppers σ R.B).Factors U := by
  rw [SemidecidableUpper.canonical_obs hD]

/-- Proposition 19.9: `r` is an effective Kleisli arrow `(B, O^Σ_B) → T̂(B, O^Σ_B)`, since
`r*(U†) = ρ↑ U` is `Σ`-valued and upper for `U ∈ O^Σ_B`. -/
def kleisliHom (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.sigmaBasis σ ⟶ ObservedPreorder.completionMonad.obj (R.sigmaBasis σ) where
  map := R.r
  preserves _ V hV := by
    obtain ⟨U, hU, rfl⟩ :=
      (Upper.factors_daggerObs (P := R.B) (O := (R.sigmaBasis σ).obs) _).mp hV
    rw [factors_sigmaBasis_obs R hD] at hU ⊢
    simpa only [Category.assoc, OmegaFunctor.arrow_comp, Upper.daggerHom_arrow,
      Upper.comapHom_arrow] using hR.uppers_roundUpMap hD hU

/-- `r` as an endomorphism of `(B, O^Σ_B)` in `Kl(T̂)`. -/
def kleisliArrow (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    (Kleisli.mk _ (R.sigmaBasis σ) : ObservedKleisli ρ σ) ⟶ Kleisli.mk _ (R.sigmaBasis σ) :=
  ⟨R.kleisliHom hD hR⟩

/-- Proposition 19.9: `r` is a subidentity in `Kl(T̂)`. -/
theorem kleisliArrow_le_id (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.kleisliArrow hD hR ≤ 𝟙 _ :=
  R.le_yoneda

/-- Proposition 19.9: `r` is idempotent in `Kl(T̂)`. -/
theorem kleisliArrow_idempotent (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.kleisliArrow hD hR ≫ R.kleisliArrow hD hR = R.kleisliArrow hD hR := by
  apply Kleisli.hom_ext
  apply ObservedPreorder.hom_ext
  change R.r ≫ (Ideal.completionMonad (ρ := ρ)).map R.r ≫
    (Ideal.completionMonad (ρ := ρ)).μ.app R.B = R.r
  rw [Ideal.map_mul_eq_extend, R.idempotent]

/-- The induced idempotent `r♯` on the free algebra `T̂(B, O^Σ_B)`. -/
abbrev freeIdempotent (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.freeAlgebra σ ⟶ R.freeAlgebra σ :=
  freeComparison.map (R.kleisliArrow hD hR)

theorem freeIdempotent_map (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    (R.freeIdempotent hD hR).f.map = R.ext :=
  Ideal.map_mul_eq_extend R.r

/-! ## The effective splitting -/

/-- Proposition 19.9: the inclusion `j : (D_r, O_r) → T̂(B, O^Σ_B)` is effective, because the
restriction of `U†` along `j` has trace `ρ↑ U`. -/
def inclEff (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.effective hD ⟶ R.freeAlgebra σ where
  f :=
    { map := R.incl
      preserves := fun _ V hV => by
        obtain ⟨U, hU, rfl⟩ :=
          (Upper.factors_daggerObs (P := R.B) (O := (R.sigmaBasis σ).obs) _).mp hV
        rw [factors_sigmaBasis_obs R hD] at hU
        change (R.obs σ).Factors ((U ≫ Upper.dagger R.B) ≫ Upper.comap R.incl)
        rw [Category.assoc]
        refine (R.factors_obs_iff _).mpr ⟨(Upper.factors_scottLocus _).mp
          (R.scottLocus_extensionMap U), ?_⟩
        have h := hR.uppers_roundUpMap hD hU
        rw [← extensionMap_traceMap] at h
        simpa only [Category.assoc, OmegaFunctor.arrow_comp, Upper.daggerHom_arrow,
          Upper.comapHom_arrow] using h }
  h := ObservedPreorder.hom_ext R.sup_incl.symm

/-- Proposition 19.9: the corestriction `q_r : T̂(B, O^Σ_B) → (D_r, O_r)` of `r♯` is effective,
because `⟨S⟩ ∘ r♯ = S†` for a rounded `Σ`-trace `S`. -/
def projEff (hD : IsDominance ρ σ) : R.freeAlgebra σ ⟶ R.effective hD where
  f :=
    { map := R.proj
      preserves := fun _ U hU => by
        have hU' := (R.factors_obs_iff U).mp hU
        have hscott : R.scottLocus.Factors U := (Upper.factors_scottLocus U).mpr hU'.1
        have hround := R.roundedLocus_traceMap hscott
        rw [roundedLocus, equalizerSubobject_factors_iff, Category.comp_id] at hround
        change (Upper.daggerObs R.B (R.sigmaBasis σ).obs).Factors (U ≫ Upper.comap R.proj)
        rw [← R.traceMap_extensionMap hscott, ← Category.assoc, extensionMap_comap_proj, hround]
        apply Upper.dagger_mem_daggerObs
        rw [factors_sigmaBasis_obs R hD]
        exact hU'.2 }
  h := ObservedPreorder.hom_ext R.projScott.h

/-- Proposition 19.9: `q_r j_r = id`. -/
theorem inclEff_projEff (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.inclEff hD hR ≫ R.projEff hD = 𝟙 _ :=
  Monad.Algebra.Hom.ext (ObservedPreorder.hom_ext
    (congrArg Monad.Algebra.Hom.f R.inclScott_projScott))

/-- Proposition 19.9: `j_r q_r` is the induced idempotent `r♯` on the free algebra. -/
theorem projEff_inclEff (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    R.projEff hD ≫ R.inclEff hD hR = R.freeIdempotent hD hR := by
  apply Monad.Algebra.Hom.ext
  apply ObservedPreorder.hom_ext
  rw [R.freeIdempotent_map hD hR]
  exact R.proj_incl

/-- **Proposition 19.9.** The induced idempotent on `T̂(B, O^Σ_B)` splits effectively through
`(D_r, O_r)`. -/
def splitting (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    Splitting (R.freeIdempotent hD hR) where
  obj := R.effective hD
  inclusion := R.inclEff hD hR
  project := R.projEff hD
  split := R.inclEff_projEff hD hR
  idempotent := R.projEff_inclEff hD hR

/-- Proposition 19.9: every observation of `D_r` is the restriction of `S†` along `j` for its own
rounded trace `S = tr U`. -/
theorem obs_eq_restriction {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : (R.obs σ).Factors U) :
    (U ≫ R.traceMap.arrow) ≫ Upper.dagger R.B ≫ Upper.comap R.incl = U := by
  rw [Category.assoc]
  exact R.traceMap_extensionMap
    ((Upper.factors_scottLocus (D := R.completion) U).mpr ((R.factors_obs_iff U).mp hU).1)

/-- Proposition 19.9: the splitting carries exactly `O_r`. The observations of `D_r` are exactly
the restrictions along `j` of the observations of `T̂(B, O^Σ_B)`. -/
theorem factors_obs_iff_restriction (hD : IsDominance ρ σ) (hR : R.IsEffective σ)
    (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    (R.obs σ).Factors U ↔ ∃ V : Γ ⟶ (Upper.obj (Ideal.obj R.B)).carrier,
      (R.freeAlgebra σ).A.obs.Factors V ∧ V ≫ Upper.comap R.incl = U := by
  constructor
  · intro hU
    refine ⟨(U ≫ R.traceMap.arrow) ≫ Upper.dagger R.B, ?_, ?_⟩
    · show (Upper.daggerObs R.B (R.sigmaBasis σ).obs).Factors _
      apply Upper.dagger_mem_daggerObs
      rw [factors_sigmaBasis_obs R hD]
      exact ((R.factors_obs_iff U).mp hU).2
    · rw [Category.assoc]
      exact R.obs_eq_restriction hU
  · rintro ⟨V, hV, rfl⟩
    exact (R.inclEff hD hR).f.preserves V hV

/-- §18: a rounded completion of an effective basis lies in `CΣ`, as a retract of `FΣ B`. -/
theorem isCanonicalRetract (hD : IsDominance ρ σ) (hR : R.IsEffective σ) :
    IsCanonicalRetract ρ σ (R.effective hD) :=
  ⟨R.B, R.inclEff hD hR, R.projEff hD, R.inclEff_projEff hD hR⟩

end AbstractBasis

end EffectiveDomainTheory
