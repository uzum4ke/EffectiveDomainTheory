import EffectiveDomainTheory.RoundedMaps
import EffectiveDomainTheory.CompactAlgebras
import EffectiveDomainTheory.PreorderPresentations
import EffectiveDomainTheory.Rosolini

/-!
# Searchable bases (§4.11, Proposition 4.49)

**Proposition 4.49.** For an overt poset `B` whose order is `Σ`-classified,

  `JΣ B ≅ Idl(B) ×_{Ω^B} Σ^B`,

so the admitted ideals are exactly the semidecidable ideals (`Admitted.factors_locus_iff`,
`Admitted.locus_eq_semidecidable`, `Admitted.isPullback`).

The paragraph after Proposition 4.49 combines it with Proposition 4.7 into a basis-independent
criterion within the algebraic part. The algebras admitting an overt, positively ordered
algebraic basis are exactly the algebraic ones whose compact part `K(A)` is overt and has
`Σ`-classified order (`Admitted.hasPositiveBasis_iff`). Their presentation is the canonical map
`JΣ K(A) ≅ A` (`Admitted.canonicalPresentation`), and `JΣ K(A)` consists of the semidecidable
ideals of `K(A)`. Redundant preorder bases give the same result after their separated
quotient. Overtness and the classified order descend along its regular epimorphism
(`Admitted.separation_isPositive`, `Admitted.hasPositiveBasis_iff_preorder`).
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

namespace OmegaCat

omit [MonoidalClosed C] in
/-- An isomorphism of Ω-categories preserves and reflects the order. -/
theorem relates_iso {P Q : OmegaCat ρ} (θ : P ≅ Q) (x y : Γ ⟶ Q.carrier) :
    Q.relates x y ↔ P.relates (x ≫ θ.inv.arrow) (y ≫ θ.inv.arrow) := by
  have hc : θ.inv.arrow ≫ θ.hom.arrow = 𝟙 Q.carrier := by
    rw [← OmegaFunctor.arrow_comp, θ.inv_hom_id, OmegaFunctor.arrow_id]
  constructor
  · exact θ.inv.map_rel
  · intro h
    have h' := θ.hom.map_rel h
    rwa [Category.assoc, Category.assoc, hc, Category.comp_id, Category.comp_id] at h'

instance isIso_arrow {P Q : OmegaCat ρ} (θ : P ≅ Q) : IsIso θ.hom.arrow :=
  ⟨⟨θ.inv.arrow, by rw [← OmegaFunctor.arrow_comp, θ.hom_inv_id, OmegaFunctor.arrow_id],
    by rw [← OmegaFunctor.arrow_comp, θ.inv_hom_id, OmegaFunctor.arrow_id]⟩⟩

end OmegaCat

/-- A preorder is *positively ordered and overt* when its carrier is overt and its order is
`Σ`-classified. -/
structure IsPositiveBasis (σ : Subobject Ω) (B : OmegaCat ρ) : Prop where
  overt : Overt ρ σ B.carrier
  classified : Admissible ρ σ B.matrix

omit [MonoidalClosed C] in
/-- Overtness and the classified order transport along isomorphisms. -/
theorem IsPositiveBasis.of_iso {P Q : OmegaCat ρ} (h : IsPositiveBasis σ P) (θ : P ≅ Q) :
    IsPositiveBasis σ Q where
  overt := Overt.of_cover θ.hom.arrow h.overt
  classified := by
    have hm : Q.matrix = pull (lift (fst _ _ ≫ θ.inv.arrow) (snd _ _ ≫ θ.inv.arrow)) P.matrix :=
      Matrix.eq_of_pairs fun _ x y => by
        rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
        exact OmegaCat.relates_iso θ x y
    rw [hm]
    exact admissible_pullback ρ σ _ h.classified

namespace Admitted

/-! ## Proposition 4.49 -/

variable (σ) (B : OmegaCat ρ)

/-- The membership map `Idl(B) → Ω^B`. -/
abbrev membership : (Ideal.obj B).carrier ⟶ Power (Ω := Ω) B.carrier := (Ideal.locus B).arrow

/-- `Idl(B) ×_{Ω^B} Σ^B`: the ideals with semidecidable membership. -/
def semidecidable : Subobject (Ideal.obj B).carrier :=
  pull (membership B) (sigmaPower σ B.carrier)

variable {σ B}

theorem family_membership (I : Γ ⟶ (Ideal.obj B).carrier) :
    family ρ (I ≫ membership B) = Family.changeParam (Ideal.family B) I := by
  rw [Ideal.family, Family.restrict, Family.changeParam_comp, Family.universal_at]

theorem factors_semidecidable_iff (I : Γ ⟶ (Ideal.obj B).carrier) :
    (semidecidable σ B).Factors I ↔ Admissible ρ σ (Family.changeParam (Ideal.family B) I) := by
  rw [semidecidable, holds_pull, factors_sigmaPower_iff,
    family_membership]

/-- **Proposition 4.49.** For an overt poset `B` whose order is `Σ`-classified, an ideal is
admitted exactly when its membership is semidecidable. -/
theorem factors_locus_iff (hD : IsDominance ρ σ) (hB : IsPositiveBasis σ B)
    (I : Γ ⟶ (Ideal.obj B).carrier) :
    (locus σ B).Factors I ↔ Admissible ρ σ (Family.changeParam (Ideal.family B) I) := by
  have hR : (ApproximationPresentation.algebraic ρ B).IsSearchable σ :=
    (ApproximationPresentation.algebraic_isSearchable_iff B).mpr ⟨hB.overt, hB.classified⟩
  have hI : (ApproximationPresentation.algebraic ρ B).locus.Factors I := by
    rw [ApproximationPresentation.algebraic_locus]
    exact Subobject.top_factors I
  have h := (ApproximationPresentation.algebraic ρ B).admitted_iff hD hR
    ((ApproximationPresentation.algebraic ρ B).locus.factorThru I hI)
  simp only [ApproximationPresentation.memberFamily, Subobject.factorThru_arrow] at h
  exact h

/-- **Proposition 4.49.** `JΣ B = Idl(B) ×_{Ω^B} Σ^B` as subobjects of `Idl(B)`. -/
theorem locus_eq_semidecidable (hD : IsDominance ρ σ) (hB : IsPositiveBasis σ B) :
    locus σ B = semidecidable σ B :=
  eq_of_holds fun _ I => (factors_locus_iff hD hB I).trans (factors_semidecidable_iff I).symm

/-- **Proposition 4.49.** The pullback square `JΣ B ≅ Idl(B) ×_{Ω^B} Σ^B`. -/
theorem isPullback (hD : IsDominance ρ σ) (hB : IsPositiveBasis σ B) :
    ∃ π : (locus σ B : C) ⟶ (sigmaPower σ B.carrier : C),
      IsPullback π (locus σ B).arrow (sigmaPower σ B.carrier).arrow
        (membership B) := by
  rw [locus_eq_semidecidable hD hB]
  exact ⟨_, Subobject.isPullback _ _⟩

/-- **Proposition 4.49.** `JΣ B` is the Ω-category of semidecidable ideals. -/
def semidecidableIso (hD : IsDominance ρ σ) (hB : IsPositiveBasis σ B) :
    (doctrine ρ σ).obj B ≅ (Ideal.obj B).induced (semidecidable σ B).arrow :=
  (Ideal.obj B).inducedIso (locus_eq_semidecidable hD hB)

/-! ## The basis-independent criterion -/

/-- An algebra *admits an overt, positively ordered algebraic basis* when it is isomorphic to
`JΣ B` for an overt internal poset `B` with `Σ`-classified order. -/
def HasPositiveBasis (X : (doctrine ρ σ).Algebra) : Prop :=
  ∃ B : OmegaCat ρ, B.IsSeparated ∧ IsPositiveBasis σ B ∧
    Nonempty ((doctrine ρ σ).monad.free.obj B ≅ X)

variable {X : (doctrine ρ σ).Algebra} {t : X.A ⟶ (doctrine ρ σ).obj X.A}

/-- **§4.11, after Proposition 4.49.** Combining Propositions 4.7 and 4.49: the algebras
admitting an overt, positively ordered algebraic basis are exactly the algebraic ones whose
canonical compact part `K(A)` is overt and has `Σ`-classified order. -/
theorem hasPositiveBasis_iff (h : OmegaFunctor.IsAdjoint t X.a) :
    HasPositiveBasis X ↔ (doctrine ρ σ).IsAlgebraic X ∧
      IsPositiveBasis σ ((doctrine ρ σ).compacts X t) := by
  constructor
  · rintro ⟨B, sep, hB, ⟨φ⟩⟩
    refine ⟨⟨B, sep, ⟨φ⟩⟩, hB.of_iso ?_⟩
    exact (doctrine ρ σ).freeCompactsIso sep ≪≫
      (doctrine ρ σ).compactIso ((doctrine ρ σ).free_adjoint B) h φ
  · rintro ⟨ha, hK⟩
    have hc := ((doctrine ρ σ).isAlgebraic_iff_isIso X h).mp ha
    have : IsIso ((doctrine ρ σ).monad.forget.map ((doctrine ρ σ).compactJoinHom X t)) := hc
    have := isIso_of_reflects_iso ((doctrine ρ σ).compactJoinHom X t) (doctrine ρ σ).monad.forget
    exact ⟨_, (doctrine ρ σ).compacts_separated X t, hK,
      ⟨asIso ((doctrine ρ σ).compactJoinHom X t)⟩⟩

/-- **§4.11, after Proposition 4.49.** The presentation of such an algebra is the canonical
map `c_A : JΣ K(A) ≅ A`. -/
def canonicalPresentation (h : OmegaFunctor.IsAdjoint t X.a) (hX : HasPositiveBasis X) :
    (doctrine ρ σ).monad.free.obj ((doctrine ρ σ).compacts X t) ≅ X :=
  have hc := ((doctrine ρ σ).isAlgebraic_iff_isIso X h).mp ((hasPositiveBasis_iff h).mp hX).1
  have : IsIso ((doctrine ρ σ).monad.forget.map ((doctrine ρ σ).compactJoinHom X t)) := hc
  have := isIso_of_reflects_iso ((doctrine ρ σ).compactJoinHom X t) (doctrine ρ σ).monad.forget
  asIso ((doctrine ρ σ).compactJoinHom X t)

@[simp] theorem canonicalPresentation_hom_f (h : OmegaFunctor.IsAdjoint t X.a)
    (hX : HasPositiveBasis X) :
    (canonicalPresentation h hX).hom.f = (doctrine ρ σ).compactJoin X t := rfl

/-- §4.11, after Proposition 4.49: in the canonical presentation, `JΣ K(A)` consists of the
semidecidable ideals of `K(A)`. -/
theorem canonical_locus_eq (hD : IsDominance ρ σ) (h : OmegaFunctor.IsAdjoint t X.a)
    (hX : HasPositiveBasis X) :
    locus σ ((doctrine ρ σ).compacts X t) = semidecidable σ ((doctrine ρ σ).compacts X t) :=
  locus_eq_semidecidable hD ((hasPositiveBasis_iff h).mp hX).2

/-! ## Redundant preorder bases -/

omit [MonoidalClosed C] in
private theorem cover_on_pairs {X Y : C} (q : X ⟶ Y) [IsRegularEpi q] :
    IsRegularEpi (q ⊗ₘ q) := by
  have h₁ : IsRegularEpi (q ▷ X) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (firstProjection_pullback X q).flip (show IsRegularEpi q from inferInstance)
  have h₂ : IsRegularEpi (Y ◁ q) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (projection_pullback Y q).flip (show IsRegularEpi q from inferInstance)
  rw [tensorHom_def]
  infer_instance

/-- §4.11, after Proposition 4.49: overtness and the classified order of a preorder descend
along the regular epimorphism onto its separated quotient. -/
theorem separation_isPositive {P : OmegaCat ρ} (hP : IsPositiveBasis σ P) :
    IsPositiveBasis σ (OmegaCat.separation P) where
  overt := Overt.of_cover (OmegaCat.separationArrow P) hP.overt
  classified := by
    have := cover_on_pairs (OmegaCat.separationArrow P)
    apply admissible_of_cover (OmegaCat.separationArrow P ⊗ₘ OmegaCat.separationArrow P)
    have hm : (Subobject.pullback (OmegaCat.separationArrow P ⊗ₘ OmegaCat.separationArrow P)).obj
        (OmegaCat.separation P).matrix = P.matrix := by
      apply Matrix.eq_of_pairs
      intro T x y
      change (pull _ _).Factors _ ↔ P.relates x y
      rw [holds_pull, lift_map]
      exact OmegaCat.separation_relates P x y
    rw [hm]
    exact hP.classified

/-- The free algebra on a preorder is the free algebra on its separated quotient (Lemma 4.3). -/
def freeSeparationIso (P : OmegaCat ρ) :
    (doctrine ρ σ).monad.free.obj P ≅ (doctrine ρ σ).monad.free.obj (OmegaCat.separation P) :=
  have : IsIso ((doctrine ρ σ).monad.forget.map
      ((doctrine ρ σ).monad.free.map (OmegaCat.separationFunctor P))) :=
    (separationIso σ P).isIso_hom
  have := isIso_of_reflects_iso ((doctrine ρ σ).monad.free.map (OmegaCat.separationFunctor P))
    (doctrine ρ σ).monad.forget
  asIso ((doctrine ρ σ).monad.free.map (OmegaCat.separationFunctor P))

/-- **§4.11, after Proposition 4.49.** Redundant preorder bases give the same result after
their separated quotient: an algebra admits an overt, positively ordered algebraic basis
exactly when it is `JΣ P` for an overt preorder `P` with `Σ`-classified order. -/
theorem hasPositiveBasis_iff_preorder :
    HasPositiveBasis X ↔ ∃ P : OmegaCat ρ, IsPositiveBasis σ P ∧
      Nonempty ((doctrine ρ σ).monad.free.obj P ≅ X) := by
  constructor
  · rintro ⟨B, -, hB, hφ⟩
    exact ⟨B, hB, hφ⟩
  · rintro ⟨P, hP, ⟨φ⟩⟩
    exact ⟨OmegaCat.separation P, OmegaCat.separation_separated P, separation_isPositive hP,
      ⟨(freeSeparationIso P).symm ≪≫ φ⟩⟩

end Admitted

end EffectiveDomainTheory
