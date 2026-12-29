import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedLeast
import EffectiveDomainTheory.PartialFunctions.Guarded.GreatestRealization
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain
import EffectiveDomainTheory.DomainTheory.EndpointIdeals
import EffectiveDomainTheory.Realizers.RelativeLifting

/-!
# The second bound of Theorem 36.12 can be strict

Take `X = Σ`, `D = Σ × Σ`, `F(p, (u, v)) = (p, u)`, `A = Hist F`, `λ = σ_D` and
`x = (⊥, ⊤, ⊤, …)`. Then `y(x)₁ = z₁ = (⊤, ⊥) < (⊤, ⊤) = F_⊤²(⊥)`: the second component can use the
newly disclosed truth value only at the next stage.

* `Admitted.discloseHom`: the map `F`, a morphism of algebras, for any algebra in place of `Σ`.
* `InverseDiagram.disclose_output`, `InverseDiagram.disclose_stageBound`,
  `InverseDiagram.disclose_iterates`: the three values at stage one.
* `InverseDiagram.disclose_realizes`: `Hist F` realizes `F`, so that Theorem 36.12 applies.
* `InverseDiagram.second_bound_strict`: over a nondegenerate context the inequality is strict, and
  `Relative.second_bound_strict_eff`: this is so in `Eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z : C} {𝒩 : NumeralObject C}

/-- **`F(p, (u, v)) = (p, u)`**, as a morphism of algebras. -/
def Admitted.discloseHom (K : (Admitted.submonad ρ σ).Algebra) :
    (Admitted.submonad ρ σ).productAlgebra K ((Admitted.submonad ρ σ).productAlgebra K K) ⟶
      (Admitted.submonad ρ σ).productAlgebra K K :=
  (Admitted.submonad ρ σ).productLift ((Admitted.submonad ρ σ).productFirst _ _)
    ((Admitted.submonad ρ σ).productSecond _ _ ≫ (Admitted.submonad ρ σ).productFirst _ _)

namespace InverseDiagram

variable (Z) (K : (Admitted.submonad ρ σ).Algebra) {b : 𝟙_ C ⟶ K.A.carrier}
variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.A.carrier), K.A.relates (toUnit T ≫ b) a)

/-- The map `F` with a parameter. -/
abbrev discloseMap : (K.A.product (K.A.product K.A)).carrier ⊗ Z ⟶ (K.A.product K.A).carrier :=
  fst _ _ ≫ (Admitted.discloseHom K).f.arrow

variable {Z}

theorem applyAt_disclose (p u v : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    applyAt (X := K.A) (D := K.A.product K.A) (discloseMap Z K) p (lift u v) z = lift p u := by
  rw [applyAt, discloseMap, lift_fst_assoc]
  have h : (Admitted.discloseHom K).f.arrow =
      lift (fst K.A.carrier (K.A.carrier ⊗ K.A.carrier))
        (snd K.A.carrier (K.A.carrier ⊗ K.A.carrier) ≫ fst _ _) := rfl
  rw [h]
  refine (comp_lift _ _ _).trans ?_
  rw [lift_fst, lift_snd_assoc, lift_fst]

include hb in
/-- `(⊥, ⊥)` is least. -/
theorem pairBottom_le (a : T ⟶ (K.A.product K.A).carrier) :
    (K.A.product K.A).relates (toUnit T ≫ lift b b) a := by
  refine (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩
  · rw [Category.assoc, lift_fst]
    exact hb _
  · rw [Category.assoc, lift_snd]
    exact hb _

theorem isMonotoneOver_disclose : IsMonotoneOver (D := K.A.product (K.A.product K.A))
    (E := K.A.product K.A) (discloseMap Z K) := isMonotoneOver_fst (Admitted.discloseHom K).f

section Values

variable [HasFiniteCoproducts C]

/-- The length one. -/
abbrev lengthOne (𝒩 : NumeralObject C) (T : C) : T ⟶ 𝒩.N := 𝒩.zeroAt T ≫ 𝒩.succ

/-- **The history `x = (⊥, t, t, …)`.** -/
def discloseInput (t : T ⟶ K.A.carrier) (z : T ⟶ Z) : T ⟶ Complete Z 𝒩 K.A :=
  lift (lift (lengthOne 𝒩 T) t) z ≫ delayed hb

omit [HasFiniteCoproducts C] in
theorem discloseInput_zero (t : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    term (discloseInput (𝒩 := 𝒩) K hb t z) (𝒩.zeroAt T) = toUnit T ≫ b := by
  have k := (isDelayed_delayed (X := Z) hb (lengthOne 𝒩 T) t z).before (𝟙 T) (𝒩.zeroAt T)
    (by rw [Category.id_comp]; exact 𝒩.lt_succ_self _)
  rwa [Category.id_comp] at k

omit [HasFiniteCoproducts C] in
theorem discloseInput_one (t : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    term (discloseInput (𝒩 := 𝒩) K hb t z) (lengthOne 𝒩 T) = t := by
  have k := (isDelayed_delayed (X := Z) hb (lengthOne 𝒩 T) t z).after (𝟙 T) (lengthOne 𝒩 T)
    (by rw [Category.id_comp]; exact 𝒩.le_refl _)
  rwa [Category.id_comp, Category.id_comp] at k

omit [HasFiniteCoproducts C] in
theorem discloseInput_base (t : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    discloseInput (𝒩 := 𝒩) K hb t z ≫ familiesBase ρ _ = z :=
  (isDelayed_delayed (X := Z) hb (lengthOne 𝒩 T) t z).base

omit [HasFiniteCoproducts C] in
theorem comp_pairBottom (z : T ⟶ Z) : z ≫ toUnit Z ≫ lift b b =
    lift (toUnit T ≫ b) (toUnit T ≫ b) := by
  rw [← Category.assoc, toUnit_unique (z ≫ toUnit Z) (toUnit T), comp_lift]

omit [HasFiniteCoproducts C] in
/-- **`z₁ = (t, ⊥)`.** -/
theorem disclose_stageBound (t : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    lift (lengthOne 𝒩 T) (discloseInput (𝒩 := 𝒩) K hb t z) ≫
      stageBound (X := K.A) (D := K.A.product K.A) 𝒩 (discloseMap Z K) (toUnit Z ≫ lift b b) =
        lift t (toUnit T ≫ b) := by
  have h₀ := stageBound_zero (X := K.A) (D := K.A.product K.A) (𝒩 := 𝒩) (discloseMap Z K)
    (toUnit Z ≫ lift b b) (discloseInput (𝒩 := 𝒩) K hb t z)
  rw [discloseInput_base, discloseInput_zero, comp_pairBottom, applyAt_disclose] at h₀
  have h₁ := stageBound_succ (X := K.A) (D := K.A.product K.A) (𝒩 := 𝒩) (discloseMap Z K)
    (toUnit Z ≫ lift b b) (discloseInput (𝒩 := 𝒩) K hb t z) (𝒩.zeroAt T)
  rw [h₀, discloseInput_base, discloseInput_one, applyAt_disclose] at h₁
  exact h₁

omit [HasFiniteCoproducts C] in
/-- **`F_t²(⊥) = (t, t)`.** -/
theorem disclose_iterates (t : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    lift (lengthOne 𝒩 T ≫ 𝒩.succ) (lift t z) ≫
      iterates (X := K.A) (D := K.A.product K.A) 𝒩 (discloseMap Z K) (toUnit Z ≫ lift b b) =
        lift t t := by
  have h₀ := iterates_zero (X := K.A) (D := K.A.product K.A) (𝒩 := 𝒩) (discloseMap Z K)
    (toUnit Z ≫ lift b b) t z
  rw [comp_pairBottom] at h₀
  have h₁ := iterates_succ (X := K.A) (D := K.A.product K.A) (𝒩 := 𝒩) (discloseMap Z K)
    (toUnit Z ≫ lift b b) (𝒩.zeroAt T) t z
  rw [h₀, applyAt_disclose] at h₁
  have h₂ := iterates_succ (X := K.A) (D := K.A.product K.A) (𝒩 := 𝒩) (discloseMap Z K)
    (toUnit Z ≫ lift b b) (lengthOne 𝒩 T) t z
  rw [h₁, applyAt_disclose] at h₂
  exact h₂

/-- **`y(x)₁ = (t, ⊥)`** for `A = Hist F` and `λ = σ_D`. -/
theorem disclose_output (t : T ⟶ K.A.carrier) (z : T ⟶ Z) :
    term (discloseInput (𝒩 := 𝒩) K hb t z ≫ onComplete (feedback
      (prepend Z 𝒩 (M := K.A.product K.A) fun _ a => pairBottom_le K hb a)
        (historyPairMap 𝒩 (X := K.A) (D := K.A.product K.A) (discloseMap Z K)
          (isMonotoneOver_disclose K)))) (lengthOne 𝒩 T) = lift t (toUnit T ≫ b) :=
  (feedback_eq_stageBound _ _ _ _ _).trans (disclose_stageBound K hb t z)

omit [HasFiniteCoproducts C] in
/-- **`Hist F` realizes `F`**, so that Theorem 36.12 applies to this example. -/
theorem disclose_realizes (hN : Overt ρ σ 𝒩.N) :
    RealizesPair (historySup Z hN K) (historySup Z hN ((Admitted.submonad ρ σ).productAlgebra K K))
      (historySup Z hN ((Admitted.submonad ρ σ).productAlgebra K K))
      (historyPairMap 𝒩 (X := K.A) (D := K.A.product K.A) (discloseMap Z K)
        (isMonotoneOver_disclose K)) (discloseMap Z K) := by
  apply historyPairMap_realizes
  have k := historyMap_realizes_algebra Z hN (Admitted.discloseHom K)
  rwa [historySup_product] at k

end Values

/-! ## The case `K = Σ` -/

section Sigma

variable (hbot : σ.Factors (Truth.bot ρ)) (htop : σ.Factors (Truth.top ρ))

/-- **`(⊤, ⊥) < (⊤, ⊤)`** in `Σ × Σ`, over a nondegenerate context. -/
theorem topBottom_lt (hT : ¬ Truth.Degenerate ρ T) :
    let D := (SemidecidableUpper.sigma ρ σ).product (SemidecidableUpper.sigma ρ σ)
    let t := toUnit T ≫ Endpoint.sigmaTop htop
    D.relates (lift t (toUnit T ≫ Endpoint.sigmaBot hbot)) (lift t t) ∧
      ¬ D.relates (lift t t) (lift t (toUnit T ≫ Endpoint.sigmaBot hbot)) := by
  refine ⟨(OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩, fun h => hT ?_⟩
  · rw [lift_fst, lift_fst]
    exact OmegaCat.refl _ _
  · rw [lift_snd, lift_snd]
    exact Endpoint.sigmaTop_isTop htop _
  · have k := ((OmegaCat.product_relates _ _).mp h).2
    rw [lift_snd, lift_snd, Endpoint.sigma_relates] at k
    have k := k (𝟙 T) (by
      rw [Category.assoc, Endpoint.sigmaTop_arrow, Category.id_comp]
      exact Truth.holds_top _)
    rw [Category.assoc, Endpoint.sigmaBot_arrow, Category.id_comp, Truth.holds_bot] at k
    exact k

variable [HasFiniteCoproducts C]

/-- **The second bound can be strict**: for `X = Σ`, `D = Σ × Σ`, `F(p, (u, v)) = (p, u)`,
`A = Hist F`, `λ = σ_D` and `x = (⊥, ⊤, ⊤, …)`,
`y(x)₁ = z₁ = (⊤, ⊥) < (⊤, ⊤) = F_⊤²(⊥)`. -/
theorem second_bound_strict (hT : ¬ Truth.Degenerate ρ T) (z : T ⟶ Z) :
    let K := Admitted.sigmaAlgebra σ ρ
    let D := K.A.product K.A
    let t : T ⟶ K.A.carrier := toUnit T ≫ Endpoint.sigmaTop htop
    let hb := Endpoint.sigmaBot_isBottom (ρ := ρ) hbot
    let x := discloseInput (𝒩 := 𝒩) K hb t z
    let l := prepend Z 𝒩 (M := D) fun _ a => pairBottom_le K hb a
    let A := historyPairMap 𝒩 (X := K.A) (D := D) (discloseMap Z K) (isMonotoneOver_disclose K)
    let z₁ := lift (lengthOne 𝒩 T) x ≫ stageBound (X := K.A) (D := D) 𝒩 (discloseMap Z K)
      (delayPoint l)
    let f₂ := lift (lengthOne 𝒩 T ≫ 𝒩.succ) (lift (term x (lengthOne 𝒩 T)) (x ≫ familiesBase ρ _)) ≫
      iterates (X := K.A) (D := D) 𝒩 (discloseMap Z K) (delayPoint l)
    term (x ≫ onComplete (feedback l A)) (lengthOne 𝒩 T) = z₁ ∧
      z₁ = lift t (toUnit T ≫ Endpoint.sigmaBot hbot) ∧ f₂ = lift t t ∧
        D.relates z₁ f₂ ∧ ¬ D.relates f₂ z₁ := by
  intro K D t hb x l A z₁ f₂
  have e : delayPoint l = toUnit Z ≫ lift (Endpoint.sigmaBot hbot) (Endpoint.sigmaBot hbot) :=
    delayPoint_prepend (D := D) fun _ a => pairBottom_le K hb a
  have h₁ : z₁ = lift t (toUnit T ≫ Endpoint.sigmaBot hbot) :=
    (congrArg (fun d => lift (lengthOne 𝒩 T) x ≫ stageBound (X := K.A) (D := D) 𝒩
      (discloseMap Z K) d) e).trans (disclose_stageBound K hb t z)
  have h₂ : f₂ = lift t t := by
    refine Eq.trans ?_ (disclose_iterates (𝒩 := 𝒩) (b := Endpoint.sigmaBot hbot) K t z)
    change lift _ (lift (term x _) (x ≫ _)) ≫ iterates (X := K.A) (D := D) 𝒩 _ _ = _
    rw [e, discloseInput_one, discloseInput_base]
  have h₃ := topBottom_lt (T := T) hbot htop hT
  exact ⟨(disclose_output K hb t z).trans h₁.symm, h₁, h₂, by rw [h₁, h₂]; exact h₃⟩

end Sigma

end InverseDiagram

/-! ## The example in `Eff` -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject InverseDiagram

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- The algebra `Σ` of `Eff`. -/
abbrev effSigmaAlgebra :
    (Admitted.submonad (truthRepresentation.{0, v} (p := K₁)) semidecidableTruth.{v}).Algebra :=
  Admitted.sigmaAlgebra semidecidableTruth.{v} truthRepresentation.{0, v}

/-- The delay `σ_D` of `D = Σ × Σ` in `Eff`. -/
abbrev discloseDelay {b : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶ effSigmaAlgebra.{v}.A.carrier}
    (hb : ∀ ⦃T⦄ (a : T ⟶ effSigmaAlgebra.{v}.A.carrier),
      effSigmaAlgebra.{v}.A.relates (toUnit T ≫ b) a) :=
  prepend (𝟙_ (RealizabilityObject.{0, v} K₁)) (modelNumerals.{0, v} K₁)
    (M := effSigmaAlgebra.{v}.A.product effSigmaAlgebra.{v}.A)
    fun _ a => pairBottom_le effSigmaAlgebra.{v} hb a

/-- **In `Eff` the second bound of Theorem 36.12 is strict for `X = Σ`, `D = Σ × Σ`,
`F(p, (u, v)) = (p, u)`**: there is an input `x` with `y(x)₁ < F_{x_∞}²(⊥)`, where `y` is the
solution of `y = Hist F(x, σ_D(y))`. -/
theorem second_bound_strict_eff :
    ∃ (b : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶ effSigmaAlgebra.{v}.A.carrier)
      (hb : ∀ ⦃T⦄ (a : T ⟶ effSigmaAlgebra.{v}.A.carrier),
        effSigmaAlgebra.{v}.A.relates (toUnit T ≫ b) a)
      (x : 𝟙_ (RealizabilityObject.{0, v} K₁) ⟶
        Complete (𝟙_ _) (modelNumerals.{0, v} K₁) effSigmaAlgebra.{v}.A),
      let D := effSigmaAlgebra.{v}.A.product effSigmaAlgebra.{v}.A
      let F := discloseMap (𝟙_ _) effSigmaAlgebra.{v}
      let A := historyPairMap (modelNumerals.{0, v} K₁) (X := effSigmaAlgebra.{v}.A) (D := D)
        F (isMonotoneOver_disclose effSigmaAlgebra.{v})
      let y₁ := term (x ≫ onComplete (feedback (discloseDelay hb) A))
        (lengthOne (modelNumerals.{0, v} K₁) (𝟙_ _))
      let f₂ := lift (lengthOne (modelNumerals.{0, v} K₁) (𝟙_ _) ≫ (modelNumerals.{0, v} K₁).succ)
          (lift (term x (lengthOne (modelNumerals.{0, v} K₁) (𝟙_ _)))
            (x ≫ familiesBase truthRepresentation _)) ≫
        iterates (X := effSigmaAlgebra.{v}.A) (D := D) (modelNumerals.{0, v} K₁) F
          (delayPoint (discloseDelay hb))
      D.relates y₁ f₂ ∧ ¬ D.relates f₂ y₁ := by
  have hM := NativeComparison.modelPrinciples.{v}
  have hbot := hM.bot_mem
  have htop := Two.sigma_factors_top hM.dominance
  have h := second_bound_strict (𝒩 := modelNumerals.{0, v} K₁) hbot htop
    not_degenerate_tensorUnit.{0, v} (𝟙 _)
  refine ⟨Endpoint.sigmaBot hbot, Endpoint.sigmaBot_isBottom hbot,
    discloseInput (𝒩 := modelNumerals.{0, v} K₁) effSigmaAlgebra.{v}
      (Endpoint.sigmaBot_isBottom hbot) (toUnit _ ≫ Endpoint.sigmaTop htop) (𝟙 _), ?_⟩
  exact ⟨by rw [h.1]; exact h.2.2.2.1, by rw [h.1]; exact h.2.2.2.2⟩

end Relative

end EffectiveDomainTheory
