import EffectiveDomainTheory.DomainTheory.ApproximableMaps
import EffectiveDomainTheory.DomainTheory.RoundedTraces
import EffectiveDomainTheory.DomainTheory.TwoSpectra
import EffectiveDomainTheory.PartialFunctions.IntrinsicInformation
import EffectiveDomainTheory.PartialFunctions.PointsObservations
import EffectiveDomainTheory.Semidecidability.Compactness

/-!
# The observations of `F K`, on all ideals (§36, before Lemma 36.8)

The semantic completion `F K` of a poset `K` is the domain of all ideals of `K`, with the
observations of its algebraic presentation. We read them on `Idl K` itself
(`AbstractBasis.idealObs`). An upper predicate `U` of ideals is an observation when

  `U(I) ⇔ ∃ b ∈ I. U(↓b)`  and  `b ↦ U(↓b)` is `Σ`-valued

(`AbstractBasis.factors_idealObs_iff`): it is the union of the principal tests `b ∈ I`, with the
`Σ`-weights `U(↓b)`.

An observation structure contains the union of two of its members when `N` is overt
(`IsObservation.sup`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ J : C}

namespace AbstractBasis

variable (σ) (K : OmegaCat ρ)

/-- **The observations of `F K`**, as a family of upper predicates on `Idl K`. -/
def idealObs : Subobject (Upper.obj (Ideal.obj K)).carrier :=
  pull (Upper.comap (algebraic ρ K).incl) ((algebraic ρ K).obs σ)

theorem idealObs_isObservation (hD : IsDominance ρ σ) :
    IsObservationStructure σ (Ideal.obj K) (idealObs σ K) := by
  have h := ((algebraic ρ K).obs_isObservation hD).comap (algebraic ρ K).incl
  have e : globalFamily (idealObs σ K) =
      pull (Upper.comap (algebraic ρ K).incl ▷ 𝟙_ C) (globalFamily ((algebraic ρ K).obs σ)) := by
    refine Matrix.eq_of_pairs fun T U j => ?_
    simp only [globalFamily, idealObs, holds_pull, lift_fst, lift_whiskerRight]
  rw [IsObservationStructure, e]
  exact h

variable {σ K}

/-- Every ideal of `K` is rounded. -/
def roundIdeal (I : T ⟶ (Ideal.obj K).carrier) : T ⟶ (algebraic ρ K).rounded.carrier :=
  (algebraic ρ K).locus.factorThru I (by rw [algebraic_locus]; exact holds_top _)

@[reassoc (attr := simp)] theorem roundIdeal_incl (I : T ⟶ (Ideal.obj K).carrier) :
    roundIdeal I ≫ (algebraic ρ K).locus.arrow = I := Subobject.factorThru_arrow ..

theorem mem_comap_incl (U : T ⟶ (Upper.obj (Ideal.obj K)).carrier)
    (I : S ⟶ (algebraic ρ K).rounded.carrier) (e : S ⟶ T) :
    Upper.Mem (algebraic ρ K).rounded I (e ≫ U ≫ Upper.comap (algebraic ρ K).incl) ↔
      Upper.Mem (Ideal.obj K) (I ≫ (algebraic ρ K).locus.arrow) (e ≫ U) := by
  rw [← Category.assoc, Upper.mem_comap]
  rfl

theorem mem_comap_trace (U : T ⟶ (Upper.obj (Ideal.obj K)).carrier) (b : S ⟶ K.carrier)
    (e : S ⟶ T) : Upper.Mem K b
      (e ≫ (U ≫ Upper.comap (algebraic ρ K).incl) ≫ (algebraic ρ K).traceMap.arrow) ↔
        Upper.Mem (Ideal.obj K) (b ≫ (Ideal.yoneda K).arrow) (e ≫ U) := by
  rw [← Category.assoc]
  refine ((algebraic ρ K).mem_traceMap b _).trans ?_
  rw [← Category.assoc, Upper.mem_comap]
  refine iff_of_eq (congrArg (Upper.Mem (Ideal.obj K) · _) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (b ≫ ·)
    (congrArg OmegaFunctor.arrow (algebraic ρ K).basic_incl))

/-- **An observation of `F K` is the union of its principal tests, with `Σ`-valued weights.** -/
theorem factors_idealObs_iff (U : T ⟶ (Upper.obj (Ideal.obj K)).carrier) :
    (idealObs σ K).Factors U ↔
      Admissible ρ σ (pull (lift (fst K.carrier T ≫ (Ideal.yoneda K).arrow) (snd _ _ ≫ U))
        (Upper.family (Ideal.obj K))) ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (I : S ⟶ (Ideal.obj K).carrier),
        Upper.Mem (Ideal.obj K) I (e ≫ U) ↔ Locally S fun V d => ∃ b : V ⟶ K.carrier,
          Ideal.Mem K b (d ≫ I) ∧
            Upper.Mem (Ideal.obj K) (b ≫ (Ideal.yoneda K).arrow) (d ≫ e ≫ U) := by
  let U' := U ≫ Upper.comap (algebraic ρ K).incl
  let S' := U' ≫ (algebraic ρ K).traceMap.arrow
  have hS : ∀ {S V : C} (d : V ⟶ S) (e : S ⟶ T) (b : V ⟶ K.carrier), Upper.Mem K b (d ≫ e ≫ S') ↔
      Upper.Mem (Ideal.obj K) (b ≫ (Ideal.yoneda K).arrow) (d ≫ e ≫ U) := by
    intro S V d e b
    have k := mem_comap_trace U b (d ≫ e)
    rw [Category.assoc d e, Category.assoc d e] at k
    exact k
  have hext : ∀ {S : C} (e : S ⟶ T) (I : S ⟶ (algebraic ρ K).rounded.carrier),
      Upper.Mem (algebraic ρ K).rounded I (e ≫ S' ≫ (algebraic ρ K).extensionMap.arrow) ↔
        Locally S fun V d => ∃ b : V ⟶ K.carrier,
          Ideal.Mem K b (d ≫ I ≫ (algebraic ρ K).locus.arrow) ∧
            Upper.Mem (Ideal.obj K) (b ≫ (Ideal.yoneda K).arrow) (d ≫ e ≫ U) := by
    intro S e I
    rw [← Category.assoc, mem_extensionMap]
    refine iff_of_eq (congrArg (Locally S) ?_)
    funext V d
    refine propext (exists_congr fun b => and_congr (iff_of_eq (congrArg (Ideal.Mem K b)
      (Category.assoc _ _ _))) (hS d e b))
  have hadm : Admissible ρ σ (pull (lift (fst K.carrier T ≫ (Ideal.yoneda K).arrow) (snd _ _ ≫ U))
      (Upper.family (Ideal.obj K))) ↔ (SemidecidableUpper.uppers σ K).Factors S' := by
    rw [← SemidecidableUpper.admissible_changeParam_iff]
    refine iff_of_eq (congrArg (Admissible ρ σ) (eq_of_holds fun V z => ?_))
    obtain ⟨b, e, rfl⟩ : ∃ (b : V ⟶ K.carrier) (e : V ⟶ T), z = lift b e :=
      ⟨z ≫ fst K.carrier T, z ≫ snd K.carrier T, (lift_comp_fst_snd z).symm⟩
    rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
    refine Iff.trans ?_ (Family.holds_changeParam ..).symm
    exact (mem_comap_trace U b e).symm
  have hobs := (algebraic ρ K).factors_obs_iff (σ := σ) U'
  rw [idealObs, holds_pull, hobs, hadm, and_comm]
  refine and_congr_right fun _ => ⟨fun hs S e I => ?_, fun h => ?_⟩
  · have hU := (algebraic ρ K).traceMap_extensionMap ((Upper.factors_scottLocus _).mpr hs)
    have h₁ := hext e (roundIdeal I)
    have h₂ : S' ≫ (algebraic ρ K).extensionMap.arrow = U' := (Category.assoc _ _ _).trans hU
    rw [h₂, mem_comap_incl, roundIdeal_incl] at h₁
    exact h₁
  · have hU : S' ≫ (algebraic ρ K).extensionMap.arrow = U' := Upper.ext _ fun S e I => by
      rw [hext, mem_comap_incl]
      exact (h e _).symm
    rw [← hU]
    exact (Upper.factors_scottLocus _).mp ((algebraic ρ K).scottLocus_extensionMap S')

end AbstractBasis

/-- **An observation structure contains the union of two of its members.** The union is the overt
union over `N` of the family with `U` at `0` and `V` at the positive numerals. -/
theorem IsObservation.sup {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hN : Overt ρ σ 𝒩.N)
    (hR : IsRosolini ρ σ 𝒩)
    {P : OmegaCat ρ} {O : Subobject ((Upper.obj P).carrier ⊗ J)} (h : IsObservation σ P O)
    (j : T ⟶ J) {U V W : T ⟶ (Upper.obj P).carrier} (hU : Family.Holds O U j)
    (hV : Family.Holds O V j) (h₁ : (Upper.obj P).relates U W) (h₂ : (Upper.obj P).relates V W)
    (hc : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ P.carrier), Upper.Mem P p (e ≫ W) → ∀ R : Subobject S,
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), Upper.Mem P (d ≫ p) (d ≫ e ≫ U) → R.Factors d) →
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), Upper.Mem P (d ≫ p) (d ≫ e ≫ V) → R.Factors d) →
        R.Factors (𝟙 S)) : Family.Holds O W j := by
  have hdec : Truth.IsDecidable ρ (pull (lift (fst 𝒩.N T) (𝒩.zeroAt (𝒩.N ⊗ T))) (graph (𝟙 𝒩.N))) :=
    (𝒩.isDecidable_graph (ρ := ρ)).pull _
  let k : 𝒩.N ⊗ T ⟶ (Upper.obj P).carrier := Truth.cond hdec (snd _ _ ≫ U) (snd _ _ ≫ V)
  have hk0 : ∀ {S : C} (m : S ⟶ 𝒩.N) (e : S ⟶ T), m = 𝒩.zeroAt S → lift m e ≫ k = e ≫ U := by
    intro S m e hm
    rw [Truth.cond_pos _ _ _ (by
      rw [holds_pull, comp_lift, lift_fst, 𝒩.comp_zeroAt, factors_graph_id]; exact hm),
      lift_snd_assoc]
  have hk1 : ∀ {S : C} (m : S ⟶ 𝒩.N) (e : S ⟶ T), (Truth.neg ρ (pull (lift (fst 𝒩.N T)
      (𝒩.zeroAt (𝒩.N ⊗ T))) (graph (𝟙 𝒩.N)))).Factors (lift m e) → lift m e ≫ k = e ≫ V := by
    intro S m e hm
    rw [Truth.cond_neg _ _ _ hm, lift_snd_assoc]
  have hS : ∀ ⦃S : C⦄ (e : S ⟶ T) (X : S ⟶ (Upper.obj P).carrier),
      Family.Holds (Family.imageOver k ⊤) X e → Family.Holds O X (e ≫ j) := by
    intro S e X hX
    obtain ⟨S', q, hq, m, hm, -⟩ := (Family.holds_imageOver ..).mp hX
    have := hq
    refine holds_of_cover q ?_
    rw [comp_lift, ← hm]
    refine hdec.by_cases (lift m (q ≫ e)) (fun S'' d hd => ?_) (fun S'' d hd => ?_)
    · have hm0 : d ≫ m = 𝒩.zeroAt S'' := by
        rwa [holds_pull, Category.assoc, comp_lift, comp_lift, lift_fst, 𝒩.comp_zeroAt,
          𝒩.comp_zeroAt, factors_graph_id] at hd
      have k' := Family.reindex (d ≫ q ≫ e) hU
      have e₁ : d ≫ lift m (q ≫ e) ≫ k = (d ≫ q ≫ e) ≫ U := by
        rw [← Category.assoc, comp_lift, hk0 _ _ hm0]
      rw [comp_lift, e₁]
      simpa only [Category.assoc] using k'
    · have k' := Family.reindex (d ≫ q ≫ e) hV
      rw [comp_lift] at hd
      have e₁ : d ≫ lift m (q ≫ e) ≫ k = (d ≫ q ≫ e) ≫ V := by
        rw [← Category.assoc, comp_lift, hk1 _ _ hd]
      rw [comp_lift, e₁]
      simpa only [Category.assoc] using k'
  have ho : OvertFamily ρ σ (Family.imageOver k ⊤) := OvertFamily.imageOver k
    (OvertFamily.of_admissible hD hN hR.admissible_top)
  have hW : Upper.union P (Family.imageOver k ⊤) = W := by
    refine Upper.ext P fun S e p => ?_
    rw [Upper.mem_union_imageOver]
    constructor
    · rintro ⟨S', q, hq, m, -, hm⟩
      have := hq
      have hle : ∀ {V' : C} (c : V' ⟶ S'), Upper.Mem P (c ≫ q ≫ p) (c ≫ lift m (q ≫ e) ≫ k) :=
        fun c => Family.reindex c hm
      have key : (Upper.family P).Factors (lift (q ≫ p) (q ≫ e ≫ W)) := by
        refine hdec.by_cases (lift m (q ≫ e)) (fun S'' d hd => ?_) (fun S'' d hd => ?_)
        · have hm0 : d ≫ m = 𝒩.zeroAt S'' := by
            rwa [holds_pull, Category.assoc, comp_lift, comp_lift, lift_fst, 𝒩.comp_zeroAt,
              𝒩.comp_zeroAt, factors_graph_id] at hd
          have e₁ : d ≫ lift m (q ≫ e) ≫ k = (d ≫ q ≫ e) ≫ U := by
            rw [← Category.assoc, comp_lift, hk0 _ _ hm0]
          have h₃ := hle d
          rw [e₁] at h₃
          have h₄ := (Upper.relates_iff P U W).mp h₁ (d ≫ q ≫ e) _ h₃
          rw [comp_lift]
          simpa only [Category.assoc] using h₄
        · rw [comp_lift] at hd
          have e₁ : d ≫ lift m (q ≫ e) ≫ k = (d ≫ q ≫ e) ≫ V := by
            rw [← Category.assoc, comp_lift, hk1 _ _ hd]
          have h₃ := hle d
          rw [e₁] at h₃
          have h₄ := (Upper.relates_iff P V W).mp h₂ (d ≫ q ≫ e) _ h₃
          rw [comp_lift]
          simpa only [Category.assoc] using h₄
      refine holds_of_cover q ?_
      rwa [comp_lift]
    · intro hp
      let R' : Subobject S := pull (lift p (e ≫ Upper.union P (Family.imageOver k ⊤)))
        (Upper.family P)
      have hR' : ∀ {V' : C} (d : V' ⟶ S), R'.Factors d ↔ Locally V' (fun X c => ∃ a : X ⟶ 𝒩.N,
          Family.Holds (⊤ : Subobject (𝒩.N ⊗ T)) a (c ≫ d ≫ e) ∧
            Upper.Mem P (c ≫ d ≫ p) (lift a (c ≫ d ≫ e) ≫ k)) := by
        intro V' d
        rw [← Upper.mem_union_imageOver, holds_pull, comp_lift, Category.assoc]
      have key := hc e p hp R' (fun S' d hd => (hR' d).mpr (Locally.here ⟨𝒩.zeroAt S',
          holds_top _, by
            rw [hk0 _ _ rfl, Category.id_comp, Category.id_comp, Category.assoc]; exact hd⟩))
        (fun S' d hd => (hR' d).mpr (Locally.here ⟨𝒩.zeroAt S' ≫ 𝒩.succ, holds_top _, by
          rw [hk1 _ _ ((Truth.holds_neg ..).mpr fun X c hcx => ?_), Category.id_comp,
            Category.id_comp, Category.assoc]
          · exact hd
          · rw [holds_pull, comp_lift, comp_lift, lift_fst, 𝒩.comp_zeroAt, factors_graph_id,
              ← Category.assoc, 𝒩.comp_zeroAt] at hcx
            exact 𝒩.degenerate_of_zero_eq_succ ρ hcx.symm⟩))
      have k' := (hR' (𝟙 S)).mp key
      simpa only [Category.id_comp, Category.comp_id] using k'
  rw [← hW]
  exact h.union j _ hS ho

end EffectiveDomainTheory
