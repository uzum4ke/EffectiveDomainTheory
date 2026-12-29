import EffectiveDomainTheory.PartialFunctions.Guarded.TimedExtension
import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixObservations

/-!
# Effectivity and algebra structure of the prefix maps (§36.4, Theorem 36.11)

Let `A : Hist X → Hist Y` be a causal map between computation objects and `Â` its extension to the
semantic completions.

* `NumeralObject.prefixObservations_iff`: the observations of `C_n(F K)`, carried over from the
  basis `C_n K`, are the upper predicates which are `Σ`-classified on finite prefixes and have
  finite witnesses.
* `ComputationBasis.HasEffectivePrefixes`: the prefix maps of a causal map are effective for the
  bases of finite prefixes, that is, inverse images of observations are observations, internally in
  the length and in parameters.
* `ComputationBasis.timedExtension_hasEffectivePrefixes`: **the prefix maps of `Â` are effective**.
* `ComputationBasis.basicPrefix_le_sup`: a basic prefix below the supremum of an admitted ideal of
  prefixes lies below a member.
* `ComputationBasis.outputs_preservesSup`: **each `A_n : C_n X → C_n Y` preserves the suprema of
  admitted ideals**, with parameters, and `ComputationBasis.outputsHom`: it is a morphism of
  `J`-algebras for the prefix algebras of Lemma 36.8.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis OmegaFunctor
open NumeralObject InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z Γ : C} {𝒩 : NumeralObject C}

/-! ## The observations of prefixes -/

namespace NumeralObject

variable {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier} (sep : K.IsSeparated)
  (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)

/-- The principal ideal of a finite prefix `g` corresponds to `ĝ`. -/
theorem yoneda_idealPrefix (g : T ⟶ 𝒩.Prefix K) :
    (g ≫ (Ideal.yoneda (𝒩.prefixOrder K)).arrow) ≫ idealPrefix sep hb = finitePrefix g := by
  rw [← mapPrefix_yoneda_prefixIdeal (𝒩 := 𝒩) hb]
  have k := prefixIdeal_idealPrefix (𝒩 := 𝒩) sep hb
  simp only [Category.assoc]
  exact congrArg (g ≫ ·) ((congrArg (𝒩.mapPrefixArrow (Ideal.yoneda K) ≫ ·) k).trans
    (Category.comp_id _))

/-- The finite prefixes of length `n` in `U`, in the variables `g` and the context. -/
def finiteTrace (U : T ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : T ⟶ 𝒩.N) : Subobject (𝒩.Prefix K ⊗ T) :=
  pull (lift (fst _ _ ≫ 𝒩.len K) (snd _ _ ≫ n)) (graph (𝟙 𝒩.N)) ⊓
    pull (lift (finitePrefix (fst _ _)) (snd _ _ ≫ U)) (Upper.family (𝒩.prefixOrder (Ideal.obj K)))

theorem holds_finiteTrace (U : T ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : T ⟶ 𝒩.N)
    (g : S ⟶ 𝒩.Prefix K) (e : S ⟶ T) : (finiteTrace U n).Factors (lift g e) ↔
      g ≫ 𝒩.len K = e ≫ n ∧
        Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) (finitePrefix g) (e ≫ U) := by
  rw [finiteTrace, holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, factors_graph_id,
    lift_fst_assoc, lift_snd_assoc, lift_snd_assoc, finitePrefix, lift_fst_assoc]

/-- **The observations of `C_n(F K)`** are `Σ`-classified on finite prefixes and have finite
witnesses. -/
theorem prefixObservations_iff (U : T ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : T ⟶ 𝒩.N) :
    Family.Holds (prefixObservations σ sep hb) U n ↔
      Admissible ρ σ (finiteTrace U n) ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix (Ideal.obj K)),
        w ≫ 𝒩.len _ = e ≫ n → Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) w (e ≫ U) →
          Locally S fun V d => ∃ g : V ⟶ 𝒩.Prefix K,
            (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (d ≫ w) ∧
              Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) (finitePrefix g) (d ≫ e ≫ U) := by
  have mem : ∀ {V : C} (e : V ⟶ T) (g : V ⟶ 𝒩.Prefix K),
      Upper.Mem (Ideal.obj (𝒩.prefixOrder K)) (g ≫ (Ideal.yoneda (𝒩.prefixOrder K)).arrow)
        (e ≫ lift U n ≫ carried sep hb) ↔ g ≫ 𝒩.len K = e ≫ n ∧
          Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) (finitePrefix g) (e ≫ U) := fun e g => by
    rw [mem_comp_carried, yoneda_idealLen, yoneda_idealPrefix]
  rw [holds_prefixObservations, factors_idealObs_iff]
  refine and_congr ?_ ?_
  · refine iff_of_eq (congrArg (Admissible ρ σ) (eq_of_holds fun V x => ?_))
    obtain ⟨g, e, rfl⟩ : ∃ (g : V ⟶ 𝒩.Prefix K) (e : V ⟶ T), x = lift g e :=
      ⟨x ≫ fst (𝒩.Prefix K) T, x ≫ snd (𝒩.Prefix K) T, by
        rw [← comp_lift, lift_fst_snd]
        exact (Category.comp_id x).symm⟩
    refine Iff.trans ?_ ((mem e g).trans (holds_finiteTrace U n g e).symm)
    exact factors_yonedaTest (B := 𝒩.prefixOrder K) _ g e
  · constructor
    · intro h S e w hw hU
      have e₁ : (w ≫ prefixIdeal hb) ≫ idealPrefix sep hb = w := by
        have k := congrArg (w ≫ ·) (prefixIdeal_idealPrefix (𝒩 := 𝒩) sep hb)
        exact (Category.assoc ..).trans (k.trans (Category.comp_id w))
      have k := (h e (w ≫ prefixIdeal hb)).mp ((mem_comp_carried sep hb e _ U n).mpr
        ⟨by rw [prefixIdeal_len, hw], by rwa [e₁]⟩)
      refine k.map fun V d ⟨g, hg, hU'⟩ => ⟨g, ?_, ?_⟩
      · rw [finitePrefix_iff_mem hb, Category.assoc]
        exact hg
      · rw [← Category.assoc, mem] at hU'
        rw [← Category.assoc]
        exact hU'.2
    · intro h S e I
      rw [mem_comp_carried]
      constructor
      · rintro ⟨hl, hU⟩
        refine (h e _ ?_ hU).map fun V d ⟨g, hg, hU'⟩ => ⟨g, ?_, ?_⟩
        · rw [Category.assoc, idealPrefix_len, hl]
        · rw [finitePrefix_iff_mem hb] at hg
          have k := congrArg ((d ≫ I) ≫ ·) (idealPrefix_prefixIdeal (𝒩 := 𝒩) sep hb)
          simp only [Category.assoc] at k hg
          exact (iff_of_eq (congrArg (Ideal.Mem _ g) (k.trans
            (congrArg (d ≫ ·) (Category.comp_id I))))).mp hg
        · rw [← Category.assoc, mem]
          refine ⟨?_, by rwa [Category.assoc]⟩
          have k := ((finitePrefix_relates g _).mp hg).1
          rw [k, Category.assoc, Category.assoc, idealPrefix_len, hl, Category.assoc]
      · rintro ⟨V, d, hd, g, hg, hU⟩
        have := hd
        rw [← Category.assoc, mem] at hU
        have hl : d ≫ I ≫ idealLen 𝒩 K = d ≫ e ≫ n := by
          have k := len_of_mem hg
          rw [Category.assoc] at k
          rw [← k, hU.1, Category.assoc]
        refine ⟨(cancel_epi d).mp hl, ?_⟩
        have hg' : (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g)
            (d ≫ I ≫ idealPrefix sep hb) := by
          rw [finitePrefix_iff_mem hb]
          have k := congrArg ((d ≫ I) ≫ ·) (idealPrefix_prefixIdeal (𝒩 := 𝒩) sep hb)
          simp only [Category.assoc] at k
          refine (iff_of_eq (congrArg (Ideal.Mem _ g) ?_)).mpr hg
          simp only [Category.assoc]
          exact k.trans (congrArg (d ≫ ·) (Category.comp_id I))
        have hU₂ : Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) (finitePrefix g) (d ≫ e ≫ U) := by
          rw [← Category.assoc]
          exact hU.2
        have k := Upper.upper _ hg' hU₂
        have k' : (Upper.family (𝒩.prefixOrder (Ideal.obj K))).Factors
            (d ≫ lift (I ≫ idealPrefix sep hb) (e ≫ U)) := by
          rw [comp_lift]
          exact k
        exact holds_of_cover d k'

end NumeralObject

/-! ## Effectivity of the prefix maps -/

namespace ComputationBasis

section Effective

variable {X Y : OmegaCat ρ} (β : ComputationBasis σ 𝒩 X) (γ : ComputationBasis σ 𝒩 Y)

/-- **The prefix maps `B_n : C_n X^all → C_n Y^all` are effective** for the bases of finite
prefixes: the inverse image of an observation of `C_n Y^all` is an observation of `C_n X^all`,
internally in `n` and in parameters. -/
def HasEffectivePrefixes (B : Causal Z 𝒩 β.all γ.all) : Prop :=
  ∀ ⦃T : C⦄ (U : T ⟶ 𝒩.PrefixUpper γ.all) (n : T ⟶ 𝒩.N) (z : T ⟶ Z),
    Family.Holds (prefixObservations σ γ.data.separated γ.least_le) U n →
      ∃ V : T ⟶ 𝒩.PrefixUpper β.all,
        Family.Holds (prefixObservations σ β.data.separated β.least_le) V n ∧
          ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix β.all),
            Upper.Mem (𝒩.prefixOrder β.all) w (e ≫ V) ↔
              Upper.Mem (𝒩.prefixOrder γ.all) (outputs B w (e ≫ z)) (e ≫ U)

variable (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]

/-- **Theorem 36.11: the prefix maps of `Â` are effective** for the bases of finite prefixes. -/
theorem timedExtension_hasEffectivePrefixes (A : Causal Z 𝒩 X Y) :
    HasEffectivePrefixes β γ (β.timedExtension γ hM A) := by
  intro T U n z hU
  obtain ⟨hσ, hw⟩ := (prefixObservations_iff _ _ U n).mp hU
  have scott := β.timedExtension_hasScottPrefixes γ hM A
  let F : Subobject (𝒩.Prefix β.all ⊗ T) :=
    pull (lift (outputs (β.timedExtension γ hM A) (fst (𝒩.Prefix β.all) T) (snd _ _ ≫ z))
      (snd _ _ ≫ U)) (Upper.family (𝒩.prefixOrder γ.all))
  have hF : ∀ {V : C} (w : V ⟶ 𝒩.Prefix β.all) (e : V ⟶ T), F.Factors (lift w e) ↔
      Upper.Mem (𝒩.prefixOrder γ.all) (outputs (β.timedExtension γ hM A) w (e ≫ z)) (e ≫ U) :=
    fun w e => by
      rw [holds_pull, comp_lift, comp_outputs, lift_fst, lift_snd_assoc, lift_snd_assoc]
  have up : Upper.IsUpper (𝒩.prefixOrder β.all) F := fun V e w w' h k =>
    (hF w' e).mpr (Upper.upper _ (scott.mono _ h) ((hF w e).mp k))
  have mem : ∀ {S : C} (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix β.all),
      Upper.Mem (𝒩.prefixOrder β.all) w (e ≫ Upper.encode (𝒩.prefixOrder β.all) F up) ↔
        Upper.Mem (𝒩.prefixOrder γ.all) (outputs (β.timedExtension γ hM A) w (e ≫ z))
          (e ≫ U) := fun e w =>
    (Upper.mem_encode (𝒩.prefixOrder β.all) F up w e).trans (hF w e)
  have basic_le : ∀ {S : C} (h : S ⟶ 𝒩.Prefix γ.gens) (g : S ⟶ 𝒩.Prefix β.gens) (y : S ⟶ Z),
      (𝒩.prefixOrder γ.all).relates (finitePrefix h)
        (outputs (β.timedExtension γ hM A) (finitePrefix g) y) ↔
      (𝒩.prefixOrder Y).relates (h ≫ 𝒩.mapPrefixArrow γ.basic)
        (outputs A (g ≫ 𝒩.mapPrefixArrow β.basic) y) := fun h g y => by
    rw [← β.basicPrefix_incl g, outputs_timedExtension, finitePrefix_incl_relates]
  refine ⟨Upper.encode (𝒩.prefixOrder β.all) F up, (prefixObservations_iff _ _ _ n).mpr
    ⟨?_, fun S e w hl h => ?_⟩, fun S e w => mem e w⟩
  · -- classification on finite prefixes, by overtness of the finite prefixes of the output
    refine admissible_of_holds_iff ((isSemidecidableBasis_prefixOrder hM γ.data).overt _
      (pull (lift (fst _ _) (outputs A (snd _ _ ≫ fst (𝒩.Prefix β.gens) T ≫
          𝒩.mapPrefixArrow β.basic) (snd _ _ ≫ snd _ _ ≫ z))) γ.basicBelow ⊓
        pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (finiteTrace U n))
      (admissible_inf hM.dominance (admissible_pullback ρ σ _ (γ.basicBelow_admissible hM))
        (admissible_pullback ρ σ _ hσ))) fun V x => ?_
    obtain ⟨g, e, rfl⟩ : ∃ (g : V ⟶ 𝒩.Prefix β.gens) (e : V ⟶ T), x = lift g e :=
      ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [holds_finiteTrace, mem]
    refine (holds_existsOn ..).trans ?_
    have c : ∀ {S : C} (d : S ⟶ V) (h : S ⟶ 𝒩.Prefix γ.gens),
        (pull (lift (fst _ _) (outputs A (snd _ _ ≫ fst (𝒩.Prefix β.gens) T ≫
            𝒩.mapPrefixArrow β.basic) (snd _ _ ≫ snd _ _ ≫ z))) γ.basicBelow ⊓
          pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (finiteTrace U n)).Factors
            (lift h (d ≫ lift g e)) ↔
        ((𝒩.prefixOrder Y).relates (h ≫ 𝒩.mapPrefixArrow γ.basic)
          (outputs A ((d ≫ g) ≫ 𝒩.mapPrefixArrow β.basic) ((d ≫ e) ≫ z)) ∧
            h ≫ 𝒩.len γ.gens = (d ≫ e) ≫ n ∧
              Upper.Mem (𝒩.prefixOrder γ.all) (finitePrefix h) ((d ≫ e) ≫ U)) := fun d h => by
      rw [holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, comp_lift, comp_outputs,
        lift_fst]
      simp only [lift_fst_assoc, lift_snd_assoc, lift_snd]
      rw [holds_basicBelow, holds_finiteTrace]
    constructor
    · rintro ⟨S, d, hd, h, k⟩
      have := hd
      obtain ⟨h₁, h₂, h₃⟩ := (c d h).mp k
      rw [← basic_le] at h₁
      have l := ((𝒩.prefixOrder_relates _ _ _).mp h₁).1
      rw [finitePrefix_len, outputs_len, finitePrefix_len, h₂, Category.assoc, Category.assoc] at l
      refine ⟨((cancel_epi d).mp l).symm, ?_⟩
      have k₁ := Upper.upper _ h₁ h₃
      have k₂ : (Upper.family (𝒩.prefixOrder γ.all)).Factors (d ≫ lift
          (outputs (β.timedExtension γ hM A) (finitePrefix g) (e ≫ z)) (e ≫ U)) := by
        rw [comp_lift, comp_outputs]
        simpa only [finitePrefix, Category.assoc] using k₁
      exact holds_of_cover d k₂
    · rintro ⟨hl, k⟩
      refine (hw e _ (by rw [outputs_len, finitePrefix_len, hl]) k).map fun S d ⟨h, h₁, h₂⟩ =>
        ⟨h, (c d h).mpr ⟨?_, ?_, by rwa [Category.assoc]⟩⟩
      · rw [← basic_le]
        rw [comp_outputs] at h₁
        simpa only [finitePrefix, Category.assoc] using h₁
      · have l := ((𝒩.prefixOrder_relates _ _ _).mp h₁).1
        rw [finitePrefix_len, comp_outputs, outputs_len, ← Category.assoc, finitePrefix_len,
          Category.assoc, hl] at l
        rw [l, Category.assoc]
  · -- finite witnesses
    rw [mem] at h
    refine (hw e _ (by rw [outputs_len, hl]) h).bind fun V d ⟨q, hq, hU'⟩ => ?_
    rw [comp_outputs, finite_le_timedExtension] at hq
    refine hq.map fun V' d' ⟨g, hg, k⟩ => ⟨g, by rwa [Category.assoc], ?_⟩
    rw [← basic_le] at k
    rw [← Category.assoc _ e]
    refine (mem ((d' ≫ d) ≫ e) (finitePrefix g)).mpr ?_
    have k₁ : Upper.Mem (𝒩.prefixOrder γ.all) (d' ≫ finitePrefix q) (d' ≫ d ≫ e ≫ U) := by
      have k := holds_precomp hU' d'
      rwa [comp_lift] at k
    have k₂ := Upper.upper _ k (by simpa only [finitePrefix, Category.assoc] using k₁)
    simpa only [Category.assoc] using k₂

end Effective

/-! ## The prefix maps are algebra morphisms -/

section AlgebraMorphism

variable {X' Y' : (Admitted.submonad ρ σ).Algebra} (β : ComputationBasis σ 𝒩 X'.A)
  (γ : ComputationBasis σ 𝒩 Y'.A) (hM : ModelPrinciples ρ σ 𝒩)

include hM in
/-- **Basic prefixes are compact**: a basic prefix below the supremum of an admitted ideal of
prefixes lies below a member of the ideal. -/
theorem basicPrefix_le_sup (g : T ⟶ 𝒩.Prefix β.gens)
    (I : T ⟶ ((Admitted.submonad ρ σ).obj (𝒩.prefixOrder X'.A)).carrier) :
    (𝒩.prefixOrder X'.A).relates (g ≫ 𝒩.mapPrefixArrow β.basic) (I ≫ prefixSupArrow X') ↔
      Locally T fun S e => ∃ w : S ⟶ 𝒩.Prefix X'.A,
        (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder X'.A) w (e ≫ I) ∧
          (𝒩.prefixOrder X'.A).relates ((e ≫ g) ≫ 𝒩.mapPrefixArrow β.basic) w := by
  let θ := β.prefixIso hM
  let D := Admitted.submonad ρ σ
  constructor
  · intro h
    let J : T ⟶ (D.obj (𝒩.prefixOrder β.gens)).carrier :=
      (I ≫ (D.map θ.hom).arrow) ≫ (D.mult (𝒩.prefixOrder β.gens)).arrow
    have hJ : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix β.gens),
        D.Mem (𝒩.prefixOrder β.gens) g (e ≫ J) ↔ Locally S fun V d =>
          ∃ w : V ⟶ 𝒩.Prefix X'.A, D.Mem (𝒩.prefixOrder X'.A) w (d ≫ e ≫ I) ∧
            (𝒩.prefixOrder X'.A).relates ((d ≫ g) ≫ 𝒩.mapPrefixArrow β.basic) w := by
      intro S e g
      have k := D.mem_mult (𝒩.prefixOrder β.gens) (e ≫ I ≫ (D.map θ.hom).arrow) g
      simp only [Category.assoc] at k
      have e₀ : e ≫ J = e ≫ I ≫ (D.map θ.hom).arrow ≫ (D.mult (𝒩.prefixOrder β.gens)).arrow := by
        simp only [J, Category.assoc]
      rw [e₀]
      refine k.trans ⟨fun h => ?_, fun h => ?_⟩
      · refine h.bind fun V d ⟨I', hI', hg⟩ => ?_
        have hI'' : D.Mem (D.obj (𝒩.prefixOrder β.gens)) I'
            ((d ≫ e ≫ I) ≫ (D.map θ.hom).arrow) := by
          simpa only [Category.assoc] using hI'
        refine ((D.mem_map θ.hom _ I').mp hI'').map fun V' d' ⟨w, hw, l⟩ => ⟨w, ?_, ?_⟩
        · simpa only [Category.assoc] using hw
        · rw [β.basicPrefix_relates hM]
          exact D.mem_mono l (by simpa only [Category.assoc] using D.mem_reindex hg d')
      · refine h.map fun V d ⟨w, hw, l⟩ =>
          ⟨w ≫ θ.hom.arrow, ?_, (β.basicPrefix_relates hM _ w).mp l⟩
        have k := D.mem_map_of_mem θ.hom hw
        simpa only [Category.assoc] using k
    have i : θ.inv.arrow ≫ θ.hom.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow θ.inv_hom_id
    have hs : (𝒩.prefixOrder X'.A).relates (I ≫ prefixSupArrow X') (J ≫ θ.inv.arrow) := by
      refine (prefixSup_le_iff X' I _).mpr fun S e w hw => ?_
      refine (β.prefix_le_iff hM _ _).mpr fun V d g hg => ?_
      rw [β.basicPrefix_relates hM]
      have e₁ : (d ≫ e ≫ J ≫ θ.inv.arrow) ≫ θ.hom.arrow = (d ≫ e) ≫ J := by
        have k := congrArg ((d ≫ e ≫ J) ≫ ·) i
        simp only [Category.assoc] at k ⊢
        exact k.trans (congrArg (d ≫ e ≫ ·) (Category.comp_id J))
      refine (iff_of_eq (congrArg (D.Mem (𝒩.prefixOrder β.gens) g) e₁)).mpr ((hJ (d ≫ e) g).mpr
        (Locally.here ⟨d ≫ w, ?_, by rwa [Category.id_comp]⟩))
      rw [Category.id_comp, Category.assoc]
      exact D.mem_reindex hw d
    have k := (𝒩.prefixOrder X'.A).trans h hs
    rw [β.basicPrefix_relates hM] at k
    have e₂ : (J ≫ θ.inv.arrow) ≫ θ.hom.arrow = J :=
      (Category.assoc ..).trans ((congrArg (J ≫ ·) i).trans (Category.comp_id J))
    have k' := (hJ (𝟙 T) g).mp (by
      rw [Category.id_comp]
      exact (iff_of_eq (congrArg (D.Mem (𝒩.prefixOrder β.gens) g) e₂)).mp k)
    exact k'.map fun S e ⟨w, hw, l⟩ => ⟨w, by rwa [Category.id_comp] at hw, l⟩
  · rintro ⟨S, e, he, w, hw, l⟩
    have := he
    refine (𝒩.prefixOrder X'.A).reflect e ?_
    rw [← Category.assoc]
    refine (𝒩.prefixOrder X'.A).trans l ?_
    exact (prefixSup_le_iff X' I _).mp ((𝒩.prefixOrder X'.A).refl _) e w hw

/-- The whole output prefix at the identity, evaluated at `w`. -/
theorem comp_outputs_self {P Q : OmegaCat ρ} (A : Causal Z 𝒩 P Q) (z : 𝟙_ C ⟶ Z)
    (w : T ⟶ 𝒩.Prefix P) :
    w ≫ outputs A (𝟙 (𝒩.Prefix P)) (toUnit (𝒩.Prefix P) ≫ z) = outputs A w (toUnit T ≫ z) := by
  rw [comp_outputs, Category.comp_id, comp_toUnit_assoc]

variable [HasFiniteCoproducts C]

include β γ hM in
/-- **Each `A_n : C_n X → C_n Y` preserves the suprema of admitted ideals of prefixes**, internally
in the length and in parameters. -/
theorem outputs_preservesSup (A : Causal Z 𝒩 X'.A Y'.A)
    (I : T ⟶ ((Admitted.submonad ρ σ).obj (𝒩.prefixOrder X'.A)).carrier) (z : T ⟶ Z)
    (v : T ⟶ 𝒩.Prefix Y'.A) :
    (𝒩.prefixOrder Y'.A).relates (outputs A (I ≫ prefixSupArrow X') z) v ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix X'.A),
        (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder X'.A) w (e ≫ I) →
          (𝒩.prefixOrder Y'.A).relates (outputs A w (e ≫ z)) (e ≫ v) := by
  have mono : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix X'.A) (z : T ⟶ Z),
      (𝒩.prefixOrder X'.A).relates w w' → Y'.A.relates (lastOutput A w z) (lastOutput A w' z) :=
    fun _ _ _ z h => β.lastOutput_relates γ hM A h z
  constructor
  · intro h S e w hw
    refine (𝒩.prefixOrder Y'.A).trans ?_ ((𝒩.prefixOrder Y'.A).reindex e h)
    rw [comp_outputs]
    exact outputs_relates mono
      ((prefixSup_le_iff X' I _).mp ((𝒩.prefixOrder X'.A).refl _) e w hw) _
  · intro h
    refine (γ.prefix_le_iff hM _ _).mpr fun S e q hq => ?_
    rw [← finitePrefix_incl_relates, comp_outputs, ← outputs_timedExtension β γ hM,
      finite_le_timedExtension] at hq
    obtain ⟨V, d, hd, g, hg, k⟩ := hq
    have := hd
    have hg' := (β.finitePrefix_incl_relates g ((d ≫ e ≫ I) ≫ prefixSupArrow X')).mp (by
      simpa only [Category.assoc] using hg)
    obtain ⟨V', d', hd', w, hw, l⟩ := (β.basicPrefix_le_sup hM _ _).mp hg'
    have := hd'
    refine (𝒩.prefixOrder Y'.A).reflect d ((𝒩.prefixOrder Y'.A).reflect d' ?_)
    have k₁ := (𝒩.prefixOrder Y'.A).reindex d' k
    rw [comp_outputs, ← Category.assoc d' g] at k₁
    have k₂ := (𝒩.prefixOrder Y'.A).trans k₁ (outputs_relates mono l _)
    have k₃ := (𝒩.prefixOrder Y'.A).trans k₂ (by
      have k := h (d' ≫ d ≫ e) w (by simpa only [Category.assoc] using hw)
      simpa only [Category.assoc] using k)
    simpa only [Category.assoc] using k₃

/-- The prefix map `Σ_n A_n` at a parameter `z`, as a monotone map. -/
def outputsFunctor (A : Causal Z 𝒩 X'.A Y'.A) (z : 𝟙_ C ⟶ Z) :
    𝒩.prefixOrder X'.A ⟶ 𝒩.prefixOrder Y'.A :=
  OmegaFunctor.ofArrow (outputs A (𝟙 (𝒩.Prefix X'.A)) (toUnit (𝒩.Prefix X'.A) ≫ z)) fun _ w w' h =>
    (iff_of_eq (congrArg₂ (𝒩.prefixOrder Y'.A).relates (comp_outputs_self A z w)
      (comp_outputs_self A z w'))).mpr
        (outputs_relates (fun _ _ _ z h => β.lastOutput_relates γ hM A h z) h _)

theorem comp_outputsFunctor (A : Causal Z 𝒩 X'.A Y'.A) (z : 𝟙_ C ⟶ Z)
    (w : T ⟶ 𝒩.Prefix X'.A) : w ≫ (outputsFunctor β γ hM A z).arrow =
      outputs A w (toUnit T ≫ z) :=
  comp_outputs_self A z w

/-- **Each `A_n` is a morphism of `J`-algebras** for the prefix algebras, internally in `n`. -/
def outputsHom (A : Causal Z 𝒩 X'.A Y'.A) (z : 𝟙_ C ⟶ Z) :
    𝒩.prefixAlgebra X' ⟶ 𝒩.prefixAlgebra Y' where
  f := outputsFunctor β γ hM A z
  h := ((Admitted.submonad ρ σ).preservesSup_iff (X := 𝒩.prefixAlgebra X')
    (Y := 𝒩.prefixAlgebra Y') (outputsFunctor β γ hM A z)).mpr fun T I v => by
      have k := outputs_preservesSup β γ hM A I (toUnit T ≫ z) v
      rw [← comp_outputsFunctor β γ hM] at k
      refine (iff_of_eq (congrArg ((𝒩.prefixOrder Y'.A).relates · v)
        (Category.assoc ..).symm)).trans (k.trans ?_)
      refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun w =>
        imp_congr_right fun _ => iff_of_eq (congrArg ((𝒩.prefixOrder Y'.A).relates · (e ≫ v)) ?_)
      rw [comp_toUnit_assoc]
      exact (comp_outputsFunctor β γ hM A z w).symm

theorem outputsHom_arrow (A : Causal Z 𝒩 X'.A Y'.A) (z : 𝟙_ C ⟶ Z) (w : T ⟶ 𝒩.Prefix X'.A) :
    w ≫ (outputsHom β γ hM A z).f.arrow = outputs A w (toUnit T ≫ z) :=
  comp_outputsFunctor β γ hM A z w

end AlgebraMorphism

end ComputationBasis

end EffectiveDomainTheory
