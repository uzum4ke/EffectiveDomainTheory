import EffectiveDomainTheory.DomainTheory.AdmittedUniversal
import EffectiveDomainTheory.DomainTheory.LiftedDcpo
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain

/-!
# The ideals `{x | x = ⊥ ∨ p}` (§34.6)

Let `P` be a separated Ω-category with a least element `⊥` and a greatest element `⊤`. For a truth
value `p` put `I^p(x) ⇔ (x = ⊥) ∨ p`.

* **`I^p` is an ideal** (`Endpoint.ideal`): it is lower and contains `⊥`. To bound a pair, use `⊥`
  if both witnesses give equality with `⊥`, and `⊤` if either gives `p`.
* **At `p = ⊥, ⊤` it is principal** at `⊥` and `⊤` (`Endpoint.ideal_bot`, `Endpoint.ideal_top`).
* **On `Σ`, `χ_{I^p}(id_Σ) = p`** (`Endpoint.omegaSup_sigmaIdeal`): `p` admits `⊤`, and a true
  member cannot equal `⊥`. So if `I^p` is admitted, then `p` lies in `Σ`
  (`Endpoint.factors_of_admitted`), and if the generic one is, then `Σ = Ω`
  (`Endpoint.eq_top_of_admitted`).

The disjunction is `∀ r. (x = ⊥ ⇒ r) ⇒ (p ⇒ r) ⇒ r`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

namespace Endpoint

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T Γ : C}

section Disjunction

variable (P : OmegaCat ρ) (b : 𝟙_ C ⟶ P.carrier)

/-- The body `(x = b ⇒ r) ⇒ (p ⇒ r) ⇒ r`, in the variables `(r, (x, p))`. -/
private def body : Subobject (Ω ⊗ (P.carrier ⊗ Ω)) :=
  implies ρ (implies ρ
      (equalizerSubobject (snd Ω (P.carrier ⊗ Ω) ≫ fst P.carrier Ω) (toUnit _ ≫ b))
      (pull (fst Ω (P.carrier ⊗ Ω)) (Truth.value ρ)))
    (implies ρ (implies ρ (pull (snd Ω (P.carrier ⊗ Ω) ≫ snd P.carrier Ω) (Truth.value ρ))
      (pull (fst Ω (P.carrier ⊗ Ω)) (Truth.value ρ)))
      (pull (fst Ω (P.carrier ⊗ Ω)) (Truth.value ρ)))

/-- The relation `(x = b) ∨ p` between `x : P` and `p : Ω`. -/
def relation : Subobject (P.carrier ⊗ Ω) := forallOn ρ Ω (body P b)

variable {P b} {x : T ⟶ P.carrier} {p : T ⟶ Ω}

theorem relation_left (h : x = toUnit T ≫ b) : (relation P b).Factors (lift x p) := by
  rw [relation, holds_forallOn]
  intro S e r
  rw [body, holds_implies]
  intro U d h₁
  rw [holds_implies]
  intro V d' _
  refine (holds_implies ρ _ _ _).mp h₁ d' ?_
  rw [equalizerSubobject_factors_iff]
  simp only [Category.assoc, lift_snd_assoc, lift_fst, h]
  simp only [← Category.assoc]
  congr 1
  exact toUnit_unique _ _

theorem relation_right (h : Truth.Holds ρ p) : (relation P b).Factors (lift x p) := by
  rw [relation, holds_forallOn]
  intro S e r
  rw [body, holds_implies]
  intro U d _
  rw [holds_implies]
  intro V d' h₂
  have k := (holds_implies ρ _ _ _).mp h₂ (𝟙 V)
  rw [Category.id_comp] at k
  refine k ?_
  rw [holds_pull]
  simp only [Category.assoc, lift_snd_assoc, lift_snd]
  simp only [← Category.assoc]
  exact holds_precomp h _

/-- **Case analysis** on `(x = b) ∨ p`. -/
theorem relation_cases (h : (relation P b).Factors (lift x p)) (R : Subobject T)
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ b → R.Factors e)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), Truth.Holds ρ (e ≫ p) → R.Factors e) : R.Factors (𝟙 T) := by
  rw [relation, holds_forallOn] at h
  have k := h (𝟙 T) (Truth.name ρ R)
  rw [body, holds_implies] at k
  have k₁ := k (𝟙 T) (by
    rw [holds_implies]
    intro S e he
    rw [equalizerSubobject_factors_iff] at he
    simp only [Category.id_comp, Category.assoc, lift_snd_assoc, lift_fst] at he
    rw [holds_pull]
    simp only [Category.id_comp, Category.assoc, lift_fst]
    exact (Truth.holds_name ρ R e).mpr (h₁ e (he.trans (by
      simp only [← Category.assoc]
      exact congrArg (· ≫ b) (toUnit_unique _ _)))))
  rw [holds_implies] at k₁
  have k₂ := k₁ (𝟙 T) (by
    rw [holds_implies]
    intro S e he
    rw [holds_pull] at he
    simp only [Category.id_comp, Category.assoc, lift_snd_assoc, lift_snd] at he
    rw [holds_pull]
    simp only [Category.id_comp, Category.assoc, lift_fst]
    exact (Truth.holds_name ρ R e).mpr (h₂ e he))
  rw [holds_pull] at k₂
  simp only [Category.id_comp, lift_fst] at k₂
  refine (Truth.holds_name ρ R (𝟙 T)).mp ?_
  rwa [Category.id_comp]

end Disjunction

/-! ## The ideals -/

section Ideals

variable {P : OmegaCat ρ} (hP : P.IsSeparated) {b t : 𝟙_ C ⟶ P.carrier}
variable (hb : IsBottom P b) (ht : ∀ ⦃Γ : C⦄ (x : Γ ⟶ P.carrier), P.relates x (toUnit Γ ≫ t))

include hP hb ht in
/-- `x = ⊥ ∨ p` is lower, inhabited and directed. -/
theorem isIdeal : Ideal.IsIdeal P (relation P b) where
  lower := by
    intro T j a c hac hc
    have k := relation_cases hc (pull (lift a j) (relation P b)) (fun S e he => by
      rw [holds_pull, comp_lift]
      refine relation_left (hP ?_ (hb _))
      have := P.reindex e hac
      rwa [he] at this) (fun S e he => by
        rw [holds_pull, comp_lift]
        exact relation_right he)
    rwa [holds_pull, Category.id_comp] at k
  inhabited := by
    intro T j
    exact Locally.here ⟨toUnit T ≫ b, relation_left rfl⟩
  directed := by
    intro T j a c ha hc
    let R : Subobject T := existsOn P.carrier
      (pull (lift (fst P.carrier T) (snd P.carrier T ≫ j)) (relation P b) ⊓
        (pull (lift (snd P.carrier T ≫ a) (fst P.carrier T)) P.matrix ⊓
          pull (lift (snd P.carrier T ≫ c) (fst P.carrier T)) P.matrix))
    have hR : ∀ ⦃S : C⦄ (e : S ⟶ T), R.Factors e ↔ Locally S (fun U d =>
        ∃ z : U ⟶ P.carrier, (relation P b).Factors (lift z (d ≫ e ≫ j)) ∧
          P.relates (d ≫ e ≫ a) z ∧ P.relates (d ≫ e ≫ c) z) := fun S e => by
      simp only [R, holds_existsOn, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
        Category.assoc, OmegaCat.relates]
    have top : ∀ ⦃S : C⦄ (e : S ⟶ T), Truth.Holds ρ (e ≫ j) → R.Factors e := fun S e he =>
      (hR e).mpr (Locally.here ⟨toUnit S ≫ t, by
        rw [Category.id_comp]
        exact relation_right he, ht _, ht _⟩)
    have k : R.Factors (𝟙 T) := by
      refine relation_cases ha R (fun S e he => ?_) top
      have hc' : (relation P b).Factors (lift (e ≫ c) (e ≫ j)) := by
        rw [← comp_lift]
        exact holds_precomp hc e
      have k' := relation_cases hc' (pull e R) (fun U d hd => by
        rw [holds_pull, hR]
        refine Locally.here ⟨toUnit U ≫ b, relation_left rfl, ?_, ?_⟩
        · have h' : (𝟙 U ≫ (d ≫ e) ≫ a) = toUnit U ≫ b := by
            rw [Category.id_comp, Category.assoc, he, ← Category.assoc]
            congr 1
            exact toUnit_unique _ _
          rw [h']
          exact P.refl _
        · have h' : (𝟙 U ≫ (d ≫ e) ≫ c) = toUnit U ≫ b := by
            rw [Category.id_comp, Category.assoc, hd]
          rw [h']
          exact P.refl _) (fun U d hd => by
        rw [holds_pull]
        exact top (d ≫ e) (by rwa [Category.assoc]))
      rwa [holds_pull, Category.id_comp] at k'
    simpa only [Category.id_comp] using (hR (𝟙 T)).mp k

/-- **The ideal `I^p(x) ⇔ (x = ⊥) ∨ p`**, for the generic `p : Ω`. -/
def ideal : Ω ⟶ (Ideal.obj P).carrier := Ideal.encode P (relation P b) (isIdeal hP hb ht)

theorem mem_ideal (x : T ⟶ P.carrier) (p : T ⟶ Ω) :
    Ideal.Mem P x (p ≫ ideal hP hb ht) ↔ (relation P b).Factors (lift x p) :=
  Ideal.mem_encode P (relation P b) (isIdeal hP hb ht) x p

/-- `I^⊥` is the principal ideal of `⊥`. -/
theorem ideal_bot : Truth.bot ρ ≫ ideal hP hb ht = b ≫ (Ideal.yoneda P).arrow := by
  refine Ideal.ext P fun T e x => ?_
  rw [← Category.assoc, ← Category.assoc, mem_ideal, Ideal.mem_yoneda, toUnit_unique e (toUnit T)]
  constructor
  · intro h
    have k := relation_cases h (pull (lift x (toUnit T ≫ b)) P.matrix) (fun S d hd => by
      rw [holds_pull, comp_lift, hd, ← Category.assoc, toUnit_unique (d ≫ toUnit T) (toUnit S)]
      exact P.refl _) (fun S d hd => by
        rw [← Category.assoc] at hd
        exact ((Truth.holds_bot _).mp hd).factors _ _)
    rwa [holds_pull, Category.id_comp] at k
  · exact fun h => relation_left (hP h (hb x))

/-- `I^⊤` is the principal ideal of `⊤`. -/
theorem ideal_top : Truth.top ρ ≫ ideal hP hb ht = t ≫ (Ideal.yoneda P).arrow := by
  refine Ideal.ext P fun T e x => ?_
  rw [← Category.assoc, ← Category.assoc, mem_ideal, Ideal.mem_yoneda, toUnit_unique e (toUnit T)]
  exact iff_of_true (relation_right (Truth.holds_top _)) (ht x)

end Ideals

/-! ## The ideals of `Σ` -/

section Sigma

variable {σ : Subobject Ω} (hbot : σ.Factors (Truth.bot ρ)) (htop : σ.Factors (Truth.top ρ))

/-- `⊥` in `Σ`. -/
def sigmaBot : 𝟙_ C ⟶ (SemidecidableUpper.sigma ρ σ).carrier := σ.factorThru (Truth.bot ρ) hbot

/-- `⊤` in `Σ`. -/
def sigmaTop : 𝟙_ C ⟶ (SemidecidableUpper.sigma ρ σ).carrier := σ.factorThru (Truth.top ρ) htop

@[reassoc (attr := simp)] theorem sigmaBot_arrow : sigmaBot hbot ≫ σ.arrow = Truth.bot ρ :=
  Subobject.factorThru_arrow ..

@[reassoc (attr := simp)] theorem sigmaTop_arrow : sigmaTop htop ≫ σ.arrow = Truth.top ρ :=
  Subobject.factorThru_arrow ..

theorem sigma_relates (a c : T ⟶ (SemidecidableUpper.sigma ρ σ).carrier) :
    (SemidecidableUpper.sigma ρ σ).relates a c ↔
    ∀ ⦃S : C⦄ (e : S ⟶ T), Truth.Holds ρ (e ≫ a ≫ σ.arrow) → Truth.Holds ρ (e ≫ c ≫ σ.arrow) :=
  (OmegaCat.induced_relates ..).trans (Truth.relates_iff ρ _ _)

theorem sigmaBot_isBottom : IsBottom (SemidecidableUpper.sigma ρ σ) (sigmaBot hbot) := by
  intro T x
  rw [sigma_relates]
  intro S e he
  rw [Category.assoc, sigmaBot_arrow, ← Category.assoc, Truth.holds_bot] at he
  exact he.factors _ _

theorem sigmaTop_isTop ⦃T : C⦄ (x : T ⟶ (SemidecidableUpper.sigma ρ σ).carrier) :
    (SemidecidableUpper.sigma ρ σ).relates x (toUnit T ≫ sigmaTop htop) := by
  rw [sigma_relates]
  intro S e _
  rw [Category.assoc, sigmaTop_arrow, ← Category.assoc]
  exact Truth.holds_top _

/-- The ideals `I^p(q) ⇔ (q = ⊥) ∨ p` of `Σ`. -/
def sigmaIdeal : Ω ⟶ (Ideal.obj (SemidecidableUpper.sigma ρ σ)).carrier :=
  ideal (OmegaCat.induced_separated (Truth.separated ρ) σ.arrow) (sigmaBot_isBottom hbot)
    (sigmaTop_isTop htop)

/-- **`χ_{I^p}(id_Σ) = p`**: `p` admits `⊤`, and a true member cannot equal `⊥`. -/
theorem omegaSup_sigmaIdeal (p : Γ ⟶ Ω) :
    SemidecidableUpper.omegaSup σ (p ≫ sigmaIdeal hbot htop) = p := by
  refine Truth.ext (ρ := ρ) fun T e => ?_
  rw [SemidecidableUpper.comp_omegaSup, SemidecidableUpper.holds_omegaSup]
  constructor
  · rintro ⟨S, d, hd, q, hq, hqσ⟩
    refine holds_of_cover d ?_
    rw [← Category.assoc e, ← Category.assoc d, sigmaIdeal, mem_ideal] at hq
    have k := relation_cases hq (pull (d ≫ e ≫ p) (Truth.value ρ)) (fun U c hc => by
      have h' := holds_precomp hqσ c
      rw [← Category.assoc, hc, Category.assoc, sigmaBot_arrow] at h'
      exact ((Truth.holds_bot _).mp h').factors _ _) (fun U c hc => by
        rw [holds_pull]
        exact hc)
    rwa [holds_pull, Category.id_comp] at k
  · intro hp
    refine Locally.here ⟨toUnit T ≫ sigmaTop htop, ?_, ?_⟩
    · rw [Category.id_comp, ← Category.assoc, sigmaIdeal, mem_ideal]
      exact relation_right hp
    · rw [Category.assoc, sigmaTop_arrow]
      exact Truth.holds_top _

/-- If `I^p` is admitted, its pairing with `id_Σ` classifies `p` in `Σ`. -/
theorem factors_of_admitted {p : Γ ⟶ Ω}
    (h : (Admitted.locus σ (SemidecidableUpper.sigma ρ σ)).Factors (p ≫ sigmaIdeal hbot htop)) :
    σ.Factors p := by
  have k := (Admitted.factors_iff σ _ _).mp h (𝟙 Γ) (SemidecidableUpper.identity σ ρ Γ)
  rw [Category.id_comp] at k
  have e := omegaSup_sigmaIdeal hbot htop p
  rw [SemidecidableUpper.omegaSup] at e
  rwa [e] at k

/-- **Admission of the whole family `I^p` would classify the generic `p : Ω` in `Σ`.** -/
theorem eq_top_of_admitted
    (h : (Admitted.locus σ (SemidecidableUpper.sigma ρ σ)).Factors (sigmaIdeal hbot htop)) :
    σ = ⊤ := by
  have k : σ.Factors (𝟙 Ω) := factors_of_admitted hbot htop (by rwa [Category.id_comp])
  refine eq_of_holds fun T x => iff_of_true ?_ (IndexedLogic.holds_top x)
  have := holds_precomp k x
  rwa [Category.comp_id] at this

end Sigma

end Endpoint

end EffectiveDomainTheory
