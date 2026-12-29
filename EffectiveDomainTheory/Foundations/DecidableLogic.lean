import EffectiveDomainTheory.DomainTheory.SierpinskiDomain
import EffectiveDomainTheory.DomainTheory.LiftedDcpo

/-!
# Disjunction and decidable predicates (§30)

The finite data of §30 (finite partial graphs, finite subsets) is decidable: membership,
inclusion and compatibility are `Σ`-classified because they are decidable and `⊥ ∈ Σ`. Since
the regular category need not have chosen coproducts, disjunction is the impredicative one of
§22,

  `P ∨ Q := ∀r : Ω [(P ⇒ r) ⇒ (Q ⇒ r) ⇒ r]`  (`Truth.disj`),

characterized here by elimination into arbitrary truth values (`Truth.holds_disj`). A
predicate is decidable when its truth value is, `∀x [P(x) ∨ ¬P(x)]` (`Truth.IsDecidable`).
Decidable predicates are stable under substitution and closed under `⊤`, `⊥`, `∧`, `∨` and
`⇒`; when `⊥ ∈ Σ` they are `Σ`-classified (`Truth.IsDecidable.admissible`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ S T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Truth

/-! ## Disjunction -/

theorem holds_disj (P Q : Subobject Γ) (x : T ⟶ Γ) :
    (disj ρ P Q).Factors x ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (r : S ⟶ Ω),
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), P.Factors (d ≫ e ≫ x) → Holds ρ (d ≫ r)) →
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), Q.Factors (d ≫ e ≫ x) → Holds ρ (d ≫ r)) →
        Holds ρ r := by
  simp only [disj, holds_forallOn, holds_implies, holds_pull, comp_lift, lift_fst, lift_snd]
  constructor
  · intro h S e r h1 h2
    have k := h e r (𝟙 S)
      (fun S' d hd => by
        simpa only [Category.id_comp] using h1 d (by simpa only [Category.id_comp] using hd))
      (𝟙 S) (fun S' d hd => by
        simpa only [Category.id_comp] using h2 d (by simpa only [Category.id_comp] using hd))
    simpa only [Category.id_comp] using k
  · intro h S e r S₁ e₁ h1 S₂ d h2
    exact h (d ≫ e₁ ≫ e) (d ≫ e₁ ≫ r)
      (fun S' d' hd' => by
        simpa only [Category.assoc] using h1 (d' ≫ d) (by simpa only [Category.assoc] using hd'))
      (fun S' d' hd' => by
        simpa only [Category.assoc] using h2 d' (by simpa only [Category.assoc] using hd'))

theorem disj_pull (f : S ⟶ Γ) (P Q : Subobject Γ) (x : T ⟶ S) :
    (pull f (disj ρ P Q)).Factors x ↔ (disj ρ (pull f P) (pull f Q)).Factors x := by
  simp only [holds_pull, holds_disj, Category.assoc]

/-! ## Decidable predicates -/

variable (ρ) in
/-- A predicate is decidable when its truth value is: `∀x [P(x) ∨ ¬P(x)]`. -/
def IsDecidable (P : Subobject Γ) : Prop := (decidable ρ).Factors (name ρ P)

theorem isDecidable_iff (P : Subobject Γ) : IsDecidable ρ P ↔
    ∀ ⦃T : C⦄ (x : T ⟶ Γ) (r : T ⟶ Ω),
      (∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → Holds ρ (e ≫ r)) →
      (∀ ⦃S : C⦄ (e : S ⟶ T),
        (∀ ⦃V : C⦄ (d : V ⟶ S), P.Factors (d ≫ e ≫ x) → Degenerate ρ V) → Holds ρ (e ≫ r)) →
      Holds ρ r := by
  rw [IsDecidable, holds_decidable]
  simp only [← Category.assoc, holds_name]

/-- Elimination of `P ∨ ¬P` into a truth value. -/
theorem IsDecidable.elim {P : Subobject Γ} (h : IsDecidable ρ P) (x : T ⟶ Γ) (r : T ⟶ Ω)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → Holds ρ (e ≫ r))
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T),
      (∀ ⦃V : C⦄ (d : V ⟶ S), P.Factors (d ≫ e ≫ x) → Degenerate ρ V) → Holds ρ (e ≫ r)) :
    Holds ρ r :=
  (isDecidable_iff P).mp h x r h1 h0

/-- Elimination of `P ∨ ¬P` into a predicate on the context. -/
theorem IsDecidable.cases {P : Subobject Γ} (h : IsDecidable ρ P) (x : T ⟶ Γ)
    (R : Subobject T) (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → R.Factors e)
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T),
      (∀ ⦃V : C⦄ (d : V ⟶ S), P.Factors (d ≫ e ≫ x) → Degenerate ρ V) → R.Factors e) :
    R.Factors (𝟙 T) := by
  have k := h.elim x (name ρ R) (fun S e he => (holds_name ρ R e).mpr (h1 e he))
    (fun S e he => (holds_name ρ R e).mpr (h0 e he))
  rw [← Category.id_comp (name ρ R), holds_name] at k
  exact k

theorem IsDecidable.pull {P : Subobject Γ} (h : IsDecidable ρ P) (f : S ⟶ Γ) :
    IsDecidable ρ (pull f P) :=
  (isDecidable_iff _).mpr fun T x r h1 h0 =>
    h.elim (x ≫ f) r (fun S e he => h1 e (by rw [holds_pull, Category.assoc]; exact he))
      (fun S e he => h0 e fun V d hd => he d (by
        rw [holds_pull] at hd; simpa only [Category.assoc] using hd))

theorem IsDecidable.of_eq {P Q : Subobject Γ} (h : IsDecidable ρ P) (e : P = Q) :
    IsDecidable ρ Q := e ▸ h

theorem isDecidable_top : IsDecidable ρ (⊤ : Subobject Γ) :=
  (isDecidable_iff _).mpr fun T x r h1 _ => by
    simpa only [Category.id_comp] using h1 (𝟙 T) (IndexedLogic.holds_top _)

theorem isDecidable_falsum : IsDecidable ρ (falsum ρ Γ) :=
  (isDecidable_iff _).mpr fun T x r _ h0 => by
    simpa only [Category.id_comp] using h0 (𝟙 T) fun V d hd => (holds_falsum ρ _).mp hd

theorem IsDecidable.inf {P Q : Subobject Γ} (hP : IsDecidable ρ P) (hQ : IsDecidable ρ Q) :
    IsDecidable ρ (P ⊓ Q) := by
  refine (isDecidable_iff _).mpr fun T x r h1 h0 => ?_
  refine hP.elim x r (fun S e hPe => ?_) (fun S e hnP => h0 e fun V d hd => hnP d
    ((holds_inf ..).mp hd).1)
  refine hQ.elim (e ≫ x) (e ≫ r) (fun S' e' hQe => ?_) (fun S' e' hnQ => ?_)
  · have k := h1 (e' ≫ e) ((holds_inf ..).mpr ⟨by
      rw [Category.assoc]; exact holds_precomp hPe e', by rwa [Category.assoc]⟩)
    simpa only [Category.assoc] using k
  · have k := h0 (e' ≫ e) fun V d hd => hnQ d (by
      simpa only [Category.assoc] using ((holds_inf ..).mp hd).2)
    simpa only [Category.assoc] using k

theorem IsDecidable.disj {P Q : Subobject Γ} (hP : IsDecidable ρ P) (hQ : IsDecidable ρ Q) :
    IsDecidable ρ (disj ρ P Q) := by
  refine (isDecidable_iff _).mpr fun T x r h1 h0 => ?_
  refine hP.elim x r (fun S e hPe => h1 e (disj_inl Q hPe)) (fun S e hnP => ?_)
  refine hQ.elim (e ≫ x) (e ≫ r) (fun S' e' hQe => ?_) (fun S' e' hnQ => ?_)
  · have k := h1 (e' ≫ e) (disj_inr P (by rwa [Category.assoc]))
    simpa only [Category.assoc] using k
  · have k := h0 (e' ≫ e) fun V d hd => by
      have k' := disj_elim hd (falsum ρ V)
        (fun V' d' hd' => (holds_falsum ρ _).mpr (hnP (d' ≫ d ≫ e') (by
          simpa only [Category.assoc] using hd')))
        (fun V' d' hd' => (holds_falsum ρ _).mpr (hnQ (d' ≫ d) (by
          simpa only [Category.assoc] using hd')))
      exact (holds_falsum ρ _).mp k'
    simpa only [Category.assoc] using k

theorem IsDecidable.implies {P Q : Subobject Γ} (hP : IsDecidable ρ P) (hQ : IsDecidable ρ Q) :
    IsDecidable ρ (implies ρ P Q) := by
  refine (isDecidable_iff _).mpr fun T x r h1 h0 => ?_
  refine hP.elim x r (fun S e hPe => ?_) (fun S e hnP => h1 e ((holds_implies ..).mpr
    fun S' e' hP' => (hnP e' hP').factors Q _))
  refine hQ.elim (e ≫ x) (e ≫ r) (fun S' e' hQe => ?_) (fun S' e' hnQ => ?_)
  · have k := h1 (e' ≫ e) ((holds_implies ..).mpr fun S'' e'' _ => by
      simpa only [Category.assoc] using holds_precomp hQe e'')
    simpa only [Category.assoc] using k
  · have k := h0 (e' ≫ e) fun V d hd => by
      have hi := (holds_implies ..).mp hd (𝟙 V) (by
        simpa only [Category.id_comp, Category.assoc] using holds_precomp hPe (d ≫ e'))
      exact hnQ d (by simpa only [Category.id_comp, Category.assoc] using hi)
    simpa only [Category.assoc] using k

/-- Decidable predicates are `Σ`-classified when `⊥ ∈ Σ`. -/
theorem IsDecidable.admissible (hD : IsDominance ρ σ) (hbot : σ.Factors (bot ρ))
    {P : Subobject Γ} (h : IsDecidable ρ P) : Admissible ρ σ P := by
  apply (admissible_iff_factor ..).mpr
  have h₂ : σ.Factors (name ρ P) := by
    rw [← Subobject.factorThru_arrow _ _ h]
    exact holds_precomp (Two.sigma_factors_decidable hD hbot) _
  exact ⟨σ.factorThru _ h₂, Subobject.factorThru_arrow _ _ _⟩

end Truth

end EffectiveDomainTheory
