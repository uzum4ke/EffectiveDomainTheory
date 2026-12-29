import EffectiveDomainTheory.OrderTheory.Distributors

/-!
# Internal joins and meets in Ω-distributor homs

The index of a join is an object of the ambient category. Its members
can vary in context; it is not a set of global distributors.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Distributor

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω I Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}
variable {P Q R : OmegaCat ρ}

structure Family (P Q : OmegaCat ρ) (I : C) where
  relation : Subobject (I ⊗ (Q.carrier ⊗ P.carrier))
  action {T : C} {i : T ⟶ I} {q q' : T ⟶ Q.carrier} {p p' : T ⟶ P.carrier} :
    Q.relates q' q → relation.Factors (lift i (lift q p)) → P.relates p p' →
      relation.Factors (lift i (lift q' p'))

namespace Family

abbrev Holds (F : Family P Q I) (i : Γ ⟶ I) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :=
  F.relation.Factors (lift i (lift q p))

theorem reindex (F : Family P Q I) (e : Δ ⟶ Γ)
    {i : Γ ⟶ I} {q : Γ ⟶ Q.carrier} {p : Γ ⟶ P.carrier} (h : F.Holds i q p) :
    F.Holds (e ≫ i) (e ≫ q) (e ≫ p) := by
  simpa only [Holds, comp_lift] using holds_precomp h e

private theorem joinMatrix_holds (F : Family P Q I)
    (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :
    (existsOn I F.relation).Factors (lift q p) ↔ Locally Γ (fun T e =>
      ∃ i : T ⟶ I, F.Holds i (e ≫ q) (e ≫ p)) := by
  rw [holds_existsOn]
  simp only [Holds, comp_lift]

def join (F : Family P Q I) : Distributor P Q where
  relation := existsOn I F.relation
  action h k h' := by
    rw [joinMatrix_holds] at k ⊢
    exact k.map fun _ e ⟨i, hi⟩ => ⟨i, F.action (Q.reindex e h) hi (P.reindex e h')⟩

theorem join_holds (F : Family P Q I) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :
    F.join.Holds q p ↔ Locally Γ (fun T e => ∃ i : T ⟶ I, F.Holds i (e ≫ q) (e ≫ p)) :=
  joinMatrix_holds F q p

theorem join_intro (F : Family P Q I)
    {i : Γ ⟶ I} {q : Γ ⟶ Q.carrier} {p : Γ ⟶ P.carrier} (h : F.Holds i q p) :
    F.join.Holds q p :=
  (F.join_holds q p).mpr (Locally.here ⟨i, by simpa only [Category.id_comp] using h⟩)

theorem join_le_iff (F : Family P Q I) (Φ : Distributor P Q) :
    F.join ≤ Φ ↔ ∀ ⦃T : C⦄ (i : T ⟶ I) (q : T ⟶ Q.carrier) (p : T ⟶ P.carrier),
      F.Holds i q p → Φ.Holds q p := by
  rw [le_iff]
  constructor
  · intro h T i q p hi
    exact h q p (F.join_intro hi)
  · intro h T q p hq
    obtain ⟨U, e, he, i, hi⟩ := (F.join_holds ..).mp hq
    exact Φ.reflect e (h i _ _ hi)

section

variable [MonoidalClosed C]

private theorem meetMatrix_holds (F : Family P Q I) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :
    (forallOn ρ I F.relation).Factors (lift q p) ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (i : T ⟶ I), F.Holds i (e ≫ q) (e ≫ p) := by
  rw [holds_forallOn]
  simp only [Holds, comp_lift]

/-- The infimum in a distributor hom is the contextual universal quantifier. -/
def meet (F : Family P Q I) : Distributor P Q where
  relation := forallOn ρ I F.relation
  action h k h' := by
    apply (meetMatrix_holds ..).mpr
    intro T e i
    exact F.action (Q.reindex e h) ((meetMatrix_holds ..).mp k e i) (P.reindex e h')

theorem meet_holds (F : Family P Q I) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :
    F.meet.Holds q p ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (i : T ⟶ I), F.Holds i (e ≫ q) (e ≫ p) :=
  meetMatrix_holds F q p

theorem le_meet_iff (F : Family P Q I) (Φ : Distributor P Q) :
    Φ ≤ F.meet ↔ ∀ ⦃T : C⦄ (i : T ⟶ I) (q : T ⟶ Q.carrier) (p : T ⟶ P.carrier),
      Φ.Holds q p → F.Holds i q p := by
  rw [le_iff]
  constructor
  · intro h T i q p hp
    simpa only [Category.id_comp] using (F.meet_holds q p).mp (h q p hp) (𝟙 T) i
  · intro h T q p hp
    exact (F.meet_holds q p).mpr fun _ e i => h i _ _ (Φ.reindex hp e)

end

/-- Convolution on the target side preserves internally indexed joins.
Stated by the universal upper-bound test for the composed family. -/
theorem join_comp_le_iff (F : Family P Q I) (Ψ : Distributor Q R) (Θ : Distributor P R) :
    F.join.comp Ψ ≤ Θ ↔ ∀ ⦃T : C⦄ (i : T ⟶ I) (r : T ⟶ R.carrier)
      (q : T ⟶ Q.carrier) (p : T ⟶ P.carrier), F.Holds i q p → Ψ.Holds r q → Θ.Holds r p := by
  rw [le_iff]
  constructor
  · intro h T i r q p hf hg
    exact h r p (comp_intro (F.join_intro hf) hg)
  · intro h T r p hr
    obtain ⟨U, e, he, q, hq, hΨ⟩ := (comp_holds ..).mp hr
    obtain ⟨V, d, hd, i, hF⟩ := (F.join_holds ..).mp hq
    exact Θ.reflect e (Θ.reflect d (h i _ _ _ hF (Ψ.reindex hΨ d)))

/-- Convolution on the source side preserves internally indexed joins. -/
theorem comp_join_le_iff (F : Family Q R I) (Φ : Distributor P Q) (Θ : Distributor P R) :
    Φ.comp F.join ≤ Θ ↔ ∀ ⦃T : C⦄ (i : T ⟶ I) (r : T ⟶ R.carrier)
      (q : T ⟶ Q.carrier) (p : T ⟶ P.carrier), Φ.Holds q p → F.Holds i r q → Θ.Holds r p := by
  rw [le_iff]
  constructor
  · intro h T i r q p hΦ hF
    exact h r p (comp_intro hΦ (F.join_intro hF))
  · intro h T r p hr
    obtain ⟨U, e, he, q, hΦ, hq⟩ := (comp_holds ..).mp hr
    obtain ⟨V, d, hd, i, hF⟩ := (F.join_holds ..).mp hq
    exact Θ.reflect e (Θ.reflect d (h i _ _ _ (Φ.reindex hΦ d) hF))

end Family

end EffectiveDomainTheory.Distributor
