import EffectiveDomainTheory.DomainTheory.ObservationStructures
import EffectiveDomainTheory.OrderTheory.IndexedJoins

/-!
# Overt subfamilies and overt-indexed families (§13)

Definition 13.1 closes observations under unions of overt subfamilies. We prove that this is
equivalent to closure under families indexed by an overt object, with parameters. The image
of a family with an overt index object is overt, and has the same union. Conversely an overt
subfamily is indexed by its own members.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω A X Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- The image of a family with an overt index object is an overt subfamily. -/
theorem OvertFamily.range {p : X ⟶ Γ} (h : RelativelyOvert ρ σ p) (u : X ⟶ A) :
    OvertFamily ρ σ (Family.range p u) := by
  unfold OvertFamily Family.range
  rw [Subobject.exists_eq_imageSubobject]
  have : IsRegularEpi (factorThruImageSubobject ((⊤ : Subobject X).arrow ≫ lift u p)) := by
    unfold factorThruImageSubobject
    infer_instance
  apply RelativelyOvert.of_cover
    (factorThruImageSubobject ((⊤ : Subobject X).arrow ≫ lift u p))
  have e : factorThruImageSubobject ((⊤ : Subobject X).arrow ≫ lift u p) ≫
      (imageSubobject ((⊤ : Subobject X).arrow ≫ lift u p)).arrow ≫ snd A Γ =
        (⊤ : Subobject X).arrow ≫ p := by
    rw [← Category.assoc, imageSubobject_arrow_comp, Category.assoc, lift_snd]
  rw [e]
  exact RelativelyOvert.of_isPullback
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩ :
      IsPullback (⊤ : Subobject X).arrow ((⊤ : Subobject X).arrow ≫ p) p (𝟙 Γ)) h

variable [MonoidalClosed C] {P : OmegaCat ρ}

/-- Membership in the union of an indexed family of upper predicates. -/
theorem Upper.mem_union_range (p : X ⟶ Γ) (u : X ⟶ (Upper.obj P).carrier)
    (x : Δ ⟶ P.carrier) (g : Δ ⟶ Γ) :
    Upper.Mem P x (g ≫ Upper.union P (Family.range p u)) ↔ Locally Δ (fun T e =>
      ∃ i : T ⟶ X, i ≫ p = e ≫ g ∧ Upper.Mem P (e ≫ x) (i ≫ u)) := by
  rw [Upper.mem_union]
  constructor
  · intro h
    refine h.bind fun _ e ⟨U, hU, hx⟩ => ?_
    refine ((Family.holds_range ..).mp hU).map fun _ d ⟨i, hp, hu⟩ => ⟨i, ?_, ?_⟩
    · rw [hp, Category.assoc]
    · rw [hu, Category.assoc]
      exact Family.reindex d hx
  · intro h
    exact h.map fun _ e ⟨i, hp, hx⟩ => ⟨i ≫ u, hp ▸ Family.range_intro p u i, hx⟩

/-- §13: closure of a family `O` of upper predicates under unions of overt subfamilies is
equivalent to closure under unions of overt-indexed families, with parameters. -/
theorem overt_union_iff_indexed (O : Subobject ((Upper.obj P).carrier ⊗ J)) :
    (∀ ⦃T : C⦄ (j : T ⟶ J) (S : Subobject ((Upper.obj P).carrier ⊗ T)),
      (∀ ⦃T' : C⦄ (e : T' ⟶ T) (U : T' ⟶ (Upper.obj P).carrier),
        Family.Holds S U e → Family.Holds O U (e ≫ j)) →
      OvertFamily ρ σ S → Family.Holds O (Upper.union P S) j) ↔
    ∀ ⦃T X : C⦄ (j : T ⟶ J) (p : X ⟶ T) (u : X ⟶ (Upper.obj P).carrier),
      RelativelyOvert ρ σ p → Family.Holds O u (p ≫ j) →
        Family.Holds O (Upper.union P (Family.range p u)) j := by
  constructor
  · intro h T X j p u hp hu
    refine h j _ (fun T' e U hU => ?_) (OvertFamily.range hp u)
    obtain ⟨S, d, hd, i, hi, hiU⟩ := (Family.holds_range ..).mp hU
    have hO := Family.reindex i hu
    rw [hiU, ← Category.assoc, hi, Category.assoc] at hO
    exact Family.reflect d hO
  · intro h T j S hS ho
    have hr := Family.range_arrow S
    have hu := h j (S.arrow ≫ snd _ _) (S.arrow ≫ fst _ _) ho
      (by
        rw [Category.assoc, ← Category.assoc S.arrow]
        refine hS (S.arrow ≫ snd _ _) (S.arrow ≫ fst _ _) ?_
        rw [Family.Holds, ← comp_lift, lift_fst_snd, Category.comp_id]
        exact Subobject.factors_self S)
    rwa [hr] at hu

/-- An observation structure is closed under unions of overt-indexed families. -/
theorem IsObservation.indexed_union {O : Subobject ((Upper.obj P).carrier ⊗ J)}
    (h : IsObservation σ P O) (j : Γ ⟶ J) (p : X ⟶ Γ) (u : X ⟶ (Upper.obj P).carrier)
    (hp : RelativelyOvert ρ σ p) (hu : Family.Holds O u (p ≫ j)) :
    Family.Holds O (Upper.union P (Family.range p u)) j :=
  (overt_union_iff_indexed O).mp (fun _ => h.union) j p u hp hu

end EffectiveDomainTheory
