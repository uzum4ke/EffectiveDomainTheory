import EffectiveDomainTheory.OrderTheory.ScottTrace
import EffectiveDomainTheory.OrderTheory.TruthDcpo
import EffectiveDomainTheory.OrderTheory.IdealCharacters

/-! # Scott opens and maps to the truth-value dcpo (§8.3) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u v

namespace EffectiveDomainTheory.Scott

open CategoryTheory CategoryTheory.Limits Ideal
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

private theorem holds_truth_sup {D : Algebra ρ} (f : D.A ⟶ Truth.obj ρ)
    (I : Γ ⟶ (obj D.A).carrier) :
    Truth.Holds ρ (I ≫ (completionFunctor.map f).arrow ≫ (Truth.dcpo ρ).a.arrow) ↔
      Locally Γ (fun T e => ∃ x : T ⟶ D.A.carrier, Mem D.A x (e ≫ I) ∧
        Truth.Holds ρ (x ≫ f.arrow)) := by
  change Truth.Holds ρ (I ≫ (completionFunctor.map f).arrow ≫
    Truth.indexedJoin ρ (family (Truth.obj ρ))) ↔ _
  rw [← Category.assoc I, Truth.holds_indexedJoin]
  constructor
  · intro h
    refine h.bind fun T e ⟨p, hp, hpT⟩ => ?_
    change Mem (Truth.obj ρ) p _ at hp
    rw [← Category.assoc e, mem_lowerImage] at hp
    refine hp.map fun U d ⟨x, hx, hpx⟩ => ⟨x, by simpa only [Category.assoc] using hx, ?_⟩
    have h := (Truth.relates_iff ..).mp hpx (𝟙 U)
    simpa only [Category.id_comp]
      using h (by simpa only [Category.id_comp] using holds_precomp hpT d)
  · intro h
    refine h.map fun T e ⟨x, hx, hxT⟩ => ⟨x ≫ f.arrow, ?_, hxT⟩
    rw [← Category.assoc e]
    exact mem_lowerImage_of_mem f hx

/-- The singleton-parameter version of the predicate classified by a truth-valued arrow. -/
def truthPredicate {D : Algebra ρ} (f : D.A ⟶ Truth.obj ρ) : Subobject (D.A.carrier ⊗ 𝟙_ C) :=
  pull (fst D.A.carrier (𝟙_ C) ≫ f.arrow) (Truth.value ρ)

@[simp] theorem holds_truthPredicate {D : Algebra ρ} (f : D.A ⟶ Truth.obj ρ)
    (x : Γ ⟶ D.A.carrier) (j : Γ ⟶ 𝟙_ C) :
    Family.Holds (truthPredicate f) x j ↔ Truth.Holds ρ (x ≫ f.arrow) := by
  simp only [Family.Holds, truthPredicate, holds_pull, lift_fst_assoc]

/-- Inaccessibility of an upper predicate is exactly Scott continuity of its
classifying Ω-valued enriched map. -/
theorem open_truth_iff {D : Algebra ρ} (f : D.A ⟶ Truth.obj ρ) :
    IsOpen D (truthPredicate f) ↔ PreservesSup (D := D) (E := Truth.dcpo ρ) f := by
  constructor
  · intro h
    apply OmegaFunctor.ext
    let l := (completionFunctor.map f).arrow ≫ (Truth.dcpo ρ).a.arrow
    let r := D.a.arrow ≫ f.arrow
    change l = r
    have he {T : C} (I : T ⟶ (obj D.A).carrier) : Truth.Holds ρ (I ≫ l) ↔
      Truth.Holds ρ (I ≫ r) := by
      dsimp only [l, r]
      rw [holds_truth_sup]
      constructor
      · rintro ⟨U, e, he, x, hx, hxt⟩
        have hsup := (algebra_sup_le D I (I ≫ D.a.arrow)).mp (D.A.refl _) e x hx
        have ht := (Truth.relates_iff ..).mp (f.map_rel hsup) (𝟙 U)
        apply holds_of_cover e
        simpa only [Category.id_comp, Category.assoc] using ht (by
          simpa only [Category.id_comp] using hxt)
      · intro ht
        have h' := h.inaccessible (toUnit T) I ((holds_truthPredicate ..).mpr (by
          simpa only [Category.assoc] using ht))
        exact h'.map fun _ _ ⟨x, hx, hxt⟩ => ⟨x, hx, (holds_truthPredicate ..).mp hxt⟩
    exact Truth.separated ρ ((Truth.relates_iff ..).mpr fun _ e => (he e).mp)
      ((Truth.relates_iff ..).mpr fun _ e => (he e).mpr)
  · intro h
    refine ⟨?_, ?_⟩
    · intro T j x y hxy hx
      rw [holds_truthPredicate] at hx ⊢
      have he := (Truth.relates_iff ..).mp (f.map_rel hxy) (𝟙 T)
      simpa only [Category.id_comp] using he (by simpa only [Category.id_comp] using hx)
    · intro T j I hI
      rw [holds_truthPredicate, Category.assoc] at hI
      have he := congrArg (fun g : obj D.A ⟶ Truth.obj ρ => I ≫ g.arrow) h
      rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp] at he
      rw [← he, holds_truth_sup] at hI
      exact hI.map fun _ _ ⟨x, hx, hxt⟩ => ⟨x, hx, (holds_truthPredicate ..).mpr hxt⟩

/-- For each ideal, evaluating a Scott extension preserves terminal and
binary meets and every internally indexed join of upper predicates. -/
theorem extension_character (P : OmegaCat ρ) :
    Character.IsCharacter (InternalFrame.up P)
      (Family.transpose (extension P (Upper.family P))) := by
  have he : Family.transpose (extension P (Upper.family P)) = pairFamily P (family P) := by
    apply Matrix.eq_of_pairs
    intro T U I
    change Family.Holds (Family.transpose (extension P (Upper.family P))) U I ↔
      Family.Holds (pairFamily P (family P)) U I
    rw [Family.holds_transpose, holds_extension, pairFamily_holds, pairs_iff]
  rw [he]
  have h := isIdeal P (𝟙 (obj P).carrier)
  have hi : Family.changeParam (family P) (𝟙 (obj P).carrier) = family P := by
    apply Matrix.eq_of_pairs
    intro T p j
    exact (Family.holds_changeParam ..).trans (by rw [Category.comp_id])
  rw [hi] at h
  exact pair_isCharacter P h

end EffectiveDomainTheory.Scott
