import EffectiveDomainTheory.OrderTheory.Dcpo

/-!
# Approximation as a right extension (§9)

The way-below distributor is the right extension of ideal membership
along the companion of the supremum map. Its source argument is the
element being approximated and its target argument is the approximant.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C]
variable [CartesianMonoidalCategory C] [MonoidalClosed C] {Ω Γ Δ : C}
variable {ρ : SubobjectRepresentableBy Ω}

def wayBelow (D : Algebra ρ) : Distributor D.A D.A :=
  Distributor.rightExtension (Distributor.companion D.a) (membership D.A)

theorem wayBelow_iff (D : Algebra ρ) (p x : Γ ⟶ D.A.carrier) :
    (wayBelow D).Holds p x ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (obj D.A).carrier),
      D.A.relates (e ≫ x) (I ≫ D.a.arrow) → Mem D.A (e ≫ p) I := by
  rw [wayBelow, Distributor.rightExtension_holds]
  simp only [Distributor.companion_holds]
  rfl

theorem wayBelow_le (D : Algebra ρ) {p x : Γ ⟶ D.A.carrier} (h : (wayBelow D).Holds p x) :
    D.A.relates p x := by
  have hu : (x ≫ (yoneda D.A).arrow) ≫ D.a.arrow = x := by
    rw [Category.assoc, ← arrow_comp, D.unit, arrow_id, Category.comp_id]
  exact (mem_yoneda ..).mp (by
    have hh := (wayBelow_iff ..).mp h (𝟙 Γ) (x ≫ (yoneda D.A).arrow)
    simp only [Category.id_comp, hu] at hh
    exact hh (D.A.refl x))

def approximation (D : Algebra ρ) (hi : IsIdeal D.A (wayBelow D).relation) :
    D.A ⟶ obj D.A :=
  ofArrow (encode D.A (wayBelow D).relation hi) (by
    intro T x y h
    apply (relates_iff ..).mpr
    intro V e p hp
    simp only [← Category.assoc e, mem_encode] at hp ⊢
    exact (wayBelow D).upper hp (D.A.reindex e h))

@[simp] theorem mem_approximation (D : Algebra ρ) (hi : IsIdeal D.A (wayBelow D).relation)
    (p x : Γ ⟶ D.A.carrier) :
    Mem D.A p (x ≫ (approximation D hi).arrow) ↔ (wayBelow D).Holds p x :=
  mem_encode D.A (wayBelow D).relation hi p x

structure IsContinuous (D : Algebra ρ) : Prop where
  ideal : IsIdeal D.A (wayBelow D).relation
  reconstruct : approximation D ideal ≫ D.a = 𝟙 D.A

theorem approximation_adj (D : Algebra ρ) (h : IsContinuous D) :
    IsAdjoint (approximation D h.ideal) D.a := by
  apply (isAdjoint_iff ..).mpr
  intro T x I
  constructor
  · intro hx
    have h' := D.a.map_rel hx
    rw [Category.assoc, ← arrow_comp, h.reconstruct, arrow_id, Category.comp_id] at h'
    exact h'
  · intro hx
    apply (relates_iff ..).mpr
    intro V e p hp
    rw [← Category.assoc, mem_approximation] at hp
    have hh := (wayBelow_iff ..).mp hp (𝟙 V) (e ≫ I)
    simp only [Category.id_comp] at hh
    exact hh (by simpa only [Category.assoc] using D.A.reindex e hx)

theorem adjoint_section (D : Algebra ρ) {f : D.A ⟶ obj D.A} (h : IsAdjoint f D.a) :
    f ≫ D.a = 𝟙 D.A := by
  apply eq_of_le_of_le (algebra_separated D) _ h.unit
  intro T x
  have split : (x ≫ (yoneda D.A).arrow) ≫ D.a.arrow = x := by
    rw [Category.assoc, ← arrow_comp, D.unit, arrow_id, Category.comp_id]
  have hf := ((isAdjoint_iff ..).mp h x (x ≫ (yoneda D.A).arrow)).mpr
    (by rw [split]; exact D.A.refl x)
  have ha := D.a.map_rel hf
  rw [split] at ha
  simpa only [OmegaFunctor.comp, ofArrow, OmegaFunctor.id, Category.comp_id, Category.assoc]
    using ha

theorem adjoint_matrix (D : Algebra ρ) {f : D.A ⟶ obj D.A}
    (h : IsAdjoint f D.a) : kleisliMatrix f = wayBelow D := by
  apply Distributor.ext_holds
  intro T p x
  rw [kleisliMatrix_holds, wayBelow_iff]
  constructor
  · intro hp U e I he
    have hm := ((isAdjoint_iff ..).mp h (e ≫ x) I).mpr he
    exact mem_mono hm (by simpa only [Category.assoc] using mem_reindex D.A hp e)
  · intro hp
    have split : (x ≫ f.arrow) ≫ D.a.arrow = x := by
      rw [Category.assoc, ← arrow_comp, adjoint_section D h, arrow_id, Category.comp_id]
    have hh := hp (𝟙 T) (x ≫ f.arrow)
    simp only [Category.id_comp, split] at hh
    exact hh (D.A.refl x)

theorem continuous_iff_adjoint (D : Algebra ρ) :
    IsContinuous D ↔ ∃ f : D.A ⟶ obj D.A, IsAdjoint f D.a := by
  refine ⟨fun h => ⟨approximation D h.ideal, approximation_adj D h⟩, ?_⟩
  rintro ⟨f, hf⟩
  have hm := congrArg Distributor.relation (adjoint_matrix D hf)
  have hi : IsIdeal D.A (wayBelow D).relation := hm ▸ isIdeal D.A f.arrow
  have he : approximation D hi = f := by
    apply kleisliMatrix_injective
    rw [adjoint_matrix D hf]
    apply Distributor.ext_holds
    intro T p x
    rw [kleisliMatrix_holds, mem_approximation]
  exact ⟨hi, he.symm ▸ adjoint_section D hf⟩

theorem approximation_deflationary (D : Algebra ρ) (h : IsContinuous D) :
    D.a ≫ approximation D h.ideal ≤ 𝟙 (obj D.A) :=
  (approximation_adj D h).counit

/-- An enriched left adjoint between dcpos preserves ideal suprema. -/
theorem leftAdjoint_preservesSup {D E : Algebra ρ} {f : D.A ⟶ E.A} {g : E.A ⟶ D.A}
    (h : IsAdjoint f g) : PreservesSup f := by
  have hl := adjoint_comp (adjoint_map h) (algebra_sup_adjoint E)
  have hr := adjoint_comp (algebra_sup_adjoint D) h
  have right : g ≫ yoneda D.A = yoneda E.A ≫ completionFunctor.map g :=
    completionMonad.η.naturality g
  rw [right] at hr
  exact leftAdjoint_unique (algebra_separated E) hl hr

def approximationScott (D : Algebra ρ) (h : IsContinuous D) :
    D ⟶ completionMonad.free.obj D.A where
  f := approximation D h.ideal
  h := leftAdjoint_preservesSup (approximation_adj D h)

/-- Compact elements form the diagonal of the approximation distributor. -/
def compactLocus (D : Algebra ρ) : Subobject D.A.carrier :=
  IndexedLogic.pull (lift (𝟙 D.A.carrier) (𝟙 D.A.carrier)) (wayBelow D).relation

@[simp] theorem compact_iff (D : Algebra ρ) (p : Γ ⟶ D.A.carrier) :
    (compactLocus D).Factors p ↔ (wayBelow D).Holds p p := by
  simp only [compactLocus, IndexedLogic.holds_pull, comp_lift, Category.comp_id]

end EffectiveDomainTheory.Ideal
