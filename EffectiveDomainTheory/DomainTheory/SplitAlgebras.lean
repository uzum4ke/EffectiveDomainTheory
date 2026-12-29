import EffectiveDomainTheory.DomainTheory.SubmonadAlgebras
import EffectiveDomainTheory.OrderTheory.Distributors

/-!
# Split algebras and approximation as adjunctions (§11, Proposition 11.2, §11.1)

An algebra is continuous, or split, when its structure map `a` has a section in the
algebra category: an algebra map `t : (A, a) → (D A, μ_A)` with `a t = id`. A section of
the underlying arrow alone is not this datum.

Proposition 11.2 identifies split algebras with those whose structure map has a left
adjoint, `t ⊣ a ⊣ η_A`; the left adjoint is then the algebra-homomorphic section. The
arguments use only the KZ adjoint string `D η ⊣ μ ⊣ η D` and preservation of selected
suprema by left adjoints. A retract of a free algebra is split, with
`t = D q ∘ D η_B ∘ s`.

The way-below distributor is the right extension `W_A = Ran_{a_*}(η_A^*)`; with a left
adjoint it is membership in `t(x)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ) {P Q : OmegaCat ρ}

/-- `D η_P ⊣ μ_P`, the other half of the KZ adjoint string `D η ⊣ μ ⊣ η D`. Its counit
`μ_P ∘ D η_P ≤ id` is the counit inequality of the free adjunction. -/
theorem map_unit_adjoint (P : OmegaCat ρ) : IsAdjoint (D.map (D.unit P)) (D.mult P) := by
  constructor
  · change 𝟙 (D.obj P) ≤ D.map (D.unit P) ≫ D.mult P
    exact (show D.map (D.unit P) ≫ D.mult P = 𝟙 _ from D.monad.right_unit P).symm.le
  · intro T K
    change (D.obj (D.obj P)).relates (K ≫ (D.mult P).arrow ≫ (D.map (D.unit P)).arrow)
      (K ≫ 𝟙 _)
    rw [Category.comp_id]
    apply (D.relates_iff ..).mpr
    intro U e L hL
    rw [← Category.assoc, ← Category.assoc, D.mem_map] at hL
    obtain ⟨V, d, hd, p, hp, hLp⟩ := hL
    rw [← Category.assoc, D.mem_mult] at hp
    obtain ⟨W, c, hc, I, hI, hpI⟩ := hp
    apply D.mem_reflect (c ≫ d)
    have hrel : (D.obj P).relates ((c ≫ d) ≫ L) I := by
      have h₁ := (D.obj P).reindex c hLp
      have h₂ := (D.unit_relates P (c ≫ p) I).mpr hpI
      exact (D.obj P).trans (by simpa only [Category.assoc] using h₁)
        (by simpa only [Category.assoc] using h₂)
    exact D.lower hrel (by simpa only [Category.assoc] using hI)

/-- A left adjoint between algebras preserves the selected suprema. -/
theorem leftAdjoint_preservesSup {X Y : D.Algebra} {f : X.A ⟶ Y.A} {g : Y.A ⟶ X.A}
    (h : IsAdjoint f g) : D.PreservesSup (X := X) (Y := Y) f := by
  have hl := Ideal.adjoint_comp (D.adjoint_map h) (D.algebra_sup_adjoint Y)
  have hr := Ideal.adjoint_comp (D.algebra_sup_adjoint X) h
  have right : g ≫ D.unit X.A = D.unit Y.A ≫ D.map g := D.monad.η.naturality g
  rw [right] at hr
  exact Ideal.leftAdjoint_unique (D.algebra_separated Y) hl hr

/-- A left adjoint of the structure map is a section of it. -/
theorem adjoint_section (X : D.Algebra) {t : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a) :
    t ≫ X.a = 𝟙 X.A := by
  have hu : D.unit X.A ≫ X.a = 𝟙 X.A := X.unit
  apply eq_of_le_of_le (D.algebra_separated X) _ h.unit
  intro T x
  have split : (x ≫ (D.unit X.A).arrow) ≫ X.a.arrow = x := by
    rw [Category.assoc, ← arrow_comp, hu, arrow_id, Category.comp_id]
  have hf := ((isAdjoint_iff ..).mp h x (x ≫ (D.unit X.A).arrow)).mpr
    (by rw [split]; exact X.A.refl x)
  have ha := X.a.map_rel hf
  rw [split] at ha
  simpa only [OmegaFunctor.comp, ofArrow, OmegaFunctor.id, Category.comp_id,
    Category.assoc] using ha

/-- A section of the structure map lies below the unit, by `a ⊣ η_A`. -/
theorem section_le_unit (X : D.Algebra) {t : X.A ⟶ D.obj X.A} (h : t ≫ X.a = 𝟙 X.A) :
    t ≤ D.unit X.A := by
  intro T x
  apply ((isAdjoint_iff ..).mp (D.algebra_sup_adjoint X) _ _).mp
  rw [Category.assoc, ← arrow_comp, h, arrow_id, Category.comp_id]
  exact X.A.refl x

/-- An algebra-homomorphic section of the structure map is its left adjoint:
`t(a I) = ⋃_{x ∈ I} t(x) ⊆ I`. -/
theorem adjoint_of_section (X : D.Algebra) (t : X ⟶ D.monad.free.obj X.A)
    (h : t.f ≫ X.a = 𝟙 X.A) : IsAdjoint t.f X.a where
  unit := by
    change 𝟙 X.A ≤ t.f ≫ X.a
    exact h.symm.le
  counit := by
    have hh : X.a ≫ t.f = D.map t.f ≫ D.mult X.A := t.h.symm
    change X.a ≫ t.f ≤ 𝟙 _
    rw [hh]
    have hm := OmegaFunctor.comp_mono (D.map_monotone (D.section_le_unit X h))
      (le_rfl (a := D.mult X.A))
    change D.map t.f ≫ D.mult X.A ≤ D.map (D.unit X.A) ≫ D.mult X.A at hm
    exact hm.trans (show D.map (D.unit X.A) ≫ D.mult X.A = 𝟙 _ from D.monad.right_unit X.A).le

/-- Definition 11.1: an algebra is continuous, or split, when its structure map has a section
in the algebra category, an algebra map `t : (A, a) → (D A, μ_A)` with `a t = id`. -/
def IsSplit (X : D.Algebra) : Prop :=
  ∃ t : X ⟶ D.monad.free.obj X.A, t.f ≫ X.a = 𝟙 X.A

/-- Proposition 11.2: an algebra is split precisely when its structure map has a left
adjoint, `t ⊣ a ⊣ η_A`. -/
theorem isSplit_iff_adjoint (X : D.Algebra) :
    D.IsSplit X ↔ ∃ t : X.A ⟶ D.obj X.A, IsAdjoint t X.a := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.f, D.adjoint_of_section X t ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨t, D.leftAdjoint_preservesSup (Y := D.monad.free.obj X.A) ht⟩,
      D.adjoint_section X ht⟩

/-- Proposition 11.2: for `t ⊣ a`, `a t = id`, `t a ≤ id`, `t ≤ η_A`, `t` is an algebra map,
and `μ_A (D t) t = t`. -/
theorem adjoint_triple (X : D.Algebra) {t : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a) :
    t ≫ X.a = 𝟙 X.A ∧ X.a ≫ t ≤ 𝟙 (D.obj X.A) ∧ t ≤ D.unit X.A ∧
      D.map t ≫ D.mult X.A = X.a ≫ t ∧ t ≫ D.map t ≫ D.mult X.A = t := by
  have hs := D.adjoint_section X h
  have hp : D.map t ≫ D.mult X.A = X.a ≫ t :=
    D.leftAdjoint_preservesSup (Y := D.monad.free.obj X.A) h
  refine ⟨hs, h.counit, D.section_le_unit X hs, hp, ?_⟩
  rw [hp, ← Category.assoc, hs, Category.id_comp]

/-- The structure map, as an algebra map out of the free algebra. -/
def supremum (X : D.Algebra) : D.monad.free.obj X.A ⟶ X where
  f := X.a
  h := X.assoc.symm

/-- A retract of a free algebra is split, with `t = D q ∘ D η_B ∘ s`. -/
theorem isSplit_of_free_retract (X : D.Algebra) {B : OmegaCat ρ}
    (s : X ⟶ D.monad.free.obj B) (q : D.monad.free.obj B ⟶ X) (h : s ≫ q = 𝟙 X) :
    D.IsSplit X := by
  apply (D.isSplit_iff_adjoint X).mpr
  refine ⟨s.f ≫ D.map (D.unit B) ≫ D.map q.f, ?_⟩
  have hs : D.map s.f ≫ D.mult B = X.a ≫ s.f := s.h
  have hq : D.map q.f ≫ X.a = D.mult B ≫ q.f := q.h
  have hsq : s.f ≫ q.f = 𝟙 X.A := congrArg Monad.Algebra.Hom.f h
  have ru : D.map (D.unit B) ≫ D.mult B = 𝟙 _ := D.monad.right_unit B
  have sec : (s.f ≫ D.map (D.unit B) ≫ D.map q.f) ≫ X.a = 𝟙 X.A := by
    rw [Category.assoc, Category.assoc, hq, ← Category.assoc (D.map (D.unit B)), ru,
      Category.id_comp, hsq]
  constructor
  · change 𝟙 X.A ≤ (s.f ≫ D.map (D.unit B) ≫ D.map q.f) ≫ X.a
    rw [sec]
  · change X.a ≫ s.f ≫ D.map (D.unit B) ≫ D.map q.f ≤ 𝟙 _
    rw [← Category.assoc, ← hs, Category.assoc]
    have hc := (D.map_unit_adjoint B).counit
    have hm := OmegaFunctor.comp_mono (le_rfl (a := D.map s.f))
      (OmegaFunctor.comp_mono hc (le_rfl (a := D.map q.f)))
    change D.map s.f ≫ (D.mult B ≫ D.map (D.unit B)) ≫ D.map q.f ≤
      D.map s.f ≫ 𝟙 _ ≫ D.map q.f at hm
    rw [Category.id_comp, ← D.map_comp, hsq, D.map_id] at hm
    simp only [Category.assoc] at hm
    exact hm

/-- Split algebras are exactly the retracts of free algebras. -/
theorem isSplit_iff_free_retract (X : D.Algebra) :
    D.IsSplit X ↔ ∃ (B : OmegaCat ρ) (s : X ⟶ D.monad.free.obj B)
      (q : D.monad.free.obj B ⟶ X), s ≫ q = 𝟙 X := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨X.A, t, D.supremum X, Monad.Algebra.Hom.ext ht⟩
  · rintro ⟨B, s, q, h⟩
    exact D.isSplit_of_free_retract X s q h

/-! ## Way-below by a universal property (§11.1) -/

/-- The way-below distributor `W_A = Ran_{a_*}(η_A^*)`. -/
def wayBelow (X : D.Algebra) : Distributor X.A X.A :=
  Distributor.rightExtension (Distributor.companion X.a) (Distributor.conjoint (D.unit X.A))

/-- `W_A(b, x) ⇔ ∀ I ∈ D A [x ≤ a I ⇒ b ∈ I]`. -/
theorem wayBelow_iff (X : D.Algebra) (b x : Γ ⟶ X.A.carrier) :
    (D.wayBelow X).Holds b x ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (D.obj X.A).carrier),
      X.A.relates (e ≫ x) (I ≫ X.a.arrow) → D.Mem X.A (e ≫ b) I := by
  rw [wayBelow, Distributor.rightExtension_holds]
  simp only [Distributor.companion_holds, Distributor.conjoint_holds]
  exact forall_congr' fun T => forall_congr' fun e => forall_congr' fun I =>
    imp_congr_right fun _ => D.unit_relates X.A (e ≫ b) I

/-- The universal property (11.1): `Φ a_* ≤ η_A^* ⇔ Φ ≤ W_A`. -/
theorem wayBelow_universal (X : D.Algebra) (Φ : Distributor X.A X.A) :
    (Distributor.companion X.a).comp Φ ≤ Distributor.conjoint (D.unit X.A) ↔
      Φ ≤ D.wayBelow X :=
  Distributor.rightExtension_adj _ _ _

/-- With a left adjoint `t ⊣ a`, way-below is membership in the approximating ideal:
`b ≪ x ⇔ b ∈ t(x)`. -/
theorem wayBelow_iff_mem (X : D.Algebra) {t : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a)
    (b x : Γ ⟶ X.A.carrier) : (D.wayBelow X).Holds b x ↔ D.Mem X.A b (x ≫ t.arrow) := by
  rw [wayBelow_iff]
  constructor
  · intro hb
    have hh := hb (𝟙 Γ) (x ≫ t.arrow)
    simp only [Category.id_comp] at hh
    apply hh
    rw [Category.assoc, ← arrow_comp, D.adjoint_section X h, arrow_id, Category.comp_id]
    exact X.A.refl x
  · intro hb T e I hx
    have hm := ((isAdjoint_iff ..).mp h (e ≫ x) I).mpr hx
    exact D.mem_mono hm (by simpa only [Category.assoc] using D.mem_reindex hb e)

end EffectiveDomainTheory.IdealSubmonad
