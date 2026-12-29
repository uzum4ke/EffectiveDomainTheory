import EffectiveDomainTheory.OrderTheory.IdealCompletion
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Ideal suprema and the Eilenberg–Moore category (§8.2)

The enriched supremum has principal ideal as right adjoint. The two
algebra laws follow from this adjunction in the locally ordered category;
the multiplication is the enriched union of a directed family of ideals.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open OmegaFunctor

variable {C : Type u} [Category.{v} C] [CategoryTheory.Regular C]
variable [CartesianMonoidalCategory C] [MonoidalClosed C] {Ω Γ : C}
variable {ρ : SubobjectRepresentableBy Ω} {P Q R : OmegaCat ρ}

abbrev Algebra (ρ : SubobjectRepresentableBy Ω) :=
  Monad.Algebra (completionMonad (ρ := ρ))

theorem leftAdjoint_unique {l l' : P ⟶ Q} {r : Q ⟶ P}
    (sep : Q.IsSeparated) (hl : IsAdjoint l r) (hl' : IsAdjoint l' r) : l = l' := by
  apply eq_of_le_of_le sep
  · intro T x
    exact ((isAdjoint_iff ..).mp hl _ _).mpr (((isAdjoint_iff ..).mp hl' _ _).mp (Q.refl _))
  · intro T x
    exact ((isAdjoint_iff ..).mp hl' _ _).mpr (((isAdjoint_iff ..).mp hl _ _).mp (Q.refl _))

theorem adjoint_comp {l : P ⟶ Q} {r : Q ⟶ P} {l' : Q ⟶ R} {r' : R ⟶ Q}
    (h : IsAdjoint l r) (h' : IsAdjoint l' r') : IsAdjoint (l ≫ l') (r' ≫ r) := by
  apply (isAdjoint_iff ..).mpr
  intro T x z
  change R.relates (x ≫ l.arrow ≫ l'.arrow) z ↔ P.relates x (z ≫ r'.arrow ≫ r.arrow)
  simp only [← Category.assoc x, ← Category.assoc z]
  exact ((isAdjoint_iff ..).mp h' _ _).trans ((isAdjoint_iff ..).mp h _ _)

theorem adjoint_map {l : P ⟶ Q} {r : Q ⟶ P} (h : IsAdjoint l r) :
    IsAdjoint (completionFunctor.map l) (completionFunctor.map r) := by
  have hu := map_monotone h.unit
  have hc := map_monotone h.counit
  change completionFunctor.map (𝟙 P) ≤ completionFunctor.map (l ≫ r) at hu
  change completionFunctor.map (r ≫ l) ≤ completionFunctor.map (𝟙 Q) at hc
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at hu
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at hc
  exact ⟨hu, hc⟩

theorem union_adjoint (P : OmegaCat ρ) :
    IsAdjoint (completionMonad.μ.app P) (yoneda (obj P)) := by
  constructor
  · intro T I
    apply (relates_iff ..).mpr
    intro U e J hJ
    change Mem (obj P) J (e ≫ I ≫ (completionMonad.μ.app P ≫ yoneda (obj P)).arrow)
    simp only [OmegaFunctor.arrow_comp, ← Category.assoc, mem_yoneda]
    apply (relates_iff ..).mpr
    intro V d p hp
    change Mem P p (d ≫ (e ≫ I) ≫ (completionMonad.μ.app P).arrow)
    rw [← Category.assoc d, mem_union]
    have hJ' : Mem (obj P) J (e ≫ I) := by
      simpa only [OmegaFunctor.id, OmegaFunctor.ofArrow, Category.comp_id] using hJ
    exact IndexedLogic.Locally.here ⟨d ≫ J, by
      simpa only [Category.id_comp, Category.assoc] using
        And.intro (mem_reindex (obj P) hJ' d) hp⟩
  · change yoneda (obj P) ≫ completionMonad.μ.app P ≤ 𝟙 (obj P)
    rw [completionMonad.left_unit]

/-- The unit law and the enriched hom condition already force the map to
compute supremum, and force the base Ω-category to be separated. -/
theorem retract_yoneda_recognition (a : obj P ⟶ P) (unit : yoneda P ≫ a = 𝟙 P) :
    P.IsSeparated ∧ IsAdjoint a (yoneda P) := by
  have value {T : C} (x : T ⟶ P.carrier) : (x ≫ (yoneda P).arrow) ≫ a.arrow = x := by
    rw [Category.assoc]
    change x ≫ (yoneda P ≫ a).arrow = x
    rw [unit]
    exact Category.comp_id _
  constructor
  · intro T x y h k
    have e := separated P ((yoneda_fullyFaithful ..).mpr h) ((yoneda_fullyFaithful ..).mpr k)
    exact (value x).symm.trans ((congrArg (· ≫ a.arrow) e).trans (value y))
  · apply (isAdjoint_iff ..).mpr
    intro T I x
    constructor
    · intro h
      apply (relates_iff ..).mpr
      intro U e p hp
      have h' := a.map_rel ((yoneda_relates ..).mpr hp)
      rw [value] at h'
      rw [← Category.assoc, mem_yoneda]
      exact P.trans h' (by simpa only [Category.assoc] using P.reindex e h)
    · intro h
      have h' := a.map_rel h
      rw [value] at h'
      exact h'

theorem algebra_separated (D : Algebra ρ) : D.A.IsSeparated :=
  (retract_yoneda_recognition D.a D.unit).1

theorem algebra_sup_adjoint (D : Algebra ρ) : IsAdjoint D.a (yoneda D.A) :=
  (retract_yoneda_recognition D.a D.unit).2

/-- A separated Ω-category equipped with internal ideal suprema determines
an algebra. Associativity is uniqueness of two left adjoints to the same
right adjoint, using naturality of Yoneda. -/
def algebraOfSup (a : obj P ⟶ P) (sep : P.IsSeparated) (adj : IsAdjoint a (yoneda P)) :
    Algebra ρ where
  A := P
  a := a
  unit := by
    apply eq_of_le_of_le sep adj.counit
    intro T x
    have h := adj.unit (x ≫ (yoneda P).arrow)
    apply (yoneda_fullyFaithful ..).mp
    simpa only [OmegaFunctor.comp, OmegaFunctor.ofArrow, OmegaFunctor.id, Category.comp_id,
      Category.assoc] using h
  assoc := by
    have l := adjoint_comp (union_adjoint P) adj
    have r := adjoint_comp (adjoint_map adj) adj
    have right : yoneda P ≫ yoneda (obj P) = yoneda P ≫ completionFunctor.map (yoneda P) :=
      completionMonad.η.naturality (yoneda P)
    rw [← right] at r
    exact leftAdjoint_unique sep l r

/-- The least-upper-bound property tested in every context. -/
theorem algebra_sup_le (D : Algebra ρ) (I : Γ ⟶ (obj D.A).carrier) (x : Γ ⟶ D.A.carrier) :
    D.A.relates (I ≫ D.a.arrow) x ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ D.A.carrier),
      Mem D.A p (e ≫ I) → D.A.relates p (e ≫ x) := by
  rw [(isAdjoint_iff ..).mp (algebra_sup_adjoint D), relates_iff]
  simp only [← Category.assoc, mem_yoneda]

/-- The algebra hom equation is exactly preservation of ideal suprema. -/
abbrev PreservesSup {D E : Algebra ρ} (f : D.A ⟶ E.A) : Prop :=
  completionFunctor.map f ≫ E.a = D.a ≫ f

instance {D E : Algebra ρ} : Preorder (D ⟶ E) where
  le f g := f.f ≤ g.f
  le_refl f := le_rfl (a := f.f)
  le_trans _ _ _ h k := le_trans h k

/-- Free directed completion, as a locally ordered hom equivalence. -/
def freeHomOrderIso (P : OmegaCat ρ) (D : Algebra ρ) :
    ((completionMonad.free.obj P) ⟶ D) ≃o (P ⟶ D.A) where
  toEquiv := completionMonad.adj.homEquiv P D
  map_rel_iff' := by
    intro f g
    let e := completionMonad.adj.homEquiv P D
    have forward (h : completionMonad.free.obj P ⟶ D) : e h = yoneda P ≫ h.f := by
      dsimp only [e, Monad.adj]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    have backward (h : P ⟶ D.A) : (e.symm h).f = completionFunctor.map h ≫ D.a := by
      dsimp only [e, Monad.adj]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    change e f ≤ e g ↔ f.f ≤ g.f
    constructor
    · intro h
      have ih := comp_mono (map_monotone h) (le_rfl (a := D.a))
      change completionFunctor.map (e f) ≫ D.a ≤ completionFunctor.map (e g) ≫ D.a at ih
      rw [← backward, ← backward, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ih
      exact ih
    · intro h
      rw [forward, forward]
      exact comp_mono (le_rfl (a := yoneda P)) h

end EffectiveDomainTheory.Ideal
