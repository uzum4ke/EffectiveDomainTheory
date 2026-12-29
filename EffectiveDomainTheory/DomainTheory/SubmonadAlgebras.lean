import EffectiveDomainTheory.DomainTheory.IdealSubmonad
import EffectiveDomainTheory.OrderTheory.Dcpo

/-!
# Algebras of an ideal submonad (§11, Definition 11.1)

For an ideal submonad `D` (for instance `JΣ`), an algebra is an Ω-category `A` with a
structure map `a : D A → A` satisfying the unit and multiplication laws. The KZ property
identifies `a` with the supremum of the selected ideals: `a ⊣ η_A`. Conversely a separated
Ω-category whose selected ideals have suprema, in the sense of this adjunction, is an
algebra. Algebra maps are the maps preserving the selected suprema, ordered pointwise.

These are the arguments of §8.2 for ordinary ideals, carried out for the restricted
monad: only the unit and multiplication formulas and the KZ inequality are used.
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
variable (D : IdealSubmonad ρ) {P Q R : OmegaCat ρ}

/-- Definition 11.1: algebras of the submonad, with algebra maps as morphisms. For `JΣ`
these are the computational domains `AΣ`. -/
abbrev Algebra := Monad.Algebra D.monad

@[simp] theorem map_id (P : OmegaCat ρ) : D.map (𝟙 P) = 𝟙 (D.obj P) := D.functor.map_id P

theorem map_comp (f : P ⟶ Q) (g : Q ⟶ R) : D.map (f ≫ g) = D.map f ≫ D.map g :=
  D.functor.map_comp f g

/-- The submonad is a locally monotone 2-functor, so it preserves adjunctions. -/
theorem adjoint_map {l : P ⟶ Q} {r : Q ⟶ P} (h : IsAdjoint l r) :
    IsAdjoint (D.map l) (D.map r) := by
  have hu := D.map_monotone h.unit
  have hc := D.map_monotone h.counit
  change D.map (𝟙 P) ≤ D.map (l ≫ r) at hu
  change D.map (r ≫ l) ≤ D.map (𝟙 Q) at hc
  rw [D.map_id, D.map_comp] at hu
  rw [D.map_id, D.map_comp] at hc
  exact ⟨hu, hc⟩

/-- The KZ adjunction `μ_P ⊣ η_{D P}`: the union of a selected ideal of selected ideals is
its least upper bound. -/
theorem mult_adjoint (P : OmegaCat ρ) : IsAdjoint (D.mult P) (D.unit (D.obj P)) := by
  constructor
  · intro T I
    change (D.obj (D.obj P)).relates (I ≫ 𝟙 _)
      (I ≫ (D.mult P).arrow ≫ (D.unit (D.obj P)).arrow)
    rw [Category.comp_id]
    apply (D.relates_iff ..).mpr
    intro U e J hJ
    simp only [← Category.assoc]
    rw [D.mem_unit]
    apply (D.relates_iff ..).mpr
    intro V d p hp
    rw [← Category.assoc, D.mem_mult]
    exact Locally.here ⟨d ≫ J, by
      simpa only [Category.id_comp, Category.assoc] using D.mem_reindex hJ d,
      by simpa only [Category.id_comp] using hp⟩
  · change D.unit (D.obj P) ≫ D.mult P ≤ 𝟙 (D.obj P)
    exact (show D.unit (D.obj P) ≫ D.mult P = 𝟙 _ from D.monad.left_unit P).le

/-- The unit law and the enriched hom condition already force the structure map to
compute suprema of selected ideals, and force the carrier to be separated. -/
theorem retract_unit_recognition (a : D.obj P ⟶ P) (unit : D.unit P ≫ a = 𝟙 P) :
    P.IsSeparated ∧ IsAdjoint a (D.unit P) := by
  have value {T : C} (x : T ⟶ P.carrier) : (x ≫ (D.unit P).arrow) ≫ a.arrow = x := by
    rw [Category.assoc]
    change x ≫ (D.unit P ≫ a).arrow = x
    rw [unit]
    exact Category.comp_id _
  constructor
  · intro T x y h k
    have e := D.separated P ((D.unit_fullyFaithful ..).mpr h) ((D.unit_fullyFaithful ..).mpr k)
    exact (value x).symm.trans ((congrArg (· ≫ a.arrow) e).trans (value y))
  · apply (isAdjoint_iff ..).mpr
    intro T I x
    constructor
    · intro h
      apply (D.relates_iff ..).mpr
      intro U e p hp
      have h' := a.map_rel ((D.unit_relates ..).mpr hp)
      rw [value] at h'
      rw [← Category.assoc, D.mem_unit]
      exact P.trans h' (by simpa only [Category.assoc] using P.reindex e h)
    · intro h
      have h' := a.map_rel h
      rw [value] at h'
      exact h'

/-- Every algebra is separated (Lemma 10.4). -/
theorem algebra_separated (X : D.Algebra) : X.A.IsSeparated :=
  (D.retract_unit_recognition X.a X.unit).1

/-- The structure map is the supremum: `a ⊣ η_A`. -/
theorem algebra_sup_adjoint (X : D.Algebra) : IsAdjoint X.a (D.unit X.A) :=
  (D.retract_unit_recognition X.a X.unit).2

/-- A separated Ω-category with suprema of its selected ideals determines an algebra.
Associativity is uniqueness of two left adjoints to the same right adjoint. -/
def algebraOfSup (a : D.obj P ⟶ P) (sep : P.IsSeparated) (adj : IsAdjoint a (D.unit P)) :
    D.Algebra where
  A := P
  a := a
  unit := by
    apply eq_of_le_of_le sep adj.counit
    intro T x
    have h := adj.unit (x ≫ (D.unit P).arrow)
    apply (D.unit_fullyFaithful ..).mp
    simpa only [OmegaFunctor.comp, OmegaFunctor.ofArrow, OmegaFunctor.id, Category.comp_id,
      Category.assoc] using h
  assoc := by
    have l := Ideal.adjoint_comp (D.mult_adjoint P) adj
    have r := Ideal.adjoint_comp (D.adjoint_map adj) adj
    have right : D.unit P ≫ D.unit (D.obj P) = D.unit P ≫ D.map (D.unit P) :=
      D.monad.η.naturality (D.unit P)
    rw [← right] at r
    exact Ideal.leftAdjoint_unique sep l r

@[simp] theorem algebraOfSup_A (a : D.obj P ⟶ P) (sep : P.IsSeparated)
    (adj : IsAdjoint a (D.unit P)) : (D.algebraOfSup a sep adj).A = P := rfl

@[simp] theorem algebraOfSup_a (a : D.obj P ⟶ P) (sep : P.IsSeparated)
    (adj : IsAdjoint a (D.unit P)) : (D.algebraOfSup a sep adj).a = a := rfl

/-- The least-upper-bound property, tested in every context. -/
theorem algebra_sup_le (X : D.Algebra) (I : Γ ⟶ (D.obj X.A).carrier) (x : Γ ⟶ X.A.carrier) :
    X.A.relates (I ≫ X.a.arrow) x ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.A.carrier),
      D.Mem X.A p (e ≫ I) → X.A.relates p (e ≫ x) := by
  rw [(isAdjoint_iff ..).mp (D.algebra_sup_adjoint X)]
  change (D.obj X.A).relates I (x ≫ (D.unit X.A).arrow) ↔ _
  rw [D.relates_iff]
  simp only [← Category.assoc, D.mem_unit]

/-- Every member of a selected ideal lies below its supremum. -/
theorem le_sup (X : D.Algebra) {I : Γ ⟶ (D.obj X.A).carrier} {p : Γ ⟶ X.A.carrier}
    (h : D.Mem X.A p I) : X.A.relates p (I ≫ X.a.arrow) := by
  have hh := (D.algebra_sup_le X I (I ≫ X.a.arrow)).mp (X.A.refl _) (𝟙 Γ) p
    (by simpa only [Category.id_comp] using h)
  simpa only [Category.id_comp] using hh

/-- The algebra-map equation is exactly preservation of the selected suprema. -/
abbrev PreservesSup {X Y : D.Algebra} (f : X.A ⟶ Y.A) : Prop :=
  D.map f ≫ Y.a = X.a ≫ f

instance {X Y : D.Algebra} : Preorder (X ⟶ Y) where
  le f g := f.f ≤ g.f
  le_refl f := le_rfl (a := f.f)
  le_trans _ _ _ h k := le_trans h k

/-- Free algebras, as a locally ordered hom equivalence. -/
def freeHomOrderIso (P : OmegaCat ρ) (X : D.Algebra) :
    ((D.monad.free.obj P) ⟶ X) ≃o (P ⟶ X.A) where
  toEquiv := D.monad.adj.homEquiv P X
  map_rel_iff' := by
    intro f g
    let e := D.monad.adj.homEquiv P X
    have forward (h : D.monad.free.obj P ⟶ X) : e h = D.unit P ≫ h.f := by
      dsimp only [e, Monad.adj]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    have backward (h : P ⟶ X.A) : (e.symm h).f = D.map h ≫ X.a := by
      dsimp only [e, Monad.adj]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    change e f ≤ e g ↔ f.f ≤ g.f
    constructor
    · intro h
      have ih := comp_mono (D.map_monotone h) (le_rfl (a := X.a))
      change D.map (e f) ≫ X.a ≤ D.map (e g) ≫ X.a at ih
      rw [← backward, ← backward, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ih
      exact ih
    · intro h
      rw [forward, forward]
      exact comp_mono (le_rfl (a := D.unit P)) h

end EffectiveDomainTheory.IdealSubmonad
