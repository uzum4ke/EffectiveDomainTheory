import EffectiveDomainTheory.Foundations.IndexedLogic
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice

/-!
# Internal Ω-categories and enriched functors (§7)

The object of hom-values is the represented classifier Ω. In each context,
its category of values is the fiber of subobjects, with monoidal tensor ∧.
The clauses below give enriched units, compositions and functor hom-maps
in those fibers, induced by a single internal hom arrow.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.SemilatticeInf
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ Δ : C}

/-- A category internal to the Ω-enrichment: its hom is Ω-valued, and the
composition and unit are maps in the indicated truth-value fibers. -/
structure OmegaCat (ρ : SubobjectRepresentableBy Ω) where
  carrier : C
  hom : carrier ⊗ carrier ⟶ Ω
  unit {Γ : C} (x : Γ ⟶ carrier) :
    (⊤ : Subobject Γ) ⟶ pull (lift x x) (ρ.homEquiv hom)
  multiply {Γ : C} (x y z : Γ ⟶ carrier) :
    (pull (lift x y) (ρ.homEquiv hom) ⊓ pull (lift y z) (ρ.homEquiv hom)) ⟶
      pull (lift x z) (ρ.homEquiv hom)

namespace OmegaCat

variable {ρ : SubobjectRepresentableBy Ω}

abbrev matrix (P : OmegaCat ρ) : Subobject (P.carrier ⊗ P.carrier) := ρ.homEquiv P.hom

abbrev homValue (P : OmegaCat ρ) (x y : Γ ⟶ P.carrier) : Subobject Γ :=
  pull (lift x y) P.matrix

/-- Truth of an enriched hom at generalized elements. This is not an order
assumed on the external set of global elements. -/
abbrev relates (P : OmegaCat ρ) (x y : Γ ⟶ P.carrier) : Prop :=
  P.matrix.Factors (lift x y)

theorem refl (P : OmegaCat ρ) (x : Γ ⟶ P.carrier) : P.relates x x := by
  have h := (le_iff_holds.mp (leOfHom (P.unit x))) (𝟙 Γ) (holds_top _)
  simpa only [Category.id_comp] using (holds_pull ..).mp h

theorem trans (P : OmegaCat ρ) {x y z : Γ ⟶ P.carrier}
    (hxy : P.relates x y) (hyz : P.relates y z) : P.relates x z := by
  have h : (P.homValue x y ⊓ P.homValue y z).Factors (𝟙 Γ) := by
    simpa only [holds_inf, holds_pull, Category.id_comp] using And.intro hxy hyz
  simpa only [Category.id_comp] using
    (holds_pull ..).mp ((le_iff_holds.mp (leOfHom (P.multiply x y z))) (𝟙 Γ) h)

theorem reindex (P : OmegaCat ρ) (e : Δ ⟶ Γ) {x y : Γ ⟶ P.carrier}
    (h : P.relates x y) : P.relates (e ≫ x) (e ≫ y) := by
  change P.matrix.Factors (lift (e ≫ x) (e ≫ y))
  rw [← comp_lift]
  exact holds_precomp h e

theorem reflect (P : OmegaCat ρ) (e : Δ ⟶ Γ) [IsRegularEpi e] {x y : Γ ⟶ P.carrier}
    (h : P.relates (e ≫ x) (e ≫ y)) : P.relates x y := by
  change P.matrix.Factors (lift (e ≫ x) (e ≫ y)) at h
  rw [← comp_lift] at h
  exact holds_of_cover e h

/-- Construct an Ω-category by classifying its hom matrix. The test at the
inclusion of a subobject gives the required enriched hom-morphism. -/
abbrev ofMatrix {A : C} (M : Subobject (A ⊗ A))
    (identity : ∀ ⦃T : C⦄ (x : T ⟶ A), M.Factors (lift x x))
    (composition : ∀ ⦃T : C⦄ {x y z : T ⟶ A},
      M.Factors (lift x y) → M.Factors (lift y z) → M.Factors (lift x z)) : OmegaCat ρ where
  carrier := A
  hom := ρ.homEquiv.symm M
  unit x := homOfLE (le_iff_holds.mpr fun _ e _ => by
    have hc : ρ.homEquiv (ρ.homEquiv.symm M) = M := ρ.homEquiv.apply_symm_apply M
    change (pull (lift x x) (ρ.homEquiv (ρ.homEquiv.symm M))).Factors e
    rw [hc, holds_pull, comp_lift]
    exact identity (e ≫ x))
  multiply x y z := homOfLE (le_iff_holds.mpr fun _ e h => by
    have test (a b : _ ⟶ A) :
        (pull (lift a b) (ρ.homEquiv (ρ.homEquiv.symm M))).Factors e ↔
          M.Factors (lift (e ≫ a) (e ≫ b)) := by
      have hc : ρ.homEquiv (ρ.homEquiv.symm M) = M := ρ.homEquiv.apply_symm_apply M
      rw [hc, holds_pull, comp_lift]
    obtain ⟨h₁, h₂⟩ := (Subobject.inf_factors e).mp h
    exact (test x z).mpr (composition ((test x y).mp h₁) ((test y z).mp h₂)))

@[simp] theorem matrix_ofMatrix {A : C} (M : Subobject (A ⊗ A)) (i c) :
    (ofMatrix (ρ := ρ) M i c).matrix = M := Equiv.apply_symm_apply ρ.homEquiv M

/-- The given internal Ω-category at a test context is an actual enriched
category over the meet-monoidal category of truth values in that context. -/
def Fiber (P : OmegaCat ρ) (T : C) := T ⟶ P.carrier

abbrev Fiber.arrow {P : OmegaCat ρ} {T : C} (x : P.Fiber T) : T ⟶ P.carrier := x

instance fiberEnriched (P : OmegaCat ρ) (T : C) :
    EnrichedCategory (Subobject T) (P.Fiber T) where
  Hom x y := P.homValue x.arrow y.arrow
  id x := P.unit x.arrow
  comp x y z := P.multiply x.arrow y.arrow z.arrow
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

def IsSeparated (P : OmegaCat ρ) : Prop :=
  ∀ ⦃T : C⦄ {x y : T ⟶ P.carrier}, P.relates x y → P.relates y x → x = y

/-- The one-object Ω-category, the weight domain for enriched presheaves. -/
def unitCategory (ρ : SubobjectRepresentableBy Ω) : OmegaCat ρ :=
  ofMatrix (⊤ : Subobject (𝟙_ C ⊗ 𝟙_ C)) (fun _ _ => holds_top _)
    (by intro T x y z _ _; exact holds_top _)

end OmegaCat

/-- Internal enriched functors. Their pointwise hom maps live in the truth
fiber of the varying context. -/
structure OmegaFunctor {ρ : SubobjectRepresentableBy Ω} (P Q : OmegaCat ρ) where
  arrow : P.carrier ⟶ Q.carrier
  mapHom {T : C} (x y : T ⟶ P.carrier) :
    P.homValue x y ⟶ Q.homValue (x ≫ arrow) (y ≫ arrow)

namespace OmegaFunctor

variable {ρ : SubobjectRepresentableBy Ω} {P Q R : OmegaCat ρ}

theorem map_rel (f : OmegaFunctor P Q) {x y : Γ ⟶ P.carrier} (h : P.relates x y) :
    Q.relates (x ≫ f.arrow) (y ≫ f.arrow) := by
  have ha : (P.homValue x y).Factors (𝟙 Γ) := (holds_pull ..).mpr (by
    simpa only [Category.id_comp] using h)
  simpa only [Category.id_comp] using
    (holds_pull ..).mp ((le_iff_holds.mp (leOfHom (f.mapHom x y))) (𝟙 Γ) ha)

abbrev ofArrow (f : P.carrier ⟶ Q.carrier)
    (h : ∀ ⦃T : C⦄ {x y : T ⟶ P.carrier}, P.relates x y → Q.relates (x ≫ f) (y ≫ f)) :
    OmegaFunctor P Q where
  arrow := f
  mapHom x y := homOfLE (le_iff_holds.mpr fun _ e he => by
    simp only [holds_pull, comp_lift] at he ⊢
    simpa only [OmegaCat.relates, Category.assoc] using h he)

/-- The underlying arrow induces a Mathlib enriched functor in every fiber. -/
def atContext (f : OmegaFunctor P Q) (T : C) :
    EnrichedFunctor (Subobject T) (P.Fiber T) (Q.Fiber T) where
  obj x := x.arrow ≫ f.arrow
  map x y := f.mapHom x.arrow y.arrow
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

@[ext] theorem ext {f g : OmegaFunctor P Q} (h : f.arrow = g.arrow) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      dsimp at h
      subst g
      congr
      funext T x y
      apply Subsingleton.elim

def id (P : OmegaCat ρ) : OmegaFunctor P P :=
  ofArrow (𝟙 _) (by intro T x y h; simpa only [Category.comp_id] using h)

def comp (f : OmegaFunctor P Q) (g : OmegaFunctor Q R) : OmegaFunctor P R :=
  ofArrow (f.arrow ≫ g.arrow)
    (by intro T x y h; simpa only [Category.assoc] using g.map_rel (f.map_rel h))

instance : LE (OmegaFunctor P Q) where
  le f g := ∀ ⦃T : C⦄ (x : T ⟶ P.carrier), Q.relates (x ≫ f.arrow) (x ≫ g.arrow)

instance : Preorder (OmegaFunctor P Q) where
  le_refl f _ x := Q.refl (x ≫ f.arrow)
  le_trans _ _ _ h k _ x := Q.trans (h x) (k x)

theorem eq_of_le_of_le (sep : Q.IsSeparated) {f g : OmegaFunctor P Q}
    (h : f ≤ g) (k : g ≤ f) : f = g := by
  apply ext
  simpa only [Category.id_comp] using sep (h (𝟙 _)) (k (𝟙 _))

theorem comp_mono {f f' : OmegaFunctor P Q} {g g' : OmegaFunctor Q R}
    (h : f ≤ f') (k : g ≤ g') : f.comp g ≤ f'.comp g' := by
  intro T x
  dsimp [comp, ofArrow]
  rw [← Category.assoc, ← Category.assoc]
  exact R.trans (g.map_rel (h x)) (k (x ≫ f'.arrow))

/-- Adjunction in the locally ordered category of internal Ω-categories. -/
structure IsAdjoint (l : OmegaFunctor P Q) (r : OmegaFunctor Q P) : Prop where
  unit : id P ≤ l.comp r
  counit : r.comp l ≤ id Q

theorem isAdjoint_iff (l : OmegaFunctor P Q) (r : OmegaFunctor Q P) :
    IsAdjoint l r ↔ ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (y : T ⟶ Q.carrier),
      Q.relates (x ≫ l.arrow) y ↔ P.relates x (y ≫ r.arrow) := by
  constructor
  · intro h T x y
    have hu := h.unit x
    have hc := h.counit y
    simp only [comp, id, ofArrow, Category.comp_id, ← Category.assoc] at hu hc
    exact ⟨fun hxy => P.trans hu (r.map_rel hxy), fun hxy => Q.trans (l.map_rel hxy) hc⟩
  · intro h
    constructor
    · intro T x
      simpa only [id, comp, ofArrow, Category.comp_id, Category.assoc] using
        (h x (x ≫ l.arrow)).mp (Q.refl _)
    · intro T y
      simpa only [id, comp, ofArrow, Category.comp_id, Category.assoc] using
        (h (y ≫ r.arrow) y).mpr (P.refl _)

end OmegaFunctor

instance {ρ : SubobjectRepresentableBy Ω} : Category.{max u v} (OmegaCat ρ) where
  Hom P Q := OmegaFunctor P Q
  id P := OmegaFunctor.id P
  comp f g := OmegaFunctor.comp f g
  id_comp := by
    intro P Q f
    change (OmegaFunctor.id P).comp f = f
    apply OmegaFunctor.ext
    exact Category.id_comp f.arrow
  comp_id := by
    intro P Q f
    change f.comp (OmegaFunctor.id Q) = f
    apply OmegaFunctor.ext
    exact Category.comp_id f.arrow
  assoc := by
    intro P Q R S f g h
    change (f.comp g).comp h = f.comp (g.comp h)
    apply OmegaFunctor.ext
    exact Category.assoc f.arrow g.arrow h.arrow

namespace OmegaFunctor

variable {ρ : SubobjectRepresentableBy Ω} {P Q R : OmegaCat ρ}

instance homPreorder : Preorder (P ⟶ Q) :=
  inferInstanceAs (Preorder (OmegaFunctor P Q))

@[simp] theorem arrow_id (P : OmegaCat ρ) : (𝟙 P : P ⟶ P).arrow = 𝟙 P.carrier := rfl

@[simp] theorem arrow_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).arrow = f.arrow ≫ g.arrow := rfl

end OmegaFunctor

end EffectiveDomainTheory
