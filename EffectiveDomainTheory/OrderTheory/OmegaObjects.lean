import EffectiveDomainTheory.OrderTheory.OmegaEnrichment

/-!
# Internal objects and families of Ω-functors

The object of enriched functors is the locus of parameterized maps which
carry the source hom-value into the target hom-value. Its own hom-value is
the internal end of the pointwise hom-values (a universal quantifier).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.OmegaCat

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω A Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}
variable {P Q R : OmegaCat ρ}

/-- The Ω-category with hom arrow transported along an object map. -/
abbrev induced (P : OmegaCat ρ) (j : A ⟶ P.carrier) : OmegaCat ρ :=
  ofMatrix (pull (lift (fst A A ≫ j) (snd A A ≫ j)) P.matrix)
    (by intro T x; simpa only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
      using P.refl _)
    (by
      intro T x y z hxy hyz
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc] at hxy hyz ⊢
      exact P.trans hxy hyz)

@[simp] theorem induced_relates (P : OmegaCat ρ) (j : A ⟶ P.carrier) (a b : Γ ⟶ A) :
    (P.induced j).relates a b ↔ P.relates (a ≫ j) (b ≫ j) := by
  unfold relates
  rw [matrix_ofMatrix, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

def inductionMap (P : OmegaCat ρ) (j : A ⟶ P.carrier) : OmegaFunctor (P.induced j) P :=
  OmegaFunctor.ofArrow j (by intro T a b h; exact (induced_relates ..).mp h)

theorem induced_separated (sep : P.IsSeparated) (j : A ⟶ P.carrier) [Mono j] :
    (P.induced j).IsSeparated := by
  intro T a b hab hba
  exact (cancel_mono j).mp (sep ((induced_relates ..).mp hab) ((induced_relates ..).mp hba))

private def productMatrix (P Q : OmegaCat ρ) :
    Subobject ((P.carrier ⊗ Q.carrier) ⊗ (P.carrier ⊗ Q.carrier)) :=
  let A := P.carrier ⊗ Q.carrier
  let x := fst A A
  let y := snd A A
  pull (lift (x ≫ fst _ _) (y ≫ fst _ _)) P.matrix ⊓
    pull (lift (x ≫ snd _ _) (y ≫ snd _ _)) Q.matrix

private theorem productMatrix_holds (P Q : OmegaCat ρ) (x y : Γ ⟶ P.carrier ⊗ Q.carrier) :
    (productMatrix P Q).Factors (lift x y) ↔
      P.relates (x ≫ fst _ _) (y ≫ fst _ _) ∧ Q.relates (x ≫ snd _ _) (y ≫ snd _ _) := by
  simp only [productMatrix, holds_inf, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

abbrev product (P Q : OmegaCat ρ) : OmegaCat ρ :=
  ofMatrix (productMatrix P Q)
    (by intro T x; exact (productMatrix_holds ..).mpr ⟨P.refl _, Q.refl _⟩)
    (by
      intro T x y z h k
      have ha := (productMatrix_holds ..).mp h
      have hb := (productMatrix_holds ..).mp k
      exact (productMatrix_holds ..).mpr ⟨P.trans ha.1 hb.1, Q.trans ha.2 hb.2⟩)

theorem product_relates (x y : Γ ⟶ P.carrier ⊗ Q.carrier) :
    (product P Q).relates x y ↔
      P.relates (x ≫ fst _ _) (y ≫ fst _ _) ∧ Q.relates (x ≫ snd _ _) (y ≫ snd _ _) := by
  unfold relates
  rw [matrix_ofMatrix]
  exact productMatrix_holds P Q x y

def first (P Q : OmegaCat ρ) : product P Q ⟶ P :=
  OmegaFunctor.ofArrow (fst _ _) (by intro T x y h; exact ((product_relates ..).mp h).1)

def second (P Q : OmegaCat ρ) : product P Q ⟶ Q :=
  OmegaFunctor.ofArrow (snd _ _) (by intro T x y h; exact ((product_relates ..).mp h).2)

def pair (f : R ⟶ P) (g : R ⟶ Q) : R ⟶ product P Q :=
  OmegaFunctor.ofArrow (lift f.arrow g.arrow) (by
    intro T x y h
    apply (product_relates ..).mpr
    simpa only [Category.assoc, lift_fst, lift_snd] using And.intro (f.map_rel h) (g.map_rel h))

theorem product_separated (hP : P.IsSeparated) (hQ : Q.IsSeparated) :
    (product P Q).IsSeparated := by
  intro T x y h k
  obtain ⟨h₁,h₂⟩ := (product_relates ..).mp h
  obtain ⟨k₁,k₂⟩ := (product_relates ..).mp k
  exact CartesianMonoidalCategory.hom_ext _ _ (hP h₁ k₁) (hQ h₂ k₂)

variable [MonoidalClosed C]

abbrev FunctionSpace (P Q : OmegaCat ρ) := (ihom P.carrier).obj Q.carrier

abbrev evalAt (x : Γ ⟶ P.carrier) (g : Γ ⟶ FunctionSpace P Q) : Γ ⟶ Q.carrier :=
  lift x g ≫ (ihom.ev P.carrier).app Q.carrier

@[reassoc] theorem comp_evalAt (d : Δ ⟶ Γ) (x : Γ ⟶ P.carrier) (g : Γ ⟶ FunctionSpace P Q) :
    d ≫ evalAt x g = evalAt (d ≫ x) (d ≫ g) := by
  simp only [evalAt, ← Category.assoc, comp_lift]

def functorLocus (P Q : OmegaCat ρ) : Subobject (FunctionSpace P Q) :=
  let A := P.carrier
  let o := fst (A ⊗ A) (FunctionSpace P Q)
  let f := snd (A ⊗ A) (FunctionSpace P Q)
  includesOn ρ (A ⊗ A) (pull o P.matrix)
    (pull (lift (evalAt (o ≫ fst A A) f) (evalAt (o ≫ snd A A) f)) Q.matrix)

theorem functorLocus_holds (f : Γ ⟶ FunctionSpace P Q) :
    (functorLocus P Q).Factors f ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x y : T ⟶ P.carrier),
        P.relates x y → Q.relates (evalAt x (e ≫ f)) (evalAt y (e ≫ f)) := by
  unfold functorLocus
  rw [holds_includesOn]
  constructor
  · intro h T e x y hxy
    have h' := h e (lift x y)
    simp only [holds_pull, comp_lift, comp_evalAt, lift_fst, lift_snd, lift_fst_assoc] at h'
    exact h' hxy
  · intro h T e xy hxy
    simp only [holds_pull, comp_lift, comp_evalAt, lift_fst, lift_snd, lift_fst_assoc] at hxy ⊢
    exact h e _ _ (by simpa only [relates, lift_comp_fst_snd] using hxy)

private def functionHom (j : A ⟶ FunctionSpace P Q) : Subobject (A ⊗ A) :=
  let a := fst P.carrier (A ⊗ A)
  let fg := snd P.carrier (A ⊗ A)
  forallOn ρ P.carrier
    (pull (lift (evalAt a (fg ≫ fst A A ≫ j)) (evalAt a (fg ≫ snd A A ≫ j))) Q.matrix)

private theorem functionHom_holds (j : A ⟶ FunctionSpace P Q) (f g : Γ ⟶ A) :
    (functionHom j).Factors (lift f g) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Q.relates (evalAt x (e ≫ f ≫ j)) (evalAt x (e ≫ g ≫ j)) := by
  unfold functionHom
  rw [holds_forallOn]
  simp only [relates, holds_pull, comp_lift, comp_evalAt, lift_fst,
    lift_snd_assoc, lift_fst_assoc, Category.assoc]

/-- Pointwise Ω-enrichment of any family of functions, in particular a locus
in the exponential. -/
abbrev pointwise (j : A ⟶ FunctionSpace P Q) : OmegaCat ρ :=
  ofMatrix (functionHom j)
    (by intro T f; exact (functionHom_holds ..).mpr fun _ _ _ => Q.refl _)
    (by
      intro T f g h hfg hgh
      exact (functionHom_holds ..).mpr fun _ e x =>
        Q.trans ((functionHom_holds ..).mp hfg e x) ((functionHom_holds ..).mp hgh e x))

theorem pointwise_relates (j : A ⟶ FunctionSpace P Q) (f g : Γ ⟶ A) :
    (pointwise j).relates f g ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Q.relates (evalAt x (e ≫ f ≫ j)) (evalAt x (e ≫ g ≫ j)) := by
  unfold relates
  rw [matrix_ofMatrix]
  exact functionHom_holds j f g

abbrev functorObject (P Q : OmegaCat ρ) : OmegaCat ρ :=
  pointwise (functorLocus P Q).arrow

theorem pointwise_separated (sep : Q.IsSeparated) (j : A ⟶ FunctionSpace P Q) [Mono j] :
    (pointwise j).IsSeparated := by
  intro T f g h k
  apply (cancel_mono j).mp
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  have test := sep ((pointwise_relates j f g).mp h (snd P.carrier T) (fst P.carrier T))
    ((pointwise_relates j g f).mp k (snd P.carrier T) (fst P.carrier T))
  have hLift (k : T ⟶ FunctionSpace P Q) :
      lift (fst P.carrier T) (snd P.carrier T ≫ k) = (P.carrier ◁ k) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [evalAt, hLift] using test

end EffectiveDomainTheory.OmegaCat
