import EffectiveDomainTheory.OrderTheory.ScottFunctionObjects

/-!
# Internal submonads of ordinary ideal completion (§10)

An ideal submonad selects, for every Ω-category `P`, a subobject of the object of ideals
of `P`. The selection is internal: it is a subobject, tested at generalized elements, so
membership of a family of ideals is a statement in the parameter context. It contains the
principal ideals, is stable under lower images, under unions and under passing to a
parameter (the slice ideal `I × {a}` of `P × disc A`). These are the internal,
parameter-stable submonads of ordinary ideal completion in the sense of Proposition 10.5.

Restricting the ideal monad along the inclusions gives a monad whose laws are reflected
by those monomorphisms (proof of Theorem 10.3). The completed order is the inclusion
order inherited from the ideal object; it remains Ω-valued.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace Ideal

/-- The union `μ_P` of an ideal of ideals, with its source written as the ideal object
of the ideal object (definitionally `completionMonad.μ.app P`). -/
abbrev flatten (P : OmegaCat ρ) : obj (obj P) ⟶ obj P := extend (𝟙 (obj P))

theorem flatten_eq (P : OmegaCat ρ) : flatten P = completionMonad.μ.app P := rfl

theorem mem_flatten (P : OmegaCat ρ) (J : Γ ⟶ (obj (obj P)).carrier) (p : Γ ⟶ P.carrier) :
    Mem P p (J ≫ (flatten P).arrow) ↔ Locally Γ (fun T e =>
      ∃ I : T ⟶ (obj P).carrier, Mem (obj P) I (e ≫ J) ∧ Mem P (e ≫ p) I) := by
  rw [flatten, mem_extend]
  simp only [OmegaFunctor.arrow_id, Category.comp_id]

theorem yoneda_naturality {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    f ≫ yoneda Q = yoneda P ≫ completionFunctor.map f :=
  (yoneda_extend _).symm

theorem flatten_naturality {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    completionFunctor.map (completionFunctor.map f) ≫ flatten Q =
      flatten P ≫ completionFunctor.map f := by
  change extend (extend (f ≫ yoneda Q) ≫ yoneda (obj Q)) ≫ extend (𝟙 (obj Q)) =
    extend (𝟙 (obj P)) ≫ extend (f ≫ yoneda Q)
  rw [extend_assoc, extend_assoc, Category.assoc, yoneda_extend, Category.id_comp]
  exact congrArg extend (Category.comp_id _)

theorem flatten_assoc (P : OmegaCat ρ) :
    completionFunctor.map (flatten P) ≫ flatten P = flatten (obj P) ≫ flatten P := by
  change extend (extend (𝟙 (obj P)) ≫ yoneda (obj P)) ≫ extend (𝟙 (obj P)) =
    extend (𝟙 (obj (obj P))) ≫ extend (𝟙 (obj P))
  rw [extend_assoc, extend_assoc, Category.assoc, yoneda_extend, Category.id_comp]
  exact congrArg extend (Category.comp_id _)

theorem yoneda_flatten (P : OmegaCat ρ) : yoneda (obj P) ≫ flatten P = 𝟙 (obj P) :=
  yoneda_extend _

theorem map_yoneda_flatten (P : OmegaCat ρ) :
    completionFunctor.map (yoneda P) ≫ flatten P = 𝟙 (obj P) := by
  change extend (yoneda P ≫ yoneda (obj P)) ≫ extend (𝟙 _) = 𝟙 (obj P)
  rw [extend_assoc, Category.assoc, yoneda_extend, Category.comp_id, extend_yoneda]

/-- Membership in the union of an ideal of ideals drawn from a subobject `L` of the ideal
object: `p ∈ ⋃K ⇔ ∃I [K(I) ∧ I(p)]`, with `I` ranging over `L`. -/
theorem mem_flatten_induced {P : OmegaCat ρ} (L : Subobject (obj P).carrier)
    (K : Γ ⟶ (obj ((obj P).induced L.arrow)).carrier) (p : Γ ⟶ P.carrier) :
    Mem P p (K ≫ (completionFunctor.map ((obj P).inductionMap L.arrow)).arrow ≫
      (flatten P).arrow) ↔ Locally Γ (fun T e => ∃ I : T ⟶ (L : C),
        Mem ((obj P).induced L.arrow) I (e ≫ K) ∧ Mem P (e ≫ p) (I ≫ L.arrow)) := by
  rw [← Category.assoc, mem_flatten]
  constructor
  · intro hp
    refine hp.bind fun T e ⟨J, hJ, hpJ⟩ => ?_
    rw [← Category.assoc, mem_lowerImage] at hJ
    refine hJ.map fun U d ⟨I, hI, hJI⟩ => ⟨I, by simpa only [Category.assoc] using hI, ?_⟩
    exact mem_mono hJI (by simpa only [Category.assoc] using mem_reindex P hpJ d)
  · intro hp
    refine hp.map fun T e ⟨I, hI, hpI⟩ => ⟨I ≫ L.arrow, ?_, hpI⟩
    rw [← Category.assoc, mem_lowerImage]
    refine Locally.here ⟨I, by simpa only [Category.id_comp, Category.assoc] using hI, ?_⟩
    rw [Category.id_comp]
    exact (obj P).refl _

end Ideal

/-- An internal, parameter-stable submonad of ordinary ideal completion: a subobject of
each ideal object containing the principal ideals and closed under lower images, slices
by a parameter and unions. All closure conditions are stated for generalized elements. -/
structure IdealSubmonad (ρ : SubobjectRepresentableBy Ω) where
  /-- The selected ideals, as a subobject of the object of ideals. -/
  locus (P : OmegaCat ρ) : Subobject (Ideal.obj P).carrier
  principal (P : OmegaCat ρ) {Γ : C} (p : Γ ⟶ P.carrier) :
    (locus P).Factors (p ≫ (Ideal.yoneda P).arrow)
  lowerImage {P Q : OmegaCat ρ} (f : P ⟶ Q) {Γ : C} (I : Γ ⟶ (Ideal.obj P).carrier) :
    (locus P).Factors I → (locus Q).Factors (I ≫ (Ideal.completionFunctor.map f).arrow)
  slice (P : OmegaCat ρ) {A Γ : C} (I : Γ ⟶ (Ideal.obj P).carrier) (a : Γ ⟶ A) :
    (locus P).Factors I →
      (locus (P.product (OmegaCat.discrete ρ A))).Factors (lift I a ≫ Scott.sliceIdeal P A)
  union (P : OmegaCat ρ) {Γ : C}
    (K : Γ ⟶ (Ideal.obj ((Ideal.obj P).induced (locus P).arrow)).carrier) :
    (locus ((Ideal.obj P).induced (locus P).arrow)).Factors K →
      (locus P).Factors (K ≫ (Ideal.completionFunctor.map
        ((Ideal.obj P).inductionMap (locus P).arrow)).arrow ≫ (Ideal.flatten P).arrow)

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-- The Ω-category of selected ideals, with the inherited inclusion order. -/
abbrev obj (P : OmegaCat ρ) : OmegaCat ρ := (Ideal.obj P).induced (D.locus P).arrow

/-- The inclusion `j_P` of the selected ideals into all ideals. -/
abbrev incl (P : OmegaCat ρ) : D.obj P ⟶ Ideal.obj P :=
  (Ideal.obj P).inductionMap (D.locus P).arrow

@[simp] theorem incl_arrow (P : OmegaCat ρ) : (D.incl P).arrow = (D.locus P).arrow := rfl

/-- Membership in a selected ideal is membership in the underlying ideal. -/
abbrev Mem (P : OmegaCat ρ) (p : Γ ⟶ P.carrier) (I : Γ ⟶ (D.obj P).carrier) : Prop :=
  Ideal.Mem P p (I ≫ (D.locus P).arrow)

/-- A selected ideal, given by an ideal of the locus. -/
def restrict {P : OmegaCat ρ} (I : Γ ⟶ (Ideal.obj P).carrier) (h : (D.locus P).Factors I) :
    Γ ⟶ (D.obj P).carrier :=
  (D.locus P).factorThru I h

@[reassoc (attr := simp)] theorem restrict_arrow {P : OmegaCat ρ}
    (I : Γ ⟶ (Ideal.obj P).carrier) (h : (D.locus P).Factors I) :
    D.restrict I h ≫ (D.locus P).arrow = I :=
  Subobject.factorThru_arrow _ _ _

theorem factors (P : OmegaCat ρ) (I : Γ ⟶ (D.obj P).carrier) :
    (D.locus P).Factors (I ≫ (D.locus P).arrow) :=
  Subobject.factors_comp_arrow I

theorem relates_iff (P : OmegaCat ρ) (I K : Γ ⟶ (D.obj P).carrier) :
    (D.obj P).relates I K ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ P.carrier),
      D.Mem P a (e ≫ I) → D.Mem P a (e ≫ K) := by
  rw [OmegaCat.induced_relates, Ideal.relates_iff]
  simp only [Mem, Category.assoc]

theorem separated (P : OmegaCat ρ) : (D.obj P).IsSeparated :=
  OmegaCat.induced_separated (Ideal.separated P) (D.locus P).arrow

theorem mem_reindex {P : OmegaCat ρ} {I : Γ ⟶ (D.obj P).carrier} {a : Γ ⟶ P.carrier}
    (h : D.Mem P a I) (e : Δ ⟶ Γ) : D.Mem P (e ≫ a) (e ≫ I) := by
  simpa only [Mem, Category.assoc] using Ideal.mem_reindex P h e

theorem mem_reflect {P : OmegaCat ρ} {I : Γ ⟶ (D.obj P).carrier} {a : Γ ⟶ P.carrier}
    (e : Δ ⟶ Γ) [IsRegularEpi e] (h : D.Mem P (e ≫ a) (e ≫ I)) : D.Mem P a I :=
  Ideal.mem_reflect P e (by simpa only [Mem, Category.assoc] using h)

theorem lower {P : OmegaCat ρ} {I : Γ ⟶ (D.obj P).carrier} {a b : Γ ⟶ P.carrier}
    (h : P.relates a b) (hb : D.Mem P b I) : D.Mem P a I :=
  Ideal.lower P h hb

theorem mem_mono {P : OmegaCat ρ} {I K : Γ ⟶ (D.obj P).carrier} {p : Γ ⟶ P.carrier}
    (h : (D.obj P).relates I K) (hp : D.Mem P p I) : D.Mem P p K :=
  Ideal.mem_mono ((OmegaCat.induced_relates ..).mp h) hp

theorem ext {P : OmegaCat ρ} {I K : Γ ⟶ (D.obj P).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ P.carrier), D.Mem P a (e ≫ I) ↔ D.Mem P a (e ≫ K)) :
    I = K :=
  (cancel_mono (D.locus P).arrow).mp (Ideal.ext P (by simpa only [Mem, Category.assoc] using h))

/-- The inclusion is a monomorphism of Ω-categories. -/
theorem hom_ext {R : OmegaCat ρ} {P : OmegaCat ρ} {f g : R ⟶ D.obj P}
    (h : f ≫ D.incl P = g ≫ D.incl P) : f = g := by
  apply OmegaFunctor.ext
  apply (cancel_mono (D.locus P).arrow).mp
  simpa only [OmegaFunctor.arrow_comp, incl_arrow] using congrArg OmegaFunctor.arrow h

/-- Corestriction of an ideal-valued Ω-functor whose values are selected. -/
def corestrict {R P : OmegaCat ρ} (F : R ⟶ Ideal.obj P) (h : (D.locus P).Factors F.arrow) :
    R ⟶ D.obj P :=
  OmegaFunctor.ofArrow ((D.locus P).factorThru F.arrow h) (by
    intro T x y hxy
    apply (OmegaCat.induced_relates ..).mpr
    simpa only [Category.assoc, Subobject.factorThru_arrow] using F.map_rel hxy)

@[reassoc (attr := simp)] theorem corestrict_incl {R P : OmegaCat ρ} (F : R ⟶ Ideal.obj P)
    (h : (D.locus P).Factors F.arrow) : D.corestrict F h ≫ D.incl P = F :=
  OmegaFunctor.ext (Subobject.factorThru_arrow _ _ h)

/-! ## The restricted monad -/

/-- The lower image `(J f)(I)(q) ⇔ ∃p [I(p) ∧ q ≤ f(p)]` on selected ideals. -/
def map {P Q : OmegaCat ρ} (f : P ⟶ Q) : D.obj P ⟶ D.obj Q :=
  D.corestrict (D.incl P ≫ Ideal.completionFunctor.map f)
    (D.lowerImage f _ (Subobject.factors_self _))

/-- The unit `η_P(p) = ↓p`. -/
def unit (P : OmegaCat ρ) : P ⟶ D.obj P :=
  D.corestrict (Ideal.yoneda P) (by simpa only [Category.id_comp] using D.principal P (𝟙 _))

/-- The multiplication `μ_P(I)(p) ⇔ ∃I [I(I) ∧ I(p)]`, over selected ideals of selected ideals. -/
def mult (P : OmegaCat ρ) : D.obj (D.obj P) ⟶ D.obj P :=
  D.corestrict (D.incl (D.obj P) ≫ Ideal.completionFunctor.map (D.incl P) ≫ Ideal.flatten P)
    (D.union P _ (Subobject.factors_self _))

@[reassoc (attr := simp)] theorem map_incl {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    D.map f ≫ D.incl Q = D.incl P ≫ Ideal.completionFunctor.map f :=
  D.corestrict_incl _ _

@[reassoc (attr := simp)] theorem unit_incl (P : OmegaCat ρ) :
    D.unit P ≫ D.incl P = Ideal.yoneda P :=
  D.corestrict_incl _ _

@[reassoc (attr := simp)] theorem mult_incl (P : OmegaCat ρ) :
    D.mult P ≫ D.incl P = D.incl (D.obj P) ≫ Ideal.completionFunctor.map (D.incl P) ≫
      Ideal.flatten P :=
  D.corestrict_incl _ _

/-- The selected ideals form an endofunctor of Ω-categories. -/
def functor : OmegaCat ρ ⥤ OmegaCat ρ where
  obj := D.obj
  map := D.map
  map_id P := by
    apply D.hom_ext
    rw [map_incl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply D.hom_ext
    rw [map_incl, CategoryTheory.Functor.map_comp, Category.assoc, map_incl, map_incl_assoc]

@[simp] theorem functor_map {P Q : OmegaCat ρ} (f : P ⟶ Q) : D.functor.map f = D.map f := rfl

private theorem unit_naturality {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    f ≫ D.unit Q = D.unit P ≫ D.map f := by
  apply D.hom_ext
  rw [Category.assoc, unit_incl, Category.assoc, map_incl, unit_incl_assoc]
  exact Ideal.yoneda_naturality f

private theorem mult_naturality {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    D.map (D.map f) ≫ D.mult Q = D.mult P ≫ D.map f := by
  apply D.hom_ext
  have hμ := Ideal.flatten_naturality f
  rw [Category.assoc, mult_incl, map_incl_assoc, ← Ideal.completionFunctor.map_comp_assoc,
    map_incl, Ideal.completionFunctor.map_comp, Category.assoc, hμ, Category.assoc,
    map_incl, mult_incl_assoc]

private theorem mult_assoc (P : OmegaCat ρ) :
    D.map (D.mult P) ≫ D.mult P = D.mult (D.obj P) ≫ D.mult P := by
  apply D.hom_ext
  have hμ := Ideal.flatten_naturality (D.incl P)
  have ha := Ideal.flatten_assoc P
  rw [Category.assoc, mult_incl, map_incl_assoc, ← Ideal.completionFunctor.map_comp_assoc,
    mult_incl, Ideal.completionFunctor.map_comp, Ideal.completionFunctor.map_comp,
    Category.assoc, Category.assoc, ha, Category.assoc, mult_incl, mult_incl_assoc,
    reassoc_of% hμ]

private theorem mult_left_unit (P : OmegaCat ρ) : D.unit (D.obj P) ≫ D.mult P = 𝟙 _ := by
  apply D.hom_ext
  have hη := Ideal.yoneda_naturality (D.incl P)
  rw [Category.assoc, mult_incl, unit_incl_assoc, ← reassoc_of% hη, Category.id_comp,
    Ideal.yoneda_flatten, Category.comp_id]

private theorem mult_right_unit (P : OmegaCat ρ) : D.map (D.unit P) ≫ D.mult P = 𝟙 _ := by
  apply D.hom_ext
  rw [Category.assoc, mult_incl, map_incl_assoc, ← Ideal.completionFunctor.map_comp_assoc,
    unit_incl, Category.id_comp, Ideal.map_yoneda_flatten, Category.comp_id]

/-- The restricted monad: functoriality, unit and multiplication are the ordinary
lower-image, principal and union formulas, reflected along the inclusions. -/
def monad : Monad (OmegaCat ρ) where
  toFunctor := D.functor
  η := { app := D.unit, naturality := fun _ _ f => D.unit_naturality f }
  μ := { app := D.mult, naturality := fun _ _ f => D.mult_naturality f }
  assoc := D.mult_assoc
  left_unit := D.mult_left_unit
  right_unit := D.mult_right_unit

@[simp] theorem monad_obj (P : OmegaCat ρ) : D.monad.obj P = D.obj P := rfl
@[simp] theorem monad_map {P Q : OmegaCat ρ} (f : P ⟶ Q) : D.monad.map f = D.map f := rfl
@[simp] theorem monad_η (P : OmegaCat ρ) : D.monad.η.app P = D.unit P := rfl
@[simp] theorem monad_μ (P : OmegaCat ρ) : D.monad.μ.app P = D.mult P := rfl

/-- The inclusions `j_P` form a monad morphism to ordinary ideal completion. -/
def inclusion : MonadHom D.monad (Ideal.completionMonad (ρ := ρ)) where
  app := D.incl
  naturality _ _ f := D.map_incl f
  app_η P := D.unit_incl P
  app_μ P := by
    change D.mult P ≫ D.incl P = (D.map (D.incl P) ≫ D.incl (Ideal.obj P)) ≫ Ideal.flatten P
    rw [mult_incl, map_incl, Category.assoc]

/-! ## Membership formulas -/

@[simp] theorem mem_unit (P : OmegaCat ρ) (q p : Γ ⟶ P.carrier) :
    D.Mem P q (p ≫ (D.unit P).arrow) ↔ P.relates q p := by
  have h : (D.unit P).arrow ≫ (D.locus P).arrow = (Ideal.yoneda P).arrow :=
    congrArg OmegaFunctor.arrow (D.unit_incl P)
  rw [Mem, Category.assoc, h, Ideal.mem_yoneda]

theorem mem_map {P Q : OmegaCat ρ} (f : P ⟶ Q) (I : Γ ⟶ (D.obj P).carrier) (q : Γ ⟶ Q.carrier) :
    D.Mem Q q (I ≫ (D.map f).arrow) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, D.Mem P p (e ≫ I) ∧ Q.relates (e ≫ q) (p ≫ f.arrow)) := by
  have h : (D.map f).arrow ≫ (D.locus Q).arrow =
      (D.locus P).arrow ≫ (Ideal.completionFunctor.map f).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl f)
  rw [Mem, Category.assoc, h, ← Category.assoc, Ideal.mem_lowerImage]
  simp only [Mem, Category.assoc]

theorem mem_map_of_mem {P Q : OmegaCat ρ} (f : P ⟶ Q) {I : Γ ⟶ (D.obj P).carrier}
    {p : Γ ⟶ P.carrier} (h : D.Mem P p I) : D.Mem Q (p ≫ f.arrow) (I ≫ (D.map f).arrow) :=
  (D.mem_map f I _).mpr (Locally.here ⟨p, by
    simpa only [Category.id_comp] using And.intro h (Q.refl (p ≫ f.arrow))⟩)

theorem mem_mult (P : OmegaCat ρ) (K : Γ ⟶ (D.obj (D.obj P)).carrier) (p : Γ ⟶ P.carrier) :
    D.Mem P p (K ≫ (D.mult P).arrow) ↔ Locally Γ (fun T e =>
      ∃ I : T ⟶ (D.obj P).carrier, D.Mem (D.obj P) I (e ≫ K) ∧ D.Mem P (e ≫ p) I) := by
  have h : (D.mult P).arrow ≫ (D.locus P).arrow = (D.locus (D.obj P)).arrow ≫
      (Ideal.completionFunctor.map (D.incl P)).arrow ≫ (Ideal.flatten P).arrow :=
    congrArg OmegaFunctor.arrow (D.mult_incl P)
  rw [Mem, Category.assoc, h, ← Category.assoc K, Ideal.mem_flatten_induced]
  simp only [Mem, Category.assoc]

/-- Yoneda on selected ideals: `↓a ⊆ I` exactly when `a ∈ I`. -/
theorem unit_relates (P : OmegaCat ρ) (a : Γ ⟶ P.carrier) (I : Γ ⟶ (D.obj P).carrier) :
    (D.obj P).relates (a ≫ (D.unit P).arrow) I ↔ D.Mem P a I := by
  have h : (D.unit P).arrow ≫ (D.locus P).arrow = (Ideal.yoneda P).arrow :=
    congrArg OmegaFunctor.arrow (D.unit_incl P)
  rw [OmegaCat.induced_relates, Category.assoc, h]
  exact Ideal.yoneda_relates P a _

theorem unit_fullyFaithful (P : OmegaCat ρ) (a b : Γ ⟶ P.carrier) :
    (D.obj P).relates (a ≫ (D.unit P).arrow) (b ≫ (D.unit P).arrow) ↔ P.relates a b :=
  (D.unit_relates P a _).trans (D.mem_unit P a b)

/-! ## Local monotonicity and the Kock–Zöberlein inequality -/

theorem map_monotone {P Q : OmegaCat ρ} {f g : P ⟶ Q} (h : f ≤ g) : D.map f ≤ D.map g := by
  intro T I
  apply (OmegaCat.induced_relates ..).mpr
  have hf : (D.map f).arrow ≫ (D.locus Q).arrow =
      (D.locus P).arrow ≫ (Ideal.completionFunctor.map f).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl f)
  have hg : (D.map g).arrow ≫ (D.locus Q).arrow =
      (D.locus P).arrow ≫ (Ideal.completionFunctor.map g).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl g)
  simp only [Category.assoc, hf, hg]
  simpa only [Category.assoc] using Ideal.map_monotone h (I ≫ (D.locus P).arrow)

/-- `J(η_P) ≤ η_{J P}`: an ideal below a principal ideal `↓p` with `p ∈ I` lies in `I`. -/
theorem kockZoeberlein (P : OmegaCat ρ) : D.map (D.unit P) ≤ D.unit (D.obj P) := by
  intro T I
  apply (D.relates_iff ..).mpr
  intro U e K hK
  rw [← Category.assoc, mem_map] at hK
  rw [← Category.assoc, mem_unit]
  obtain ⟨V, d, hd, p, hp, hK⟩ := hK
  apply (D.obj P).reflect d
  exact (D.obj P).trans hK ((D.unit_relates P p _).mpr (by simpa only [Category.assoc] using hp))

/-! ## Parameters -/

/-- The slice `(I, a) ↦ I × {a}` of selected ideals into `P × disc A`. -/
def sliceArrow (P : OmegaCat ρ) (A : C) :
    (D.obj P).carrier ⊗ A ⟶ (D.obj (P.product (OmegaCat.discrete ρ A))).carrier :=
  D.restrict _ (D.slice P (fst _ A ≫ (D.locus P).arrow) (snd _ A) (D.factors P _))

theorem mem_sliceArrow (P : OmegaCat ρ) {A : C} (I : Γ ⟶ (D.obj P).carrier) (a : Γ ⟶ A)
    (p : Γ ⟶ (P.product (OmegaCat.discrete ρ A)).carrier) :
    D.Mem _ p (lift I a ≫ D.sliceArrow P A) ↔
      D.Mem P (p ≫ fst P.carrier A) I ∧ p ≫ snd P.carrier A = a := by
  have hs : lift I a ≫ D.sliceArrow P A ≫ (D.locus _).arrow =
      lift (I ≫ (D.locus P).arrow) a ≫ Scott.sliceIdeal P A := by
    rw [sliceArrow, restrict_arrow, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]
  change Ideal.Mem _ p ((lift I a ≫ D.sliceArrow P A) ≫ _) ↔ _
  rw [Category.assoc, hs, Scott.mem_sliceIdeal, lift_fst, lift_snd]

end IdealSubmonad

end EffectiveDomainTheory
