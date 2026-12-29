import EffectiveDomainTheory.DomainTheory.LiftedPoints
import EffectiveDomainTheory.Semidecidability.Restriction

/-!
# The monad comparison on partial computations (§22.1)

An effective map `f : D → E⊥` is interpreted on points as the `Σ`-partial map classified by

  `PtΣ(D) --PtΣ(f)--> PtΣ(E⊥) --λ_E--> LΣ PtΣ(E)`.

* `Partial.interpret_value`, `Partial.extent_interpret`: the comparison keeps both the extent
  and the value. No Boolean decision replaces a partial extent.
* `Partial.kleisliComparison`: a functor from the Kleisli category of domain lifting to
  `ParΣ(E)`. Kleisli composition is preserved by the multiplication compatibility of
  Theorem 22.2 (`Partial.lambda_mult`) and the naturality of `λ`.
* `Partial.factors_extent_interpret_comp`: the interpreted composite has extent "`f` is
  defined and its value is in the domain of `g`".
* `Partial.kleisliComparison_restriction`: restriction to definedness is preserved whenever it
  is represented in the source. A representative is a Kleisli endomorphism whose underlying
  partial map is the Ω-restriction of `f`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Partial

open PartialMapClassifier
open ObservedDcpo (pts)

variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-! ## The interpretation of an effective map into a lift -/

/-- The `Σ`-partial map `PtΣ(D) ⇀ PtΣ(E)` interpreting an effective map `f : D → E⊥`. -/
def interpret {X Y : ObservedDcpo ρ σ} (f : X ⟶ observed Y) :
    (pts X : C) ⟶ (L (pts Y : C)).obj :=
  ObservedDcpo.pointsFunctor.map f ≫ lambda Y hD L

variable {X Y : ObservedDcpo ρ σ}

/-- The interpretation has the value of `f` at the point. -/
theorem interpret_value (f : X ⟶ observed Y) (x : T ⟶ (pts X : C)) (y : T ⟶ (pts Y : C)) :
    x ≫ interpret hD L f = y ≫ (L (pts Y : C)).defined ↔
      (x ≫ (pts X).arrow) ≫ f.map.f.arrow =
        (y ≫ (pts Y).arrow) ≫ (omegaLift ρ Y.dcpo.A.carrier).defined := by
  rw [interpret, ← Category.assoc x, lambda_value, Category.assoc x,
    ObservedDcpo.pointsFunctor_map_arrow, ← Category.assoc x]

include hD in
/-- A value of `f` at an effective point is an effective point. -/
theorem factors_of_interpret (f : X ⟶ observed Y) {x : T ⟶ (pts X : C)}
    {z : T ⟶ Y.dcpo.A.carrier}
    (h : (x ≫ (pts X).arrow) ≫ f.map.f.arrow = z ≫ (omegaLift ρ Y.dcpo.A.carrier).defined) :
    (pts Y).Factors z :=
  factors_of_value hD (a := x ≫ ObservedDcpo.pointsFunctor.map f) (by
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, ← Category.assoc]
    exact h)

/-- The interpretation has the extent of `f` at points. -/
theorem extent_interpret (f : X ⟶ observed Y) :
    extent (L := L) (interpret hD L f) =
      extent (L := omegaLift ρ) (Y := Y.dcpo.A.carrier) ((pts X).arrow ≫ f.map.f.arrow) := by
  apply eq_of_holds
  intro T x
  rw [factors_extent, factors_extent]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ≫ (pts Y).arrow, ?_⟩
    rw [← Category.assoc]
    exact (interpret_value hD L f x y).mp hy
  · rintro ⟨z, hz⟩
    rw [← Category.assoc] at hz
    have hzpt := factors_of_interpret hD f hz
    refine ⟨(pts Y).factorThru z hzpt, (interpret_value hD L f x _).mpr ?_⟩
    rw [Subobject.factorThru_arrow]
    exact hz

/-! ## The functor from the Kleisli category -/

/-- Kleisli composites are interpreted as composites of `Σ`-partial maps: this is the
multiplication compatibility of Theorem 22.2 together with the naturality of `λ`. -/
theorem interpret_comp {Z : ObservedDcpo ρ σ} (f : X ⟶ observed Y) (g : Y ⟶ observed Z) :
    interpret hD L (f ≫ mapObs g ≫ multObs Z) =
      interpret hD L f ≫ (liftingFunctor hD L).map (interpret hD L g) ≫
        bind hD L (𝟙 (L (pts Z : C)).obj) := by
  rw [interpret, interpret, interpret, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, lambda_mult, ← Category.assoc (ObservedDcpo.pointsFunctor.map (mapObs g)),
    lambda_natural, Functor.map_comp]
  simp only [Category.assoc]

theorem interpret_eta : interpret hD L (etaObs X) = (L (pts X : C)).defined :=
  lambda_eta X hD L

/-- §22.1: the comparison from the Kleisli category of domain lifting to `ParΣ(E)`. -/
def kleisliComparison : Kleisli (observedMonad ρ σ) ⥤ PartialCategory hD L where
  obj X := Kleisli.mk _ (pts X.of : C)
  map f := ⟨interpret hD L f.of⟩
  map_id X := Kleisli.hom_ext (interpret_eta hD L (X := X.of))
  map_comp {X Y _} f g := Kleisli.hom_ext (interpret_comp hD L (X := X.of) (Y := Y.of) f.of g.of)

@[simp] theorem kleisliComparison_obj (X : Kleisli (observedMonad ρ σ)) :
    ((kleisliComparison hD L).obj X).of = (pts X.of : C) := rfl

@[simp] theorem kleisliComparison_map {X Y : Kleisli (observedMonad ρ σ)} (f : X ⟶ Y) :
    ((kleisliComparison hD L).map f).of = interpret hD L f.of := rfl

/-- The interpreted composite has extent "`f` is defined and its value is in the domain of
`g`". -/
theorem factors_extent_interpret_comp {X Y Z : Kleisli (observedMonad ρ σ)} (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : T ⟶ (pts X.of : C)) :
    (extent (L := L) (interpret hD L (f ≫ g).of)).Factors x ↔
      ∃ y : T ⟶ (pts Y.of : C), x ≫ interpret hD L f.of = y ≫ (L (pts Y.of : C)).defined ∧
        (extent (L := L) (interpret hD L g.of)).Factors y := by
  have h : interpret hD L (f ≫ g).of = interpret hD L f.of ≫ bind hD L (interpret hD L g.of) := by
    refine (congrArg Kleisli.Hom.of ((kleisliComparison hD L).map_comp f g)).trans ?_
    change interpret hD L f.of ≫ bind hD L (interpret hD L g.of ≫
      (L (L (pts Z.of : C)).obj).defined) ≫ bind hD L (𝟙 _) = _
    rw [PartialMapClassifier.bind_assoc, Category.assoc, PartialMapClassifier.unit_bind,
      Category.comp_id]
  rw [factors_extent, h]
  simp only [factors_extent, ← Category.assoc x]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, hyz⟩ := (bind_value hD L _ _ _).mp hz
    exact ⟨y, hy, z, hyz⟩
  · rintro ⟨y, hy, z, hz⟩
    exact ⟨z, (bind_value hD L _ _ _).mpr ⟨y, hy, hz⟩⟩

/-! ## Restriction to definedness -/

/-- A Kleisli endomorphism `r` of `D` represents, in the source, the restriction of `f` to its
definedness: on underlying partial elements it is the Ω-restriction of `f`. -/
def RepresentsRestriction {X Y : Kleisli (observedMonad ρ σ)} (f : X ⟶ Y) (r : X ⟶ X) :
    Prop :=
  r.of.map.f.arrow = restrictToDomain (Y := Y.of.dcpo.A.carrier) (omegaLift ρ) f.of.map.f.arrow

/-- The comparison preserves restriction to definedness whenever that restriction is
represented in the source. -/
theorem kleisliComparison_restriction {X Y : Kleisli (observedMonad ρ σ)} (f : X ⟶ Y)
    (r : X ⟶ X) (hr : RepresentsRestriction f r) :
    (kleisliComparison hD L).map r = (restriction hD L).bar ((kleisliComparison hD L).map f) := by
  apply Kleisli.hom_ext
  apply (L _).hom_ext
  rintro T (x : T ⟶ (pts X.of : C)) (y : T ⟶ (pts X.of : C))
  change x ≫ interpret hD L r.of = y ≫ (L (pts X.of : C)).defined ↔
    x ≫ restrictToDomain L (interpret hD L f.of) = y ≫ (L (pts X.of : C)).defined
  rw [interpret_value, restrict_value]
  have hr' : (x ≫ (pts X.of).arrow) ≫ r.of.map.f.arrow =
      (y ≫ (pts X.of).arrow) ≫ (omegaLift ρ X.of.dcpo.A.carrier).defined ↔
      x ≫ (pts X.of).arrow = y ≫ (pts X.of).arrow ∧ ∃ z : T ⟶ Y.of.dcpo.A.carrier,
        (x ≫ (pts X.of).arrow) ≫ f.of.map.f.arrow =
          z ≫ (omegaLift ρ Y.of.dcpo.A.carrier).defined := by
    rw [hr]
    exact restrict_value (omegaLift ρ) _ _ _
  rw [hr']
  simp only [interpret_value]
  constructor
  · rintro ⟨hxy, z, hz⟩
    exact ⟨(cancel_mono _).mp hxy, (pts Y.of).factorThru z (factors_of_interpret hD f.of hz),
      by rw [Subobject.factorThru_arrow]; exact hz⟩
  · rintro ⟨rfl, z, hz⟩
    exact ⟨rfl, _, hz⟩

end Partial

end EffectiveDomainTheory
