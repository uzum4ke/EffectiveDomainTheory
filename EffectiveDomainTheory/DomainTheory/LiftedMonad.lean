import EffectiveDomainTheory.DomainTheory.LiftedDcpo

/-!
# Domain lifting as a monad on dcpos (§22, Theorem 22.2)

The ordinary free-pointed construction (Lemma 22.1) supplies the monad `liftMonad ρ` on
dcpos and Scott-continuous maps. Its unit, functor and multiplication are those of the
lifting monad of §5 on carriers, for the dominance `⊤`:

* `η_D` is `η` (`Partial.liftMonad_η_arrow`);
* `f⊥ = (η_E ∘ f)⊥` is `L f` (`Partial.liftMonad_map_arrow`);
* `μ_D = (id_{D⊥})⊥` is `bind id`, flattening two extents (`Partial.liftMonad_μ_arrow`).

For this, `L f` and `bind id` are strict and Scott-continuous (`Partial.mapHom`,
`Partial.multHom`). Their extents and values are computed from the description of
suprema in `D⊥`: the extent of `sup J` is `∃ z ∈ J. dom z`, and its value is the supremum of the
defined values.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ T Y Z : C} {ρ : SubobjectRepresentableBy Ω}

namespace Partial

open PartialMapClassifier

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- The lifted map sends a total element to a total element. -/
theorem defined_map {σ : Subobject Ω} (hD : IsDominance ρ σ)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) (f : Y ⟶ Z) :
    (L Y).defined ≫ (liftingFunctor hD L).map f = f ≫ (L Z).defined :=
  unit_bind hD L (f ≫ (L Z).defined)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- Multiplication on a doubly total element. -/
theorem defined_mult {σ : Subobject Ω} (hD : IsDominance ρ σ)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) (Y : C) :
    (L (L Y).obj).defined ≫ bind hD L (𝟙 (L Y).obj) = 𝟙 _ :=
  unit_bind hD L (𝟙 _)

section Continuity

variable {D E : Ideal.Algebra ρ}

/-- `L f` preserves directed suprema when `f` does. -/
theorem map_preservesSup {f : D.A ⟶ E.A} (hf : Ideal.PreservesSup f) :
    Ideal.PreservesSup (D := dcpo D) (E := dcpo E) (map isDominance_top (omegaLift ρ) f) := by
  refine Ideal.preservesSup_of_le (D := dcpo D) (E := dcpo E) _ fun T J => ?_
  change (obj (omegaLift ρ) E.A).relates
    ((J ≫ supArrow D) ≫ (liftingFunctor isDominance_top (omegaLift ρ)).map f.arrow)
    (J ≫ (Ideal.completionFunctor.map (map isDominance_top (omegaLift ρ) f)).arrow ≫
      supArrow E)
  rw [← Category.assoc J]
  generalize hJ' : J ≫ (Ideal.completionFunctor.map (map isDominance_top (omegaLift ρ) f)).arrow
    = J'
  refine (relates_iff _ _).mpr fun S e z hz => ?_
  rw [← Category.assoc, map_value] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [← Category.assoc] at hx
  obtain ⟨I, hI, rfl⟩ := (supArrow_eq_iff _ x).mp hx
  have hmem : ∀ {V : C} (d : V ⟶ S) (y : V ⟶ D.A.carrier), Ideal.Mem D.A y (d ≫ I) →
      Ideal.Mem (obj (omegaLift ρ) E.A) ((y ≫ f.arrow) ≫ (omegaLift ρ E.A.carrier).defined)
        (d ≫ e ≫ J') := by
    intro V d y hy
    have k := Ideal.mem_lowerImage_of_mem (map isDominance_top (omegaLift ρ) f) ((hI d y).mp hy)
    rw [map_arrow, Category.assoc, defined_map] at k
    rw [← hJ']
    simpa only [Category.assoc] using k
  obtain ⟨y, hy⟩ := supArrow_defined_of_mem (D := E) (J := e ≫ J')
    ((Ideal.inhabited D.A I).map fun V d ⟨y, hy⟩ => ⟨y ≫ f.arrow, hmem d y hy⟩)
  refine ⟨y, by rw [← hy, Category.assoc], ?_⟩
  rw [sup_comp_of_preservesSup hf, Ideal.algebra_sup_le]
  intro V d w hw
  rw [← Category.assoc, Ideal.mem_lowerImage] at hw
  obtain ⟨V', d', hd', x', hx', hwx⟩ := hw
  have := hd'
  apply E.A.reflect d'
  refine E.A.trans hwx ?_
  have k := le_supArrow_value hy (d' ≫ d) (x' ≫ f.arrow) (by
    simpa only [Category.assoc] using hmem (d' ≫ d) x' (by simpa only [Category.assoc] using hx'))
  simpa only [Category.assoc] using k

/-- `bind id` preserves directed suprema. -/
theorem mult_preservesSup (D : Ideal.Algebra ρ) :
    Ideal.PreservesSup (D := dcpo (dcpo D)) (E := dcpo D)
      (mult isDominance_top (omegaLift ρ) D.A) := by
  refine Ideal.preservesSup_of_le (D := dcpo (dcpo D)) (E := dcpo D) _ fun T J => ?_
  change (obj (omegaLift ρ) D.A).relates
    ((J ≫ supArrow (dcpo D)) ≫
      bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ D.A.carrier).obj))
    (J ≫ (Ideal.completionFunctor.map (mult isDominance_top (omegaLift ρ) D.A)).arrow ≫
      supArrow D)
  rw [← Category.assoc J]
  generalize hJ' : J ≫ (Ideal.completionFunctor.map (mult isDominance_top (omegaLift ρ) D.A)).arrow
    = J'
  refine (relates_iff _ _).mpr fun S e x hx => ?_
  obtain ⟨c, hc, rfl⟩ := (mult_value isDominance_top (L := omegaLift ρ) (Y := D.A.carrier)
    ((e ≫ J) ≫ supArrow (dcpo D)) x).mp (by simpa only [Category.assoc] using hx)
  obtain ⟨I₁, hI₁, hI₁c⟩ := (supArrow_eq_iff (D := dcpo D) _ _).mp hc
  obtain ⟨I₂, hI₂, rfl⟩ := (supArrow_eq_iff (D := D) I₁ x).mp hI₁c.symm
  have hmem : ∀ {V : C} (d : V ⟶ S) (y : V ⟶ D.A.carrier), Ideal.Mem D.A y (d ≫ I₂) →
      Ideal.Mem (obj (omegaLift ρ) D.A) (y ≫ (omegaLift ρ D.A.carrier).defined)
        (d ≫ e ≫ J') := by
    intro V d y hy
    have k := Ideal.mem_lowerImage_of_mem (mult isDominance_top (omegaLift ρ) D.A)
      ((hI₁ d _).mp ((hI₂ d y).mp hy))
    have hm : (omegaLift ρ (dcpo D).A.carrier).defined ≫
        bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ D.A.carrier).obj) = 𝟙 _ :=
      defined_mult isDominance_top (omegaLift ρ) D.A.carrier
    rw [mult_arrow, Category.assoc, hm, Category.comp_id] at k
    rw [← hJ']
    simpa only [Category.assoc] using k
  obtain ⟨y, hy⟩ := supArrow_defined_of_mem (D := D) (J := e ≫ J')
    ((Ideal.inhabited D.A I₂).map fun V d ⟨y, hy⟩ => ⟨y, hmem d y hy⟩)
  refine ⟨y, by rw [← hy, Category.assoc], ?_⟩
  refine (Ideal.algebra_sup_le D I₂ y).mpr fun V d w hw => ?_
  exact le_supArrow_value hy d w (hmem d w hw)

variable (D) in
/-- `η` on a total element, with the identity on its value. -/
theorem eta_mult : eta (omegaLift ρ) (obj (omegaLift ρ) D.A) ≫
    mult isDominance_top (omegaLift ρ) D.A = 𝟙 _ :=
  OmegaFunctor.ext (defined_mult isDominance_top (omegaLift ρ) D.A.carrier)

/-- `L f` is strict. -/
theorem bot_map (f : D.A ⟶ E.A) :
    bot ρ D.A.carrier ≫ (liftingFunctor isDominance_top (omegaLift ρ)).map f.arrow =
      bot ρ E.A.carrier := by
  apply separated (L := omegaLift ρ) (Ideal.algebra_separated E)
  · refine (relates_iff _ _).mpr fun S e z hz => ⟨z, ?_, E.A.refl z⟩
    rw [← Category.assoc, map_value] at hz
    obtain ⟨x, hx, -⟩ := hz
    exact (bot_value e z).mpr ((bot_value e x).mp hx)
  · simpa only [toUnit_unit, Category.id_comp] using bot_relates E.A
      (bot ρ D.A.carrier ≫ (liftingFunctor isDominance_top (omegaLift ρ)).map f.arrow)

variable (D) in
/-- `bind id` is strict. -/
theorem bot_mult : bot ρ (omegaLift ρ D.A.carrier).obj ≫ bind isDominance_top (omegaLift ρ)
    (𝟙 (omegaLift ρ D.A.carrier).obj) = bot ρ D.A.carrier := by
  apply separated (L := omegaLift ρ) (Ideal.algebra_separated D)
  · refine (relates_iff _ _).mpr fun S e z hz => ⟨z, ?_, D.A.refl z⟩
    rw [← Category.assoc, mult_value] at hz
    obtain ⟨c, hc, -⟩ := hz
    exact (bot_value e z).mpr ((bot_value e c).mp hc)
  · simpa only [toUnit_unit, Category.id_comp] using bot_relates D.A
      (bot ρ (omegaLift ρ D.A.carrier).obj ≫
        bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ D.A.carrier).obj))

/-- `L f`, as a strict Scott-continuous map. -/
def mapHom (f : D ⟶ E) : dcpo D ⟶ dcpo E where
  f := map isDominance_top (omegaLift ρ) f.f
  h := map_preservesSup f.h

@[simp] theorem mapHom_f_arrow (f : D ⟶ E) :
    (mapHom f).f.arrow = (liftingFunctor isDominance_top (omegaLift ρ)).map f.f.arrow := rfl

variable (D) in
/-- `bind id`, as a strict Scott-continuous map. -/
def multHom : dcpo (dcpo D) ⟶ dcpo D where
  f := mult isDominance_top (omegaLift ρ) D.A
  h := mult_preservesSup D

@[simp] theorem multHom_f_arrow :
    (multHom D).f.arrow = bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ D.A.carrier).obj) :=
  rfl

/-- `L f` is the strict extension of `η_E ∘ f`. -/
theorem extArrow_eta_comp (f : D ⟶ E) :
    extArrow (f ≫ etaHom E).f (bot_isBottom E.A) =
      (liftingFunctor isDominance_top (omegaLift ρ)).map f.f.arrow :=
  (extArrow_unique (f := (f ≫ etaHom E).f) (bot_isBottom E.A) (mapHom f) (bot_map f.f)
    (defined_map isDominance_top (omegaLift ρ) f.f.arrow)).symm

variable (D) in
/-- `bind id` is the strict extension of the identity of `D⊥`. -/
theorem extArrow_id :
    extArrow (E := dcpo D) (𝟙 (dcpo D).A) (bot_isBottom D.A) =
      bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ D.A.carrier).obj) :=
  (extArrow_unique (D := dcpo D) (E := dcpo D) (f := 𝟙 (dcpo D).A) (b := bot ρ D.A.carrier)
    (bot_isBottom D.A) (multHom D) (bot_mult D)
    (defined_mult isDominance_top (omegaLift ρ) D.A.carrier)).symm

end Continuity

/-! ## The monad -/

variable (ρ) in
/-- Theorem 22.2: domain lifting is a monad on dcpos, supplied by the free-pointed
construction. -/
def liftMonad : Monad (Ideal.Algebra ρ) := (freePointedAdjunction ρ).toMonad

@[simp] theorem liftMonad_obj (D : Ideal.Algebra ρ) : (liftMonad ρ).obj D = dcpo D := rfl

/-- The unit of domain lifting is the total embedding `η`. -/
@[simp] theorem liftMonad_η_arrow (D : Ideal.Algebra ρ) :
    ((liftMonad ρ).η.app D).f.arrow = (omegaLift ρ D.A.carrier).defined := by
  have h := Adjunction.homEquiv_id (freePointedAdjunction ρ) D
  rw [freePointedAdjunction_homEquiv] at h
  change ((freePointedAdjunction ρ).unit.app D).f.arrow = _
  rw [← h]
  exact (Category.comp_id _ : (omegaLift ρ D.A.carrier).defined ≫ 𝟙 _ = _)

/-- Domain lifting acts on maps by the lifting functor of Section 2. -/
@[simp] theorem liftMonad_map_arrow {D E : Ideal.Algebra ρ} (f : D ⟶ E) :
    ((liftMonad ρ).map f).f.arrow =
      (liftingFunctor isDominance_top (omegaLift ρ)).map f.f.arrow := by
  have h : (freePointedEquiv E ((freePointed ρ).obj E)) (𝟙 _) = etaHom E :=
    (Category.comp_id (etaHom E) : etaHom E ≫ 𝟙 (dcpo E) = etaHom E)
  change extArrow (f ≫ (freePointedEquiv E ((freePointed ρ).obj E)) (𝟙 _)).f
    (bot_isBottom E.A) = _
  rw [h]
  exact extArrow_eta_comp f

/-- The multiplication of domain lifting flattens two extents. -/
@[simp] theorem liftMonad_μ_arrow (D : Ideal.Algebra ρ) :
    ((liftMonad ρ).μ.app D).f.arrow =
      bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ D.A.carrier).obj) := by
  have h := Adjunction.homEquiv_symm_id (freePointedAdjunction ρ) ((freePointed ρ).obj D)
  rw [freePointedAdjunction_homEquiv] at h
  change ((PointedDcpo.forget ρ).map
    ((freePointedAdjunction ρ).counit.app ((freePointed ρ).obj D))).f.arrow = _
  rw [← h]
  change extArrow (E := dcpo D) (𝟙 (dcpo D).A) (bot_isBottom D.A) = _
  exact extArrow_id D

end Partial

end EffectiveDomainTheory
