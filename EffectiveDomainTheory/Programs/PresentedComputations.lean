import EffectiveDomainTheory.Programs.PresentationEnhancement
import EffectiveDomainTheory.Programs.InteractionTransport
import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraInteraction
import EffectiveDomainTheory.PartialFunctions.Recursion.ExecutionTrace

/-!
# Presented partial computations (Theorem 39.2)

A *presented sort* is a domain with a projective presentation of its elements. An *implemented
partial computation* between two presented sorts is a morphism `f : X → L_Σ Y` of the semantic
model with a partial map `u` of names that satisfies the adequacy square (38.4).

* `Implemented`, `Programs`: the category of implemented partial computations.
* `denRel`, `Presented`: the quotient by denotational equality. `interpretation` is its functor to
  the Kleisli category of `L_Σ` on domains; it is full when partial semantic arrows lift to names
  (`LiftsPartial`), faithful by the congruence, and an equivalence when every object has a
  projective cover (`isEquivalence_interpretation`).
* `PresentedSort.sum`, `PresentedSort.zero`: **finite sums of projective presentations** are
  presented by the coproduct of their covers.
* `Implemented.iterate`, `Implemented.trace`: the wrappers on codes. `returnsIn_iterate` identifies
  the finite executions of the wrapper with the relations `R_n` of Lemma 34.10, of the same length.
* `sums`, `iteration`, `interpretation_tr`, `interactionFunctor`: **Theorem 39.2, last clause**. The
  quotient has coproducts, iteration and trace computed on codes, the interpretation preserves them,
  and it induces an equivalence of the interaction categories.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]

/-! ## Projective objects and finite sums -/

omit [Regular C] in
/-- A sum of projective objects is projective. -/
theorem RegularProjective.coprod {X Y : C} [HasBinaryCoproduct X Y] (hX : RegularProjective X)
    (hY : RegularProjective Y) : RegularProjective (X ⨿ Y) := by
  intro Z W e _ f
  obtain ⟨g, hg⟩ := hX e (coprod.inl ≫ f)
  obtain ⟨h, hh⟩ := hY e (coprod.inr ≫ f)
  exact ⟨coprod.desc g h, coprod.hom_ext
    (by rw [← Category.assoc, coprod.inl_desc, hg])
    (by rw [← Category.assoc, coprod.inr_desc, hh])⟩

omit [Regular C] in
/-- The initial object is projective. -/
theorem regularProjective_initial [HasInitial C] : RegularProjective (⊥_ C) :=
  fun _ _ _ _ _ => ⟨initial.to _, initial.hom_ext _ _⟩

variable [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Exact returns and a change of outputs -/

namespace FiniteReturns

open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)

variable {T X Y Y' : C} {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (hN : Overt ρ σ 𝒩.N) [HasFiniteCoproducts C]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] in
/-- The unit of the lifting is natural. -/
@[reassoc]
theorem defined_map (r : X ⟶ Y) :
    (L X).defined ≫ (liftingFunctor hD L).map r = r ≫ (L Y).defined :=
  unit_bind hD L _

variable (f : X ⟶ (L (Y ⨿ X)).obj) (a : Y ⟶ Y')

/-- The equation `f` with its outputs renamed along `a`. -/
abbrev renameOut : X ⟶ (L (Y' ⨿ X)).obj :=
  f ≫ (liftingFunctor hD L).map (coprod.map a (𝟙 X))

variable {f}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Returns.renameOut {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) :
    Returns L (renameOut hD f a) x (y ≫ a) := by
  rw [Returns, ← Category.assoc, h, Category.assoc, defined_map, Category.assoc,
    coprod.inl_map_assoc, Category.assoc, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Continues.renameOut {x x' : T ⟶ X} (h : Continues L f x x') :
    Continues L (renameOut hD f a) x x' := by
  rw [Continues, ← Category.assoc, h, Category.assoc, defined_map, Category.assoc,
    coprod.inr_map_assoc, Category.id_comp, Category.assoc]

/-- A renaming of the outputs keeps the exact length of a return. -/
theorem ReturnsIn.renameOut {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y) :
    ReturnsIn L 𝒩 (renameOut hD f a) n x (y ≫ a) := by
  let Q : Subobject (𝒩.N ⊗ (X ⊗ Y)) :=
    pull (𝒩.N ◁ (X ◁ a)) (returns L 𝒩 (FiniteReturns.renameOut hD f a))
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ X ⊗ Y), Q.Factors (lift n γ) ↔
      ReturnsIn L 𝒩 (FiniteReturns.renameOut hD f a) n (γ ≫ fst _ _) ((γ ≫ snd _ _) ≫ a) := by
    intro T n γ
    have e : lift n γ ≫ 𝒩.N ◁ (X ◁ a) = lift n (lift (γ ≫ fst _ _) ((γ ≫ snd _ _) ≫ a)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [holds_pull, e]
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ X ⊗ Y), (returns L 𝒩 f).Factors (lift n γ) ↔
      ReturnsIn L 𝒩 f n (γ ≫ fst _ _) (γ ≫ snd _ _) := by
    intro T n γ
    rw [ReturnsIn, show lift (γ ≫ fst _ _) (γ ≫ snd _ _) = γ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
  have key := 𝒩.induction_forall ρ (returns L 𝒩 f) Q
    (fun T γ hγ => (hQ _ _).mpr ((returnsIn_zero _ _).mpr
      (((returnsIn_zero _ _).mp ((hP _ _).mp hγ)).renameOut hD a)))
    (fun T n ih γ hγ => by
      obtain ⟨x', c, r⟩ := (returnsIn_succ _ _ _).mp ((hP _ _).mp hγ)
      refine (hQ _ _).mpr ((returnsIn_succ _ _ _).mpr ⟨x', c.renameOut hD a, ?_⟩)
      have k := (hQ _ _).mp (ih (𝟙 T) (lift x' (γ ≫ snd _ _)) (by
        rw [Category.id_comp]; exact r))
      rwa [Category.id_comp, lift_fst, lift_snd] at k)
    n (lift x y) h
  have k := (hQ _ _).mp key
  rwa [lift_fst, lift_snd] at k

include hb hN in
/-- **Exact returns and renaming of outputs**: the renamed equation returns `y'` in `n` steps
exactly when the original one returns some `y` with `a y = y'`, in `n` steps. -/
theorem returnsIn_renameOut (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y' : T ⟶ Y') :
    ReturnsIn L 𝒩 (renameOut hD f a) n x y' ↔
      ∃ y : T ⟶ Y, ReturnsIn L 𝒩 f n x y ∧ y ≫ a = y' := by
  refine ⟨fun h => ?_, fun ⟨y, hy, e⟩ => e ▸ hy.renameOut hD a⟩
  have e : iterate hD hb hN (renameOut hD f a) =
      iterate hD hb hN f ≫ (liftingFunctor hD L).map a := by
    have k := iterate_naturality hD hb hN f (a ≫ (L Y').defined)
    refine Eq.trans ?_ k.symm
    refine congrArg (iterate hD hb hN) (congrArg (f ≫ ·) (congrArg (bind hD L) ?_))
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc, ← Category.assoc, coprod.inl_map, Category.assoc, Category.assoc,
        defined_map]
    · rw [coprod.inr_desc, ← Category.assoc, coprod.inr_map, Category.id_comp]
  have k := (iterate_value hD hb hN (renameOut hD f a) x y').mpr ⟨n, h⟩
  rw [e, ← Category.assoc] at k
  obtain ⟨y, hy, rfl⟩ := (lifting_map_value hD L a _ y').mp k
  obtain ⟨m, hm⟩ := (iterate_value hD hb hN f x y).mp hy
  obtain rfl := returnsIn_length_unique (hm.renameOut hD a) h
  exact ⟨y, hm, rfl⟩

/-! ### The iteration wrapper on names -/

variable {A N D : C} {q : N ⟶ A} {r : D ⟶ Y} {F : A ⟶ (L (Y ⨿ A)).obj} {u : N ⟶ (L (D ⨿ N)).obj}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- An equation on names over a semantic equation, with the names of the outputs interpreted. -/
theorem relation_of_adequate (h : Adequate hD L q (coprod.map r q) F u) :
    q ≫ F = renameOut hD u r ≫ (liftingFunctor hD L).map (coprod.map (𝟙 _) q) := by
  have e : coprod.map r (𝟙 N) ≫ coprod.map (𝟙 _) q = coprod.map r q := by
    rw [coprod.map_map, Category.comp_id, Category.id_comp]
  rw [renameOut, Category.assoc, ← Functor.map_comp, e, h]

/-- **The iteration of an equation on names implements the semantic iteration.** -/
theorem iterate_adequate (h : Adequate hD L q (coprod.map r q) F u) :
    Adequate hD L q r (iterate hD hb hN F) (iterate hD hb hN u) := by
  rw [Adequate, iterate_uniform hD hb hN (relation_of_adequate hD h)]
  have k := iterate_naturality hD hb hN u (r ≫ (L Y).defined)
  refine k.trans (congrArg (iterate hD hb hN) (congrArg (u ≫ ·) (congrArg (bind hD L) ?_)))
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_desc, ← Category.assoc, coprod.inl_map, Category.assoc, Category.assoc,
      defined_map]
  · rw [coprod.inr_desc, ← Category.assoc, coprod.inr_map, Category.id_comp]

include hb hN in
/-- **The finite executions on names are the relations `R_n` of the semantic equation**, of the
same exact length. -/
theorem returnsIn_adequate (h : Adequate hD L q (coprod.map r q) F u) (n : T ⟶ 𝒩.N) (c : T ⟶ N)
    (y : T ⟶ Y) : ReturnsIn L 𝒩 F n (c ≫ q) y ↔
      ∃ d : T ⟶ D, ReturnsIn L 𝒩 u n c d ∧ d ≫ r = y :=
  (returnsIn_uniform hD (relation_of_adequate hD h) n c y).trans
    (returnsIn_renameOut hD hb hN r n c y)

end FiniteReturns

/-! ## Presented sorts -/

open Admitted IdealSubmonad
open Partial (algebraMonad)

variable (ρ σ) in
/-- **A presented computational sort**: a domain with a projective presentation of its elements. -/
structure PresentedSort where
  /-- The domain. -/
  sort : (submonad ρ σ).Algebra
  /-- The names. -/
  names : C
  /-- The element denoted by a name. -/
  cover : names ⟶ sort.A.carrier
  regular : IsRegularEpi cover
  projective : RegularProjective names

attribute [instance] PresentedSort.regular

/-- Every domain has a presentation, when every object has a projective cover. -/
theorem PresentedSort.exists_of_sort (hC : EnoughRegularProjectives C)
    (X : (submonad ρ σ).Algebra) : ∃ P : PresentedSort ρ σ, P.sort = X := by
  obtain ⟨N, q, hN, hq⟩ := hC X.A.carrier
  exact ⟨⟨X, N, q, hq, hN⟩, rfl⟩

namespace PresentedComputation

open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)
open FiniteReturns AlgebraLift AlgebraIteration

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)

/-- **An implemented partial computation**: a morphism `X → L_Σ Y` of the semantic model and a
partial map of names which satisfies the adequacy square (38.4). -/
@[ext]
structure Implemented (P Q : PresentedSort ρ σ) where
  /-- The denotation. -/
  den : P.sort ⟶ (algebraMonad hD L).obj Q.sort
  /-- The partial map of names. -/
  code : P.names ⟶ (L Q.names).obj
  adequate : Adequate hD L P.cover Q.cover den.f.arrow code

variable {L hD} {P Q R S : PresentedSort ρ σ}

namespace Implemented

variable (L hD) in
/-- The identity, implemented by the total identity on names. -/
def id (P : PresentedSort ρ σ) : Implemented L hD P P where
  den := (algebraMonad hD L).η.app P.sort
  code := (L P.names).defined
  adequate := defined_map hD P.cover

/-- Implemented composition. -/
def comp (φ : Implemented L hD P Q) (ψ : Implemented L hD Q R) : Implemented L hD P R where
  den := φ.den ≫ kleisliExt (algebraMonad hD L) ψ.den
  code := φ.code ≫ bind hD L ψ.code
  adequate := by
    rw [comp_f_arrow, kleisliExt_arrow]
    exact φ.adequate.comp ψ.adequate

/-- Two implementations with the same denotation denote the same partial map. -/
theorem same_denotation (φ ψ : Implemented L hD P Q) (h : φ.den = ψ.den) :
    φ.code ≫ (liftingFunctor hD L).map Q.cover = ψ.code ≫ (liftingFunctor hD L).map Q.cover :=
  φ.adequate.same_denotation (h ▸ ψ.adequate)

/-- **Evaluation of an implementation**: it is defined on a name exactly when the denotation is
defined on the named element, and its value names the semantic value. -/
theorem evaluation (φ : Implemented L hD P Q) : domainOf L φ.code =
    (Subobject.pullback P.cover).obj (domainOf L φ.den.f.arrow) ∧
      ∀ ⦃W : C⦄ (n : W ⟶ P.names) (d : W ⟶ Q.names) (y : W ⟶ Q.sort.A.carrier),
        n ≫ φ.code = d ≫ (L Q.names).defined →
          (n ≫ P.cover) ≫ φ.den.f.arrow = y ≫ (L Q.sort.A.carrier).defined → d ≫ Q.cover = y :=
  adequate_iff.mp φ.adequate

end Implemented

/-- Presented sorts with implemented partial computations as arrows. -/
def Programs (_L : ∀ A : C, PartialMapClassifier ρ σ A) (_hD : IsDominance ρ σ) : Type max u v :=
  PresentedSort ρ σ

instance : Category (Programs L hD) where
  Hom P Q := Implemented L hD (P : PresentedSort ρ σ) (Q : PresentedSort ρ σ)
  id P := Implemented.id L hD P
  comp φ ψ := φ.comp ψ
  id_comp φ := Implemented.ext (unit_kleisliExt (algebraMonad hD L) φ.den)
    (unit_bind hD L φ.code)
  comp_id φ := Implemented.ext
    ((congrArg (φ.den ≫ ·) (kleisliExt_unit (algebraMonad hD L))).trans (Category.comp_id _))
    ((congrArg (φ.code ≫ ·) (bind_unit hD L _)).trans (Category.comp_id _))
  assoc φ _ _ := Implemented.ext
    ((Category.assoc _ _ _).trans (congrArg (φ.den ≫ ·) (kleisliExt_comp _ _ _)))
    ((Category.assoc _ _ _).trans (congrArg (φ.code ≫ ·)
      (PartialMapClassifier.bind_assoc hD L _ _)))

variable (L hD) in
/-- Equality of the denoted partial maps of names. -/
def denRel : HomRel (Programs L hD) := fun _ Q φ ψ =>
  Implemented.code φ ≫ (liftingFunctor hD L).map (PresentedSort.cover Q) =
    Implemented.code ψ ≫ (liftingFunctor hD L).map (PresentedSort.cover Q)

/-- Denotational equality is equality of the semantic arrows. -/
theorem denRel_iff {P Q : Programs L hD} (φ ψ : P ⟶ Q) :
    denRel L hD φ ψ ↔ Implemented.den φ = Implemented.den ψ := by
  refine ⟨fun h => ?_, fun h => Implemented.same_denotation φ ψ h⟩
  have k : PresentedSort.cover P ≫ (Implemented.den φ).f.arrow =
      PresentedSort.cover P ≫ (Implemented.den ψ).f.arrow :=
    φ.adequate.symm.trans (h.trans ψ.adequate)
  exact Monad.Algebra.Hom.ext (OmegaFunctor.ext ((cancel_epi _).mp k))

instance : Congruence (denRel L hD) where
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  comp_left φ _ _ h := (denRel_iff _ _).mpr
    (congrArg (fun k => Implemented.den φ ≫ kleisliExt (algebraMonad hD L) k)
      ((denRel_iff _ _).mp h))
  comp_right ψ h := (denRel_iff _ _).mpr
    (congrArg (· ≫ kleisliExt (algebraMonad hD L) (Implemented.den ψ)) ((denRel_iff _ _).mp h))

variable (L hD) in
/-- **The quotient of presented partial computations by denotational equality.** -/
abbrev Presented := CategoryTheory.Quotient (denRel L hD)

variable (L hD) in
/-- The denotation functor on implementations. -/
def denotation : Programs L hD ⥤ Kleisli (algebraMonad hD L) where
  obj P := .mk _ (PresentedSort.sort P)
  map φ := .mk (Implemented.den φ)

variable (L hD) in
/-- **The interpretation** of presented partial computations in the Kleisli category of `L_Σ` on
domains. -/
def interpretation : Presented L hD ⥤ Kleisli (algebraMonad hD L) :=
  CategoryTheory.Quotient.lift _ (denotation L hD) fun _ _ φ ψ h =>
    Kleisli.hom_ext ((denRel_iff φ ψ).mp h)

/-- The class of an implementation. -/
abbrev quot {P Q : Programs L hD} (φ : P ⟶ Q) :
    (⟨P⟩ : Presented L hD) ⟶ ⟨Q⟩ := (CategoryTheory.Quotient.functor (denRel L hD)).map φ

theorem interpretation_map {P Q : Programs L hD} (φ : P ⟶ Q) :
    (interpretation L hD).map (quot φ) = .mk (Implemented.den φ) := rfl

instance interpretation_faithful : (interpretation L hD).Faithful where
  map_injective {P Q} f g h := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (denRel L hD)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (denRel L hD)).map_surjective g
    exact CategoryTheory.Quotient.sound _ ((denRel_iff f g).mpr (congrArg Kleisli.Hom.of h))

variable (L hD) in
/-- Every partial semantic map lifts to names, along a projective presentation of its input and
any presentation of its output. -/
class LiftsPartial : Prop where
  exists_code : ∀ ⦃N A D Y : C⦄, RegularProjective N → ∀ (q : N ⟶ A) (r : D ⟶ Y) [IsRegularEpi r]
    (U : A ⟶ (L Y).obj), ∃ u : N ⟶ (L D).obj, Adequate hD L q r U u

/-- Every morphism of the semantic model has an implementation. -/
theorem exists_implemented [LiftsPartial L hD] (f : P.sort ⟶ (algebraMonad hD L).obj Q.sort) :
    ∃ φ : Implemented L hD P Q, φ.den = f := by
  obtain ⟨u, hu⟩ := LiftsPartial.exists_code (L := L) (hD := hD) P.projective P.cover Q.cover
    f.f.arrow
  exact ⟨⟨f, u, hu⟩, rfl⟩

instance interpretation_full [LiftsPartial L hD] : (interpretation L hD).Full where
  map_surjective {P Q} f := by
    obtain ⟨φ, hφ⟩ := exists_implemented (P := P.as) (Q := Q.as) f.of
    exact ⟨quot φ, Kleisli.hom_ext hφ⟩

/-- **Theorem 39.2**, the interpretation equivalence: projective lifting supplies every partial
semantic arrow, and the congruence makes the interpretation faithful. -/
theorem isEquivalence_interpretation [LiftsPartial L hD] (hC : EnoughRegularProjectives C) :
    (interpretation L hD).IsEquivalence where
  essSurj := ⟨fun X => by
    obtain ⟨P, hP⟩ := PresentedSort.exists_of_sort hC X.of
    exact ⟨⟨P⟩, ⟨eqToIso (congrArg (Kleisli.mk _) hP)⟩⟩⟩

end PresentedComputation

/-! ## Finite sums of presentations -/

section Sums

open AlgebraLift

variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable (hb : σ.Factors (Truth.bot ρ))

namespace PresentedSort

/-- The cover of a sum of presentations, on each summand the given cover. -/
def sumCover (P Q : PresentedSort ρ σ) : P.names ⨿ Q.names ⟶ (P.sort ⨿ Q.sort).A.carrier :=
  coprod.desc (P.cover ≫ (coprod.inl : P.sort ⟶ P.sort ⨿ Q.sort).f.arrow)
    (Q.cover ≫ (coprod.inr : Q.sort ⟶ P.sort ⨿ Q.sort).f.arrow)

@[reassoc (attr := simp)]
theorem inl_sumCover (P Q : PresentedSort ρ σ) : coprod.inl ≫ sumCover P Q =
    P.cover ≫ (coprod.inl : P.sort ⟶ P.sort ⨿ Q.sort).f.arrow := coprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_sumCover (P Q : PresentedSort ρ σ) : coprod.inr ≫ sumCover P Q =
    Q.cover ≫ (coprod.inr : Q.sort ⟶ P.sort ⨿ Q.sort).f.arrow := coprod.inr_desc _ _

/-- In the coordinates `|X + Y| ≅ |X| + |Y|` the cover of a sum is the sum of the covers. -/
theorem sumCover_split (P Q : PresentedSort ρ σ) :
    sumCover P Q ≫ split hb P.sort Q.sort = coprod.map P.cover Q.cover := by
  refine coprod.hom_ext ?_ ?_
  · rw [inl_sumCover_assoc, inl_split, coprod.inl_map]
  · rw [inr_sumCover_assoc, inr_split, coprod.inr_map]

include hb in
theorem isRegularEpi_sumCover (P Q : PresentedSort ρ σ) : IsRegularEpi (sumCover P Q) := by
  have e : sumCover P Q = coprod.map P.cover Q.cover ≫ (splitIso hb P.sort Q.sort).inv := by
    rw [← sumCover_split hb, Category.assoc, ← splitIso_hom, Iso.hom_inv_id, Category.comp_id]
  have : IsRegularEpi (coprod.map P.cover Q.cover) := isRegularEpi_of_epi ρ _
  rw [e]
  exact isRegularEpi_comp _ _

/-- **The sum of two presentations**, presented by the coproduct of the covers. -/
def sum (P Q : PresentedSort ρ σ) : PresentedSort ρ σ where
  sort := P.sort ⨿ Q.sort
  names := P.names ⨿ Q.names
  cover := sumCover P Q
  regular := isRegularEpi_sumCover hb P Q
  projective := P.projective.coprod Q.projective

variable (ρ σ) in
/-- The initial domain has an initial carrier. -/
def initialCarrier : (⊥_ C) ≅ (⊥_ (submonad ρ σ).Algebra).A.carrier :=
  let i : emptyAlgebra ρ σ ≅ ⊥_ (submonad ρ σ).Algebra :=
    (emptyAlgebraIsInitial ρ σ).uniqueUpToIso initialIsInitial
  { hom := i.hom.f.arrow
    inv := i.inv.f.arrow
    hom_inv_id := congrArg (fun k => k.f.arrow) i.hom_inv_id
    inv_hom_id := congrArg (fun k => k.f.arrow) i.inv_hom_id }

variable (ρ σ) in
/-- **The empty presentation** of the initial domain. -/
def zero : PresentedSort ρ σ where
  sort := ⊥_ _
  names := ⊥_ C
  cover := (initialCarrier ρ σ).hom
  regular := inferInstance
  projective := regularProjective_initial

end PresentedSort

namespace PresentedComputation

open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)
open FiniteReturns AlgebraIteration AlgebraTrace

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {hD : IsDominance ρ σ}
variable {P Q R U X Y : PresentedSort ρ σ}

namespace Implemented

/-- The first coprojection, implemented by the coprojection of names. -/
def inl (P Q : PresentedSort ρ σ) : Implemented L hD P (P.sum hb Q) where
  den := coprod.inl ≫ (algebraMonad hD L).η.app _
  code := coprod.inl ≫ (L _).defined
  adequate := by
    have e : (P.sum hb Q).cover = PresentedSort.sumCover P Q := rfl
    rw [Adequate, e, comp_f_arrow, eta_f_arrow, Category.assoc, defined_map,
      PresentedSort.inl_sumCover_assoc]
    rfl

/-- The second coprojection, implemented by the coprojection of names. -/
def inr (P Q : PresentedSort ρ σ) : Implemented L hD Q (P.sum hb Q) where
  den := coprod.inr ≫ (algebraMonad hD L).η.app _
  code := coprod.inr ≫ (L _).defined
  adequate := by
    have e : (P.sum hb Q).cover = PresentedSort.sumCover P Q := rfl
    rw [Adequate, e, comp_f_arrow, eta_f_arrow, Category.assoc, defined_map,
      PresentedSort.inr_sumCover_assoc]
    rfl

/-- Implemented copairing. -/
def desc (φ : Implemented L hD P R) (ψ : Implemented L hD Q R) :
    Implemented L hD (P.sum hb Q) R where
  den := coprod.desc φ.den ψ.den
  code := coprod.desc φ.code ψ.code
  adequate := by
    refine coprod.hom_ext ?_ ?_
    · refine Eq.trans ?_ (φ.adequate.trans (Eq.symm ?_))
      · rw [← Category.assoc, coprod.inl_desc]
      · refine (PresentedSort.inl_sumCover_assoc P Q _).trans ?_
        rw [← comp_f_arrow, coprod.inl_desc]
    · refine Eq.trans ?_ (ψ.adequate.trans (Eq.symm ?_))
      · rw [← Category.assoc, coprod.inr_desc]
      · refine (PresentedSort.inr_sumCover_assoc P Q _).trans ?_
        rw [← comp_f_arrow, coprod.inr_desc]

/-- The equation on names, in the coordinates of the carriers. -/
theorem code_equation (φ : Implemented L hD X (Y.sum hb U)) :
    Adequate hD L X.cover (coprod.map Y.cover U.cover)
      (φ.den.f.arrow ≫ (liftingFunctor hD L).map (split hb Y.sort U.sort)) φ.code := by
  have h : φ.code ≫ (liftingFunctor hD L).map (PresentedSort.sumCover Y U) =
      X.cover ≫ φ.den.f.arrow := φ.adequate
  rw [Adequate, ← PresentedSort.sumCover_split hb, Functor.map_comp, reassoc_of% h]

variable {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)

/-- **The iteration wrapper on codes** implements the semantic iteration. It is the finite-return
iteration of the code of the equation. Its extent is the domain of termination of the loop; the
construction of the wrapper is total. -/
def iterate (φ : Implemented L hD X (Y.sum hb X)) : Implemented L hD X Y where
  den := iterateHom hD hb hN φ.den
  code := FiniteReturns.iterate hD hb hN φ.code
  adequate := by
    rw [iterateHom_arrow]
    exact iterate_adequate hD hb hN (code_equation hb φ)

include hN in
/-- **The finite executions of the wrapper are the relations `R_n` of Lemma 34.10.** The semantic
loop returns `y` from the element named by `c` after exactly `n` continuing steps if and only if
the wrapper returns a name of `y` from `c` after exactly `n` continuing steps. -/
theorem returnsIn_iterate (φ : Implemented L hD X (Y.sum hb X)) {T : C} (n : T ⟶ 𝒩.N)
    (c : T ⟶ X.names) (y : T ⟶ Y.sort.A.carrier) :
    ReturnsIn L 𝒩 (equationArrow hD hb φ.den) n (c ≫ X.cover) y ↔
      ∃ d : T ⟶ Y.names, ReturnsIn L 𝒩 φ.code n c d ∧ d ≫ Y.cover = y :=
  returnsIn_adequate hD hb hN (code_equation hb φ) n c y

/-- The equation read on the second summand of the input. -/
def second (φ : Implemented L hD (X.sum hb U) (Y.sum hb U)) :
    Implemented L hD U (Y.sum hb U) where
  den := coprod.inr ≫ φ.den
  code := coprod.inr ≫ φ.code
  adequate := by
    rw [Adequate, Category.assoc, φ.adequate, comp_f_arrow]
    exact PresentedSort.inr_sumCover_assoc X U _

/-- The equation read on the first summand of the input. -/
def first (φ : Implemented L hD (X.sum hb U) (Y.sum hb U)) :
    Implemented L hD X (Y.sum hb U) where
  den := coprod.inl ≫ φ.den
  code := coprod.inl ≫ φ.code
  adequate := by
    rw [Adequate, Category.assoc, φ.adequate, comp_f_arrow]
    exact PresentedSort.inl_sumCover_assoc X U _

/-- **The feedback wrapper on codes**: supply the external input with its tag, then use the
iteration wrapper on the interface. -/
def trace (φ : Implemented L hD (X.sum hb U) (Y.sum hb U)) : Implemented L hD X Y where
  den := traceHom hD hb hN φ.den
  code := traceMap hD hb hN φ.code
  adequate := by
    have k := ((φ.first hb).comp (desc hb (Implemented.id L hD Y)
      ((φ.second hb).iterate hb hN))).adequate
    exact k.trans (congrArg (fun m : X.sort ⟶ (algebraMonad hD L).obj Y.sort =>
      X.cover ≫ m.f.arrow) (Category.assoc _ _ _))

end Implemented

/-! ## Coproducts, iteration and trace on the quotient -/

variable (L hD) [LiftsPartial L hD]

/-- **The finite coproducts of presented partial computations**, presented by the coproducts of
the covers. -/
def sums : ChosenCoproducts (Presented L hD) :=
  ChosenCoproducts.ofFullyFaithful (F := interpretation L hD)
    (kleisliCoproducts (algebraMonad hD L)) (fun P Q => ⟨PresentedSort.sum hb P.as Q.as⟩)
    (fun _ _ => Iso.refl _) ⟨PresentedSort.zero ρ σ⟩ (Iso.refl _)

/-- The interpretation preserves the chosen coproducts, with identities as comparisons. -/
def sumComparison : SumComparison (interpretation L hD) (sums hb L hD)
    (kleisliCoproducts (algebraMonad hD L)) :=
  ChosenCoproducts.comparison _ _ _ _ _

variable {L hD}

theorem sums_inl (P Q : PresentedSort ρ σ) :
    (sums hb L hD).inl ⟨P⟩ ⟨Q⟩ = quot (P := (P : Programs L hD)) (Q := P.sum hb Q)
      (Implemented.inl hb P Q) :=
  (interpretation L hD).map_injective (((sumComparison hb L hD).inl_inv ⟨P⟩ ⟨Q⟩).symm.trans
    (Category.comp_id _))

theorem sums_inr (P Q : PresentedSort ρ σ) :
    (sums hb L hD).inr ⟨P⟩ ⟨Q⟩ = quot (P := (Q : Programs L hD)) (Q := P.sum hb Q)
      (Implemented.inr hb P Q) :=
  (interpretation L hD).map_injective (((sumComparison hb L hD).inr_inv ⟨P⟩ ⟨Q⟩).symm.trans
    (Category.comp_id _))

theorem sums_desc (φ : Implemented L hD P R) (ψ : Implemented L hD Q R) :
    (sums hb L hD).desc (quot (P := (P : Programs L hD)) (Q := R) φ)
        (quot (P := (Q : Programs L hD)) (Q := R) ψ) =
      quot (P := (P.sum hb Q : Programs L hD)) (Q := R) (φ.desc hb ψ) :=
  (interpretation L hD).map_injective (((sumComparison hb L hD).map_desc _ _).trans
    (Category.id_comp _))

/-- An equation of the semantic model as an arrow of the Kleisli category. -/
abbrev denoted {X Y Z : (submonad ρ σ).Algebra} (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ Z)) :
    (Kleisli.mk (algebraMonad hD L) X) ⟶
      (kleisliCoproducts (algebraMonad hD L)).sum (.mk _ Y) (.mk _ Z) := .mk f

variable (L hD) {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)

/-- **The iteration of presented partial computations.** -/
def iteration : IterationOperator (sums hb L hD) :=
  IterationOperator.ofFullyFaithful (sumComparison hb L hD)
    (AlgebraInteraction.iteration L hD hb hN)

/-- The interpretation preserves iteration. -/
theorem interpretation_preservesIteration : (sumComparison hb L hD).PreservesIteration
    (iteration hb L hD hN) (AlgebraInteraction.iteration L hD hb hN) :=
  IterationOperator.ofFullyFaithful_preserves _ _

variable {L hD}

/-- **Iteration on the quotient is computed by the wrapper on codes.** In particular it does not
depend on the choice of an implementation of the equation. -/
theorem iteration_iterate (φ : Implemented L hD X (Y.sum hb X)) :
    (iteration hb L hD hN).iterate (X := ⟨X⟩) (Y := ⟨Y⟩)
        (quot (P := (X : Programs L hD)) (Q := Y.sum hb X) φ) =
      quot (P := (X : Programs L hD)) (Q := Y) (φ.iterate hb hN) := by
  refine (interpretation L hD).map_injective
    ((interpretation_preservesIteration hb L hD hN _).trans ?_)
  have e : (interpretation L hD).map (quot (P := (X : Programs L hD)) (Q := Y.sum hb X) φ) ≫
      ((sumComparison hb L hD).iso ⟨Y⟩ ⟨X⟩).hom = denoted φ.den := Category.comp_id _
  rw [e]
  rfl

/-- **The interpretation preserves the coproduct trace.** -/
theorem interpretation_tr {X Y U : Presented L hD}
    (f : (sums hb L hD).sum X U ⟶ (sums hb L hD).sum Y U) :
    (interpretation L hD).map ((iteration hb L hD hN).tr U f) =
      (AlgebraInteraction.iteration L hD hb hN).tr ((interpretation L hD).obj U)
        ((sumComparison hb L hD).conj f) :=
  SumComparison.map_tr (interpretation_preservesIteration hb L hD hN) f

/-- **The trace on the quotient is computed by the feedback wrapper on codes.** -/
theorem iteration_tr (φ : Implemented L hD (X.sum hb U) (Y.sum hb U)) :
    (iteration hb L hD hN).tr (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨U⟩
        (quot (P := (X.sum hb U : Programs L hD)) (Q := Y.sum hb U) φ) =
      quot (P := (X : Programs L hD)) (Q := Y) (φ.trace hb hN) := by
  refine (interpretation L hD).map_injective ((interpretation_tr hb hN _).trans ?_)
  have e : (sumComparison hb L hD).conj (X := ⟨X⟩) (Y := ⟨U⟩) (Z := ⟨Y⟩) (W := ⟨U⟩)
      (quot (P := (X.sum hb U : Programs L hD)) (Q := Y.sum hb U) φ) =
        (.mk φ.den : (kleisliCoproducts (algebraMonad hD L)).sum (.mk _ X.sort) (.mk _ U.sort) ⟶
          (kleisliCoproducts (algebraMonad hD L)).sum (.mk _ Y.sort) (.mk _ U.sort)) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [e]
  exact ((AlgebraInteraction.iteration L hD hb hN).trace_eq_tr _).symm.trans
    (Kleisli.hom_ext (executionTrace_of hD hb hN φ.den))

/-! ## The interaction category -/

variable (L hD)

/-- The interaction category of presented partial computations. -/
abbrev PresentedInteraction := Interaction (iteration hb L hD hN)

/-- **The induced functor of interaction categories.** It keeps both interfaces. -/
def interactionFunctor :
    PresentedInteraction hb L hD hN ⥤ AlgebraInteraction.InteractionAlgebra L hD hb hN :=
  Interaction.mapFunctor (interpretation_preservesIteration hb L hD hN)

/-- **Theorem 39.2, last clause.** The interpretation equivalence induces an equivalence of the
interaction categories. -/
theorem isEquivalence_interactionFunctor (hC : EnoughRegularProjectives C) :
    (interactionFunctor hb L hD hN).IsEquivalence :=
  have := isEquivalence_interpretation (L := L) (hD := hD) hC
  Interaction.mapFunctor_isEquivalence _

end PresentedComputation

end Sums

end EffectiveDomainTheory
