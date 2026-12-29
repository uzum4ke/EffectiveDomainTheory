import EffectiveDomainTheory.Programs.ExtensionalDecisions
import EffectiveDomainTheory.Programs.RelativeEnhancement
import EffectiveDomainTheory.Extensions.OneElementAlgebra
import EffectiveDomainTheory.DomainTheory.RationalCuts

/-!
# The unrestricted transport conclusion fails (Part I, Proposition 7.11)

This file is an extension: the manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

* `PartialNumerical`: the object `(1 + N)^N` with `1` denoting undefinedness, in any topos with
  numerals. `opposite` is the map `h` that sends `p` to the constant-zero function when `p(0)` is
  undefined and to the everywhere-undefined function when `p(0)` is defined. It has no fixed point
  (`degenerate_of_opposite_fixed`).
* `liftIso`, `partialNumericalIso`: when `Σ`-predicates are decidable, `L_Σ Y ≅ 1 + Y` and the
  object `P = (L_Σ N)^N` of partial numerical functions is `(1 + N)^N`.
* `OneElement`: relative realizability over a one-element algebra. Every assembly is partitioned and
  has a single available name (`isPartitioned`). Every predicate is decidable, so `Σ = 2`
  (`isDecidable`). Every object is presented by the assembly of its global elements
  (`presentation_isIso`), and global sections are an **equivalence of the topos with `Set`**
  (`setEquivalence`).
* `OneElement.no_transport`: **Proposition 7.11**. The partitioned presentation `q : C ≅ P` by
  global elements has a tracked transformation `t : C → C`, implementing `h`, with `q(c) = q(t(c))`
  in degenerate contexts only. `Relative.unrestricted_transport_fails`: the general framework does
  not imply the transport conclusion, not even for local existence.
* `OneElement.exists_realizer_eq_denotation_ne`: one realizer names both `c` and `t(c)` while their
  denotations differ. Raw realizer equations do not give semantic fixed points.
* `OneElement.exists_not_functional`: a name transformation that does not respect denotation, so
  that its semantic relation is not the graph of an endomap (§7.2.5).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

/-! ## The object `(1 + N)^N` and the map `h` -/

namespace PartialNumerical

universe w w'

variable {C : Type w} [Category.{w'} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] (𝒩 : NumeralObject C) {T : C}

/-- The object `(1 + N)^N` of partial numerical functions, with `1` denoting undefinedness. -/
abbrev functions : C := (ihom 𝒩.N).obj (𝟙_ C ⨿ 𝒩.N)

/-- `p ↦ p(0)`. -/
def atZero : functions 𝒩 ⟶ 𝟙_ C ⨿ 𝒩.N :=
  lift (toUnit _ ≫ 𝒩.zero) (𝟙 _) ≫ (ihom.ev 𝒩.N).app _

/-- The constant functions. -/
def constant : 𝟙_ C ⨿ 𝒩.N ⟶ functions 𝒩 := MonoidalClosed.curry (snd _ _)

/-- Case distinction in `1 + N`: an undefined value goes to zero, a defined one to undefined. -/
def flip : 𝟙_ C ⨿ 𝒩.N ⟶ 𝟙_ C ⨿ 𝒩.N :=
  coprod.desc (𝒩.zero ≫ coprod.inr) (toUnit _ ≫ coprod.inl)

/-- **The map `h`**: the constant-zero function when `p(0)` is undefined, and the everywhere
undefined function when `p(0)` is defined. -/
def opposite : functions 𝒩 ⟶ functions 𝒩 := atZero 𝒩 ≫ flip 𝒩 ≫ constant 𝒩

omit [Regular C] in
theorem constant_atZero : constant 𝒩 ≫ atZero 𝒩 = 𝟙 _ := by
  have h := Code.curry_ev (snd 𝒩.N (𝟙_ C ⨿ 𝒩.N)) (toUnit _ ≫ 𝒩.zero) (𝟙 _)
  rw [lift_snd, Category.id_comp] at h
  rw [atZero, ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit_assoc]
  exact h

omit [Regular C] in
/-- At input `0` the value of `h(p)` has the opposite definedness from `p`. -/
theorem opposite_atZero : opposite 𝒩 ≫ atZero 𝒩 = atZero 𝒩 ≫ flip 𝒩 := by
  rw [opposite, Category.assoc, Category.assoc, constant_atZero, Category.comp_id]

variable (ρ)

theorem degenerate_of_flip_fixed (z : T ⟶ 𝟙_ C ⨿ 𝒩.N) (h : z ≫ flip 𝒩 = z) :
    Truth.Degenerate ρ T := by
  have hU := FiniteSums.coprod_isDisjointUnion (ρ := ρ) (𝟙_ C) 𝒩.N
  refine hU.degenerate_cases z (fun S e x hx => ?_) (fun S e y hy => ?_)
  · have k : e ≫ z = (x ≫ 𝒩.zero) ≫ coprod.inr := by
      rw [← h, ← Category.assoc, hx, Category.assoc, flip, coprod.inl_desc, Category.assoc]
    exact hU.disjoint x _ (hx.symm.trans k)
  · have k : e ≫ z = (y ≫ toUnit _) ≫ coprod.inl := by
      rw [← h, ← Category.assoc, hy, Category.assoc, flip, coprod.inr_desc, Category.assoc]
    exact hU.disjoint _ y (k.symm.trans hy)

/-- **`h` has no fixed point**: a fixed point exists only in a degenerate context. -/
theorem degenerate_of_opposite_fixed (f : T ⟶ functions 𝒩) (h : f ≫ opposite 𝒩 = f) :
    Truth.Degenerate ρ T :=
  degenerate_of_flip_fixed ρ 𝒩 (f ≫ atZero 𝒩) (by
    rw [Category.assoc, ← opposite_atZero, ← Category.assoc, h])

variable {ρ}

/-! ### Decidable semidecidable truth values -/

section Decidable

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)
variable (hb : σ.Factors (Truth.bot ρ))
variable (hσ : ∀ ⦃Γ : C⦄ (P : Subobject Γ), Admissible ρ σ P → Truth.IsDecidable ρ P)

omit [HasFiniteCoproducts C] in
include hσ in
/-- When `Σ`-predicates are decidable, `L_Σ Y` is the disjoint union of the undefined element and
the defined elements. -/
theorem lift_isDisjointUnion (Y : C) :
    FiniteSums.IsDisjointUnion ρ (FiniteReturns.undefined L hD hb Y) (L Y).defined where
  mono_left := ⟨fun _ _ _ => toUnit_unique _ _⟩
  mono_right := inferInstance
  disjoint T x y h := (FiniteReturns.undefined_value hD hb x y).mp h
  cover R hi hj := by
    have hP := hσ _ (L Y).admissible
    refine eq_top_iff.mpr (le_iff_holds.mpr fun T z _ => ?_)
    refine hP.by_cases z (fun S e he => ?_) (fun S e he => ?_)
    · obtain ⟨y, hy⟩ := (Subobject.mk_factors_iff _ _).mp he
      rw [← hy]
      exact holds_precomp hj y
    · have k : e ≫ z = toUnit S ≫ FiniteReturns.undefined L hD hb Y := by
        refine (L Y).hom_ext fun {V} n y => ?_
        rw [← Category.assoc n (toUnit S), FiniteReturns.undefined_value]
        refine ⟨fun h => (Truth.holds_neg _ _).mp he n ((Subobject.mk_factors_iff _ _).mpr
          ⟨y, h.symm⟩), fun h => FiniteSums.eq_of_degenerate h _ _⟩
      rw [k]
      exact holds_precomp hi _

/-- **`L_Σ Y ≅ 1 + Y`** when `Σ`-predicates are decidable. -/
def liftIso (Y : C) : 𝟙_ C ⨿ Y ≅ (L Y).obj :=
  (coprodIsCoprod (𝟙_ C) Y).coconePointUniqueUpToIso (lift_isDisjointUnion L hD hb hσ Y).isColimit

/-- **The object of partial numerical functions is `(1 + N)^N`** when `Σ`-predicates are
decidable. -/
def partialNumericalIso (hN : Overt ρ σ 𝒩.N) :
    functions 𝒩 ≅ (ObservedDcpo.pts (FunctionObject.observed σ 𝒩 hD) : C) :=
  (ihom 𝒩.N).mapIso (liftIso L hD hb hσ 𝒩.N) ≪≫ (FunctionObject.pointsIso σ 𝒩 hD L hb hN).symm

end Decidable

end PartialNumerical

/-! ## Relative realizability over a one-element algebra -/

namespace Relative.OneElement

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

variable {A : Type u} {p : RelativePCA A} [Subsingleton A]

/-- Every carrier is a partitioned assembly, with the single available name. -/
theorem isPartitioned (V : Assembly.{u, v} p) : Assembly.IsPartitioned V :=
  ⟨fun _ _ _ _ _ => Subsingleton.elim _ _⟩

/-- The comparison of the two terminal objects. -/
def unitIso : 𝟙_ (RealizabilityObject.{u, max u v} p) ≅
    Assembly.quotientObject (Assembly.partitionedUnit.{u, max u v} p) :=
  isTerminalTensorUnit.uniqueUpToIso (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p))

/-- The global element with a given carrier label. -/
def point {V : Assembly.{u, max u v} p} (x : V) :
    𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ Assembly.quotientObject V :=
  unitIso.hom ≫ Assembly.quotientMap (homOfSubsingleton fun _ => x)

theorem point_map {V W : Assembly.{u, max u v} p} (x : V) (f : V ⟶ W) :
    point x ≫ Assembly.quotientMap f = point (f x) := by
  rw [point, Category.assoc, ← quotientMap_comp]
  rfl

theorem point_injective {V : Assembly.{u, max u v} p} : Function.Injective (point (V := V)) := by
  intro x y h
  have k := Assembly.embedding.map_injective ((cancel_epi unitIso.hom).mp h)
  exact congrArg (fun f : Assembly.partitionedUnit.{u, max u v} p ⟶ V => f PUnit.unit) k

theorem point_surjective {V : Assembly.{u, max u v} p} : Function.Surjective (point (V := V)) := by
  intro x
  obtain ⟨f, hf⟩ := Assembly.embedding_full (unitIso.inv ≫ x)
  refine ⟨f PUnit.unit, ?_⟩
  have e : (homOfSubsingleton fun _ => f PUnit.unit) = f := Assembly.Hom.ext fun _ => rfl
  rw [point, e, hf, Iso.hom_inv_id_assoc]

/-- A predicate that holds at every global element holds. -/
theorem eq_top_of_points {V : Assembly.{u, max u v} p} (R : Subobject (Assembly.quotientObject V))
    (h : ∀ x : V, R.Factors (point x)) : R = ⊤ := by
  obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover (R : RealizabilityObject.{u, max u v} p)
  obtain ⟨m, hm⟩ := Assembly.embedding_full (c ≫ R.arrow)
  have hs : ∀ x : V, ∃ w : W, m w = x := fun x => by
    obtain ⟨l, hl⟩ := regularProjective_unit c (R.factorThru _ (h x))
    obtain ⟨w, rfl⟩ := point_surjective l
    refine ⟨w, point_injective ?_⟩
    rw [← point_map, hm, ← Category.assoc, hl, Subobject.factorThru_arrow]
  choose s hs using hs
  have k : Assembly.quotientMap (homOfSubsingleton s) ≫ c ≫ R.arrow = 𝟙 _ := by
    rw [← hm, ← quotientMap_comp]
    exact (congrArg Assembly.quotientMap (Assembly.Hom.ext hs)).trans (Assembly.embedding.map_id V)
  refine eq_top_iff.mpr (le_iff_holds.mpr fun T x _ => ?_)
  refine (factors_iff_arrow ..).mpr ⟨x ≫ Assembly.quotientMap (homOfSubsingleton s) ≫ c, ?_⟩
  rw [Category.assoc, Category.assoc, k, Category.comp_id]

/-- **`Σ = 2`, and more**: every predicate is decidable. -/
theorem isDecidable {X : RealizabilityObject.{u, max u v} p} (P : Subobject X) :
    Truth.IsDecidable truthRepresentation.{u, v} P := by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover X
  refine (Descent.isDecidable_pull_cover_iff q P).mp ?_
  have ht := eq_top_of_points (Truth.disj truthRepresentation.{u, v} (pull q P)
    (Truth.neg truthRepresentation.{u, v} (pull q P))) fun x => by
      by_cases hx : (pull q P).Factors (point x)
      · exact Truth.disj_inl _ hx
      · refine Truth.disj_inr _ ((Truth.holds_neg _ _).mpr fun S e he => ?_)
        obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover S
        refine Truth.Degenerate.of_cover c (degenerate_quotientObject_iff.mpr ⟨fun w => hx ?_⟩)
        have k := holds_precomp he (point w ≫ c)
        rwa [← Category.assoc, toUnit_unique ((point w ≫ c) ≫ e) (𝟙 _), Category.id_comp] at k
  exact (Truth.isDecidable_iff _).mpr fun T x r h₁ h₀ =>
    FiniteSums.disj_cases (x := x) (by rw [ht]; exact IndexedLogic.holds_top _) h₁
      fun S e he => h₀ e ((Truth.holds_neg _ _).mp he)

/-! ### The topos is `Set` -/

/-- The assembly of global elements, with the single available name. -/
def elements (X : RealizabilityObject.{u, max u v} p) : Assembly.{u, max u v} p where
  Carrier := 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ X
  realizes _ _ := True
  inhabited _ := ⟨p.k, trivial⟩

theorem exists_presentation (X : RealizabilityObject.{u, max u v} p) :
    ∃ q : Assembly.quotientObject (elements X) ⟶ X,
      ∀ x : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ X, point (V := elements X) x ≫ q = x := by
  obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover X
  have h : ∀ x : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ X, ∃ w : W, point w ≫ c = x := by
    intro x
    obtain ⟨l, hl⟩ := regularProjective_unit c x
    obtain ⟨w, rfl⟩ := point_surjective l
    exact ⟨w, hl⟩
  choose s hs using h
  refine ⟨Assembly.quotientMap (homOfSubsingleton (X := elements X) s) ≫ c, fun x => ?_⟩
  rw [← Category.assoc, point_map]
  exact hs x

/-- The presentation of an object by its global elements. -/
def presentation (X : RealizabilityObject.{u, max u v} p) :
    Assembly.quotientObject (elements X) ⟶ X := (exists_presentation X).choose

@[simp] theorem point_presentation {X : RealizabilityObject.{u, max u v} p}
    (x : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ X) :
    point (V := elements X) x ≫ presentation X = x := (exists_presentation X).choose_spec x

/-- Arrows are determined by their values at global elements. -/
theorem hom_ext_points {X Y : RealizabilityObject.{u, max u v} p} {f g : X ⟶ Y}
    (h : ∀ x : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ X, x ≫ f = x ≫ g) : f = g := by
  obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover X
  refine (cancel_epi c).mp ?_
  have k := eq_top_of_points (equalizerSubobject (c ≫ f) (c ≫ g)) fun w => by
    rw [equalizerSubobject_factors_iff, ← Category.assoc, ← Category.assoc]
    exact h _
  have k' : (equalizerSubobject (c ≫ f) (c ≫ g)).Factors (𝟙 _) := by
    rw [k]; exact IndexedLogic.holds_top _
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at k'

/-- **Every object is isomorphic to a partitioned assembly**, that of its global elements. -/
instance presentation_isIso (X : RealizabilityObject.{u, max u v} p) : IsIso (presentation X) := by
  have hm : Mono (presentation X) := ⟨fun {T} f g h => hom_ext_points fun t => by
    obtain ⟨a, ha⟩ := point_surjective (t ≫ f)
    obtain ⟨b, hb⟩ := point_surjective (t ≫ g)
    have k := congrArg (t ≫ ·) h
    simp only [← Category.assoc] at k
    rw [← ha, ← hb, point_presentation, point_presentation] at k
    rw [← ha, ← hb]
    exact congrArg (point (V := elements X)) k⟩
  obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover X
  have e : Assembly.quotientMap (homOfSubsingleton (Y := elements X) fun w => point w ≫ c) ≫
      presentation X = c := hom_ext_points fun t => by
    obtain ⟨w, rfl⟩ := point_surjective t
    rw [← Category.assoc, point_map]
    exact point_presentation _
  have hs : StrongEpi (Assembly.quotientMap (homOfSubsingleton (Y := elements X)
      fun w => point w ≫ c) ≫ presentation X) := by rw [e]; infer_instance
  have : StrongEpi (presentation X) := strongEpi_of_strongEpi (Assembly.quotientMap
    (homOfSubsingleton (Y := elements X) fun w => point w ≫ c)) _
  exact isIso_of_mono_of_strongEpi _

variable (p) in
/-- Global sections. -/
abbrev globalSections : RealizabilityObject.{u, max u v} p ⥤ Type (max u v) :=
  coyoneda.obj (Opposite.op (𝟙_ (RealizabilityObject.{u, max u v} p)))

instance : (globalSections.{u, v} p).Faithful where
  map_injective h := hom_ext_points fun x => congrArg (fun k => k x) h

instance : (globalSections.{u, v} p).Full where
  map_surjective {X Y} F := by
    refine ⟨inv (presentation X) ≫ Assembly.quotientMap
      (homOfSubsingleton (X := elements X) (Y := elements Y) F) ≫ presentation Y, ?_⟩
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change x ≫ inv (presentation X) ≫ _ ≫ _ = F x
    have e : x ≫ inv (presentation X) = point (V := elements X) x := by
      rw [IsIso.comp_inv_eq, point_presentation]
    rw [← Category.assoc, e, ← Category.assoc, point_map]
    exact point_presentation _

instance : (globalSections.{u, v} p).EssSurj where
  mem_essImage T := by
    let V : Assembly.{u, max u v} p := ⟨T, fun _ _ => True, fun _ => ⟨p.k, trivial⟩⟩
    exact ⟨Assembly.quotientObject V,
      ⟨(Equiv.ofBijective (point (V := V)) ⟨point_injective, point_surjective⟩).symm.toIso⟩⟩

instance : (globalSections.{u, v} p).IsEquivalence where

variable (p) in
/-- **The relative realizability topos of a one-element algebra is `Set`.** -/
def setEquivalence : RealizabilityObject.{u, max u v} p ≌ Type (max u v) :=
  (globalSections.{u, v} p).asEquivalence

/-! ### Proposition 7.11 -/

variable (p) in
/-- The object `P` of partial numerical functions, the effective points of the function domain
in `RT(B, A)`. -/
abbrev computations : RealizabilityObject.{u, max u v} p :=
  ObservedDcpo.pts (FunctionObject.observed (sigmaTruth.{u, v} p) (modelNumerals.{u, v} p)
    rosoliniDominance.{u, v})

variable (p) in
/-- **`P = (1 + N)^N`** in the one-element model. -/
def computationsIso :
    PartialNumerical.functions (modelNumerals.{u, v} p) ≅ computations.{u, v} p :=
  PartialNumerical.partialNumericalIso (modelNumerals.{u, v} p)
    (fun Y => PartialSingleton.classifier rosoliniDominance.{u, v} Y) rosoliniDominance.{u, v}
    bot_mem_sigma.{u, v} (fun _ P _ => isDecidable P) modelNumerals_overt.{u, v}

variable (p) in
/-- The map `h : P → P`. -/
def opposite : computations.{u, v} p ⟶ computations.{u, v} p :=
  (computationsIso p).inv ≫ PartialNumerical.opposite (modelNumerals.{u, v} p) ≫
    (computationsIso p).hom

/-- `h` has a fixed point in degenerate contexts only. -/
theorem degenerate_of_opposite_fixed {T : RealizabilityObject.{u, max u v} p}
    (f : T ⟶ computations.{u, v} p) (h : f ≫ opposite p = f) :
    Truth.Degenerate truthRepresentation.{u, v} T := by
  refine PartialNumerical.degenerate_of_opposite_fixed _ (modelNumerals.{u, v} p)
    (f ≫ (computationsIso p).inv) ?_
  have k := congrArg (· ≫ (computationsIso p).inv) h
  simpa only [opposite, Category.assoc, Iso.hom_inv_id, Category.comp_id] using k

variable (p) in
/-- The tracked name transformation implementing `h` on the presentation by global elements. -/
def transformation : elements (computations.{u, v} p) ⟶ elements (computations.{u, v} p) :=
  homOfSubsingleton fun x => x ≫ opposite p

theorem transformation_presentation :
    Assembly.quotientMap (transformation.{u, v} p) ≫ presentation (computations.{u, v} p) =
      presentation _ ≫ opposite p := hom_ext_points fun t => by
  obtain ⟨x, rfl⟩ := point_surjective (V := elements (computations.{u, v} p)) t
  rw [← Category.assoc, point_map, ← Category.assoc]
  exact (point_presentation (X := computations.{u, v} p) (x ≫ opposite p)).trans
    (congrArg (· ≫ opposite p) (point_presentation x)).symm

variable (p) in
/-- **Proposition 7.11**: over a one-element algebra the object `P` of partial numerical functions
has a partitioned presentation `q`, which is an isomorphism, and a tracked name transformation `t`,
such that `q(c) = q(t(c))` in degenerate contexts only. -/
theorem no_transport :
    ∃ (V : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned V)
      (q : Assembly.quotientObject V ≅ computations.{u, v} p) (t : V ⟶ V),
      ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (c : T ⟶ Assembly.quotientObject V),
        c ≫ Assembly.quotientMap t ≫ q.hom = c ≫ q.hom →
          Truth.Degenerate truthRepresentation.{u, v} T :=
  ⟨elements _, isPartitioned _, asIso (presentation _), transformation p, fun T c h =>
    degenerate_of_opposite_fixed (c ≫ presentation _) (by
      rw [Category.assoc, ← transformation_presentation]
      exact h)⟩

variable (p) in
/-- Raw realizer equations are trivial while carrier labels differ: every available name realizes
both a label `c` and its transform `t(c)`, and their denotations are different. -/
theorem exists_realizer_eq_denotation_ne :
    ∃ (V : Assembly.{u, max u v} p) (q : Assembly.quotientObject V ⟶ computations.{u, v} p)
      (_ : IsRegularEpi q) (t : V ⟶ V),
      ∀ c : V, (∀ a : A, V.realizes a c ∧ V.realizes a (t c)) ∧ t c ≠ c ∧
        point (t c) ≫ q ≠ point c ≫ q := by
  have h (c : elements (computations.{u, v} p)) :
      point (transformation p c) ≫ presentation _ ≠ point c ≫ presentation _ := fun h => by
    rw [← point_map, Category.assoc, transformation_presentation, ← Category.assoc] at h
    exact not_degenerate_unit p (degenerate_of_opposite_fixed _ h)
  exact ⟨elements _, presentation _, inferInstance, transformation p, fun c =>
    ⟨fun _ => ⟨trivial, trivial⟩, fun e => h c (by rw [e]), h c⟩⟩

variable (p) in
/-- **§7.2.5**: a tracked name transformation need not respect denotation. Then its semantic
relation, the regular image of `(q, t ≫ q)`, is total and is not single valued. -/
theorem exists_not_functional :
    ∃ (V D : Assembly.{u, max u v} p)
      (q : Assembly.quotientObject V ⟶ Assembly.quotientObject D) (_ : IsRegularEpi q) (t : V ⟶ V),
      ¬ ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (x y y' : T ⟶ Assembly.quotientObject D)
        (γ : T ⟶ 𝟙_ _),
        (Relational.graphImage q (fst _ (𝟙_ _) ≫ Assembly.quotientMap t ≫ q)).Factors
            (lift (lift x y) γ) →
          (Relational.graphImage q (fst _ (𝟙_ _) ≫ Assembly.quotientMap t ≫ q)).Factors
            (lift (lift x y') γ) → y = y' := by
  let D : Assembly.{u, max u v} p :=
    ⟨ULift.{max u v} Bool, fun _ _ => True, fun _ => ⟨p.k, trivial⟩⟩
  let V : Assembly.{u, max u v} p :=
    ⟨ULift.{max u v} Bool × ULift.{max u v} Bool, fun _ _ => True, fun _ => ⟨p.k, trivial⟩⟩
  let q : V ⟶ D := homOfSubsingleton Prod.fst
  let s : D ⟶ V := homOfSubsingleton fun d => (d, d)
  let t : V ⟶ V := homOfSubsingleton Prod.swap
  have : IsSplitEpi (Assembly.quotientMap q) := IsSplitEpi.mk' ⟨Assembly.quotientMap s, by
    rw [← quotientMap_comp]
    exact Assembly.embedding.map_id D⟩
  refine ⟨V, D, Assembly.quotientMap q, inferInstance, t, fun h => ?_⟩
  have k := (Relational.graphImage_functional_iff _ _).mp h (point (V := V) (⟨true⟩, ⟨true⟩))
    (point (V := V) (⟨true⟩, ⟨false⟩)) (𝟙 _) (by rw [point_map, point_map]; rfl)
  rw [lift_fst_assoc, lift_fst_assoc, ← quotientMap_comp, point_map, point_map] at k
  exact Bool.noConfusion (congrArg ULift.down (point_injective k))

end Relative.OneElement

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

/-- **Proposition 7.11**: the general framework does not imply that every name transformation has a
fixed point after denotation, even on the object of partial numerical functions. Already the local
existence of a fixed point, for tracked transformations of partitioned presentations, fails. -/
theorem unrestricted_transport_fails :
    ¬ ∀ (A : Type u) (p : RelativePCA A) (V : Assembly.{u, max u v} p)
      (_ : Assembly.IsPartitioned V)
      (q : Assembly.quotientObject V ⟶ OneElement.computations.{u, v} p) (_ : IsRegularEpi q)
      (t : V ⟶ V),
      Locally (𝟙_ (RealizabilityObject.{u, max u v} p)) fun S _ =>
        ∃ c : S ⟶ Assembly.quotientObject V, c ≫ Assembly.quotientMap t ≫ q = c ≫ q := by
  intro h
  obtain ⟨V, hV, q, t, ht⟩ := OneElement.no_transport.{u, v} unitPCA.{u}.absolute
  obtain ⟨S, e, he, c, hc⟩ := h _ _ V hV q.hom inferInstance t
  exact not_degenerate_unit _ (Truth.Degenerate.of_cover e (ht c hc))

end Relative

end EffectiveDomainTheory
