import EffectiveDomainTheory.Extensions.SetObservationInformation
import EffectiveDomainTheory.DomainTheory.OrderedSets
import EffectiveDomainTheory.OrderTheory.Approximation

/-!
# Dcpos in Set and a noncontinuous effective dcpo (Example 4.25)

This file works in the model in sets, which the manuscript, *Synthetic Computability via
Effective Domain Theory*, does not use. It is an extension (see the Extensions section of
`docs/standalone-index.md`), and its numbers refer to the earlier manuscript *Synthetic Algorithmic
Information and Randomness*. The manuscript's Example 15.6 states the corresponding example in
`Eff`.

In the Set model a subobject contains a map exactly when it contains each of its values. So a
partial order on a set, read through its characteristic map, is an Ω-category whose relation
holds pointwise. If every nonempty directed subset has a supremum, the map sending an internal
ideal to the supremum of its members makes it an internal dcpo.

Example 4.25 takes two disjoint increasing ω-chains with a common least element `0` and a
common greatest element `1`, each chain with supremum `1`. Each chain together with `0` is an
ideal with supremum `1`, and the two such ideals meet only in `0`. So `0` is the only element way
below `1`, and the dcpo is not continuous. With all Scott opens as observations it is an
effective dcpo (Theorem 4.14): continuity is not built into the general algebra definition.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace EffectiveDomainTheory.SetModel

open OrderedSet

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

/-! ## Pointwise truth in Set -/

/-- The global element at `x`. -/
def point {X : Type u} (x : X) : 𝟙_ (Type u) ⟶ X := TypeCat.ofHom fun _ => x

theorem point_comp {X Y : Type u} (x : X) (f : X ⟶ Y) : point x ≫ f = point (f x) := rfl

/-- A subobject in Set contains a map exactly when it contains each of its values. -/
theorem factors_iff_points {X Γ : Type u} (S : Subobject X) (g : Γ ⟶ X) :
    S.Factors g ↔ ∀ γ : Γ, S.Factors (point (g γ)) := by
  constructor
  · intro h γ
    rw [← point_comp]
    exact holds_precomp h _
  · intro h
    have hg : g = TypeCat.ofHom (fun γ => S.factorThru _ (h γ) PUnit.unit) ≫ S.arrow := by
      ext γ
      exact (ConcreteCategory.congr_hom (S.factorThru_arrow _ (h γ)) PUnit.unit).symm
    rw [hg]
    exact Subobject.factors_comp_arrow _

/-- A truth value holds exactly when it is true at every point. -/
theorem holds_iff {Γ : Type u} (p : Γ ⟶ Truth.{u}) :
    Truth.Holds truthRepresentation p ↔ ∀ γ, (p γ).down := by
  change (pull (𝟙 _) (Subobject.mk truthClassifier.truth)).Factors p ↔ _
  rw [holds_pull, Category.comp_id, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨k, hk⟩ γ
    have h : (ULift.up True : Truth.{u}) = p γ := ConcreteCategory.congr_hom hk γ
    rw [← h]
    trivial
  · intro h
    refine ⟨TypeCat.ofHom fun _ => PUnit.unit, ?_⟩
    ext γ
    exact congrArg ULift.up (propext (iff_true_intro (h γ))).symm

/-- The subobject of `X` classified by a predicate on its elements. -/
def classified {X : Type u} (φ : X → Prop) : Subobject X :=
  truthRepresentation.homEquiv (TypeCat.ofHom fun x => ULift.up (φ x))

theorem factors_classified {X Γ : Type u} (φ : X → Prop) (g : Γ ⟶ X) :
    (classified φ).Factors g ↔ ∀ γ, φ (g γ) := by
  rw [classified, ← Truth.pull_value, holds_pull]
  exact holds_iff _

/-! ## Partial orders as Ω-categories -/

variable (X : Type u) [PartialOrder X]

/-- A partial order on a set, as an Ω-category of the Set model. -/
abbrev ofOrder : OmegaCat truthRepresentation.{u} :=
  OmegaCat.ofMatrix (A := X) (classified (X := X ⊗ X) fun p : X × X => p.1 ≤ p.2)
    (fun _ _ => (factors_classified _ _).mpr fun _ => le_refl _)
    (fun _ _ _ _ hxy hyz => (factors_classified _ _).mpr fun γ =>
      le_trans ((factors_classified _ _).mp hxy γ) ((factors_classified _ _).mp hyz γ))

variable {X}

theorem ofOrder_relates {Γ : Type u} (x y : Γ ⟶ X) :
    (ofOrder X).relates x y ↔ ∀ γ, x γ ≤ y γ := by
  change (ofOrder X).matrix.Factors (lift x y) ↔ _
  rw [OmegaCat.matrix_ofMatrix, factors_classified]
  exact Iff.rfl

variable (X)

theorem ofOrder_separated : (ofOrder X).IsSeparated := by
  intro T x y hxy hyx
  ext γ
  exact le_antisymm ((ofOrder_relates x y).mp hxy γ) ((ofOrder_relates y x).mp hyx γ)

/-! ## Ideals of a partial order -/

/-- The members of an element of the internal ideal object. -/
def members (I : (Ideal.obj (ofOrder X)).carrier) : Set X :=
  {x | Ideal.Mem (ofOrder X) (point x) (point I)}

variable {X}

theorem mem_iff {Γ : Type u} (a : Γ ⟶ X) (I : Γ ⟶ (Ideal.obj (ofOrder X)).carrier) :
    Ideal.Mem (ofOrder X) a I ↔ ∀ γ, a γ ∈ members X (I γ) := by
  change (Ideal.family (ofOrder X)).Factors (lift a I) ↔ _
  rw [factors_iff_points]
  exact Iff.rfl

theorem members_nonempty (I : (Ideal.obj (ofOrder X)).carrier) : (members X I).Nonempty := by
  obtain ⟨S, e, he, a, ha⟩ := Ideal.inhabited (ofOrder X) (point I)
  obtain ⟨s, -⟩ := (epi_iff_surjective e).mp inferInstance PUnit.unit
  exact ⟨a s, (mem_iff a (e ≫ point I)).mp ha s⟩

theorem members_directed (I : (Ideal.obj (ofOrder X)).carrier) :
    DirectedOn (· ≤ ·) (members X I) := by
  intro x hx y hy
  obtain ⟨S, e, he, z, hz, hxz, hyz⟩ :=
    Ideal.directed (ofOrder X) (a := point x) (b := point y) hx hy
  obtain ⟨s, -⟩ := (epi_iff_surjective e).mp inferInstance PUnit.unit
  exact ⟨z s, (mem_iff z (e ≫ point I)).mp hz s, (ofOrder_relates _ _).mp hxz s,
    (ofOrder_relates _ _).mp hyz s⟩

/-- The internal ideal with the given members. -/
def idealOf (L : Set X) (hL : IsIdeal L) : 𝟙_ (Type u) ⟶ (Ideal.obj (ofOrder X)).carrier :=
  Ideal.encode (ofOrder X) (classified (X := X ⊗ 𝟙_ (Type u)) fun p : X × PUnit => p.1 ∈ L)
    { lower := fun _ _ _ hab hb => (factors_classified _ _).mpr fun t =>
        hL.lower ((ofOrder_relates _ _).mp hab t) ((factors_classified _ _).mp hb t)
      inhabited := fun _ => Locally.here ⟨TypeCat.ofHom fun _ => hL.nonempty.some,
        (factors_classified _ _).mpr fun _ => hL.nonempty.some_mem⟩
      directed := fun _ a b ha hb => by
        have hz : ∀ t, ∃ z ∈ L, a t ≤ z ∧ b t ≤ z := fun t =>
          hL.directed _ ((factors_classified _ _).mp ha t) _ ((factors_classified _ _).mp hb t)
        choose z hzL hza hzb using hz
        exact Locally.here ⟨TypeCat.ofHom z, (factors_classified _ _).mpr hzL,
          (ofOrder_relates _ _).mpr hza, (ofOrder_relates _ _).mpr hzb⟩ }

theorem members_idealOf (L : Set X) (hL : IsIdeal L) :
    members X (idealOf L hL PUnit.unit) = L := by
  ext x
  change Ideal.Mem _ (point x) (point (idealOf L hL PUnit.unit)) ↔ x ∈ L
  have h : point (idealOf L hL PUnit.unit) = 𝟙 _ ≫ idealOf L hL := by
    ext t
    rfl
  rw [h, idealOf, Ideal.mem_encode]
  exact (factors_classified _ _).trans ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-! ## Dcpos in Set -/

variable (d : DirectedSup X)

theorem isLUB_members (I : (Ideal.obj (ofOrder X)).carrier) :
    IsLUB (members X I) (d.sup (members X I)) :=
  d.isLUB _ (members_nonempty I) (members_directed I)

/-- The supremum of the members of an internal ideal. -/
def supMap : Ideal.obj (ofOrder X) ⟶ ofOrder X :=
  OmegaFunctor.ofArrow (TypeCat.ofHom fun I => d.sup (members X I)) (by
    intro T I J h
    apply (ofOrder_relates _ _).mpr
    intro t
    exact (isLUB_members d (I t)).mono (isLUB_members d (J t)) fun x hx =>
      (Ideal.relates_iff _ I J).mp h (point t) (point x) hx)

theorem supMap_adj : OmegaFunctor.IsAdjoint (supMap d) (Ideal.yoneda (ofOrder X)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I p
  rw [ofOrder_relates, Ideal.relates_iff]
  constructor
  · intro h S e a ha
    rw [← Category.assoc, Ideal.mem_yoneda, ofOrder_relates]
    intro s
    exact le_trans ((isLUB_members d (I (e s))).1 ((mem_iff a (e ≫ I)).mp ha s)) (h (e s))
  · intro h t
    apply (isLUB_members d (I t)).2
    intro x hx
    have hm := h (point t) (point x) hx
    rw [← Category.assoc, Ideal.mem_yoneda, ofOrder_relates] at hm
    exact hm PUnit.unit

/-- A dcpo in Set as an internal dcpo of the Set model. -/
def toDcpo : Ideal.Algebra truthRepresentation.{u} :=
  Ideal.algebraOfSup (supMap d) (ofOrder_separated X) (supMap_adj d)

theorem toDcpo_a_arrow :
    (toDcpo d).a.arrow = TypeCat.ofHom fun I : (Ideal.obj (ofOrder X)).carrier =>
      d.sup (members X I) := rfl

/-! ## Way-below and continuity in Set -/

/-- Internal way-below at global elements is way-below in Set. -/
theorem wayBelow_of_wayBelow {q x : X}
    (h : (Ideal.wayBelow (toDcpo d)).Holds (point q) (point x)) : WayBelow d q x := by
  intro L hL hx
  have hm := (Ideal.wayBelow_iff _ _ _).mp h (𝟙 _) (idealOf L hL) (by
    apply (ofOrder_relates _ _).mpr
    intro t
    change x ≤ d.sup (members X (idealOf L hL PUnit.unit))
    rw [members_idealOf]
    exact hx)
  have hq := (mem_iff _ _).mp hm PUnit.unit
  rw [members_idealOf] at hq
  exact hq

/-- In a continuous dcpo every element is below each upper bound of the elements way below
it. -/
theorem le_of_isContinuous (hc : Ideal.IsContinuous (toDcpo d)) (x u : X)
    (hu : ∀ q, WayBelow d q x → q ≤ u) : x ≤ u := by
  have hr : (Ideal.approximation (toDcpo d) hc.ideal).arrow ≫ (toDcpo d).a.arrow = 𝟙 _ := by
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id] using
      congrArg OmegaFunctor.arrow hc.reconstruct
  rw [toDcpo_a_arrow] at hr
  have h1 := ConcreteCategory.congr_hom hr x
  have hx : x = d.sup (members X ((Ideal.approximation (toDcpo d) hc.ideal).arrow x)) :=
    h1.symm
  rw [hx]
  apply (isLUB_members d _).2
  intro q hq
  exact hu q (wayBelow_of_wayBelow d
    ((Ideal.mem_approximation _ hc.ideal (point q) (point x)).mp hq))

/-! ## Example 4.25: two chains with a common top -/

open TwoChain

/-- The two-chain dcpo as an internal dcpo of the Set model. -/
abbrev twoChainDcpo : Ideal.Algebra truthRepresentation.{u} := toDcpo directedSup.{u}

/-- **Example 4.25**: the two-chain dcpo is not continuous. -/
theorem not_isContinuous_twoChainDcpo : ¬ Ideal.IsContinuous twoChainDcpo.{u} := fun hc =>
  not_top_le_bot (le_of_isContinuous directedSup hc top bot fun _ hq =>
    (wayBelow_top hq).symm ▸ le_refl _)

/-- **Example 4.25**: the two-chain dcpo, observed by all its Scott opens. -/
abbrev twoChain : EffectiveDcpo truthRepresentation.{u} sigma.{u} :=
  EffectiveDcpo.ofObservedDcpo.obj (ObservedDcpo.allScott twoChainDcpo)

/-- Since `Σ = Ω` in Set, every point of the two-chain effective dcpo is effective. -/
theorem twoChain_points : twoChain.{u}.A.points = ⊤ :=
  points_eq_top sigma_eq_top _

/-- **Example 4.25**: the two-chain effective dcpo is not continuous. -/
theorem not_isContinuous_twoChain : ¬ Ideal.IsContinuous (EffectiveDcpo.dcpo twoChain.{u}) :=
  not_isContinuous_twoChainDcpo

end EffectiveDomainTheory.SetModel
