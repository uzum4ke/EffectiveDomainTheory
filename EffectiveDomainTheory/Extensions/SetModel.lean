import EffectiveDomainTheory.Semidecidability.Overtness
import EffectiveDomainTheory.Semidecidability.Lifting
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-! # The Set boundary case

This file works in the model in sets, which the manuscript, *Synthetic Computability via
Effective Domain Theory*, does not use. It is an extension (see the Extensions section of
`docs/standalone-index.md`), and its numbers refer to the earlier manuscript *Synthetic Algorithmic
Information and Randomness*.

In the category of types the two constant streams suffice to cover the truth-value
object. All predicates are admissible, all sets are overt, and partial values are
ordinary option values. The construction uses classical reasoning only in this model.
-/

noncomputable section

universe u

namespace EffectiveDomainTheory.SetModel

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality

private theorem regularEpi_of_surjective {X Y : Type u} (f : X ⟶ Y)
    (hf : Function.Surjective f) : IsRegularEpi f := by
  have : IsSplitEpi f := IsSplitEpi.mk'
    ⟨TypeCat.ofHom (Function.surjInv hf), by ext y; exact Function.rightInverse_surjInv hf y⟩
  infer_instance

instance : Regular (Type u) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := by
    apply MorphismProperty.IsStableUnderBaseChange.of_forall_exists_isPullback
    intro X Y Z f g _ hg
    have : IsRegularEpi g := hg
    have hs := (CategoryTheory.epi_iff_surjective g).mp inferInstance
    let sq := IsPullback.of_hasPullback g f
    refine ⟨_, pullback.snd g f, pullback.fst g f, sq.flip, ?_⟩
    apply regularEpi_of_surjective
    intro x
    obtain ⟨y, hy⟩ := hs (f x)
    obtain ⟨p, _, hp⟩ := Types.exists_of_isPullback sq y x hy
    exact ⟨p, hp⟩

abbrev Truth : Type u := ULift.{u} Prop

private def truthMap : PUnit ⟶ Truth.{u} := TypeCat.ofHom (fun _ => ULift.up True)

private def characteristic {U X : Type u} (m : U ⟶ X) : X ⟶ Truth.{u} :=
  TypeCat.ofHom (fun x => ULift.up (∃ y, m y = x))

/-- The truth mono in Set is the point `True` in the object of propositions. -/
def truthClassifier : Subobject.Classifier (Type u) where
  Ω₀ := PUnit
  Ω := Truth.{u}
  truth := truthMap
  mono_truth := (CategoryTheory.mono_iff_injective _).mpr
    (fun _ _ _ => Subsingleton.elim _ _)
  χ₀ _ := TypeCat.ofHom fun _ => PUnit.unit
  χ m := characteristic m
  isPullback := by
    intro U X m _
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨?_, fun _ _ h => CategoryTheory.injective_of_mono m h.1, ?_⟩
    · ext x
      exact iff_true_intro ⟨x, rfl⟩
    · intro x p h
      have hx : ∃ y, m y = x := by
        change (ULift.up (∃ y, m y = x) : Truth) = ULift.up True at h
        exact (congrArg ULift.down h).mpr trivial
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, hy, Subsingleton.elim _ _⟩
  uniq := by
    intro U X m _ low χ sq
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, _⟩ := Types.exists_of_isPullback sq x PUnit.unit
        (ULift.ext (propext (iff_true_intro h)))
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg ULift.down (ConcreteCategory.congr_hom sq.w y)).mpr trivial

abbrev truthRepresentation : SubobjectRepresentableBy Truth.{u} :=
  truthClassifier.representableBy

private abbrev NatObject := ULift.{u} ℕ
private abbrev Bit := ULift.{u} Bool
private def trueBit : PUnit ⟶ Bit.{u} := TypeCat.ofHom fun _ => ULift.up true
private instance : Mono trueBit.{u} :=
  (CategoryTheory.mono_iff_injective _).mpr (fun _ _ _ => Subsingleton.elim _ _)

private abbrev truePredicate : Subobject Bit.{u} := Subobject.mk trueBit.{u}

abbrev hit := finiteHit truthRepresentation NatObject.{u} truePredicate.{u}
abbrev sigma := rosoliniImage hit.{u}

private theorem hit_iff (s : NatObject.{u} ⟶ Bit.{u}) :
    (hit s).down ↔ ∃ n : NatObject.{u}, (s n).down = true := by
  let test : NatObject.{u} ⊗ (NatObject.{u} ⟶ Bit.{u}) ⟶ Bit.{u} :=
    (ihom.ev NatObject.{u}).app Bit.{u}
  let proj := snd NatObject.{u} (NatObject.{u} ⟶ Bit.{u})
  let P := (Subobject.pullback test).obj truePredicate.{u}
  let q := P.arrow ≫ proj
  change (∃ a, ((Subobject.«exists» proj).obj P).arrow a = s) ↔ _
  have hImage : (Subobject.«exists» proj).obj P = imageSubobject q :=
    Subobject.exists_eq_imageSubobject proj P
  rw [hImage]
  have hRange : (∃ a, (imageSubobject q).arrow a = s) ↔ ∃ a, q a = s := by
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := (CategoryTheory.epi_iff_surjective (factorThruImageSubobject q)).mp
        inferInstance a
      exact ⟨b, (ConcreteCategory.congr_hom (imageSubobject_arrow_comp q) b).symm.trans
        (congrArg (fun p => (imageSubobject q).arrow p) hb)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨factorThruImageSubobject q a,
        ConcreteCategory.congr_hom (imageSubobject_arrow_comp q) a⟩
  rw [hRange]
  let sq := Subobject.isPullback test truePredicate.{u}
  have ht (b : (truePredicate.{u} : Type u)) : truePredicate.{u}.arrow b = ULift.up true := by
    exact (ConcreteCategory.congr_hom (Subobject.underlyingIso_hom_comp_eq_mk trueBit.{u}) b).symm
  constructor
  · rintro ⟨a, ha⟩
    let p := P.arrow a
    have h : truePredicate.{u}.arrow (Subobject.pullbackπ test truePredicate.{u} a) = test p :=
      ConcreteCategory.congr_hom sq.w a
    rw [ht] at h
    change p.2 = s at ha
    change ULift.up true = p.2 p.1 at h
    exact ⟨p.1, by rw [← ha]; exact (congrArg ULift.down h).symm⟩
  · rintro ⟨n, hn⟩
    let b := (Subobject.underlyingIso trueBit.{u}).inv PUnit.unit
    have h : truePredicate.{u}.arrow b = test (n, s) := by
      rw [ht]
      exact ULift.ext hn.symm
    obtain ⟨a, _, ha⟩ := Types.exists_of_isPullback sq b (n, s) h
    exact ⟨a, congrArg Prod.snd ha⟩

theorem sigma_eq_top : sigma.{u} = ⊤ := by
  classical
  have h : Function.Surjective (hit.{u}) := by
    intro p
    let s : NatObject ⟶ Bit := TypeCat.ofHom (fun _ => ULift.up (decide p.down))
    refine ⟨s, ULift.ext (propext ((hit_iff s).trans ?_))⟩
    exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨ULift.up 0, decide_eq_true h⟩⟩
  have := regularEpi_of_surjective hit h
  simpa only [Category.comp_id, imageSubobject_mono, ← Subobject.top_eq_id] using
    imageSubobject_comp_of_strongEpi hit (𝟙 Truth)

theorem dominance : IsDominance truthRepresentation sigma.{u} :=
  sigma_eq_top.symm ▸ all_isDominance truthRepresentation

theorem overt (X : Type u) : Overt truthRepresentation sigma.{u} X := by
  intro T P _
  rw [sigma_eq_top]
  exact admissible_all _ _

private def optionName {U X Y : Type u} (m : U ⟶ X) (v : U ⟶ Y) : X ⟶ Option Y := by
  classical
  exact TypeCat.ofHom (fun x => if h : ∃ a, m a = x then some (v (Classical.choose h)) else none)

private theorem optionName_pullback {U X Y : Type u} (m : U ⟶ X) [Mono m] (v : U ⟶ Y) :
    IsPullback v m (TypeCat.ofHom some) (optionName m v) := by
  classical
  have hm := CategoryTheory.injective_of_mono m
  have eqValue (a : U) : optionName m v (m a) = some (v a) := by
    unfold optionName
    change (if h : ∃ b, m b = m a then some (v (Classical.choose h)) else none) = _
    let h : ∃ b, m b = m a := ⟨a, rfl⟩
    rw [dite_eq_left h]
    exact congrArg (fun a => some (v a)) (hm (Classical.choose_spec h))
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨by apply ConcreteCategory.hom_ext; intro a; exact (eqValue a).symm,
    fun _ _ h => hm h.2, ?_⟩
  intro y x h
  by_cases hx : ∃ a, m a = x
  · obtain ⟨a, rfl⟩ := hx
    exact ⟨a, (Option.some.inj (h.trans (eqValue a))).symm, rfl⟩
  · unfold optionName at h
    change some y = (if h : ∃ a, m a = x then some (v (Classical.choose h)) else none) at h
    simp [hx] at h

/-- The usual option classifier realizes unrestricted partial maps in Set. -/
def optionClassifier (Y : Type u) : PartialMapClassifier truthRepresentation sigma.{u} Y where
  obj := Option Y
  defined := TypeCat.ofHom some
  mono_defined := (CategoryTheory.mono_iff_injective _).mpr (fun _ _ => Option.some.inj)
  admissible := by rw [sigma_eq_top]; exact admissible_all _ _
  universal := by
    intro U X m _ v _
    refine ⟨optionName m v, optionName_pullback m v, ?_⟩
    intro g sq
    apply ConcreteCategory.hom_ext
    intro x
    apply Option.ext
    intro y
    have same (f : _ ⟶ Option Y) (s : IsPullback v m (TypeCat.ofHom some) f) :
        some y = f x ↔ ∃ a, v a = y ∧ m a = x := by
      refine ⟨Types.exists_of_isPullback s y x, ?_⟩
      rintro ⟨a, rfl, rfl⟩
      exact ConcreteCategory.congr_hom s.w a
    simpa only [eq_comm] using
      (same g sq).trans (same (optionName m v) (optionName_pullback m v)).symm

/-- The generic lift agrees with the option model, over the defined-value mono. -/
def liftIsoOption (Y : Type u) :
    PartialSingleton.Lift truthRepresentation sigma.{u} Y ≅ Option Y :=
  (PartialSingleton.classifier dominance Y).comparisonIso (optionClassifier Y)

end EffectiveDomainTheory.SetModel
