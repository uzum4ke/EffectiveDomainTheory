import EffectiveDomainTheory.OrderTheory.KleisliCompletion
import EffectiveDomainTheory.OrderTheory.ContinuousRetracts
import EffectiveDomainTheory.OrderTheory.FixedAlgebras
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The ordinary continuous completion as a Karoubi envelope (§9) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}

abbrev ContinuousCategory (ρ : SubobjectRepresentableBy Ω) :=
  ObjectProperty.FullSubcategory (fun D : Algebra ρ => IsContinuous D)

private abbrev K := Karoubi (KleisliCategory ρ)

private def splitKar (A : K (ρ := ρ)) :
    AlgebraSplitting (kleisliToFree.map A.p) :=
  splitFixed (kleisliToFree.map A.p) (by rw [← CategoryTheory.Functor.map_comp, A.idem])

private theorem absorb_left {A B : K (ρ := ρ)} (f : A ⟶ B) :
    (splitKar A).project ≫ (splitKar A).inclusion ≫ kleisliToFree.map f.f =
      kleisliToFree.map f.f := by
  rw [← Category.assoc, (splitKar A).idempotent, ← CategoryTheory.Functor.map_comp,
    Karoubi.p_comp]

private theorem absorb_right {A B : K (ρ := ρ)} (f : A ⟶ B) :
    kleisliToFree.map f.f ≫ ((splitKar B).project ≫ (splitKar B).inclusion) =
      kleisliToFree.map f.f := by
  rw [(splitKar B).idempotent, ← CategoryTheory.Functor.map_comp, Karoubi.comp_p]

attribute [reassoc] absorb_left

private theorem transport_forward {A B : K (ρ := ρ)} (f : A ⟶ B) :
    (splitKar A).project ≫
      ((splitKar A).inclusion ≫ kleisliToFree.map f.f ≫ (splitKar B).project) ≫
      (splitKar B).inclusion = kleisliToFree.map f.f := by
  calc
    _ = (splitKar A).project ≫ (splitKar A).inclusion ≫
        (kleisliToFree.map f.f ≫ ((splitKar B).project ≫ (splitKar B).inclusion)) := by
      simp only [Category.assoc]
    _ = _ := by rw [absorb_right, absorb_left]

private theorem split_id {D : Algebra ρ} {r : D ⟶ D} (s : AlgebraSplitting r) :
    s.inclusion ≫ r ≫ s.project = 𝟙 s.obj := by
  calc
    _ = s.inclusion ≫ (s.project ≫ s.inclusion) ≫ s.project :=
      congrArg (fun u => s.inclusion ≫ u ≫ s.project) s.idempotent.symm
    _ = _ := by simp only [Category.assoc, s.split_assoc, s.split]

private theorem compatible {D E : Algebra ρ} {r : D ⟶ D} {q : E ⟶ E}
    (s : AlgebraSplitting r) (t : AlgebraSplitting q) (g : s.obj ⟶ t.obj) :
    r ≫ (s.project ≫ g ≫ t.inclusion) ≫ q = s.project ≫ g ≫ t.inclusion := by
  calc
    _ = (s.project ≫ s.inclusion) ≫ (s.project ≫ g ≫ t.inclusion) ≫
        (t.project ≫ t.inclusion) :=
      congrArg₂ (fun a b => a ≫ (s.project ≫ g ≫ t.inclusion) ≫ b) s.idempotent.symm
        t.idempotent.symm
    _ = _ := by simp only [Category.assoc, s.split_assoc, t.split_assoc]

private theorem transport_back {D E : Algebra ρ} {r : D ⟶ D} {q : E ⟶ E}
    (s : AlgebraSplitting r) (t : AlgebraSplitting q) (g : s.obj ⟶ t.obj) :
    s.inclusion ≫ (s.project ≫ g ≫ t.inclusion) ≫ t.project = g := by
  calc
    _ = (s.inclusion ≫ s.project) ≫ g ≫ (t.inclusion ≫ t.project) := by simp only [Category.assoc]
    _ = _ := by simp only [s.split, t.split, Category.id_comp, Category.comp_id]

abbrev karoubiToContinuous : K (ρ := ρ) ⥤ ContinuousCategory ρ where
  obj A := ⟨(splitKar A).obj, continuous_of_free_retract (splitKar A).split⟩
  map f := ⟨(splitKar _).inclusion ≫ kleisliToFree.map f.f ≫ (splitKar _).project⟩
  map_id A := by
    apply ObjectProperty.hom_ext
    change (splitKar A).inclusion ≫ kleisliToFree.map A.p ≫ (splitKar A).project = 𝟙 _
    exact split_id (splitKar A)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    change (splitKar _).inclusion ≫ kleisliToFree.map (f.f ≫ g.f) ≫ (splitKar _).project =
      ((splitKar _).inclusion ≫ kleisliToFree.map f.f ≫ (splitKar _).project) ≫
        (splitKar _).inclusion ≫ kleisliToFree.map g.f ≫ (splitKar _).project
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, absorb_left_assoc g]

private def unsplitMap {A B : K (ρ := ρ)}
    (g : karoubiToContinuous.obj A ⟶ karoubiToContinuous.obj B) :
    A ⟶ B where
  f := kleisliToFree_fullyFaithful.preimage
    ((splitKar A).project ≫ g.hom ≫ (splitKar B).inclusion)
  comm := by
    apply kleisliToFree_fullyFaithful.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      kleisliToFree_fullyFaithful.map_preimage]
    exact compatible (splitKar A) (splitKar B) g.hom

def karoubiToContinuous_fullyFaithful : (karoubiToContinuous (ρ := ρ)).FullyFaithful where
  preimage := unsplitMap
  map_preimage g := by
    apply ObjectProperty.hom_ext
    change (splitKar _).inclusion ≫ kleisliToFree.map (unsplitMap g).f ≫ (splitKar _).project =
      g.hom
    rw [unsplitMap, kleisliToFree_fullyFaithful.map_preimage]
    exact transport_back _ _ g.hom
  preimage_map f := by
    apply Karoubi.Hom.ext
    apply kleisliToFree_fullyFaithful.map_injective
    rw [unsplitMap, kleisliToFree_fullyFaithful.map_preimage]
    change (splitKar _).project ≫
      ((splitKar _).inclusion ≫ kleisliToFree.map f.f ≫ (splitKar _).project) ≫
      (splitKar _).inclusion = kleisliToFree.map f.f
    exact transport_forward f

instance : (karoubiToContinuous (ρ := ρ)).EssSurj where
  mem_essImage D := by
    let P := Kleisli.mk (completionMonad (ρ := ρ)) D.obj.A
    let j := approximationScott D.obj D.property
    let q := supremumScott D.obj
    have h : j ≫ q = 𝟙 D.obj := approximation_retract D.obj D.property
    let e : kleisliToFree.obj P ⟶ kleisliToFree.obj P := q ≫ j
    let r := kleisliToFree_fullyFaithful.preimage e
    have hr : kleisliToFree.map r = q ≫ j := kleisliToFree_fullyFaithful.map_preimage e
    have ir : r ≫ r = r := by
      apply kleisliToFree_fullyFaithful.map_injective
      rw [CategoryTheory.Functor.map_comp, hr, Category.assoc, ← Category.assoc j, h,
        Category.id_comp]
    let A : K (ρ := ρ) := ⟨P, r, ir⟩
    let S := splitKar A
    have hqj : q ≫ j = kleisliToFree.map A.p := hr.symm
    have hsj : S.project ≫ S.inclusion = q ≫ j := S.idempotent.trans hqj.symm
    let i : S.obj ≅ D.obj :=
      { hom := S.inclusion ≫ q
        inv := j ≫ S.project
        hom_inv_id := by
          calc
            _ = S.inclusion ≫ (q ≫ j) ≫ S.project := by simp only [Category.assoc]
            _ = S.inclusion ≫ kleisliToFree.map A.p ≫ S.project :=
              congrArg (fun u => S.inclusion ≫ u ≫ S.project) hqj
            _ = _ := split_id S
        inv_hom_id := by
          calc
            _ = j ≫ (S.project ≫ S.inclusion) ≫ q := by simp only [Category.assoc]
            _ = j ≫ (q ≫ j) ≫ q := congrArg (fun u => j ≫ u ≫ q) hsj
            _ = (j ≫ q) ≫ (j ≫ q) := by simp only [Category.assoc]
            _ = _ := by simp only [h, Category.id_comp] }
    exact ⟨A, ⟨ObjectProperty.isoMk _ (X := karoubiToContinuous.obj A) (Y := D) i⟩⟩

/-- Ordinary continuous dcpos are the idempotent completion of the ideal
Kleisli category, with the actual arrows transported between splittings. -/
def continuousCompletionEquiv : K (ρ := ρ) ≌ ContinuousCategory ρ := by
  letI : (karoubiToContinuous (ρ := ρ)).IsEquivalence :=
    ⟨karoubiToContinuous_fullyFaithful.faithful, karoubiToContinuous_fullyFaithful.full,
      inferInstance⟩
  exact karoubiToContinuous.asEquivalence

instance {A B : K (ρ := ρ)} : Preorder (A ⟶ B) where
  le f g := f.f ≤ g.f
  le_refl f := le_rfl (a := f.f)
  le_trans _ _ _ h k := le_trans h k

instance {A B : ContinuousCategory ρ} : Preorder (A ⟶ B) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_rfl (a := f.hom)
  le_trans _ _ _ h k := le_trans h k

private theorem scottCompMono {D E F : Algebra ρ} {f f' : D ⟶ E} {g g' : E ⟶ F}
    (hf : f ≤ f') (hg : g ≤ g') : f ≫ g ≤ f' ≫ g' :=
  OmegaFunctor.comp_mono hf hg

theorem karoubiToContinuous_order {A B : K (ρ := ρ)} (f g : A ⟶ B) :
    karoubiToContinuous.map f ≤ karoubiToContinuous.map g ↔ f ≤ g := by
  constructor
  · intro h
    apply (kleisliToFree_order f.f g.f).mp
    change (splitKar A).inclusion ≫ kleisliToFree.map f.f ≫ (splitKar B).project ≤
      (splitKar A).inclusion ≫ kleisliToFree.map g.f ≫ (splitKar B).project at h
    have hh := scottCompMono (le_rfl (a := (splitKar A).project))
      (scottCompMono h (le_rfl (a := (splitKar B).inclusion)))
    change (splitKar A).project ≫
        ((splitKar A).inclusion ≫ kleisliToFree.map f.f ≫ (splitKar B).project) ≫
        (splitKar B).inclusion ≤
      (splitKar A).project ≫
        ((splitKar A).inclusion ≫ kleisliToFree.map g.f ≫ (splitKar B).project) ≫
        (splitKar B).inclusion at hh
    rwa [transport_forward, transport_forward] at hh
  · intro h
    have hm := (kleisliToFree_order f.f g.f).mpr h
    exact scottCompMono (le_rfl (a := (splitKar A).inclusion))
      (scottCompMono hm (le_rfl (a := (splitKar B).project)))

end EffectiveDomainTheory.Ideal
