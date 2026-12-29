import EffectiveDomainTheory.OrderTheory.Interpolation
import EffectiveDomainTheory.OrderTheory.OmegaObjects
import EffectiveDomainTheory.OrderTheory.Separation

/-! # Reconstruction from compact elements (§9) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

/-- In the free completion, the subobject of compacts is the image of Yoneda. -/
theorem freeCompactLocus (P : OmegaCat ρ) :
    compactLocus (completionMonad.free.obj P) = P.separatedImage := by
  apply eq_of_holds
  intro T K
  constructor
  · intro h
    obtain ⟨V, e, he, p, hp⟩ := compact_locally_principal P K h
    apply holds_of_cover e
    rw [hp]
    have hh : p ≫ P.separationArrow ≫ P.separatedImage.arrow = p ≫ (yoneda P).arrow :=
      congrArg (p ≫ ·) (imageSubobject_arrow_comp (yoneda P).arrow)
    rw [← hh, ← Category.assoc]
    exact Subobject.factors_comp_arrow _
  · intro h
    let k := P.separatedImage.factorThru K h
    let rep := InternalLogic.localRepresentative P.separationArrow k
    let := rep.isRegularEpi
    apply holds_of_cover rep.cover
    have hh : rep.cover ≫ K = rep.representative ≫ (yoneda P).arrow := by
      have hh := congrArg (· ≫ P.separatedImage.arrow) rep.comm
      simpa only [Category.assoc, OmegaCat.separationArrow, imageSubobject_arrow_comp,
        Subobject.factorThru_arrow, k] using hh.symm
    rw [hh]
    exact principal_compact P rep.representative

abbrev compacts (D : Algebra ρ) : OmegaCat ρ := D.A.induced (compactLocus D).arrow

abbrev compactInclusion (D : Algebra ρ) : compacts D ⟶ D.A :=
  OmegaCat.inductionMap D.A (compactLocus D).arrow

abbrev compactJoin (D : Algebra ρ) : obj (compacts D) ⟶ D.A :=
  extend (compactInclusion D ≫ yoneda D.A) ≫ D.a

theorem mem_iff_compact_below (D : Algebra ρ)
    (I : Γ ⟶ (obj (compacts D)).carrier) (k : Γ ⟶ (compacts D).carrier) :
    Mem (compacts D) k I ↔
      D.A.relates (k ≫ (compactInclusion D).arrow) (I ≫ (compactJoin D).arrow) := by
  let f := compactInclusion D
  let J := I ≫ (extend (f ≫ yoneda D.A)).arrow
  let x := k ≫ f.arrow
  have hJ : I ≫ (compactJoin D).arrow = J ≫ D.a.arrow := by
    simp only [compactJoin, f, J, OmegaFunctor.arrow_comp, Category.assoc]
  rw [hJ]
  constructor
  · intro h
    have hx : Mem D.A x J := extend_intro h (by
      simpa only [OmegaFunctor.arrow_comp, ← Category.assoc k, mem_yoneda] using D.A.refl x)
    exact ((algebra_sup_le D J (J ≫ D.a.arrow)).mp (D.A.refl _)) (𝟙 Γ) x
      (by simpa only [Category.id_comp] using hx) |> fun h' =>
        by simpa only [Category.id_comp, x] using h'
  · intro h
    have compact : (compactLocus D).Factors x := Subobject.factors_comp_arrow k
    have hx := ((wayBelow_iff D x x).mp ((compact_iff D x).mp compact)) (𝟙 Γ) J
    simp only [Category.id_comp] at hx
    obtain ⟨T, e, he, p, hp, hkp⟩ := (mem_extend (f ≫ yoneda D.A) I x).mp (hx h)
    have he' : D.A.relates ((e ≫ k) ≫ f.arrow) (p ≫ f.arrow) := by
      rw [OmegaFunctor.arrow_comp, ← Category.assoc p, mem_yoneda] at hkp
      simpa only [x, Category.assoc] using hkp
    exact mem_reflect (compacts D) e (lower (compacts D) ((OmegaCat.induced_relates ..).mpr he') hp)

abbrev compactBelow (D : Algebra ρ) : Subobject ((compacts D).carrier ⊗ D.A.carrier) :=
  pull ((compactInclusion D).arrow ▷ D.A.carrier) D.A.matrix

@[simp] theorem holds_compactBelow (D : Algebra ρ)
    (k : Γ ⟶ (compacts D).carrier) (x : Γ ⟶ D.A.carrier) :
    Family.Holds (compactBelow D) k x ↔ D.A.relates (k ≫ (compactInclusion D).arrow) x := by
  simp only [Family.Holds, compactBelow, holds_pull, lift_whiskerRight]

def compactBasis (D : Algebra ρ) (h : IsIdeal (compacts D) (compactBelow D)) :
    D.A ⟶ obj (compacts D) :=
  OmegaFunctor.ofArrow (encode (compacts D) (compactBelow D) h) (by
    intro T x y hxy
    apply (relates_iff ..).mpr
    intro U e k hk
    simp only [← Category.assoc e, mem_encode, holds_compactBelow] at hk ⊢
    exact D.A.trans hk (D.A.reindex e hxy))

structure IsAlgebraic (D : Algebra ρ) : Prop where
  ideal : IsIdeal (compacts D) (compactBelow D)
  reconstruct : compactBasis D ideal ≫ compactJoin D = 𝟙 D.A

def compactCompletionIso (D : Algebra ρ) (h : IsAlgebraic D) : obj (compacts D) ≅ D.A where
  hom := compactJoin D
  inv := compactBasis D h.ideal
  inv_hom_id := h.reconstruct
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply ext (compacts D)
    intro T I k
    have hh := (mem_encode (compacts D) (compactBelow D) h.ideal k
      (I ≫ (compactJoin D).arrow)).trans
      ((holds_compactBelow ..).trans (mem_iff_compact_below ..).symm)
    change Mem (compacts D) k (I ≫ (compactJoin D ≫ compactBasis D h.ideal).arrow) ↔
      Mem (compacts D) k (I ≫ OmegaFunctor.arrow (𝟙 (obj (compacts D))))
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, OmegaFunctor.ofArrow,
      compactBasis, Category.comp_id, Category.assoc] using hh

theorem isAlgebraic_iff_isIso (D : Algebra ρ) :
    IsAlgebraic D ↔ IsIso (compactJoin D) := by
  constructor
  · intro h
    exact (compactCompletionIso D h).isIso_hom
  · intro h
    let := h
    let i := asIso (compactJoin D)
    have eqArrow : i.inv.arrow ≫ (compactJoin D).arrow = 𝟙 D.A.carrier :=
      congrArg OmegaFunctor.arrow i.inv_hom_id
    have hh : Family.changeParam (family (compacts D)) i.inv.arrow = compactBelow D := by
      apply Matrix.eq_of_pairs
      intro T k x
      change Family.Holds (Family.changeParam (family (compacts D)) i.inv.arrow) k x ↔
        Family.Holds (compactBelow D) k x
      rw [Family.holds_changeParam, holds_compactBelow]
      change Mem (compacts D) k (x ≫ i.inv.arrow) ↔ _
      rw [mem_iff_compact_below, Category.assoc, eqArrow, Category.comp_id]
    have hi : IsIdeal (compacts D) (compactBelow D) := hh ▸ isIdeal (compacts D) i.inv.arrow
    have he : compactBasis D hi = i.inv := by
      apply OmegaFunctor.ext
      apply ext (compacts D)
      intro T x k
      change Mem (compacts D) k (x ≫ encode _ (compactBelow D) hi) ↔
        Family.Holds (family (compacts D)) k (x ≫ i.inv.arrow)
      rw [mem_encode, ← Family.holds_changeParam, hh]
    exact ⟨hi, he.symm ▸ i.inv_hom_id⟩

end EffectiveDomainTheory.Ideal
