import EffectiveDomainTheory.PartialFunctions.PointsObservations

/-!
# Families of effective maps into a product (Proposition 14.5, §34)

Families `F : Γ → C(B, X)` and `G : Γ → C(B, Y)` of effective maps pair to a family
`⟨F, G⟩ : Γ → C(B, X × Y)` (`ObservedDcpo.pairFamily`, `ObservedDcpo.valueAt_pairFamily`), and
this is the internal universal property of the product (Proposition 14.5):
`C(B, X × Y) ≅ C(B, X) × C(B, Y)` as Ω-categories (`ObservedDcpo.homProductIso`). Pairing,
composition and recursion over `N` are the operations that make the iterates of §34 effective
uniformly in the iteration number.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ Δ S T : C}

namespace Scott

open Ideal

variable (B X Y : Algebra ρ)

/-- Pairing `[B, X] × [B, Y] → [B, X × Y]` of Scott maps. -/
def pairing : productDcpo (functionDcpo B X) (functionDcpo B Y) ⟶
    functionDcpo B (productDcpo X Y) :=
  curry (productLift
    (productLift (productFirst _ B ≫ productFirst _ _) (productSecond _ B) ≫ eval B X)
    (productLift (productFirst _ B ≫ productSecond _ _) (productSecond _ B) ≫ eval B Y))

variable {B X Y}

theorem value_pairing (f : Γ ⟶ (functionObject B X).carrier)
    (g : Γ ⟶ (functionObject B Y).carrier) (b : Γ ⟶ B.A.carrier) :
    valueAt B (productDcpo X Y) (lift f g ≫ (pairing B X Y).f.arrow) b =
      lift (valueAt B X f b) (valueAt B Y g b) := by
  refine (value_curry (B := productDcpo (functionDcpo B X) (functionDcpo B Y)) _
    (lift f g) b).trans ?_
  change lift (lift f g) b ≫ lift
    (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ valueAt B X (fst _ _) (snd _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ valueAt B Y (fst _ _) (snd _ _)) = _
  rw [comp_lift, comp_lift_assoc, comp_lift_assoc, comp_valueAt, comp_valueAt]
  simp only [lift_fst, lift_snd, lift_fst_assoc]

end Scott

namespace ObservedDcpo

variable {B X Y : ObservedDcpo ρ σ}

/-- `(x, y) ∈ U × V` componentwise. -/
theorem mem_rectangle (a : S ⟶ (X.obs : C) ⊗ (Y.obs : C))
    (z : S ⟶ X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier) :
    Upper.Mem (prodDcpo X Y).A z (a ≫ rectangle X Y) ↔
      Upper.Mem X.dcpo.A (z ≫ fst _ _) (a ≫ fst _ _ ≫ X.obs.arrow) ∧
        Upper.Mem Y.dcpo.A (z ≫ snd _ _) (a ≫ snd _ _ ≫ Y.obs.arrow) := by
  have h : a ≫ rectangle X Y = lift
      ((a ≫ fst _ _ ≫ X.obs.arrow) ≫ Upper.comap (Ideal.productFirst X.dcpo Y.dcpo).f)
      ((a ≫ snd _ _ ≫ Y.obs.arrow) ≫ Upper.comap (Ideal.productSecond X.dcpo Y.dcpo).f) ≫
        Upper.meet (prodDcpo X Y).A := by
    simp only [rectangle, comp_lift_assoc, Category.assoc]
  rw [h]
  exact (Upper.mem_meet ..).trans (and_congr (Upper.mem_comap ..) (Upper.mem_comap ..))

private theorem comapCode_pairing (F : Γ ⟶ (homObject B X).carrier)
    (G : Γ ⟶ (homObject B Y).carrier) (e : T ⟶ Γ)
    (V : T ⟶ (Upper.obj (prodDcpo X Y).A).carrier) (d : S ⟶ T) (b : S ⟶ B.dcpo.A.carrier) :
    Upper.Mem B.dcpo.A b (d ≫ lift V (e ≫ (lift (scottFamily F) (scottFamily G) ≫
        (Scott.pairing _ _ _).f.arrow) ≫ (Scott.locus B.dcpo (prodDcpo X Y)).arrow) ≫
          Upper.comapCode _ _) ↔
      Upper.Mem (prodDcpo X Y).A
        (lift (valueAt B X (d ≫ e ≫ F) b) (valueAt B Y (d ≫ e ≫ G) b)) (d ≫ V) := by
  rw [Upper.comp_comapCode, Upper.mem_comapCode]
  have hv := Scott.value_pairing (d ≫ e ≫ scottFamily F) (d ≫ e ≫ scottFamily G) b
  rw [← comp_lift, ← comp_lift] at hv
  rw [valueAt_eq, valueAt_eq]
  simp only [Scott.valueAt, Scott.functionCode, scottFamily, Category.assoc] at hv ⊢
  rw [hv]

/-- **The pairing** `γ ↦ ⟨F(γ), G(γ)⟩` of families of effective maps. -/
def pairFamily (F : Γ ⟶ (homObject B X).carrier) (G : Γ ⟶ (homObject B Y).carrier) :
    Γ ⟶ (homObject B (prod X Y)).carrier :=
  (homLocus B (prod X Y)).factorThru
    (lift (scottFamily F) (scottFamily G) ≫ (Scott.pairing _ _ _).f.arrow)
    (homLocus_of_generators _ fun T e V hV => by
      obtain ⟨S, d, hd, a, ha, -⟩ := (holds_exists ..).mp hV
      refine holds_of_cover d ?_
      have key : d ≫ lift V (e ≫ (lift (scottFamily F) (scottFamily G) ≫
          (Scott.pairing _ _ _).f.arrow) ≫ (Scott.locus B.dcpo (prodDcpo X Y)).arrow) ≫
            Upper.comapCode _ _ =
          lift (comapAt (d ≫ e ≫ F) (a ≫ fst _ _ ≫ X.obs.arrow))
            (comapAt (d ≫ e ≫ G) (a ≫ snd _ _ ≫ Y.obs.arrow)) ≫ Upper.meet B.dcpo.A := by
        refine Upper.ext _ fun W c b => ?_
        have h₁ : (c ≫ d) ≫ V = (c ≫ a) ≫ rectangle X Y := by
          rw [Category.assoc, ← ha, Category.assoc]
        rw [← Category.assoc c d, comapCode_pairing, h₁]
        refine (mem_rectangle _ _).trans ?_
        rw [lift_fst, lift_snd, ← Category.assoc c (lift _ _), comp_lift, Upper.mem_meet,
          comp_comapAt, comp_comapAt, mem_comapAt, mem_comapAt]
        simp only [Category.assoc]
      rw [key]
      exact obs_meet B
        (comapAt_mem _ (by simpa only [Category.assoc] using
          Subobject.factors_comp_arrow (P := X.obs) (a ≫ fst _ _)))
        (comapAt_mem _ (by simpa only [Category.assoc] using
          Subobject.factors_comp_arrow (P := Y.obs) (a ≫ snd _ _))))

theorem scottFamily_pairFamily (F : Γ ⟶ (homObject B X).carrier)
    (G : Γ ⟶ (homObject B Y).carrier) :
    scottFamily (pairFamily F G) =
      lift (scottFamily F) (scottFamily G) ≫ (Scott.pairing _ _ _).f.arrow :=
  Subobject.factorThru_arrow _ _ _

/-- `⟨F, G⟩(b) = (F(b), G(b))`. -/
theorem valueAt_pairFamily (F : Γ ⟶ (homObject B X).carrier) (G : Γ ⟶ (homObject B Y).carrier)
    (b : Γ ⟶ B.dcpo.A.carrier) :
    valueAt B (prod X Y) (pairFamily F G) b = lift (valueAt B X F b) (valueAt B Y G b) := by
  rw [valueAt_eq, scottFamily_pairFamily, valueAt_eq, valueAt_eq]
  exact Scott.value_pairing _ _ b

theorem comp_pairFamily (d : Δ ⟶ Γ) (F : Γ ⟶ (homObject B X).carrier)
    (G : Γ ⟶ (homObject B Y).carrier) : d ≫ pairFamily F G = pairFamily (d ≫ F) (d ≫ G) := by
  apply (cancel_mono (homLocus B (prod X Y)).arrow).mp
  rw [Category.assoc]
  change d ≫ scottFamily (pairFamily F G) = scottFamily (pairFamily (d ≫ F) (d ≫ G))
  rw [scottFamily_pairFamily, scottFamily_pairFamily, ← Category.assoc, comp_lift]
  simp only [scottFamily, Category.assoc]

/-- A family into the product is the pairing of its components. -/
theorem pairFamily_eta (H : Γ ⟶ (homObject B (prod X Y)).carrier) :
    pairFamily (H ≫ (homPost B (prodFst X Y)).arrow) (H ≫ (homPost B (prodSnd X Y)).arrow) =
      H :=
  homObject_ext fun _ e b => by
    rw [comp_pairFamily, valueAt_pairFamily, ← Category.assoc, ← Category.assoc,
      valueAt_homPost, valueAt_homPost]
    exact lift_comp_fst_snd _

variable (B X Y) in
/-- **Proposition 14.5, internally: `C(B, X × Y) ≅ C(B, X) × C(B, Y)`.** The universal property
of the product effective dcpo holds for hom-objects. -/
def homProductIso :
    homObject B (prod X Y) ≅ (homObject B X).product (homObject B Y) where
  hom := OmegaCat.pair (homPost B (prodFst X Y)) (homPost B (prodSnd X Y))
  inv := OmegaFunctor.ofArrow (pairFamily (fst _ _) (snd _ _)) fun T p q h => by
    have h' := (OmegaCat.product_relates ..).mp h
    rw [comp_pairFamily, comp_pairFamily, homObject_relates]
    intro S e b
    rw [comp_pairFamily, comp_pairFamily, valueAt_pairFamily, valueAt_pairFamily]
    exact (OmegaCat.product_relates ..).mpr ⟨by
      simpa only [lift_fst] using (homObject_relates ..).mp h'.1 e b, by
      simpa only [lift_snd] using (homObject_relates ..).mp h'.2 e b⟩
  hom_inv_id := OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
    change lift _ _ ≫ pairFamily _ _ = _
    rw [comp_pairFamily, lift_fst, lift_snd]
    have h := pairFamily_eta (𝟙 (homObject B (prod X Y)).carrier)
    rwa [Category.id_comp, Category.id_comp] at h)
  inv_hom_id := OmegaFunctor.ext (by
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
    change pairFamily _ _ ≫ lift _ _ = 𝟙 (_ ⊗ _)
    rw [comp_lift]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.id_comp]
      refine homObject_ext fun _ e b => ?_
      rw [← Category.assoc, valueAt_homPost, comp_pairFamily, valueAt_pairFamily]
      exact lift_fst _ _
    · rw [lift_snd, Category.id_comp]
      refine homObject_ext fun _ e b => ?_
      rw [← Category.assoc, valueAt_homPost, comp_pairFamily, valueAt_pairFamily]
      exact lift_snd _ _)

end ObservedDcpo

end EffectiveDomainTheory
