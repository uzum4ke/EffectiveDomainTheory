import EffectiveDomainTheory.OrderTheory.Dcpo
import EffectiveDomainTheory.OrderTheory.OmegaObjects

/-! # Products of internal dcpos and the lower-image supremum calculation -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}
variable {P : OmegaCat ρ}

/-- The lower image has the same upper bounds as the indicated family
of values of the enriched functor. -/
theorem push_sup_le (D : Algebra ρ) (f : P ⟶ D.A)
    (I : Γ ⟶ (obj P).carrier) (x : Γ ⟶ D.A.carrier) :
    D.A.relates (I ≫ (extend (f ≫ yoneda D.A)).arrow ≫ D.a.arrow) x ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
        Mem P p (e ≫ I) → D.A.relates (p ≫ f.arrow) (e ≫ x) := by
  rw [← Category.assoc I, algebra_sup_le]
  constructor
  · intro h T e p hp
    apply h e (p ≫ f.arrow)
    rw [← Category.assoc e]
    apply extend_intro hp
    simpa only [OmegaFunctor.arrow_comp, ← Category.assoc p, mem_yoneda] using
      D.A.refl (p ≫ f.arrow)
  · intro h T e p hp
    rw [← Category.assoc e, mem_extend] at hp
    obtain ⟨U, d, hd, q, hq, hpq⟩ := hp
    have hp' : D.A.relates (d ≫ p) (q ≫ f.arrow) := by
      simpa only [OmegaFunctor.arrow_comp, ← Category.assoc q, mem_yoneda] using hpq
    apply D.A.reflect d
    exact D.A.trans hp' (by
      simpa only [Category.assoc] using h (d ≫ e) q (by
        simpa only [Category.assoc] using hq))

theorem scott_iff_le {D E : Algebra ρ} (f : D.A ⟶ E.A) :
    PreservesSup (D := D) (E := E) f ↔ ∀ ⦃T : C⦄ (I : T ⟶ (obj D.A).carrier) (z : T ⟶ E.A.carrier),
      E.A.relates (I ≫ D.a.arrow ≫ f.arrow) z ↔
        ∀ ⦃U : C⦄ (e : U ⟶ T) (p : U ⟶ D.A.carrier),
          Mem D.A p (e ≫ I) → E.A.relates (p ≫ f.arrow) (e ≫ z) := by
  constructor
  · intro h T I z
    have he := congrArg (fun g : obj D.A ⟶ E.A => I ≫ g.arrow) h
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp] at he
    rw [← he]
    exact push_sup_le E f I z
  · intro h
    apply OmegaFunctor.ext
    let l := (completionFunctor.map f).arrow ≫ E.a.arrow
    let r := D.a.arrow ≫ f.arrow
    change l = r
    have hr (z : (obj D.A).carrier ⟶ E.A.carrier) : E.A.relates r z ↔ E.A.relates l z := by
      simpa only [Category.id_comp, Category.assoc] using
        (h (𝟙 (obj D.A).carrier) z).trans (push_sup_le E f (𝟙 _) z).symm
    exact algebra_separated E ((hr r).mp (E.A.refl r)) ((hr l).mpr (E.A.refl l))

private abbrev productSup (D E : Algebra ρ) :
    obj (D.A.product E.A) ⟶ D.A.product E.A :=
  OmegaCat.pair (extend (D.A.first E.A ≫ yoneda D.A) ≫ D.a)
    (extend (D.A.second E.A ≫ yoneda E.A) ≫ E.a)

private theorem productSup_adj (D E : Algebra ρ) :
    OmegaFunctor.IsAdjoint (productSup D E) (yoneda (D.A.product E.A)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I x
  rw [OmegaCat.product_relates, relates_iff]
  have hp : (I ≫ (productSup D E).arrow) ≫ fst D.A.carrier E.A.carrier =
      I ≫ (extend (D.A.first E.A ≫ yoneda D.A)).arrow ≫ D.a.arrow := by
    simp only [productSup, OmegaCat.pair, OmegaFunctor.ofArrow, Category.assoc,
      lift_fst, OmegaFunctor.arrow_comp]
  have hq : (I ≫ (productSup D E).arrow) ≫ snd D.A.carrier E.A.carrier =
      I ≫ (extend (D.A.second E.A ≫ yoneda E.A)).arrow ≫ E.a.arrow := by
    simp only [productSup, OmegaCat.pair, OmegaFunctor.ofArrow, Category.assoc,
      lift_snd, OmegaFunctor.arrow_comp]
  rw [hp, hq, push_sup_le, push_sup_le]
  constructor
  · rintro ⟨hl, hr⟩ U e p hp
    rw [← Category.assoc e, mem_yoneda, OmegaCat.product_relates]
    exact ⟨by simpa only [OmegaCat.first, OmegaFunctor.ofArrow, Category.assoc] using hl e p hp,
      by simpa only [OmegaCat.second, OmegaFunctor.ofArrow, Category.assoc] using hr e p hp⟩
  · intro h
    have hh {U : C} (e : U ⟶ T) (p : U ⟶ (D.A.product E.A).carrier) (hp : Mem _ p (e ≫ I)) :
        (D.A.product E.A).relates p (e ≫ x) :=
      (mem_yoneda (D.A.product E.A) p (e ≫ x)).mp (by
        simpa only [Category.assoc] using h e p hp)
    exact ⟨fun _ e p hp => by
      simpa only [OmegaCat.first, OmegaFunctor.ofArrow, Category.assoc] using
        ((OmegaCat.product_relates ..).mp (hh e p hp)).1,
      fun _ e p hp => by
        simpa only [OmegaCat.second, OmegaFunctor.ofArrow, Category.assoc] using
          ((OmegaCat.product_relates ..).mp (hh e p hp)).2⟩

def productDcpo (D E : Algebra ρ) : Algebra ρ :=
  algebraOfSup (productSup D E)
    (OmegaCat.product_separated (algebra_separated D) (algebra_separated E)) (productSup_adj D E)

def productFirst (D E : Algebra ρ) : productDcpo D E ⟶ D where
  f := D.A.first E.A
  h := by
    apply OmegaFunctor.ext
    simp only [productDcpo, productSup, algebraOfSup, OmegaCat.pair, OmegaCat.first,
      OmegaFunctor.arrow_comp, OmegaFunctor.ofArrow, lift_fst]

def productSecond (D E : Algebra ρ) : productDcpo D E ⟶ E where
  f := D.A.second E.A
  h := by
    apply OmegaFunctor.ext
    simp only [productDcpo, productSup, algebraOfSup, OmegaCat.pair, OmegaCat.second,
      OmegaFunctor.arrow_comp, OmegaFunctor.ofArrow, lift_snd]

@[reassoc] theorem product_sup_fst (D E : Algebra ρ) :
    (productDcpo D E).a.arrow ≫ fst D.A.carrier E.A.carrier =
      (completionFunctor.map (D.A.first E.A)).arrow ≫ D.a.arrow := by
  simpa only [productFirst, OmegaCat.first, OmegaFunctor.ofArrow, OmegaFunctor.arrow_comp] using
    (congrArg (fun g : obj (productDcpo D E).A ⟶ D.A => g.arrow) (productFirst D E).h).symm

@[reassoc] theorem product_sup_snd (D E : Algebra ρ) :
    (productDcpo D E).a.arrow ≫ snd D.A.carrier E.A.carrier =
      (completionFunctor.map (D.A.second E.A)).arrow ≫ E.a.arrow := by
  simpa only [productSecond, OmegaCat.second, OmegaFunctor.ofArrow, OmegaFunctor.arrow_comp] using
    (congrArg (fun g : obj (productDcpo D E).A ⟶ E.A => g.arrow) (productSecond D E).h).symm

def productLift {B D E : Algebra ρ} (f : B ⟶ D) (g : B ⟶ E) : B ⟶ productDcpo D E where
  f := OmegaCat.pair f.f g.f
  h := by
    apply (scott_iff_le (D := B) (E := productDcpo D E) _).mpr
    intro T I z
    change (D.A.product E.A).relates _ z ↔ ∀ ⦃U : C⦄ (e : U ⟶ T) (p : U ⟶ B.A.carrier),
      Mem B.A p (e ≫ I) → (D.A.product E.A).relates _ (e ≫ z)
    simp only [OmegaCat.product_relates, OmegaCat.pair, OmegaFunctor.ofArrow, comp_lift,
      lift_fst, lift_snd]
    rw [(scott_iff_le (D := B) (E := D) f.f).mp f.h,
      (scott_iff_le (D := B) (E := E) g.f).mp g.h]
    simp only [Category.assoc]
    exact ⟨fun ⟨h, k⟩ _ e p hp => ⟨h e p hp, k e p hp⟩,
      fun h => ⟨fun _ e p hp => (h e p hp).1, fun _ e p hp => (h e p hp).2⟩⟩

@[simp] theorem productLift_first {B D E : Algebra ρ} (f : B ⟶ D) (g : B ⟶ E) :
    productLift f g ≫ productFirst D E = f := by
  apply CategoryTheory.Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  exact lift_fst _ _

@[simp] theorem productLift_second {B D E : Algebra ρ} (f : B ⟶ D) (g : B ⟶ E) :
    productLift f g ≫ productSecond D E = g := by
  apply CategoryTheory.Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  exact lift_snd _ _

theorem product_hom_ext {B D E : Algebra ρ} {f g : B ⟶ productDcpo D E}
    (h₁ : f ≫ productFirst D E = g ≫ productFirst D E)
    (h₂ : f ≫ productSecond D E = g ≫ productSecond D E) : f = g := by
  apply CategoryTheory.Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  apply hom_ext
  · exact congrArg (fun h : B ⟶ D => h.f.arrow) h₁
  · exact congrArg (fun h : B ⟶ E => h.f.arrow) h₂

/-- Directedness makes the diagonal cofinal among the two projected families. -/
theorem projected_pair (D E : Algebra ρ)
    (I : Γ ⟶ (obj (D.A.product E.A)).carrier) (x : Γ ⟶ D.A.carrier) (y : Γ ⟶ E.A.carrier)
    (hx : Mem D.A x (I ≫ (completionFunctor.map (D.A.first E.A)).arrow))
    (hy : Mem E.A y (I ≫ (completionFunctor.map (D.A.second E.A)).arrow)) :
    Locally Γ (fun T e => ∃ p : T ⟶ (D.A.product E.A).carrier,
      Mem (D.A.product E.A) p (e ≫ I) ∧
        D.A.relates (e ≫ x) (p ≫ fst D.A.carrier E.A.carrier) ∧
        E.A.relates (e ≫ y) (p ≫ snd D.A.carrier E.A.carrier)) := by
  refine ((mem_lowerImage ..).mp hx).bind fun T e ⟨p, hp, hxp⟩ => ?_
  have hy' : Mem E.A (e ≫ y) ((e ≫ I) ≫ (completionFunctor.map (D.A.second E.A)).arrow) := by
    simpa only [Category.assoc] using mem_reindex E.A hy e
  refine ((mem_lowerImage ..).mp hy').bind fun U d ⟨q, hq, hyq⟩ => ?_
  refine (directed (D.A.product E.A) (mem_reindex _ hp d) hq).map
    fun V c ⟨r, hr, hpr, hqr⟩ => ?_
  have hp' := ((OmegaCat.product_relates ..).mp hpr).1
  have hq' := ((OmegaCat.product_relates ..).mp hqr).2
  exact ⟨r, by simpa only [Category.assoc] using hr,
    D.A.trans (by
      simpa only [Category.assoc, OmegaCat.first, OmegaFunctor.ofArrow] using
        D.A.reindex (c ≫ d) hxp) hp',
    E.A.trans (by
      simpa only [Category.assoc, OmegaCat.second, OmegaFunctor.ofArrow] using
        E.A.reindex c hyq) hq'⟩

private abbrev productParameters (P Q : OmegaCat ρ) := (obj P).carrier ⊗ (obj Q).carrier

private def productWeight (P Q : OmegaCat ρ) :
    Subobject ((P.product Q).carrier ⊗ productParameters P Q) :=
  let x := fst (P.product Q).carrier (productParameters P Q)
  let j := snd (P.product Q).carrier (productParameters P Q)
  pull (lift (x ≫ fst P.carrier Q.carrier) (j ≫ fst (obj P).carrier (obj Q).carrier)) (family P) ⊓
    pull (lift (x ≫ snd P.carrier Q.carrier) (j ≫ snd (obj P).carrier (obj Q).carrier)) (family Q)

private theorem productWeight_holds (P Q : OmegaCat ρ)
    (p : Γ ⟶ (P.product Q).carrier) (j : Γ ⟶ productParameters P Q) :
    Family.Holds (productWeight P Q) p j ↔
      Mem P (p ≫ fst _ _) (j ≫ fst _ _) ∧ Mem Q (p ≫ snd _ _) (j ≫ snd _ _) := by
  simp only [Family.Holds, productWeight, holds_inf, holds_pull, comp_lift, lift_fst_assoc,
    lift_snd_assoc]

private theorem productWeight_ideal (P Q : OmegaCat ρ) :
    IsIdeal (P.product Q) (productWeight P Q) where
  lower := by
    intro T j a b hab hb
    have h := (OmegaCat.product_relates ..).mp hab
    have h' := (productWeight_holds ..).mp hb
    exact (productWeight_holds ..).mpr ⟨lower P h.1 h'.1, lower Q h.2 h'.2⟩
  inhabited := by
    intro T j
    refine (inhabited P (j ≫ fst _ _)).bind fun U e ⟨a, ha⟩ => ?_
    refine (inhabited Q (e ≫ j ≫ snd _ _)).map fun V d ⟨b, hb⟩ => ?_
    exact ⟨lift (d ≫ a) b, (productWeight_holds ..).mpr ⟨by
      simpa only [lift_fst, Category.assoc] using mem_reindex P ha d,
      by simpa only [lift_snd, Category.assoc] using hb⟩⟩
  directed := by
    intro T j a b ha hb
    have h₁ := (productWeight_holds ..).mp ha
    have h₂ := (productWeight_holds ..).mp hb
    refine (directed P h₁.1 h₂.1).bind fun U e ⟨p, hp, hap, hbp⟩ => ?_
    refine (directed Q (mem_reindex Q h₁.2 e) (mem_reindex Q h₂.2 e)).map
      fun V d ⟨q, hq, haq, hbq⟩ => ?_
    refine ⟨lift (d ≫ p) q, (productWeight_holds ..).mpr ⟨?_, ?_⟩,
      (OmegaCat.product_relates ..).mpr ⟨?_, ?_⟩, (OmegaCat.product_relates ..).mpr ⟨?_, ?_⟩⟩
    · simpa only [Category.assoc, lift_fst] using mem_reindex P hp d
    · simpa only [Category.assoc, lift_snd] using hq
    · simpa only [Category.assoc, lift_fst] using P.reindex d hap
    · simpa only [Category.assoc, lift_snd] using haq
    · simpa only [Category.assoc, lift_fst] using P.reindex d hbp
    · simpa only [Category.assoc, lift_snd] using hbq

def productIdeal (P Q : OmegaCat ρ) : productParameters P Q ⟶ (obj (P.product Q)).carrier :=
  encode _ (productWeight P Q) (productWeight_ideal P Q)

theorem mem_productIdeal (P Q : OmegaCat ρ) (p : Γ ⟶ (P.product Q).carrier)
    (I : Γ ⟶ (obj P).carrier) (J : Γ ⟶ (obj Q).carrier) :
    Mem (P.product Q) p (lift I J ≫ productIdeal P Q) ↔
      Mem P (p ≫ fst _ _) I ∧ Mem Q (p ≫ snd _ _) J := by
  rw [productIdeal, mem_encode, productWeight_holds, lift_fst, lift_snd]

private theorem productIdeal_image_fst (P Q : OmegaCat ρ)
    (I : Γ ⟶ (obj P).carrier) (J : Γ ⟶ (obj Q).carrier) :
    (lift I J ≫ productIdeal P Q) ≫ (completionFunctor.map (P.first Q)).arrow = I := by
  apply Ideal.ext
  intro T e a
  rw [← Category.assoc e, mem_lowerImage]
  have hm {U : C} (d : U ⟶ T) (p : U ⟶ (P.product Q).carrier) :
      Mem (P.product Q) p (d ≫ e ≫ lift I J ≫ productIdeal P Q) ↔
        Mem P (p ≫ fst _ _) (d ≫ e ≫ I) ∧ Mem Q (p ≫ snd _ _) (d ≫ e ≫ J) := by
    have he := congrArg (fun f => f ≫ productIdeal P Q) (comp_lift (d ≫ e) I J)
    simp only [Category.assoc] at he
    rw [he, mem_productIdeal]
  constructor
  · rintro ⟨U, d, hd, p, hp, hap⟩
    exact mem_reflect P d (lower P hap ((hm d p).mp hp).1)
  · intro ha
    refine (inhabited Q (e ≫ J)).map fun U d ⟨b, hb⟩ => ?_
    refine ⟨lift (d ≫ a) b, (hm d _).mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [lift_fst, Category.assoc] using mem_reindex P ha d
    · simpa only [lift_snd, Category.assoc] using hb
    · simpa only [OmegaCat.first, OmegaFunctor.ofArrow, lift_fst] using P.refl (d ≫ a)

private theorem productIdeal_image_snd (P Q : OmegaCat ρ)
    (I : Γ ⟶ (obj P).carrier) (J : Γ ⟶ (obj Q).carrier) :
    (lift I J ≫ productIdeal P Q) ≫ (completionFunctor.map (P.second Q)).arrow = J := by
  apply Ideal.ext
  intro T e b
  rw [← Category.assoc e, mem_lowerImage]
  have hm {U : C} (d : U ⟶ T) (p : U ⟶ (P.product Q).carrier) :
      Mem (P.product Q) p (d ≫ e ≫ lift I J ≫ productIdeal P Q) ↔
        Mem P (p ≫ fst _ _) (d ≫ e ≫ I) ∧ Mem Q (p ≫ snd _ _) (d ≫ e ≫ J) := by
    have he := congrArg (fun f => f ≫ productIdeal P Q) (comp_lift (d ≫ e) I J)
    simp only [Category.assoc] at he
    rw [he, mem_productIdeal]
  constructor
  · rintro ⟨U, d, hd, p, hp, hbp⟩
    exact mem_reflect Q d (lower Q hbp ((hm d p).mp hp).2)
  · intro hb
    refine (inhabited P (e ≫ I)).map fun U d ⟨a, ha⟩ => ?_
    refine ⟨lift a (d ≫ b), (hm d _).mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [lift_fst, Category.assoc] using ha
    · simpa only [lift_snd, Category.assoc] using mem_reindex Q hb d
    · simpa only [OmegaCat.second, OmegaFunctor.ofArrow, lift_snd] using Q.refl (d ≫ b)

theorem productIdeal_sup (D E : Algebra ρ) (I : Γ ⟶ (obj D.A).carrier) (J : Γ ⟶ (obj E.A).carrier) :
    (lift I J ≫ productIdeal D.A E.A) ≫ (productDcpo D E).a.arrow =
      lift (I ≫ D.a.arrow) (J ≫ E.a.arrow) := by
  apply hom_ext
  · rw [Category.assoc, product_sup_fst, lift_fst, ← Category.assoc, productIdeal_image_fst]
  · rw [Category.assoc, product_sup_snd, lift_snd, ← Category.assoc, productIdeal_image_snd]

end EffectiveDomainTheory.Ideal
