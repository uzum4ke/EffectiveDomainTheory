import EffectiveDomainTheory.Rosolini
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Positive existential quantification

Relative overtness means preservation of positive predicates under existential
quantification in every base change. It is not a rule for choosing witnesses.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {R S T U V W X Y Z : C}

abbrev PositivePredicate (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X : C) :=
  {P : Subobject X // Admissible ρ σ P}

def PreservesPositive (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (f : X ⟶ Y) : Prop :=
  ∀ P : Subobject X, Admissible ρ σ P → Admissible ρ σ ((Subobject.«exists» f).obj P)

def RelativelyOvert (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)
    (f : X ⟶ Y) : Prop :=
  ∀ ⦃U V : C⦄ ⦃a : U ⟶ X⦄ ⦃b : U ⟶ V⦄ ⦃g : V ⟶ Y⦄,
    IsPullback a b f g → PreservesPositive ρ σ b

def positiveExists (f : X ⟶ Y) (h : PreservesPositive ρ σ f)
    (P : PositivePredicate ρ σ X) : PositivePredicate ρ σ Y :=
  ⟨(Subobject.«exists» f).obj P.val, h P.val P.property⟩

def positivePullback (f : X ⟶ Y) (P : PositivePredicate ρ σ Y) :
    PositivePredicate ρ σ X :=
  ⟨(Subobject.pullback f).obj P.val, admissible_pullback ρ σ f P.property⟩

def positiveInf (D : IsDominance ρ σ) (P Q : PositivePredicate ρ σ X) :
    PositivePredicate ρ σ X :=
  ⟨P.val ⊓ Q.val, admissible_inf D P.property Q.property⟩

/-- Beck–Chevalley for the restricted existential, in any slice. -/
theorem positiveExists_substitute {a : U ⟶ X} {b : U ⟶ V} {f : X ⟶ Y} {g : V ⟶ Y}
    (sq : IsPullback a b f g) (hf : PreservesPositive ρ σ f) (hb : PreservesPositive ρ σ b)
    (P : PositivePredicate ρ σ X) :
    positivePullback g (positiveExists f hf P) =
      positiveExists b hb (positivePullback a P) :=
  Subtype.ext (EffectiveTopos.subobject_exists_beckChevalley sq P.val)

theorem positiveExists_frobenius (D : IsDominance ρ σ) (f : X ⟶ Y)
    (hf : PreservesPositive ρ σ f) (P : PositivePredicate ρ σ X)
    (Q : PositivePredicate ρ σ Y) :
    positiveExists f hf (positiveInf D P (positivePullback f Q)) =
      positiveInf D (positiveExists f hf P) Q :=
  Subtype.ext (Regular.exists_inf_pullback_eq_exists_inf f P.val Q.val)

theorem PreservesPositive.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : PreservesPositive ρ σ f) (hg : PreservesPositive ρ σ g) :
    PreservesPositive ρ σ (f ≫ g) := by
  intro P hP
  rw [Subobject.exists_comp]
  exact hg _ (hf P hP)

/-- Fubini for dependent quantification, hence also for product projections. -/
theorem positiveExists_fubini (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : PreservesPositive ρ σ f) (hg : PreservesPositive ρ σ g)
    (P : PositivePredicate ρ σ X) :
    positiveExists (f ≫ g) (hf.comp hg) P =
      positiveExists g hg (positiveExists f hf P) :=
  Subtype.ext (Subobject.exists_comp f g P.val)

theorem preservesPositive_iso (f : X ⟶ Y) [IsIso f] : PreservesPositive ρ σ f := by
  intro P hp
  let Q := (Subobject.pullback (inv f)).obj P
  have hQ : (Subobject.pullback f).obj Q = P := by
    dsimp only [Q]
    rw [← Subobject.pullback_comp, IsIso.hom_inv_id, Subobject.pullback_id]
  rw [← hQ, exists_pullback_cover]
  exact admissible_pullback ρ σ (inv f) hp

theorem preservesPositive_mono (D : IsDominance ρ σ) (f : X ⟶ Y) [Mono f]
    (hf : Admissible ρ σ (Subobject.mk f)) : PreservesPositive ρ σ f := by
  intro P hP
  rw [Subobject.exists_eq_mk_of_mono]
  exact D.comp _ _ (by simpa only [Subobject.mk_arrow] using hP) hf

theorem relativelyOvert_mono (D : IsDominance ρ σ) (f : X ⟶ Y) [Mono f]
    (hf : Admissible ρ σ (Subobject.mk f)) : RelativelyOvert ρ σ f := by
  intro U V a b g sq
  let : Mono b := sq.mono_snd_of_mono
  apply preservesPositive_mono D b
  rw [← Subobject.pullback_obj_mk sq]
  exact admissible_pullback ρ σ g hf

theorem RelativelyOvert.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : RelativelyOvert ρ σ f) (hg : RelativelyOvert ρ σ g) :
    RelativelyOvert ρ σ (f ≫ g) := by
  intro U V a b k sq
  let bottom := IsPullback.of_hasPullback g k
  let top := IsPullback.of_hasPullback f (pullback.fst g k)
  let pasted := top.paste_vert bottom
  let comparison := sq.isoIsPullback _ _ pasted
  have h : comparison.hom ≫ pullback.snd f (pullback.fst g k) ≫ pullback.snd g k = b :=
    IsPullback.isoIsPullback_hom_snd _ _ sq pasted
  rw [← h, ← Category.assoc]
  exact ((preservesPositive_iso comparison.hom).comp (hf top)).comp (hg bottom)

section Products

variable [CartesianMonoidalCategory C]

/-- Every parameterized positive predicate on `X` can be existentially quantified. -/
def Overt (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X : C) : Prop :=
  ∀ T : C, PreservesPositive ρ σ (snd X T)

theorem Overt.projection {X : C} (h : Overt ρ σ X) (T : C) :
    RelativelyOvert ρ σ (snd X T) := by
  intro U V a b g sq
  let canonical := projection_pullback X g
  let comparison := sq.isoIsPullback _ _ canonical
  have he : comparison.hom ≫ snd X V = b := IsPullback.isoIsPullback_hom_snd _ _ sq canonical
  rw [← he]
  exact (preservesPositive_iso comparison.hom).comp (h V)

theorem overt_unit : Overt ρ σ (𝟙_ C) := by
  intro T
  rw [← leftUnitor_hom]
  exact preservesPositive_iso (λ_ T).hom

theorem Overt.product (hX : Overt ρ σ X) (hY : Overt ρ σ Y) :
    Overt ρ σ (X ⊗ Y) := by
  intro T
  have h : (α_ X Y T).hom ≫ snd X (Y ⊗ T) ≫ snd Y T = snd (X ⊗ Y) T := by simp
  rw [← h, ← Category.assoc]
  exact ((preservesPositive_iso (α_ X Y T).hom).comp (hX (Y ⊗ T))).comp (hY T)

theorem Overt.of_cover (q : X ⟶ Y) [IsRegularEpi q] (hX : Overt ρ σ X) : Overt ρ σ Y := by
  intro T P hP
  let : IsRegularEpi (q ▷ T) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback (firstProjection_pullback T q).flip
      (show IsRegularEpi q from inferInstance)
  have h := hX T _ (admissible_pullback ρ σ (q ▷ T) hP)
  rw [← whiskerRight_snd q T, Subobject.exists_comp, exists_pullback_cover] at h
  exact h

theorem Overt.dependent_sum {f : X ⟶ Y}
    (hY : Overt ρ σ Y) (hf : RelativelyOvert ρ σ f) : Overt ρ σ X := by
  intro T
  rw [← whiskerRight_snd f T]
  exact (hf (firstProjection_pullback T f).flip).comp (hY T)

theorem Overt.subobject (D : IsDominance ρ σ) (hX : Overt ρ σ X)
    {P : Subobject X} (hP : Admissible ρ σ P) : Overt ρ σ (P : C) :=
  hX.dependent_sum (relativelyOvert_mono D P.arrow (by simpa only [Subobject.mk_arrow] using hP))

section Closed

variable [MonoidalClosed C]

/-- The restricted existential as an actual arrow on the positive predicate object. -/
def overtExists (h : Overt ρ σ X) : (ihom X).obj (σ : C) ⟶ (σ : C) :=
  (admissibleEquiv ρ σ _).symm ⟨_, h _ _
    ⟨(ihom.ev X).app (σ : C), rfl⟩⟩

theorem overtExists_spec (h : Overt ρ σ X) (g : T ⟶ (ihom X).obj (σ : C)) :
    ρ.homEquiv (g ≫ overtExists h ≫ σ.arrow) =
      (Subobject.«exists» (snd X T)).obj
        (ρ.homEquiv (MonoidalClosed.uncurry g ≫ σ.arrow)) := by
  have he := congrArg Subtype.val ((admissibleEquiv ρ σ _).apply_symm_apply
    ⟨_, h _ _ ⟨(ihom.ev X).app (σ : C), rfl⟩⟩)
  change ρ.homEquiv (overtExists h ≫ σ.arrow) =
    (Subobject.«exists» (snd X ((ihom X).obj (σ : C)))).obj
      (ρ.homEquiv ((ihom.ev X).app (σ : C) ≫ σ.arrow)) at he
  rw [classified_comp, he]
  let R : Subobject (X ⊗ (ihom X).obj (σ : C)) :=
    ρ.homEquiv ((ihom.ev X).app (σ : C) ≫ σ.arrow)
  change (Subobject.pullback g).obj ((Subobject.«exists» _).obj R) = _
  rw [EffectiveTopos.subobject_exists_beckChevalley (projection_pullback X g) R]
  congr 1
  change (Subobject.pullback (X ◁ g)).obj
    (ρ.homEquiv ((ihom.ev X).app (σ : C) ≫ σ.arrow)) = _
  rw [← classified_comp, MonoidalClosed.uncurry_eq, Category.assoc]

variable [HasBinaryCoproducts C]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasBinaryCoproducts C] in
private theorem exists_top_eq_image (f : X ⟶ Y) :
    (Subobject.«exists» f).obj ⊤ = imageSubobject f := by
  rw [Subobject.top_eq_id, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]

omit [HasBinaryCoproducts C] in
theorem overt_initial [HasInitial C] [InitialMonoClass C] [BraidedCategory C]
    (positiveBot : ∀ T : C, Admissible ρ σ (⊥ : Subobject T)) : Overt ρ σ (⊥_ C) := by
  intro T P _
  let F := tensorRight T
  let : PreservesColimits F :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight T)
  let e := initialIsInitial.uniqueUpToIso (initialIsInitial.isInitialObj F (⊥_ C))
  let f := snd (⊥_ C) T
  have hf : (Subobject.«exists» f).obj ⊤ = (⊥ : Subobject T) := by
    rw [exists_top_eq_image, ← imageSubobject_iso_comp e.hom f]
    have he := congrArg (fun g : (⊥_ C) ⟶ T => imageSubobject g)
      (initialIsInitial.hom_ext (e.hom ≫ f) (initial.to T))
    exact he.trans ((imageSubobject_mono (initial.to T)).trans Subobject.bot_eq_initial_to.symm)
  have hP : (Subobject.«exists» f).obj P = (⊥ : Subobject T) :=
    le_antisymm ((leOfHom ((Subobject.«exists» f).map (homOfLE le_top))).trans (le_of_eq hf)) bot_le
  rw [hP]
  exact positiveBot T

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
private theorem image_join_coproduct {i : X ⟶ Z} {j : Y ⟶ Z}
    (c : IsColimit (BinaryCofan.mk i j)) : imageSubobject i ⊔ imageSubobject j = ⊤ := by
  let Q := imageSubobject i ⊔ imageSubobject j
  let a := factorThruImageSubobject i ≫ Subobject.ofLE _ Q le_sup_left
  let b := factorThruImageSubobject j ≫ Subobject.ofLE _ Q le_sup_right
  have he : BinaryCofan.IsColimit.desc c a b ≫ Q.arrow = 𝟙 Z := by
    apply BinaryCofan.IsColimit.hom_ext c
    · have h : i ≫ BinaryCofan.IsColimit.desc c a b = a := BinaryCofan.IsColimit.inl_desc c a b
      change i ≫ _ ≫ Q.arrow = i ≫ 𝟙 Z
      rw [← Category.assoc, h]
      simp [a]
    · have h : j ≫ BinaryCofan.IsColimit.desc c a b = b := BinaryCofan.IsColimit.inr_desc c a b
      change j ≫ _ ≫ Q.arrow = j ≫ 𝟙 Z
      rw [← Category.assoc, h]
      simp [b]
  apply le_antisymm le_top
  rw [Subobject.top_eq_id Z]
  exact Subobject.mk_le_of_comm _ he

private theorem coproduct_predicate (ρ : SubobjectRepresentableBy Ω) {i : X ⟶ Z} {j : Y ⟶ Z}
    (c : IsColimit (BinaryCofan.mk i j)) (P : Subobject Z) :
    (Subobject.«exists» i).obj ((Subobject.pullback i).obj P) ⊔
      (Subobject.«exists» j).obj ((Subobject.pullback j).obj P) = P := by
  have adj : GaloisConnection ((Subobject.pullback P.arrow).obj) (forallAlong ρ P.arrow) :=
    fun A B => forallAlong_adj ρ P.arrow B A
  have dist (A B : Subobject Z) : (A ⊔ B) ⊓ P = (A ⊓ P) ⊔ (B ⊓ P) := by
    simpa only [Subobject.exists_pullback_eq_inf_of_mono, Subobject.mk_arrow, inf_comm] using
      (calc
        (Subobject.«exists» P.arrow).obj ((Subobject.pullback P.arrow).obj (A ⊔ B)) =
            (Subobject.«exists» P.arrow).obj
              ((Subobject.pullback P.arrow).obj A ⊔ (Subobject.pullback P.arrow).obj B) :=
          congrArg (Subobject.«exists» P.arrow).obj adj.l_sup
        _ = _ := (Subobject.existsPullbackAdj P.arrow).gc.l_sup)
  have h := dist (imageSubobject i) (imageSubobject j)
  rw [image_join_coproduct c, top_inf_eq] at h
  have hi := Regular.exists_inf_pullback_eq_exists_inf i ⊤ P
  have hj := Regular.exists_inf_pullback_eq_exists_inf j ⊤ P
  rw [top_inf_eq, exists_top_eq_image] at hi hj
  exact (congrArg₂ (· ⊔ ·) hi hj).trans h.symm

/-- Finite sums are overt when positive predicates are closed under binary joins. -/
theorem Overt.sum [BraidedCategory C]
    (positiveSup : ∀ {T : C} {P Q : Subobject T},
      Admissible ρ σ P → Admissible ρ σ Q → Admissible ρ σ (P ⊔ Q))
    (hX : Overt ρ σ X) (hY : Overt ρ σ Y) : Overt ρ σ (X ⨿ Y) := by
  intro T P hP
  let F := tensorRight T
  let : PreservesColimits F :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight T)
  let i := (coprod.inl : X ⟶ X ⨿ Y) ▷ T
  let j := (coprod.inr : Y ⟶ X ⨿ Y) ▷ T
  have c : IsColimit (BinaryCofan.mk i j) := isColimitOfHasBinaryCoproductOfPreservesColimit F X Y
  let f := snd (X ⨿ Y) T
  have hI : i ≫ f = snd X T := whiskerRight_snd _ _
  have hJ : j ≫ f = snd Y T := whiskerRight_snd _ _
  change Admissible ρ σ ((Subobject.«exists» f).obj P)
  rw [← coproduct_predicate ρ c P, (Subobject.existsPullbackAdj f).gc.l_sup,
    ← Subobject.exists_comp, ← Subobject.exists_comp, hI, hJ]
  exact positiveSup (hX T _ (admissible_pullback ρ σ i hP))
    (hY T _ (admissible_pullback ρ σ j hP))

end Closed

end Products

end EffectiveDomainTheory
