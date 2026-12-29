import EffectiveDomainTheory.PartialFunctions.Guarded.StagedMonad

/-!
# Images of staged ideals in the ambient topos (§36.7)

Let `P` be a diagram of internal posets over `X` and `I` an admitted ideal of the stage `Pₙ` over
`x`, in a context `T` of `E`. Let `f(a, t)` be a family of elements of an internal poset `K` of `E`,
monotone in `a ∈ Pₙ`. Then

  `{d | ∃ a ∈ I. d ≤ f(a, t)}`

is an admitted ideal of `K` (`InverseDiagram.exists_image`). For the pairing with a semidecidable
upper predicate `u` of `K` is the pairing of `I` with `a ↦ u(f(a, t))`, computed in the slice over
`N × X`. In this way admission of an ideal of prefixes gives admission of the ideals of its entries.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

/-- Truth over a slice is truth of the underlying truth value. -/
theorem Slice.holds_rho_left {W : Over S} (t : W ⟶ omega Ω S) :
    Truth.Holds (rho ρ S) t ↔ Truth.Holds ρ (t.left ≫ snd S Ω) := by
  rw [holds_rho_iff, toOmegaEquiv_apply]

variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]

namespace InverseDiagram

variable {P : OmegaCat (truthRepresentation X 𝒩 ρ)} {K : OmegaCat ρ}

/-! ## Membership as a subobject -/

private def pairLeft (A B : Over S) : (A ⊗ B).left ⟶ A.left ⊗ B.left :=
  lift (fst A B).left (snd A B).left

private instance mono_pairLeft (A B : Over S) : Mono (pairLeft A B) where
  right_cancellation {T} f g h := by
    have h₁ : f ≫ (fst A B).left = g ≫ (fst A B).left := by
      have k := congrArg (· ≫ fst _ _) h
      simpa only [pairLeft, Category.assoc, lift_fst] using k
    have h₂ : f ≫ (snd A B).left = g ≫ (snd A B).left := by
      have k := congrArg (· ≫ snd _ _) h
      simpa only [pairLeft, Category.assoc, lift_snd] using k
    have w : g ≫ (A ⊗ B).hom = f ≫ (A ⊗ B).hom := by
      rw [← Over.w (fst A B), ← Category.assoc, ← Category.assoc, h₁]
    let f' : Over.mk (f ≫ (A ⊗ B).hom) ⟶ A ⊗ B := Over.homMk f rfl
    let g' : Over.mk (f ≫ (A ⊗ B).hom) ⟶ A ⊗ B := Over.homMk g w
    have e : f' = g' := CartesianMonoidalCategory.hom_ext _ _
      (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂)
    exact congrArg CommaMorphism.left e

variable (P) in
/-- The subobject `{(a, t) | a ∈ I(t)}`. -/
def memberLocus (I : T ⟶ (idealFamily σ P).left) : Subobject (P.carrier.total ⊗ T) :=
  let W : Over (𝒩.N ⊗ X) := Over.mk (I ≫ (idealFamily σ P).hom)
  let M : Subobject (family P.carrier ⊗ W) :=
    pull (family P.carrier ◁ (Slice.over I ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).arrow))
      (Ideal.family (fibres P))
  Subobject.mk ((lower M).arrow ≫ pairLeft (family P.carrier) W)

theorem factors_memberLocus (I : T ⟶ (idealFamily σ P).left) (a : S ⟶ P.carrier.total)
    (t : S ⟶ T) : (memberLocus P I).Factors (lift a t) ↔ InIdeal a (t ≫ I) := by
  let W : Over (𝒩.N ⊗ X) := Over.mk (I ≫ (idealFamily σ P).hom)
  let M : Subobject (family P.carrier ⊗ W) :=
    pull (family P.carrier ◁ (Slice.over I ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).arrow))
      (Ideal.family (fibres P))
  -- membership of families over the slice
  have key : ∀ {V : Over (𝒩.N ⊗ X)} (a : V ⟶ family P.carrier) (t : V ⟶ W),
      M.Factors (lift a t) ↔ InIdeal a.left (t.left ≫ I) := by
    intro V a t
    rw [holds_pull, lift_whiskerLeft]
    refine Iff.trans ?_ (inIdeal_iff a (t ≫ Slice.over I)).symm
    unfold IdealSubmonad.Mem
    rw [Category.assoc]
  constructor
  · intro h
    obtain ⟨(c : S ⟶ (lower M : C)), hc⟩ := (Subobject.mk_factors_iff _ _).mp h
    have hc₁ : (c ≫ (lower M).arrow) ≫ pairLeft (family P.carrier) W = lift a t := by
      rw [Category.assoc]
      exact hc
    let g : S ⟶ (family P.carrier ⊗ W).left := c ≫ (lower M).arrow
    have ha : g ≫ (fst (family P.carrier) W).left = a :=
      (congrArg (g ≫ ·) (lift_fst _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst P.carrier.total T) hc₁).trans (lift_fst a t)))
    have ht : g ≫ (snd (family P.carrier) W).left = t :=
      (congrArg (g ≫ ·) (lift_snd _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd P.carrier.total T) hc₁).trans (lift_snd a t)))
    have hM : M.Factors (Slice.over g) := (factors_lower_iff M g).mp
      (Subobject.factors_comp_arrow c)
    have e : Slice.over g = lift (Slice.over g ≫ fst _ _) (Slice.over g ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [e, key] at hM
    have e₁ : (Slice.over g ≫ fst (family P.carrier) W).left = a := ha
    have e₂ : (Slice.over g ≫ snd (family P.carrier) W).left = t := ht
    rwa [e₁, e₂] at hM
  · intro h
    let V : Over (𝒩.N ⊗ X) := Over.mk (t ≫ W.hom)
    let a' : V ⟶ family P.carrier := Over.homMk a (h.1.trans (Category.assoc _ _ _))
    let t' : V ⟶ W := Over.homMk t rfl
    have hM : (lower M).Factors (lift a' t').left :=
      (factors_lower M (lift a' t')).mpr ((key a' t').mpr h)
    refine (Subobject.mk_factors_iff _ _).mpr ⟨(lower M).factorThru _ hM, ?_⟩
    change (lower M).factorThru _ hM ≫ (lower M).arrow ≫ pairLeft (family P.carrier) W = _
    rw [← Category.assoc, Subobject.factorThru_arrow, pairLeft, comp_lift]
    have e₁ : (lift a' t').left ≫ (fst (family P.carrier) W).left = a :=
      congrArg CommaMorphism.left (lift_fst a' t')
    have e₂ : (lift a' t').left ≫ (snd (family P.carrier) W).left = t :=
      congrArg CommaMorphism.left (lift_snd a' t')
    rw [e₁, e₂]

/-! ## The image -/

section Image

variable (I : T ⟶ (idealFamily σ P).left) (f : P.carrier.total ⊗ T ⟶ K.carrier)

/-- `f(a, t)` is monotone in `a ∈ Pₙ`. -/
def MonotoneOn (f : P.carrier.total ⊗ T ⟶ K.carrier) : Prop :=
  ∀ ⦃S : C⦄ (t : S ⟶ T) (a b : S ⟶ P.carrier.total), Below P a b →
    K.relates (lift a t ≫ f) (lift b t ≫ f)

/-- `{(d, t) | ∃ a ∈ I(t). d ≤ f(a, t)}`. -/
def imageFamily : Subobject (K.carrier ⊗ T) :=
  existsOn P.carrier.total (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (memberLocus P I) ⊓
    pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ f)) K.matrix)

theorem holds_imageFamily (d : S ⟶ K.carrier) (t : S ⟶ T) :
    Family.Holds (imageFamily I f) d t ↔ Locally S (fun V e => ∃ a : V ⟶ P.carrier.total,
      InIdeal a (e ≫ t ≫ I) ∧ K.relates (e ≫ d) (lift a (e ≫ t) ≫ f)) := by
  rw [Family.Holds, imageFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd,
    factors_memberLocus, Category.assoc]

variable {I f}

theorem isIdeal_image (hf : MonotoneOn f) : Ideal.IsIdeal K (imageFamily I f) where
  lower t d d' h hd := by
    rw [holds_imageFamily] at hd ⊢
    exact hd.map fun V e ⟨a, ha, hda⟩ => ⟨a, ha, K.trans (K.reindex e h) hda⟩
  inhabited t := (exists_inIdeal (t ≫ I)).map fun V e ⟨a, ha⟩ =>
    ⟨lift a (e ≫ t) ≫ f, (holds_imageFamily I f _ _).mpr (Locally.here ⟨a, by
      rwa [Category.id_comp, Category.assoc], by
      rw [Category.id_comp, Category.id_comp]
      exact K.refl _⟩)⟩
  directed t d d' h h' := by
    rw [holds_imageFamily] at h
    refine h.bind fun V e ⟨a, ha, hd⟩ => ?_
    have h'' : Family.Holds (imageFamily I f) (e ≫ d') (e ≫ t) := by
      rw [Family.Holds, ← comp_lift]
      exact Subobject.factors_of_factors_right e h'
    rw [holds_imageFamily] at h''
    refine h''.bind fun U g ⟨a', ha', hd'⟩ => ?_
    have ha₂ := ha.comp g
    rw [← Category.assoc g e, ← Category.assoc] at ha₂
    rw [← Category.assoc, ← Category.assoc g e] at ha'
    refine (InIdeal.directed ha₂ ha').map fun V' k ⟨c, hc, h₁, h₂⟩ => ?_
    refine ⟨lift c (k ≫ (g ≫ e) ≫ t) ≫ f, ?_, ?_, ?_⟩
    · refine (holds_imageFamily I f _ _).mpr (Locally.here ⟨c, ?_, ?_⟩)
      · rw [Category.id_comp]
        simpa only [Category.assoc] using hc
      · simp only [Category.id_comp, Category.assoc]
        exact K.refl _
    · have k₁ := K.reindex (k ≫ g) hd
      have k₂ := hf (k ≫ (g ≫ e) ≫ t) _ _ h₁
      rw [← Category.assoc (k ≫ g) (lift _ _), comp_lift] at k₁
      simp only [Category.assoc] at k₁ k₂ ⊢
      exact K.trans k₁ k₂
    · have k₁ := K.reindex k hd'
      have k₂ := hf (k ≫ (g ≫ e) ≫ t) _ _ h₂
      rw [← Category.assoc k (lift _ _), comp_lift] at k₁
      simp only [Category.assoc] at k₁ k₂ ⊢
      exact K.trans k₁ k₂

/-- The semidecidable upper predicate `a ↦ u(f(a, t))` on the stages of `P`. -/
private theorem exists_pullback (hf : MonotoneOn f) {V : Over (𝒩.N ⊗ X)} (t : V.left ⟶ T)
    (u : V.left ⟶ (SemidecidableUpper.obj σ K).carrier) :
    ∃ v : V ⟶ (SemidecidableUpper.obj (sigma σ (𝒩.N ⊗ X)) (fibres P)).carrier,
      ∀ ⦃U : Over (𝒩.N ⊗ X)⦄ (d : U ⟶ V) (a : U ⟶ family P.carrier),
        (SemidecidableUpper.value (sigma σ (𝒩.N ⊗ X)) (d ≫ v) a).left ≫ snd _ Ω =
          SemidecidableUpper.value σ (d.left ≫ u) (lift a.left (d.left ≫ t) ≫ f) := by
  let h : (family P.carrier ⊗ V).left ⟶ Ω := SemidecidableUpper.value σ
    ((snd (family P.carrier) V).left ≫ u)
    (lift (fst (family P.carrier) V).left ((snd (family P.carrier) V).left ≫ t) ≫ f)
  let g₀ : family P.carrier ⊗ V ⟶ omega Ω (𝒩.N ⊗ X) := (toOmegaEquiv _).symm h
  have hg₀ : g₀.left ≫ snd _ Ω = h := (toOmegaEquiv _).apply_symm_apply h
  have hs : (sigma σ (𝒩.N ⊗ X)).Factors g₀ := (factors_sigma _).mpr (by
    rw [hg₀]
    exact Subobject.factors_comp_arrow _)
  have hv : ∀ ⦃U : Over (𝒩.N ⊗ X)⦄ (d : U ⟶ V) (a : U ⟶ family P.carrier),
      (lift a d ≫ g₀).left ≫ snd _ Ω =
        SemidecidableUpper.value σ (d.left ≫ u) (lift a.left (d.left ≫ t) ≫ f) := by
    intro U d a
    have e₁ : (lift a d).left ≫ (fst (family P.carrier) V).left = a.left :=
      congrArg CommaMorphism.left (lift_fst a d)
    have e₂ : (lift a d).left ≫ (snd (family P.carrier) V).left = d.left :=
      congrArg CommaMorphism.left (lift_snd a d)
    rw [Over.comp_left, Category.assoc, hg₀, SemidecidableUpper.comp_value, ← Category.assoc, e₂,
      ← Category.assoc, comp_lift, e₁, ← Category.assoc, e₂]
  refine ⟨SemidecidableUpper.encode _ _ ((sigma σ _).factorThru g₀ hs) ?_, fun U d a => ?_⟩
  · intro U d a b hab
    rw [Subobject.factorThru_arrow, Truth.relates_iff]
    intro U' c hc
    rw [holds_rho_left, Over.comp_left, Category.assoc, hv] at hc ⊢
    rw [SemidecidableUpper.comp_value] at hc ⊢
    refine SemidecidableUpper.upper σ _ (K.reindex c.left ?_) hc
    exact hf (d.left ≫ t) _ _ ((fibres_relates P a b).mp hab)
  · rw [SemidecidableUpper.value_encode, Subobject.factorThru_arrow, hv]

/-- **The image of an admitted ideal of a stage is an admitted ideal.** -/
theorem exists_image (I : T ⟶ (idealFamily σ P).left) (hf : MonotoneOn f) :
    ∃ J : T ⟶ ((Admitted.submonad ρ σ).obj K).carrier, ∀ ⦃S : C⦄ (t : S ⟶ T) (d : S ⟶ K.carrier),
      (Admitted.submonad ρ σ).Mem K d (t ≫ J) ↔ Locally S (fun V e => ∃ a : V ⟶ P.carrier.total,
        InIdeal a (e ≫ t ≫ I) ∧ K.relates (e ≫ d) (lift a (e ≫ t) ≫ f)) := by
  let J₀ : T ⟶ (Ideal.obj K).carrier := Ideal.encode K _ (isIdeal_image (I := I) hf)
  have hJ₀ : ∀ ⦃S : C⦄ (t : S ⟶ T) (d : S ⟶ K.carrier), Ideal.Mem K d (t ≫ J₀) ↔
      Locally S (fun V e => ∃ a : V ⟶ P.carrier.total,
        InIdeal a (e ≫ t ≫ I) ∧ K.relates (e ≫ d) (lift a (e ≫ t) ≫ f)) := fun S t d => by
    rw [Ideal.mem_encode, holds_imageFamily]
  have hadm : (Admitted.locus σ K).Factors J₀ := by
    rw [Admitted.factors_iff]
    intro S t u
    let V : Over (𝒩.N ⊗ X) := Over.mk ((t ≫ I) ≫ (idealFamily σ P).hom)
    let I' : V ⟶ idealFamily σ P := Slice.over (t ≫ I)
    obtain ⟨v, hv⟩ := exists_pullback (σ := σ) (V := V) hf t u
    have hσ := (Admitted.factors_iff (sigma σ (𝒩.N ⊗ X)) (fibres P) _).mp
      (Subobject.factors_comp_arrow I') (𝟙 V) v
    rw [Category.id_comp, factors_sigma] at hσ
    refine (congrArg (fun t => σ.Factors t) (Truth.ext (ρ := ρ) fun U c => ?_)).mpr hσ
    let c' : Over.mk (c ≫ V.hom) ⟶ V := Over.homMk c rfl
    have e₀ : c ≫ (lift v (I' ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).arrow) ≫
        SemidecidableUpper.pairing (sigma σ (𝒩.N ⊗ X)) (fibres P)).left ≫ snd _ Ω =
        (c' ≫ lift v (I' ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).arrow) ≫
          SemidecidableUpper.pairing (sigma σ (𝒩.N ⊗ X)) (fibres P)).left ≫ snd _ Ω :=
      (Category.assoc _ _ _).symm
    refine Iff.trans ?_ (iff_of_eq (congrArg (Truth.Holds ρ) e₀.symm))
    rw [← holds_rho_left, SemidecidableUpper.comp_lift_pairing, SemidecidableUpper.holds_pairing,
      SemidecidableUpper.comp_lift_pairing, SemidecidableUpper.holds_pairing]
    let Φ : ∀ ⦃V : C⦄, (V ⟶ U) → Prop := fun V e => ∃ a : V ⟶ P.carrier.total,
      InIdeal a (e ≫ c ≫ t ≫ I) ∧
        Truth.Holds ρ (SemidecidableUpper.value σ (e ≫ c ≫ u) (lift a (e ≫ c ≫ t) ≫ f))
    refine Iff.trans (b := Locally U Φ) ?_ ?_
    · constructor
      · refine fun h => h.bind fun U₁ e₁ ⟨d, hd, hu⟩ => ?_
        rw [← Category.assoc c, ← Category.assoc e₁, hJ₀] at hd
        refine hd.map fun U₂ e₂ ⟨a, ha, hda⟩ => ⟨a, ?_, ?_⟩
        · simpa only [Category.assoc] using ha
        · have k := SemidecidableUpper.holds_value_reindex σ hu e₂
          have k' := SemidecidableUpper.upper σ _ hda k
          simpa only [Category.assoc] using k'
      · refine fun h => h.map fun U₁ e₁ ⟨a, ha, hu⟩ => ⟨lift a (e₁ ≫ c ≫ t) ≫ f, ?_, hu⟩
        rw [← Category.assoc c, ← Category.assoc e₁ (c ≫ t) J₀, hJ₀]
        refine Locally.here ⟨a, ?_, ?_⟩
        · simpa only [Category.id_comp, Category.assoc] using ha
        · simp only [Category.id_comp]
          exact K.refl _
    · refine (Slice.locally_left (W := Over.mk (c ≫ V.hom)) (Φ := Φ)).symm.trans ?_
      have key : ∀ ⦃V' : Over (𝒩.N ⊗ X)⦄ (e : V' ⟶ Over.mk (c ≫ V.hom))
          (a : V' ⟶ family P.carrier),
          (Ideal.Mem (fibres P) a (e ≫ c' ≫ I' ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).arrow) ↔
            InIdeal a.left (e.left ≫ c ≫ t ≫ I)) ∧
          (Truth.Holds (rho ρ (𝒩.N ⊗ X))
              (SemidecidableUpper.value (sigma σ (𝒩.N ⊗ X)) (e ≫ c' ≫ v) a) ↔
            Truth.Holds ρ (SemidecidableUpper.value σ (e.left ≫ c ≫ u)
              (lift a.left (e.left ≫ c ≫ t) ≫ f))) := by
        intro V' e a
        constructor
        · refine Iff.trans ?_ (inIdeal_iff a (e ≫ c' ≫ I')).symm
          unfold IdealSubmonad.Mem
          simp only [Category.assoc]
        · rw [holds_rho_left, ← Category.assoc e, hv]
          have e₁ : (e ≫ c').left = e.left ≫ c := rfl
          rw [e₁, Category.assoc, Category.assoc]
      constructor
      · exact fun h => h.map fun V' e ⟨a, ha, hu⟩ => by
          let a' : V' ⟶ family P.carrier := Over.homMk a (ha.1.trans (by
            have k := Over.w e
            have k' : ((c ≫ t ≫ I) ≫ (idealFamily σ P).hom) = (Over.mk (c ≫ V.hom)).hom :=
              Category.assoc _ _ _
            rw [Category.assoc, k', k]))
          exact ⟨a', (key e a').1.mpr ha, (key e a').2.mpr hu⟩
      · exact fun h => h.map fun V' e ⟨a, ha, hu⟩ => ⟨a.left, (key e a).1.mp ha, (key e a).2.mp hu⟩
  refine ⟨(Admitted.locus σ K).factorThru J₀ hadm, fun S t d => ?_⟩
  unfold IdealSubmonad.Mem
  change Ideal.Mem K d ((t ≫ (Admitted.locus σ K).factorThru J₀ hadm) ≫
    (Admitted.locus σ K).arrow) ↔ _
  rw [Category.assoc, Subobject.factorThru_arrow, hJ₀]

end Image

end InverseDiagram

end EffectiveDomainTheory
