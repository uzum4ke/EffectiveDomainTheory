import EffectiveDomainTheory.DomainTheory.AdmittedIdeals

/-!
# Finite products of admitted ideals (§12, Lemma 12.1)

`JΣ` preserves finite products, and under this identification its binary product sends
`(I, J)` to `I × J`. For a semidecidable upper predicate `u` of `P × Q`, the function
`p ↦ χ_J(u(p, −))` is a semidecidable upper predicate of `P`, and

  `χ_{I×J}(u) = χ_I(p ↦ χ_J(u(p, −))) ∈ Σ`.

Conversely an ideal of `P × Q` is the product of its two lower-image projections, since
directedness combines the witnesses for the two coordinates. The projections of an
admitted ideal are admitted by functoriality, and the unique ideal of `1` is principal,
hence admitted.

The comparison is stated for an arbitrary ideal submonad closed under binary products of
selected ideals (`HasProducts`); Lemma 12.1 is that `JΣ` has this closure.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace OmegaCat

/-- The one-object Ω-category relates everything. -/
theorem unitCategory_relates (x y : Γ ⟶ (unitCategory ρ).carrier) :
    (unitCategory ρ).relates x y := by
  have hm : (unitCategory ρ).matrix = (⊤ : Subobject (𝟙_ C ⊗ 𝟙_ C)) :=
    ρ.homEquiv.apply_symm_apply _
  change (unitCategory ρ).matrix.Factors (lift x y)
  rw [hm]
  exact holds_top _

end OmegaCat

variable [MonoidalClosed C]

namespace Ideal

/-! ## Product ideals and their projections -/

theorem productIdeal_fst (P Q : OmegaCat ρ) (I : Γ ⟶ (obj P).carrier)
    (J : Γ ⟶ (obj Q).carrier) :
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

theorem productIdeal_snd (P Q : OmegaCat ρ) (I : Γ ⟶ (obj P).carrier)
    (J : Γ ⟶ (obj Q).carrier) :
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

/-- Directedness makes the diagonal cofinal among the two projected families. -/
theorem product_projected_pair (P Q : OmegaCat ρ)
    (I : Γ ⟶ (obj (P.product Q)).carrier) (x : Γ ⟶ P.carrier) (y : Γ ⟶ Q.carrier)
    (hx : Mem P x (I ≫ (completionFunctor.map (P.first Q)).arrow))
    (hy : Mem Q y (I ≫ (completionFunctor.map (P.second Q)).arrow)) :
    Locally Γ (fun T e => ∃ p : T ⟶ (P.product Q).carrier,
      Mem (P.product Q) p (e ≫ I) ∧
        P.relates (e ≫ x) (p ≫ fst P.carrier Q.carrier) ∧
        Q.relates (e ≫ y) (p ≫ snd P.carrier Q.carrier)) := by
  refine ((mem_lowerImage ..).mp hx).bind fun T e ⟨p, hp, hxp⟩ => ?_
  have hy' : Mem Q (e ≫ y) ((e ≫ I) ≫ (completionFunctor.map (P.second Q)).arrow) := by
    simpa only [Category.assoc] using mem_reindex Q hy e
  refine ((mem_lowerImage ..).mp hy').bind fun U d ⟨q, hq, hyq⟩ => ?_
  refine (directed (P.product Q) (mem_reindex _ hp d) hq).map
    fun V c ⟨r, hr, hpr, hqr⟩ => ?_
  have hp' := ((OmegaCat.product_relates ..).mp hpr).1
  have hq' := ((OmegaCat.product_relates ..).mp hqr).2
  exact ⟨r, by simpa only [Category.assoc] using hr,
    P.trans (by
      simpa only [Category.assoc, OmegaCat.first, OmegaFunctor.ofArrow] using
        P.reindex (c ≫ d) hxp) hp',
    Q.trans (by
      simpa only [Category.assoc, OmegaCat.second, OmegaFunctor.ofArrow] using
        Q.reindex c hyq) hq'⟩

/-- An ideal of `P × Q` is the product of its lower-image projections. -/
theorem productIdeal_projections (P Q : OmegaCat ρ) (K : Γ ⟶ (obj (P.product Q)).carrier) :
    lift (K ≫ (completionFunctor.map (P.first Q)).arrow)
      (K ≫ (completionFunctor.map (P.second Q)).arrow) ≫ productIdeal P Q = K := by
  apply Ideal.ext
  intro T e p
  rw [← Category.assoc e, comp_lift, mem_productIdeal]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨U, d, hd, r, hr, h₁', h₂'⟩ := product_projected_pair P Q (e ≫ K)
      (p ≫ fst _ _) (p ≫ snd _ _) (by simpa only [Category.assoc] using h₁)
      (by simpa only [Category.assoc] using h₂)
    have := hd
    apply mem_reflect _ d
    exact lower _ ((OmegaCat.product_relates ..).mpr
      ⟨by simpa only [Category.assoc] using h₁', by simpa only [Category.assoc] using h₂'⟩) hr
  · intro h
    have h₁ := mem_lowerImage_of_mem (P.first Q) h
    have h₂ := mem_lowerImage_of_mem (P.second Q) h
    rw [Category.assoc] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- The unique ideal of `1` is the principal one. -/
theorem unit_ideal_eq (I : Γ ⟶ (obj (OmegaCat.unitCategory ρ)).carrier) :
    I = toUnit Γ ≫ (yoneda (OmegaCat.unitCategory ρ)).arrow := by
  apply Ideal.ext
  intro T e a
  rw [← Category.assoc e, mem_yoneda]
  constructor
  · intro _
    exact OmegaCat.unitCategory_relates _ _
  · intro _
    obtain ⟨U, d, hd, b, hb⟩ := inhabited _ (e ≫ I)
    have := hd
    apply mem_reflect _ d
    exact lower _ (OmegaCat.unitCategory_relates _ _) hb

end Ideal

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-! ## Submonads closed under products of selected ideals -/

/-- The selected ideals are closed under binary products `(I, J) ↦ I × J`. -/
def HasProducts : Prop :=
  ∀ (P Q : OmegaCat ρ) ⦃Γ : C⦄ (I : Γ ⟶ (D.obj P).carrier) (J : Γ ⟶ (D.obj Q).carrier),
    (D.locus (P.product Q)).Factors
      (lift (I ≫ (D.locus P).arrow) (J ≫ (D.locus Q).arrow) ≫ Ideal.productIdeal P Q)

variable {D}

/-- The product of two selected ideals. -/
def productArrow (h : D.HasProducts) (P Q : OmegaCat ρ) :
    (D.obj P).carrier ⊗ (D.obj Q).carrier ⟶ (D.obj (P.product Q)).carrier :=
  D.restrict _ (h P Q (fst _ _) (snd _ _))

theorem productArrow_locus (h : D.HasProducts) (P Q : OmegaCat ρ) :
    productArrow h P Q ≫ (D.locus (P.product Q)).arrow =
      lift (fst _ _ ≫ (D.locus P).arrow) (snd _ _ ≫ (D.locus Q).arrow) ≫
        Ideal.productIdeal P Q :=
  D.restrict_arrow _ _

theorem lift_productArrow_locus (h : D.HasProducts) {P Q : OmegaCat ρ}
    (I : Γ ⟶ (D.obj P).carrier) (J : Γ ⟶ (D.obj Q).carrier) :
    lift I J ≫ productArrow h P Q ≫ (D.locus (P.product Q)).arrow =
      lift (I ≫ (D.locus P).arrow) (J ≫ (D.locus Q).arrow) ≫ Ideal.productIdeal P Q := by
  rw [productArrow_locus, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc]

theorem mem_productArrow (h : D.HasProducts) {P Q : OmegaCat ρ}
    (I : Γ ⟶ (D.obj P).carrier) (J : Γ ⟶ (D.obj Q).carrier)
    (p : Γ ⟶ (P.product Q).carrier) :
    D.Mem _ p (lift I J ≫ productArrow h P Q) ↔
      D.Mem P (p ≫ fst _ _) I ∧ D.Mem Q (p ≫ snd _ _) J := by
  change Ideal.Mem _ p ((lift I J ≫ productArrow h P Q) ≫ (D.locus _).arrow) ↔ _
  rw [Category.assoc, lift_productArrow_locus, Ideal.mem_productIdeal]

/-- `(I, J) ↦ I × J`, as an Ω-functor. -/
def productFunctor (h : D.HasProducts) (P Q : OmegaCat ρ) :
    (D.obj P).product (D.obj Q) ⟶ D.obj (P.product Q) :=
  OmegaFunctor.ofArrow (productArrow h P Q) (by
    intro T x y hxy
    have hh := (OmegaCat.product_relates ..).mp hxy
    apply (D.relates_iff ..).mpr
    intro U e p hp
    rw [← Category.assoc e, ← lift_comp_fst_snd (e ≫ x), mem_productArrow] at hp
    rw [← Category.assoc e, ← lift_comp_fst_snd (e ≫ y), mem_productArrow]
    simp only [Category.assoc] at hp ⊢
    exact ⟨D.mem_mono (by simpa only [Category.assoc] using (D.obj P).reindex e hh.1) hp.1,
      D.mem_mono (by simpa only [Category.assoc] using (D.obj Q).reindex e hh.2) hp.2⟩)

/-- Lemma 12.1 for a product-closed submonad: the comparison
`D(P × Q) → D P × D Q`, `K ↦ (D π₁ K, D π₂ K)`, is an isomorphism with inverse
`(I, J) ↦ I × J`. -/
def productIso (h : D.HasProducts) (P Q : OmegaCat ρ) :
    D.obj (P.product Q) ≅ (D.obj P).product (D.obj Q) where
  hom := OmegaCat.pair (D.map (P.first Q)) (D.map (P.second Q))
  inv := productFunctor h P Q
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply (cancel_mono (D.locus (P.product Q)).arrow).mp
    have h₁ : (D.map (P.first Q)).arrow ≫ (D.locus P).arrow =
        (D.locus _).arrow ≫ (Ideal.completionFunctor.map (P.first Q)).arrow :=
      congrArg OmegaFunctor.arrow (D.map_incl (P.first Q))
    have h₂ : (D.map (P.second Q)).arrow ≫ (D.locus Q).arrow =
        (D.locus _).arrow ≫ (Ideal.completionFunctor.map (P.second Q)).arrow :=
      congrArg OmegaFunctor.arrow (D.map_incl (P.second Q))
    change (lift (D.map (P.first Q)).arrow (D.map (P.second Q)).arrow ≫
      productArrow h P Q) ≫ (D.locus (P.product Q)).arrow = 𝟙 _ ≫ _
    rw [Category.assoc, lift_productArrow_locus, h₁, h₂, Category.id_comp]
    exact Ideal.productIdeal_projections P Q _
  inv_hom_id := by
    apply OmegaFunctor.ext
    change productArrow h P Q ≫ lift (D.map (P.first Q)).arrow (D.map (P.second Q)).arrow =
      𝟙 _
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply (cancel_mono (D.locus P).arrow).mp
      have h₁ : (D.map (P.first Q)).arrow ≫ (D.locus P).arrow =
          (D.locus _).arrow ≫ (Ideal.completionFunctor.map (P.first Q)).arrow :=
        congrArg OmegaFunctor.arrow (D.map_incl (P.first Q))
      rw [Category.assoc, h₁, ← Category.assoc, productArrow_locus]
      exact Ideal.productIdeal_fst P Q _ _
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply (cancel_mono (D.locus Q).arrow).mp
      have h₂ : (D.map (P.second Q)).arrow ≫ (D.locus Q).arrow =
          (D.locus _).arrow ≫ (Ideal.completionFunctor.map (P.second Q)).arrow :=
        congrArg OmegaFunctor.arrow (D.map_incl (P.second Q))
      rw [Category.assoc, h₂, ← Category.assoc, productArrow_locus]
      exact Ideal.productIdeal_snd P Q _ _

/-- Compatibility with the unit: `↓(p, q) ↦ (↓p, ↓q)`. -/
theorem unit_productIso (h : D.HasProducts) (P Q : OmegaCat ρ) :
    D.unit (P.product Q) ≫ (productIso h P Q).hom =
      OmegaCat.pair (P.first Q ≫ D.unit P) (P.second Q ≫ D.unit Q) := by
  have n₁ : D.unit (P.product Q) ≫ D.map (P.first Q) = P.first Q ≫ D.unit P :=
    (D.monad.η.naturality (P.first Q)).symm
  have n₂ : D.unit (P.product Q) ≫ D.map (P.second Q) = P.second Q ≫ D.unit Q :=
    (D.monad.η.naturality (P.second Q)).symm
  apply OmegaFunctor.ext
  change (D.unit (P.product Q)).arrow ≫
      lift (D.map (P.first Q)).arrow (D.map (P.second Q)).arrow =
    lift (P.first Q ≫ D.unit P).arrow (P.second Q ≫ D.unit Q).arrow
  rw [comp_lift, ← n₁, ← n₂]
  rfl

variable (D)

/-- The unique ideal of `1` is selected: it is principal. -/
theorem locus_unit : D.locus (OmegaCat.unitCategory ρ) = ⊤ := by
  apply eq_of_holds
  intro T I
  constructor
  · intro _
    exact holds_top _
  · intro _
    rw [Ideal.unit_ideal_eq I]
    simpa only [Category.id_comp] using D.principal (OmegaCat.unitCategory ρ) (toUnit T)

/-- The nullary case of Lemma 12.1: `D 1 ≅ 1`. -/
def unitIso : D.obj (OmegaCat.unitCategory ρ) ≅ OmegaCat.unitCategory ρ where
  hom := OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => OmegaCat.unitCategory_relates ..)
  inv := D.unit _
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply (cancel_mono (D.locus _).arrow).mp
    have hu : (D.unit (OmegaCat.unitCategory ρ)).arrow ≫ (D.locus _).arrow =
        (Ideal.yoneda _).arrow := congrArg OmegaFunctor.arrow (D.unit_incl _)
    change (toUnit _ ≫ (D.unit (OmegaCat.unitCategory ρ)).arrow) ≫ (D.locus _).arrow = 𝟙 _ ≫ _
    rw [Category.assoc, hu, Category.id_comp]
    exact (Ideal.unit_ideal_eq _).symm
  inv_hom_id := OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)

end IdealSubmonad

/-! ## Lemma 12.1 for admitted ideals -/

namespace SemidecidableUpper

variable (σ : Subobject Ω)

/-- `q ↦ w(p, q)` for a semidecidable upper predicate `w` of `P × Q`. -/
def sliceFst {P Q : OmegaCat ρ} (w : Γ ⟶ (obj σ (P.product Q)).carrier) (p : Γ ⟶ P.carrier) :
    Γ ⟶ (obj σ Q).carrier :=
  encode σ Q (OmegaCat.evalAt (P := P.product Q) (Q := sigma ρ σ)
      (lift (snd Q.carrier Γ ≫ p) (fst Q.carrier Γ))
      (snd Q.carrier Γ ≫ w ≫ (locus σ _).arrow)) (by
    intro T e q q' h
    have hpq : (P.product Q).relates (lift (e ≫ p) q) (lift (e ≫ p) q') :=
      (OmegaCat.product_relates ..).mpr
        ⟨by simpa only [lift_fst] using P.refl (e ≫ p), by simpa only [lift_snd] using h⟩
    have hw := value_mono σ (e ≫ w) hpq
    simpa only [value, OmegaCat.evalAt, comp_lift_assoc, comp_lift, lift_fst, lift_snd_assoc,
      Category.assoc] using hw)

theorem value_sliceFst {P Q : OmegaCat ρ} (w : Γ ⟶ (obj σ (P.product Q)).carrier)
    (p : Γ ⟶ P.carrier) (e : Δ ⟶ Γ) (q : Δ ⟶ Q.carrier) :
    value σ (e ≫ sliceFst σ w p) q = value σ (e ≫ w) (lift (e ≫ p) q) := by
  rw [sliceFst, value_encode]
  simp only [value, OmegaCat.evalAt, comp_lift_assoc, comp_lift, lift_fst, lift_snd_assoc,
    Category.assoc]

theorem comp_sliceFst {P Q : OmegaCat ρ} (w : Γ ⟶ (obj σ (P.product Q)).carrier)
    (p : Γ ⟶ P.carrier) (e : Δ ⟶ Γ) :
    e ≫ sliceFst σ w p = sliceFst σ (e ≫ w) (e ≫ p) := by
  apply SemidecidableUpper.ext
  intro T d q
  rw [← Category.assoc, value_sliceFst, value_sliceFst]
  simp only [Category.assoc]

/-- The pairing is monotone in the predicate. -/
theorem pairing_mono_left (P : OmegaCat ρ) {u u' : Γ ⟶ (obj σ P).carrier}
    (I : Γ ⟶ (Ideal.obj P).carrier)
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      Truth.Holds ρ (value σ (e ≫ u) p) → Truth.Holds ρ (value σ (e ≫ u') p)) :
    (Truth.obj ρ).relates (lift u I ≫ pairing σ P) (lift u' I ≫ pairing σ P) := by
  apply (Truth.relates_iff ρ _ _).mpr
  intro T d hI
  rw [comp_lift_pairing, holds_pairing] at hI ⊢
  exact hI.map fun S e ⟨p, hp, hu⟩ => ⟨p, hp, by
    simpa only [Category.assoc] using h (e ≫ d) p (by simpa only [Category.assoc] using hu)⟩

end SemidecidableUpper

namespace Admitted

open SemidecidableUpper

variable (σ : Subobject Ω)

private theorem comp_productIdeal {P Q : OmegaCat ρ} (e : Δ ⟶ Γ) (I : Γ ⟶ (Ideal.obj P).carrier)
    (J : Γ ⟶ (Ideal.obj Q).carrier) :
    e ≫ lift I J ≫ Ideal.productIdeal P Q = lift (e ≫ I) (e ≫ J) ≫ Ideal.productIdeal P Q := by
  rw [← Category.assoc, comp_lift]

private theorem partial_factors {P Q : OmegaCat ρ}
    (w : Γ ⟶ (SemidecidableUpper.obj σ (P.product Q)).carrier)
    {J : Γ ⟶ (Ideal.obj Q).carrier} (hJ : (locus σ Q).Factors J) :
    σ.Factors (lift (sliceFst σ (snd P.carrier Γ ≫ w) (fst P.carrier Γ)) (snd P.carrier Γ ≫ J) ≫
      pairing σ Q) :=
  (factors_iff σ Q J).mp hJ (snd P.carrier Γ) _

/-- `p ↦ χ_J(w(p, −))`, a semidecidable upper predicate of `P` when `J` is admitted. -/
def partialPairing {P Q : OmegaCat ρ} (w : Γ ⟶ (SemidecidableUpper.obj σ (P.product Q)).carrier)
    {J : Γ ⟶ (Ideal.obj Q).carrier} (hJ : (locus σ Q).Factors J) :
    Γ ⟶ (SemidecidableUpper.obj σ P).carrier :=
  encode σ P (σ.factorThru _ (partial_factors σ w hJ)) (by
    intro T e p q h
    simp only [Subobject.factorThru_arrow, comp_lift_pairing, lift_snd_assoc, comp_sliceFst,
      lift_fst]
    apply pairing_mono_left
    intro U d y hy
    rw [value_sliceFst] at hy ⊢
    refine upper σ _ ?_ hy
    exact (OmegaCat.product_relates ..).mpr
      ⟨by simpa only [lift_fst, Category.assoc] using P.reindex d h,
        by simpa only [lift_snd] using Q.refl y⟩)

theorem value_partialPairing {P Q : OmegaCat ρ}
    (w : Γ ⟶ (SemidecidableUpper.obj σ (P.product Q)).carrier) {J : Γ ⟶ (Ideal.obj Q).carrier}
    (hJ : (locus σ Q).Factors J) (e : Δ ⟶ Γ) (p : Δ ⟶ P.carrier) :
    value σ (e ≫ partialPairing σ w hJ) p = lift (sliceFst σ (e ≫ w) p) (e ≫ J) ≫ pairing σ Q := by
  rw [partialPairing, value_encode]
  simp only [Subobject.factorThru_arrow, comp_lift_pairing, lift_snd_assoc, comp_sliceFst,
    lift_fst]

/-- Lemma 12.1: `χ_{I×J}(w) = χ_I(p ↦ χ_J(w(p, −)))`. -/
theorem pairing_product {P Q : OmegaCat ρ}
    (w : Γ ⟶ (SemidecidableUpper.obj σ (P.product Q)).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) {J : Γ ⟶ (Ideal.obj Q).carrier}
    (hJ : (locus σ Q).Factors J) :
    lift w (lift I J ≫ Ideal.productIdeal P Q) ≫ pairing σ (P.product Q) =
      lift (partialPairing σ w hJ) I ≫ pairing σ P := by
  apply Truth.ext
  intro T d
  rw [comp_lift_pairing, comp_lift_pairing, holds_pairing, holds_pairing]
  constructor
  · rintro ⟨S, k, hk, x, hx, hw⟩
    rw [comp_productIdeal, comp_productIdeal, Ideal.mem_productIdeal] at hx
    have hx' := hx
    refine ⟨S, k, hk, x ≫ fst _ _, by simpa only [Category.assoc] using hx'.1, ?_⟩
    rw [← Category.assoc, value_partialPairing, holds_pairing]
    refine Locally.here ⟨x ≫ snd _ _, by simpa only [Category.id_comp, Category.assoc]
      using hx'.2, ?_⟩
    rw [value_sliceFst]
    simpa only [Category.id_comp, lift_comp_fst_snd, Category.assoc] using hw
  · rintro ⟨S, k, hk, p, hp, hv⟩
    rw [← Category.assoc, value_partialPairing, holds_pairing] at hv
    obtain ⟨S', j, hj, q, hq, hw⟩ := hv
    rw [value_sliceFst] at hw
    refine ⟨S', j ≫ k, inferInstance, lift (j ≫ p) q, ?_, by simpa only [Category.assoc] using hw⟩
    rw [comp_productIdeal, comp_productIdeal, Ideal.mem_productIdeal, lift_fst, lift_snd]
    exact ⟨by simpa only [Category.assoc] using Ideal.mem_reindex P hp j,
      by simpa only [Category.assoc] using hq⟩

/-- Lemma 12.1: products of admitted ideals are admitted. -/
theorem hasProducts : (submonad ρ σ).HasProducts := by
  intro P Q Γ I J
  change (locus σ (P.product Q)).Factors
    (lift (I ≫ (locus σ P).arrow) (J ≫ (locus σ Q).arrow) ≫ Ideal.productIdeal P Q)
  apply (factors_iff σ _ _).mpr
  intro T e w
  have hJ : (locus σ Q).Factors (e ≫ J ≫ (locus σ Q).arrow) := by
    rw [← Category.assoc]
    exact Subobject.factors_comp_arrow _
  rw [← Category.assoc e, comp_lift, pairing_product σ w _ hJ]
  exact (factors_iff σ P _).mp (Subobject.factors_comp_arrow I) e _

/-- Lemma 12.1: `JΣ (P × Q) ≅ JΣ P × JΣ Q`, sending `(I, J)` to `I × J`. -/
abbrev productIso (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (P Q : OmegaCat ρ) :
    (submonad ρ σ).obj (P.product Q) ≅ ((submonad ρ σ).obj P).product ((submonad ρ σ).obj Q) :=
  IdealSubmonad.productIso (hasProducts σ) P Q

/-- Lemma 12.1, nullary case: the unique ideal of `1` is admitted, `JΣ 1 ≅ 1`. -/
abbrev unitIso (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) :
    (submonad ρ σ).obj (OmegaCat.unitCategory ρ) ≅ OmegaCat.unitCategory ρ :=
  (submonad ρ σ).unitIso

end Admitted

end EffectiveDomainTheory
