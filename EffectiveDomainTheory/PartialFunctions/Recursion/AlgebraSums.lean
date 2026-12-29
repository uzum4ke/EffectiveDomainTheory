import EffectiveDomainTheory.PartialFunctions.Recursion.FiniteReturns
import EffectiveDomainTheory.DomainTheory.SubmonadAlgebras
import EffectiveDomainTheory.DomainTheory.AdmittedIdeals
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Disjoint sums of computational algebras (§34.2, Lemma 34.7)

The disjoint sum `P + Q` of two internal posets has the order of `P` on the left summand, the
order of `Q` on the right one, and no relations between them (`OmegaCat.sum`). We describe it by
the property of its injections (`OmegaCat.IsDisjointSum`), which makes it a coproduct of internal
posets (`OmegaCat.IsDisjointSum.isColimit`).

* **An ideal of `P + Q` lies in one summand.** An inhabited directed ideal cannot meet both
  summands, because a common upper bound would belong to both. Inhabitedness gives locally one
  summand, and the choice descends. The restriction of the ideal to its summand is an ideal
  (`IdealSubmonad.exists_restrict`).
* **Admission.** A semidecidable upper predicate on a summand is extended by false
  (`SemidecidableUpper.exists_extend`), so an ideal of a summand is admitted there when it is
  admitted in the sum (`Admitted.reflectsSummands`). Conversely predicates restrict.
* **Lemma 34.7.** So `JΣ P → JΣ (P + Q) ← JΣ Q` is again a disjoint sum
  (`IdealSubmonad.map_isDisjointSum`), which is the isomorphism `JΣ (P + Q) ≅ JΣ P + JΣ Q`
  (`Admitted.sumIso`). It is natural (`sumIso_natural`) and commutes with the unit
  (`sumIso_unit`) and the multiplication (`sumIso_mult`). An ideal of the empty poset is
  inhabited, so `JΣ 0 ≅ 0` (`Admitted.emptyIso`), with the same compatibilities.
* **Coproducts of algebras.** The sum of two algebras is the sum of the underlying posets with
  structure map `[ι a, ι b]` on `JΣ A + JΣ B` (`Admitted.sumAlgebra`). It is a coproduct in `AΣ`
  (`Admitted.sumAlgebraIsColimit`), the empty poset carries the initial algebra
  (`Admitted.emptyAlgebraIsInitial`), and the forgetful functor to internal preorders creates both
  (`Admitted.createsBinaryCoproducts`, `Admitted.createsInitial`). PosetSums restricts the lemma to
  internal posets.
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
variable {S T U V W Γ Δ : C}

/-! ## Disjoint sums of internal posets -/

namespace OmegaCat

variable {P Q R P' Q' M M' : OmegaCat ρ}

/-- `i : P → M` and `j : Q → M` exhibit `M` as the disjoint sum of `P` and `Q`: the carrier is
the disjoint union, each summand has its own order, and there are no other relations. -/
structure IsDisjointSum (i : P ⟶ M) (j : Q ⟶ M) : Prop where
  union : FiniteSums.IsDisjointUnion ρ i.arrow j.arrow
  left_full : ∀ ⦃T : C⦄ {a b : T ⟶ P.carrier},
    M.relates (a ≫ i.arrow) (b ≫ i.arrow) → P.relates a b
  right_full : ∀ ⦃T : C⦄ {a b : T ⟶ Q.carrier},
    M.relates (a ≫ j.arrow) (b ≫ j.arrow) → Q.relates a b
  left_right : ∀ ⦃T : C⦄ {a : T ⟶ P.carrier} {b : T ⟶ Q.carrier},
    M.relates (a ≫ i.arrow) (b ≫ j.arrow) → Truth.Degenerate ρ T
  right_left : ∀ ⦃T : C⦄ {b : T ⟶ Q.carrier} {a : T ⟶ P.carrier},
    M.relates (b ≫ j.arrow) (a ≫ i.arrow) → Truth.Degenerate ρ T

namespace IsDisjointSum

variable {i : P ⟶ M} {j : Q ⟶ M}

omit [MonoidalClosed C] in
theorem symm (h : IsDisjointSum i j) : IsDisjointSum j i where
  union := h.union.symm
  left_full := h.right_full
  right_full := h.left_full
  left_right := h.right_left
  right_left := h.left_right

omit [MonoidalClosed C] in
theorem left_iff (h : IsDisjointSum i j) {a b : T ⟶ P.carrier} :
    M.relates (a ≫ i.arrow) (b ≫ i.arrow) ↔ P.relates a b :=
  ⟨fun k => h.left_full k, fun k => i.map_rel k⟩

/-- An element above one of the left summand lies in the left summand. -/
theorem exists_left_of_ge (h : IsDisjointSum i j) {a : T ⟶ P.carrier} {z : T ⟶ M.carrier}
    (k : M.relates (a ≫ i.arrow) z) : ∃ c : T ⟶ P.carrier, c ≫ i.arrow = z := by
  have := h.union.mono_left
  refine (Subobject.mk_factors_iff i.arrow z).mp (h.union.cases z
    (fun U e x hx => ?_) (fun U e y hy => ?_))
  · rw [hx]
    exact (Subobject.mk_factors_iff i.arrow _).mpr ⟨x, rfl⟩
  · have k' := M.reindex e k
    rw [hy, ← Category.assoc] at k'
    exact (h.left_right k').factors _ _

/-- An element below one of the left summand lies in the left summand. -/
theorem exists_left_of_le (h : IsDisjointSum i j) {a : T ⟶ P.carrier} {z : T ⟶ M.carrier}
    (k : M.relates z (a ≫ i.arrow)) : ∃ c : T ⟶ P.carrier, c ≫ i.arrow = z := by
  have := h.union.mono_left
  refine (Subobject.mk_factors_iff i.arrow z).mp (h.union.cases z
    (fun U e x hx => ?_) (fun U e y hy => ?_))
  · rw [hx]
    exact (Subobject.mk_factors_iff i.arrow _).mpr ⟨x, rfl⟩
  · have k' := M.reindex e k
    rw [hy, ← Category.assoc] at k'
    exact (h.right_left k').factors _ _

/-- A map out of the sum which is monotone on both summands is monotone. -/
theorem desc_monotone (h : IsDisjointSum i j) (f : P ⟶ R) (g : Q ⟶ R)
    {k : M.carrier ⟶ R.carrier} (h₁ : i.arrow ≫ k = f.arrow) (h₂ : j.arrow ≫ k = g.arrow)
    {x y : T ⟶ M.carrier} (hxy : M.relates x y) : R.relates (x ≫ k) (y ≫ k) := by
  refine h.union.cases x (fun U e a ha => ?_) (fun U e b hb => ?_)
  · have k' := M.reindex e hxy
    rw [ha] at k'
    obtain ⟨c, hc⟩ := h.exists_left_of_ge k'
    rw [← hc] at k'
    rw [comp_lift, ← Category.assoc, ← Category.assoc, ha, ← hc, Category.assoc, Category.assoc,
      h₁]
    exact f.map_rel (h.left_full k')
  · have k' := M.reindex e hxy
    rw [hb] at k'
    obtain ⟨c, hc⟩ := h.symm.exists_left_of_ge k'
    rw [← hc] at k'
    rw [comp_lift, ← Category.assoc, ← Category.assoc, hb, ← hc, Category.assoc, Category.assoc,
      h₂]
    exact g.map_rel (h.right_full k')

theorem exists_desc (h : IsDisjointSum i j) (f : P ⟶ R) (g : Q ⟶ R) :
    ∃ k : M ⟶ R, i ≫ k = f ∧ j ≫ k = g := by
  obtain ⟨k, h₁, h₂⟩ := h.union.exists_desc f.arrow g.arrow
  exact ⟨OmegaFunctor.ofArrow k (fun _ _ _ hxy => h.desc_monotone f g h₁ h₂ hxy),
    OmegaFunctor.ext h₁, OmegaFunctor.ext h₂⟩

theorem hom_ext (h : IsDisjointSum i j) {f g : M ⟶ R} (h₁ : i ≫ f = i ≫ g)
    (h₂ : j ≫ f = j ≫ g) : f = g :=
  OmegaFunctor.ext (h.union.hom_ext (congrArg OmegaFunctor.arrow h₁)
    (congrArg OmegaFunctor.arrow h₂))

/-- **A disjoint sum is a coproduct of internal posets.** -/
def isColimit (h : IsDisjointSum i j) : IsColimit (BinaryCofan.mk i j) :=
  BinaryCofan.isColimitMk (fun s => (h.exists_desc s.inl s.inr).choose)
    (fun s => (h.exists_desc s.inl s.inr).choose_spec.1)
    (fun s => (h.exists_desc s.inl s.inr).choose_spec.2)
    (fun s _ h₁ h₂ => h.hom_ext (h₁.trans (h.exists_desc s.inl s.inr).choose_spec.1.symm)
      (h₂.trans (h.exists_desc s.inl s.inr).choose_spec.2.symm))

omit [MonoidalClosed C] in
/-- Disjoint sums are invariant under isomorphism of the sum. -/
theorem of_iso (h : IsDisjointSum i j) (e : M ≅ M') : IsDisjointSum (i ≫ e.hom) (j ≫ e.hom) := by
  have back : ∀ ⦃T : C⦄ {x y : T ⟶ M.carrier},
      M'.relates (x ≫ e.hom.arrow) (y ≫ e.hom.arrow) → M.relates x y := by
    intro T x y k
    have k' := e.inv.map_rel k
    have he : e.hom.arrow ≫ e.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow e.hom_inv_id
    rwa [Category.assoc, Category.assoc, he, Category.comp_id, Category.comp_id] at k'
  have he₁ : e.hom.arrow ≫ e.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow e.hom_inv_id
  have he₂ : e.inv.arrow ≫ e.hom.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow e.inv_hom_id
  refine ⟨h.union.of_iso ⟨e.hom.arrow, e.inv.arrow, he₁, he₂⟩, ?_, ?_, ?_, ?_⟩
  · intro T a b k
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, ← Category.assoc] at k
    exact h.left_full (back k)
  · intro T a b k
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, ← Category.assoc] at k
    exact h.right_full (back k)
  · intro T a b k
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp, ← Category.assoc,
      ← Category.assoc] at k
    exact h.left_right (back k)
  · intro T a b k
    rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp, ← Category.assoc,
      ← Category.assoc] at k
    exact h.right_left (back k)

/-- A disjoint sum of separated posets is separated. -/
theorem separated (h : IsDisjointSum i j) (hP : P.IsSeparated) (hQ : Q.IsSeparated) :
    M.IsSeparated := by
  intro T x y hxy hyx
  refine h.union.hom_ext_cases x (fun U e a ha => ?_) (fun U e b hb => ?_)
  · have k₁ := M.reindex e hxy
    have k₂ := M.reindex e hyx
    rw [ha] at k₁ k₂
    obtain ⟨c, hc⟩ := h.exists_left_of_ge k₁
    rw [← hc] at k₁ k₂
    rw [ha, ← hc, hP (h.left_full k₁) (h.left_full k₂)]
  · have k₁ := M.reindex e hxy
    have k₂ := M.reindex e hyx
    rw [hb] at k₁ k₂
    obtain ⟨c, hc⟩ := h.symm.exists_left_of_ge k₁
    rw [← hc] at k₁ k₂
    rw [hb, ← hc, hQ (h.right_full k₁) (h.right_full k₂)]

end IsDisjointSum

/-- A poset with degenerate carrier is initial. -/
def isInitialOfDegenerate (h : Truth.Degenerate ρ P.carrier) : IsInitial P :=
  IsInitial.ofUniqueHom
    (fun R => OmegaFunctor.ofArrow (FiniteSums.exists_hom_of_degenerate h R.carrier).some
      (fun _ x _ _ => (h.comp x).factors _ _))
    (fun _ _ => OmegaFunctor.ext (FiniteSums.eq_of_degenerate h _ _))

/-! ### The sum of two internal posets -/

section Sum

variable [HasFiniteCoproducts C] (P Q R)

/-- The order of `P + Q` as a truth value: that of `P` on pairs in `P`, that of `Q` on pairs in
`Q`, and false on mixed pairs. -/
def sumHom : (P.carrier ⨿ Q.carrier) ⊗ (P.carrier ⨿ Q.carrier) ⟶ Ω :=
  FiniteReturns.casesOn
    (lift (snd _ _) (fst _ _) ≫
      FiniteReturns.casesOn (lift (snd _ _) (fst _ _) ≫ P.hom) (toUnit _ ≫ Truth.bot ρ))
    (lift (snd _ _) (fst _ _) ≫
      FiniteReturns.casesOn (toUnit _ ≫ Truth.bot ρ) (lift (snd _ _) (fst _ _) ≫ Q.hom))

variable {P Q R}

open FiniteReturns in
theorem sumHom_inl_inl (a b : T ⟶ P.carrier) :
    lift (a ≫ coprod.inl) (b ≫ coprod.inl) ≫ sumHom P Q = lift a b ≫ P.hom := by
  rw [sumHom, lift_inl_casesOn, comp_lift_assoc, lift_snd, lift_fst, lift_inl_casesOn,
    comp_lift_assoc, lift_snd, lift_fst]

open FiniteReturns in
theorem sumHom_inr_inl (a : T ⟶ Q.carrier) (b : T ⟶ P.carrier) :
    lift (a ≫ coprod.inr) (b ≫ coprod.inl) ≫ sumHom P Q = toUnit T ≫ Truth.bot ρ := by
  rw [sumHom, lift_inl_casesOn, comp_lift_assoc, lift_snd, lift_fst, lift_inr_casesOn,
    comp_toUnit_assoc]

open FiniteReturns in
theorem sumHom_inl_inr (a : T ⟶ P.carrier) (b : T ⟶ Q.carrier) :
    lift (a ≫ coprod.inl) (b ≫ coprod.inr) ≫ sumHom P Q = toUnit T ≫ Truth.bot ρ := by
  rw [sumHom, lift_inr_casesOn, comp_lift_assoc, lift_snd, lift_fst, lift_inl_casesOn,
    comp_toUnit_assoc]

open FiniteReturns in
theorem sumHom_inr_inr (a b : T ⟶ Q.carrier) :
    lift (a ≫ coprod.inr) (b ≫ coprod.inr) ≫ sumHom P Q = lift a b ≫ Q.hom := by
  rw [sumHom, lift_inr_casesOn, comp_lift_assoc, lift_snd, lift_fst, lift_inr_casesOn,
    comp_lift_assoc, lift_snd, lift_fst]

variable (P Q) in
/-- The order relation of the sum. -/
abbrev sumMatrix : Subobject ((P.carrier ⨿ Q.carrier) ⊗ (P.carrier ⨿ Q.carrier)) :=
  ρ.homEquiv (sumHom P Q)

theorem sumMatrix_inl_inl (a b : T ⟶ P.carrier) :
    (sumMatrix P Q).Factors (lift (a ≫ coprod.inl) (b ≫ coprod.inl)) ↔ P.relates a b := by
  rw [← Truth.holds_comp, sumHom_inl_inl, Truth.holds_comp]

theorem sumMatrix_inr_inr (a b : T ⟶ Q.carrier) :
    (sumMatrix P Q).Factors (lift (a ≫ coprod.inr) (b ≫ coprod.inr)) ↔ Q.relates a b := by
  rw [← Truth.holds_comp, sumHom_inr_inr, Truth.holds_comp]

theorem sumMatrix_inl_inr (a : T ⟶ P.carrier) (b : T ⟶ Q.carrier) :
    (sumMatrix P Q).Factors (lift (a ≫ coprod.inl) (b ≫ coprod.inr)) ↔
      Truth.Degenerate ρ T := by
  rw [← Truth.holds_comp, sumHom_inl_inr, Truth.holds_bot]

theorem sumMatrix_inr_inl (a : T ⟶ Q.carrier) (b : T ⟶ P.carrier) :
    (sumMatrix P Q).Factors (lift (a ≫ coprod.inr) (b ≫ coprod.inl)) ↔
      Truth.Degenerate ρ T := by
  rw [← Truth.holds_comp, sumHom_inr_inl, Truth.holds_bot]

theorem sumMatrix_refl (x : T ⟶ P.carrier ⨿ Q.carrier) : (sumMatrix P Q).Factors (lift x x) :=
  (FiniteSums.coprod_isDisjointUnion ρ P.carrier Q.carrier).cases x
    (fun _ e a ha => by
      rw [comp_lift, ha]
      exact (sumMatrix_inl_inl a a).mpr (P.refl a))
    (fun _ e b hb => by
      rw [comp_lift, hb]
      exact (sumMatrix_inr_inr b b).mpr (Q.refl b))

theorem sumMatrix_trans {x y z : T ⟶ P.carrier ⨿ Q.carrier}
    (h : (sumMatrix P Q).Factors (lift x y)) (k : (sumMatrix P Q).Factors (lift y z)) :
    (sumMatrix P Q).Factors (lift x z) := by
  have hU := FiniteSums.coprod_isDisjointUnion ρ P.carrier Q.carrier
  refine hU.cases x (fun U e a ha => hU.cases (e ≫ y) (fun V d b hb => hU.cases (d ≫ e ≫ z)
      (fun V' d' c hc => ?_) (fun V' d' c hc => ?_)) (fun V d b hb => ?_))
    (fun U e a ha => hU.cases (e ≫ y) (fun V d b hb => ?_) (fun V d b hb => hU.cases
      (d ≫ e ≫ z) (fun V' d' c hc => ?_) (fun V' d' c hc => ?_)))
  all_goals
    have h₁ := holds_precomp h e
    have k₁ := holds_precomp k e
    rw [comp_lift, ha] at h₁
    rw [comp_lift] at k₁ ⊢
    have h₂ := holds_precomp h₁ d
    have k₂ := holds_precomp k₁ d
    rw [comp_lift, hb, ← Category.assoc] at h₂
    rw [comp_lift, hb] at k₂
    rw [comp_lift, ha, ← Category.assoc d a]
  · have h₃ := holds_precomp h₂ d'
    have k₃ := holds_precomp k₂ d'
    rw [comp_lift, ← Category.assoc d' (d ≫ a), ← Category.assoc d' b, sumMatrix_inl_inl] at h₃
    rw [comp_lift, hc, ← Category.assoc d' b, sumMatrix_inl_inl] at k₃
    rw [comp_lift, hc, ← Category.assoc d' (d ≫ a), sumMatrix_inl_inl]
    exact P.trans h₃ k₃
  · have k₃ := holds_precomp k₂ d'
    rw [comp_lift, hc, ← Category.assoc, sumMatrix_inl_inr] at k₃
    exact k₃.factors _ _
  · exact ((sumMatrix_inl_inr _ _).mp h₂).factors _ _
  · exact ((sumMatrix_inr_inl _ _).mp h₂).factors _ _
  · have k₃ := holds_precomp k₂ d'
    rw [comp_lift, hc, ← Category.assoc, sumMatrix_inr_inl] at k₃
    exact k₃.factors _ _
  · have h₃ := holds_precomp h₂ d'
    have k₃ := holds_precomp k₂ d'
    rw [comp_lift, ← Category.assoc d' (d ≫ a), ← Category.assoc d' b, sumMatrix_inr_inr] at h₃
    rw [comp_lift, hc, ← Category.assoc d' b, sumMatrix_inr_inr] at k₃
    rw [comp_lift, hc, ← Category.assoc d' (d ≫ a), sumMatrix_inr_inr]
    exact Q.trans h₃ k₃

variable (P Q)

/-- **The disjoint sum `P + Q` of internal posets.** -/
abbrev sum : OmegaCat ρ :=
  ofMatrix (sumMatrix P Q) (fun _ x => sumMatrix_refl x) (fun _ _ _ _ h k => sumMatrix_trans h k)

theorem sum_relates_iff (x y : T ⟶ P.carrier ⨿ Q.carrier) :
    (sum P Q).relates x y ↔ (sumMatrix P Q).Factors (lift x y) := by
  change (sum P Q).matrix.Factors (lift x y) ↔ _
  rw [matrix_ofMatrix]

/-- The left injection `P → P + Q`. -/
def sumInl : P ⟶ sum P Q := OmegaFunctor.ofArrow coprod.inl fun _ _ _ h =>
  (sum_relates_iff P Q _ _).mpr ((sumMatrix_inl_inl _ _).mpr h)

/-- The right injection `Q → P + Q`. -/
def sumInr : Q ⟶ sum P Q := OmegaFunctor.ofArrow coprod.inr fun _ _ _ h =>
  (sum_relates_iff P Q _ _).mpr ((sumMatrix_inr_inr _ _).mpr h)

@[simp] theorem sumInl_arrow : (sumInl P Q).arrow = coprod.inl := rfl

@[simp] theorem sumInr_arrow : (sumInr P Q).arrow = coprod.inr := rfl

theorem sum_isDisjointSum : IsDisjointSum (sumInl P Q) (sumInr P Q) where
  union := FiniteSums.coprod_isDisjointUnion ρ P.carrier Q.carrier
  left_full _ _ _ h := (sumMatrix_inl_inl _ _).mp ((sum_relates_iff P Q _ _).mp h)
  right_full _ _ _ h := (sumMatrix_inr_inr _ _).mp ((sum_relates_iff P Q _ _).mp h)
  left_right _ _ _ h := (sumMatrix_inl_inr _ _).mp ((sum_relates_iff P Q _ _).mp h)
  right_left _ _ _ h := (sumMatrix_inr_inl _ _).mp ((sum_relates_iff P Q _ _).mp h)

variable {P Q}

/-- Copairing out of the sum. -/
def sumDesc (f : P ⟶ R) (g : Q ⟶ R) : sum P Q ⟶ R :=
  OmegaFunctor.ofArrow (coprod.desc f.arrow g.arrow) fun _ _ _ h =>
    (sum_isDisjointSum P Q).desc_monotone f g (coprod.inl_desc _ _) (coprod.inr_desc _ _) h

@[simp] theorem sumDesc_arrow (f : P ⟶ R) (g : Q ⟶ R) :
    (sumDesc f g).arrow = coprod.desc f.arrow g.arrow := rfl

@[reassoc (attr := simp)] theorem sumInl_desc (f : P ⟶ R) (g : Q ⟶ R) :
    sumInl P Q ≫ sumDesc f g = f := OmegaFunctor.ext (coprod.inl_desc _ _)

@[reassoc (attr := simp)] theorem sumInr_desc (f : P ⟶ R) (g : Q ⟶ R) :
    sumInr P Q ≫ sumDesc f g = g := OmegaFunctor.ext (coprod.inr_desc _ _)

theorem sum_hom_ext {f g : sum P Q ⟶ R} (h₁ : sumInl P Q ≫ f = sumInl P Q ≫ g)
    (h₂ : sumInr P Q ≫ f = sumInr P Q ≫ g) : f = g := (sum_isDisjointSum P Q).hom_ext h₁ h₂

/-- The action `f + g` of the sum on monotone maps. -/
def sumMap (f : P ⟶ P') (g : Q ⟶ Q') : sum P Q ⟶ sum P' Q' :=
  sumDesc (f ≫ sumInl P' Q') (g ≫ sumInr P' Q')

@[reassoc (attr := simp)] theorem sumInl_map (f : P ⟶ P') (g : Q ⟶ Q') :
    sumInl P Q ≫ sumMap f g = f ≫ sumInl P' Q' := sumInl_desc _ _

@[reassoc (attr := simp)] theorem sumInr_map (f : P ⟶ P') (g : Q ⟶ Q') :
    sumInr P Q ≫ sumMap f g = g ≫ sumInr P' Q' := sumInr_desc _ _

variable (ρ) in
/-- **The empty internal poset.** -/
abbrev empty : OmegaCat ρ := discrete ρ (⊥_ C)

variable (ρ) in
theorem empty_degenerate : Truth.Degenerate ρ (empty ρ).carrier :=
  FiniteSums.degenerate_of_isInitial initialIsInitial

variable (ρ) in
/-- The empty poset is initial. -/
def emptyIsInitial : IsInitial (empty ρ) := isInitialOfDegenerate (empty_degenerate ρ)

end Sum

end OmegaCat

/-! ## Ideals of a disjoint sum -/

open OmegaCat

namespace IdealSubmonad

variable (D : IdealSubmonad ρ) {P Q M : OmegaCat ρ} {i : P ⟶ M} {j : Q ⟶ M}

/-- A submonad reflects summands when an ideal of a summand is selected as soon as its image in
the sum is selected. -/
def ReflectsSummands : Prop :=
  ∀ ⦃P Q M : OmegaCat ρ⦄ (i : P ⟶ M) (j : Q ⟶ M), IsDisjointSum i j →
    ∀ ⦃T : C⦄ (I : T ⟶ (Ideal.obj P).carrier),
      (D.locus M).Factors (I ≫ (Ideal.completionFunctor.map i).arrow) → (D.locus P).Factors I

variable {D}

/-- Membership in the image of an ideal of the left summand. -/
theorem mem_map_left (h : IsDisjointSum i j) (I : T ⟶ (D.obj P).carrier)
    (a : T ⟶ P.carrier) : D.Mem M (a ≫ i.arrow) (I ≫ (D.map i).arrow) ↔ D.Mem P a I := by
  refine ⟨fun k => ?_, fun k => D.mem_map_of_mem i k⟩
  obtain ⟨U, e, he, p, hp, hr⟩ := (D.mem_map i I _).mp k
  rw [← Category.assoc] at hr
  exact D.mem_reflect e (D.lower (h.left_full hr) hp)

/-- The image of an ideal of the left summand is contained in the left summand. -/
theorem exists_left_of_mem_map (h : IsDisjointSum i j) {I : T ⟶ (D.obj P).carrier}
    {z : T ⟶ M.carrier} (k : D.Mem M z (I ≫ (D.map i).arrow)) :
    ∃ c : T ⟶ P.carrier, c ≫ i.arrow = z := by
  have := h.union.mono_left
  refine (Subobject.mk_factors_iff i.arrow z).mp ((locally_holds_iff _ _).mp
    (((D.mem_map i I z).mp k).map fun U e ⟨p, _, hr⟩ => ?_))
  obtain ⟨c, hc⟩ := h.exists_left_of_le hr
  exact (Subobject.mk_factors_iff i.arrow _).mpr ⟨c, hc⟩

/-- The ideals of the two summands are incomparable in the sum. -/
theorem degenerate_of_map_relates (h : IsDisjointSum i j) {I : T ⟶ (D.obj P).carrier}
    {K : T ⟶ (D.obj Q).carrier}
    (k : (D.obj M).relates (I ≫ (D.map i).arrow) (K ≫ (D.map j).arrow)) :
    Truth.Degenerate ρ T := by
  refine AbstractBasis.degenerate_of_locally
    ((Ideal.inhabited P (I ≫ (D.locus P).arrow)).bind fun U e ⟨p, hp⟩ => ?_)
  have hp' : D.Mem P p (e ≫ I) := by rw [Mem, Category.assoc]; exact hp
  have hm : D.Mem M (p ≫ i.arrow) ((e ≫ K) ≫ (D.map j).arrow) := by
    have k' := (D.obj M).reindex e k
    rw [← Category.assoc, ← Category.assoc] at k'
    exact D.mem_mono k' (D.mem_map_of_mem i hp')
  refine ((D.mem_map j _ _).mp hm).map fun V d ⟨q, _, hr⟩ => ?_
  rw [← Category.assoc] at hr
  exact h.left_right hr

/-- **The restriction of an ideal to its summand.** An ideal of the sum which contains an element
of the left summand is the image of a selected ideal of the left summand. -/
theorem exists_restrict (hD : D.ReflectsSummands) (h : IsDisjointSum i j)
    (I : T ⟶ (D.obj M).carrier) (a₀ : T ⟶ P.carrier) (ha₀ : D.Mem M (a₀ ≫ i.arrow) I) :
    ∃ K : T ⟶ (D.obj P).carrier, K ≫ (D.map i).arrow = I := by
  let J : T ⟶ (Ideal.obj M).carrier := I ≫ (D.locus M).arrow
  -- the trace `{p | i p ∈ I}`
  let F : Subobject (P.carrier ⊗ T) := pull (i.arrow ▷ T) (Family.changeParam (Ideal.family M) J)
  have hF : ∀ {U : C} (p : U ⟶ P.carrier) (t : U ⟶ T),
      Family.Holds F p t ↔ Ideal.Mem M (p ≫ i.arrow) (t ≫ J) := by
    intro U p t
    change F.Factors (lift p t) ↔ _
    rw [holds_pull, lift_whiskerRight]
    exact Family.holds_changeParam _ _ _ _
  have hI : Ideal.IsIdeal P F :=
    { lower := fun t a b hab hb => (hF a t).mpr (Ideal.lower M (i.map_rel hab) ((hF b t).mp hb))
      inhabited := fun t => Locally.here ⟨t ≫ a₀, (hF _ _).mpr (by
        rw [Category.id_comp, Category.assoc]
        exact Ideal.mem_reindex M ha₀ t)⟩
      directed := fun {U} t a b ha hb =>
        (Ideal.directed M ((hF a t).mp ha) ((hF b t).mp hb)).map fun V e ⟨z, hz, h₁, h₂⟩ => by
          rw [← Category.assoc] at h₁ h₂
          obtain ⟨c, rfl⟩ := h.exists_left_of_ge h₁
          exact ⟨c, (hF _ _).mpr (by rwa [Category.assoc]), h.left_full h₁, h.left_full h₂⟩ }
  let K : T ⟶ (Ideal.obj P).carrier := Ideal.encode P F hI
  have hK : ∀ {U : C} (e : U ⟶ T) (p : U ⟶ P.carrier),
      Ideal.Mem P p (e ≫ K) ↔ Ideal.Mem M (p ≫ i.arrow) (e ≫ J) := by
    intro U e p
    rw [Ideal.mem_encode, hF]
  have eq : K ≫ (Ideal.completionFunctor.map i).arrow = J := by
    refine Ideal.ext M fun U e z => ?_
    rw [← Category.assoc, Ideal.mem_lowerImage]
    constructor
    · rintro ⟨V, d, hd, p, hp, hr⟩
      rw [← Category.assoc, hK, Category.assoc] at hp
      exact Ideal.mem_reflect M d (Ideal.lower M hr hp)
    · intro hz
      refine (Ideal.directed M hz (Ideal.mem_reindex M ha₀ e)).map fun V d ⟨w, hw, h₁, h₂⟩ => ?_
      rw [← Category.assoc, ← Category.assoc] at h₂
      obtain ⟨c, rfl⟩ := h.exists_left_of_ge h₂
      exact ⟨c, by rw [← Category.assoc, hK, Category.assoc]; exact hw, h₁⟩
  refine ⟨D.restrict K (hD i j h K (by rw [eq]; exact D.factors M I)), ?_⟩
  apply (cancel_mono (D.locus M).arrow).mp
  have e₁ : (D.map i).arrow ≫ (D.locus M).arrow =
      (D.locus P).arrow ≫ (Ideal.completionFunctor.map i).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl i)
  rw [Category.assoc, e₁, D.restrict_arrow_assoc, eq]

/-- **Lemma 34.7, for a disjoint sum**: the selected ideals of `P + Q` are the disjoint sum of the
selected ideals of `P` and those of `Q`. -/
theorem map_isDisjointSum (hD : D.ReflectsSummands) (h : IsDisjointSum i j) :
    IsDisjointSum (D.map i) (D.map j) := by
  have full : ∀ {P Q : OmegaCat ρ} {i : P ⟶ M} {j : Q ⟶ M}, IsDisjointSum i j → ∀ ⦃T : C⦄
      {a b : T ⟶ (D.obj P).carrier},
      (D.obj M).relates (a ≫ (D.map i).arrow) (b ≫ (D.map i).arrow) →
        (D.obj P).relates a b := by
    intro P Q i j h T a b k
    refine (D.relates_iff P a b).mpr fun U e p hp => ?_
    have k' := (D.obj M).reindex e k
    rw [← Category.assoc, ← Category.assoc] at k'
    exact (mem_map_left h _ _).mp (D.mem_mono k' ((mem_map_left h _ _).mpr hp))
  have mono : ∀ {P Q : OmegaCat ρ} {i : P ⟶ M} {j : Q ⟶ M}, IsDisjointSum i j →
      Mono (D.map i).arrow := fun {P Q i j} h => ⟨fun a b k => D.separated P
        (full h (by rw [k]; exact (D.obj M).refl _)) (full h (by rw [k]; exact (D.obj M).refl _))⟩
  refine ⟨⟨mono h, mono h.symm, fun T a b k => ?_, fun R h₁ h₂ => ?_⟩, full h, full h.symm,
    fun T a b k => degenerate_of_map_relates h k, fun T a b k => degenerate_of_map_relates h.symm k⟩
  · exact degenerate_of_map_relates h (by rw [k]; exact (D.obj M).refl _)
  · -- inhabitedness gives locally one summand
    refine eq_top_iff.mpr (le_iff_holds.mpr fun T I _ => (locally_holds_iff _ _).mp
      ((Ideal.inhabited M (I ≫ (D.locus M).arrow)).map fun U e ⟨z, hz⟩ => ?_))
    have step : ∀ {P Q : OmegaCat ρ} {i : P ⟶ M} {j : Q ⟶ M}, IsDisjointSum i j →
        R.Factors (D.map i).arrow → ∀ ⦃V : C⦄ (d : V ⟶ U) (a : V ⟶ P.carrier),
          d ≫ z = a ≫ i.arrow → R.Factors (d ≫ e ≫ I) := by
      intro P Q i j h hR V d a ha
      have hm : D.Mem M (a ≫ i.arrow) (d ≫ e ≫ I) := by
        rw [← ha]
        refine D.mem_reindex (I := e ≫ I) ?_ d
        rw [Mem, Category.assoc]
        exact hz
      obtain ⟨K, hK⟩ := exists_restrict hD h _ a hm
      rw [← hK]
      exact holds_precomp hR K
    exact h.union.cases z (step h h₁) (step h.symm h₂)

/-- The selected ideals of a poset with degenerate carrier have degenerate carrier. -/
theorem obj_degenerate (h : Truth.Degenerate ρ P.carrier) :
    Truth.Degenerate ρ (D.obj P).carrier :=
  AbstractBasis.degenerate_of_locally
    ((Ideal.inhabited P (D.locus P).arrow).map fun _ _ ⟨a, _⟩ => h.comp a)

end IdealSubmonad

/-! ## Admission in a summand -/

namespace SemidecidableUpper

variable {P Q M : OmegaCat ρ} {i : P ⟶ M} {j : Q ⟶ M}

/-- **Extension by false**: a semidecidable upper predicate on a summand extends to the sum. -/
theorem exists_extend (hb : σ.Factors (Truth.bot ρ)) (h : IsDisjointSum i j)
    (w : T ⟶ (obj σ P).carrier) : ∃ w' : T ⟶ (obj σ M).carrier, comap σ i w' = w := by
  have hU := h.union.of_isPullback (firstProjection_pullback T i.arrow)
    (firstProjection_pullback T j.arrow)
  -- the values of `w`, as a family over `P`
  have hv : σ.Factors (value σ (snd P.carrier T ≫ w) (fst P.carrier T)) :=
    Subobject.factors_comp_arrow _
  let g₀ : P.carrier ⊗ T ⟶ (σ : C) := σ.factorThru _ hv
  let g₁ : Q.carrier ⊗ T ⟶ (σ : C) := toUnit _ ≫ σ.factorThru _ hb
  obtain ⟨g, h₁, h₂⟩ := hU.exists_desc g₀ g₁
  have v₁ : ∀ {U : C} (p : U ⟶ P.carrier) (t : U ⟶ T),
      lift (p ≫ i.arrow) t ≫ g ≫ σ.arrow = value σ (t ≫ w) p := by
    intro U p t
    rw [← lift_whiskerRight, Category.assoc, ← Category.assoc (i.arrow ▷ T), h₁,
      Subobject.factorThru_arrow, comp_value, lift_snd_assoc, lift_fst]
  have v₂ : ∀ {U : C} (q : U ⟶ Q.carrier) (t : U ⟶ T),
      lift (q ≫ j.arrow) t ≫ g ≫ σ.arrow = toUnit U ≫ Truth.bot ρ := by
    intro U q t
    rw [← lift_whiskerRight, Category.assoc, ← Category.assoc (j.arrow ▷ T), h₂, Category.assoc,
      Subobject.factorThru_arrow, comp_toUnit_assoc]
  have hg : IsMonotoneFamily σ M g := by
    intro U t x y hxy
    refine (Truth.relates_iff ρ _ _).mpr fun V e he => ?_
    rw [comp_lift_assoc] at he ⊢
    have hxy' := M.reindex e hxy
    refine (locally_holds_iff _ _).mp (Locally.here ?_)
    rw [Category.id_comp]
    refine h.union.cases (e ≫ x) (fun W d a ha => ?_) (fun W d b hb' => ?_)
    · have k := M.reindex d hxy'
      rw [ha] at k
      obtain ⟨c, hc⟩ := h.exists_left_of_ge k
      rw [← hc] at k
      have he' := holds_precomp he d
      rw [comp_lift_assoc, ha, v₁] at he'
      rw [comp_lift_assoc, ← hc, v₁]
      exact upper σ _ (h.left_full k) he'
    · have he' := holds_precomp he d
      rw [comp_lift_assoc, hb', v₂] at he'
      exact ((Truth.holds_bot _).mp he').factors _ _
  refine ⟨encode σ M g hg, ext σ fun U e p => ?_⟩
  rw [value_comap, value_encode, v₁]

end SemidecidableUpper

namespace Admitted

/-- **Admission in a summand**: an ideal of a summand which is admitted in the sum is admitted in
the summand. -/
theorem reflectsSummands (hb : σ.Factors (Truth.bot ρ)) :
    (submonad ρ σ).ReflectsSummands := by
  intro P Q M i j h T I hI
  refine (factors_iff σ P I).mpr fun U e w => ?_
  obtain ⟨w', rfl⟩ := SemidecidableUpper.exists_extend hb h w
  have k := (factors_iff σ M _).mp hI e w'
  rwa [← Category.assoc, pairing_lowerImage] at k

/-- The admitted ideals of a disjoint sum are the disjoint sum of the admitted ideals. -/
theorem map_isDisjointSum (hb : σ.Factors (Truth.bot ρ)) {P Q M : OmegaCat ρ} {i : P ⟶ M}
    {j : Q ⟶ M} (h : IsDisjointSum i j) :
    IsDisjointSum ((monad ρ σ).map i) ((monad ρ σ).map j) :=
  IdealSubmonad.map_isDisjointSum (reflectsSummands hb) h

section Sums

variable [HasFiniteCoproducts C] (hb : σ.Factors (Truth.bot ρ)) (P Q : OmegaCat ρ)

include hb in
theorem sum_image :
    IsDisjointSum ((monad ρ σ).map (sumInl P Q)) ((monad ρ σ).map (sumInr P Q)) :=
  map_isDisjointSum hb (sum_isDisjointSum P Q)

/-- **Lemma 34.7**: `JΣ (P + Q) ≅ JΣ P + JΣ Q`. The inverse is the copairing of the images of the
injections. -/
def sumIso : (monad ρ σ).obj (OmegaCat.sum P Q) ≅
    OmegaCat.sum ((monad ρ σ).obj P) ((monad ρ σ).obj Q) where
  hom := ((sum_image hb P Q).exists_desc (sumInl _ _) (sumInr _ _)).choose
  inv := sumDesc ((monad ρ σ).map (sumInl P Q)) ((monad ρ σ).map (sumInr P Q))
  hom_inv_id := (sum_image hb P Q).hom_ext
    (by rw [← Category.assoc, ((sum_image hb P Q).exists_desc _ _).choose_spec.1, sumInl_desc,
      Category.comp_id])
    (by rw [← Category.assoc, ((sum_image hb P Q).exists_desc _ _).choose_spec.2, sumInr_desc,
      Category.comp_id])
  inv_hom_id := sum_hom_ext
    (by rw [sumInl_desc_assoc, ((sum_image hb P Q).exists_desc _ _).choose_spec.1,
      Category.comp_id])
    (by rw [sumInr_desc_assoc, ((sum_image hb P Q).exists_desc _ _).choose_spec.2,
      Category.comp_id])

@[reassoc] theorem map_inl_sumIso :
    (monad ρ σ).map (sumInl P Q) ≫ (sumIso hb P Q).hom = sumInl _ _ :=
  ((sum_image hb P Q).exists_desc _ _).choose_spec.1

@[reassoc] theorem map_inr_sumIso :
    (monad ρ σ).map (sumInr P Q) ≫ (sumIso hb P Q).hom = sumInr _ _ :=
  ((sum_image hb P Q).exists_desc _ _).choose_spec.2

variable {P Q} in
/-- The isomorphism `JΣ (P + Q) ≅ JΣ P + JΣ Q` is natural. -/
theorem sumIso_natural {P' Q' : OmegaCat ρ} (f : P ⟶ P') (g : Q ⟶ Q') :
    (monad ρ σ).map (sumMap f g) ≫ (sumIso hb P' Q').hom =
      (sumIso hb P Q).hom ≫ sumMap ((monad ρ σ).map f) ((monad ρ σ).map g) := by
  refine (sum_image hb P Q).hom_ext ?_ ?_
  · rw [← Functor.map_comp_assoc, sumInl_map, Functor.map_comp_assoc, map_inl_sumIso,
      map_inl_sumIso_assoc, sumInl_map]
  · rw [← Functor.map_comp_assoc, sumInr_map, Functor.map_comp_assoc, map_inr_sumIso,
      map_inr_sumIso_assoc, sumInr_map]

/-- The isomorphism commutes with the unit: `η_{P+Q} = η_P + η_Q`. -/
theorem sumIso_unit : (monad ρ σ).η.app (OmegaCat.sum P Q) ≫ (sumIso hb P Q).hom =
    sumMap ((monad ρ σ).η.app P) ((monad ρ σ).η.app Q) := by
  refine sum_hom_ext ?_ ?_
  · have h := (monad ρ σ).η.naturality (sumInl P Q)
    rw [sumInl_map, ← Category.assoc, ← map_inl_sumIso hb P Q, ← Category.assoc]
    exact congrArg (· ≫ (sumIso hb P Q).hom) h
  · have h := (monad ρ σ).η.naturality (sumInr P Q)
    rw [sumInr_map, ← Category.assoc, ← map_inr_sumIso hb P Q, ← Category.assoc]
    exact congrArg (· ≫ (sumIso hb P Q).hom) h

/-- The isomorphism commutes with the multiplication: `μ_{P+Q} = μ_P + μ_Q`. -/
theorem sumIso_mult : (monad ρ σ).μ.app (OmegaCat.sum P Q) ≫ (sumIso hb P Q).hom =
    (monad ρ σ).map (sumIso hb P Q).hom ≫
      (sumIso hb ((monad ρ σ).obj P) ((monad ρ σ).obj Q)).hom ≫
        sumMap ((monad ρ σ).μ.app P) ((monad ρ σ).μ.app Q) := by
  refine (map_isDisjointSum hb (sum_image hb P Q)).hom_ext ?_ ?_
  · have h := (monad ρ σ).μ.naturality (sumInl P Q)
    rw [← Functor.map_comp_assoc, map_inl_sumIso, map_inl_sumIso_assoc, sumInl_map,
      ← map_inl_sumIso hb P Q, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (sumIso hb P Q).hom) h
  · have h := (monad ρ σ).μ.naturality (sumInr P Q)
    rw [← Functor.map_comp_assoc, map_inr_sumIso, map_inr_sumIso_assoc, sumInr_map,
      ← map_inr_sumIso hb P Q, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (sumIso hb P Q).hom) h

/-! ### The empty poset -/

omit [HasFiniteCoproducts C] in
theorem obj_degenerate {P : OmegaCat ρ} (h : Truth.Degenerate ρ P.carrier) :
    Truth.Degenerate ρ ((monad ρ σ).obj P).carrier :=
  IdealSubmonad.obj_degenerate (D := submonad ρ σ) h

variable (ρ σ) in
/-- **Lemma 34.7**: `JΣ 0 ≅ 0`, because an ideal is inhabited. It commutes with the unit and the
multiplication, because all the objects are initial. -/
def emptyIso : (monad ρ σ).obj (empty ρ) ≅ empty ρ :=
  (isInitialOfDegenerate (obj_degenerate (empty_degenerate ρ))).uniqueUpToIso (emptyIsInitial ρ)

theorem emptyIso_unit : (monad ρ σ).η.app (empty ρ) ≫ (emptyIso ρ σ).hom = 𝟙 _ :=
  (emptyIsInitial ρ).hom_ext _ _

theorem emptyIso_mult : (monad ρ σ).μ.app (empty ρ) ≫ (emptyIso ρ σ).hom =
    (monad ρ σ).map (emptyIso ρ σ).hom ≫ (emptyIso ρ σ).hom := by
  have h₁ : Truth.Degenerate ρ ((monad ρ σ).obj (empty ρ)).carrier :=
    obj_degenerate (P := empty ρ) (empty_degenerate ρ)
  have h₂ : Truth.Degenerate ρ ((monad ρ σ).obj ((monad ρ σ).obj (empty ρ))).carrier :=
    obj_degenerate (P := (monad ρ σ).obj (empty ρ)) h₁
  exact OmegaFunctor.ext (FiniteSums.eq_of_degenerate h₂ _ _)

/-! ### Coproducts of algebras -/

variable (X Y : (monad ρ σ).Algebra)

/-- The structure map `JΣ (A + B) ≅ JΣ A + JΣ B → A + B` of the sum of two algebras. -/
def sumStructure : (monad ρ σ).obj (OmegaCat.sum X.A Y.A) ⟶ OmegaCat.sum X.A Y.A :=
  (sumIso hb X.A Y.A).hom ≫ sumMap X.a Y.a

@[reassoc] theorem map_inl_sumStructure :
    (monad ρ σ).map (sumInl X.A Y.A) ≫ sumStructure hb X Y = X.a ≫ sumInl X.A Y.A := by
  rw [sumStructure, map_inl_sumIso_assoc, sumInl_map]

@[reassoc] theorem map_inr_sumStructure :
    (monad ρ σ).map (sumInr X.A Y.A) ≫ sumStructure hb X Y = Y.a ≫ sumInr X.A Y.A := by
  rw [sumStructure, map_inr_sumIso_assoc, sumInr_map]

/-- **The sum of two algebras**, on the disjoint sum of their posets. -/
def sumAlgebra : (monad ρ σ).Algebra where
  A := OmegaCat.sum X.A Y.A
  a := sumStructure hb X Y
  unit := by
    refine sum_hom_ext ?_ ?_
    · have h := (monad ρ σ).η.naturality (sumInl X.A Y.A)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sumStructure hb X Y) h).trans ?_)
      rw [Category.assoc, map_inl_sumStructure, ← Category.assoc, X.unit]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · have h := (monad ρ σ).η.naturality (sumInr X.A Y.A)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sumStructure hb X Y) h).trans ?_)
      rw [Category.assoc, map_inr_sumStructure, ← Category.assoc, Y.unit]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  assoc := by
    refine (map_isDisjointSum hb (sum_image hb X.A Y.A)).hom_ext ?_ ?_
    · have h := (monad ρ σ).μ.naturality (sumInl X.A Y.A)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sumStructure hb X Y) h).trans ?_)
      rw [Category.assoc, map_inl_sumStructure, ← Category.assoc, X.assoc,
        ← Functor.map_comp_assoc, map_inl_sumStructure, Functor.map_comp_assoc,
        map_inl_sumStructure, Category.assoc]
    · have h := (monad ρ σ).μ.naturality (sumInr X.A Y.A)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sumStructure hb X Y) h).trans ?_)
      rw [Category.assoc, map_inr_sumStructure, ← Category.assoc, Y.assoc,
        ← Functor.map_comp_assoc, map_inr_sumStructure, Functor.map_comp_assoc,
        map_inr_sumStructure, Category.assoc]

/-- The left injection is an algebra morphism. -/
def sumAlgebraInl : X ⟶ sumAlgebra hb X Y where
  f := sumInl X.A Y.A
  h := map_inl_sumStructure hb X Y

/-- The right injection is an algebra morphism. -/
def sumAlgebraInr : Y ⟶ sumAlgebra hb X Y where
  f := sumInr X.A Y.A
  h := map_inr_sumStructure hb X Y

variable {X Y}

/-- The copairing of algebra morphisms. -/
def sumAlgebraDesc {Z : (monad ρ σ).Algebra} (f : X ⟶ Z) (g : Y ⟶ Z) : sumAlgebra hb X Y ⟶ Z where
  f := sumDesc f.f g.f
  h := by
    refine (sum_image hb X.A Y.A).hom_ext ?_ ?_
    · rw [← Functor.map_comp_assoc, sumInl_desc]
      refine f.h.trans ?_
      refine ((map_inl_sumStructure_assoc hb X Y (sumDesc f.f g.f)).trans ?_).symm
      rw [sumInl_desc]
    · rw [← Functor.map_comp_assoc, sumInr_desc]
      refine g.h.trans ?_
      refine ((map_inr_sumStructure_assoc hb X Y (sumDesc f.f g.f)).trans ?_).symm
      rw [sumInr_desc]

variable (X Y)

/-- **Lemma 34.7: the sum of algebras is their coproduct in `AΣ`.** -/
def sumAlgebraIsColimit :
    IsColimit (BinaryCofan.mk (sumAlgebraInl hb X Y) (sumAlgebraInr hb X Y)) :=
  BinaryCofan.isColimitMk (fun s => sumAlgebraDesc hb s.inl s.inr)
    (fun s => Monad.Algebra.Hom.ext (sumInl_desc s.inl.f s.inr.f))
    (fun s => Monad.Algebra.Hom.ext (sumInr_desc s.inl.f s.inr.f))
    (fun s _ h₁ h₂ => Monad.Algebra.Hom.ext (sum_hom_ext
      ((congrArg Monad.Algebra.Hom.f h₁).trans (sumInl_desc s.inl.f s.inr.f).symm)
      ((congrArg Monad.Algebra.Hom.f h₂).trans (sumInr_desc s.inl.f s.inr.f).symm)))

variable (ρ σ) in
/-- The algebra on the empty poset. -/
def emptyAlgebra : (monad ρ σ).Algebra where
  A := empty ρ
  a := (emptyIso ρ σ).hom
  unit := emptyIso_unit
  assoc := emptyIso_mult

variable (ρ σ) in
/-- **The empty poset carries the initial algebra.** -/
def emptyAlgebraIsInitial : IsInitial (emptyAlgebra ρ σ) :=
  IsInitial.ofUniqueHom
    (fun Z => ⟨(emptyIsInitial ρ).to Z.A,
      (isInitialOfDegenerate (obj_degenerate (empty_degenerate ρ))).hom_ext _ _⟩)
    (fun _ _ => Monad.Algebra.Hom.ext ((emptyIsInitial ρ).hom_ext _ _))

include hb in
/-- **`AΣ` has finite coproducts.** -/
theorem algebra_hasFiniteCoproducts : HasFiniteCoproducts (monad ρ σ).Algebra := by
  have : HasInitial (monad ρ σ).Algebra := (emptyAlgebraIsInitial ρ σ).hasInitial
  have : ∀ X Y : (monad ρ σ).Algebra, HasColimit (pair X Y) := fun X Y =>
    HasColimit.mk ⟨_, sumAlgebraIsColimit hb X Y⟩
  have := hasBinaryCoproducts_of_hasColimit_pair (monad ρ σ).Algebra
  exact hasFiniteCoproducts_of_has_binary_and_initial

include hb in
/-- `JΣ` preserves binary coproducts of internal posets. -/
theorem preservesBinaryCoproducts :
    PreservesColimitsOfShape (Discrete WalkingPair) (monad ρ σ).toFunctor where
  preservesColimit {K} := by
    have : PreservesColimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) (monad ρ σ).toFunctor :=
      preservesColimit_of_preserves_colimit_cocone (sum_isDisjointSum _ _).isColimit
        ((isColimitMapCoconeBinaryCofanEquiv (monad ρ σ).toFunctor _ _).symm
          (sum_image hb _ _).isColimit)
    exact preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm

/-- `JΣ` preserves initial objects. -/
theorem preservesInitial :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (monad ρ σ).toFunctor := by
  have : PreservesColimit (Functor.empty.{0} (OmegaCat ρ)) (monad ρ σ).toFunctor :=
    preservesColimit_of_preserves_colimit_cocone (emptyIsInitial ρ)
      ((isColimitMapCoconeEmptyCoconeEquiv (monad ρ σ).toFunctor (empty ρ)).symm
        (isInitialOfDegenerate (obj_degenerate (empty_degenerate ρ))))
  exact preservesColimitsOfShape_pempty_of_preservesInitial _

/-- **The forgetful functor from `AΣ` to internal preorders creates binary coproducts.** For the
functor to internal posets see `Admitted.posCreatesBinaryCoproducts`. -/
@[instance_reducible] def createsBinaryCoproducts :
    CreatesColimitsOfShape (Discrete WalkingPair) (monad ρ σ).forget :=
  have := preservesBinaryCoproducts (ρ := ρ) hb
  Monad.forgetCreatesColimitsOfShape

variable (ρ σ) in
/-- **The forgetful functor from `AΣ` to internal preorders creates the initial object.** -/
@[instance_reducible] def createsInitial :
    CreatesColimitsOfShape (Discrete PEmpty.{1}) (monad ρ σ).forget :=
  have := preservesInitial (ρ := ρ) (σ := σ)
  Monad.forgetCreatesColimitsOfShape

include hb in
/-- The injections of any coproduct of algebras are a disjoint sum of posets. -/
theorem isDisjointSum_of_isColimit {c : BinaryCofan X Y} (hc : IsColimit c) :
    IsDisjointSum c.inl.f c.inr.f := by
  let e : sumAlgebra hb X Y ≅ c.pt :=
    (sumAlgebraIsColimit hb X Y).coconePointUniqueUpToIso hc
  have h := (sum_isDisjointSum X.A Y.A).of_iso ((monad ρ σ).forget.mapIso e)
  have h₁ : sumAlgebraInl hb X Y ≫ e.hom = c.inl :=
    (sumAlgebraIsColimit hb X Y).comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩
  have h₂ : sumAlgebraInr hb X Y ≫ e.hom = c.inr :=
    (sumAlgebraIsColimit hb X Y).comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩
  rw [← h₁, ← h₂]
  exact h

end Sums

end Admitted

end EffectiveDomainTheory
