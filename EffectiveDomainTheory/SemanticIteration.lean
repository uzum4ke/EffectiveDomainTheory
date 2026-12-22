import EffectiveDomainTheory.ObservedSums

/-!
# Elgot iteration and semantic lifting (Theorem 34.10, last clause)

The last clause of Theorem 34.10 says that iteration in `AΣ` agrees with semantic lifting wherever
the computational–semantic comparison applies. Here `X` and `Y` are observed dcpos, `Y + X` is their
disjoint sum and `f : X → (Y + X)⊥` is an effective map into the semantic lift of §16.

* **Semantic iteration** (`ObservedDcpo.elgot`). The semantic lift classifies partial elements with
  arbitrary extent, so it is the lifting of the dominance `Ω`, and exact finite returns give an
  arrow `X → Y⊥`. It is Scott-continuous, because iteration for `J_Ω` is a morphism of algebras
  (`exists_scottElgot`). It is effective: for an observation `V` of `Y` the inverse image of `V⁺` is
  the union over `n : N` of the observations `kₙ(V)` with

    `k₀(V) = ∅`,   `kₙ₊₁(V) = f*((V + kₙ(V))⁺)`

  (`elgotObs`, `elgotObs_mem`, `comap_elgot`).
* It is the least solution of `a = [η_Y, a]⋆ f` (`elgot_fixed`, `elgot_least`) and the union of the
  approximants (`elgot_value_iff`).
* **The comparison** (`Partial.comparison_elgot`). Let `K : EDcpoΣ → AΣ` be the semantic comparison.
  Under `K(D⊥) ≅ L_Σ(K D)` and `K(Y + X) ≅ K Y + K X` the steps of `f` at effective points are the
  steps of `K f` (`Partial.equation_value`). So the comparison carries approximants to approximants
  (`Partial.comparison_approx`) and the semantic iteration to the iteration of Theorem 34.10.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ : C}

/-! ## Finite returns along a simulation -/

namespace FiniteReturns

variable [HasFiniteCoproducts C] {σ₁ σ₂ : Subobject Ω} {X₁ X₂ Y₁ Y₂ : C} {𝒩 : NumeralObject C}

/-- **Finite returns along a simulation.** If `u` and `v` carry the returns and the continuations
of `f₁` to those of `f₂`, they carry the `n`-step returns of `f₁` to those of `f₂`. The two
equations may use liftings for different dominances. -/
theorem returnsIn_iff_of_simulation {L₁ : ∀ A : C, PartialMapClassifier ρ σ₁ A}
    {L₂ : ∀ A : C, PartialMapClassifier ρ σ₂ A} {f₁ : X₁ ⟶ (L₁ (Y₁ ⨿ X₁)).obj}
    {f₂ : X₂ ⟶ (L₂ (Y₂ ⨿ X₂)).obj} (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂)
    (hR : ∀ ⦃T : C⦄ (x : T ⟶ X₁) (y : T ⟶ Y₁),
      Returns L₂ f₂ (x ≫ u) (y ≫ v) ↔ Returns L₁ f₁ x y)
    (hC : ∀ ⦃T : C⦄ (x : T ⟶ X₁) (x' : T ⟶ X₂),
      Continues L₂ f₂ (x ≫ u) x' ↔ ∃ x₁ : T ⟶ X₁, x₁ ≫ u = x' ∧ Continues L₁ f₁ x x₁)
    (n : T ⟶ 𝒩.N) (x : T ⟶ X₁) (y : T ⟶ Y₁) :
    ReturnsIn L₂ 𝒩 f₂ n (x ≫ u) (y ≫ v) ↔ ReturnsIn L₁ 𝒩 f₁ n x y := by
  let R : Subobject (𝒩.N ⊗ (X₁ ⊗ Y₁)) := pull (𝒩.N ◁ (u ⊗ₘ v)) (returns L₂ 𝒩 f₂)
  have hR' : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ X₁) (y : T ⟶ Y₁),
      R.Factors (lift n (lift x y)) ↔ ReturnsIn L₂ 𝒩 f₂ n (x ≫ u) (y ≫ v) := by
    intro T n x y
    rw [holds_pull, lift_whiskerLeft, lift_map]
  have e : R = returns L₁ 𝒩 f₁ := returns_unique L₁ 𝒩 f₁ R
    (fun T x y => by rw [hR', returnsIn_zero, hR])
    (fun T n x y => by
      rw [hR', returnsIn_succ]
      constructor
      · rintro ⟨x', hc, hr⟩
        obtain ⟨x₁, rfl, h⟩ := (hC x x').mp hc
        exact ⟨x₁, h, (hR' n x₁ y).mpr hr⟩
      · rintro ⟨x₁, hc, hr⟩
        exact ⟨x₁ ≫ u, (hC _ _).mpr ⟨x₁, rfl, hc⟩, (hR' n x₁ y).mp hr⟩)
  rw [← hR', e]

end FiniteReturns

open FiniteReturns AlgebraLift AlgebraIteration
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)

omit [MonoidalClosed C] in
/-- For the dominance of all truth values every object is overt. -/
theorem overt_top (A : C) : Overt ρ (⊤ : Subobject Ω) A := fun _ _ _ => admissible_all _ _

/-! ## Iteration for the semantic lift -/

namespace ObservedDcpo

open Upper Partial FullIdeals

variable [HasFiniteCoproducts C] {X Y : ObservedDcpo ρ σ}

/-- The underlying equation `X → L_Ω(Y + X)` of `f : X → (Y + X)⊥`. -/
abbrev equation (f : X ⟶ observed (sum Y X)) :
    X.dcpo.A.carrier ⟶ (omegaLift ρ (Y.dcpo.A.carrier ⨿ X.dcpo.A.carrier)).obj := f.map.f.arrow

/-- The iteration by exact finite returns for the dominance of all truth values. -/
def elgotArrow (𝒩 : NumeralObject C) (f : X ⟶ observed (sum Y X)) :
    X.dcpo.A.carrier ⟶ (omegaLift ρ Y.dcpo.A.carrier).obj :=
  FiniteReturns.iterate (𝒩 := 𝒩) isDominance_top (Subobject.top_factors _) (overt_top 𝒩.N)
    (equation f)

/-- `f‡(x) = y` exactly when `f` returns `y` from `x` after finitely many steps. -/
theorem elgotArrow_value (𝒩 : NumeralObject C) (f : X ⟶ observed (sum Y X))
    (x : T ⟶ X.dcpo.A.carrier) (y : T ⟶ Y.dcpo.A.carrier) :
    x ≫ elgotArrow 𝒩 f = y ≫ (omegaLift ρ Y.dcpo.A.carrier).defined ↔
      ∃ n : T ⟶ 𝒩.N, ReturnsIn (omegaLift ρ) 𝒩 (equation f) n x y :=
  FiniteReturns.iterate_value isDominance_top (Subobject.top_factors _) (overt_top 𝒩.N) _ x y

/-! ### Scott continuity -/

/-- The semantic lift of a dcpo is the lift of its algebra for `J_Ω`. -/
def fullLiftIso (D : Ideal.Algebra ρ) :
    full.obj (Partial.dcpo D) ≅ (algebraMonad isDominance_top (omegaLift ρ)).obj (full.obj D) :=
  (FullIdeals.doctrine ρ).algebraIsoOfIso (Iso.refl (Partial.obj (omegaLift ρ) D.A))

/-- **Semantic iteration is Scott-continuous**, because iteration for `J_Ω` is a morphism of
algebras. -/
theorem exists_scottElgot (𝒩 : NumeralObject C) (f : X ⟶ observed (sum Y X)) :
    ∃ g : X.dcpo ⟶ Partial.dcpo Y.dcpo, g.f.arrow = elgotArrow 𝒩 f := by
  have hbT : (⊤ : Subobject Ω).Factors (Truth.bot ρ) := Subobject.top_factors _
  have : HasFiniteCoproducts (FullIdeals.doctrine ρ).Algebra :=
    Admitted.algebra_hasFiniteCoproducts hbT
  let A : (FullIdeals.doctrine ρ).Algebra := full.obj Y.dcpo
  let B : (FullIdeals.doctrine ρ).Algebra := full.obj X.dcpo
  -- the sum of dcpos is the sum of their algebras
  let s : full.obj (sumDcpo Y.dcpo X.dcpo) ⟶ A ⨿ B :=
    ((FullIdeals.doctrine ρ).algebraIsoOfIso (X := full.obj (sumDcpo Y.dcpo X.dcpo))
      (Y := Admitted.sumAlgebra hbT A B) (Iso.refl (OmegaCat.sum Y.dcpo.A X.dcpo.A))).hom ≫
        Admitted.sumAlgebraDesc hbT coprod.inl coprod.inr
  let F : B ⟶ (algebraMonad isDominance_top (omegaLift ρ)).obj (A ⨿ B) :=
    full.map f.map ≫ (fullLiftIso (sumDcpo Y.dcpo X.dcpo)).hom ≫
      (algebraMonad isDominance_top (omegaLift ρ)).map s
  let g : B ⟶ full.obj (Partial.dcpo Y.dcpo) :=
    iterateHom isDominance_top hbT (overt_top 𝒩.N) F ≫ (fullLiftIso Y.dcpo).inv
  refine ⟨scottOf g.f g.h, ?_⟩
  have hs : s.f.arrow ≫ AlgebraLift.split hbT A B = 𝟙 (Y.dcpo.A.carrier ⨿ X.dcpo.A.carrier) := by
    have e : s.f.arrow = (AlgebraLift.splitIso hbT A B).inv := Category.id_comp _
    rw [e]
    exact (AlgebraLift.splitIso hbT A B).inv_hom_id
  have hF : equationArrow isDominance_top hbT F = equation f := by
    have e : F.f.arrow = equation f ≫ (liftingFunctor isDominance_top (omegaLift ρ)).map
        s.f.arrow := by
      change equation f ≫ 𝟙 _ ≫ _ = _
      rw [Category.id_comp]
      rfl
    rw [equationArrow, e, Category.assoc, ← Functor.map_comp, hs]
    exact (congrArg (fun t => equation f ≫ t) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)
  have hg : g.f.arrow = (iterateHom isDominance_top hbT (overt_top 𝒩.N) F).f.arrow :=
    Category.comp_id _
  rw [scottOf_f, hg, iterateHom_arrow, hF]
  rfl

/-- The semantic iteration as a Scott-continuous map. -/
def scottElgot (𝒩 : NumeralObject C) (f : X ⟶ observed (sum Y X)) :
    X.dcpo ⟶ Partial.dcpo Y.dcpo :=
  (exists_scottElgot 𝒩 f).choose

@[simp] theorem scottElgot_arrow (𝒩 : NumeralObject C) (f : X ⟶ observed (sum Y X)) :
    (scottElgot 𝒩 f).f.arrow = elgotArrow 𝒩 f :=
  (exists_scottElgot 𝒩 f).choose_spec

/-! ### The inverse images of observations -/

section Observations

variable (P Q : OmegaCat ρ)

/-- `(V, W) ↦ V + W`, the upper predicate on `P + Q` with restrictions `V` and `W`. -/
def sumUpper : (Upper.obj P).carrier ⊗ (Upper.obj Q).carrier ⟶
    (Upper.obj (OmegaCat.sum P Q)).carrier :=
  ((OmegaCat.sum_isDisjointSum P Q).exists_upper (fst _ _) (snd _ _)).choose

theorem sumUpper_inl (V : T ⟶ (Upper.obj P).carrier) (W : T ⟶ (Upper.obj Q).carrier) :
    (lift V W ≫ sumUpper P Q) ≫ comap (OmegaCat.sumInl P Q) = V := by
  rw [Category.assoc, sumUpper,
    ((OmegaCat.sum_isDisjointSum P Q).exists_upper (fst _ _) (snd _ _)).choose_spec.1, lift_fst]

theorem sumUpper_inr (V : T ⟶ (Upper.obj P).carrier) (W : T ⟶ (Upper.obj Q).carrier) :
    (lift V W ≫ sumUpper P Q) ≫ comap (OmegaCat.sumInr P Q) = W := by
  rw [Category.assoc, sumUpper,
    ((OmegaCat.sum_isDisjointSum P Q).exists_upper (fst _ _) (snd _ _)).choose_spec.2, lift_snd]

theorem mem_sumUpper_inl (p : T ⟶ P.carrier) (V : T ⟶ (Upper.obj P).carrier)
    (W : T ⟶ (Upper.obj Q).carrier) :
    Mem (OmegaCat.sum P Q) (p ≫ coprod.inl) (lift V W ≫ sumUpper P Q) ↔ Mem P p V := by
  have h := mem_comap (OmegaCat.sumInl P Q) p (lift V W ≫ sumUpper P Q)
  rw [sumUpper_inl] at h
  exact h.symm

theorem mem_sumUpper_inr (q : T ⟶ Q.carrier) (V : T ⟶ (Upper.obj P).carrier)
    (W : T ⟶ (Upper.obj Q).carrier) :
    Mem (OmegaCat.sum P Q) (q ≫ coprod.inr) (lift V W ≫ sumUpper P Q) ↔ Mem Q q W := by
  have h := mem_comap (OmegaCat.sumInr P Q) q (lift V W ≫ sumUpper P Q)
  rw [sumUpper_inr] at h
  exact h.symm

variable (f : X ⟶ observed (sum Y X))

/-- `(V, W) ↦ f*((V + W)⁺)`: one step of `f` ends in a return in `V` or in a state in `W`. -/
def stepObs : (Upper.obj Y.dcpo.A).carrier ⊗ (Upper.obj X.dcpo.A).carrier ⟶
    (Upper.obj X.dcpo.A).carrier :=
  sumUpper Y.dcpo.A X.dcpo.A ≫ positive (sum Y X).dcpo.A ≫ comap f.map.f

theorem mem_stepObs (x : T ⟶ X.dcpo.A.carrier) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier)
    (W : T ⟶ (Upper.obj X.dcpo.A).carrier) :
    Mem X.dcpo.A x (lift V W ≫ stepObs f) ↔ Locally T (fun S e =>
      ∃ z : S ⟶ Y.dcpo.A.carrier ⨿ X.dcpo.A.carrier,
        (e ≫ x) ≫ equation f = z ≫ (omegaLift ρ _).defined ∧
          Mem (OmegaCat.sum Y.dcpo.A X.dcpo.A) z
            (lift (e ≫ V) (e ≫ W) ≫ sumUpper Y.dcpo.A X.dcpo.A)) := by
  have e : lift V W ≫ stepObs f = ((lift V W ≫ sumUpper Y.dcpo.A X.dcpo.A) ≫
      positive (sum Y X).dcpo.A) ≫ comap f.map.f := by
    simp only [stepObs, Category.assoc]
  rw [e, mem_comap]
  refine (mem_positive _ _).trans ?_
  simp only [← Category.assoc, comp_lift]
  exact Iff.rfl

/-- A return in `V` belongs to `f*((V + W)⁺)`. -/
theorem mem_stepObs_of_returns {x : T ⟶ X.dcpo.A.carrier} {y : T ⟶ Y.dcpo.A.carrier}
    (h : Returns (omegaLift ρ) (equation f) x y) {V : T ⟶ (Upper.obj Y.dcpo.A).carrier}
    (hy : Mem Y.dcpo.A y V) (W : T ⟶ (Upper.obj X.dcpo.A).carrier) :
    Mem X.dcpo.A x (lift V W ≫ stepObs f) :=
  (mem_stepObs f x V W).mpr (Locally.here ⟨y ≫ coprod.inl, by rw [Category.id_comp]; exact h, by
    rw [Category.id_comp, Category.id_comp, mem_sumUpper_inl]
    exact hy⟩)

/-- A continuation in `W` belongs to `f*((V + W)⁺)`. -/
theorem mem_stepObs_of_continues {x x' : T ⟶ X.dcpo.A.carrier}
    (h : Continues (omegaLift ρ) (equation f) x x') (V : T ⟶ (Upper.obj Y.dcpo.A).carrier)
    {W : T ⟶ (Upper.obj X.dcpo.A).carrier} (hx : Mem X.dcpo.A x' W) :
    Mem X.dcpo.A x (lift V W ≫ stepObs f) :=
  (mem_stepObs f x V W).mpr (Locally.here ⟨x' ≫ coprod.inr, by rw [Category.id_comp]; exact h, by
    rw [Category.id_comp, Category.id_comp, mem_sumUpper_inr]
    exact hx⟩)

/-- An element of `f*((V + W)⁺)` returns in `V` or continues in `W`. -/
theorem stepObs_cases {x : T ⟶ X.dcpo.A.carrier} {V : T ⟶ (Upper.obj Y.dcpo.A).carrier}
    {W : T ⟶ (Upper.obj X.dcpo.A).carrier} (h : Mem X.dcpo.A x (lift V W ≫ stepObs f))
    {R : Subobject Γ} {w : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y.dcpo.A.carrier),
      Returns (omegaLift ρ) (equation f) (e ≫ x) y → Mem Y.dcpo.A y (e ≫ V) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X.dcpo.A.carrier),
      Continues (omegaLift ρ) (equation f) (e ≫ x) x' → Mem X.dcpo.A x' (e ≫ W) →
        R.Factors (e ≫ w)) : R.Factors w := by
  refine (locally_holds_iff _ _).mp (((mem_stepObs f x V W).mp h).map fun S e ⟨z, hz, hm⟩ => ?_)
  refine (FiniteSums.coprod_isDisjointUnion ρ Y.dcpo.A.carrier X.dcpo.A.carrier).cases z
    (fun U d y hy => ?_) (fun U d x' hx => ?_)
  · have hm' : Mem _ (d ≫ z) (d ≫ lift (e ≫ V) (e ≫ W) ≫ sumUpper Y.dcpo.A X.dcpo.A) := by
      have k : (Upper.family (OmegaCat.sum Y.dcpo.A X.dcpo.A)).Factors
        (d ≫ lift z (lift (e ≫ V) (e ≫ W) ≫ sumUpper Y.dcpo.A X.dcpo.A)) := holds_precomp hm d
      rwa [comp_lift] at k
    rw [hy, ← Category.assoc, comp_lift, mem_sumUpper_inl, ← Category.assoc] at hm'
    rw [← Category.assoc]
    refine h₁ (d ≫ e) y ?_ hm'
    change ((d ≫ e) ≫ x) ≫ equation f = (y ≫ coprod.inl) ≫ _
    rw [← hy, Category.assoc d, Category.assoc d, hz, Category.assoc]
  · have hm' : Mem _ (d ≫ z) (d ≫ lift (e ≫ V) (e ≫ W) ≫ sumUpper Y.dcpo.A X.dcpo.A) := by
      have k : (Upper.family (OmegaCat.sum Y.dcpo.A X.dcpo.A)).Factors
        (d ≫ lift z (lift (e ≫ V) (e ≫ W) ≫ sumUpper Y.dcpo.A X.dcpo.A)) := holds_precomp hm d
      rwa [comp_lift] at k
    rw [hx, ← Category.assoc, comp_lift, mem_sumUpper_inr, ← Category.assoc] at hm'
    rw [← Category.assoc]
    refine h₂ (d ≫ e) x' ?_ hm'
    change ((d ≫ e) ≫ x) ≫ equation f = (x' ≫ coprod.inr) ≫ _
    rw [← hx, Category.assoc d, Category.assoc d, hz, Category.assoc]

/-- The step preserves observations. -/
theorem stepObs_mem {V : T ⟶ (Upper.obj Y.dcpo.A).carrier} {W : T ⟶ (Upper.obj X.dcpo.A).carrier}
    (hV : Y.obs.Factors V) (hW : X.obs.Factors W) : X.obs.Factors (lift V W ≫ stepObs f) := by
  have k : (sum Y X).obs.Factors (lift V W ≫ sumUpper Y.dcpo.A X.dcpo.A) :=
    (factors_sum_obs Y X _).mpr ⟨by rwa [sumUpper_inl], by rwa [sumUpper_inr]⟩
  have h := f.preserves _ (positive_mem_observed (sum Y X) k)
  simpa only [stepObs, Category.assoc] using h

variable (𝒩 : NumeralObject C)

/-- The states `(V, kₙ(V))` of the recursion. -/
def obsStages : 𝒩.N ⊗ (Upper.obj Y.dcpo.A).carrier ⟶
    (Upper.obj Y.dcpo.A).carrier ⊗ (Upper.obj X.dcpo.A).carrier :=
  𝒩.iter (lift (𝟙 _) (toUnit _ ≫ Truth.bot ρ ≫ constant X.dcpo.A)) (lift (fst _ _) (stepObs f))

/-- **The observations `kₙ(V)`** with `k₀(V) = ∅` and `kₙ₊₁(V) = f*((V + kₙ(V))⁺)`. -/
def elgotObs : 𝒩.N ⊗ (Upper.obj Y.dcpo.A).carrier ⟶ (Upper.obj X.dcpo.A).carrier :=
  obsStages f 𝒩 ≫ snd _ _

theorem obsStages_fst : obsStages f 𝒩 ≫ fst _ _ = snd _ _ := by
  have h : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier),
      lift n V ≫ obsStages f 𝒩 ≫ fst _ _ = V := by
    intro T n V
    have key := 𝒩.induction_all ρ (equalizerSubobject (obsStages f 𝒩 ≫ fst _ _) (snd _ _))
      (fun T V => by
        rw [equalizerSubobject_factors_iff, ← Category.assoc, obsStages, 𝒩.iter_zero, comp_lift,
          lift_fst, lift_snd, Category.comp_id])
      (fun T n ih V => by
        have k := (equalizerSubobject_factors_iff _ _ _).mp (ih (𝟙 T) V)
        rw [Category.id_comp, lift_snd] at k
        rw [equalizerSubobject_factors_iff, lift_snd, ← Category.assoc, obsStages, 𝒩.iter_succ,
          Category.assoc, Category.assoc, lift_fst]
        exact k) n V
    rw [equalizerSubobject_factors_iff, lift_snd] at key
    exact key
  have k := h (fst 𝒩.N (Upper.obj Y.dcpo.A).carrier) (snd _ _)
  rwa [lift_fst_snd, Category.id_comp] at k

theorem elgotObs_zero (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) :
    lift (𝒩.zeroAt T) V ≫ elgotObs f 𝒩 = toUnit T ≫ Truth.bot ρ ≫ constant X.dcpo.A := by
  rw [elgotObs, ← Category.assoc, obsStages, 𝒩.iter_zero, Category.assoc, lift_snd,
    comp_toUnit_assoc]

theorem elgotObs_succ (n : T ⟶ 𝒩.N) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) :
    lift (n ≫ 𝒩.succ) V ≫ elgotObs f 𝒩 = lift V (lift n V ≫ elgotObs f 𝒩) ≫ stepObs f := by
  have e : lift n V ≫ obsStages f 𝒩 = lift V (lift n V ≫ elgotObs f 𝒩) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, obsStages_fst, lift_snd, lift_fst]
    · rw [lift_snd, elgotObs, Category.assoc]
  rw [← e, elgotObs, ← Category.assoc, obsStages, 𝒩.iter_succ]
  simp only [Category.assoc, lift_snd]

/-- **Each `kₙ` sends observations to observations.** -/
theorem elgotObs_mem (hb : σ.Factors (Truth.bot ρ)) (n : T ⟶ 𝒩.N)
    {V : T ⟶ (Upper.obj Y.dcpo.A).carrier} (hV : Y.obs.Factors V) :
    X.obs.Factors (lift n V ≫ elgotObs f 𝒩) := by
  have key := 𝒩.induction_forall ρ (pull (snd _ _) Y.obs) (pull (elgotObs f 𝒩) X.obs)
    (fun T V _ => by
      rw [holds_pull, elgotObs_zero]
      have k := (holds_globalFamily ..).mp
        (X.isObservation.constant (toUnit T) (toUnit T ≫ σ.factorThru _ hb))
      rw [Category.assoc, Subobject.factorThru_arrow_assoc] at k
      exact k)
    (fun T n ih V hV => by
      rw [holds_pull, lift_snd] at hV
      have k := ih (𝟙 T) V (by rwa [holds_pull, lift_snd])
      rw [holds_pull, Category.id_comp] at k
      rw [holds_pull, elgotObs_succ]
      exact stepObs_mem f hV k) n V (by rwa [holds_pull, lift_snd])
  rwa [holds_pull] at key

/-- The union of the observations `kₙ(V)`, uniformly in `V`. -/
theorem mem_union_elgotObs (x : T ⟶ X.dcpo.A.carrier) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) :
    Mem X.dcpo.A x (V ≫ indexedUnion X.dcpo.A (elgotObs f 𝒩)) ↔ Locally T (fun S e =>
      ∃ n : S ⟶ 𝒩.N, Mem X.dcpo.A (e ≫ x) (lift n (e ≫ V) ≫ elgotObs f 𝒩)) :=
  mem_indexedUnion _ _ _ _

/-- A finite return in `V` belongs to some `kₙ(V)`. -/
theorem mem_union_of_returnsIn {n : T ⟶ 𝒩.N} {x : T ⟶ X.dcpo.A.carrier}
    {y : T ⟶ Y.dcpo.A.carrier} (h : ReturnsIn (omegaLift ρ) 𝒩 (equation f) n x y)
    {V : T ⟶ (Upper.obj Y.dcpo.A).carrier} (hy : Mem Y.dcpo.A y V) :
    Mem X.dcpo.A x (V ≫ indexedUnion X.dcpo.A (elgotObs f 𝒩)) := by
  let A : Subobject ((Upper.obj Y.dcpo.A).carrier ⊗ (X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier)) :=
    pull (lift (snd _ _ ≫ snd _ _) (fst _ _)) (Upper.family Y.dcpo.A)
  let B : Subobject ((Upper.obj Y.dcpo.A).carrier ⊗ (X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier)) :=
    pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ indexedUnion X.dcpo.A (elgotObs f 𝒩)))
      (Upper.family X.dcpo.A)
  have hA : ∀ {T : C} (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) (x : T ⟶ X.dcpo.A.carrier)
      (y : T ⟶ Y.dcpo.A.carrier), A.Factors (lift V (lift x y)) ↔ Mem Y.dcpo.A y V := by
    intro T V x y
    rw [holds_pull, comp_lift, lift_snd_assoc, lift_snd, lift_fst]
  have hB : ∀ {T : C} (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) (x : T ⟶ X.dcpo.A.carrier)
      (y : T ⟶ Y.dcpo.A.carrier), B.Factors (lift V (lift x y)) ↔
        Mem X.dcpo.A x (V ≫ indexedUnion X.dcpo.A (elgotObs f 𝒩)) := by
    intro T V x y
    rw [holds_pull, comp_lift, lift_snd_assoc, lift_fst, lift_fst_assoc]
  have key := returnsIn_induction (f := equation f) (implies ρ A B)
    (fun T V x y hr => by
      rw [holds_implies]
      intro S e hm
      rw [comp_lift, comp_lift] at hm ⊢
      rw [hA] at hm
      rw [hB, mem_union_elgotObs]
      refine Locally.here ⟨𝒩.zeroAt S ≫ 𝒩.succ, ?_⟩
      rw [Category.id_comp, Category.id_comp, elgotObs_succ]
      exact mem_stepObs_of_returns f (hr.comp e) hm _)
    (fun T V x x' y hc ih => by
      rw [holds_implies] at ih ⊢
      intro S e hm
      have k := ih e (by
        rw [comp_lift, comp_lift] at hm ⊢
        rw [hA] at hm ⊢
        exact hm)
      rw [comp_lift, comp_lift, hB, mem_union_elgotObs] at k
      rw [comp_lift, comp_lift, hB, mem_union_elgotObs]
      refine k.map fun U d ⟨n, hn⟩ => ⟨n ≫ 𝒩.succ, ?_⟩
      rw [elgotObs_succ, ← Category.assoc]
      refine mem_stepObs_of_continues f (hc.comp (d ≫ e)) _ ?_
      simpa only [Category.assoc] using hn) V h
  rw [holds_implies] at key
  have k := key (𝟙 T) (by rw [Category.id_comp, hA]; exact hy)
  rwa [Category.id_comp, hB] at k

/-- An element of `kₙ(V)` returns in `V` after finitely many steps. -/
theorem mem_elgot_of_elgotObs {n : T ⟶ 𝒩.N} {x : T ⟶ X.dcpo.A.carrier}
    {V : T ⟶ (Upper.obj Y.dcpo.A).carrier} (h : Mem X.dcpo.A x (lift n V ≫ elgotObs f 𝒩)) :
    Mem (Partial.dcpo Y.dcpo).A (x ≫ elgotArrow 𝒩 f) (V ≫ positive Y.dcpo.A) := by
  let A : Subobject (𝒩.N ⊗ ((Upper.obj Y.dcpo.A).carrier ⊗ X.dcpo.A.carrier)) :=
    pull (lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ elgotObs f 𝒩))
      (Upper.family X.dcpo.A)
  let B : Subobject (𝒩.N ⊗ ((Upper.obj Y.dcpo.A).carrier ⊗ X.dcpo.A.carrier)) :=
    pull (lift (snd _ _ ≫ snd _ _ ≫ elgotArrow 𝒩 f) (snd _ _ ≫ fst _ _ ≫ positive Y.dcpo.A))
      (Upper.family (Partial.dcpo Y.dcpo).A)
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier)
      (x : T ⟶ X.dcpo.A.carrier), A.Factors (lift n (lift V x)) ↔
        Mem X.dcpo.A x (lift n V ≫ elgotObs f 𝒩) := by
    intro T n V x
    rw [holds_pull, comp_lift, ← Category.assoc (lift n _) (lift _ _), comp_lift, lift_fst,
      lift_snd_assoc, lift_snd_assoc, lift_snd, lift_fst]
  have hB : ∀ {T : C} (n : T ⟶ 𝒩.N) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier)
      (x : T ⟶ X.dcpo.A.carrier), B.Factors (lift n (lift V x)) ↔
        Mem (Partial.dcpo Y.dcpo).A (x ≫ elgotArrow 𝒩 f) (V ≫ positive Y.dcpo.A) := by
    intro T n V x
    rw [holds_pull, comp_lift, lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst_assoc]
  have key := 𝒩.induction_forall ρ A B
    (fun T γ h => by
      obtain ⟨V, x, rfl⟩ : ∃ V x, γ = lift V x :=
        ⟨_, _, (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)).symm⟩
      rw [hA, elgotObs_zero, ← Category.assoc, mem_constant, Truth.holds_bot] at h
      exact h.factors _ _)
    (fun T n ih γ h => by
      obtain ⟨V, x, rfl⟩ : ∃ V x, γ = lift V x :=
        ⟨_, _, (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)).symm⟩
      rw [hA, elgotObs_succ] at h
      refine stepObs_cases f h (fun S e y hr hy => ?_) (fun S e x' hc hx => ?_)
      · rw [comp_lift, comp_lift, hB]
        refine (mem_positive (P := Y.dcpo.A) _ _).mpr
          (Locally.here ⟨y, ?_, by rwa [Category.id_comp]⟩)
        rw [Category.id_comp]
        exact hr.iterate isDominance_top (Subobject.top_factors _) (overt_top 𝒩.N)
      · have k := ih e (lift (e ≫ V) x') ((hA _ _ _).mpr (by
          rw [← Category.assoc, comp_lift] at hx
          exact hx))
        rw [hB] at k
        rw [comp_lift, comp_lift, hB]
        have hi : (e ≫ x) ≫ elgotArrow 𝒩 f = x' ≫ elgotArrow 𝒩 f :=
          hc.iterate isDominance_top (Subobject.top_factors _) (overt_top 𝒩.N)
        rwa [hi]) n (lift V x) ((hA _ _ _).mpr h)
  exact (hB _ _ _).mp key

/-- **The inverse image of `V⁺` under the iteration is the union of the observations `kₙ(V)`.** -/
theorem comap_elgot : positive Y.dcpo.A ≫ comap (scottElgot 𝒩 f).f =
    indexedUnion X.dcpo.A (elgotObs f 𝒩) :=
  Upper.ext _ fun T V x => by
    rw [← Category.assoc, mem_comap, scottElgot_arrow]
    constructor
    · intro h
      have h' := (mem_positive (P := Y.dcpo.A) (x ≫ elgotArrow 𝒩 f) V).mp h
      refine (locally_holds_iff (P := Upper.family X.dcpo.A) _).mp
        (h'.map fun S e ⟨y, hy, hm⟩ => ?_)
      rw [← Category.assoc] at hy
      obtain ⟨n, hn⟩ := (elgotArrow_value 𝒩 f (e ≫ x) y).mp hy
      rw [comp_lift, ← Category.assoc]
      exact mem_union_of_returnsIn f 𝒩 hn hm
    · intro h
      have h' := (mem_union_elgotObs f 𝒩 x V).mp h
      refine (locally_holds_iff (P := Upper.family (Partial.dcpo Y.dcpo).A) _).mp
        (h'.map fun S e ⟨n, hn⟩ => ?_)
      rw [comp_lift, ← Category.assoc, ← Category.assoc]
      exact mem_elgot_of_elgotObs f 𝒩 hn

end Observations

/-! ### The semantic iteration -/

variable {𝒩 : NumeralObject C} (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **Semantic iteration** `f‡ : X → Y⊥` of an effective map `f : X → (Y + X)⊥`. -/
def elgot (f : X ⟶ observed (sum Y X)) : X ⟶ observed Y :=
  homOfGenerators X (scottElgot 𝒩 f) fun T W hW => by
    obtain ⟨V, hV, rfl⟩ := (factors_positiveObs W).mp hW
    rw [Category.assoc, comap_elgot]
    have k := obs_indexedUnion X hN (elgotObs_mem f 𝒩 hb (fst _ _)
      (holds_precomp hV (snd 𝒩.N T)))
    have e : indexedUnion X.dcpo.A (lift (fst 𝒩.N T) (snd 𝒩.N T ≫ V) ≫ elgotObs f 𝒩) =
        V ≫ indexedUnion X.dcpo.A (elgotObs f 𝒩) := by
      refine Upper.ext _ fun S e x => ?_
      rw [← Category.assoc, mem_indexedUnion, mem_indexedUnion]
      simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
    rw [← e]
    exact k

@[simp] theorem elgot_arrow (f : X ⟶ observed (sum Y X)) :
    (elgot hb hN f).map.f.arrow = elgotArrow 𝒩 f :=
  scottElgot_arrow 𝒩 f

/-- `f‡(x) = y` exactly when some approximant `aₙ` has the value `y` at `x`. -/
theorem elgot_value_iff (f : X ⟶ observed (sum Y X)) (x : T ⟶ X.dcpo.A.carrier)
    (y : T ⟶ Y.dcpo.A.carrier) :
    x ≫ (elgot hb hN f).map.f.arrow = y ≫ (omegaLift ρ Y.dcpo.A.carrier).defined ↔
      ∃ n : T ⟶ 𝒩.N, lift n x ≫ approx 𝒩 isDominance_top (Subobject.top_factors _) (equation f) =
        y ≫ (omegaLift ρ Y.dcpo.A.carrier).defined := by
  rw [elgot_arrow]
  exact FiniteReturns.iterate_eq_union 𝒩 isDominance_top (Subobject.top_factors _) (equation f)
    (overt_top 𝒩.N) x y

/-- `[η_Y, a]⋆ f` in effective dcpos, the unfolding of the equation `f` at `a`. -/
def unfold (f : X ⟶ observed (sum Y X)) (a : X ⟶ observed Y) : X ⟶ observed Y :=
  f ≫ mapObs (sumDesc (etaObs Y) a) ≫ multObs Y

theorem unfold_arrow (f : X ⟶ observed (sum Y X)) (a : X ⟶ observed Y) :
    (unfold f a).map.f.arrow = equation f ≫ bind isDominance_top (omegaLift ρ)
      (coprod.desc (omegaLift ρ Y.dcpo.A.carrier).defined a.map.f.arrow) := by
  change equation f ≫ (liftingFunctor isDominance_top (omegaLift ρ)).map
    (coprod.desc (omegaLift ρ Y.dcpo.A.carrier).defined a.map.f.arrow) ≫
      bind isDominance_top (omegaLift ρ) (𝟙 _) = _
  rw [FiniteReturns.map_bind, Category.comp_id]

/-- **The semantic iteration solves its equation**: `f‡ = [η_Y, f‡]⋆ f`. -/
theorem elgot_fixed (f : X ⟶ observed (sum Y X)) : unfold f (elgot hb hN f) = elgot hb hN f :=
  hom_ext (OmegaFunctor.ext (by
    rw [unfold_arrow, elgot_arrow]
    exact FiniteReturns.iterate_fixed isDominance_top (Subobject.top_factors _) (overt_top 𝒩.N)
      (equation f)))

/-- **The semantic iteration lies below every pre-fixed point** of its equation. -/
theorem elgot_least (f : X ⟶ observed (sum Y X)) {a : X ⟶ observed Y} (ha : unfold f a ≤ a) :
    elgot hb hN f ≤ a := by
  rw [le_iff_relates] at ha ⊢
  -- `{(x, y) | η y ≤ a x}` contains the returns and is closed under continuations
  let Q : Subobject (𝟙_ C ⊗ (X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier)) :=
    pull (lift (snd _ _ ≫ snd _ _ ≫ (omegaLift ρ Y.dcpo.A.carrier).defined)
      (snd _ _ ≫ fst _ _ ≫ a.map.f.arrow)) (Partial.dcpo Y.dcpo).A.matrix
  have hQ : ∀ {T : C} (t : T ⟶ 𝟙_ C) (x : T ⟶ X.dcpo.A.carrier) (y : T ⟶ Y.dcpo.A.carrier),
      Q.Factors (lift t (lift x y)) ↔ (Partial.dcpo Y.dcpo).A.relates
        (y ≫ (omegaLift ρ Y.dcpo.A.carrier).defined) (x ≫ a.map.f.arrow) := by
    intro T t x y
    rw [holds_pull, comp_lift, lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst_assoc]
  intro T x
  change (Partial.obj (omegaLift ρ) Y.dcpo.A).relates (x ≫ (elgot hb hN f).map.f.arrow)
    (x ≫ a.map.f.arrow)
  rw [elgot_arrow]
  refine (Partial.relates_iff _ _).mpr fun S e y hy => ?_
  rw [← Category.assoc] at hy
  obtain ⟨n, hn⟩ := (elgotArrow_value 𝒩 f (e ≫ x) y).mp hy
  have key := returnsIn_induction (f := equation f) Q
    (fun T t x y hr => (hQ _ _ _).mpr (by
      have k := ha x
      have hu : x ≫ (unfold f a).map.f.arrow =
          y ≫ (omegaLift ρ Y.dcpo.A.carrier).defined := by
        rw [unfold_arrow, hr.bind, coprod.inl_desc]
      rw [hu] at k
      exact k))
    (fun T t x x' y hc ih => (hQ _ _ _).mpr (by
      have k := ha x
      have hu : x ≫ (unfold f a).map.f.arrow = x' ≫ a.map.f.arrow := by
        rw [unfold_arrow, hc.bind, coprod.inr_desc]
      rw [hu] at k
      exact (Partial.dcpo Y.dcpo).A.trans ((hQ _ _ _).mp ih) k)) (toUnit S) hn
  have k := (hQ _ _ _).mp key
  obtain ⟨y', hy', hle⟩ := (Partial.eta_relates_iff _ _).mp k
  exact ⟨y', by rw [← Category.assoc]; exact hy', hle⟩

end ObservedDcpo

/-! ## The comparison with iteration in `AΣ` -/

namespace Partial

open ObservedDcpo (pts pointsFunctor)

variable [HasFiniteCoproducts C] [HasFiniteCoproducts (Admitted.doctrine ρ σ).Algebra]
variable {X Y : ObservedDcpo ρ σ} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable (hb : σ.Factors (Truth.bot ρ))

/-- **The computational equation `K f : K X → L_Σ(K Y + K X)` of an effective map
`f : X → (Y + X)⊥`**, read through `K(D⊥) ≅ L_Σ(K D)` and `K(Y + X) ≅ K Y + K X`. -/
def pointEquation (f : X ⟶ observed (ObservedDcpo.sum Y X)) : (pointAlgebra hD).obj X ⟶
    (algebraMonad hD L).obj ((pointAlgebra hD).obj Y ⨿ (pointAlgebra hD).obj X) :=
  (pointAlgebra hD).map f ≫ (comparisonIso hD L (ObservedDcpo.sum Y X)).hom ≫
    (algebraMonad hD L).map (sumPointsIso Y X hD hb).inv

/-- The underlying arrow `PtΣ X → L_Σ(PtΣ Y + PtΣ X)` of the computational equation. -/
def pointStep (f : X ⟶ observed (ObservedDcpo.sum Y X)) :
    (pts X : C) ⟶ (L ((pts Y : C) ⨿ (pts X : C))).obj :=
  equationArrow hD hb (pointEquation hD L hb f)

/-- The underlying arrow `PtΣ Y + PtΣ X ≅ PtΣ(Y + X)`. -/
def pointsSum (Y X : ObservedDcpo ρ σ) :
    (pts Y : C) ⨿ (pts X : C) ⟶ (pts (ObservedDcpo.sum Y X) : C) :=
  (AlgebraLift.splitIso hb ((pointAlgebra hD).obj Y) ((pointAlgebra hD).obj X)).inv ≫
    (sumPointsIso Y X hD hb).hom.f.arrow

/-- The inverse arrow `PtΣ(Y + X) ≅ PtΣ Y + PtΣ X`, before the sum of carriers is split. -/
def sumInverse (Y X : ObservedDcpo ρ σ) : (pts (ObservedDcpo.sum Y X) : C) ⟶
    ((pointAlgebra hD).obj Y ⨿ (pointAlgebra hD).obj X).A.carrier :=
  (sumPointsIso Y X hD hb).inv.f.arrow

/-- The identification of the carrier of the sum of algebras with the sum of carriers. -/
def splitPoints (Y X : ObservedDcpo ρ σ) :
    ((pointAlgebra hD).obj Y ⨿ (pointAlgebra hD).obj X).A.carrier ⟶ (pts Y : C) ⨿ (pts X : C) :=
  AlgebraLift.split hb ((pointAlgebra hD).obj Y) ((pointAlgebra hD).obj X)

theorem pointsSum_arrow (Y X : ObservedDcpo ρ σ) :
    pointsSum hD hb Y X ≫ (pts (ObservedDcpo.sum Y X)).arrow =
      coprod.map (pts Y).arrow (pts X).arrow := by
  have h₁ : (coprod.inl : (pointAlgebra hD).obj Y ⟶ _ ⨿ (pointAlgebra hD).obj X).f.arrow ≫
      (sumPointsIso Y X hD hb).hom.f.arrow = pointsFunctor.map (ObservedDcpo.sumInl Y X) :=
    congrArg (fun k => k.f.arrow) (inl_sumPointsIso Y X hD hb)
  have h₂ : (coprod.inr : (pointAlgebra hD).obj X ⟶ (pointAlgebra hD).obj Y ⨿ _).f.arrow ≫
      (sumPointsIso Y X hD hb).hom.f.arrow = pointsFunctor.map (ObservedDcpo.sumInr Y X) :=
    congrArg (fun k => k.f.arrow) (inr_sumPointsIso Y X hD hb)
  apply coprod.hom_ext
  · have e : coprod.inl ≫ pointsSum hD hb Y X = pointsFunctor.map (ObservedDcpo.sumInl Y X) := by
      rw [pointsSum, ← Category.assoc]
      refine (congrArg (· ≫ _) (coprod.inl_desc _ _)).trans h₁
    rw [← Category.assoc, e, ObservedDcpo.pointsFunctor_map_arrow, coprod.inl_map]
    rfl
  · have e : coprod.inr ≫ pointsSum hD hb Y X = pointsFunctor.map (ObservedDcpo.sumInr Y X) := by
      rw [pointsSum, ← Category.assoc]
      refine (congrArg (· ≫ _) (coprod.inr_desc _ _)).trans h₂
    rw [← Category.assoc, e, ObservedDcpo.pointsFunctor_map_arrow, coprod.inr_map]
    rfl

/-- The inverse of `pointsSum`. -/
theorem pointsSum_inv (Y X : ObservedDcpo ρ σ) :
    (sumInverse hD hb Y X ≫ splitPoints hD hb Y X) ≫ pointsSum hD hb Y X =
      𝟙 (pts (ObservedDcpo.sum Y X) : C) := by
  have h₁ : splitPoints hD hb Y X ≫ (AlgebraLift.splitIso hb ((pointAlgebra hD).obj Y)
      ((pointAlgebra hD).obj X)).inv = 𝟙 _ := (AlgebraLift.splitIso hb _ _).hom_inv_id
  have h₂ : sumInverse hD hb Y X ≫ (sumPointsIso Y X hD hb).hom.f.arrow = 𝟙 _ :=
    congrArg (fun k => k.f.arrow) (sumPointsIso Y X hD hb).inv_hom_id
  have e : splitPoints hD hb Y X ≫ pointsSum hD hb Y X =
      (sumPointsIso Y X hD hb).hom.f.arrow := by
    rw [pointsSum, ← Category.assoc, h₁]
    exact Category.id_comp _
  rw [Category.assoc, e]
  exact h₂

instance mono_pointsSum (Y X : ObservedDcpo ρ σ) : Mono (pointsSum hD hb Y X) := by
  have e : pointsSum hD hb Y X ≫ sumInverse hD hb Y X ≫ splitPoints hD hb Y X = 𝟙 _ := by
    have h₂ : (sumPointsIso Y X hD hb).hom.f.arrow ≫ sumInverse hD hb Y X = 𝟙 _ :=
      congrArg (fun k => k.f.arrow) (sumPointsIso Y X hD hb).hom_inv_id
    have h₁ : (AlgebraLift.splitIso hb ((pointAlgebra hD).obj Y)
        ((pointAlgebra hD).obj X)).inv ≫ splitPoints hD hb Y X = 𝟙 _ :=
      (AlgebraLift.splitIso hb _ _).inv_hom_id
    rw [pointsSum, Category.assoc, ← Category.assoc (Z := (pts Y : C) ⨿ (pts X : C))
      (sumPointsIso Y X hD hb).hom.f.arrow, h₂]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans h₁
  exact mono_of_mono_fac e

/-- The computational equation sends `x` to `λ(K f x)`, read in the sum of effective points. -/
theorem pointStep_eq (f : X ⟶ observed (ObservedDcpo.sum Y X)) :
    pointStep hD L hb f = (pointsFunctor.map f ≫ lambda (ObservedDcpo.sum Y X) hD L) ≫
      (liftingFunctor hD L).map (sumInverse hD hb Y X ≫ splitPoints hD hb Y X) := by
  have e : pointStep hD L hb f = (pointsFunctor.map f ≫ lambda (ObservedDcpo.sum Y X) hD L ≫
      (liftingFunctor hD L).map (sumInverse hD hb Y X)) ≫
        (liftingFunctor hD L).map (splitPoints hD hb Y X) := rfl
  rw [e, Functor.map_comp]
  simp only [Category.assoc]

/-- **The steps of `K f` are the steps of `f` at effective points.** -/
theorem equation_value (f : X ⟶ observed (ObservedDcpo.sum Y X)) (x : T ⟶ (pts X : C))
    (z : T ⟶ (pts Y : C) ⨿ (pts X : C)) :
    x ≫ pointStep hD L hb f = z ≫ (L ((pts Y : C) ⨿ (pts X : C))).defined ↔
      (x ≫ (pts X).arrow) ≫ ObservedDcpo.equation f =
        (z ≫ coprod.map (pts Y).arrow (pts X).arrow) ≫ (omegaLift ρ _).defined := by
  have hx : ((x ≫ pointsFunctor.map f) ≫ (pts (observed (ObservedDcpo.sum Y X))).arrow) =
      (x ≫ (pts X).arrow) ≫ ObservedDcpo.equation f := by
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, Category.assoc]
  rw [pointStep_eq, ← Category.assoc, map_value, ← hx, ← Category.assoc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ((lambda_value hD L _ w).mp hw).trans ?_
    have e : (w ≫ sumInverse hD hb Y X ≫ splitPoints hD hb Y X) ≫
        coprod.map (pts Y).arrow (pts X).arrow = w ≫ (pts (ObservedDcpo.sum Y X)).arrow := by
      rw [← pointsSum_arrow hD hb, Category.assoc w, ← Category.assoc
        (sumInverse hD hb Y X ≫ splitPoints hD hb Y X), pointsSum_inv, Category.id_comp]
    rw [e]
    rfl
  · intro h
    have e : (z ≫ pointsSum hD hb Y X) ≫ (pts (ObservedDcpo.sum Y X)).arrow =
        z ≫ coprod.map (pts Y).arrow (pts X).arrow := by
      rw [Category.assoc, pointsSum_arrow]
    refine ⟨z ≫ pointsSum hD hb Y X, (lambda_value hD L _ _).mpr (h.trans ?_), ?_⟩
    · rw [e]
      rfl
    · apply (cancel_mono (pointsSum hD hb Y X)).mp
      rw [Category.assoc (z ≫ pointsSum hD hb Y X), pointsSum_inv, Category.comp_id]

theorem equation_returns (f : X ⟶ observed (ObservedDcpo.sum Y X)) (x : T ⟶ (pts X : C))
    (y : T ⟶ (pts Y : C)) :
    Returns (omegaLift ρ) (ObservedDcpo.equation f) (x ≫ (pts X).arrow) (y ≫ (pts Y).arrow) ↔
      Returns L (pointStep hD L hb f) x y := by
  refine Iff.trans ?_ (equation_value hD L hb f x (y ≫ coprod.inl)).symm
  rw [Category.assoc y, coprod.inl_map, ← Category.assoc]
  exact Iff.rfl

theorem equation_continues (f : X ⟶ observed (ObservedDcpo.sum Y X)) (x : T ⟶ (pts X : C))
    (x' : T ⟶ X.dcpo.A.carrier) :
    Continues (omegaLift ρ) (ObservedDcpo.equation f) (x ≫ (pts X).arrow) x' ↔
      ∃ x₁ : T ⟶ (pts X : C), x₁ ≫ (pts X).arrow = x' ∧
        Continues L (pointStep hD L hb f) x x₁ := by
  have key : ∀ x₁ : T ⟶ (pts X : C),
      Continues (omegaLift ρ) (ObservedDcpo.equation f) (x ≫ (pts X).arrow) (x₁ ≫ (pts X).arrow) ↔
        Continues L (pointStep hD L hb f) x x₁ := by
    intro x₁
    refine Iff.trans ?_ (equation_value hD L hb f x (x₁ ≫ coprod.inr)).symm
    rw [Category.assoc x₁, coprod.inr_map, ← Category.assoc]
    exact Iff.rfl
  constructor
  · intro h
    -- the next state of an effective point is an effective point
    have hx : (x ≫ pointsFunctor.map f) ≫ (pts (observed (ObservedDcpo.sum Y X))).arrow =
        (x' ≫ coprod.inr) ≫ (omegaLift ρ _).defined := by
      rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, ← Category.assoc]
      exact h
    have hp : (pts X).Factors x' := (pts_inr Y X x').mp (factors_of_value hD hx)
    refine ⟨(pts X).factorThru x' hp, Subobject.factorThru_arrow _ _ _, (key _).mp ?_⟩
    rwa [Subobject.factorThru_arrow]
  · rintro ⟨x₁, rfl, h⟩
    exact (key x₁).mpr h

/-- The `n`-step returns of `K f` are those of `f` at effective points. -/
theorem equation_returnsIn (f : X ⟶ observed (ObservedDcpo.sum Y X)) (n : T ⟶ 𝒩.N)
    (x : T ⟶ (pts X : C)) (y : T ⟶ (pts Y : C)) :
    ReturnsIn (omegaLift ρ) 𝒩 (ObservedDcpo.equation f) n (x ≫ (pts X).arrow)
        (y ≫ (pts Y).arrow) ↔
      ReturnsIn L 𝒩 (pointStep hD L hb f) n x y :=
  returnsIn_iff_of_simulation (pts X).arrow (pts Y).arrow
    (fun _ x y => equation_returns hD L hb f x y) (fun _ x x' => equation_continues hD L hb f x x')
    n x y

/-- **The comparison preserves the approximants** `a₀ = ⊥`, `aₙ₊₁ = [η_Y, aₙ]⋆ f`. -/
theorem comparison_approx (f : X ⟶ observed (ObservedDcpo.sum Y X)) (n : T ⟶ 𝒩.N)
    (x : T ⟶ (pts X : C)) (y : T ⟶ (pts Y : C)) :
    lift n (x ≫ (pts X).arrow) ≫ approx 𝒩 isDominance_top (Subobject.top_factors _)
        (ObservedDcpo.equation f) =
        (y ≫ (pts Y).arrow) ≫ (omegaLift ρ Y.dcpo.A.carrier).defined ↔
      lift n x ≫ approx 𝒩 hD hb (pointStep hD L hb f) = y ≫ (L (pts Y : C)).defined := by
  rw [approx_value, approx_value]
  simp only [equation_returnsIn hD L hb]

/-- **Theorem 34.10, last clause: iteration in `AΣ` agrees with semantic lifting.** For an effective
map `f : X → (Y + X)⊥` of observed dcpos, the comparison `K(Y⊥) ≅ L_Σ(K Y)` carries the semantic
iteration `K(f‡)` to the iteration `(K f)‡` in `AΣ`. -/
theorem comparison_elgot (hN : Overt ρ σ 𝒩.N) (f : X ⟶ observed (ObservedDcpo.sum Y X)) :
    (pointAlgebra hD).map (ObservedDcpo.elgot hb hN f) ≫ (comparisonIso hD L Y).hom =
      iterateHom hD hb hN (pointEquation hD L hb f) := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [iterateHom_arrow]
  change pointsFunctor.map (ObservedDcpo.elgot hb hN f) ≫ lambda Y hD L =
    FiniteReturns.iterate hD hb hN (pointStep hD L hb f)
  refine (L (pts Y : C)).hom_ext fun x y => ?_
  rw [← Category.assoc, lambda_value, Category.assoc, ObservedDcpo.pointsFunctor_map_arrow,
    ObservedDcpo.elgot_arrow, ← Category.assoc, ObservedDcpo.elgotArrow_value]
  refine Iff.trans ?_ (iterate_value hD hb hN _ x y).symm
  simp only [equation_returnsIn hD L hb]

end Partial

end EffectiveDomainTheory
