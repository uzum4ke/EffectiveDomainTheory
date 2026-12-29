import EffectiveDomainTheory.PartialFunctions.Recursion.ElgotIteration

/-!
# Finite paths through a partial transition (§34.5 and §34.7)

Let `f : X → L_Σ(Y + U)`. Its two branches are the partial maps `X ⇀ Y` and `X ⇀ U`
(`FiniteReturns.exitMap`, `FiniteReturns.nextMap`), with values `FiniteReturns.exitMap_value` and
`FiniteReturns.nextMap_value`.

* **Powers.** A partial map `b : U ⇀ U` has the powers `bⁿ : U ⇀ U`, as one arrow
  `N × U → L_Σ U` (`FiniteReturns.power`). They satisfy `b⁰ = id` and
  `bⁿ⁺¹ = b ∘ bⁿ = bⁿ ∘ b` (`power_zero`, `power_succ_value`, `power_succ_value'`) and
  `bᵐ⁺ⁿ = bᵐ ∘ bⁿ` (`power_add_value`), which concatenates finite paths.
* **Exact returns are complete paths.** For `f : U → L_Σ(Y + U)` with branches `b : U ⇀ U` and
  `c : U ⇀ Y`, the relation `R_n` of Definition 34.9 is the graph of `c ∘ bⁿ`
  (`returnsIn_iff_power`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T U V W X Y Z Γ Δ : C}

namespace FiniteReturns

open PartialMapClassifier (bind bind_value unit_bind bind_unit pairWith pairWith_value)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-! ## The branches of a transition -/

section Branches

variable [HasFiniteCoproducts C]

/-- `[η, ⊥](w) = η(y)` exactly when `w = inl y`. -/
theorem desc_undefined_right (w : T ⟶ Y ⨿ U) (y : T ⟶ Y) :
    w ≫ coprod.desc (L Y).defined (toUnit U ≫ undefined L hD hb Y) = y ≫ (L Y).defined ↔
      w = y ≫ coprod.inl := by
  constructor
  · intro h
    refine (FiniteSums.coprod_isDisjointUnion ρ Y U).hom_ext_cases w ?_ ?_
    · intro S e y' hy'
      have k : y' ≫ (L Y).defined = (e ≫ y) ≫ (L Y).defined := by
        rw [Category.assoc, ← h, ← Category.assoc, hy', Category.assoc, coprod.inl_desc]
      rw [hy', (cancel_mono _).mp k, Category.assoc]
    · intro S e u hu
      have k : (u ≫ toUnit U) ≫ undefined L hD hb Y = (e ≫ y) ≫ (L Y).defined := by
        rw [Category.assoc e, ← h, ← Category.assoc e, hu, Category.assoc, Category.assoc,
          coprod.inr_desc]
      exact FiniteSums.eq_of_degenerate ((undefined_value hD hb _ _).mp k) _ _
  · rintro rfl
    rw [Category.assoc, coprod.inl_desc]

/-- `[⊥, η](w) = η(u)` exactly when `w = inr u`. -/
theorem desc_undefined_left (w : T ⟶ Y ⨿ U) (u : T ⟶ U) :
    w ≫ coprod.desc (toUnit Y ≫ undefined L hD hb U) (L U).defined = u ≫ (L U).defined ↔
      w = u ≫ coprod.inr := by
  constructor
  · intro h
    refine (FiniteSums.coprod_isDisjointUnion ρ Y U).hom_ext_cases w ?_ ?_
    · intro S e y hy
      have k : (y ≫ toUnit Y) ≫ undefined L hD hb U = (e ≫ u) ≫ (L U).defined := by
        rw [Category.assoc e, ← h, ← Category.assoc e, hy, Category.assoc, Category.assoc,
          coprod.inl_desc]
      exact FiniteSums.eq_of_degenerate ((undefined_value hD hb _ _).mp k) _ _
    · intro S e u' hu'
      have k : u' ≫ (L U).defined = (e ≫ u) ≫ (L U).defined := by
        rw [Category.assoc, ← h, ← Category.assoc, hu', Category.assoc, coprod.inr_desc]
      rw [hu', (cancel_mono _).mp k, Category.assoc]
  · rintro rfl
    rw [Category.assoc, coprod.inr_desc]

/-- **The exit branch** `X ⇀ Y` of `f : X → L_Σ(Y + U)`. -/
def exitMap (f : X ⟶ (L (Y ⨿ U)).obj) : X ⟶ (L Y).obj :=
  f ≫ bind hD L (coprod.desc (L Y).defined (toUnit U ≫ undefined L hD hb Y))

/-- **The continuation branch** `X ⇀ U` of `f : X → L_Σ(Y + U)`. -/
def nextMap (f : X ⟶ (L (Y ⨿ U)).obj) : X ⟶ (L U).obj :=
  f ≫ bind hD L (coprod.desc (toUnit Y ≫ undefined L hD hb U) (L U).defined)

variable (f : X ⟶ (L (Y ⨿ U)).obj)

theorem exitMap_value (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ exitMap hD hb f = y ≫ (L Y).defined ↔
      x ≫ f = (y ≫ coprod.inl) ≫ (L (Y ⨿ U)).defined := by
  rw [exitMap, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [hw, (desc_undefined_right hD hb w y).mp h]
  · exact fun h => ⟨_, h, (desc_undefined_right hD hb _ y).mpr rfl⟩

theorem nextMap_value (x : T ⟶ X) (u : T ⟶ U) :
    x ≫ nextMap hD hb f = u ≫ (L U).defined ↔
      x ≫ f = (u ≫ coprod.inr) ≫ (L (Y ⨿ U)).defined := by
  rw [nextMap, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [hw, (desc_undefined_left hD hb w u).mp h]
  · exact fun h => ⟨_, h, (desc_undefined_left hD hb _ u).mpr rfl⟩

/-- The two branches have disjoint domains. -/
theorem exit_next_disjoint {x : T ⟶ X} {y : T ⟶ Y} {u : T ⟶ U}
    (h : x ≫ exitMap hD hb f = y ≫ (L Y).defined)
    (h' : x ≫ nextMap hD hb f = u ≫ (L U).defined) : Truth.Degenerate ρ T := by
  rw [exitMap_value] at h
  rw [nextMap_value] at h'
  exact (FiniteSums.coprod_isDisjointUnion ρ Y U).disjoint y u
    ((cancel_mono (L (Y ⨿ U)).defined).mp (h.symm.trans h'))

/-- Where `f` is defined it exits or continues. -/
theorem exit_or_next {x : T ⟶ X} {w : T ⟶ Y ⨿ U} (hw : x ≫ f = w ≫ (L (Y ⨿ U)).defined)
    {R : Subobject Γ} {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y),
      (e ≫ x) ≫ exitMap hD hb f = y ≫ (L Y).defined → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ U),
      (e ≫ x) ≫ nextMap hD hb f = u ≫ (L U).defined → R.Factors (e ≫ q)) : R.Factors q := by
  refine (FiniteSums.coprod_isDisjointUnion ρ Y U).cases w (fun S e y hy => h₁ e y ?_)
    (fun S e u hu => h₂ e u ?_)
  · rw [exitMap_value, Category.assoc, hw, ← Category.assoc, hy]
  · rw [nextMap_value, Category.assoc, hw, ← Category.assoc, hu]

end Branches

/-! ## Kleisli extension of a family -/

omit [MonoidalClosed C] in
/-- `g(t) >>= p(n, −)` is defined with value `z` exactly when `g` has a value `v` with
`p(n, v) = η(z)`. -/
theorem pairWith_bind_value (n : T ⟶ W) (g : T ⟶ (L U).obj) (p : W ⊗ U ⟶ (L Z).obj)
    (z : T ⟶ Z) : pairWith L n g ≫ bind hD L p = z ≫ (L Z).defined ↔
      ∃ v : T ⟶ U, g = v ≫ (L U).defined ∧ lift n v ≫ p = z ≫ (L Z).defined := by
  rw [bind_value]
  have e : ∀ w : T ⟶ W ⊗ U, pairWith L n g = w ≫ (L (W ⊗ U)).defined ↔
      n = w ≫ fst _ _ ∧ g = (w ≫ snd _ _) ≫ (L U).defined := fun w => by
    have h := pairWith_value L n g (𝟙 T) w
    rwa [Category.id_comp, Category.id_comp, Category.id_comp] at h
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨h₁, h₂⟩ := (e w).mp hw
    refine ⟨w ≫ snd _ _, h₂, ?_⟩
    rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
    exact h
  · rintro ⟨v, hv, h⟩
    exact ⟨lift n v, (e _).mpr ⟨by rw [lift_fst], by rw [lift_snd]; exact hv⟩, h⟩

/-! ## Powers of a partial map -/

section Powers

variable (b : U ⟶ (L U).obj)

variable (𝒩) in
/-- **The powers** `(n, u) ↦ bⁿ(u)` of a partial map `b : U ⇀ U`. -/
def power : 𝒩.N ⊗ U ⟶ (L U).obj := 𝒩.iter (L U).defined (bind hD L b)

/-- `b⁰(u) = u`. -/
theorem power_zero (u : T ⟶ U) :
    lift (𝒩.zeroAt T) u ≫ power 𝒩 hD b = u ≫ (L U).defined := by
  rw [power, NumeralObject.iter_zero]

theorem power_succ (n : T ⟶ 𝒩.N) (u : T ⟶ U) : lift (n ≫ 𝒩.succ) u ≫ power 𝒩 hD b =
    (lift n u ≫ power 𝒩 hD b) ≫ bind hD L b := by
  rw [power, NumeralObject.iter_succ, Category.assoc]

theorem power_zero_value (u u' : T ⟶ U) :
    lift (𝒩.zeroAt T) u ≫ power 𝒩 hD b = u' ≫ (L U).defined ↔ u = u' := by
  rw [power_zero, cancel_mono]

/-- `bⁿ⁺¹(u) = u'` exactly when `bⁿ(u) = v` and `b(v) = u'`. -/
theorem power_succ_value (n : T ⟶ 𝒩.N) (u u' : T ⟶ U) :
    lift (n ≫ 𝒩.succ) u ≫ power 𝒩 hD b = u' ≫ (L U).defined ↔
      ∃ v : T ⟶ U, lift n u ≫ power 𝒩 hD b = v ≫ (L U).defined ∧
        v ≫ b = u' ≫ (L U).defined := by
  rw [power_succ, bind_value]

variable (𝒩) in
/-- **`bᵐ⁺ⁿ = bᵐ ∘ bⁿ`.** -/
theorem power_add : lift (lift (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ fst _ _) ≫ 𝒩.add)
      (snd _ _ ≫ snd _ _) ≫ power 𝒩 hD b =
    pairWith L (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) := by
  have h₁ : lift (lift (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ fst _ _) ≫ 𝒩.add) (snd _ _ ≫ snd _ _) ≫
      power 𝒩 hD b = 𝒩.iter (power 𝒩 hD b) (bind hD L b) := by
    refine 𝒩.iter_unique _ _ _ (fun T γ => ?_) (fun T n γ => ?_)
    · rw [← Category.assoc, comp_lift, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
        lift_snd_assoc, NumeralObject.zero_add, ← comp_lift, lift_fst_snd, Category.comp_id]
    · simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
      rw [NumeralObject.succ_add, power_succ]
  have h₂ : pairWith L (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ power 𝒩 hD b) ≫
      bind hD L (power 𝒩 hD b) = 𝒩.iter (power 𝒩 hD b) (bind hD L b) := by
    have e : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ 𝒩.N ⊗ U),
        lift n γ ≫ pairWith L (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ power 𝒩 hD b) ≫
          bind hD L (power 𝒩 hD b) =
            pairWith L n (γ ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) := by
      intro T n γ
      rw [← Category.assoc]
      congr 1
      rw [pairWith, pairWith, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
    refine 𝒩.iter_unique _ _ _ (fun T γ => ?_) (fun T n γ => ?_)
    · rw [e]
      refine PartialMapClassifier.hom_ext _ fun w z => ?_
      have k : w ≫ pairWith L (𝒩.zeroAt T) (γ ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) =
          pairWith L (𝒩.zeroAt _) ((w ≫ γ) ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) := by
        rw [← e, ← Category.assoc, comp_lift, NumeralObject.comp_zeroAt, e]
      rw [k, pairWith_bind_value, ← Category.assoc]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [power_zero_value] at h
        rw [hv, h]
      · exact fun h => ⟨z, h, power_zero hD b z⟩
    · rw [e, ← Category.assoc, e]
      refine PartialMapClassifier.hom_ext _ fun w z => ?_
      have k : ∀ m : T ⟶ 𝒩.N,
          w ≫ pairWith L m (γ ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) =
            pairWith L (w ≫ m) ((w ≫ γ) ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) := by
        intro m
        rw [← e, ← Category.assoc, comp_lift, e]
      rw [k, pairWith_bind_value, ← Category.assoc w n, ← Category.assoc w, k, bind_value]
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨v', hv', h'⟩ := (power_succ_value hD b _ _ _).mp h
        exact ⟨v', (pairWith_bind_value hD _ _ _ _).mpr ⟨v, hv, hv'⟩, h'⟩
      · rintro ⟨v', hv', h'⟩
        obtain ⟨v, hv, h⟩ := (pairWith_bind_value hD _ _ _ _).mp hv'
        exact ⟨v, hv, (power_succ_value hD b _ _ _).mpr ⟨v', h, h'⟩⟩
  exact h₁.trans h₂.symm

/-- A path of length `m + n` is a path of length `n` followed by one of length `m`. -/
theorem power_add_value (m n : T ⟶ 𝒩.N) (u u' : T ⟶ U) :
    lift (lift m n ≫ 𝒩.add) u ≫ power 𝒩 hD b = u' ≫ (L U).defined ↔
      ∃ v : T ⟶ U, lift n u ≫ power 𝒩 hD b = v ≫ (L U).defined ∧
        lift m v ≫ power 𝒩 hD b = u' ≫ (L U).defined := by
  have h := congrArg (fun t => lift m (lift n u) ≫ t) (power_add 𝒩 hD b)
  have e₁ : lift m (lift n u) ≫ lift (lift (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ fst _ _) ≫ 𝒩.add)
      (snd _ _ ≫ snd _ _) ≫ power 𝒩 hD b = lift (lift m n ≫ 𝒩.add) u ≫ power 𝒩 hD b := by
    rw [← Category.assoc, comp_lift, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
      lift_snd_assoc, lift_fst, lift_snd]
  have e₂ : lift m (lift n u) ≫ pairWith L (fst 𝒩.N (𝒩.N ⊗ U)) (snd _ _ ≫ power 𝒩 hD b) ≫
      bind hD L (power 𝒩 hD b) =
        pairWith L m (lift n u ≫ power 𝒩 hD b) ≫ bind hD L (power 𝒩 hD b) := by
    rw [← Category.assoc]
    congr 1
    rw [pairWith, pairWith, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
  have h' := e₁.symm.trans (h.trans e₂)
  rw [h', pairWith_bind_value]

/-- `bⁿ⁺¹(u) = u'` exactly when `b(u) = v` and `bⁿ(v) = u'`. -/
theorem power_succ_value' (n : T ⟶ 𝒩.N) (u u' : T ⟶ U) :
    lift (n ≫ 𝒩.succ) u ≫ power 𝒩 hD b = u' ≫ (L U).defined ↔
      ∃ v : T ⟶ U, u ≫ b = v ≫ (L U).defined ∧
        lift n v ≫ power 𝒩 hD b = u' ≫ (L U).defined := by
  have e : n ≫ 𝒩.succ = lift n (𝒩.zeroAt T ≫ 𝒩.succ) ≫ 𝒩.add := by
    rw [NumeralObject.add_succ, NumeralObject.add_zero]
  rw [e, power_add_value]
  refine exists_congr fun v => and_congr_left fun _ => ?_
  rw [power_succ_value]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [power_zero_value] at hw
    rw [hw, h]
  · exact fun h => ⟨u, power_zero hD b u, h⟩

/-- The endpoint of a path is determined by its length and its start. -/
theorem power_unique {n : T ⟶ 𝒩.N} {u v v' : T ⟶ U}
    (h : lift n u ≫ power 𝒩 hD b = v ≫ (L U).defined)
    (h' : lift n u ≫ power 𝒩 hD b = v' ≫ (L U).defined) : v = v' :=
  (cancel_mono (L U).defined).mp (h.symm.trans h')

end Powers

/-! ## Exact returns are complete paths -/

section Complete

variable [HasFiniteCoproducts C] (f : U ⟶ (L (Y ⨿ U)).obj)

theorem returns_iff_exitMap (u : T ⟶ U) (y : T ⟶ Y) :
    Returns L f u y ↔ u ≫ exitMap hD hb f = y ≫ (L Y).defined :=
  (exitMap_value hD hb f u y).symm

theorem continues_iff_nextMap (u u' : T ⟶ U) :
    Continues L f u u' ↔ u ≫ nextMap hD hb f = u' ≫ (L U).defined :=
  (nextMap_value hD hb f u u').symm

/-- `c(bⁿ(u)) = y` exactly when `bⁿ(u) = v` and `c(v) = y`. -/
theorem power_exit_value (n : T ⟶ 𝒩.N) (u : T ⟶ U) (y : T ⟶ Y) :
    (lift n u ≫ power 𝒩 hD (nextMap hD hb f)) ≫ bind hD L (exitMap hD hb f) =
        y ≫ (L Y).defined ↔
      ∃ v : T ⟶ U, lift n u ≫ power 𝒩 hD (nextMap hD hb f) = v ≫ (L U).defined ∧
        Returns L f v y := by
  rw [bind_value]
  exact exists_congr fun v => and_congr_right fun _ => (returns_iff_exitMap hD hb f v y).symm

/-- **The exact return relation `R_n` is the graph of `c ∘ bⁿ`.** -/
theorem returnsIn_iff_power (n : T ⟶ 𝒩.N) (u : T ⟶ U) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 f n u y ↔
      (lift n u ≫ power 𝒩 hD (nextMap hD hb f)) ≫ bind hD L (exitMap hD hb f) =
        y ≫ (L Y).defined := by
  let R : Subobject (𝒩.N ⊗ (U ⊗ Y)) := equalizerSubobject
    ((lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ power 𝒩 hD (nextMap hD hb f)) ≫
      bind hD L (exitMap hD hb f)) ((snd _ _ ≫ snd _ _) ≫ (L Y).defined)
  have hR : ∀ {T : C} (n : T ⟶ 𝒩.N) (u : T ⟶ U) (y : T ⟶ Y),
      R.Factors (lift n (lift u y)) ↔
        (lift n u ≫ power 𝒩 hD (nextMap hD hb f)) ≫ bind hD L (exitMap hD hb f) =
          y ≫ (L Y).defined := by
    intro T n u y
    rw [equalizerSubobject_factors_iff]
    simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]
  have e : R = returns L 𝒩 f := by
    refine returns_unique L 𝒩 f R (fun T u y => ?_) (fun T n u y => ?_)
    · rw [hR, power_exit_value]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [power_zero_value] at hv
        rwa [hv]
      · exact fun h => ⟨u, power_zero hD _ u, h⟩
    · rw [hR, power_exit_value]
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨w, hw, hv'⟩ := (power_succ_value' hD _ n u v).mp hv
        exact ⟨w, (continues_iff_nextMap hD hb f u w).mpr hw,
          (hR n w y).mpr ((power_exit_value hD hb f n w y).mpr ⟨v, hv', h⟩)⟩
      · rintro ⟨w, hw, h⟩
        obtain ⟨v, hv, h'⟩ := (power_exit_value hD hb f n w y).mp ((hR n w y).mp h)
        exact ⟨v, (power_succ_value' hD _ n u v).mpr
          ⟨w, (continues_iff_nextMap hD hb f u w).mp hw, hv⟩, h'⟩
  rw [ReturnsIn, ← e]
  exact hR n u y

end Complete

end FiniteReturns

end EffectiveDomainTheory
