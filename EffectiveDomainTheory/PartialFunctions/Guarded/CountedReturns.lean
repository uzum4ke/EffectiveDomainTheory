import EffectiveDomainTheory.PartialFunctions.Guarded.PassageCount
import EffectiveDomainTheory.PartialFunctions.Guarded.ReturnMaps

/-!
# Feedback with a prescribed number of passages (Corollary 36.16, the countdown)

Let `e : X ⇀ Y` be a partial map, let `r : X → I` retain a part of the input, and let
`c : I × Y → N` be any map. There is a feedback map with the interface `U' = Y × N` whose trace is
`e` and which passes through the interface exactly `c(r(x), e(x))` times.

* `FiniteReturns.countStep`: `s : U' → Y + U'` with `s(y, 0) = ι₁ y` and `s(y, k + 1) = ι₂(y, k)`.
  From `(y, k)` it returns `y` after `k` continuations, and nothing else
  (`FiniteReturns.countDown_returnsIn_iff`).
* `FiniteReturns.routeStep`: `h : X + U' → LΣ(Y + U')`. On an input `x` evaluate `e(x)`, retain
  `r(x)` and send the result `y` to `s(y, c(r(x), y))`. On the interface use `s` itself.
* `FiniteReturns.routeStep_path`: the `n`-th of the paths `d, c a, c b a, …` leads from `x` to `y`
  exactly when `e(x) = y` and `c(r(x), y) = n`. For `c = 0` the return is direct, and for `k + 1`
  the first crossing leaves `k` more.
* `FiniteReturns.routeStep_trace`: **the trace is `e`**, and `FiniteReturns.routeStep_passages`:
  **the number of passages is `c(r(x), e(x))`**.
* `AlgebraTrace.exists_routeStep`: if `X` is an algebra, `e : X → LΣ(disc Y)` and `r : X → disc I`
  are algebra morphisms, then `h` is an algebra morphism `X + disc U' → LΣ(disc Y + disc U')`. The
  numerical maps have discrete source, the strength is an algebra morphism, and the sum is the
  coproduct of algebras.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic FiniteSums

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {S T I X Y : C}

namespace FiniteReturns

open InverseDiagram

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}

/-! ## The countdown carrying a value -/

variable (Y 𝒩) in
/-- `s : Y × N → Y + (Y × N)`, with `s(y, 0) = ι₁ y` and `s(y, k + 1) = ι₂(y, k)`. -/
def countStep : Y ⊗ 𝒩.N ⟶ Y ⨿ (Y ⊗ 𝒩.N) :=
  lift (snd _ _) (fst _ _) ≫
    𝒩.natCases coprod.inl (lift (snd _ _) (fst _ _) ≫ coprod.inr)

omit [Regular C] in
theorem countStep_zero (y : T ⟶ Y) : lift y (𝒩.zeroAt T) ≫ countStep Y 𝒩 = y ≫ coprod.inl := by
  rw [countStep, comp_lift_assoc, lift_snd, lift_fst, 𝒩.natCases_zero]

theorem countStep_succ (y : T ⟶ Y) (k : T ⟶ 𝒩.N) :
    lift y (k ≫ 𝒩.succ) ≫ countStep Y 𝒩 = lift y k ≫ coprod.inr := by
  rw [countStep, comp_lift_assoc, lift_snd, lift_fst, 𝒩.natCases_succ, comp_lift_assoc, lift_snd,
    lift_fst]

variable (ρ) in
include ρ in
/-- `s(y, k) = ι₁ y'` exactly when `k = 0` and `y' = y`. -/
theorem countStep_inl_iff (y y' : T ⟶ Y) (k : T ⟶ 𝒩.N) :
    lift y k ≫ countStep Y 𝒩 = y' ≫ coprod.inl ↔ k = 𝒩.zeroAt T ∧ y' = y := by
  have hm := (coprod_isDisjointUnion ρ Y (Y ⊗ 𝒩.N)).mono_left
  constructor
  · intro h
    obtain rfl : k = 𝒩.zeroAt T := 𝒩.hom_ext_on ρ k
      (fun S e he => by rw [he, NumeralObject.comp_zeroAt])
      (fun S e l hl => by
        have h' := congrArg (e ≫ ·) h
        simp only [← Category.assoc, comp_lift, hl] at h'
        rw [countStep_succ] at h'
        exact eq_of_degenerate ((coprod_isDisjointUnion ρ Y (Y ⊗ 𝒩.N)).disjoint _ _ h'.symm) _ _)
    rw [countStep_zero] at h
    exact ⟨rfl, ((cancel_mono _).mp h).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact countStep_zero y'

variable (ρ) in
include ρ in
/-- `s(y, k) = ι₂(y', k')` exactly when `k = k' + 1` and `y' = y`. -/
theorem countStep_inr_iff (y y' : T ⟶ Y) (k k' : T ⟶ 𝒩.N) :
    lift y k ≫ countStep Y 𝒩 = lift y' k' ≫ coprod.inr ↔ k = k' ≫ 𝒩.succ ∧ y' = y := by
  have hm := (coprod_isDisjointUnion ρ Y (Y ⊗ 𝒩.N)).mono_right
  constructor
  · intro h
    have key : ∀ ⦃S : C⦄ (e : S ⟶ T), (e ≫ k = 𝒩.zeroAt S → Truth.Degenerate ρ S) ∧
        ∀ l : S ⟶ 𝒩.N, e ≫ k = l ≫ 𝒩.succ → e ≫ k' = l ∧ e ≫ y' = e ≫ y := fun S e => by
      have h' := congrArg (e ≫ ·) h
      simp only [← Category.assoc, comp_lift] at h'
      constructor
      · intro hk
        rw [hk, countStep_zero] at h'
        exact (coprod_isDisjointUnion ρ Y (Y ⊗ 𝒩.N)).disjoint _ _ h'
      · intro l hl
        rw [hl, countStep_succ] at h'
        have k₀ := (cancel_mono _).mp h'
        exact ⟨by simpa using (congrArg (· ≫ snd _ _) k₀).symm,
          by simpa using (congrArg (· ≫ fst _ _) k₀).symm⟩
    exact ⟨𝒩.hom_ext_on ρ k (fun S e he => eq_of_degenerate ((key e).1 he) _ _)
        (fun S e l hl => by rw [← Category.assoc, ((key e).2 l hl).1, hl]),
      𝒩.hom_ext_on ρ k (fun S e he => eq_of_degenerate ((key e).1 he) _ _)
        (fun S e l hl => ((key e).2 l hl).2)⟩
  · rintro ⟨rfl, rfl⟩
    exact countStep_succ y' k'

variable (L 𝒩 Y) in
/-- The countdown as a step on the interface, `Y × N → LΣ(Y + Y × N)`. -/
def countDown : Y ⊗ 𝒩.N ⟶ (L (Y ⨿ (Y ⊗ 𝒩.N))).obj := countStep Y 𝒩 ≫ (L _).defined

theorem countDown_returns_iff (y y' : T ⟶ Y) (k : T ⟶ 𝒩.N) :
    Returns L (countDown Y L 𝒩) (lift y k) y' ↔ k = 𝒩.zeroAt T ∧ y' = y := by
  rw [← countStep_inl_iff ρ]
  change _ ≫ countStep Y 𝒩 ≫ _ = _ ↔ _
  rw [← Category.assoc, cancel_mono]

theorem countDown_continues_iff (y y' : T ⟶ Y) (k k' : T ⟶ 𝒩.N) :
    Continues L (countDown Y L 𝒩) (lift y k) (lift y' k') ↔ k = k' ≫ 𝒩.succ ∧ y' = y := by
  rw [← countStep_inr_iff ρ]
  change _ ≫ countStep Y 𝒩 ≫ _ = _ ↔ _
  rw [← Category.assoc, cancel_mono]

/-- **From `(y, k)` the countdown returns `y` after `k` continuations**, and nothing else. -/
theorem countDown_returnsIn_iff (n : T ⟶ 𝒩.N) (y y' : T ⟶ Y) (k : T ⟶ 𝒩.N) :
    ReturnsIn L 𝒩 (countDown Y L 𝒩) n (lift y k) y' ↔ k = n ∧ y' = y := by
  let R : Subobject (𝒩.N ⊗ ((Y ⊗ 𝒩.N) ⊗ Y)) :=
    equalizerSubobject (snd _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _) ⊓
      equalizerSubobject (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _)
  have hR : ∀ {S : C} (n k : S ⟶ 𝒩.N) (y y' : S ⟶ Y),
      R.Factors (lift n (lift (lift y k) y')) ↔ k = n ∧ y' = y := fun n k y y' => by
    refine (holds_inf ..).trans (and_congr ?_ ?_)
    · rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst_assoc, lift_snd, lift_fst]
    · rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_snd, lift_snd_assoc, lift_fst_assoc,
        lift_fst]
  have eta : ∀ {S : C} (x : S ⟶ Y ⊗ 𝒩.N), ∃ y k, x = lift y k := fun x =>
    ⟨x ≫ fst _ _, x ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  have key := returns_unique L 𝒩 (countDown Y L 𝒩) R
    (fun S x y => by
      obtain ⟨y₀, k, rfl⟩ := eta x
      exact (hR _ _ _ _).trans (countDown_returns_iff y₀ y k).symm)
    (fun S n x y => by
      obtain ⟨y₀, k, rfl⟩ := eta x
      refine (hR _ _ _ _).trans ⟨fun ⟨hk, hy⟩ => ⟨lift y₀ n,
        (countDown_continues_iff _ _ _ _).mpr ⟨hk, rfl⟩, (hR _ _ _ _).mpr ⟨rfl, hy⟩⟩, ?_⟩
      rintro ⟨x', hc, hr⟩
      obtain ⟨y₁, k', rfl⟩ := eta x'
      obtain ⟨rfl, hy⟩ := (hR _ _ _ _).mp hr
      obtain ⟨hk, hy'⟩ := (countDown_continues_iff _ _ _ _).mp hc
      exact ⟨hk, hy.trans hy'⟩)
  change (returns L 𝒩 (countDown Y L 𝒩)).Factors _ ↔ _
  rw [← key, hR]

/-! ## Routing the result -/

section Route

variable (hD : IsDominance ρ σ) (r : X ⟶ I) (e : X ⟶ (L Y).obj) (c : I ⊗ Y ⟶ 𝒩.N)

/-- The map `(i, y) ↦ s(y, c(i, y))`. -/
def routeResult (c : I ⊗ Y ⟶ 𝒩.N) : I ⊗ Y ⟶ Y ⨿ (Y ⊗ 𝒩.N) := lift (snd _ _) c ≫ countStep Y 𝒩

/-- **The feedback map** `h : X + U' → LΣ(Y + U')`: on `x`, evaluate `e(x)`, retain `r(x)`, and send
the result `y` to `s(y, c(r(x), y))`; on the interface use `s`. -/
def routeStep : X ⨿ (Y ⊗ 𝒩.N) ⟶ (L (Y ⨿ (Y ⊗ 𝒩.N))).obj :=
  coprod.desc (lift r e ≫ PartialMapClassifier.strength L I Y ≫
    (PartialMapClassifier.liftingFunctor hD L).map (routeResult c)) (countDown Y L 𝒩)

theorem inr_routeStep : coprod.inr ≫ routeStep hD r e c = countDown Y L 𝒩 := coprod.inr_desc _ _

/-- The step at `x` has the value `w` exactly when `e(x)` has a value `y` with
`s(y, c(r(x), y)) = w`. -/
theorem routeStep_value (x : T ⟶ X) (w : T ⟶ Y ⨿ (Y ⊗ 𝒩.N)) :
    (x ≫ coprod.inl) ≫ routeStep hD r e c = w ≫ (L _).defined ↔ ∃ y : T ⟶ Y,
      x ≫ e = y ≫ (L Y).defined ∧ lift y (lift (x ≫ r) y ≫ c) ≫ countStep Y 𝒩 = w := by
  have h : (x ≫ coprod.inl) ≫ routeStep hD r e c =
      (lift (x ≫ r) (x ≫ e) ≫ PartialMapClassifier.strength L I Y) ≫
        (PartialMapClassifier.liftingFunctor hD L).map (routeResult c) := by
    rw [routeStep, Category.assoc, coprod.inl_desc, comp_lift_assoc, Category.assoc]
  rw [h, Partial.map_value hD]
  have hr : ∀ (i : T ⟶ I) (y : T ⟶ Y), lift i y ≫ routeResult c =
      lift y (lift i y ≫ c) ≫ countStep Y 𝒩 := fun i y => by
    rw [routeResult, comp_lift_assoc, lift_snd]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value L _ _).mp hp
    rw [lift_fst] at h₁
    rw [lift_snd] at h₂
    refine ⟨p ≫ snd _ _, h₂, ?_⟩
    rw [h₁, ← hr, ← comp_lift, lift_fst_snd, Category.comp_id]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨lift (x ≫ r) y, (Partial.strength_value L _ _).mpr
      ⟨by rw [lift_fst, lift_fst], by rw [lift_snd, lift_snd, hy]⟩, (hr _ _).symm⟩

variable (hb : σ.Factors (Truth.bot ρ))

/-- The direct exit: `e(x) = y` with the count `0`. -/
theorem routeStep_direct (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ branchD hD hb (routeStep hD r e c) = y ≫ (L Y).defined ↔
      x ≫ e = y ≫ (L Y).defined ∧ lift (x ≫ r) y ≫ c = 𝒩.zeroAt T := by
  rw [exitMap_value, ← Category.assoc, routeStep_value]
  constructor
  · rintro ⟨y', hy', h⟩
    obtain ⟨h₁, rfl⟩ := (countStep_inl_iff ρ _ _ _).mp h
    exact ⟨hy', h₁⟩
  · rintro ⟨hy, h⟩
    exact ⟨y, hy, (countStep_inl_iff ρ _ _ _).mpr ⟨h, rfl⟩⟩

/-- **The paths of the feedback map**: the `n`-th path leads from `x` to `y` exactly when `e(x) = y`
and `c(r(x), y) = n`. -/
theorem routeStep_path (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    lift n x ≫ TraceHistory.pathMap 𝒩 hD hb (routeStep hD r e c) = y ≫ (L Y).defined ↔
      x ≫ e = y ≫ (L Y).defined ∧ lift (x ≫ r) y ≫ c = n := by
  have h0 : ∀ {S : C} (x : S ⟶ X) (y : S ⟶ Y),
      lift (𝒩.zeroAt S) x ≫ TraceHistory.pathMap 𝒩 hD hb (routeStep hD r e c) =
        y ≫ (L Y).defined ↔ x ≫ e = y ≫ (L Y).defined ∧ lift (x ≫ r) y ≫ c = 𝒩.zeroAt S :=
    fun x y => by rw [path_zero, routeStep_direct]
  have hs : ∀ {S : C} (n : S ⟶ 𝒩.N) (x : S ⟶ X) (y : S ⟶ Y),
      lift (n ≫ 𝒩.succ) x ≫ TraceHistory.pathMap 𝒩 hD hb (routeStep hD r e c) =
        y ≫ (L Y).defined ↔ x ≫ e = y ≫ (L Y).defined ∧ lift (x ≫ r) y ≫ c = n ≫ 𝒩.succ :=
    fun n x y => by
      rw [path_succ, loopMap_value, inr_routeStep]
      constructor
      · rintro ⟨u, hu, hr⟩
        obtain ⟨y₀, k, rfl⟩ : ∃ y k, u = lift y k :=
          ⟨u ≫ fst _ _, u ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
        obtain ⟨rfl, rfl⟩ := (countDown_returnsIn_iff _ _ _ _).mp hr
        rw [nextMap_value, ← Category.assoc, routeStep_value] at hu
        obtain ⟨y', hy', h⟩ := hu
        obtain ⟨h₁, rfl⟩ := (countStep_inr_iff ρ _ _ _ _).mp h
        exact ⟨hy', h₁⟩
      · rintro ⟨hy, h⟩
        refine ⟨lift y n, ?_, (countDown_returnsIn_iff _ _ _ _).mpr ⟨rfl, rfl⟩⟩
        rw [nextMap_value, ← Category.assoc, routeStep_value]
        exact ⟨y, hy, (countStep_inr_iff ρ _ _ _ _).mpr ⟨h, rfl⟩⟩
  constructor
  · intro h
    have h' : ∀ ⦃S : C⦄ (d : S ⟶ T), lift (d ≫ n) (d ≫ x) ≫
        TraceHistory.pathMap 𝒩 hD hb (routeStep hD r e c) = (d ≫ y) ≫ (L Y).defined := fun S d => by
      rw [← comp_lift, Category.assoc, h, Category.assoc]
    have hn : ∀ ⦃S : C⦄ (d : S ⟶ T), (d ≫ x) ≫ e = (d ≫ y) ≫ (L Y).defined ∧
        lift ((d ≫ x) ≫ r) (d ≫ y) ≫ c = d ≫ n → d ≫ x ≫ e = d ≫ y ≫ (L Y).defined ∧
          d ≫ lift (x ≫ r) y ≫ c = d ≫ n := fun S d ⟨h₁, h₂⟩ =>
      ⟨by simpa only [Category.assoc] using h₁, by
        simpa only [Category.assoc, comp_lift_assoc] using h₂⟩
    exact ⟨𝒩.hom_ext_on ρ n
        (fun S d hd => (hn d (by have k := h' d; rw [hd] at k ⊢; exact (h0 _ _).mp k)).1)
        (fun S d k hd => (hn d (by have k := h' d; rw [hd] at k ⊢; exact (hs _ _ _).mp k)).1),
      𝒩.hom_ext_on ρ n
        (fun S d hd => (hn d (by have k := h' d; rw [hd] at k ⊢; exact (h0 _ _).mp k)).2)
        (fun S d k hd => (hn d (by have k := h' d; rw [hd] at k ⊢; exact (hs _ _ _).mp k)).2)⟩
  · rintro ⟨h₁, h₂⟩
    have h' : ∀ ⦃S : C⦄ (d : S ⟶ T), (d ≫ x) ≫ e = (d ≫ y) ≫ (L Y).defined ∧
        lift ((d ≫ x) ≫ r) (d ≫ y) ≫ c = d ≫ n := fun S d =>
      ⟨by rw [Category.assoc, h₁, Category.assoc], by
        rw [← h₂, comp_lift_assoc, Category.assoc]⟩
    refine 𝒩.hom_ext_on ρ n (fun S d hd => ?_) (fun S d k hd => ?_)
    · have k := h' d
      rw [hd] at k
      rw [comp_lift_assoc, hd, (h0 _ _).mpr k, Category.assoc]
    · have k := h' d
      rw [hd] at k
      rw [comp_lift_assoc, hd, (hs _ _ _).mpr k, Category.assoc]

variable (hN : Overt ρ σ 𝒩.N)

/-- **The trace of the feedback map is `e`.** -/
theorem routeStep_trace : traceMap hD hb hN (routeStep hD r e c) = e :=
  PartialMapClassifier.hom_ext _ fun x y => by
    rw [TraceHistory.traceMap_iff_pathMap hD hb _ hN]
    simp only [routeStep_path]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- **The number of passages is `c(r(x), e(x))`.** -/
theorem routeStep_passages
    (x : T ⟶ (Partial.extent (traceMap hD hb hN (routeStep hD r e c)) : C)) (y : T ⟶ Y)
    (hy : (x ≫ Subobject.arrow _) ≫ e = y ≫ (L Y).defined) :
    x ≫ passages hD hb hN (routeStep hD r e c) = lift ((x ≫ Subobject.arrow _) ≫ r) y ≫ c :=
  (passages_iff hD hb hN _ x _).mpr ⟨y, (routeStep_path hD r e c hb _ _ _).mpr ⟨hy, rfl⟩⟩

end Route

end FiniteReturns

/-! ## The feedback map is an algebra morphism -/

namespace AlgebraTrace

open Admitted IdealSubmonad AlgebraLift FiniteReturns DiscreteFeedback
open Partial (algebraMonad)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable [HasFiniteCoproducts (submonad ρ σ).Algebra] {A : (submonad ρ σ).Algebra}

/-- **For algebra morphisms `e : A → LΣ(disc Y)` and `r : A → disc I` the feedback map is an algebra
morphism** `A + disc U' → LΣ(disc Y + disc U')`. -/
theorem exists_routeStep (r : A ⟶ disc ρ σ I) (e : A ⟶ (algebraMonad hD L).obj (disc ρ σ Y))
    (c : I ⊗ Y ⟶ 𝒩.N) :
    ∃ h : A ⨿ disc ρ σ (Y ⊗ 𝒩.N) ⟶
        (algebraMonad hD L).obj (disc ρ σ Y ⨿ disc ρ σ (Y ⊗ 𝒩.N)),
      carrierMap hD hb h = routeStep hD r.f.arrow e.f.arrow c := by
  let θ := splitIso hb (disc ρ σ Y) (disc ρ σ (Y ⊗ 𝒩.N))
  have hθ : θ.inv ≫ split hb (disc ρ σ Y) (disc ρ σ (Y ⊗ 𝒩.N)) = 𝟙 _ := θ.inv_hom_id
  obtain ⟨k₁, hk₁⟩ := (submonad ρ σ).exists_hom_of_discrete
    (A := (submonad ρ σ).productAlgebra (disc ρ σ I) (disc ρ σ Y))
    (B := disc ρ σ Y ⨿ disc ρ σ (Y ⊗ 𝒩.N)) (fun S a b h => by
      obtain ⟨h₁, h₂⟩ := (OmegaCat.product_relates a b).mp h
      exact CartesianMonoidalCategory.hom_ext _ _ ((OmegaCat.discrete_relates ..).mp h₁)
        ((OmegaCat.discrete_relates ..).mp h₂)) (routeResult c ≫ θ.inv)
  let k₂ : disc ρ σ (Y ⊗ 𝒩.N) ⟶ disc ρ σ Y ⨿ disc ρ σ (Y ⊗ 𝒩.N) :=
    (submonad ρ σ).discreteDesc (countStep Y 𝒩 ≫ θ.inv)
  let h₁ : A ⟶ (algebraMonad hD L).obj (disc ρ σ Y ⨿ disc ρ σ (Y ⊗ 𝒩.N)) :=
    (submonad ρ σ).productLift r e ≫ strength L hD (disc ρ σ I) (disc ρ σ Y) ≫
      (algebraMonad hD L).map k₁
  let h₂ : disc ρ σ (Y ⊗ 𝒩.N) ⟶ (algebraMonad hD L).obj (disc ρ σ Y ⨿ disc ρ σ (Y ⊗ 𝒩.N)) :=
    k₂ ≫ (algebraMonad hD L).η.app _
  refine ⟨coprod.desc h₁ h₂, coprod.hom_ext ?_ ?_⟩
  · have e₁ : h₁.f.arrow = lift r.f.arrow e.f.arrow ≫ PartialMapClassifier.strength L I Y ≫
        (PartialMapClassifier.liftingFunctor hD L).map (routeResult c ≫ θ.inv) := by
      rw [← hk₁]
      rfl
    rw [inl_carrierMap, coprod.inl_desc, e₁, routeStep, coprod.inl_desc, Category.assoc,
      Category.assoc, ← Functor.map_comp, Category.assoc, hθ]
    exact congrArg (fun k => lift r.f.arrow e.f.arrow ≫ PartialMapClassifier.strength L I Y ≫
      (PartialMapClassifier.liftingFunctor hD L).map k) (Category.comp_id (routeResult c))
  · have e₂ : h₂.f.arrow = (countStep Y 𝒩 ≫ θ.inv) ≫ (L _).defined := rfl
    rw [inr_carrierMap, coprod.inr_desc, inr_routeStep]
    change h₂.f.arrow ≫ (PartialMapClassifier.liftingFunctor hD L).map _ = _
    rw [e₂, Category.assoc, show (L _).defined ≫ (PartialMapClassifier.liftingFunctor hD L).map
      (split hb (disc ρ σ Y) (disc ρ σ (Y ⊗ 𝒩.N))) = _ from PartialMapClassifier.unit_bind hD L _,
      Category.assoc, reassoc_of% hθ]
    rfl

end AlgebraTrace

end EffectiveDomainTheory
