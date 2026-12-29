import EffectiveDomainTheory.PartialFunctions.Recursion.FiniteReturns
import EffectiveDomainTheory.PartialFunctions.Recursion.ElgotMonads
import EffectiveDomainTheory.DomainTheory.LiftOrder

/-!
# Iteration by exact finite returns (equation (34.4) and Theorem 34.11 on `E`)

Let `f : X → L_Σ(Y + X)` be an arbitrary arrow of the ambient topos. Its iteration
`f‡ : X → L_Σ Y` (`FiniteReturns.iterate`) classifies the partial map `X ↩ Σ_n R_n(f) → Y` of
Lemma 34.10: `f‡ x = η(y)` exactly when `R_n(x, y)` for some `n` (`iterate_value`).

* **Exposing the first step** (34.4): `f‡ = [η_Y, f‡]⋆ f` (`iterate_fixed`).
* **Approximants.** `a₀ = ⊥` and `a_{n+1} = [η_Y, a_n]⋆ f` are defined by recursion in the function
  object `[X, L_Σ Y]` (`approx`, `approx_zero`, `approx_succ`). The domain of `a_n` is the sum of
  the `R_k` with `k < n`, with output `v_k` (`approx_value`), and `f‡` is their increasing union
  (`approx_increasing`, `iterate_eq_union`).
* **Leastness.** In the extension order of partial maps (`ExtLE`), which is the lifted discrete
  order (`extLE_iff_relates`), `f‡` is below every `b` with `[η_Y, b]⋆ f ≤ b` (`iterate_least`).
* **The Elgot laws.** Naturality (`iterate_naturality`), the codiagonal law
  (`iterate_codiagonal`) and uniformity (`iterate_uniform`) hold, so `L_Σ` is a complete Elgot
  monad on `E` (`completeElgot`).
* **Parameters.** Iteration of a family `Γ × X → L_Σ(Y + X)` (`iterateFamily`) commutes with
  substitution (`iterateFamily_substitute`), so iteration is one internal arrow
  `[X, L_Σ(Y + X)] → [X, L_Σ Y]` (`iterateArrow`, `iterateArrow_spec`). It is compatible with the
  strength of `L_Σ` (`strength_iterate`).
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
variable {S T U V W X Y Z Γ Δ : C}

/-! ## The order of numerals -/

namespace NumeralObject

variable (𝒩 : NumeralObject C)

theorem zero_lt_succ (n : T ⟶ 𝒩.N) : 𝒩.lt.Factors (lift (𝒩.zeroAt T) (n ≫ 𝒩.succ)) :=
  (𝒩.factors_lt _ _).mpr (Locally.here ⟨n, by
    rw [Category.id_comp, Category.id_comp, add_succ, add_zero]⟩)

theorem succ_lt_succ {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i k)) :
    𝒩.lt.Factors (lift (i ≫ 𝒩.succ) (k ≫ 𝒩.succ)) :=
  (𝒩.factors_lt _ _).mpr (((𝒩.factors_lt i k).mp h).map fun S e ⟨d, hd⟩ => ⟨d, by
    rw [← Category.assoc e, add_succ, hd, Category.assoc]⟩)

/-- A numeral above another one is locally a successor, of a numeral which is not smaller than
the given one. -/
theorem exists_pred_of_lt {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i k)) :
    Locally T (fun S e => ∃ m : S ⟶ 𝒩.N, e ≫ k = m ≫ 𝒩.succ ∧
      ∃ d : S ⟶ 𝒩.N, lift d (e ≫ i) ≫ 𝒩.add = m) :=
  ((𝒩.factors_lt i k).mp h).map fun S e ⟨d, hd⟩ =>
    ⟨lift d (e ≫ i) ≫ 𝒩.add, by rw [← hd, ← Category.assoc, add_succ], d, rfl⟩

variable (ρ) in
/-- Nothing is below zero. -/
theorem degenerate_of_lt_zero {i : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i (𝒩.zeroAt T))) :
    Truth.Degenerate ρ T :=
  AbstractBasis.degenerate_of_locally ((𝒩.exists_pred_of_lt h).map
    fun S e ⟨m, hm, _⟩ => 𝒩.degenerate_of_zero_eq_succ ρ (by rwa [comp_zeroAt] at hm))

variable (ρ) in
/-- **`N = 1 + N`**: every numeral is zero or a successor. -/
theorem isDisjointUnion : FiniteSums.IsDisjointUnion ρ 𝒩.zero 𝒩.succ where
  mono_left := ⟨fun a b _ => toUnit_unique a b⟩
  mono_right := inferInstance
  disjoint T a n h := 𝒩.degenerate_of_zero_eq_succ ρ (n := n) (by
    rw [← h, toUnit_unique a (toUnit T)])
  cover R h0 hs := eq_top_iff.mpr (le_iff_holds.mpr fun T n _ => by
    have k := 𝒩.induction (Γ := 𝟙_ C) (pull (fst _ _) R)
      (fun S _ => by rw [holds_pull, lift_fst]; exact holds_precomp h0 _)
      (fun S m _ _ => by rw [holds_pull, lift_fst]; exact holds_precomp hs m) n (toUnit T)
    rwa [holds_pull, lift_fst] at k)

end NumeralObject

open FiniteSums

namespace FiniteReturns

open PartialMapClassifier (bind bind_value unit_bind bind_unit)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

/-! ## The extension order of partial maps -/

/-- `a` is extended by `b`: wherever `a` is defined, `b` is defined with the same value. -/
def ExtLE (a b : X ⟶ (L Y).obj) : Prop :=
  ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y), x ≫ a = y ≫ (L Y).defined → x ≫ b = y ≫ (L Y).defined

namespace ExtLE

variable {a b c : X ⟶ (L Y).obj}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem refl (a : X ⟶ (L Y).obj) : ExtLE a a := fun _ _ _ h => h

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem of_eq (h : a = b) : ExtLE a b := h ▸ refl a

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem trans (h : ExtLE a b) (h' : ExtLE b c) : ExtLE a c := fun _ x y k => h' x y (h x y k)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem antisymm (h : ExtLE a b) (h' : ExtLE b a) : a = b :=
  PartialMapClassifier.hom_ext _ fun x y => ⟨h x y, h' x y⟩

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem comp (h : ExtLE a b) (e : W ⟶ X) : ExtLE (e ≫ a) (e ≫ b) := fun T x y k => by
  rw [← Category.assoc] at k ⊢
  exact h _ y k

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- Kleisli extension is monotone. -/
theorem bind (hD : IsDominance ρ σ) (h : ExtLE a b) (f : W ⟶ (L X).obj) :
    ExtLE (f ≫ bind hD L a) (f ≫ bind hD L b) := fun T x y k => by
  rw [← Category.assoc, bind_value] at k ⊢
  obtain ⟨w, hw, hy⟩ := k
  exact ⟨w, hw, h w y hy⟩

end ExtLE

/-- The extension order is the lifted order of the discrete order. -/
theorem extLE_iff_relates (a b : X ⟶ (L Y).obj) :
    ExtLE a b ↔ (Partial.obj L (OmegaCat.discrete ρ Y)).relates a b := by
  refine Iff.trans ?_ (Partial.relates_iff (P := OmegaCat.discrete ρ Y) a b).symm
  refine ⟨fun h T e x hx => ⟨x, h e x hx, (OmegaCat.discrete ρ Y).refl x⟩, fun h T e x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h e x hx
  rw [(OmegaCat.discrete_relates ..).mp hxy]
  exact hy

variable [HasFiniteCoproducts C]

/-- Copairing is monotone for the extension order. -/
theorem ExtLE.desc {a a' : X ⟶ (L Z).obj} {b b' : Y ⟶ (L Z).obj} (h : ExtLE a a')
    (h' : ExtLE b b') : ExtLE (coprod.desc a b) (coprod.desc a' b') := fun T w z k => by
  have key : (equalizerSubobject (w ≫ coprod.desc a' b') (z ≫ (L Z).defined)).Factors (𝟙 T) := by
    refine (coprod_isDisjointUnion ρ X Y).cases w (fun S e x hx => ?_) (fun S e y hy => ?_)
    · rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, hx, Category.assoc,
        coprod.inl_desc, ← Category.assoc]
      refine h x (e ≫ z) ?_
      rw [Category.assoc, ← k, ← Category.assoc e, hx, Category.assoc, coprod.inl_desc]
    · rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, hy, Category.assoc,
        coprod.inr_desc, ← Category.assoc]
      refine h' y (e ≫ z) ?_
      rw [Category.assoc, ← k, ← Category.assoc e, hy, Category.assoc, coprod.inr_desc]
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

/-! ## Case analysis on one step -/

section Step

variable {f : X ⟶ (L (Y ⨿ X)).obj} {x : T ⟶ X}

/-- Where `f x` is defined, it is a return or a continuation. -/
theorem step_cases {w : T ⟶ Y ⨿ X} (hw : x ≫ f = w ≫ (L (Y ⨿ X)).defined) {R : Subobject Γ}
    {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), Returns L f (e ≫ x) y → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X), Continues L f (e ≫ x) x' → R.Factors (e ≫ q)) :
    R.Factors q :=
  (coprod_isDisjointUnion ρ Y X).cases w
    (fun _ e y hy => h₁ e y (by
      change (e ≫ x) ≫ f = _
      rw [Category.assoc, hw, ← Category.assoc, hy]))
    (fun _ e x' hx' => h₂ e x' (by
      change (e ≫ x) ≫ f = _
      rw [Category.assoc, hw, ← Category.assoc, hx']))

/-- An equation of partial elements, proved by cases on one step. -/
theorem step_eq {w : T ⟶ Y ⨿ X} (hw : x ≫ f = w ≫ (L (Y ⨿ X)).defined) {a b : T ⟶ Z}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), Returns L f (e ≫ x) y → e ≫ a = e ≫ b)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X), Continues L f (e ≫ x) x' → e ≫ a = e ≫ b) :
    a = b := by
  have key : (equalizerSubobject a b).Factors (𝟙 T) := step_cases hw
    (fun S e y hy => by
      rw [Category.comp_id, equalizerSubobject_factors_iff]; exact h₁ e y hy)
    (fun S e x' hx' => by
      rw [Category.comp_id, equalizerSubobject_factors_iff]; exact h₂ e x' hx')
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

variable (hD : IsDominance ρ σ)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Returns.bind {y : T ⟶ Y} (h : Returns L f x y) (k : Y ⨿ X ⟶ (L Z).obj) :
    x ≫ f ≫ bind hD L k = y ≫ coprod.inl ≫ k := by
  have h : x ≫ f = _ := h
  rw [← Category.assoc, h, Category.assoc, unit_bind, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Continues.bind {x' : T ⟶ X} (h : Continues L f x x') (k : Y ⨿ X ⟶ (L Z).obj) :
    x ≫ f ≫ bind hD L k = x' ≫ coprod.inr ≫ k := by
  have h : x ≫ f = _ := h
  rw [← Category.assoc, h, Category.assoc, unit_bind, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- A Kleisli composite is defined only where its first factor is. -/
theorem exists_step_of_bind {k : Y ⨿ X ⟶ (L Z).obj} {z : T ⟶ Z}
    (h : x ≫ f ≫ bind hD L k = z ≫ (L Z).defined) :
    ∃ w : T ⟶ Y ⨿ X, x ≫ f = w ≫ (L (Y ⨿ X)).defined := by
  rw [← Category.assoc, bind_value] at h
  obtain ⟨w, hw, -⟩ := h
  exact ⟨w, hw⟩

end Step

/-! ## The iteration of `f` -/

section Iterate

variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (hN : Overt ρ σ 𝒩.N)

/-- **Iteration** `f‡ : X → L_Σ Y`, the classifying arrow of `X ↩ Σ_n R_n(f) → Y`. -/
def iterate (f : X ⟶ (L (Y ⨿ X)).obj) : X ⟶ (L Y).obj :=
  have := mono_source L 𝒩 f
  (L Y).name (source L 𝒩 f) (output L 𝒩 f) (source_admissible L 𝒩 f hD hb hN)

/-- The defining pullback of `f‡`. -/
theorem iterate_isPullback (f : X ⟶ (L (Y ⨿ X)).obj) :
    IsPullback (output L 𝒩 f) (source L 𝒩 f) (L Y).defined (iterate hD hb hN f) :=
  have := mono_source L 𝒩 f
  (L Y).name_pullback _ _ (source_admissible L 𝒩 f hD hb hN)

/-- `f‡ x = η(y)` exactly when `f` returns `y` from `x` after some finite number of steps. -/
theorem iterate_value (f : X ⟶ (L (Y ⨿ X)).obj) (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ iterate hD hb hN f = y ≫ (L Y).defined ↔ ∃ n : T ⟶ 𝒩.N, ReturnsIn L 𝒩 f n x y := by
  have := mono_source L 𝒩 f
  rw [(L Y).value_iff (iterate_isPullback hD hb hN f)]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w ≫ length L 𝒩 f, (returnsIn_self L 𝒩 f).comp w⟩
  · rintro ⟨n, hn⟩
    exact ⟨mkReturn hn, mkReturn_source hn, mkReturn_output hn⟩

variable {f : X ⟶ (L (Y ⨿ X)).obj}

/-- **Induction on finite returns**, with a fixed parameter: a predicate which holds at the direct
returns and is inherited along continuing steps holds at all finite returns. -/
theorem returnsIn_induction (Q : Subobject (Δ ⊗ (X ⊗ Y)))
    (h0 : ∀ ⦃T : C⦄ (δ : T ⟶ Δ) (x : T ⟶ X) (y : T ⟶ Y), Returns L f x y →
      Q.Factors (lift δ (lift x y)))
    (hs : ∀ ⦃T : C⦄ (δ : T ⟶ Δ) (x x' : T ⟶ X) (y : T ⟶ Y), Continues L f x x' →
      Q.Factors (lift δ (lift x' y)) → Q.Factors (lift δ (lift x y)))
    {n : T ⟶ 𝒩.N} (δ : T ⟶ Δ) {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y) :
    Q.Factors (lift δ (lift x y)) := by
  let P : Subobject (𝒩.N ⊗ (Δ ⊗ (X ⊗ Y))) :=
    pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (returns L 𝒩 f)
  have eta : ∀ {T : C} (γ : T ⟶ Δ ⊗ (X ⊗ Y)), γ = lift (γ ≫ fst _ _)
      (lift (γ ≫ snd _ _ ≫ fst _ _) (γ ≫ snd _ _ ≫ snd _ _)) := fun γ => by
    rw [← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd,
      Category.comp_id]
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (δ : T ⟶ Δ) (x : T ⟶ X) (y : T ⟶ Y),
      P.Factors (lift n (lift δ (lift x y))) ↔ ReturnsIn L 𝒩 f n x y := by
    intro T n δ x y
    simp only [P, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ Δ ⊗ (X ⊗ Y)),
      (pull (snd 𝒩.N _) Q).Factors (lift n γ) ↔ Q.Factors γ := by
    intro T n γ
    rw [holds_pull, lift_snd]
  refine (hQ n _).mp (𝒩.induction_forall ρ P (pull (snd _ _) Q) (fun T γ hγ => ?_)
    (fun T n ih γ hγ => ?_) n _ ((hP n δ x y).mpr h))
  · rw [hQ]
    rw [eta γ] at hγ ⊢
    exact h0 _ _ _ ((returnsIn_zero _ _).mp ((hP _ _ _ _).mp hγ))
  · rw [hQ]
    rw [eta γ] at hγ ⊢
    obtain ⟨x', hc, hr⟩ := (returnsIn_succ _ _ _).mp ((hP _ _ _ _).mp hγ)
    refine hs _ _ x' _ hc ((hQ (𝟙 T ≫ n) _).mp (ih (𝟙 T) _ ((hP _ _ _ _).mpr ?_)))
    rwa [Category.id_comp]

theorem Returns.iterate {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) :
    x ≫ iterate hD hb hN f = y ≫ (L Y).defined :=
  (iterate_value hD hb hN f x y).mpr ⟨𝒩.zeroAt T, (returnsIn_zero _ _).mpr h⟩

/-- A continuing step does not change the result. -/
theorem Continues.iterate {x x' : T ⟶ X} (h : Continues L f x x') :
    x ≫ iterate hD hb hN f = x' ≫ iterate hD hb hN f := by
  refine PartialMapClassifier.hom_ext _ fun {S} e y => ?_
  rw [← Category.assoc, ← Category.assoc, iterate_value, iterate_value]
  constructor
  · rintro ⟨n, hn⟩
    -- the length is a successor: a return of length zero is excluded by the continuation
    have key : (Subobject.mk 𝒩.succ).Factors n := (𝒩.isDisjointUnion ρ).cases n
      (fun V d a ha => by
        have hz : d ≫ n = 𝒩.zeroAt V := by rw [ha, toUnit_unique a (toUnit V)]
        have hr := hn.comp d
        rw [hz, returnsIn_zero] at hr
        exact (hr.disjoint ((h.comp e).comp d)).factors _ _)
      (fun V d m hm => by rw [hm]; exact (Subobject.mk_factors_iff _ _).mpr ⟨m, rfl⟩)
    obtain ⟨m, hm⟩ : ∃ m : S ⟶ 𝒩.N, m ≫ 𝒩.succ = n :=
      (Subobject.mk_factors_iff 𝒩.succ n).mp key
    rw [← hm] at hn
    obtain ⟨x₁, hc, hr⟩ := (returnsIn_succ _ _ _).mp hn
    exact ⟨m, by rwa [(h.comp e).unique hc]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n ≫ 𝒩.succ, (returnsIn_succ _ _ _).mpr ⟨e ≫ x', h.comp e, hn⟩⟩

/-- `f‡` is defined only where `f` is. -/
theorem exists_step_of_iterate {x : T ⟶ X} {y : T ⟶ Y}
    (h : x ≫ iterate hD hb hN f = y ≫ (L Y).defined) :
    ∃ w : T ⟶ Y ⨿ X, x ≫ f = w ≫ (L (Y ⨿ X)).defined := by
  obtain ⟨n, hn⟩ := (iterate_value hD hb hN f x y).mp h
  refine (Partial.factors_extent f x).mp ((𝒩.isDisjointUnion ρ).cases n
    (fun V d a ha => ?_) (fun V d m hm => ?_))
  · have hz : d ≫ n = 𝒩.zeroAt V := by rw [ha, toUnit_unique a (toUnit V)]
    have hr := hn.comp d
    rw [hz, returnsIn_zero] at hr
    exact (Partial.factors_extent f _).mpr ⟨_, hr⟩
  · have hr := hn.comp d
    rw [hm] at hr
    obtain ⟨x₁, hc, -⟩ := (returnsIn_succ _ _ _).mp hr
    exact (Partial.factors_extent f _).mpr ⟨_, hc⟩

variable (f)

/-- **Exposing the first step** (34.4): `f‡ = [η_Y, f‡]⋆ f`. -/
theorem iterate_fixed :
    f ≫ bind hD L (coprod.desc (L Y).defined (iterate hD hb hN f)) = iterate hD hb hN f := by
  have key : ∀ {T : C} (x : T ⟶ X) (w : T ⟶ Y ⨿ X), x ≫ f = w ≫ (L (Y ⨿ X)).defined →
      x ≫ f ≫ bind hD L (coprod.desc (L Y).defined (iterate hD hb hN f)) =
        x ≫ iterate hD hb hN f := fun x w hw => step_eq hw
    (fun S e y hy => by
      rw [← Category.assoc, hy.bind hD, coprod.inl_desc, ← Category.assoc, hy.iterate hD hb hN])
    (fun S e x' hx' => by
      rw [← Category.assoc, hx'.bind hD, coprod.inr_desc, ← Category.assoc,
        hx'.iterate hD hb hN])
  refine PartialMapClassifier.hom_ext _ fun x y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := exists_step_of_bind hD h
    rw [← key x w hw, h]
  · obtain ⟨w, hw⟩ := exists_step_of_iterate hD hb hN h
    rw [key x w hw, h]

/-- **`f‡` is the least solution** of (34.4) in the extension order: it is extended by every `b`
with `[η_Y, b]⋆ f ≤ b`. -/
theorem iterate_least {b : X ⟶ (L Y).obj}
    (h : ExtLE (f ≫ bind hD L (coprod.desc (L Y).defined b)) b) :
    ExtLE (iterate hD hb hN f) b := fun T x y hy => by
  obtain ⟨n, hn⟩ := (iterate_value hD hb hN f x y).mp hy
  let Q : Subobject (𝟙_ C ⊗ (X ⊗ Y)) :=
    equalizerSubobject ((snd _ _ ≫ fst _ _) ≫ b) ((snd _ _ ≫ snd _ _) ≫ (L Y).defined)
  have hQ : ∀ {T : C} (δ : T ⟶ 𝟙_ C) (x : T ⟶ X) (y : T ⟶ Y),
      Q.Factors (lift δ (lift x y)) ↔ x ≫ b = y ≫ (L Y).defined := by
    intro T δ x y
    simp only [Q, equalizerSubobject_factors_iff, Category.assoc, lift_snd_assoc, lift_fst_assoc]
  refine (hQ (toUnit T) x y).mp (returnsIn_induction Q (fun T δ x y hr => ?_)
    (fun T δ x x' y hc hq => ?_) (toUnit T) hn)
  · exact (hQ _ _ _).mpr (h x y (by rw [hr.bind hD, coprod.inl_desc]))
  · exact (hQ _ _ _).mpr (h x y (by
      rw [hc.bind hD, coprod.inr_desc, (hQ _ _ _).mp hq]))

include hb hN in
/-- Any solution of (34.4) agrees with `v_k` on `R_k`. -/
theorem solution_value {b : X ⟶ (L Y).obj}
    (h : f ≫ bind hD L (coprod.desc (L Y).defined b) = b) {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    {y : T ⟶ Y} (hn : ReturnsIn L 𝒩 f n x y) : x ≫ b = y ≫ (L Y).defined :=
  iterate_least hD hb hN f (ExtLE.of_eq h) x y ((iterate_value hD hb hN f x y).mpr ⟨n, hn⟩)

end Iterate

/-! ## The approximants `a₀ = ⊥`, `a_{n+1} = [η_Y, a_n]⋆ f` -/

section Approximants

variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

omit [HasFiniteCoproducts C] in
include hD hb in
theorem exists_undefined (L : ∀ A : C, PartialMapClassifier ρ σ A) (Y : C) :
    ∃ a : 𝟙_ C ⟶ (L Y).obj, Partial.bot ρ Y = a ≫ Partial.toOmega L Y := by
  refine (Partial.exists_toOmega_iff _).mpr ?_
  have e : Partial.extent (Partial.bot ρ Y) = Truth.falsum ρ (𝟙_ C) := eq_of_holds fun T x => by
    rw [Partial.factors_extent, Truth.holds_falsum]
    refine ⟨fun ⟨y, hy⟩ => (Partial.bot_value x y).mp hy, fun h => ?_⟩
    obtain ⟨y⟩ := exists_hom_of_degenerate h Y
    exact ⟨y, (Partial.bot_value x y).mpr h⟩
  rw [e]
  exact Truth.isDecidable_falsum.admissible hD hb

variable (L) in
/-- The undefined element `⊥ : 1 → L_Σ Y`. -/
def undefined (Y : C) : 𝟙_ C ⟶ (L Y).obj := (exists_undefined hD hb L Y).choose

omit [HasFiniteCoproducts C] in
theorem undefined_value (e : T ⟶ 𝟙_ C) (y : T ⟶ Y) :
    e ≫ undefined L hD hb Y = y ≫ (L Y).defined ↔ Truth.Degenerate ρ T := by
  have h : Partial.bot ρ Y = undefined L hD hb Y ≫ Partial.toOmega L Y :=
    (exists_undefined hD hb L Y).choose_spec
  rw [← Partial.toOmega_value, Category.assoc, ← h]
  exact Partial.bot_value e y

variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- The operator `a ↦ [η_Y, a]⋆ f` on the function object `[X, L_Σ Y]`. -/
def unfolding : (ihom X).obj (L Y).obj ⟶ (ihom X).obj (L Y).obj :=
  MonoidalClosed.curry (PartialMapClassifier.pairWith L (snd X _) (fst X _ ≫ f) ≫
    bind hD L (casesOn (snd _ _ ≫ (L Y).defined)
      (lift (snd _ _) (fst _ _) ≫ (ihom.ev X).app (L Y).obj)))

/-- The stages `n ↦ a_n` in `[X, L_Σ Y]`. -/
def approxStages : 𝒩.N ⊗ 𝟙_ C ⟶ (ihom X).obj (L Y).obj :=
  𝒩.iter (MonoidalClosed.curry (toUnit _ ≫ undefined L hD hb Y)) (unfolding hD f)

/-- **The approximants** `(n, x) ↦ a_n(x)`. -/
def approx : 𝒩.N ⊗ X ⟶ (L Y).obj :=
  lift (snd _ _) (lift (fst _ _) (toUnit _) ≫ approxStages 𝒩 hD hb f) ≫
    (ihom.ev X).app (L Y).obj

theorem lift_approx (n : T ⟶ 𝒩.N) (x : T ⟶ X) : lift n x ≫ approx 𝒩 hD hb f =
    lift x (lift n (toUnit T) ≫ approxStages 𝒩 hD hb f) ≫ (ihom.ev X).app (L Y).obj := by
  rw [approx, ← Category.assoc, comp_lift, lift_snd, ← Category.assoc, comp_lift, lift_fst,
    comp_toUnit]

omit [Regular C] [HasFiniteCoproducts C] in
theorem lift_curry_ev (g : X ⊗ W ⟶ Z) (x : T ⟶ X) (w : T ⟶ W) :
    lift x (w ≫ MonoidalClosed.curry g) ≫ (ihom.ev X).app Z = lift x w ≫ g := by
  rw [← lift_whiskerLeft, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- `a₀ = ⊥`. -/
theorem approx_zero (x : T ⟶ X) :
    lift (𝒩.zeroAt T) x ≫ approx 𝒩 hD hb f = toUnit T ≫ undefined L hD hb Y := by
  rw [lift_approx, approxStages, 𝒩.iter_zero, lift_curry_ev, ← Category.assoc, comp_toUnit]

/-- `a_{n+1}(x) = [η_Y, a_n]⋆ (f x)`, before the case distinction. -/
theorem approx_succ_bind (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    lift (n ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f =
      lift x (lift n (toUnit T) ≫ approxStages 𝒩 hD hb f) ≫
        PartialMapClassifier.pairWith L (snd X _) (fst X _ ≫ f) ≫
          bind hD L (casesOn (snd _ _ ≫ (L Y).defined)
            (lift (snd _ _) (fst _ _) ≫ (ihom.ev X).app (L Y).obj)) := by
  rw [lift_approx, approxStages, 𝒩.iter_succ, ← Category.assoc, unfolding, lift_curry_ev]

variable {f}

theorem approx_succ_of_step (n : T ⟶ 𝒩.N) {x : T ⟶ X} {w : T ⟶ Y ⨿ X}
    (h : x ≫ f = w ≫ (L (Y ⨿ X)).defined) :
    lift (n ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f =
      lift (lift n (toUnit T) ≫ approxStages 𝒩 hD hb f) w ≫
        casesOn (snd _ _ ≫ (L Y).defined)
          (lift (snd _ _) (fst _ _) ≫ (ihom.ev X).app (L Y).obj) := by
  have e : lift x (lift n (toUnit T) ≫ approxStages 𝒩 hD hb f) ≫
      PartialMapClassifier.pairWith L (snd X _) (fst X _ ≫ f) =
        lift (lift n (toUnit T) ≫ approxStages 𝒩 hD hb f) w ≫ (L _).defined :=
    (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_snd, lift_fst], by rw [lift_fst_assoc, lift_snd, h]⟩
  rw [approx_succ_bind, ← Category.assoc, e, Category.assoc, unit_bind]

/-- `a_{n+1}(x) = η(y)` when `f` returns `y` at `x`. -/
theorem Returns.approx_succ {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) (n : T ⟶ 𝒩.N) :
    lift (n ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined := by
  rw [approx_succ_of_step 𝒩 hD hb n h, lift_inl_casesOn, lift_snd_assoc]

/-- `a_{n+1}(x) = a_n(x')` when `f` continues with `x'` at `x`. -/
theorem Continues.approx_succ {x x' : T ⟶ X} (h : Continues L f x x') (n : T ⟶ 𝒩.N) :
    lift (n ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f = lift n x' ≫ approx 𝒩 hD hb f := by
  rw [approx_succ_of_step 𝒩 hD hb n h, lift_inr_casesOn, ← Category.assoc, comp_lift, lift_snd,
    lift_fst, lift_approx]

theorem exists_step_of_approx {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y}
    (h : lift (n ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined) :
    ∃ w : T ⟶ Y ⨿ X, x ≫ f = w ≫ (L (Y ⨿ X)).defined := by
  rw [approx_succ_bind, ← Category.assoc, bind_value] at h
  obtain ⟨p, hp, -⟩ := h
  have k := ((PartialMapClassifier.pairWith_value L _ _ _ _).mp hp).2
  rw [lift_fst_assoc] at k
  exact ⟨_, k⟩

variable (f)

/-- **`a_{n+1} = [η_Y, a_n]⋆ f`**, for the family of approximants at an arbitrary numeral
`n : T → N`. -/
theorem approx_succ (n : T ⟶ 𝒩.N) : (n ≫ 𝒩.succ) ▷ X ≫ approx 𝒩 hD hb f =
    PartialMapClassifier.pairWith L (fst T X) (snd T X ≫ f) ≫
      bind hD L (casesOn (snd T Y ≫ (L Y).defined) (n ▷ X ≫ approx 𝒩 hD hb f)) := by
  have key : ∀ {S : C} (t : S ⟶ T) (x : S ⟶ X) (w : S ⟶ Y ⨿ X),
      x ≫ f = w ≫ (L (Y ⨿ X)).defined →
      lift t x ≫ PartialMapClassifier.pairWith L (fst T X) (snd T X ≫ f) ≫
        bind hD L (casesOn (snd T Y ≫ (L Y).defined) (n ▷ X ≫ approx 𝒩 hD hb f)) =
      lift ((t ≫ n) ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f := by
    intro S t x w hw
    have e : lift t x ≫ PartialMapClassifier.pairWith L (fst T X) (snd T X ≫ f) =
        lift t w ≫ (L _).defined := (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_fst, lift_fst], by rw [lift_snd_assoc, lift_snd, hw]⟩
    rw [← Category.assoc, e, Category.assoc, unit_bind]
    refine (coprod_isDisjointUnion ρ Y X).hom_ext_cases w (fun V d y hy => ?_)
      (fun V d x' hx' => ?_)
    · have hr : Returns L f (d ≫ x) y := by
        change (d ≫ x) ≫ f = _
        rw [Category.assoc, hw, ← Category.assoc, hy]
      rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, hy, lift_inl_casesOn,
        lift_snd_assoc, ← Category.assoc d, hr.approx_succ 𝒩 hD hb]
    · have hr : Continues L f (d ≫ x) x' := by
        change (d ≫ x) ≫ f = _
        rw [Category.assoc, hw, ← Category.assoc, hx']
      rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, hx', lift_inr_casesOn,
        ← Category.assoc, lift_whiskerRight, ← Category.assoc d, hr.approx_succ 𝒩 hD hb,
        Category.assoc]
  refine hom_ext_lift fun S t x => ?_
  rw [← Category.assoc, lift_whiskerRight, ← Category.assoc]
  refine PartialMapClassifier.hom_ext _ fun {V} d y => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Category.assoc, comp_lift, ← Category.assoc, ← Category.assoc] at h
    obtain ⟨w, hw⟩ := exists_step_of_approx 𝒩 hD hb h
    rw [← Category.assoc, comp_lift, key _ _ w hw]
    simpa only [Category.assoc] using h
  · rw [← Category.assoc, comp_lift] at h
    have h' := h
    rw [← Category.assoc, bind_value] at h'
    obtain ⟨p, hp, -⟩ := h'
    have hw := ((PartialMapClassifier.pairWith_value L _ _ _ _).mp hp).2
    rw [lift_snd_assoc] at hw
    rw [key _ _ _ hw] at h
    rw [← Category.assoc, comp_lift]
    simpa only [Category.assoc] using h

/-- **The domain of `a_n` is the sum of the `R_k` with `k < n`**, and its output is `v_k` on that
summand. -/
theorem approx_value (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    lift n x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined ↔
      ∃ k : T ⟶ 𝒩.N, 𝒩.lt.Factors (lift k n) ∧ ReturnsIn L 𝒩 f k x y := by
  let D : Subobject (𝒩.N ⊗ (X ⊗ Y)) := equalizerSubobject
    (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ approx 𝒩 hD hb f) ((snd _ _ ≫ snd _ _) ≫ (L Y).defined)
  have hDe : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y),
      D.Factors (lift n (lift x y)) ↔ lift n x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined := by
    intro T n x y
    rw [equalizerSubobject_factors_iff, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
      lift_fst, Category.assoc, lift_snd_assoc, lift_snd_assoc]
  let B : Subobject (𝒩.N ⊗ (X ⊗ Y)) := existsOn 𝒩.N
    (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) 𝒩.lt ⊓
      pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (returns L 𝒩 f))
  have hB : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y), B.Factors (lift n (lift x y)) ↔
      Locally T (fun S e => ∃ k : S ⟶ 𝒩.N, 𝒩.lt.Factors (lift k (e ≫ n)) ∧
        ReturnsIn L 𝒩 f k (e ≫ x) (e ≫ y)) := by
    intro T n x y
    rw [holds_existsOn]
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  have eta : ∀ {T : C} (γ : T ⟶ X ⊗ Y), γ = lift (γ ≫ fst _ _) (γ ≫ snd _ _) := fun γ => by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  constructor
  · intro h
    have key := 𝒩.induction_forall ρ D B
      (fun T γ hγ => by
        rw [eta γ] at hγ ⊢
        have k := (hDe _ _ _).mp hγ
        rw [approx_zero, undefined_value] at k
        exact k.factors _ _)
      (fun T n ih γ hγ => by
        rw [eta γ] at hγ ⊢
        have k := (hDe _ _ _).mp hγ
        obtain ⟨w, hw⟩ := exists_step_of_approx 𝒩 hD hb k
        refine step_cases hw (fun S e y' hy' => ?_) (fun S e x' hx' => ?_)
        · rw [comp_lift, comp_lift, ← Category.assoc, hB]
          have e₁ : y' = e ≫ γ ≫ snd _ _ := by
            rw [← cancel_mono (L Y).defined, ← hy'.approx_succ 𝒩 hD hb (e ≫ n)]
            have k' := congrArg (fun t => e ≫ t) k
            simpa only [comp_lift_assoc, Category.assoc] using k'
          refine Locally.here ⟨𝒩.zeroAt S, ?_, ?_⟩
          · rw [Category.id_comp]
            exact 𝒩.zero_lt_succ _
          · rw [Category.id_comp, Category.id_comp, returnsIn_zero, ← e₁]
            exact hy'
        · rw [comp_lift, comp_lift, ← Category.assoc, hB]
          have e₁ : lift (e ≫ n) x' ≫ approx 𝒩 hD hb f = (e ≫ γ ≫ snd _ _) ≫ (L Y).defined := by
            rw [← hx'.approx_succ 𝒩 hD hb]
            have k' := congrArg (fun t => e ≫ t) k
            simpa only [comp_lift_assoc, Category.assoc] using k'
          have i := (hB _ _ _).mp (ih e (lift x' (e ≫ γ ≫ snd _ _)) ((hDe _ _ _).mpr e₁))
          refine i.map fun V d ⟨k, hk, hr⟩ => ⟨k ≫ 𝒩.succ, ?_, ?_⟩
          · rw [← Category.assoc]
            exact 𝒩.succ_lt_succ hk
          · exact (returnsIn_succ _ _ _).mpr ⟨d ≫ x', hx'.comp d, hr⟩)
      n (lift x y) ((hDe _ _ _).mpr h)
    have key := (hB _ _ _).mp key
    -- the length is determined by the source, so it exists in the given context
    have := mono_source L 𝒩 f
    have hs : (Subobject.mk (source L 𝒩 f)).Factors x := (locally_holds_iff _ _).mp
      (key.map fun S e ⟨k, _, hr⟩ => (Subobject.mk_factors_iff _ _).mpr
        ⟨mkReturn hr, mkReturn_source hr⟩)
    obtain ⟨w, hw⟩ : ∃ w : T ⟶ returnObject L 𝒩 f, w ≫ source L 𝒩 f = x :=
      (Subobject.mk_factors_iff (source L 𝒩 f) x).mp hs
    have hr := (returnsIn_self L 𝒩 f).comp w
    rw [hw] at hr
    have hlt : 𝒩.lt.Factors (lift (w ≫ length L 𝒩 f) n) := (locally_holds_iff _ _).mp
      (key.map fun S e ⟨k, hk, hk'⟩ => by
        rw [comp_lift, returnsIn_length_unique (hr.comp e) hk']
        exact hk)
    have hy : w ≫ output L 𝒩 f = y := by
      have hq : (equalizerSubobject (w ≫ output L 𝒩 f) y).Factors (𝟙 T) :=
        (locally_holds_iff _ _).mp (key.map fun S e ⟨k, hk, hk'⟩ => by
          rw [Category.comp_id, equalizerSubobject_factors_iff]
          have hl := returnsIn_length_unique (hr.comp e) hk'
          have hr' := hr.comp e
          rw [hl] at hr'
          exact returnsIn_output_unique hr' hk')
      rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at hq
    exact ⟨_, hlt, by rwa [hy] at hr⟩
  · rintro ⟨k, hk, hr⟩
    let P : Subobject (𝒩.N ⊗ (𝒩.N ⊗ (X ⊗ Y))) :=
      pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) 𝒩.lt ⊓
        pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (returns L 𝒩 f)
    have hP : ∀ {T : C} (k : T ⟶ 𝒩.N) (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y),
        P.Factors (lift k (lift n (lift x y))) ↔
          𝒩.lt.Factors (lift k n) ∧ ReturnsIn L 𝒩 f k x y := by
      intro T k n x y
      simp only [P, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
    have eta' : ∀ {T : C} (γ : T ⟶ 𝒩.N ⊗ (X ⊗ Y)), γ = lift (γ ≫ fst _ _)
        (lift (γ ≫ snd _ _ ≫ fst _ _) (γ ≫ snd _ _ ≫ snd _ _)) := fun γ => by
      rw [← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd,
        Category.comp_id]
    have key := 𝒩.induction_forall ρ P (pull (snd _ _) D)
      (fun T γ hγ => by
        rw [holds_pull, lift_snd]
        rw [eta' γ] at hγ ⊢
        obtain ⟨hlt, hr⟩ := (hP _ _ _ _).mp hγ
        have hr := (returnsIn_zero _ _).mp hr
        refine (locally_holds_iff _ _).mp ((𝒩.exists_pred_of_lt hlt).map
          fun S e ⟨m, hm, _⟩ => ?_)
        rw [comp_lift, comp_lift, hm]
        exact (hDe _ _ _).mpr ((hr.comp e).approx_succ 𝒩 hD hb m))
      (fun T k ih γ hγ => by
        rw [holds_pull, lift_snd]
        rw [eta' γ] at hγ ⊢
        obtain ⟨hlt, hr⟩ := (hP _ _ _ _).mp hγ
        obtain ⟨x', hc, hr⟩ := (returnsIn_succ _ _ _).mp hr
        refine (locally_holds_iff _ _).mp ((𝒩.exists_pred_of_lt hlt).map
          fun S e ⟨m, hm, d, hd⟩ => ?_)
        rw [comp_lift, comp_lift, hm]
        refine (hDe _ _ _).mpr (((hc.comp e).approx_succ 𝒩 hD hb m).trans ?_)
        have hkm : 𝒩.lt.Factors (lift (e ≫ k) m) := (𝒩.factors_lt _ _).mpr
          (Locally.here ⟨d, by rw [Category.id_comp, Category.id_comp, ← hd, Category.assoc]⟩)
        have i := ih e (lift m (lift (e ≫ x') (e ≫ γ ≫ snd _ _ ≫ snd _ _)))
          ((hP _ _ _ _).mpr ⟨hkm, hr.comp e⟩)
        rw [holds_pull, lift_snd] at i
        exact (hDe _ _ _).mp i)
      k (lift n (lift x y)) ((hP _ _ _ _).mpr ⟨hk, hr⟩)
    rw [holds_pull, lift_snd] at key
    exact (hDe _ _ _).mp key

/-- The approximants increase: once an input returns, later approximants have the same value. -/
theorem approx_increasing {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y}
    (h : lift n x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined) :
    lift (n ≫ 𝒩.succ) x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined := by
  obtain ⟨k, hk, hr⟩ := (approx_value 𝒩 hD hb f n x y).mp h
  exact (approx_value 𝒩 hD hb f _ x y).mpr ⟨k, 𝒩.lt_succ_of_lt hk, hr⟩

/-- **`f‡` is the increasing union of the approximants.** -/
theorem iterate_eq_union (hN : Overt ρ σ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ iterate hD hb hN f = y ≫ (L Y).defined ↔
      ∃ n : T ⟶ 𝒩.N, lift n x ≫ approx 𝒩 hD hb f = y ≫ (L Y).defined := by
  rw [iterate_value]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n ≫ 𝒩.succ, (approx_value 𝒩 hD hb f _ x y).mpr ⟨n, 𝒩.lt_succ_self n, hn⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, -, hr⟩ := (approx_value 𝒩 hD hb f n x y).mp hn
    exact ⟨k, hr⟩

end Approximants

/-! ## The Elgot laws -/

section Laws

variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (hN : Overt ρ σ 𝒩.N)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] in
/-- Kleisli extension for the lifting monad. -/
theorem kleisliExt_lifting (g : X ⟶ (L Y).obj) :
    kleisliExt (PartialMapClassifier.liftingMonad hD L) g = bind hD L g := by
  change bind hD L (g ≫ (L (L Y).obj).defined) ≫ bind hD L (𝟙 (L Y).obj) = _
  rw [PartialMapClassifier.bind_assoc, Category.assoc, unit_bind, Category.comp_id]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] in
theorem map_bind (r : X ⟶ Y) (g : Y ⟶ (L Z).obj) :
    (PartialMapClassifier.liftingFunctor hD L).map r ≫ bind hD L g = bind hD L (r ≫ g) := by
  change bind hD L (r ≫ (L Y).defined) ≫ _ = _
  rw [PartialMapClassifier.bind_assoc, Category.assoc, unit_bind]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `[η, b]⋆ ((g ⊕ η)⋆ f) = [g, b]⋆ f`. -/
theorem bind_natural (f : X ⟶ (L (Y ⨿ X)).obj) (g : Y ⟶ (L Z).obj) (b : X ⟶ (L Z).obj) :
    (f ≫ bind hD L (coprod.desc (g ≫ (PartialMapClassifier.liftingFunctor hD L).map coprod.inl)
      (coprod.inr ≫ (L (Z ⨿ X)).defined))) ≫ bind hD L (coprod.desc (L Z).defined b) =
        f ≫ bind hD L (coprod.desc g b) := by
  rw [Category.assoc, PartialMapClassifier.bind_assoc]
  congr 2
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, Category.assoc, map_bind,
      coprod.inl_desc, bind_unit, Category.comp_id]
  · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc, Category.assoc, unit_bind,
      coprod.inr_desc]

variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- `g⋆ f‡` solves the equation `b = [g, b]⋆ f`. -/
theorem iterate_bind_fixed (g : Y ⟶ (L Z).obj) :
    f ≫ bind hD L (coprod.desc g (iterate hD hb hN f ≫ bind hD L g)) =
      iterate hD hb hN f ≫ bind hD L g := by
  conv_rhs =>
    rw [← iterate_fixed hD hb hN f, Category.assoc, PartialMapClassifier.bind_assoc]
  congr 2
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, unit_bind]
  · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc]

/-- **Naturality** (34.6): `g⋆ f‡ = ((g ⊕ η_X)⋆ f)‡`. -/
theorem iterate_naturality (g : Y ⟶ (L Z).obj) :
    iterate hD hb hN f ≫ bind hD L g = iterate hD hb hN (f ≫ bind hD L (coprod.desc
      (g ≫ (PartialMapClassifier.liftingFunctor hD L).map coprod.inl)
      (coprod.inr ≫ (L (Z ⨿ X)).defined))) := by
  let F := f ≫ bind hD L (coprod.desc
    (g ≫ (PartialMapClassifier.liftingFunctor hD L).map coprod.inl)
      (coprod.inr ≫ (L (Z ⨿ X)).defined))
  have hF : f ≫ bind hD L (coprod.desc g (iterate hD hb hN F)) = iterate hD hb hN F := by
    rw [← bind_natural hD f g, iterate_fixed hD hb hN F]
  refine ExtLE.antisymm (fun T x z hz => ?_) (iterate_least hD hb hN F (ExtLE.of_eq ?_))
  · rw [← Category.assoc, bind_value] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨n, hn⟩ := (iterate_value hD hb hN f x y).mp hy
    let Q : Subobject (𝟙_ C ⊗ (X ⊗ Y)) :=
      equalizerSubobject ((snd _ _ ≫ fst _ _) ≫ iterate hD hb hN F) ((snd _ _ ≫ snd _ _) ≫ g)
    have hQ : ∀ {T : C} (δ : T ⟶ 𝟙_ C) (x : T ⟶ X) (y : T ⟶ Y),
        Q.Factors (lift δ (lift x y)) ↔ x ≫ iterate hD hb hN F = y ≫ g := by
      intro T δ x y
      simp only [Q, equalizerSubobject_factors_iff, Category.assoc, lift_snd_assoc,
        lift_fst_assoc]
    rw [(hQ (toUnit T) x y).mp (returnsIn_induction Q (fun T δ x y hr => ?_)
      (fun T δ x x' y hc hq => ?_) (toUnit T) hn), hz]
    · exact (hQ _ _ _).mpr (by rw [← hF, hr.bind hD, coprod.inl_desc])
    · exact (hQ _ _ _).mpr (by
        rw [← (hQ _ _ _).mp hq, ← hF, hc.bind hD, coprod.inr_desc, hF])
  · rw [bind_natural, iterate_bind_fixed]

/-- **The codiagonal law** (34.7): `(h‡)‡ = (L_Σ[id, ι_X] h)‡`. -/
theorem iterate_codiagonal (h : X ⟶ (L ((Y ⨿ X) ⨿ X)).obj) :
    iterate hD hb hN (iterate hD hb hN h) =
      iterate hD hb hN (h ≫ (PartialMapClassifier.liftingFunctor hD L).map
        (coprod.desc (𝟙 (Y ⨿ X)) coprod.inr)) := by
  have hk : ∀ b : X ⟶ (L Y).obj, (h ≫ (PartialMapClassifier.liftingFunctor hD L).map
      (coprod.desc (𝟙 (Y ⨿ X)) coprod.inr)) ≫ bind hD L (coprod.desc (L Y).defined b) =
        h ≫ bind hD L (coprod.desc (coprod.desc (L Y).defined b) b) := fun b => by
    rw [Category.assoc, map_bind, coprod.desc_comp, Category.id_comp, coprod.inr_desc]
  refine ExtLE.antisymm (iterate_least hD hb hN _ ?_) (iterate_least hD hb hN _ (ExtLE.of_eq ?_))
  · rw [iterate_naturality]
    refine iterate_least hD hb hN _ (ExtLE.of_eq ?_)
    rw [bind_natural, ← hk, iterate_fixed]
  · rw [hk]
    conv_rhs => rw [← iterate_fixed hD hb hN (iterate hD hb hN h)]
    rw [← iterate_bind_fixed hD hb hN h, iterate_fixed]

/-- **Uniformity** (34.8): if `f u = L_Σ(id_Y + u) k` then `f‡ u = k‡`. -/
theorem iterate_uniform {f : X ⟶ (L (Y ⨿ X)).obj} {k : Z ⟶ (L (Y ⨿ Z)).obj} {r : Z ⟶ X}
    (h : r ≫ f = k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    r ≫ iterate hD hb hN f = iterate hD hb hN k := by
  refine PartialMapClassifier.hom_ext _ fun z y => ?_
  rw [← Category.assoc, iterate_value, iterate_value]
  exact exists_congr fun n => returnsIn_uniform hD h n z y

/-- **Theorem 34.11 on `E`: `L_Σ` is a complete Elgot monad**, with iteration by exact finite
returns. -/
def completeElgot : CompleteElgotMonad (PartialMapClassifier.liftingMonad hD L) where
  iterate f := iterate hD hb hN f
  fixpoint f := by
    rw [kleisliExt_lifting]
    exact iterate_fixed hD hb hN f
  naturality f g := by
    rw [kleisliExt_lifting, kleisliExt_lifting]
    exact iterate_naturality hD hb hN f g
  codiagonal h := iterate_codiagonal hD hb hN h
  uniformity r f k h := iterate_uniform hD hb hN h

/-! ## Iteration with parameters -/

/-- Iteration of a family `f : Γ × X → L_Σ(Y + X)` of arrows `X → L_Σ(Y + X)`. -/
def iterateFamily (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) : Γ ⊗ X ⟶ (L Y).obj :=
  iterate hD hb hN (parametrized hD f)

/-- **Iteration commutes with parameter substitution.** -/
theorem iterateFamily_substitute (u : Δ ⟶ Γ) (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) :
    u ▷ X ≫ iterateFamily hD hb hN f = iterateFamily hD hb hN (u ▷ X ≫ f) :=
  iterate_uniform hD hb hN (parametrized_substitute hD u f)

omit [Regular C] in
theorem carry_desc (b : Γ ⊗ X ⟶ W) (a : Y ⟶ W) :
    carry Γ Y X ≫ coprod.desc a b = casesOn (snd Γ Y ≫ a) b :=
  casesOn_ext
    (fun T γ y => by
      rw [carry, lift_inl_casesOn_assoc, lift_inl_casesOn, Category.assoc, coprod.inl_desc])
    (fun T γ x => by
      rw [carry, lift_inr_casesOn_assoc, lift_inr_casesOn, coprod.inr_desc])

/-- The fixed-point equation of a family: `f_γ‡ = [η_Y, f_γ‡]⋆ f_γ`. -/
theorem iterateFamily_fixed (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) :
    PartialMapClassifier.pairWith L (fst Γ X) f ≫ bind hD L (casesOn (snd Γ Y ≫ (L Y).defined)
      (iterateFamily hD hb hN f)) = iterateFamily hD hb hN f := by
  have h := iterate_fixed hD hb hN (parametrized hD f)
  rw [parametrized, Category.assoc, map_bind, carry_desc] at h
  exact h

/-- A constant family is iterated pointwise. -/
theorem iterateFamily_const :
    iterateFamily hD hb hN (snd Γ X ≫ f) = snd Γ X ≫ iterate hD hb hN f := by
  refine (iterate_uniform hD hb hN ?_).symm
  have e₁ : carry Γ Y X ≫ coprod.map (𝟙 Y) (snd Γ X) = snd Γ (Y ⨿ X) := casesOn_ext
    (fun T γ y => by
      rw [carry, lift_inl_casesOn_assoc, Category.assoc, coprod.inl_map, Category.id_comp,
        lift_snd_assoc, lift_snd])
    (fun T γ x => by
      rw [carry, lift_inr_casesOn_assoc, coprod.inr_map, lift_snd_assoc, lift_snd])
  rw [parametrized, Category.assoc, ← Functor.map_comp, e₁]
  refine PartialMapClassifier.hom_ext _ fun p y => ?_
  rw [← Category.assoc, ← Category.assoc, Partial.map_value hD]
  constructor
  · intro h
    refine ⟨lift (p ≫ fst _ _) y, (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_fst], ?_⟩, by rw [lift_snd]⟩
    rw [lift_snd, ← h, Category.assoc]
  · rintro ⟨w, hw, rfl⟩
    rw [Category.assoc]
    exact ((PartialMapClassifier.pairWith_value L _ _ _ _).mp hw).2

/-- A family of arrows `X → W`, as an arrow into the function object. -/
def ofFamily (f : Γ ⊗ X ⟶ W) : Γ ⟶ (ihom X).obj W :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ f)

/-- An arrow into the function object, as a family. -/
def toFamily (g : Γ ⟶ (ihom X).obj W) : Γ ⊗ X ⟶ W :=
  lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry g

omit [Regular C] [HasFiniteCoproducts C] in
theorem toFamily_ofFamily (f : Γ ⊗ X ⟶ W) : toFamily (ofFamily f) = f := by
  rw [toFamily, ofFamily, MonoidalClosed.uncurry_curry, ← Category.assoc, comp_lift, lift_fst,
    lift_snd, lift_fst_snd, Category.id_comp]

omit [Regular C] [HasFiniteCoproducts C] in
theorem ofFamily_toFamily (g : Γ ⟶ (ihom X).obj W) : ofFamily (toFamily g) = g := by
  rw [toFamily, ofFamily, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
    Category.id_comp, MonoidalClosed.curry_uncurry]

omit [Regular C] [HasFiniteCoproducts C] in
theorem comp_ofFamily (u : Δ ⟶ Γ) (f : Γ ⊗ X ⟶ W) : u ≫ ofFamily f = ofFamily (u ▷ X ≫ f) := by
  rw [ofFamily, ofFamily, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

omit [Regular C] [HasFiniteCoproducts C] in
theorem toFamily_comp (u : Δ ⟶ Γ) (g : Γ ⟶ (ihom X).obj W) :
    toFamily (u ≫ g) = u ▷ X ≫ toFamily g := by
  have h := comp_ofFamily u (toFamily g)
  rw [ofFamily_toFamily] at h
  rw [h, toFamily_ofFamily]

variable (L) in
/-- **The iteration operation** `(−)‡ : [X, L_Σ(Y + X)] → [X, L_Σ Y]`, as one internal arrow. -/
def iterateArrow (X Y : C) : (ihom X).obj (L (Y ⨿ X)).obj ⟶ (ihom X).obj (L Y).obj :=
  ofFamily (iterateFamily hD hb hN (toFamily (𝟙 _)))

/-- The internal operation iterates every family, in every context. -/
theorem iterateArrow_spec (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) :
    ofFamily f ≫ iterateArrow L hD hb hN X Y = ofFamily (iterateFamily hD hb hN f) := by
  rw [iterateArrow, comp_ofFamily, iterateFamily_substitute, ← toFamily_comp, Category.comp_id,
    toFamily_ofFamily]

/-! ### Strength -/

/-- `Γ × (Y + X) → Γ × Y + Γ × X`. -/
def distribute (Γ Y X : C) : Γ ⊗ (Y ⨿ X) ⟶ (Γ ⊗ Y) ⨿ (Γ ⊗ X) := casesOn coprod.inl coprod.inr

/-- The family `(γ, x) ↦ (γ, f x)`, with the parameter attached to returns and states. -/
def strengthened (Γ : C) (f : X ⟶ (L (Y ⨿ X)).obj) : Γ ⊗ X ⟶ (L ((Γ ⊗ Y) ⨿ (Γ ⊗ X))).obj :=
  Γ ◁ f ≫ PartialMapClassifier.strength L Γ (Y ⨿ X) ≫
    (PartialMapClassifier.liftingFunctor hD L).map (distribute Γ Y X)

omit [HasFiniteCoproducts C] in
omit [MonoidalClosed C] in
theorem strength_value' (g : X ⟶ (L Y).obj) (γ : T ⟶ Γ) (x : T ⟶ X) (p : T ⟶ Γ ⊗ Y) :
    lift γ x ≫ Γ ◁ g ≫ PartialMapClassifier.strength L Γ Y = p ≫ (L (Γ ⊗ Y)).defined ↔
      γ = p ≫ fst _ _ ∧ x ≫ g = (p ≫ snd _ _) ≫ (L Y).defined := by
  have e : lift γ x ≫ Γ ◁ g ≫ PartialMapClassifier.strength L Γ Y =
      PartialMapClassifier.pairWith L γ (x ≫ g) := by
    rw [← Category.assoc, lift_whiskerLeft]
    rfl
  have h := PartialMapClassifier.pairWith_value L γ (x ≫ g) (𝟙 T) p
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h
  rw [e, h]

theorem strengthened_returns {γ : T ⟶ Γ} {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) :
    Returns L (strengthened hD Γ f) (lift γ x) (lift γ y) := by
  change lift γ x ≫ strengthened hD Γ f = _
  rw [strengthened, ← Category.assoc (Γ ◁ f), ← Category.assoc, Partial.map_value hD]
  refine ⟨lift γ (y ≫ coprod.inl), (strength_value' _ _ _ _).mpr ⟨by rw [lift_fst], ?_⟩, ?_⟩
  · rw [lift_snd]
    exact h
  · rw [distribute, lift_inl_casesOn]

theorem strengthened_continues {γ : T ⟶ Γ} {x x' : T ⟶ X} (h : Continues L f x x') :
    Continues L (strengthened hD Γ f) (lift γ x) (lift γ x') := by
  change lift γ x ≫ strengthened hD Γ f = _
  rw [strengthened, ← Category.assoc (Γ ◁ f), ← Category.assoc, Partial.map_value hD]
  refine ⟨lift γ (x' ≫ coprod.inr), (strength_value' _ _ _ _).mpr ⟨by rw [lift_fst], ?_⟩, ?_⟩
  · rw [lift_snd]
    exact h
  · rw [distribute, lift_inr_casesOn]

/-- **Iteration is compatible with the strength of `L_Σ`**: `τ (Γ × f‡) = (L_Σ(d) τ (Γ × f))‡`. -/
theorem strength_iterate : Γ ◁ iterate hD hb hN f ≫ PartialMapClassifier.strength L Γ Y =
    iterate hD hb hN (strengthened hD Γ f) := by
  refine ExtLE.antisymm (fun T q p hp => ?_) (iterate_least hD hb hN _ fun T q p hp => ?_)
  · have eq : q = lift (q ≫ fst _ _) (q ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have ep : p = lift (p ≫ fst _ _) (p ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [eq] at hp ⊢
    obtain ⟨h₁, h₂⟩ := (strength_value' _ _ _ _).mp hp
    obtain ⟨n, hn⟩ := (iterate_value hD hb hN f _ _).mp h₂
    let Q : Subobject (Γ ⊗ (X ⊗ Y)) := equalizerSubobject
      (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ iterate hD hb hN (strengthened hD Γ f))
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (L (Γ ⊗ Y)).defined)
    have hQ : ∀ {T : C} (γ : T ⟶ Γ) (x : T ⟶ X) (y : T ⟶ Y),
        Q.Factors (lift γ (lift x y)) ↔ lift γ x ≫ iterate hD hb hN (strengthened hD Γ f) =
          lift γ y ≫ (L (Γ ⊗ Y)).defined := by
      intro T γ x y
      rw [equalizerSubobject_factors_iff, ← Category.assoc, ← Category.assoc, comp_lift,
        comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc, lift_fst, lift_snd]
    have key := (hQ _ _ _).mp (returnsIn_induction Q
      (fun T γ x y hr => (hQ _ _ _).mpr ((strengthened_returns hD f hr).iterate hD hb hN))
      (fun T γ x x' y hc hq => (hQ _ _ _).mpr
        (((strengthened_continues hD f hc).iterate hD hb hN).trans ((hQ _ _ _).mp hq)))
      (q ≫ fst _ _) hn)
    rw [key]
    conv_rhs => rw [ep, ← h₁]
  · have eq : q = lift (q ≫ fst _ _) (q ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    -- the first step of `(γ, x) ↦ (γ, f x)` is a step of `f` at `x`
    obtain ⟨w, hw⟩ := exists_step_of_bind hD hp
    have hw' := hw
    rw [strengthened, ← Category.assoc (Γ ◁ f), ← Category.assoc, Partial.map_value hD] at hw'
    obtain ⟨p', hp', -⟩ := hw'
    rw [eq] at hp'
    have hf := ((strength_value' _ _ _ _).mp hp').2
    rw [← hp]
    refine step_eq hf (fun S e y hy => ?_) (fun S e x' hx' => ?_)
    · have hr := strengthened_returns hD f (γ := e ≫ q ≫ fst _ _) hy
      have e₁ : lift (e ≫ q ≫ fst _ _) (e ≫ q ≫ snd _ _) = e ≫ q := by rw [← comp_lift, ← eq]
      have k := hr.bind hD (coprod.desc (L (Γ ⊗ Y)).defined
        (Γ ◁ iterate hD hb hN f ≫ PartialMapClassifier.strength L Γ Y))
      rw [coprod.inl_desc, e₁, Category.assoc] at k
      rw [k, ← Category.assoc, ← e₁, strength_value', lift_fst, lift_snd]
      exact ⟨rfl, hy.iterate hD hb hN⟩
    · have hr := strengthened_continues hD f (γ := e ≫ q ≫ fst _ _) hx'
      have e₁ : lift (e ≫ q ≫ fst _ _) (e ≫ q ≫ snd _ _) = e ≫ q := by rw [← comp_lift, ← eq]
      have k := hr.bind hD (coprod.desc (L (Γ ⊗ Y)).defined
        (Γ ◁ iterate hD hb hN f ≫ PartialMapClassifier.strength L Γ Y))
      rw [coprod.inr_desc, e₁, Category.assoc] at k
      have e₂ : e ≫ q ≫ Γ ◁ iterate hD hb hN f ≫ PartialMapClassifier.strength L Γ Y =
          lift (e ≫ q ≫ fst _ _) (e ≫ q ≫ snd _ _) ≫ Γ ◁ iterate hD hb hN f ≫
            PartialMapClassifier.strength L Γ Y := by rw [e₁, Category.assoc]
      rw [k, e₂, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, hx'.iterate hD hb hN]

end Laws

end FiniteReturns

end EffectiveDomainTheory
