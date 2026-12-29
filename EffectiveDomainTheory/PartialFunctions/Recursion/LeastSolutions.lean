import EffectiveDomainTheory.DomainTheory.ChainSuprema

/-!
# Least solutions of parametrized monotone equations (§34)

For a monotone map `F : P × Q → Q` of internal preorders, `s : P → Q` is the least solution of
`d = F(x, d)` when, at every generalized element `x`, `F(x, s(x)) = s(x)` and `s(x) ≤ z` for every
pre-fixed point `F(x, z) ≤ z` (`IsLeastSolution`). This module contains the order-theoretic part of
§34, which applies both to effective dcpos and to the algebras of `JΣ`.

* **Iterates.** `a₀(x) = ⊥`, `aₙ₊₁(x) = F(x, aₙ(x))`, by internal recursion on `n : N`
  (`iterate`, `iterate_zero`, `iterate_succ`, `iterate_unique`). They increase
  (`iterate_increasing`) and lie below every pre-fixed point (`iterate_le`). If `F` preserves
  suprema of sequences, the supremum of the iterates is the least solution
  (`isLeastSolution_of_isChainSup`).
* **Consequences of leastness alone**: uniqueness (`IsLeastSolution.unique`), monotonicity in the
  parameter and in `F` (`IsLeastSolution.monotone`, `IsLeastSolution.mono`), substitution of
  parameters (`IsLeastSolution.param`), dinaturality (34.3) (`IsLeastSolution.dinatural`), the
  double-dagger equation (`IsLeastSolution.diagonal`) and the Bekić decomposition of
  Proposition 34.5 (`IsLeastSolution.bekic`).
* **Strict simulation** (Proposition 34.6) at the level of iterates (`iterate_simulation`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {Γ Δ S T : C} {P P' Q Q' R : OmegaCat ρ}

/-! ## Least solutions -/

/-- `s(x)` is the least solution of `d = F(x, d)`, in every context: it is a solution, and it
lies below every pre-fixed point. -/
structure IsLeastSolution (F : P.product Q ⟶ Q) (s : P.carrier ⟶ Q.carrier) : Prop where
  fixed : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier), lift x (x ≫ s) ≫ F.arrow = x ≫ s
  least : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (z : T ⟶ Q.carrier),
    Q.relates (lift x z ≫ F.arrow) z → Q.relates (x ≫ s) z

theorem product_map_rel (F : P.product Q ⟶ R) {x x' : T ⟶ P.carrier} {y y' : T ⟶ Q.carrier}
    (hx : P.relates x x') (hy : Q.relates y y') :
    R.relates (lift x y ≫ F.arrow) (lift x' y' ≫ F.arrow) :=
  F.map_rel ((OmegaCat.product_relates ..).mpr
    ⟨by simpa only [lift_fst] using hx, by simpa only [lift_snd] using hy⟩)

namespace IsLeastSolution

variable {F G : P.product Q ⟶ Q} {s t : P.carrier ⟶ Q.carrier}

/-- Least solutions are unique. -/
theorem unique (sep : Q.IsSeparated) (hs : IsLeastSolution F s) (ht : IsLeastSolution F t) :
    s = t := by
  have key : ∀ {s t : P.carrier ⟶ Q.carrier}, IsLeastSolution F s → IsLeastSolution F t →
      Q.relates s t := fun {s t} hs ht => by
    have k := hs.least (𝟙 P.carrier) t (by
      have h := ht.fixed (𝟙 P.carrier)
      rw [Category.id_comp] at h
      rw [h]
      exact Q.refl _)
    rwa [Category.id_comp] at k
  exact sep (key hs ht) (key ht hs)

/-- A fixed point at `x` lies above the least solution. -/
theorem le_of_fixed (hs : IsLeastSolution F s) {x : T ⟶ P.carrier} {z : T ⟶ Q.carrier}
    (hz : lift x z ≫ F.arrow = z) : Q.relates (x ≫ s) z :=
  hs.least x z (by rw [hz]; exact Q.refl _)

/-- **`F ≤ G` implies `F† ≤ G†`**, at every generalized parameter. -/
theorem mono (hs : IsLeastSolution F s) (ht : IsLeastSolution G t) (x : T ⟶ P.carrier)
    (h : ∀ z : T ⟶ Q.carrier, Q.relates (lift x z ≫ F.arrow) (lift x z ≫ G.arrow)) :
    Q.relates (x ≫ s) (x ≫ t) :=
  hs.least x (x ≫ t) (by
    have k := h (x ≫ t)
    rwa [ht.fixed] at k)

/-- The least solution is monotone in the parameter. -/
theorem monotone (hs : IsLeastSolution F s) ⦃x y : T ⟶ P.carrier⦄ (h : P.relates x y) :
    Q.relates (x ≫ s) (y ≫ s) :=
  hs.least x (y ≫ s) (by
    have k := product_map_rel F h (Q.refl (y ≫ s))
    rwa [hs.fixed] at k)

/-- The least solution as a map of internal preorders. -/
def functor (hs : IsLeastSolution F s) : P ⟶ Q :=
  OmegaFunctor.ofArrow s fun _ _ _ h => hs.monotone h

@[simp] theorem functor_arrow (hs : IsLeastSolution F s) : hs.functor.arrow = s := rfl

/-- **The parameter equation**: `F ∘ (h × id)` has least solution `F† h`. -/
theorem param (hs : IsLeastSolution F s) (h : P' ⟶ P) {F' : P'.product Q ⟶ Q}
    (hF : ∀ ⦃T : C⦄ (x : T ⟶ P'.carrier) (z : T ⟶ Q.carrier),
      lift x z ≫ F'.arrow = lift (x ≫ h.arrow) z ≫ F.arrow) :
    IsLeastSolution F' (h.arrow ≫ s) where
  fixed T x := by rw [hF, ← Category.assoc, hs.fixed]
  least T x z hz := by
    rw [hF] at hz
    rw [← Category.assoc]
    exact hs.least _ z hz

/-- **Dinaturality (34.3).** If `a(x) = μd. g(x, f(x, d))` and `b(x) = μe. f(x, g(x, e))`, then
`a(x) = g(x, b(x))`. -/
theorem dinatural {f : P.product Q ⟶ R} {g : P.product R ⟶ Q}
    {gf : P.product Q ⟶ Q} {fg : P.product R ⟶ R} (sep : Q.IsSeparated)
    (hgf : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (d : T ⟶ Q.carrier),
      lift x d ≫ gf.arrow = lift x (lift x d ≫ f.arrow) ≫ g.arrow)
    (hfg : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (e : T ⟶ R.carrier),
      lift x e ≫ fg.arrow = lift x (lift x e ≫ g.arrow) ≫ f.arrow)
    {a : P.carrier ⟶ Q.carrier} {b : P.carrier ⟶ R.carrier}
    (ha : IsLeastSolution gf a) (hb : IsLeastSolution fg b) (x : T ⟶ P.carrier) :
    x ≫ a = lift x (x ≫ b) ≫ g.arrow := by
  have hfa := ha.fixed x
  have hfb := hb.fixed x
  rw [hgf] at hfa
  rw [hfg] at hfb
  -- `g(b)` is a fixed point of `g f`, so `a ≤ g(b)`.
  have h₁ : Q.relates (x ≫ a) (lift x (x ≫ b) ≫ g.arrow) :=
    ha.le_of_fixed (by rw [hgf, hfb])
  -- Similarly `b ≤ f(a)`, whence `g(b) ≤ g(f(a)) = a`.
  have h₂ : R.relates (x ≫ b) (lift x (x ≫ a) ≫ f.arrow) :=
    hb.le_of_fixed (by rw [hfg, hfa])
  refine sep h₁ ?_
  have h₃ := product_map_rel g (P.refl x) h₂
  rwa [hfa] at h₃

/-- **The double-dagger equation**: `μd. μe. h(x, d, e) = μd. h(x, d, d)`. -/
theorem diagonal {h : (P.product Q).product Q ⟶ Q} {k : P.product Q ⟶ Q} (sep : Q.IsSeparated)
    (hk : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (d : T ⟶ Q.carrier),
      lift x d ≫ k.arrow = lift (lift x d) d ≫ h.arrow)
    {i : P.carrier ⊗ Q.carrier ⟶ Q.carrier} (hi : IsLeastSolution h i)
    {a c : P.carrier ⟶ Q.carrier} (ha : IsLeastSolution hi.functor a) (hc : IsLeastSolution k c)
    (x : T ⟶ P.carrier) : x ≫ a = x ≫ c := by
  have hfa : lift x (x ≫ a) ≫ i = x ≫ a := ha.fixed x
  have hfi : lift (lift x (x ≫ a)) (lift x (x ≫ a) ≫ i) ≫ h.arrow = lift x (x ≫ a) ≫ i :=
    hi.fixed (lift x (x ≫ a))
  rw [hfa] at hfi
  have hfc := hc.fixed x
  rw [hk] at hfc
  refine sep (ha.least x (x ≫ c) ?_) (hc.le_of_fixed (by rw [hk, hfi]))
  -- `h(x, c, c) = c`, so the inner least fixed point at `(x, c)` is at most `c`.
  exact hi.le_of_fixed (x := lift x (x ≫ c)) hfc

/-- **The Bekić decomposition (Proposition 34.5).** With `b(x, d) = μe. g(x, d, e)` and
`a(x) = μd. f(x, d, b(x, d))`, the least simultaneous solution is `(a(x), b(x, a(x)))`. -/
theorem bekic {f : (P.product Q).product R ⟶ Q} {g : (P.product Q).product R ⟶ R}
    {fg : P.product (Q.product R) ⟶ Q.product R}
    (hfg : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (d : T ⟶ Q.carrier) (e : T ⟶ R.carrier),
      lift x (lift d e) ≫ fg.arrow =
        lift (lift (lift x d) e ≫ f.arrow) (lift (lift x d) e ≫ g.arrow))
    {b : P.carrier ⊗ Q.carrier ⟶ R.carrier} (hb : IsLeastSolution g b)
    {fb : P.product Q ⟶ Q}
    (hfb : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (d : T ⟶ Q.carrier),
      lift x d ≫ fb.arrow = lift (lift x d) (lift x d ≫ b) ≫ f.arrow)
    {a : P.carrier ⟶ Q.carrier} (ha : IsLeastSolution fb a) :
    IsLeastSolution fg (lift a (lift (𝟙 _) a ≫ b)) where
  fixed T x := by
    have h₁ := ha.fixed x
    have h₂ : lift (lift x (x ≫ a)) (lift x (x ≫ a) ≫ b) ≫ g.arrow = lift x (x ≫ a) ≫ b :=
      hb.fixed _
    rw [hfb] at h₁
    rw [comp_lift, ← Category.assoc, comp_lift, Category.comp_id, hfg, h₁, h₂]
  least T x z hz := by
    obtain ⟨d, e, rfl⟩ : ∃ d e, z = lift d e := ⟨z ≫ fst _ _, z ≫ snd _ _, by
      rw [lift_comp_fst_snd]⟩
    rw [hfg] at hz
    have hz' := (OmegaCat.product_relates ..).mp hz
    simp only [lift_fst, lift_snd] at hz'
    -- inner leastness: `b(x, d) ≤ e`
    have h₁ : R.relates (lift x d ≫ b) e := hb.least (lift x d) e hz'.2
    -- monotonicity: `f(x, d, b(x, d)) ≤ d`, so `a(x) ≤ d`
    have h₂ : Q.relates (x ≫ a) d := ha.least x d (by
      rw [hfb]
      exact Q.trans (product_map_rel f ((P.product Q).refl _) h₁) hz'.1)
    -- monotonicity of the parametrized least solution: `b(x, a(x)) ≤ b(x, d) ≤ e`
    have h₃ : R.relates (lift x (x ≫ a) ≫ b) e := R.trans
      (hb.monotone ((OmegaCat.product_relates ..).mpr
        ⟨by simpa only [lift_fst] using P.refl x, by simpa only [lift_snd] using h₂⟩)) h₁
    rw [comp_lift, ← Category.assoc, comp_lift, Category.comp_id]
    exact (OmegaCat.product_relates ..).mpr
      ⟨by simpa only [lift_fst] using h₂, by simpa only [lift_snd] using h₃⟩

end IsLeastSolution

/-! ## Iterates -/

variable [MonoidalClosed C] (𝒩 : NumeralObject C)

namespace NumeralObject

/-- The pairs `(x, aₙ(x))`, by iteration of `(x, d) ↦ (x, F(x, d))` from `(x, ⊥)`. -/
def iteratePairs (F : P.product Q ⟶ Q) (b : 𝟙_ C ⟶ Q.carrier) :
    𝒩.N ⊗ P.carrier ⟶ P.carrier ⊗ Q.carrier :=
  𝒩.iter (lift (𝟙 _) (toUnit _ ≫ b)) (lift (fst _ _) F.arrow)

/-- **The iterates** `a₀(x) = ⊥`, `aₙ₊₁(x) = F(x, aₙ(x))`. -/
def iterate (F : P.product Q ⟶ Q) (b : 𝟙_ C ⟶ Q.carrier) : 𝒩.N ⊗ P.carrier ⟶ Q.carrier :=
  𝒩.iteratePairs F b ≫ snd _ _

variable {𝒩} {F G : P.product Q ⟶ Q} {b : 𝟙_ C ⟶ Q.carrier}

theorem iteratePairs_fst (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier) :
    lift n x ≫ 𝒩.iteratePairs F b ≫ fst _ _ = x := by
  have k := 𝒩.induction_eq (f := 𝒩.iteratePairs F b ≫ fst _ _) (g := snd _ _)
    (fun T γ => by
      rw [← Category.assoc, iteratePairs, iter_zero, Category.assoc, lift_fst, lift_snd,
        Category.comp_id])
    (fun T n γ h => by
      rw [lift_snd] at h ⊢
      rw [← Category.assoc, iteratePairs, iter_succ, Category.assoc, Category.assoc, lift_fst]
      exact h) n x
  rwa [lift_snd] at k

theorem lift_iteratePairs (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier) :
    lift n x ≫ 𝒩.iteratePairs F b = lift x (lift n x ≫ 𝒩.iterate F b) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, iteratePairs_fst]
  · rw [lift_snd, iterate, Category.assoc]

/-- `a₀(x) = ⊥`. -/
theorem iterate_zero (x : T ⟶ P.carrier) :
    lift (𝒩.zeroAt T) x ≫ 𝒩.iterate F b = toUnit T ≫ b := by
  rw [iterate, ← Category.assoc, iteratePairs, iter_zero, Category.assoc, lift_snd,
    ← Category.assoc, comp_toUnit]

/-- `aₙ₊₁(x) = F(x, aₙ(x))`. -/
theorem iterate_succ (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier) :
    lift (n ≫ 𝒩.succ) x ≫ 𝒩.iterate F b = lift x (lift n x ≫ 𝒩.iterate F b) ≫ F.arrow := by
  rw [← lift_iteratePairs]
  conv_lhs => rw [iterate, ← Category.assoc, iteratePairs, iter_succ, Category.assoc,
    Category.assoc, lift_snd]
  rw [Category.assoc, iteratePairs]

/-- The recursion equations determine the iterates. -/
theorem iterate_unique (a : 𝒩.N ⊗ P.carrier ⟶ Q.carrier)
    (h0 : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier), lift (𝒩.zeroAt T) x ≫ a = toUnit T ≫ b)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier),
      lift (n ≫ 𝒩.succ) x ≫ a = lift x (lift n x ≫ a) ≫ F.arrow) :
    a = 𝒩.iterate F b :=
  hom_ext_lift fun T n x => 𝒩.induction_eq (fun T x => by rw [h0, iterate_zero])
    (fun T n x h => by rw [hs, h, iterate_succ]) n x

/-- **Monotonicity makes the iteration increasing.** -/
theorem iterate_increasing (hb : ∀ ⦃T : C⦄ (z : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) z) :
    𝒩.IsIncreasing Q (𝒩.iterate F b) := by
  intro T n x
  let A : Subobject (𝒩.N ⊗ P.carrier) :=
    pull (lift (𝒩.iterate F b) (lift (fst _ _ ≫ 𝒩.succ) (snd _ _) ≫ 𝒩.iterate F b)) Q.matrix
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier), A.Factors (lift n x) ↔
      Q.relates (lift n x ≫ 𝒩.iterate F b) (lift (n ≫ 𝒩.succ) x ≫ 𝒩.iterate F b) := by
    intro T n x
    simp only [A, holds_pull, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_snd]
  refine (hA n x).mp (𝒩.induction A (fun T x => (hA _ x).mpr ?_)
    (fun T n x h => (hA _ x).mpr ?_) n x)
  · rw [iterate_zero]
    exact hb _
  · rw [iterate_succ n x, iterate_succ (n ≫ 𝒩.succ) x]
    exact product_map_rel F (P.refl x) ((hA n x).mp h)

/-- **Induction bounds every iterate by any pre-fixed point.** -/
theorem iterate_le (hb : ∀ ⦃T : C⦄ (z : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) z)
    {x : T ⟶ P.carrier} {z : T ⟶ Q.carrier} (hz : Q.relates (lift x z ≫ F.arrow) z)
    (e : S ⟶ T) (n : S ⟶ 𝒩.N) :
    Q.relates (lift n (e ≫ x) ≫ 𝒩.iterate F b) (e ≫ z) := by
  let A : Subobject (𝒩.N ⊗ T) :=
    pull (lift (𝒩.N ◁ x ≫ 𝒩.iterate F b) (snd _ _ ≫ z)) Q.matrix
  have hA : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T), A.Factors (lift n e) ↔
      Q.relates (lift n (e ≫ x) ≫ 𝒩.iterate F b) (e ≫ z) := by
    intro S n e
    rw [holds_pull, comp_lift, ← Category.assoc, lift_whiskerLeft, lift_snd_assoc]
  refine (hA n e).mp (𝒩.induction A (fun S e => (hA _ e).mpr ?_)
    (fun S n e h => (hA _ e).mpr ?_) n e)
  · rw [iterate_zero]
    exact hb _
  · rw [iterate_succ]
    have k := Q.reindex e hz
    rw [comp_lift_assoc] at k
    exact Q.trans (product_map_rel F (P.refl _) ((hA n e).mp h)) k

/-- The iterates are monotone in the parameter. -/
theorem iterate_monotone (hb : ∀ ⦃T : C⦄ (z : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) z)
    (n : T ⟶ 𝒩.N) {x y : T ⟶ P.carrier} (h : P.relates x y) :
    Q.relates (lift n x ≫ 𝒩.iterate F b) (lift n y ≫ 𝒩.iterate F b) := by
  let A : Subobject (𝒩.N ⊗ T) :=
    pull (lift (𝒩.N ◁ x ≫ 𝒩.iterate F b) (𝒩.N ◁ y ≫ 𝒩.iterate F b)) Q.matrix
  have hA : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T), A.Factors (lift n e) ↔
      Q.relates (lift n (e ≫ x) ≫ 𝒩.iterate F b) (lift n (e ≫ y) ≫ 𝒩.iterate F b) := by
    intro S n e
    rw [holds_pull, comp_lift, ← Category.assoc, ← Category.assoc, lift_whiskerLeft,
      lift_whiskerLeft]
  have k := (hA n (𝟙 T)).mp (𝒩.induction A (fun S e => (hA _ e).mpr ?_)
    (fun S n e h' => (hA _ e).mpr ?_) n (𝟙 T))
  · simpa only [Category.id_comp] using k
  · rw [iterate_zero]
    exact hb _
  · rw [iterate_succ, iterate_succ]
    exact product_map_rel F (P.reindex e h) ((hA n e).mp h')

/-- `F ≤ G` implies `aₙᶠ(x) ≤ aₙᴳ(x)` for every `n`. -/
theorem iterate_mono (h : ∀ ⦃T : C⦄ (p : T ⟶ P.carrier ⊗ Q.carrier),
      Q.relates (p ≫ F.arrow) (p ≫ G.arrow)) (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier) :
    Q.relates (lift n x ≫ 𝒩.iterate F b) (lift n x ≫ 𝒩.iterate G b) := by
  let A : Subobject (𝒩.N ⊗ P.carrier) := pull (lift (𝒩.iterate F b) (𝒩.iterate G b)) Q.matrix
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ P.carrier), A.Factors (lift n x) ↔
      Q.relates (lift n x ≫ 𝒩.iterate F b) (lift n x ≫ 𝒩.iterate G b) := by
    intro T n x
    rw [holds_pull, comp_lift]
  refine (hA n x).mp (𝒩.induction A (fun T x => (hA _ x).mpr ?_)
    (fun T n x h' => (hA _ x).mpr ?_) n x)
  · rw [iterate_zero, iterate_zero]
    exact Q.refl _
  · rw [iterate_succ, iterate_succ]
    exact Q.trans (product_map_rel F (P.refl x) ((hA n x).mp h')) (h _)

/-- The iterates commute with substitution of the parameter. -/
theorem iterate_param (h : P' ⟶ P) {F' : P'.product Q ⟶ Q}
    (hF : ∀ ⦃T : C⦄ (x : T ⟶ P'.carrier) (z : T ⟶ Q.carrier),
      lift x z ≫ F'.arrow = lift (x ≫ h.arrow) z ≫ F.arrow) :
    𝒩.N ◁ h.arrow ≫ 𝒩.iterate F b = 𝒩.iterate F' b :=
  iterate_unique _ (fun T x => by rw [← Category.assoc, lift_whiskerLeft, iterate_zero])
    (fun T n x => by
      rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft, iterate_succ,
        hF])

/-- **Strict simulation (Proposition 34.6), on iterates.** If `k ⊥ = ⊥'` and
`k(F(x, d)) = G(x, k(d))`, then `k(aₙᶠ(x)) = aₙᴳ(x)`. -/
theorem iterate_simulation {H : P.product Q' ⟶ Q'} {b' : 𝟙_ C ⟶ Q'.carrier} (k : Q ⟶ Q')
    (hk : b ≫ k.arrow = b')
    (hF : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (d : T ⟶ Q.carrier),
      (lift x d ≫ F.arrow) ≫ k.arrow = lift x (d ≫ k.arrow) ≫ H.arrow) :
    𝒩.iterate F b ≫ k.arrow = 𝒩.iterate H b' :=
  iterate_unique _ (fun T x => by rw [← Category.assoc, iterate_zero, Category.assoc, hk])
    (fun T n x => by
      rw [← Category.assoc, iterate_succ, hF, Category.assoc])

/-! ## The supremum of the iterates -/

/-- `f` preserves the suprema of increasing sequences, with parameters. -/
def PreservesChainSup (𝒩 : NumeralObject C) (f : P ⟶ Q) : Prop :=
  ∀ ⦃Γ : C⦄ ⦃a : 𝒩.N ⊗ Γ ⟶ P.carrier⦄ ⦃s : Γ ⟶ P.carrier⦄, 𝒩.IsIncreasing P a →
    𝒩.IsChainSup P a s → 𝒩.IsChainSup Q (a ≫ f.arrow) (s ≫ f.arrow)

omit [MonoidalClosed C] in
/-- `(x, s(x))` is the supremum of the sequence `(x, aₙ(x))` in the product. -/
theorem isChainSup_pair {a : 𝒩.N ⊗ Γ ⟶ Q.carrier} {s : Γ ⟶ Q.carrier}
    (hs : 𝒩.IsChainSup Q a s) (x : Γ ⟶ P.carrier) :
    𝒩.IsChainSup (P.product Q) (lift (snd _ _ ≫ x) a) (lift x s) := fun T γ z => by
  have hl : (P.product Q).relates (γ ≫ lift x s) z ↔ P.relates (γ ≫ x) (z ≫ fst _ _) ∧
      Q.relates (γ ≫ s) (z ≫ snd _ _) := by
    rw [OmegaCat.product_relates, comp_lift, lift_fst, lift_snd]
  have hr : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      (P.product Q).relates (lift n (e ≫ γ) ≫ lift (snd _ _ ≫ x) a) (e ≫ z) ↔
        P.relates (e ≫ γ ≫ x) (e ≫ z ≫ fst _ _) ∧
          Q.relates (lift n (e ≫ γ) ≫ a) (e ≫ z ≫ snd _ _) := by
    intro S e n
    rw [OmegaCat.product_relates, comp_lift, lift_fst, lift_snd, lift_snd_assoc]
    simp only [Category.assoc]
  rw [hl, hs]
  constructor
  · exact fun ⟨h₁, h₂⟩ S e n => (hr e n).mpr ⟨P.reindex e h₁, h₂ e n⟩
  · refine fun h => ⟨?_, fun S e n => ((hr e n).mp (h e n)).2⟩
    simpa only [Category.id_comp] using ((hr (𝟙 T) (𝒩.zeroAt T)).mp (h _ _)).1

/-- **Theorem 34.2, order-theoretic part.** If `F` preserves suprema of sequences, the supremum
of the iterates is the least solution:
`F(x, ⋁ₙ aₙ(x)) = ⋁ₙ aₙ₊₁(x) = ⋁ₙ aₙ(x)`. -/
theorem isLeastSolution_of_isChainSup (sep : Q.IsSeparated)
    (hb : ∀ ⦃T : C⦄ (z : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) z)
    (hF : 𝒩.PreservesChainSup F) {s : P.carrier ⟶ Q.carrier}
    (hs : 𝒩.IsChainSup Q (𝒩.iterate F b) s) : IsLeastSolution F s where
  fixed T x := by
    have hi := iterate_increasing (𝒩 := 𝒩) (F := F) hb
    have hi' : 𝒩.IsIncreasing (P.product Q)
        (lift (snd _ _ ≫ 𝟙 P.carrier) (𝒩.iterate F b)) := fun T n x => by
      rw [OmegaCat.product_relates, comp_lift, comp_lift, lift_fst, lift_fst, lift_snd, lift_snd,
        lift_snd_assoc, lift_snd_assoc]
      exact ⟨P.refl _, hi n x⟩
    have h₁ := hF hi' (isChainSup_pair hs (𝟙 P.carrier))
    have h₂ : lift (snd _ _ ≫ 𝟙 P.carrier) (𝒩.iterate F b) ≫ F.arrow =
        𝒩.succ ▷ P.carrier ≫ 𝒩.iterate F b := hom_ext_lift fun T n x => by
      rw [← Category.assoc, comp_lift, lift_snd_assoc, Category.comp_id, ← Category.assoc,
        lift_whiskerRight, iterate_succ]
    rw [h₂] at h₁
    have h₃ := h₁.unique sep (hs.shift hi)
    have h₄ := congrArg (x ≫ ·) h₃
    simpa only [← Category.assoc, comp_lift, Category.comp_id] using h₄
  least T x z hz := (hs x z).mpr fun _ e n => iterate_le hb hz e n

/-- Suprema of iterates commute with strict simulations that preserve suprema of sequences
(Proposition 34.6). -/
theorem isChainSup_simulation {H : P.product Q' ⟶ Q'} {b' : 𝟙_ C ⟶ Q'.carrier} (k : Q ⟶ Q')
    (hb : ∀ ⦃T : C⦄ (z : T ⟶ Q.carrier), Q.relates (toUnit T ≫ b) z)
    (hk : b ≫ k.arrow = b') (hk' : 𝒩.PreservesChainSup k)
    (hF : ∀ ⦃T : C⦄ (x : T ⟶ P.carrier) (d : T ⟶ Q.carrier),
      (lift x d ≫ F.arrow) ≫ k.arrow = lift x (d ≫ k.arrow) ≫ H.arrow)
    {s : P.carrier ⟶ Q.carrier} (hs : 𝒩.IsChainSup Q (𝒩.iterate F b) s) :
    𝒩.IsChainSup Q' (𝒩.iterate H b') (s ≫ k.arrow) := by
  rw [← iterate_simulation k hk hF]
  exact hk' (iterate_increasing hb) hs

end NumeralObject

end EffectiveDomainTheory
