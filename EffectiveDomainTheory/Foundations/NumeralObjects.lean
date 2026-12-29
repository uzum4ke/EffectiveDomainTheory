import EffectiveDomainTheory.DomainTheory.SierpinskiDomain
import EffectiveTopos.Topos.NaturalNumbersUniqueness

/-!
# Natural numbers objects (§30)

The typed function object of §30 is internal to a topos with an overt natural numbers object
`0 : 1 → N`, `s : N → N` (`NumeralObject`). The initiality property of the upstream
`EffectiveTopos.IsNaturalNumbersObject` has no parameters. Cartesian closure supplies them:

* iteration in a context, `it(0, γ) = z(γ)`, `it(n + 1, γ) = s(it(n, γ))`, with uniqueness
  (`NumeralObject.iter_zero`, `NumeralObject.iter_succ`, `NumeralObject.iter_unique`);
* induction for predicates with parameters (`NumeralObject.induction`).

The Peano properties follow: `0 ≠ n + 1` (`NumeralObject.degenerate_of_zero_eq_succ`) and `s` is
a split monomorphism (`NumeralObject.succ_pred`). By a double induction, equality of numerals is
decidable (`NumeralObject.decidable_eq`), so it is `Σ`-classified when `⊥ ∈ Σ`
(`NumeralObject.admissible_eq`). This is the decidability of the finite data of §30.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {Ω Γ S T X : C}

theorem hom_ext_lift {A B : C} {f g : A ⊗ B ⟶ X}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ A) (b : T ⟶ B), lift a b ≫ f = lift a b ≫ g) : f = g := by
  simpa only [lift_fst_snd, Category.id_comp] using h (fst A B) (snd A B)

variable (C) in
/-- A natural numbers object `0 : 1 → N`, `s : N → N` of `C`. -/
structure NumeralObject where
  /-- The object of numerals. -/
  N : C
  /-- `0 : 1 → N`. -/
  zero : 𝟙_ C ⟶ N
  /-- The successor `s : N → N`. -/
  succ : N ⟶ N
  /-- Initiality among objects with a point and an endomorphism. -/
  isNNO : IsNaturalNumbersObject isTerminalTensorUnit zero succ

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-- The numeral `0` in the context `T`. -/
abbrev zeroAt (T : C) : T ⟶ 𝒩.N := toUnit T ≫ 𝒩.zero

@[reassoc (attr := simp)] theorem comp_zeroAt (e : S ⟶ T) : e ≫ 𝒩.zeroAt T = 𝒩.zeroAt S := by
  rw [zeroAt, ← Category.assoc, comp_toUnit]

/-! ## Iteration with parameters -/

section Iteration

variable [MonoidalClosed C]

/-- The transpose `N → X^Γ` of iteration with parameters. -/
def iterCurried (z : Γ ⟶ X) (s : X ⟶ X) : 𝒩.N ⟶ (ihom Γ).obj X :=
  𝒩.isNNO.lift _ (MonoidalClosed.curry (fst Γ (𝟙_ C) ≫ z)) ((ihom Γ).map s)

/-- Iteration in a context: `it(0, γ) = z(γ)`, `it(n + 1, γ) = s(it(n, γ))`. -/
def iter (z : Γ ⟶ X) (s : X ⟶ X) : 𝒩.N ⊗ Γ ⟶ X :=
  lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (𝒩.iterCurried z s)

theorem iter_zero (z : Γ ⟶ X) (s : X ⟶ X) (γ : T ⟶ Γ) :
    lift (𝒩.zeroAt T) γ ≫ 𝒩.iter z s = γ ≫ z := by
  have h : lift γ (toUnit T ≫ 𝒩.zero) = lift γ (toUnit T) ≫ (Γ ◁ 𝒩.zero) := by
    rw [lift_whiskerLeft]
  rw [iter, ← Category.assoc, comp_lift, lift_snd, lift_fst, h, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, iterCurried, IsNaturalNumbersObject.zero_rec,
    MonoidalClosed.uncurry_curry, ← Category.assoc, lift_fst]

theorem iter_succ (z : Γ ⟶ X) (s : X ⟶ X) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    lift (n ≫ 𝒩.succ) γ ≫ 𝒩.iter z s = lift n γ ≫ 𝒩.iter z s ≫ s := by
  have h : lift γ (n ≫ 𝒩.succ) = lift γ n ≫ (Γ ◁ 𝒩.succ) := by rw [lift_whiskerLeft]
  simp only [iter, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  rw [h, Category.assoc, ← MonoidalClosed.uncurry_natural_left, iterCurried,
    IsNaturalNumbersObject.succ_rec, MonoidalClosed.uncurry_natural_right, Category.assoc]

theorem iter_unique (z : Γ ⟶ X) (s : X ⟶ X) (h : 𝒩.N ⊗ Γ ⟶ X)
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift (𝒩.zeroAt T) γ ≫ h = γ ≫ z)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      lift (n ≫ 𝒩.succ) γ ≫ h = lift n γ ≫ h ≫ s) :
    h = 𝒩.iter z s := by
  let h' : 𝒩.N ⟶ (ihom Γ).obj X := MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ h)
  have e : h' = 𝒩.iterCurried z s := by
    apply 𝒩.isNNO.unique
    · rw [← MonoidalClosed.curry_natural_left]
      congr 1
      apply hom_ext_lift
      intro T a b
      have hb : b = toUnit T := toUnit_unique _ _
      subst hb
      simp only [← Category.assoc, lift_whiskerLeft, comp_lift, lift_snd, lift_fst]
      rw [h0]
    · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
      congr 1
      apply hom_ext_lift
      intro T a n
      simp only [← Category.assoc, lift_whiskerLeft, comp_lift, lift_snd, lift_fst]
      rw [hs, Category.assoc]
  rw [iter, ← e, MonoidalClosed.uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    lift_fst_snd, Category.id_comp]

end Iteration

/-! ## Induction -/

section Induction

variable [MonoidalClosed C]

/-- **Induction** with parameters: a predicate on `N × Γ` that holds at `0` and is closed
under successor holds everywhere. -/
theorem induction (A : Subobject (𝒩.N ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), A.Factors (lift (𝒩.zeroAt T) γ))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      A.Factors (lift n γ) → A.Factors (lift (n ≫ 𝒩.succ) γ))
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) : A.Factors (lift n γ) := by
  let z : Γ ⟶ (A : C) := A.factorThru _ (h0 (𝟙 Γ))
  have hsA : A.Factors (lift (A.arrow ≫ fst _ _ ≫ 𝒩.succ) (A.arrow ≫ snd _ _)) := by
    have k := hs (A.arrow ≫ fst _ _) (A.arrow ≫ snd _ _)
      (by rw [← comp_lift, lift_fst_snd, Category.comp_id]; exact Subobject.factors_self _)
    simpa only [Category.assoc] using k
  let s : (A : C) ⟶ (A : C) := A.factorThru _ hsA
  have hid : 𝒩.iter z s ≫ A.arrow = 𝟙 _ := by
    have k₁ : 𝒩.iter z s ≫ A.arrow =
        𝒩.iter (lift (𝒩.zeroAt Γ) (𝟙 Γ)) (lift (fst _ _ ≫ 𝒩.succ) (snd _ _)) := by
      apply iter_unique
      · intro T γ
        rw [← Category.assoc, iter_zero, Category.assoc, Subobject.factorThru_arrow]
      · intro T n γ
        rw [← Category.assoc, iter_succ, Category.assoc, Category.assoc,
          Subobject.factorThru_arrow]
        simp only [comp_lift, Category.assoc]
    have k₂ : (𝟙 (𝒩.N ⊗ Γ)) =
        𝒩.iter (lift (𝒩.zeroAt Γ) (𝟙 Γ)) (lift (fst _ _ ≫ 𝒩.succ) (snd _ _)) := by
      apply iter_unique
      · intro T γ
        rw [Category.comp_id, comp_lift, Category.comp_id, ← Category.assoc,
          toUnit_unique (γ ≫ toUnit Γ) (toUnit T)]
      · intro T n γ
        rw [Category.comp_id, Category.id_comp, comp_lift, lift_fst_assoc, lift_snd]
    rw [k₁, ← k₂]
  have k : lift n γ = (lift n γ ≫ 𝒩.iter z s) ≫ A.arrow := by
    rw [Category.assoc, hid, Category.comp_id]
  rw [k]
  exact Subobject.factors_comp_arrow _

end Induction

/-! ## The Peano properties -/

section Peano

variable [Regular C] [MonoidalClosed C] {ρ : SubobjectRepresentableBy Ω}

variable (ρ) in
/-- `0 ≠ n + 1`: a context in which `0 = n + 1` is degenerate. -/
theorem degenerate_of_zero_eq_succ {n : T ⟶ 𝒩.N} (h : 𝒩.zeroAt T = n ≫ 𝒩.succ) :
    Truth.Degenerate ρ T := by
  let f := 𝒩.isNNO.lift Ω (Truth.bot ρ) (toUnit Ω ≫ Truth.top ρ)
  have k : toUnit T ≫ Truth.bot ρ = toUnit T ≫ Truth.top ρ := by
    have e := congrArg (· ≫ f) h
    simp only [Category.assoc, IsNaturalNumbersObject.zero_rec, f,
      IsNaturalNumbersObject.succ_rec] at e
    rw [e, ← Category.assoc, ← Category.assoc, toUnit_unique ((n ≫ _) ≫ toUnit Ω) (toUnit T)]
  rw [← Truth.holds_bot, k]
  exact (Truth.holds_name ρ ⊤ _).mpr (holds_top _)

omit [Regular C] [MonoidalClosed C] in
/-- The predecessor, `pred 0 = 0`, `pred (n + 1) = n`. -/
def pred : 𝒩.N ⟶ 𝒩.N :=
  𝒩.isNNO.lift (𝒩.N ⊗ 𝒩.N) (lift 𝒩.zero 𝒩.zero) (lift (fst _ _ ≫ 𝒩.succ) (fst _ _)) ≫ snd _ _

omit [Regular C] [MonoidalClosed C] in
theorem succ_pred : 𝒩.succ ≫ 𝒩.pred = 𝟙 𝒩.N := by
  let p := 𝒩.isNNO.lift (𝒩.N ⊗ 𝒩.N) (lift 𝒩.zero 𝒩.zero) (lift (fst _ _ ≫ 𝒩.succ) (fst _ _))
  have hp : p ≫ fst _ _ = 𝟙 _ := by
    apply 𝒩.isNNO.eq_id
    · rw [← Category.assoc, IsNaturalNumbersObject.zero_rec, lift_fst]
    · rw [← Category.assoc, IsNaturalNumbersObject.succ_rec, Category.assoc, lift_fst,
        Category.assoc]
  change 𝒩.succ ≫ p ≫ snd _ _ = _
  rw [← Category.assoc, IsNaturalNumbersObject.succ_rec, Category.assoc, lift_snd, hp]

omit [Regular C] [MonoidalClosed C] in
instance : Mono 𝒩.succ := ⟨fun g h e => by
  simpa only [Category.assoc, succ_pred, Category.comp_id] using congrArg (· ≫ 𝒩.pred) e⟩

/-! ## Decidable equality -/

variable (ρ) in
/-- Equality of numerals as a truth value. -/
def eqName : 𝒩.N ⊗ 𝒩.N ⟶ Ω := Truth.name ρ (graph (𝟙 𝒩.N))

theorem holds_eqName (a b : T ⟶ 𝒩.N) :
    Truth.Holds ρ (lift a b ≫ 𝒩.eqName ρ) ↔ a = b := by
  rw [eqName, Truth.holds_name, graph, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k ≫ lift (𝟙 𝒩.N) (𝟙 𝒩.N) : T ⟶ 𝒩.N ⊗ 𝒩.N) = lift a b := hk
    have h₁ := congrArg (· ≫ fst 𝒩.N 𝒩.N) hk'
    have h₂ := congrArg (· ≫ snd 𝒩.N 𝒩.N) hk'
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    rw [← h₁, ← h₂]
  · rintro rfl
    exact ⟨a, show a ≫ lift (𝟙 _) (𝟙 _) = _ by rw [comp_lift, Category.comp_id]⟩

private theorem eqName_eq_bot {a b : T ⟶ 𝒩.N}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ a = e ≫ b → Truth.Degenerate ρ S) :
    lift a b ≫ 𝒩.eqName ρ = toUnit T ≫ Truth.bot ρ :=
  Truth.eq_bot_of_not fun S e he => h e (by
    rw [← Category.assoc, comp_lift, holds_eqName] at he
    exact he)

private theorem decidable_of_ne {a b : T ⟶ 𝒩.N}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ a = e ≫ b → Truth.Degenerate ρ S) :
    (Truth.decidable ρ).Factors (lift a b ≫ 𝒩.eqName ρ) := by
  rw [𝒩.eqName_eq_bot h]
  exact holds_precomp Truth.decidable_bot _

private theorem decidable_refl (a : T ⟶ 𝒩.N) :
    (Truth.decidable ρ).Factors (lift a a ≫ 𝒩.eqName ρ) := by
  rw [Truth.eq_top_of_holds ((𝒩.holds_eqName a a).mpr rfl)]
  exact holds_precomp Truth.decidable_top _

private theorem eqName_succ (a b : T ⟶ 𝒩.N) :
    lift (a ≫ 𝒩.succ) (b ≫ 𝒩.succ) ≫ 𝒩.eqName ρ = lift a b ≫ 𝒩.eqName ρ := by
  apply Truth.ext (ρ := ρ)
  intro S e
  simp only [← Category.assoc, comp_lift, holds_eqName]
  exact ⟨fun h => (cancel_mono _).mp h, fun h => by rw [h]⟩

/-- Equality of numerals is **decidable**: `∀ n m [n = m ∨ n ≠ m]`. -/
theorem decidable_eq (a b : T ⟶ 𝒩.N) :
    (Truth.decidable ρ).Factors (lift a b ≫ 𝒩.eqName ρ) := by
  let D : Subobject (𝒩.N ⊗ 𝒩.N) := pull (𝒩.eqName ρ) (Truth.decidable ρ)
  have hD : ∀ {S : C} (x y : S ⟶ 𝒩.N),
      D.Factors (lift x y) ↔ (Truth.decidable ρ).Factors (lift x y ≫ 𝒩.eqName ρ) :=
    fun x y => holds_pull _ _ _
  -- `E(n) ⇔ ∀ m. D(n, m)`, a predicate on `N × 1`.
  let E : Subobject (𝒩.N ⊗ 𝟙_ C) :=
    pull (fst _ _) (forallOn ρ 𝒩.N (pull (lift (snd _ _) (fst _ _)) D))
  have hE : ∀ {S : C} (n : S ⟶ 𝒩.N) (t : S ⟶ 𝟙_ C), E.Factors (lift n t) ↔
      ∀ ⦃S' : C⦄ (e : S' ⟶ S) (m : S' ⟶ 𝒩.N), D.Factors (lift (e ≫ n) m) := by
    intro S n t
    simp only [E, holds_pull, lift_fst, holds_forallOn, comp_lift, lift_snd, lift_fst]
  -- For each `n`, an induction on `m` with parameter in the context of `n`.
  have inner : ∀ {S : C} (n : S ⟶ 𝒩.N),
      (∀ ⦃S' : C⦄ (t : S' ⟶ S), D.Factors (lift (t ≫ n) (𝒩.zeroAt S'))) →
      (∀ ⦃S' : C⦄ (t : S' ⟶ S) (m : S' ⟶ 𝒩.N), D.Factors (lift (t ≫ n) (m ≫ 𝒩.succ))) →
      ∀ ⦃S' : C⦄ (t : S' ⟶ S) (m : S' ⟶ 𝒩.N), D.Factors (lift (t ≫ n) m) := by
    intro S n hz hsu S' t m
    have k := 𝒩.induction (pull (lift (snd _ _ ≫ n) (fst _ _)) D)
      (fun T γ => by rw [holds_pull, comp_lift, lift_fst, lift_snd_assoc]; exact hz γ)
      (fun T m' γ _ => by rw [holds_pull, comp_lift, lift_fst, lift_snd_assoc]; exact hsu γ m')
      m t
    rwa [holds_pull, comp_lift, lift_fst, lift_snd_assoc] at k
  have hall := 𝒩.induction E
    (fun T γ => (hE _ γ).mpr fun S' e m => by
      rw [← Category.assoc, toUnit_unique (e ≫ toUnit T) (toUnit S')]
      have k := inner (𝒩.zeroAt S')
        (fun S'' t => (hD _ _).mpr (by
          rw [← Category.assoc, toUnit_unique (t ≫ toUnit S') (toUnit S'')]
          exact 𝒩.decidable_refl _))
        (fun S'' t m' => (hD _ _).mpr (𝒩.decidable_of_ne fun V e' he' =>
          𝒩.degenerate_of_zero_eq_succ ρ (n := e' ≫ m') (by
            simpa only [← Category.assoc, toUnit_unique ((e' ≫ t) ≫ toUnit S') (toUnit V),
              toUnit_unique (e' ≫ toUnit S'') (toUnit V)] using he')))
        (𝟙 S') m
      simpa only [Category.id_comp] using k)
    (fun T n γ hn => (hE _ γ).mpr fun S' e m => by
      have hn' := (hE n γ).mp hn
      have k := inner (e ≫ n ≫ 𝒩.succ)
        (fun S'' t => (hD _ _).mpr (𝒩.decidable_of_ne fun V e' he' =>
          𝒩.degenerate_of_zero_eq_succ ρ (n := e' ≫ t ≫ e ≫ n) (by
            have z : e' ≫ 𝒩.zeroAt S'' = 𝒩.zeroAt V := by
              rw [← Category.assoc, toUnit_unique (e' ≫ toUnit S'') (toUnit V)]
            rw [← z, ← he']
            simp only [Category.assoc])))
        (fun S'' t m' => (hD _ _).mpr (by
          have e₁ : t ≫ e ≫ n ≫ 𝒩.succ = (t ≫ e ≫ n) ≫ 𝒩.succ := by
            simp only [Category.assoc]
          rw [e₁, 𝒩.eqName_succ]
          exact (hD _ _).mp (by simpa only [Category.assoc] using hn' (t ≫ e) m')))
        (𝟙 S') m
      simpa only [Category.id_comp, Category.assoc] using k)
    a (toUnit T)
  have k := (hE a (toUnit T)).mp hall (𝟙 T) b
  rw [Category.id_comp] at k
  exact (hD a b).mp k

/-- Equality of numerals is `Σ`-classified when `⊥ ∈ Σ`. -/
theorem admissible_eq {σ : Subobject Ω} (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (graph (𝟙 𝒩.N)) := by
  apply (admissible_iff_factor ..).mpr
  have h₁ := 𝒩.decidable_eq (ρ := ρ) (fst 𝒩.N 𝒩.N) (snd 𝒩.N 𝒩.N)
  rw [lift_fst_snd, Category.id_comp] at h₁
  have h₂ : σ.Factors (𝒩.eqName ρ) := by
    rw [← Subobject.factorThru_arrow _ _ h₁]
    exact holds_precomp (Two.sigma_factors_decidable hD hbot) _
  exact ⟨σ.factorThru _ h₂, Subobject.factorThru_arrow _ _ _⟩

end Peano

end NumeralObject

end EffectiveDomainTheory
