import EffectiveDomainTheory.PartialFunctions.Guarded.ValueDelays
import EffectiveDomainTheory.PartialFunctions.Guarded.AmbientMaps
import EffectiveDomainTheory.PartialFunctions.Guarded.ComputationBases

/-!
# Least solutions from guarded feedback (Theorem 36.12)

Let `A : Hist X × Hist D → Hist D` realize `F : X × D → D`, and let `λ : ▷Hist D → Hist D` be a
delay for which `L = λ next` realizes `id_D`. Everything has parameters in an object `Z`.

* `InverseDiagram.feedback`: **the equation `y(x) = A(x, L(y(x)))` has a unique solution**
  `y : Hist X → Hist D` (`InverseDiagram.feedback_equation`,
  `InverseDiagram.feedback_existsUnique`), by the guarded recurrence.
* `InverseDiagram.stageBound`: `z₀ = F_{x₀}(⊥)`, `z_{n+1} = F_{x_{n+1}}(z_n)`, and
  `InverseDiagram.iterates`: `F_a^m(⊥)`. **`y(x)_n ≤ z_n ≤ F_{x_n}^{n+1}(⊥)`**
  (`InverseDiagram.feedback_le_stageBound`, `InverseDiagram.stageBound_le_iterates`).
* **`s_D(y(x)) = ⋁_m F_{s_X(x)}^m(⊥)`** (`InverseDiagram.feedback_isChainSup`), and this is the
  least solution at `s_X(x)` (`InverseDiagram.feedback_fixed`, `InverseDiagram.feedback_least`).
* For `A = Hist F` and `λ = σ_D` the first bound is attained on every history
  (`InverseDiagram.feedback_eq_stageBound`) and both are attained on constant histories
  (`InverseDiagram.stageBound_constant`).
* `InverseDiagram.guarded_least`: the theorem for algebras of `JΣ`.
* `ComputationBasis.leastPoint`: the least element of a computation object, from its least
  generator, and so the delay `σ_D`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z Γ : C} {𝒩 : NumeralObject C} {X D : OmegaCat ρ}

/-- Induction for inequalities. -/
theorem NumeralObject.relates_induction (D : OmegaCat ρ) {a b : 𝒩.N ⊗ Γ ⟶ D.carrier}
    (h₀ : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), D.relates (lift (𝒩.zeroAt T) γ ≫ a) (lift (𝒩.zeroAt T) γ ≫ b))
    (h₁ : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ), D.relates (lift n γ ≫ a) (lift n γ ≫ b) →
      D.relates (lift (n ≫ 𝒩.succ) γ ≫ a) (lift (n ≫ 𝒩.succ) γ ≫ b))
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) : D.relates (lift n γ ≫ a) (lift n γ ≫ b) := by
  have h : ∀ {S : C} (n : S ⟶ 𝒩.N) (γ : S ⟶ Γ), (pull (lift a b) D.matrix).Factors (lift n γ) ↔
      D.relates (lift n γ ≫ a) (lift n γ ≫ b) := fun n γ => by rw [holds_pull, comp_lift]
  exact (h n γ).mp (𝒩.induction _ (fun S γ => (h _ γ).mpr (h₀ γ))
    (fun S n γ k => (h _ γ).mpr (h₁ n γ ((h n γ).mp k))) n γ)

namespace InverseDiagram

/-! ## The guarded equation -/

section Feedback

variable [HasFiniteCoproducts C]
variable (l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D)
variable (A : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 D)

/-- **The solution of `y(x) = A(x, L(y(x)))`**, for `L = λ next`. -/
def feedback : Causal Z 𝒩 X D := sharp ρ (historyDiagram Z 𝒩 X ◁ l ≫ A)

theorem feedback_step (y : Causal Z 𝒩 X D) :
    lift (𝟙 _) (y ≫ next ρ _) ≫ historyDiagram Z 𝒩 X ◁ l ≫ A =
      lift (𝟙 _) (y ≫ delayOf l) ≫ A := by
  rw [← Category.assoc, lift_whiskerLeft, Category.assoc]
  rfl

/-- **`y(x) = A(x, L(y(x)))`.** -/
theorem feedback_equation : lift (𝟙 _) (feedback l A ≫ delayOf l) ≫ A = feedback l A :=
  (feedback_step l A _).symm.trans (sharp_equation ρ _)

theorem feedback_unique {y : Causal Z 𝒩 X D} (h : lift (𝟙 _) (y ≫ delayOf l) ≫ A = y) :
    y = feedback l A := eq_sharp ((feedback_step l A y).trans h)

/-- **The equation has a unique solution.** -/
theorem feedback_existsUnique :
    ∃! y : Causal Z 𝒩 X D, lift (𝟙 _) (y ≫ delayOf l) ≫ A = y :=
  ⟨feedback l A, feedback_equation l A, fun _ h => feedback_unique l A h⟩

/-- The history of pairs `(x, L(y(x)))`. -/
def feedbackInput : Causal Z 𝒩 X (X.product D) :=
  lift (𝟙 _) (feedback l A ≫ delayOf l) ≫ (historyProductIso Z 𝒩 X D).inv

theorem feedback_eq : feedbackInput l A ≫ (historyProductIso Z 𝒩 X D).hom ≫ A = feedback l A := by
  rw [feedbackInput, Category.assoc, Iso.inv_hom_id_assoc, feedback_equation]

omit [HasFiniteCoproducts C] in
theorem onComplete_id (φ : T ⟶ Complete Z 𝒩 X) :
    φ ≫ onComplete (𝟙 (historyDiagram Z 𝒩 X)) = φ := by
  have k : onComplete (𝟙 (historyDiagram Z 𝒩 X)) = 𝟙 (Complete Z 𝒩 X) :=
    congrArg CommaMorphism.left ((familiesOver ρ Z 𝒩).map_id (historyDiagram Z 𝒩 X))
  rw [k]
  exact Category.comp_id φ

theorem term_feedbackInput (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (feedbackInput l A)) n = lift (term φ n)
      (term ((φ ≫ onComplete (feedback l A)) ≫ onComplete (delayOf l)) n) := by
  rw [feedbackInput, term_lift_pair, onComplete_id, onComplete_comp, Category.assoc]

/-- The terms of the solution, by the last output of `A` on the history of pairs. -/
theorem term_feedback (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (feedback l A)) n =
      term ((φ ≫ onComplete (feedbackInput l A)) ≫
        onComplete ((historyProductIso Z 𝒩 X D).hom ≫ A)) n := by
  rw [Category.assoc, ← onComplete_comp, feedback_eq]

end Feedback

/-! ## The bounds -/

section Bounds

variable (F : (X.product D).carrier ⊗ Z ⟶ D.carrier) (d₀ : Z ⟶ D.carrier)

/-- `F_a(d)` at the parameter `z`. -/
def applyAt {E : C} (F : (X.product D).carrier ⊗ Z ⟶ E) (a : T ⟶ X.carrier) (d : T ⟶ D.carrier)
    (z : T ⟶ Z) : T ⟶ E :=
  (lift (lift a d) z : T ⟶ (X.carrier ⊗ D.carrier) ⊗ Z) ≫ F

omit [MonoidalClosed C] in
theorem comp_applyAt {E : C} (F : (X.product D).carrier ⊗ Z ⟶ E) (e : S ⟶ T)
    (a : T ⟶ X.carrier) (d : T ⟶ D.carrier) (z : T ⟶ Z) :
    e ≫ applyAt F a d z = applyAt F (e ≫ a) (e ≫ d) (e ≫ z) := by
  rw [applyAt, applyAt, ← Category.assoc, comp_lift, comp_lift]

variable (𝒩) in
/-- **The iterates `F_a^m(⊥)`.** -/
def iterates : 𝒩.N ⊗ (X.carrier ⊗ Z) ⟶ D.carrier :=
  𝒩.recP (snd _ _ ≫ d₀)
    (applyAt F (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _))

theorem iterates_zero (a : T ⟶ X.carrier) (z : T ⟶ Z) :
    lift (𝒩.zeroAt T) (lift a z) ≫ iterates 𝒩 F d₀ = z ≫ d₀ := by
  rw [iterates, recP_zero, lift_snd_assoc]

theorem iterates_succ (n : T ⟶ 𝒩.N) (a : T ⟶ X.carrier) (z : T ⟶ Z) :
    lift (n ≫ 𝒩.succ) (lift a z) ≫ iterates 𝒩 F d₀ =
      applyAt F a (lift n (lift a z) ≫ iterates 𝒩 F d₀) z := by
  rw [iterates, recP_succ, comp_applyAt, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
    lift_fst_assoc, lift_snd_assoc, lift_snd]

variable (𝒩) in
/-- **`z₀ = F_{x₀}(⊥)` and `z_{n+1} = F_{x_{n+1}}(z_n)`**, for a complete history `x`. -/
def stageBound : 𝒩.N ⊗ Complete Z 𝒩 X ⟶ D.carrier :=
  𝒩.recP (applyAt F (term (𝟙 _) (𝒩.zeroAt _)) (familiesBase ρ _ ≫ d₀) (familiesBase ρ _))
    (applyAt F (term (fst _ _ ≫ snd _ _) ((fst _ _ ≫ fst _ _) ≫ 𝒩.succ)) (snd _ _)
      (fst _ _ ≫ snd _ _ ≫ familiesBase ρ _))

theorem stageBound_zero (φ : T ⟶ Complete Z 𝒩 X) :
    lift (𝒩.zeroAt T) φ ≫ stageBound 𝒩 F d₀ = applyAt F (term φ (𝒩.zeroAt T))
      ((φ ≫ familiesBase ρ _) ≫ d₀) (φ ≫ familiesBase ρ _) := by
  rw [stageBound, recP_zero, comp_applyAt, comp_term, Category.comp_id, comp_zeroAt, Category.assoc]

theorem stageBound_succ (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    lift (n ≫ 𝒩.succ) φ ≫ stageBound 𝒩 F d₀ = applyAt F (term φ (n ≫ 𝒩.succ))
      (lift n φ ≫ stageBound 𝒩 F d₀) (φ ≫ familiesBase ρ _) := by
  rw [stageBound, recP_succ, comp_applyAt, comp_term, lift_fst_assoc, lift_snd, lift_snd,
    lift_fst_assoc, lift_snd_assoc, ← Category.assoc _ _ 𝒩.succ, lift_fst_assoc, lift_fst]

variable {F d₀}
variable (hF : ∀ ⦃T : C⦄ {a a' : T ⟶ X.carrier} {d d' : T ⟶ D.carrier} (z : T ⟶ Z),
  X.relates a a' → D.relates d d' → D.relates (applyAt F a d z) (applyAt F a' d' z))

include hF in
/-- The iterates are monotone in `a`. -/
theorem iterates_mono (n : T ⟶ 𝒩.N) {a a' : T ⟶ X.carrier} (h : X.relates a a') (z : T ⟶ Z) :
    D.relates (lift n (lift a z) ≫ iterates 𝒩 F d₀) (lift n (lift a' z) ≫ iterates 𝒩 F d₀) := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T) (a : T ⟶ X.carrier),
      lift n e ≫ lift (fst _ _) (lift (snd 𝒩.N T ≫ a) (snd _ _ ≫ z)) ≫ iterates 𝒩 F d₀ =
        lift n (lift (e ≫ a) (e ≫ z)) ≫ iterates 𝒩 F d₀ := fun n e a => by
    rw [← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc]
  have k := relates_induction D
    (a := lift (fst _ _) (lift (snd 𝒩.N T ≫ a) (snd _ _ ≫ z)) ≫ iterates 𝒩 F d₀)
    (b := lift (fst _ _) (lift (snd 𝒩.N T ≫ a') (snd _ _ ≫ z)) ≫ iterates 𝒩 F d₀)
    (fun S e => by rw [hv, hv, iterates_zero, iterates_zero]; exact D.refl _)
    (fun S n e k => by
      rw [hv, hv] at k ⊢
      rw [iterates_succ, iterates_succ]
      exact hF _ (X.reindex e h) k) n (𝟙 T)
  rwa [hv, hv, Category.id_comp, Category.id_comp, Category.id_comp] at k

include hF in
/-- **The iterates increase**, from a least element. -/
theorem iterates_increasing (hd : ∀ ⦃T : C⦄ (z : T ⟶ Z) (d : T ⟶ D.carrier), D.relates (z ≫ d₀) d) :
    𝒩.IsIncreasing D (iterates 𝒩 F d₀) := by
  intro T n p
  have hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (p : T ⟶ X.carrier ⊗ Z),
      lift n p ≫ 𝒩.succ ▷ (X.carrier ⊗ Z) ≫ iterates 𝒩 F d₀ =
        lift (n ≫ 𝒩.succ) p ≫ iterates 𝒩 F d₀ := fun T n p => by
    rw [← Category.assoc, lift_whiskerRight]
  have he : ∀ ⦃T : C⦄ (p : T ⟶ X.carrier ⊗ Z), p = lift (p ≫ fst _ _) (p ≫ snd _ _) :=
    fun T p => by rw [← comp_lift, lift_fst_snd, Category.comp_id]
  rw [← hs]
  refine NumeralObject.relates_induction D (fun T p => ?_) (fun T n p h => ?_) n p
  · rw [he p, iterates_zero]
    exact hd _ _
  · rw [hs] at h ⊢
    rw [he p] at h ⊢
    rw [iterates_succ, iterates_succ]
    exact hF _ (X.refl _) h

include hF in
/-- **Every pre-fixed point bounds every iterate.** -/
theorem iterates_le (hd : ∀ ⦃T : C⦄ (z : T ⟶ Z) (d : T ⟶ D.carrier), D.relates (z ≫ d₀) d)
    (n : T ⟶ 𝒩.N) {a : T ⟶ X.carrier} {z : T ⟶ Z} {d : T ⟶ D.carrier}
    (h : D.relates (applyAt F a d z) d) :
    D.relates (lift n (lift a z) ≫ iterates 𝒩 F d₀) d := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T),
      lift n e ≫ lift (fst _ _) (lift (snd 𝒩.N T ≫ a) (snd _ _ ≫ z)) ≫ iterates 𝒩 F d₀ =
        lift n (lift (e ≫ a) (e ≫ z)) ≫ iterates 𝒩 F d₀ := fun n e => by
    rw [← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc]
  have k := relates_induction D
    (a := lift (fst _ _) (lift (snd 𝒩.N T ≫ a) (snd _ _ ≫ z)) ≫ iterates 𝒩 F d₀)
    (b := snd 𝒩.N T ≫ d)
    (fun S e => by rw [hv, iterates_zero, lift_snd_assoc]; exact hd _ _)
    (fun S n e k => by
      rw [hv, lift_snd_assoc] at k ⊢
      rw [iterates_succ]
      refine D.trans (hF _ (X.refl _) k) ?_
      have k' := D.reindex e h
      rwa [comp_applyAt] at k') n (𝟙 T)
  rwa [hv, lift_snd_assoc, Category.id_comp, Category.id_comp, Category.id_comp] at k

include hF in
/-- **`z_n ≤ F_{x_n}^{n+1}(⊥)`.** -/
theorem stageBound_le_iterates (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    D.relates (lift n φ ≫ stageBound 𝒩 F d₀)
      (lift (n ≫ 𝒩.succ) (lift (term φ n) (φ ≫ familiesBase ρ _)) ≫ iterates 𝒩 F d₀) := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (φ : S ⟶ Complete Z 𝒩 X),
      lift n φ ≫ lift (fst _ _ ≫ 𝒩.succ) (lift (terms (𝟙 _)) (snd _ _ ≫ familiesBase ρ _)) ≫
        iterates 𝒩 F d₀ = lift (n ≫ 𝒩.succ) (lift (term φ n) (φ ≫ familiesBase ρ _)) ≫
          iterates 𝒩 F d₀ := fun n φ => by
    rw [← Category.assoc, comp_lift, comp_lift, lift_fst_assoc, terms_app, Category.comp_id,
      lift_snd_assoc]
  have k := relates_induction D (a := stageBound 𝒩 F d₀)
    (b := lift (fst _ _ ≫ 𝒩.succ) (lift (terms (𝟙 _)) (snd _ _ ≫ familiesBase ρ _)) ≫
      iterates 𝒩 F d₀)
    (fun S φ => by
      rw [hv, stageBound_zero, iterates_succ, iterates_zero]
      exact D.refl _)
    (fun S n φ k => by
      rw [hv] at k ⊢
      rw [stageBound_succ, iterates_succ]
      exact hF _ (X.refl _) (D.trans k (iterates_mono hF _ (term_mono φ (𝒩.le_succ
        (𝒩.le_refl n))) _))) n φ
  rwa [hv] at k

end Bounds

/-! ## The theorem -/

section Least

variable [HasFiniteCoproducts C]
variable {l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D}
variable {A : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 D}
variable {F : (X.product D).carrier ⊗ Z ⟶ D.carrier}
variable {sX : Complete Z 𝒩 X ⟶ X.carrier} {sD : Complete Z 𝒩 D ⟶ D.carrier}
variable (hX : IsHistorySup sX) (hD : IsHistorySup sD) (sepX : X.IsSeparated) (sepD : D.IsSeparated)
variable (hl : IsValueDelay l sD) (hA : RealizesPair sX sD sD A F)
include hX hD sepX sepD hA

omit [HasFiniteCoproducts C] in
/-- The realized map is monotone. -/
theorem applyAt_mono {a a' : T ⟶ X.carrier} {d d' : T ⟶ D.carrier} (z : T ⟶ Z)
    (ha : X.relates a a') (hd : D.relates d d') :
    D.relates (applyAt F a d z) (applyAt F a' d' z) :=
  Realizes.monotone (isHistorySup_productSup hX hD) hD (OmegaCat.product_separated sepX sepD) hA
    ((OmegaCat.product_relates _ _).mpr
      ⟨by rwa [lift_fst, lift_fst], by rwa [lift_snd, lift_snd]⟩) z

/-- The prefix bound for `A`: `y(x)_n ≤ F(x_n, L(y(x))_n)`. -/
theorem term_feedback_le (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    D.relates (term (φ ≫ onComplete (feedback l A)) n)
      (applyAt F (term φ n) (term ((φ ≫ onComplete (feedback l A)) ≫ onComplete (delayOf l)) n)
        (φ ≫ familiesBase ρ _)) := by
  have k := Realizes.term_le (isHistorySup_productSup hX hD) hD
    (OmegaCat.product_separated sepX sepD) hA (φ ≫ onComplete (feedbackInput l A)) n
  have e₁ := term_feedback l A φ n
  have e₂ := term_feedbackInput l A φ n
  have e₃ := onComplete_base (feedbackInput l A) φ
  refine (iff_of_eq (congrArg₂ D.relates e₁ ?_)).mpr k
  exact (congrArg₂ (fun u v => (lift u v : T ⟶ (X.product D).carrier ⊗ Z) ≫ F) e₂ e₃).symm

/-- **`y(x)₀ ≤ F(x₀, ⊥)`.** -/
theorem term_feedback_zero_le (φ : T ⟶ Complete Z 𝒩 X) :
    D.relates (term (φ ≫ onComplete (feedback l A)) (𝒩.zeroAt T))
      (applyAt F (term φ (𝒩.zeroAt T)) ((φ ≫ familiesBase ρ _) ≫ delayPoint l)
        (φ ≫ familiesBase ρ _)) := by
  have k := term_feedback_le (l := l) hX hD sepX sepD hA φ (𝒩.zeroAt T)
  have e₁ := term_delay_zero l (φ ≫ onComplete (feedback l A))
  have e₂ := onComplete_base (feedback l A) φ
  have e := e₁.trans (congrArg (· ≫ delayPoint l) e₂)
  exact D.trans k (applyAt_mono hX hD sepX sepD hA _ (X.refl _) (by rw [e]; exact D.refl _))

include hl

/-- **`y(x)_{n+1} ≤ F(x_{n+1}, y(x)_n)`.** -/
theorem term_feedback_succ_le (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    D.relates (term (φ ≫ onComplete (feedback l A)) (n ≫ 𝒩.succ))
      (applyAt F (term φ (n ≫ 𝒩.succ)) (term (φ ≫ onComplete (feedback l A)) n)
        (φ ≫ familiesBase ρ _)) :=
  D.trans (term_feedback_le (l := l) hX hD sepX sepD hA φ _)
    (applyAt_mono hX hD sepX sepD hA _ (X.refl _) (hl.output_succ_le hD sepD _ n))

/-- **`y(x)_n ≤ z_n`.** -/
theorem feedback_le_stageBound (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    D.relates (term (φ ≫ onComplete (feedback l A)) n)
      (lift n φ ≫ stageBound 𝒩 F (delayPoint l)) := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (φ : S ⟶ Complete Z 𝒩 X),
      lift n φ ≫ terms (onComplete (feedback l A)) = term (φ ≫ onComplete (feedback l A)) n :=
    fun n φ => terms_app _ _ _
  have k := relates_induction D (a := terms (onComplete (feedback l A)))
    (b := stageBound 𝒩 F (delayPoint l))
    (fun S φ => by
      rw [hv, stageBound_zero]
      exact term_feedback_zero_le hX hD sepX sepD hA φ)
    (fun S n φ k => by
      rw [hv] at k ⊢
      rw [stageBound_succ]
      exact D.trans (term_feedback_succ_le hX hD sepX sepD hl hA φ n)
        (applyAt_mono hX hD sepX sepD hA _ (X.refl _) k)) n φ
  rwa [hv] at k

omit hX hD sepX sepD in
/-- **`s_D(y(x))` is a solution at `s_X(x)`**: `d = F(s_X(x), d)`. -/
theorem feedback_fixed (φ : T ⟶ Complete Z 𝒩 X) :
    applyAt F (φ ≫ sX) (φ ≫ onComplete (feedback l A) ≫ sD) (φ ≫ familiesBase ρ _) =
      φ ≫ onComplete (feedback l A) ≫ sD := by
  have h₁ := realizes_iff_at.mp hA (φ ≫ onComplete (feedbackInput l A))
  have h₂ : (φ ≫ onComplete (feedback l A)) ≫ onComplete (delayOf l) ≫ sD =
      (φ ≫ onComplete (feedback l A)) ≫ sD :=
    (realizes_iff_at.mp hl (φ ≫ onComplete (feedback l A))).trans (lift_fst _ _)
  have h₃ := comp_productSup_lift (s := sX) (t := sD) (𝟙 _) (feedback l A ≫ delayOf l) φ
  have h₄ : φ ≫ onComplete (𝟙 (historyDiagram Z 𝒩 X)) ≫ sX = φ ≫ sX :=
    (Category.assoc ..).symm.trans (congrArg (· ≫ sX) (onComplete_id φ))
  have h₅ : φ ≫ onComplete (feedback l A ≫ delayOf l) ≫ sD =
      φ ≫ onComplete (feedback l A) ≫ sD := by
    rw [onComplete_comp, Category.assoc, ← Category.assoc φ, h₂, Category.assoc]
  have h₆ : (φ ≫ onComplete (feedbackInput l A)) ≫
      onComplete ((historyProductIso Z 𝒩 X D).hom ≫ A) ≫ sD =
        φ ≫ onComplete (feedback l A) ≫ sD := by
    rw [Category.assoc, ← Category.assoc (onComplete (feedbackInput l A)), ← onComplete_comp,
      feedback_eq]
  have h₇ : (φ ≫ onComplete (feedbackInput l A)) ≫ productSup sX sD =
      lift (φ ≫ sX) (φ ≫ onComplete (feedback l A) ≫ sD) :=
    (Category.assoc ..).trans (h₃.trans (congrArg₂ lift h₄ h₅))
  refine Eq.trans ?_ (h₁.symm.trans h₆)
  exact congrArg₂ (fun u v => (lift u v : T ⟶ (X.product D).carrier ⊗ Z) ≫ F) h₇.symm
    (onComplete_base (feedbackInput l A) φ).symm

/-- **`s_D(y(x)) = ⋁_m F_{s_X(x)}^m(⊥)`.** -/
theorem feedback_isChainSup (φ : T ⟶ Complete Z 𝒩 X) :
    𝒩.IsChainSup D (𝒩.N ◁ lift (φ ≫ sX) (φ ≫ familiesBase ρ _) ≫ iterates 𝒩 F (delayPoint l))
      (φ ≫ onComplete (feedback l A) ≫ sD) := by
  have hF : ∀ ⦃T : C⦄ {a a' : T ⟶ X.carrier} {d d' : T ⟶ D.carrier} (z : T ⟶ Z),
      X.relates a a' → D.relates d d' → D.relates (applyAt F a d z) (applyAt F a' d' z) :=
    fun _ _ _ _ _ z ha hd => applyAt_mono hX hD sepX sepD hA z ha hd
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (e : S ⟶ T), lift n e ≫ 𝒩.N ◁ lift (φ ≫ sX)
      (φ ≫ familiesBase ρ _) ≫ iterates 𝒩 F (delayPoint l) = lift n (lift ((e ≫ φ) ≫ sX)
        ((e ≫ φ) ≫ familiesBase ρ _)) ≫ iterates 𝒩 F (delayPoint l) := fun n e => by
    rw [← Category.assoc, lift_whiskerLeft, comp_lift, Category.assoc, Category.assoc]
  have hf : ∀ {S : C} (φ : S ⟶ Complete Z 𝒩 X), D.relates
      (applyAt F (φ ≫ sX) (φ ≫ onComplete (feedback l A) ≫ sD) (φ ≫ familiesBase ρ _))
        (φ ≫ onComplete (feedback l A) ≫ sD) := fun φ => by
    rw [feedback_fixed hl hA φ]
    exact D.refl _
  intro S e z
  constructor
  · intro h V d n
    rw [hv]
    refine D.trans (iterates_le hF (fun _ z d => hl.delayPoint_le hD sepD z d) n (hf _)) ?_
    have k := D.reindex d h
    simpa only [Category.assoc] using k
  · intro h
    have k := hD.sup_le ((e ≫ φ) ≫ onComplete (feedback l A)) z fun V d n => ?_
    · simpa only [Category.assoc] using k
    · rw [← Category.assoc d (e ≫ φ)]
      refine D.trans (feedback_le_stageBound hX hD sepX sepD hl hA _ n) ?_
      refine D.trans (stageBound_le_iterates hF _ n) ?_
      refine D.trans (iterates_mono hF _ (hX.term_le _ n) _) ?_
      have k := h d (n ≫ 𝒩.succ)
      rw [hv] at k
      simpa only [Category.assoc] using k

/-- **It is the least solution at `s_X(x)`**: it lies below every pre-fixed point. -/
theorem feedback_least (φ : T ⟶ Complete Z 𝒩 X) {d : T ⟶ D.carrier}
    (h : D.relates (applyAt F (φ ≫ sX) d (φ ≫ familiesBase ρ _)) d) :
    D.relates (φ ≫ onComplete (feedback l A) ≫ sD) d := by
  have hF : ∀ ⦃T : C⦄ {a a' : T ⟶ X.carrier} {d d' : T ⟶ D.carrier} (z : T ⟶ Z),
      X.relates a a' → D.relates d d' → D.relates (applyAt F a d z) (applyAt F a' d' z) :=
    fun _ _ _ _ _ z ha hd => applyAt_mono hX hD sepX sepD hA z ha hd
  have k := (feedback_isChainSup hX hD sepX sepD hl hA φ (𝟙 T) d).mpr fun S e n => ?_
  · rwa [Category.id_comp] at k
  · rw [← Category.assoc, lift_whiskerLeft, comp_lift, Category.comp_id]
    refine iterates_le hF (fun _ z d => hl.delayPoint_le hD sepD z d) n ?_
    have k := D.reindex e h
    rwa [comp_applyAt] at k

end Least

/-! ## The bounds are attained by `Hist F` and `σ_D` -/

section Attained

variable [HasFiniteCoproducts C] {b : 𝟙_ C ⟶ D.carrier}
variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)
variable (F : (X.product D).carrier ⊗ Z ⟶ D.carrier) (hF : IsMonotoneOver F)

variable (𝒩) in
/-- `Hist F`, on pairs of histories. -/
def historyPairMap : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 D :=
  (historyProductIso Z 𝒩 X D).inv ≫ historyMap F hF

omit [HasFiniteCoproducts C] in
/-- `Hist F` realizes `F` as soon as `F` preserves suprema of increasing sequences. -/
theorem historyPairMap_realizes {sX : Complete Z 𝒩 X ⟶ X.carrier}
    {sD : Complete Z 𝒩 D ⟶ D.carrier}
    (h : Realizes (productSup sX sD) sD (historyMap F hF) F) :
    RealizesPair sX sD sD (historyPairMap 𝒩 F hF) F := by
  rwa [RealizesPair, historyPairMap, Iso.hom_inv_id_assoc]

theorem term_feedback_history (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (feedback (prepend Z 𝒩 hb) (historyPairMap 𝒩 F hF))) n =
      applyAt F (term φ n) (term ((φ ≫ onComplete (feedback (prepend Z 𝒩 hb)
        (historyPairMap 𝒩 F hF))) ≫ onComplete (delayOf (prepend Z 𝒩 hb))) n)
          (φ ≫ familiesBase ρ _) := by
  let l := prepend Z 𝒩 hb
  let A := historyPairMap 𝒩 F hF
  have k := term_feedback l A φ n
  have e : (historyProductIso Z 𝒩 X D).hom ≫ A = historyMap F hF :=
    Iso.hom_inv_id_assoc _ _
  rw [e] at k
  refine k.trans ((term_historyMap F hF (φ ≫ onComplete (feedbackInput l A)) n).trans ?_)
  exact congrArg₂ (fun u v => (lift u v : T ⟶ (X.product D).carrier ⊗ Z) ≫ F)
    (term_feedbackInput l A φ n) (onComplete_base (feedbackInput l A) φ)

/-- **For `A = Hist F` and `λ = σ_D` the first bound is attained**: `y(x)_n = z_n` on every
history. -/
theorem feedback_eq_stageBound (φ : T ⟶ Complete Z 𝒩 X) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (feedback (prepend Z 𝒩 hb) (historyPairMap 𝒩 F hF))) n =
      lift n φ ≫ stageBound 𝒩 F (toUnit Z ≫ b) := by
  let y := feedback (prepend Z 𝒩 hb) (historyPairMap 𝒩 F hF)
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (φ : S ⟶ Complete Z 𝒩 X),
      lift n φ ≫ terms (onComplete y) = term (φ ≫ onComplete y) n := fun n φ => terms_app _ _ _
  refine (hv n φ).symm.trans (𝒩.induction_eq (f := terms (onComplete y))
    (g := stageBound 𝒩 F (toUnit Z ≫ b)) (fun S φ => ?_) (fun S n φ k => ?_) n φ)
  · rw [hv, stageBound_zero]
    refine (term_feedback_history hb F hF φ _).trans ?_
    have e := term_prepend_zero hb (φ ≫ onComplete y)
    refine congrArg (fun d => applyAt F _ d _) (e.trans ?_)
    rw [← Category.assoc, toUnit_unique (_ ≫ toUnit Z)]
  · rw [hv] at k ⊢
    rw [stageBound_succ, ← k]
    refine (term_feedback_history hb F hF φ _).trans ?_
    exact congrArg (fun d => applyAt F _ d _) (term_prepend_succ hb (φ ≫ onComplete y) n)

omit [HasFiniteCoproducts C] in
/-- **On constant histories both bounds are attained**: `z_n = F_a^{n+1}(⊥)`. -/
theorem stageBound_constant (d₀ : Z ⟶ D.carrier) (a : T ⟶ X.carrier) (z : T ⟶ Z) (n : T ⟶ 𝒩.N) :
    lift n (lift a z ≫ constantHistory Z 𝒩 X) ≫ stageBound 𝒩 F d₀ =
      lift (n ≫ 𝒩.succ) (lift a z) ≫ iterates 𝒩 F d₀ := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (w : S ⟶ X.carrier ⊗ Z),
      lift n w ≫ lift (fst _ _ ≫ 𝒩.succ) (snd _ _) ≫ iterates 𝒩 F d₀ =
        lift (n ≫ 𝒩.succ) w ≫ iterates 𝒩 F d₀ := fun n w => by
    rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]
  have hw : ∀ {S : C} (n : S ⟶ 𝒩.N) (w : S ⟶ X.carrier ⊗ Z),
      lift n w ≫ 𝒩.N ◁ constantHistory Z 𝒩 X ≫ stageBound 𝒩 F d₀ =
        lift n (w ≫ constantHistory Z 𝒩 X) ≫ stageBound 𝒩 F d₀ := fun n w => by
    rw [← Category.assoc, lift_whiskerLeft]
  have hc : ∀ {S : C} (w : S ⟶ X.carrier ⊗ Z), w = lift (w ≫ fst _ _) (w ≫ snd _ _) := fun w => by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  refine (hw n _).symm.trans ((𝒩.induction_eq (fun S w => ?_) (fun S n w k => ?_) n
    (lift a z)).trans (hv n _))
  · rw [hw, hv, stageBound_zero, hc w, constantHistory_term, constantHistory_base, iterates_succ,
      iterates_zero]
  · rw [hw, hv] at k ⊢
    rw [stageBound_succ, k, hc w, constantHistory_term, constantHistory_base, iterates_succ,
      iterates_succ, iterates_succ]

end Attained

/-! ## Theorem 36.12 for algebras -/

section Algebras

variable [HasFiniteCoproducts C] (hN : Overt ρ σ 𝒩.N) {X D : (Admitted.submonad ρ σ).Algebra}

/-- **Theorem 36.12 (Least solutions from guarded feedback)**, for arbitrary algebras `X` and `D`
of `JΣ` and with parameters in `Z`. Let `A : Hist X × Hist D → Hist D` realize `F : X × D → D`, and
let `L = λ next` realize `id_D`, with `⊥ = λ₀(*)`.

* The equation `y(x) = A(x, L(y(x)))` has a unique solution.
* `y(x)_n ≤ z_n ≤ F_{x_n}^{n+1}(⊥)`, where `z₀ = F_{x₀}(⊥)` and `z_{n+1} = F_{x_{n+1}}(z_n)`.
* `s_D(y(x)) = ⋁_m F_{s_X(x)}^m(⊥)`.
* This supremum is the least solution at `s_X(x)`. -/
theorem guarded_least {l : later ρ (historyDiagram Z 𝒩 D.A) ⟶ historyDiagram Z 𝒩 D.A}
    {A : historyDiagram Z 𝒩 X.A ⊗ historyDiagram Z 𝒩 D.A ⟶ historyDiagram Z 𝒩 D.A}
    {F : (X.A.product D.A).carrier ⊗ Z ⟶ D.A.carrier}
    (hl : IsValueDelay l (historySup Z hN D))
    (hA : RealizesPair (historySup Z hN X) (historySup Z hN D) (historySup Z hN D) A F) :
    (∃! y : Causal Z 𝒩 X.A D.A, lift (𝟙 _) (y ≫ delayOf l) ≫ A = y) ∧
    ∀ y : Causal Z 𝒩 X.A D.A, lift (𝟙 _) (y ≫ delayOf l) ≫ A = y →
      ∀ ⦃T : C⦄ (x : T ⟶ Complete Z 𝒩 X.A),
        (∀ n : T ⟶ 𝒩.N,
          D.A.relates (term (x ≫ onComplete y) n) (lift n x ≫ stageBound 𝒩 F (delayPoint l)) ∧
          D.A.relates (lift n x ≫ stageBound 𝒩 F (delayPoint l))
            (lift (n ≫ 𝒩.succ) (lift (term x n) (x ≫ familiesBase ρ _)) ≫
              iterates 𝒩 F (delayPoint l))) ∧
        𝒩.IsChainSup D.A (𝒩.N ◁ lift (x ≫ historySup Z hN X) (x ≫ familiesBase ρ _) ≫
          iterates 𝒩 F (delayPoint l)) (x ≫ onComplete y ≫ historySup Z hN D) ∧
        applyAt F (x ≫ historySup Z hN X) (x ≫ onComplete y ≫ historySup Z hN D)
          (x ≫ familiesBase ρ _) = x ≫ onComplete y ≫ historySup Z hN D ∧
        ∀ d : T ⟶ D.A.carrier,
          D.A.relates (applyAt F (x ≫ historySup Z hN X) d (x ≫ familiesBase ρ _)) d →
            D.A.relates (x ≫ onComplete y ≫ historySup Z hN D) d := by
  have hX := historySup_isSup (X := Z) hN X
  have hD := historySup_isSup (X := Z) hN D
  have sepX := (Admitted.submonad ρ σ).algebra_separated X
  have sepD := (Admitted.submonad ρ σ).algebra_separated D
  refine ⟨feedback_existsUnique l A, fun y hy T x => ?_⟩
  obtain rfl := feedback_unique l A hy
  exact ⟨fun n => ⟨feedback_le_stageBound hX hD sepX sepD hl hA x n,
    stageBound_le_iterates (fun _ _ _ _ _ z ha hd => applyAt_mono hX hD sepX sepD hA z ha hd) x n⟩,
    feedback_isChainSup hX hD sepX sepD hl hA x, feedback_fixed hl hA x,
    fun d h => feedback_least hX hD sepX sepD hl hA x h⟩

end Algebras

end InverseDiagram

/-! ## Computation objects -/

section Computation

variable {W Y : OmegaCat ρ} (β : ComputationBasis σ 𝒩 W)

/-- The least element of a computation object, given by its least generator. -/
def ComputationBasis.leastPoint : 𝟙_ C ⟶ W.carrier := β.least ≫ β.basic.arrow

/-- **The least generator gives a least element**, and with it the delay `σ_D`. -/
theorem ComputationBasis.leastPoint_le ⦃T : C⦄ (x : T ⟶ W.carrier) :
    W.relates (toUnit T ≫ β.leastPoint) x := by
  rw [leastPoint, ← Category.assoc, basic_relates]
  exact mem_bot β.least_le _

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩)
variable {X D : (Admitted.submonad ρ σ).Algebra} (hD : 𝒩.IsDomain D.A)
include hM hD

open InverseDiagram in
/-- **`Hist F` realizes every ambient map `F : X × D → D`** into a domain `D`, by the model
principles. -/
theorem ModelPrinciples.historyPairMap_realizes (F : (X.A.product D.A).carrier ⊗ Z ⟶ D.A.carrier) :
    RealizesPair (historySup Z hM.overt X) (historySup Z hM.overt D) (historySup Z hM.overt D)
      (historyPairMap 𝒩 F (hM.isMonotoneOver
        (Z := (Admitted.submonad ρ σ).productAlgebra X D) hD F)) F := by
  apply InverseDiagram.historyPairMap_realizes
  have k := hM.historyMap_realizes (Z := (Admitted.submonad ρ σ).productAlgebra X D) hD F
  rwa [historySup_product] at k

end Computation

end EffectiveDomainTheory
