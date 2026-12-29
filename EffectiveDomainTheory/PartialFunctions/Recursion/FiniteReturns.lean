import EffectiveDomainTheory.Foundations.FiniteSums
import EffectiveDomainTheory.DomainTheory.ChainSuprema
import EffectiveDomainTheory.Semidecidability.StrongLifting

/-!
# Exact finite returns (Definition 34.9 and Lemma 34.10)

Let `f : X → L_Σ(Y + X)` be an arbitrary arrow of the ambient topos. Its partial map has two
branches: `f` *returns* `y` at `x` when `f x = η(inl y)` (`FiniteReturns.Returns`), and
*continues* with `x'` at `x` when `f x = η(inr x')` (`FiniteReturns.Continues`).

* **Branches.** `P_Y` and `P_X` are the subobjects `FiniteReturns.exitDomain` and
  `FiniteReturns.stepDomain` of `X`, with the return `v : P_Y → Y` (`exitValue`) and the next
  state `ν : P_X → X` (`nextState`). A coproduct injection is decidable
  (`FiniteSums.IsDisjointUnion.isDecidable_left`), hence Σ-classified, so both branches are
  Σ-classified (`exitDomain_admissible`, `stepDomain_admissible`), and the domain of `f` is
  their disjoint union (`extent_isDisjointUnion`).
* **The exact return object (Definition 34.9).** Recursion on the subobjects of `X × Y`, that is
  iteration in the power object `P(X × Y)`, gives `R ⊆ N × (X × Y)` (`FiniteReturns.returns`) with
  `R₀(x, y) ⇔ f x = η(inl y)` and `R_{n+1}(x, y) ⇔ ∃x'. f x = η(inr x') ∧ R_n(x', y)`
  (`returnsIn_zero`, `returnsIn_succ`); these clauses determine it (`returns_unique`). The total
  object `ℛ` of the family (`returnObject`) has the length, the source `ρ` and the output `v`
  (`length`, `source`, `output`). Its fibre over `0` is `P_Y` (`exitPoint_isPullback`) and its
  fibre over `n + 1` is the pullback `P_X ×_{ν, X} R_n` (`stepPoint_isPullback`).
* **Classified finite return (Lemma 34.10).** Every `ρ_n` is a monomorphism, uniformly in `n`
  (`mono_lengthSource`), and is Σ-classified (`returnDomain_admissible`). Different return
  lengths have disjoint domains (`returnsIn_length_unique`). So the dependent sum
  `D_f = Σ_n R_n(f)` has a monomorphism to `X` (`mono_source`), which is Σ-classified by the
  truth value `∃n : N. ρ_n(x)` (`source_admissible`, `mk_source_eq`), by overtness of `N`.
* **Substitution.** A commuting equation `f u = L_Σ(id_Y + u) k` transports the exact returns:
  `R_n(k)(z, y) ⇔ R_n(f)(u z, y)` (`returnsIn_uniform`). For a family `f : Γ × X → L_Σ(Y + X)`,
  whose parameter is carried along the transitions (`parametrized`), this is the compatibility
  with parameter substitution (`returnsIn_parametrized_substitute`).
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
variable {S T U V W X Y Z Γ Δ : C}

/-! ## Preliminaries -/

namespace NumeralObject

variable (𝒩 : NumeralObject C)

variable (ρ) in
include ρ in
/-- **Induction with a quantified parameter**: the hypothesis `∀γ. P(n, γ) ⇒ Q(n, γ)` at `n` is
available at all parameters, in every later context. -/
theorem induction_forall (P Q : Subobject (𝒩.N ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), P.Factors (lift (𝒩.zeroAt T) γ) →
      Q.Factors (lift (𝒩.zeroAt T) γ))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), P.Factors (lift (e ≫ n) γ) →
        Q.Factors (lift (e ≫ n) γ)) →
      ∀ γ : T ⟶ Γ, P.Factors (lift (n ≫ 𝒩.succ) γ) → Q.Factors (lift (n ≫ 𝒩.succ) γ))
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) (h : P.Factors (lift n γ)) : Q.Factors (lift n γ) := by
  let A : Subobject 𝒩.N :=
    forallOn ρ Γ (pull (lift (snd Γ 𝒩.N) (fst Γ 𝒩.N)) (implies ρ P Q))
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N), A.Factors n ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), P.Factors (lift (e ≫ n) γ) →
        Q.Factors (lift (e ≫ n) γ) := by
    intro T n
    refine (holds_forallOn ρ _ n).trans ⟨fun k S e γ hP => ?_, fun k S e γ => ?_⟩
    · have k' := k e γ
      rw [holds_pull, comp_lift, lift_fst, lift_snd, holds_implies] at k'
      have k'' := k' (𝟙 S) (by rwa [Category.id_comp])
      rwa [Category.id_comp] at k''
    · rw [holds_pull, comp_lift, lift_fst, lift_snd, holds_implies]
      intro S' e' h'
      rw [comp_lift, ← Category.assoc] at h' ⊢
      exact k (e' ≫ e) _ h'
  have key := 𝒩.induction (Γ := 𝟙_ C) (pull (fst 𝒩.N (𝟙_ C)) A)
    (fun T _ => by
      rw [holds_pull, lift_fst]
      refine (hA _).mpr fun S e γ h' => ?_
      rw [comp_zeroAt] at h' ⊢
      exact h0 γ h')
    (fun T n _ ih => by
      rw [holds_pull, lift_fst] at ih ⊢
      refine (hA _).mpr fun S e γ h' => ?_
      rw [← Category.assoc] at h' ⊢
      refine hs (e ≫ n) (fun S' e' γ' h'' => ?_) γ h'
      rw [← Category.assoc] at h'' ⊢
      exact (hA n).mp ih (e' ≫ e) γ' h'') n (toUnit T)
  rw [holds_pull, lift_fst] at key
  have k := (hA n).mp key (𝟙 T) γ (by rwa [Category.id_comp])
  rwa [Category.id_comp] at k

variable (ρ) in
include ρ in
/-- Induction for a predicate `∀γ. Q(n, γ)`. -/
theorem induction_all (Q : Subobject (𝒩.N ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), Q.Factors (lift (𝒩.zeroAt T) γ))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), Q.Factors (lift (e ≫ n) γ)) →
      ∀ γ : T ⟶ Γ, Q.Factors (lift (n ≫ 𝒩.succ) γ))
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) : Q.Factors (lift n γ) :=
  𝒩.induction_forall ρ ⊤ Q (fun _ γ _ => h0 γ)
    (fun _ n ih γ _ => hs n (fun _ e γ => ih e γ (holds_top _)) γ) n γ (holds_top _)

end NumeralObject

/-- Substitution in an admissible predicate, as a statement about its truth value. -/
theorem admissible_pull_iff (P : Subobject Γ) (g : T ⟶ Γ) :
    Admissible ρ σ (pull g P) ↔ σ.Factors (g ≫ Truth.name ρ P) := by
  have e : ρ.homEquiv (g ≫ Truth.name ρ P) = pull g P := eq_of_holds fun S x => by
    rw [← Truth.holds_comp, ← Category.assoc, Truth.holds_name, holds_pull]
  rw [← SemidecidableUpper.admissible_homEquiv_iff (ρ := ρ), e]

namespace FiniteSums.IsDisjointUnion

/-- Each part of a disjoint union is decidable. -/
theorem isDecidable_left {i : X ⟶ U} {j : Y ⟶ U} (h : IsDisjointUnion ρ i j) [Mono i] :
    Truth.IsDecidable ρ (Subobject.mk i) :=
  (Truth.isDecidable_iff _).mpr fun _ x r h₁ h₀ => h.cases x (R := Truth.value ρ) (w := r)
    (fun _ e a ha => h₁ e ((Subobject.mk_factors_iff _ _).mpr ⟨a, ha.symm⟩))
    (fun _ e b hb => h₀ e fun V d hd => by
      obtain ⟨a, ha⟩ := (Subobject.mk_factors_iff _ _).mp hd
      have ha : a ≫ i = d ≫ e ≫ x := ha
      exact h.disjoint a (d ≫ b) (by rw [ha, hb, Category.assoc]))

end FiniteSums.IsDisjointUnion

open FiniteSums

namespace FiniteReturns

variable [HasFiniteCoproducts C] (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-! ## The two branches of `f : X → L_Σ(Y + X)` -/

section Branches

variable (f : X ⟶ (L (Y ⨿ X)).obj)

/-- `f x = η(inl y)`: at `x` the arrow `f` returns `y`. -/
def Returns (x : T ⟶ X) (y : T ⟶ Y) : Prop :=
  x ≫ f = (y ≫ coprod.inl) ≫ (L (Y ⨿ X)).defined

/-- `f x = η(inr x')`: at `x` the arrow `f` continues with the state `x'`. -/
def Continues (x x' : T ⟶ X) : Prop :=
  x ≫ f = (x' ≫ coprod.inr) ≫ (L (Y ⨿ X)).defined

variable {L f}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Returns.comp {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y) (e : S ⟶ T) :
    Returns L f (e ≫ x) (e ≫ y) := by
  have h : x ≫ f = _ := h
  change (e ≫ x) ≫ f = _
  rw [Category.assoc, h]
  simp only [Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Continues.comp {x x' : T ⟶ X} (h : Continues L f x x') (e : S ⟶ T) :
    Continues L f (e ≫ x) (e ≫ x') := by
  have h : x ≫ f = _ := h
  change (e ≫ x) ≫ f = _
  rw [Category.assoc, h]
  simp only [Category.assoc]

theorem Returns.unique {x : T ⟶ X} {y y' : T ⟶ Y} (h : Returns L f x y)
    (h' : Returns L f x y') : y = y' := by
  have := (coprod_isDisjointUnion ρ Y X).mono_left
  exact (cancel_mono coprod.inl).mp ((cancel_mono (L (Y ⨿ X)).defined).mp (Eq.trans h.symm h'))

theorem Continues.unique {x x₁ x₂ : T ⟶ X} (h : Continues L f x x₁)
    (h' : Continues L f x x₂) : x₁ = x₂ := by
  have := (coprod_isDisjointUnion ρ Y X).mono_right
  exact (cancel_mono coprod.inr).mp ((cancel_mono (L (Y ⨿ X)).defined).mp (Eq.trans h.symm h'))

/-- Exit and continuation are disjoint. -/
theorem Returns.disjoint {x x' : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y)
    (h' : Continues L f x x') : Truth.Degenerate ρ T :=
  (coprod_isDisjointUnion ρ Y X).disjoint y x'
    ((cancel_mono (L (Y ⨿ X)).defined).mp (Eq.trans h.symm h'))

variable (L f)

/-- The exit domain `c_Y : P_Y ↪ X`. -/
def exitDomain : Subobject X :=
  have := (coprod_isDisjointUnion ρ Y X).mono_left
  pull f (Subobject.mk ((coprod.inl : Y ⟶ Y ⨿ X) ≫ (L (Y ⨿ X)).defined))

/-- The domain of the continuing branch `c_X : P_X ↪ X`. -/
def stepDomain : Subobject X :=
  have := (coprod_isDisjointUnion ρ Y X).mono_right
  pull f (Subobject.mk ((coprod.inr : X ⟶ Y ⨿ X) ≫ (L (Y ⨿ X)).defined))

theorem factors_exitDomain (x : T ⟶ X) :
    (exitDomain L f).Factors x ↔ ∃ y : T ⟶ Y, Returns L f x y := by
  have := (coprod_isDisjointUnion ρ Y X).mono_left
  refine (holds_pull ..).trans ((Subobject.mk_factors_iff _ _).trans
    ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩)
  · have hy : y ≫ coprod.inl ≫ (L (Y ⨿ X)).defined = x ≫ f := hy
    exact hy.symm.trans (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).symm.trans (Eq.symm hy)

theorem factors_stepDomain (x : T ⟶ X) :
    (stepDomain L f).Factors x ↔ ∃ x' : T ⟶ X, Continues L f x x' := by
  have := (coprod_isDisjointUnion ρ Y X).mono_right
  refine (holds_pull ..).trans ((Subobject.mk_factors_iff _ _).trans
    ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩)
  · have hy : y ≫ coprod.inr ≫ (L (Y ⨿ X)).defined = x ≫ f := hy
    exact hy.symm.trans (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).symm.trans (Eq.symm hy)

/-- The return `v : P_Y → Y`. -/
def exitValue : (exitDomain L f : C) ⟶ Y :=
  ((factors_exitDomain L f _).mp (Subobject.factors_self (exitDomain L f))).choose

theorem exitValue_returns : Returns L f (exitDomain L f).arrow (exitValue L f) :=
  ((factors_exitDomain L f _).mp (Subobject.factors_self (exitDomain L f))).choose_spec

/-- The next state `ν : P_X → X`. -/
def nextState : (stepDomain L f : C) ⟶ X :=
  ((factors_stepDomain L f _).mp (Subobject.factors_self (stepDomain L f))).choose

theorem nextState_continues : Continues L f (stepDomain L f).arrow (nextState L f) :=
  ((factors_stepDomain L f _).mp (Subobject.factors_self (stepDomain L f))).choose_spec

theorem comp_exitValue (w : T ⟶ (exitDomain L f : C)) (y : T ⟶ Y) :
    w ≫ exitValue L f = y ↔ Returns L f (w ≫ (exitDomain L f).arrow) y :=
  ⟨fun h => h ▸ (exitValue_returns L f).comp w,
    fun h => ((exitValue_returns L f).comp w).unique h⟩

theorem comp_nextState (w : T ⟶ (stepDomain L f : C)) (x' : T ⟶ X) :
    w ≫ nextState L f = x' ↔ Continues L f (w ≫ (stepDomain L f).arrow) x' :=
  ⟨fun h => h ▸ (nextState_continues L f).comp w,
    fun h => ((nextState_continues L f).comp w).unique h⟩

/-- **The exit branch is Σ-classified.** -/
theorem exitDomain_admissible (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (exitDomain L f) := by
  have hu := coprod_isDisjointUnion ρ Y X
  have := hu.mono_left
  exact admissible_pullback _ _ f (hD.comp _ _ (hu.isDecidable_left.admissible hD hb)
    (L (Y ⨿ X)).admissible)

/-- **The continuing branch is Σ-classified.** -/
theorem stepDomain_admissible (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (stepDomain L f) := by
  have hu := coprod_isDisjointUnion ρ Y X
  have := hu.mono_right
  exact admissible_pullback _ _ f (hD.comp _ _ (hu.symm.isDecidable_left.admissible hD hb)
    (L (Y ⨿ X)).admissible)

theorem exitDomain_le : exitDomain L f ≤ Partial.extent f :=
  le_iff_holds.mpr fun _ x hx => by
    obtain ⟨y, hy⟩ := (factors_exitDomain L f x).mp hx
    exact (Partial.factors_extent f x).mpr ⟨_, hy⟩

theorem stepDomain_le : stepDomain L f ≤ Partial.extent f :=
  le_iff_holds.mpr fun _ x hx => by
    obtain ⟨y, hy⟩ := (factors_stepDomain L f x).mp hx
    exact (Partial.factors_extent f x).mpr ⟨_, hy⟩

/-- **`P = P_Y + P_X`**: the domain of `f` is the disjoint union of its two branches. -/
theorem extent_isDisjointUnion : IsDisjointUnion ρ
    (Subobject.ofLE _ _ (exitDomain_le L f)) (Subobject.ofLE _ _ (stepDomain_le L f)) where
  mono_left := inferInstance
  mono_right := inferInstance
  disjoint T a b h := by
    have k : a ≫ (exitDomain L f).arrow = b ≫ (stepDomain L f).arrow := by
      have := congrArg (· ≫ (Partial.extent f).arrow) h
      simpa only [Category.assoc, Subobject.ofLE_arrow] using this
    refine ((exitValue_returns L f).comp a).disjoint (x' := b ≫ nextState L f) ?_
    rw [k]
    exact (nextState_continues L f).comp b
  cover R h₁ h₂ := eq_top_iff.mpr (le_iff_holds.mpr fun T z _ => by
    obtain ⟨w, hw⟩ := (Partial.factors_extent f _).mp (Subobject.factors_comp_arrow z)
    refine (coprod_isDisjointUnion ρ Y X).cases w (fun S e y hy => ?_) (fun S e x' hx' => ?_)
    · have hr : Returns L f (e ≫ z ≫ (Partial.extent f).arrow) y := by
        change (e ≫ z ≫ _) ≫ f = _
        rw [← hy, Category.assoc, hw, Category.assoc]
      have hf := (factors_exitDomain L f _).mpr ⟨y, hr⟩
      have : e ≫ z = (exitDomain L f).factorThru _ hf ≫
          Subobject.ofLE _ _ (exitDomain_le L f) := by
        rw [← cancel_mono (Partial.extent f).arrow, Category.assoc, Category.assoc,
          Subobject.ofLE_arrow, Subobject.factorThru_arrow]
      rw [this]
      exact holds_precomp h₁ _
    · have hr : Continues L f (e ≫ z ≫ (Partial.extent f).arrow) x' := by
        change (e ≫ z ≫ _) ≫ f = _
        rw [← hx', Category.assoc, hw, Category.assoc]
      have hf := (factors_stepDomain L f _).mpr ⟨x', hr⟩
      have : e ≫ z = (stepDomain L f).factorThru _ hf ≫
          Subobject.ofLE _ _ (stepDomain_le L f) := by
        rw [← cancel_mono (Partial.extent f).arrow, Category.assoc, Category.assoc,
          Subobject.ofLE_arrow, Subobject.factorThru_arrow]
      rw [this]
      exact holds_precomp h₂ _)

/-- The locus `{q | f (a q) = η(inl (b q))}`. -/
def returnsLocus {Q : C} (a : Q ⟶ X) (b : Q ⟶ Y) : Subobject Q :=
  equalizerSubobject (a ≫ f) ((b ≫ coprod.inl) ≫ (L (Y ⨿ X)).defined)

/-- The locus `{q | f (a q) = η(inr (b q))}`. -/
def continuesLocus {Q : C} (a b : Q ⟶ X) : Subobject Q :=
  equalizerSubobject (a ≫ f) ((b ≫ coprod.inr) ≫ (L (Y ⨿ X)).defined)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem factors_returnsLocus {Q : C} (a : Q ⟶ X) (b : Q ⟶ Y) (w : T ⟶ Q) :
    (returnsLocus L f a b).Factors w ↔ Returns L f (w ≫ a) (w ≫ b) := by
  simp only [returnsLocus, equalizerSubobject_factors_iff, Returns, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem factors_continuesLocus {Q : C} (a b : Q ⟶ X) (w : T ⟶ Q) :
    (continuesLocus L f a b).Factors w ↔ Continues L f (w ≫ a) (w ≫ b) := by
  simp only [continuesLocus, equalizerSubobject_factors_iff, Continues, Category.assoc]

end Branches

/-! ## Definition 34.9: the exact return object -/

section Recursion

open FinitePower

variable (𝒩 : NumeralObject C) (f : X ⟶ (L (Y ⨿ X)).obj)

/-- The graph of the exit branch, `R₀ ⊆ X × Y`. -/
def returnsBase : Subobject ((X ⊗ Y) ⊗ 𝟙_ C) :=
  returnsLocus L f (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)

/-- The recursion step `A ↦ {(x, y) | ∃x'. f x = η(inr x') ∧ (x', y) ∈ A}`. -/
def returnsStep : Subobject ((X ⊗ Y) ⊗ Power (Ω := Ω) (X ⊗ Y)) :=
  existsOn X (continuesLocus L f (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _) ⊓
    pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
      (Family.universal ρ (X ⊗ Y)))

/-- The sequence `n ↦ R_n` in `P(X × Y)`. -/
def returnsStages : 𝒩.N ⊗ 𝟙_ C ⟶ Power (Ω := Ω) (X ⊗ Y) :=
  𝒩.iter (classify ρ (returnsBase L f)) (classify ρ (returnsStep L f))

/-- **The exact return relation** `R ⊆ N × (X × Y)`, by recursion on subobjects of `X × Y`. -/
def returns : Subobject (𝒩.N ⊗ (X ⊗ Y)) :=
  pull (lift (snd _ _) (lift (fst _ _) (toUnit _) ≫ returnsStages L 𝒩 f))
    (Family.universal ρ (X ⊗ Y))

/-- `R_n(x, y)`: from `x` the arrow `f` returns `y` after exactly `n` continuing steps. -/
abbrev ReturnsIn (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) : Prop :=
  (returns L 𝒩 f).Factors (lift n (lift x y))

variable {L 𝒩 f}

theorem returnsIn_iff_mem (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 f n x y ↔
      Mem ρ (lift x y) (lift n (toUnit T) ≫ returnsStages L 𝒩 f) := by
  refine (holds_pull ..).trans ?_
  rw [comp_lift, lift_snd, ← Category.assoc, comp_lift, lift_fst, comp_toUnit]

theorem ReturnsIn.comp {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y)
    (e : S ⟶ T) : ReturnsIn L 𝒩 f (e ≫ n) (e ≫ x) (e ≫ y) := by
  have k := holds_precomp h e
  rwa [comp_lift, comp_lift] at k

/-- `R₀(x, y) ⇔ f x = η(inl y)`. -/
theorem returnsIn_zero (x : T ⟶ X) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 f (𝒩.zeroAt T) x y ↔ Returns L f x y := by
  rw [returnsIn_iff_mem, returnsStages, 𝒩.iter_zero, mem_classify]
  refine (factors_returnsLocus ..).trans ?_
  rw [← Category.assoc, ← Category.assoc, lift_fst, lift_fst, lift_snd]

/-- The next state is a unique value, so it exists as soon as it exists locally. -/
theorem exists_continues_of_locally {x : T ⟶ X}
    (h : Locally T (fun S e => ∃ x' : S ⟶ X, Continues L f (e ≫ x) x')) :
    ∃ x' : T ⟶ X, Continues L f x x' :=
  (factors_stepDomain L f x).mp ((locally_holds_iff _ _).mp
    (h.map fun _ e he => (factors_stepDomain L f (e ≫ x)).mpr he))

/-- `R_{n+1}(x, y) ⇔ ∃x'. f x = η(inr x') ∧ R_n(x', y)`. The witness `x'` is unique, so it exists
in the given context. -/
theorem returnsIn_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 f (n ≫ 𝒩.succ) x y ↔
      ∃ x' : T ⟶ X, Continues L f x x' ∧ ReturnsIn L 𝒩 f n x' y := by
  have key : ReturnsIn L 𝒩 f (n ≫ 𝒩.succ) x y ↔ Locally T (fun S e =>
      ∃ x' : S ⟶ X, Continues L f (e ≫ x) x' ∧ ReturnsIn L 𝒩 f (e ≫ n) x' (e ≫ y)) := by
    rw [returnsIn_iff_mem, returnsStages, 𝒩.iter_succ, ← Category.assoc, mem_classify]
    refine (holds_existsOn ..).trans ?_
    have e₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X),
        (continuesLocus L f (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _) ⊓
          pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
            (Family.universal ρ (X ⊗ Y))).Factors
          (lift x' (e ≫ lift (lift x y) (lift n (toUnit T) ≫ returnsStages L 𝒩 f))) ↔
        Continues L f (e ≫ x) x' ∧ ReturnsIn L 𝒩 f (e ≫ n) x' (e ≫ y) := by
      intro S e x'
      rw [holds_inf, factors_continuesLocus, holds_pull, returnsIn_iff_mem]
      simp only [comp_lift, lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc, comp_lift_assoc,
        comp_toUnit]
    exact ⟨fun h => h.map fun S e ⟨x', hx'⟩ => ⟨x', (e₁ e x').mp hx'⟩,
      fun h => h.map fun S e ⟨x', hx'⟩ => ⟨x', (e₁ e x').mpr hx'⟩⟩
  refine key.trans ⟨fun h => ?_, fun ⟨x', hc, hr⟩ => Locally.here ⟨x', ?_, ?_⟩⟩
  · obtain ⟨x', hx'⟩ := exists_continues_of_locally (h.map fun _ _ ⟨x', hc, _⟩ => ⟨x', hc⟩)
    refine ⟨x', hx', (locally_holds_iff _ _).mp (h.map fun S e ⟨x'', hc, hr⟩ => ?_)⟩
    rw [comp_lift, comp_lift, ← hc.unique (hx'.comp e)]
    exact hr
  · rwa [Category.id_comp]
  · rwa [Category.id_comp, Category.id_comp]

variable (L 𝒩 f) in
/-- **The recursion clauses determine the exact return relation.** -/
theorem returns_unique (R : Subobject (𝒩.N ⊗ (X ⊗ Y)))
    (h0 : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y),
      R.Factors (lift (𝒩.zeroAt T) (lift x y)) ↔ Returns L f x y)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y),
      R.Factors (lift (n ≫ 𝒩.succ) (lift x y)) ↔
        ∃ x' : T ⟶ X, Continues L f x x' ∧ R.Factors (lift n (lift x' y))) :
    R = returns L 𝒩 f := by
  have eta : ∀ {T : C} (γ : T ⟶ X ⊗ Y), γ = lift (γ ≫ fst _ _) (γ ≫ snd _ _) := fun γ => by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have key : ∀ (P Q : Subobject (𝒩.N ⊗ (X ⊗ Y))),
      (∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y), P.Factors (lift (𝒩.zeroAt T) (lift x y)) →
        Q.Factors (lift (𝒩.zeroAt T) (lift x y))) →
      (∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y),
        P.Factors (lift (n ≫ 𝒩.succ) (lift x y)) →
          ∃ x' : T ⟶ X, Continues L f x x' ∧ P.Factors (lift n (lift x' y))) →
      (∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y),
        (∃ x' : T ⟶ X, Continues L f x x' ∧ Q.Factors (lift n (lift x' y))) →
          Q.Factors (lift (n ≫ 𝒩.succ) (lift x y))) → P ≤ Q := by
    intro P Q k0 k1 k2
    refine le_iff_holds.mpr fun T z hz => ?_
    have ez : z = lift (z ≫ fst _ _) (z ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [ez] at hz ⊢
    refine 𝒩.induction_forall ρ P Q (fun T γ h => ?_) (fun T n ih γ h => ?_) _ _ hz
    · rw [eta γ] at h ⊢
      exact k0 _ _ h
    · rw [eta γ] at h ⊢
      obtain ⟨x', hc, hp⟩ := k1 n _ _ h
      refine k2 n _ _ ⟨x', hc, ?_⟩
      have := ih (𝟙 T) (lift x' (γ ≫ snd _ _)) (by rwa [Category.id_comp])
      rwa [Category.id_comp] at this
  refine le_antisymm (key _ _ (fun T x y h => (returnsIn_zero x y).mpr ((h0 x y).mp h))
      (fun T n x y h => (hs n x y).mp h) (fun T n x y h => (returnsIn_succ n x y).mpr h))
    (key _ _ (fun T x y h => (h0 x y).mpr ((returnsIn_zero x y).mp h))
      (fun T n x y h => (returnsIn_succ n x y).mp h) (fun T n x y h => (hs n x y).mpr h))

end Recursion

/-! ## Lemma 34.10: the classified finite return -/

section Classified

variable {L} {𝒩 : NumeralObject C} {f : X ⟶ (L (Y ⨿ X)).obj}

/-- Within each length the output is determined by the source. -/
theorem returnsIn_output_unique {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y}
    (h : ReturnsIn L 𝒩 f n x y) (h' : ReturnsIn L 𝒩 f n x y') : y = y' := by
  let P : Subobject (𝒩.N ⊗ (X ⊗ (Y ⊗ Y))) :=
    pull (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)))
      (returns L 𝒩 f) ⊓
    pull (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
      (returns L 𝒩 f)
  let Q : Subobject (𝒩.N ⊗ (X ⊗ (Y ⊗ Y))) :=
    equalizerSubobject (snd _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ X ⊗ (Y ⊗ Y)), P.Factors (lift n γ) ↔
      ReturnsIn L 𝒩 f n (γ ≫ fst _ _) (γ ≫ snd _ _ ≫ fst _ _) ∧
        ReturnsIn L 𝒩 f n (γ ≫ fst _ _) (γ ≫ snd _ _ ≫ snd _ _) := by
    intro T n γ
    simp only [P, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ X ⊗ (Y ⊗ Y)), Q.Factors (lift n γ) ↔
      γ ≫ snd _ _ ≫ fst _ _ = γ ≫ snd _ _ ≫ snd _ _ := by
    intro T n γ
    simp only [Q, equalizerSubobject_factors_iff, lift_snd_assoc]
  have key := 𝒩.induction_forall ρ P Q
    (fun T γ hγ => by
      obtain ⟨h₁, h₂⟩ := (hP _ _).mp hγ
      exact (hQ _ _).mpr (((returnsIn_zero _ _).mp h₁).unique ((returnsIn_zero _ _).mp h₂)))
    (fun T n ih γ hγ => by
      obtain ⟨h₁, h₂⟩ := (hP _ _).mp hγ
      obtain ⟨x₁, c₁, r₁⟩ := (returnsIn_succ _ _ _).mp h₁
      obtain ⟨x₂, c₂, r₂⟩ := (returnsIn_succ _ _ _).mp h₂
      obtain rfl := c₁.unique c₂
      have k := (hQ _ _).mp (ih (𝟙 T) (lift x₁ (γ ≫ snd _ _)) ((hP _ _).mpr (by
        rw [Category.id_comp]
        simp only [lift_fst, lift_snd_assoc, Category.assoc]
        exact ⟨r₁, r₂⟩)))
      simp only [lift_snd_assoc, Category.assoc] at k
      exact (hQ _ _).mpr k)
    n (lift x (lift y y')) ((hP _ _).mpr (by
      simp only [lift_fst, lift_snd_assoc, lift_snd]
      exact ⟨h, h'⟩))
  have k := (hQ _ _).mp key
  simpa only [lift_snd_assoc, lift_fst, lift_snd] using k

/-- **Different return lengths have disjoint domains**: the length of a return is determined by
its source. -/
theorem returnsIn_length_unique {n m : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y}
    (h : ReturnsIn L 𝒩 f n x y) (h' : ReturnsIn L 𝒩 f m x y') : n = m := by
  let P : Subobject (𝒩.N ⊗ ((𝒩.N ⊗ X) ⊗ (Y ⊗ Y))) :=
    pull (lift (fst _ _) (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)))
      (returns L 𝒩 f) ⊓
    pull (lift (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))) (returns L 𝒩 f)
  let Q : Subobject (𝒩.N ⊗ ((𝒩.N ⊗ X) ⊗ (Y ⊗ Y))) :=
    equalizerSubobject (fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _)
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ (𝒩.N ⊗ X) ⊗ (Y ⊗ Y)), P.Factors (lift n γ) ↔
      ReturnsIn L 𝒩 f n (γ ≫ fst _ _ ≫ snd _ _) (γ ≫ snd _ _ ≫ fst _ _) ∧
        ReturnsIn L 𝒩 f (γ ≫ fst _ _ ≫ fst _ _) (γ ≫ fst _ _ ≫ snd _ _)
          (γ ≫ snd _ _ ≫ snd _ _) := by
    intro T n γ
    simp only [P, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ (𝒩.N ⊗ X) ⊗ (Y ⊗ Y)), Q.Factors (lift n γ) ↔
      n = γ ≫ fst _ _ ≫ fst _ _ := by
    intro T n γ
    simp only [Q, equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst]
  have key := 𝒩.induction_forall ρ P Q
    (fun T γ hγ => by
      obtain ⟨h₁, h₂⟩ := (hP _ _).mp hγ
      refine (hQ _ _).mpr ?_
      have h₁ := (returnsIn_zero _ _).mp h₁
      -- case analysis on the second length
      let P' : Subobject (𝒩.N ⊗ T) :=
        pull (lift (fst _ _) (lift (snd _ _ ≫ γ ≫ fst _ _ ≫ snd _ _)
          (snd _ _ ≫ γ ≫ snd _ _ ≫ snd _ _))) (returns L 𝒩 f)
      let Q' : Subobject (𝒩.N ⊗ T) := equalizerSubobject (𝒩.zeroAt _) (fst _ _)
      have hP' : ∀ {S : C} (m : S ⟶ 𝒩.N) (e : S ⟶ T), P'.Factors (lift m e) ↔
          ReturnsIn L 𝒩 f m (e ≫ γ ≫ fst _ _ ≫ snd _ _) (e ≫ γ ≫ snd _ _ ≫ snd _ _) := by
        intro S m e
        simp only [P', holds_pull, comp_lift, lift_fst, lift_snd_assoc]
      have hQ' : ∀ {S : C} (m : S ⟶ 𝒩.N) (e : S ⟶ T), Q'.Factors (lift m e) ↔
          𝒩.zeroAt S = m := by
        intro S m e
        simp only [Q', equalizerSubobject_factors_iff, NumeralObject.comp_zeroAt, lift_fst]
      have k := 𝒩.induction_imp ρ P' Q' (fun S e _ => (hQ' _ _).mpr rfl)
        (fun S m e _ he => by
          obtain ⟨x', hx', -⟩ := (returnsIn_succ _ _ _).mp ((hP' _ _).mp he)
          exact ((h₁.comp e).disjoint hx').factors _ _)
        (γ ≫ fst _ _ ≫ fst _ _) (𝟙 T) ((hP' _ _).mpr (by
          simpa only [Category.id_comp] using h₂))
      exact (hQ' _ _).mp k)
    (fun T n ih γ hγ => by
      obtain ⟨h₁, h₂⟩ := (hP _ _).mp hγ
      refine (hQ _ _).mpr ?_
      obtain ⟨x₁, c₁, r₁⟩ := (returnsIn_succ _ _ _).mp h₁
      let P' : Subobject (𝒩.N ⊗ T) :=
        pull (lift (fst _ _) (lift (snd _ _ ≫ γ ≫ fst _ _ ≫ snd _ _)
          (snd _ _ ≫ γ ≫ snd _ _ ≫ snd _ _))) (returns L 𝒩 f)
      let Q' : Subobject (𝒩.N ⊗ T) :=
        equalizerSubobject (snd _ _ ≫ n ≫ 𝒩.succ) (fst _ _)
      have hP' : ∀ {S : C} (m : S ⟶ 𝒩.N) (e : S ⟶ T), P'.Factors (lift m e) ↔
          ReturnsIn L 𝒩 f m (e ≫ γ ≫ fst _ _ ≫ snd _ _) (e ≫ γ ≫ snd _ _ ≫ snd _ _) := by
        intro S m e
        simp only [P', holds_pull, comp_lift, lift_fst, lift_snd_assoc]
      have hQ' : ∀ {S : C} (m : S ⟶ 𝒩.N) (e : S ⟶ T), Q'.Factors (lift m e) ↔
          e ≫ n ≫ 𝒩.succ = m := by
        intro S m e
        simp only [Q', equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst]
      have k := 𝒩.induction_imp ρ P' Q'
        (fun S e he => by
          have r := (returnsIn_zero _ _).mp ((hP' _ _).mp he)
          exact (r.disjoint (c₁.comp e)).factors _ _)
        (fun S m e _ he => by
          obtain ⟨x₂, c₂, r₂⟩ := (returnsIn_succ _ _ _).mp ((hP' _ _).mp he)
          have e₂ : e ≫ x₁ = x₂ := (c₁.comp e).unique c₂
          have i := (hQ _ _).mp (ih e (lift (lift m x₂) (e ≫ γ ≫ snd _ _)) ((hP _ _).mpr (by
            simp only [lift_fst_assoc, lift_fst, lift_snd, lift_snd_assoc, Category.assoc]
            refine ⟨?_, r₂⟩
            rw [← e₂]
            have := r₁.comp e
            simpa only [Category.assoc] using this)))
          simp only [lift_fst_assoc, lift_fst] at i
          refine (hQ' _ _).mpr ?_
          rw [← i, Category.assoc])
        (γ ≫ fst _ _ ≫ fst _ _) (𝟙 T) ((hP' _ _).mpr (by
          simpa only [Category.id_comp] using h₂))
      have k := (hQ' _ _).mp k
      rwa [Category.id_comp] at k)
    n (lift (lift m x) (lift y y')) ((hP _ _).mpr (by
      simp only [lift_fst_assoc, lift_fst, lift_snd_assoc, lift_snd]
      exact ⟨h, h'⟩))
  have k := (hQ _ _).mp key
  simpa only [lift_fst_assoc, lift_fst] using k

variable (L 𝒩 f)

/-- **The exact return object**: the total object `ℛ = Σ_n R_n(f)` of the internal family. -/
def returnObject : C := (returns L 𝒩 f : C)

/-- The length `ℛ → N`. -/
def length : returnObject L 𝒩 f ⟶ 𝒩.N := (returns L 𝒩 f).arrow ≫ fst _ _

/-- The source `ρ : ℛ → X`. -/
def source : returnObject L 𝒩 f ⟶ X := (returns L 𝒩 f).arrow ≫ snd _ _ ≫ fst _ _

/-- The output `v : ℛ → Y`. -/
def output : returnObject L 𝒩 f ⟶ Y := (returns L 𝒩 f).arrow ≫ snd _ _ ≫ snd _ _

theorem returnsIn_self :
    ReturnsIn L 𝒩 f (length L 𝒩 f) (source L 𝒩 f) (output L 𝒩 f) := by
  have e : lift (length L 𝒩 f) (lift (source L 𝒩 f) (output L 𝒩 f)) =
      (returns L 𝒩 f).arrow := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, length]
    · rw [lift_snd]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, source, Category.assoc]
      · rw [lift_snd, output, Category.assoc]
  change (returns L 𝒩 f).Factors _
  rw [e]
  exact Subobject.factors_self _

variable {L 𝒩 f}

/-- The generalized element of `ℛ` named by a return. -/
def mkReturn {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y) :
    T ⟶ returnObject L 𝒩 f := (returns L 𝒩 f).factorThru _ h

@[reassoc (attr := simp)]
theorem mkReturn_length {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y) :
    mkReturn h ≫ length L 𝒩 f = n := by
  have k := congrArg (· ≫ fst _ _) ((returns L 𝒩 f).factorThru_arrow _ h)
  simp only [Category.assoc, lift_fst] at k
  exact k

@[reassoc (attr := simp)]
theorem mkReturn_source {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y) :
    mkReturn h ≫ source L 𝒩 f = x := by
  have k := congrArg (· ≫ snd _ _ ≫ fst _ _) ((returns L 𝒩 f).factorThru_arrow _ h)
  simp only [Category.assoc, lift_snd_assoc, lift_fst] at k
  exact k

@[reassoc (attr := simp)]
theorem mkReturn_output {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y} (h : ReturnsIn L 𝒩 f n x y) :
    mkReturn h ≫ output L 𝒩 f = y := by
  have k := congrArg (· ≫ snd _ _ ≫ snd _ _) ((returns L 𝒩 f).factorThru_arrow _ h)
  simp only [Category.assoc, lift_snd_assoc, lift_snd] at k
  exact k

/-- A return is determined by its length, source and output. -/
theorem returnObject_ext {a b : T ⟶ returnObject L 𝒩 f}
    (h₁ : a ≫ length L 𝒩 f = b ≫ length L 𝒩 f) (h₂ : a ≫ source L 𝒩 f = b ≫ source L 𝒩 f)
    (h₃ : a ≫ output L 𝒩 f = b ≫ output L 𝒩 f) : a = b := by
  refine (cancel_mono (returns L 𝒩 f).arrow).mp ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans
    (h₁.trans (Category.assoc _ _ _).symm)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa only [source, Category.assoc] using h₂
  · simpa only [output, Category.assoc] using h₃

variable (L 𝒩 f)

/-- **Every `ρ_n` is a monomorphism, uniformly in `n`**: an exact return is determined by its
length and its source. -/
theorem mono_lengthSource : Mono (lift (length L 𝒩 f) (source L 𝒩 f)) where
  right_cancellation a b h := by
    have h₁ : a ≫ length L 𝒩 f = b ≫ length L 𝒩 f := by
      simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h
    have h₂ : a ≫ source L 𝒩 f = b ≫ source L 𝒩 f := by
      simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h
    refine returnObject_ext h₁ h₂ (returnsIn_output_unique ((returnsIn_self L 𝒩 f).comp a) ?_)
    rw [h₁, h₂]
    exact (returnsIn_self L 𝒩 f).comp b

/-- **The map from the dependent sum to `X` is a monomorphism.** -/
theorem mono_source : Mono (source L 𝒩 f) where
  right_cancellation a b h := by
    have k := (returnsIn_self L 𝒩 f).comp b
    rw [← h] at k
    have h₁ : a ≫ length L 𝒩 f = b ≫ length L 𝒩 f :=
      returnsIn_length_unique ((returnsIn_self L 𝒩 f).comp a) k
    rw [← h₁] at k
    exact returnObject_ext h₁ h (returnsIn_output_unique ((returnsIn_self L 𝒩 f).comp a) k)

/-- The uniform family of domains `{(n, x) | x ∈ R_n(f)} ⊆ N × X`. -/
def returnDomain : Subobject (𝒩.N ⊗ X) :=
  have := mono_lengthSource L 𝒩 f
  Subobject.mk (lift (length L 𝒩 f) (source L 𝒩 f))

theorem factors_returnDomain (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (returnDomain L 𝒩 f).Factors (lift n x) ↔ ∃ y : T ⟶ Y, ReturnsIn L 𝒩 f n x y := by
  have := mono_lengthSource L 𝒩 f
  refine (Subobject.mk_factors_iff _ _).trans ⟨fun ⟨w, hw⟩ => ?_, fun ⟨y, hy⟩ =>
    ⟨mkReturn hy, ?_⟩⟩
  · have hw : w ≫ lift (length L 𝒩 f) (source L 𝒩 f) = lift n x := hw
    have h₁ : w ≫ length L 𝒩 f = n := by
      simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hw
    have h₂ : w ≫ source L 𝒩 f = x := by
      simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hw
    refine ⟨w ≫ output L 𝒩 f, ?_⟩
    rw [← h₁, ← h₂]
    exact (returnsIn_self L 𝒩 f).comp w
  · change mkReturn hy ≫ lift (length L 𝒩 f) (source L 𝒩 f) = lift n x
    rw [comp_lift, mkReturn_length, mkReturn_source]

/-- **Every `ρ_n` is Σ-classified, uniformly in `n`.** The base case is the exit branch; the
successor case is a pullback followed by a composite of classified monomorphisms. -/
theorem returnDomain_admissible (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (returnDomain L 𝒩 f) := by
  let D := returnDomain L 𝒩 f
  have key : (pull (Truth.name ρ D) σ).Factors (lift (fst 𝒩.N X) (snd 𝒩.N X)) := by
    refine 𝒩.induction_all ρ _ (fun T x => ?_) (fun T n ih x => ?_) _ _
    · rw [holds_pull]
      refine sigma_factors_of_holds (admissible_pullback _ _ x (exitDomain_admissible L f hD hb))
        fun S e => ?_
      rw [← Category.assoc, Truth.holds_name, comp_lift, NumeralObject.comp_zeroAt]
      refine (factors_returnDomain L 𝒩 f _ _).trans
        (Iff.trans ?_ (holds_pull x (exitDomain L f) e).symm)
      simp only [returnsIn_zero]
      exact (factors_exitDomain L f _).symm
    · rw [holds_pull]
      let P : Subobject T := pull x (stepDomain L f)
      have hP : Admissible ρ σ P := admissible_pullback _ _ x (stepDomain_admissible L f hD hb)
      obtain ⟨x', hx'⟩ := (factors_stepDomain L f (P.arrow ≫ x)).mp
        ((holds_pull ..).mp (Subobject.factors_self P))
      let Q : Subobject (P : C) := pull (lift (P.arrow ≫ n) x') D
      have hQ : Admissible ρ σ Q :=
        (admissible_pull_iff D _).mpr ((holds_pull ..).mp (ih P.arrow x'))
      have hQP : Admissible ρ σ (Subobject.mk (Q.arrow ≫ P.arrow)) :=
        hD.comp Q.arrow P.arrow (by rwa [Subobject.mk_arrow]) (by rwa [Subobject.mk_arrow])
      refine sigma_factors_of_holds hQP fun S e => ?_
      rw [← Category.assoc, Truth.holds_name, comp_lift, ← Category.assoc,
        Subobject.mk_factors_iff]
      refine (factors_returnDomain L 𝒩 f _ _).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩
      · obtain ⟨x₁, c₁, r₁⟩ := (returnsIn_succ _ _ _).mp hy
        have hPe : P.Factors e :=
          (holds_pull ..).mpr ((factors_stepDomain L f _).mpr ⟨x₁, c₁⟩)
        let e' := P.factorThru e hPe
        have he' : e' ≫ P.arrow = e := P.factorThru_arrow e hPe
        have hx₁ : e' ≫ x' = x₁ := by
          refine (hx'.comp e').unique ?_
          rw [← Category.assoc, he']
          exact c₁
        have hQe : Q.Factors e' := by
          refine (holds_pull ..).mpr ?_
          rw [comp_lift, ← Category.assoc, he', hx₁]
          exact (factors_returnDomain L 𝒩 f _ _).mpr ⟨y, r₁⟩
        exact ⟨Q.factorThru e' hQe, by
          change Q.factorThru e' hQe ≫ Q.arrow ≫ P.arrow = e
          rw [Subobject.factorThru_arrow_assoc, he']⟩
      · have hw : w ≫ Q.arrow ≫ P.arrow = e := hw
        have hq := (holds_pull ..).mp (Subobject.factors_comp_arrow (P := Q) w)
        rw [comp_lift] at hq
        obtain ⟨y, hy⟩ := (factors_returnDomain L 𝒩 f _ _).mp hq
        refine ⟨y, (returnsIn_succ _ _ _).mpr ⟨(w ≫ Q.arrow) ≫ x', ?_, ?_⟩⟩
        · have := hx'.comp (w ≫ Q.arrow)
          rwa [← Category.assoc, Category.assoc w, hw] at this
        · rwa [← Category.assoc, Category.assoc w, hw] at hy
  rw [holds_pull, lift_fst_snd] at key
  have k := (admissible_pull_iff D (𝟙 _)).mpr key
  rwa [show pull (𝟙 _) D = D from Subobject.pullback_id D] at k

/-- The domain `ρ_n ⊆ T × X` of the returns of a given length `n : T → N` is Σ-classified. -/
theorem fibre_admissible (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (n : T ⟶ 𝒩.N) :
    Admissible ρ σ (pull (n ▷ X) (returnDomain L 𝒩 f)) :=
  admissible_pullback _ _ _ (returnDomain_admissible L 𝒩 f hD hb)

/-- `D_f = {x | ∃n : N. ρ_n(x)}`. -/
theorem mk_source_eq : (haveI := mono_source L 𝒩 f; Subobject.mk (source L 𝒩 f)) =
    existsOn 𝒩.N (returnDomain L 𝒩 f) := by
  have := mono_source L 𝒩 f
  refine eq_of_holds fun T x => ?_
  rw [holds_existsOn]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (Subobject.mk_factors_iff _ _).mp h
    have hw : w ≫ source L 𝒩 f = x := hw
    refine Locally.here ⟨w ≫ length L 𝒩 f, (factors_returnDomain L 𝒩 f _ _).mpr
      ⟨w ≫ output L 𝒩 f, ?_⟩⟩
    rw [Category.id_comp, ← hw]
    exact (returnsIn_self L 𝒩 f).comp w
  · intro h
    refine (locally_holds_iff _ _).mp (h.map fun S e ⟨n, hn⟩ => ?_)
    obtain ⟨y, hy⟩ := (factors_returnDomain L 𝒩 f _ _).mp hn
    exact (Subobject.mk_factors_iff _ _).mpr ⟨mkReturn hy, mkReturn_source hy⟩

/-- **The domain `D_f = Σ_n R_n(f) ↪ X` is Σ-classified**, by the truth value
`∃n : N. ρ_n(x)` and the overtness of `N`. -/
theorem source_admissible (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) :
    Admissible ρ σ (haveI := mono_source L 𝒩 f; Subobject.mk (source L 𝒩 f)) := by
  rw [mk_source_eq]
  exact hN.admissible_existsOn (returnDomain_admissible L 𝒩 f hD hb)

/-! ### The defining pullbacks -/

/-- `P_Y → ℛ`, the returns of length zero. -/
def exitPoint : (exitDomain L f : C) ⟶ returnObject L 𝒩 f :=
  mkReturn (n := 𝒩.zeroAt _) ((returnsIn_zero _ _).mpr (exitValue_returns L f))

@[reassoc (attr := simp)]
theorem exitPoint_length : exitPoint L 𝒩 f ≫ length L 𝒩 f = 𝒩.zeroAt _ := mkReturn_length _

/-- `ρ₀ = c_Y`. -/
@[reassoc (attr := simp)]
theorem exitPoint_source : exitPoint L 𝒩 f ≫ source L 𝒩 f = (exitDomain L f).arrow :=
  mkReturn_source _

/-- `v₀ = v`. -/
@[reassoc (attr := simp)]
theorem exitPoint_output : exitPoint L 𝒩 f ≫ output L 𝒩 f = exitValue L f :=
  mkReturn_output _

/-- **`R₀(f) = P_Y`**, as the fibre of `ℛ → N` over `0`. -/
theorem exitPoint_isPullback :
    IsPullback (exitPoint L 𝒩 f) (toUnit _) (length L 𝒩 f) 𝒩.zero := by
  refine IsPullback.mk' (exitPoint_length L 𝒩 f) (fun T a b h _ => ?_) (fun T w t h => ?_)
  · have k := congrArg (· ≫ source L 𝒩 f) h
    simp only [Category.assoc, exitPoint_source] at k
    exact (cancel_mono _).mp k
  · have hl : w ≫ length L 𝒩 f = 𝒩.zeroAt T := by
      rw [h, Subsingleton.elim t (toUnit T)]
    have hr := (returnsIn_self L 𝒩 f).comp w
    rw [hl] at hr
    have hr := (returnsIn_zero _ _).mp hr
    have hf := (factors_exitDomain L f _).mpr ⟨_, hr⟩
    refine ⟨(exitDomain L f).factorThru _ hf, returnObject_ext ?_ ?_ ?_, Subsingleton.elim _ _⟩
    · rw [Category.assoc, exitPoint_length, NumeralObject.comp_zeroAt, hl]
    · rw [Category.assoc, exitPoint_source, Subobject.factorThru_arrow]
    · rw [Category.assoc, exitPoint_output, comp_exitValue, Subobject.factorThru_arrow]
      exact hr

/-- `P_X ×_{ν, X} R_n → R_{n+1}`, uniformly in `n`. -/
def stepPoint : pullback (nextState L f) (source L 𝒩 f) ⟶ returnObject L 𝒩 f :=
  mkReturn (n := (pullback.snd _ _ ≫ length L 𝒩 f) ≫ 𝒩.succ)
    (x := pullback.fst _ _ ≫ (stepDomain L f).arrow) (y := pullback.snd _ _ ≫ output L 𝒩 f)
    ((returnsIn_succ _ _ _).mpr ⟨pullback.fst _ _ ≫ nextState L f,
      (nextState_continues L f).comp _, by
        rw [pullback.condition]
        exact (returnsIn_self L 𝒩 f).comp _⟩)

@[reassoc (attr := simp)]
theorem stepPoint_length : stepPoint L 𝒩 f ≫ length L 𝒩 f =
    (pullback.snd _ _ ≫ length L 𝒩 f) ≫ 𝒩.succ := mkReturn_length _

/-- `ρ_{n+1}` is the left projection followed by `c_X`. -/
@[reassoc (attr := simp)]
theorem stepPoint_source : stepPoint L 𝒩 f ≫ source L 𝒩 f =
    pullback.fst _ _ ≫ (stepDomain L f).arrow := mkReturn_source _

/-- `v_{n+1}` is the top projection followed by `v_n`. -/
@[reassoc (attr := simp)]
theorem stepPoint_output : stepPoint L 𝒩 f ≫ output L 𝒩 f =
    pullback.snd _ _ ≫ output L 𝒩 f := mkReturn_output _

/-- **`R_{n+1}(f)` is the pullback of `ρ_n` along `ν : P_X → X`**, uniformly in `n`: the family
`P_X ×_{ν, X} ℛ` over `N` is the reindexing of `ℛ` along the successor. -/
theorem stepPoint_isPullback :
    IsPullback (stepPoint L 𝒩 f) (pullback.snd _ _ ≫ length L 𝒩 f) (length L 𝒩 f) 𝒩.succ := by
  refine IsPullback.mk' (stepPoint_length L 𝒩 f) (fun T a b h _ => ?_) (fun T w n h => ?_)
  · have := mono_source L 𝒩 f
    have k := congrArg (· ≫ source L 𝒩 f) h
    simp only [Category.assoc, stepPoint_source] at k
    have k₁ : a ≫ pullback.fst (nextState L f) (source L 𝒩 f) = b ≫ pullback.fst _ _ := by
      rw [← cancel_mono (stepDomain L f).arrow, Category.assoc, Category.assoc, k]
    refine pullback.hom_ext k₁ ((cancel_mono (source L 𝒩 f)).mp ?_)
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% k₁]
  · have hr := (returnsIn_self L 𝒩 f).comp w
    rw [h] at hr
    obtain ⟨x', c, r⟩ := (returnsIn_succ _ _ _).mp hr
    have hf := (factors_stepDomain L f _).mpr ⟨x', c⟩
    have hn : (stepDomain L f).factorThru _ hf ≫ nextState L f = mkReturn r ≫ source L 𝒩 f := by
      rw [mkReturn_source, comp_nextState, Subobject.factorThru_arrow]
      exact c
    refine ⟨pullback.lift _ _ hn, returnObject_ext ?_ ?_ ?_, ?_⟩
    · rw [Category.assoc, stepPoint_length, Category.assoc, pullback.lift_snd_assoc,
        mkReturn_length_assoc, h]
    · rw [Category.assoc, stepPoint_source, pullback.lift_fst_assoc, Subobject.factorThru_arrow]
    · rw [Category.assoc, stepPoint_output, pullback.lift_snd_assoc, mkReturn_output]
    · rw [pullback.lift_snd_assoc, mkReturn_length]

end Classified

/-! ## Uniformity and parameter substitution -/

section Substitution

variable {L} (hD : IsDominance ρ σ)

variable {f : X ⟶ (L (Y ⨿ X)).obj} {k : Z ⟶ (L (Y ⨿ Z)).obj} {r : Z ⟶ X}

/-- `f (u z)` returns `y` exactly when `k z` does. -/
theorem returns_uniform (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r))
    (z : T ⟶ Z) (y : T ⟶ Y) : Returns L f (z ≫ r) y ↔ Returns L k z y := by
  have hu := coprod_isDisjointUnion ρ Y Z
  have hv := coprod_isDisjointUnion ρ Y X
  have := hu.mono_left
  have := hv.mono_left
  unfold Returns
  rw [Category.assoc, h, ← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨w, hw, hy⟩
    have hf : (Subobject.mk (coprod.inl : Y ⟶ Y ⨿ Z)).Factors w := hu.cases w
      (fun S e y' hy' => by
        rw [hy']; exact (Subobject.mk_factors_iff _ _).mpr ⟨y', rfl⟩)
      (fun S e z' hz' => by
        refine (hv.disjoint (e ≫ y) (z' ≫ r) ?_).factors _ _
        rw [Category.assoc, hy, ← Category.assoc, hz', Category.assoc, coprod.inr_map,
          Category.assoc])
    obtain ⟨y', hy'⟩ : ∃ y' : T ⟶ Y, y' ≫ coprod.inl = w :=
      (Subobject.mk_factors_iff (coprod.inl : Y ⟶ Y ⨿ Z) w).mp hf
    have e : y' = y := by
      rw [← cancel_mono (coprod.inl : Y ⟶ Y ⨿ X), hy, ← hy', Category.assoc, coprod.inl_map,
        Category.id_comp]
    rw [hw, ← hy', e]
  · intro hy
    exact ⟨y ≫ coprod.inl, hy, by rw [Category.assoc, coprod.inl_map, Category.id_comp]⟩

/-- `f (u z)` continues exactly with the images of the continuations of `k z`. -/
theorem continues_uniform (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r))
    (z : T ⟶ Z) (x' : T ⟶ X) :
    Continues L f (z ≫ r) x' ↔ ∃ z' : T ⟶ Z, Continues L k z z' ∧ z' ≫ r = x' := by
  have hu := coprod_isDisjointUnion ρ Y Z
  have hv := coprod_isDisjointUnion ρ Y X
  have := hu.mono_right
  have := hv.mono_right
  unfold Continues
  rw [Category.assoc, h, ← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨w, hw, hy⟩
    have hf : (Subobject.mk (coprod.inr : Z ⟶ Y ⨿ Z)).Factors w := hu.cases w
      (fun S e y' hy' => by
        refine (hv.disjoint y' (e ≫ x') ?_).factors _ _
        rw [Category.assoc, hy, ← Category.assoc, hy', Category.assoc, coprod.inl_map,
          Category.id_comp])
      (fun S e z' hz' => by
        rw [hz']; exact (Subobject.mk_factors_iff _ _).mpr ⟨z', rfl⟩)
    obtain ⟨z', hz'⟩ : ∃ z' : T ⟶ Z, z' ≫ coprod.inr = w :=
      (Subobject.mk_factors_iff (coprod.inr : Z ⟶ Y ⨿ Z) w).mp hf
    refine ⟨z', by rw [hw, hz'], ?_⟩
    rw [← cancel_mono (coprod.inr : X ⟶ Y ⨿ X), hy, ← hz', Category.assoc, Category.assoc,
      coprod.inr_map]
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z' ≫ coprod.inr, hz', by rw [Category.assoc, Category.assoc, coprod.inr_map]⟩

/-- **Exact returns are transported by commuting equations**: if `f u = L_Σ(id_Y + u) k` then
`R_n(k)(z, y) ⇔ R_n(f)(u z, y)`. -/
theorem returnsIn_uniform {𝒩 : NumeralObject C} (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r))
    (n : T ⟶ 𝒩.N) (z : T ⟶ Z) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 f n (z ≫ r) y ↔ ReturnsIn L 𝒩 k n z y := by
  have key := returns_unique L 𝒩 k (pull (𝒩.N ◁ (r ▷ Y)) (returns L 𝒩 f))
    (fun T z y => by
      rw [holds_pull, lift_whiskerLeft, lift_whiskerRight]
      exact (returnsIn_zero _ _).trans (returns_uniform hD h z y))
    (fun T n z y => by
      rw [holds_pull, lift_whiskerLeft, lift_whiskerRight]
      refine (returnsIn_succ _ _ _).trans ⟨fun ⟨x', hc, hr⟩ => ?_, fun ⟨z', hc, hr⟩ => ?_⟩
      · obtain ⟨z', hz', rfl⟩ := (continues_uniform hD h z x').mp hc
        refine ⟨z', hz', ?_⟩
        rw [holds_pull, lift_whiskerLeft, lift_whiskerRight]
        exact hr
      · rw [holds_pull, lift_whiskerLeft, lift_whiskerRight] at hr
        exact ⟨z' ≫ r, (continues_uniform hD h z _).mpr ⟨z', hc, rfl⟩, hr⟩)
  change _ ↔ (returns L 𝒩 k).Factors _
  rw [← key, holds_pull, lift_whiskerLeft, lift_whiskerRight]

/-! ### Families with a parameter -/

/-- Case analysis with a parameter, `(γ, inl y) ↦ a(γ, y)` and `(γ, inr x) ↦ b(γ, x)`. -/
def casesOn (a : Γ ⊗ Y ⟶ W) (b : Γ ⊗ X ⟶ W) : Γ ⊗ (Y ⨿ X) ⟶ W :=
  MonoidalClosed.uncurry (coprod.desc (MonoidalClosed.curry a) (MonoidalClosed.curry b))

omit [Regular C] in
@[reassoc (attr := simp)]
theorem lift_inl_casesOn (a : Γ ⊗ Y ⟶ W) (b : Γ ⊗ X ⟶ W) (γ : T ⟶ Γ) (y : T ⟶ Y) :
    lift γ (y ≫ coprod.inl) ≫ casesOn a b = lift γ y ≫ a := by
  rw [← lift_whiskerLeft, Category.assoc, casesOn, ← MonoidalClosed.uncurry_natural_left,
    coprod.inl_desc, MonoidalClosed.uncurry_curry]

omit [Regular C] in
@[reassoc (attr := simp)]
theorem lift_inr_casesOn (a : Γ ⊗ Y ⟶ W) (b : Γ ⊗ X ⟶ W) (γ : T ⟶ Γ) (x : T ⟶ X) :
    lift γ (x ≫ coprod.inr) ≫ casesOn a b = lift γ x ≫ b := by
  rw [← lift_whiskerLeft, Category.assoc, casesOn, ← MonoidalClosed.uncurry_natural_left,
    coprod.inr_desc, MonoidalClosed.uncurry_curry]

omit [Regular C] in
/-- Arrows out of `Γ × (Y + X)` are determined on the two cases. -/
theorem casesOn_ext {a b : Γ ⊗ (Y ⨿ X) ⟶ W}
    (h₁ : ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (y : T ⟶ Y),
      lift γ (y ≫ coprod.inl) ≫ a = lift γ (y ≫ coprod.inl) ≫ b)
    (h₂ : ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (x : T ⟶ X),
      lift γ (x ≫ coprod.inr) ≫ a = lift γ (x ≫ coprod.inr) ≫ b) : a = b := by
  apply (MonoidalClosed.curry_injective)
  apply coprod.hom_ext
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    congr 1
    refine hom_ext_lift fun T γ y => ?_
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft]
    exact h₁ γ y
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    congr 1
    refine hom_ext_lift fun T γ x => ?_
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft]
    exact h₂ γ x

/-- `(γ, inl y) ↦ inl y` and `(γ, inr x) ↦ inr (γ, x)`: the parameter is carried along a
continuing step. -/
def carry (Γ Y X : C) : Γ ⊗ (Y ⨿ X) ⟶ Y ⨿ (Γ ⊗ X) :=
  casesOn (snd _ _ ≫ coprod.inl) coprod.inr

omit [Regular C] in
/-- Carrying the parameter is natural in it. -/
theorem carry_natural (u : Δ ⟶ Γ) :
    u ▷ (Y ⨿ X) ≫ carry Γ Y X = carry Δ Y X ≫ coprod.map (𝟙 Y) (u ▷ X) := by
  refine casesOn_ext (fun T δ y => ?_) (fun T δ x => ?_)
  · rw [← Category.assoc, lift_whiskerRight, carry, lift_inl_casesOn, carry,
      lift_inl_casesOn_assoc, lift_snd_assoc, Category.assoc, lift_snd_assoc, coprod.inl_map,
      Category.id_comp]
  · rw [← Category.assoc, lift_whiskerRight, carry, lift_inr_casesOn, carry,
      lift_inr_casesOn_assoc, coprod.inr_map, ← Category.assoc, lift_whiskerRight]

/-- A family `f : Γ × X → L_Σ(Y + X)` of arrows `X → L_Σ(Y + X)`, as one arrow whose state
carries the parameter. -/
def parametrized (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) : Γ ⊗ X ⟶ (L (Y ⨿ (Γ ⊗ X))).obj :=
  PartialMapClassifier.pairWith L (fst Γ X) f ≫
    (PartialMapClassifier.liftingFunctor hD L).map (carry Γ Y X)

/-- The carried family commutes with substitution in the parameter. -/
theorem parametrized_substitute (u : Δ ⟶ Γ) (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) :
    u ▷ X ≫ parametrized hD f = parametrized hD (u ▷ X ≫ f) ≫
      (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) (u ▷ X)) := by
  have e₁ : u ▷ X ≫ PartialMapClassifier.pairWith L (fst Γ X) f =
      PartialMapClassifier.pairWith L (fst Δ X) (u ▷ X ≫ f) ≫
        (PartialMapClassifier.liftingFunctor hD L).map (u ▷ (Y ⨿ X)) := by
    rw [← tensorHom_id, ← tensorHom_id, PartialMapClassifier.pairWith_natural,
      (PartialMapClassifier.liftingFunctor hD L).map_id, Category.comp_id]
    refine PartialMapClassifier.hom_ext _ fun x y => ?_
    rw [← Category.assoc, PartialMapClassifier.pairWith_value,
      PartialMapClassifier.pairWith_value, Category.assoc, tensorHom_fst, Category.assoc]
  rw [parametrized, ← Category.assoc, e₁, Category.assoc, ← Functor.map_comp, carry_natural,
    Functor.map_comp, parametrized, Category.assoc]

/-- At the parameter `γ` the carried family returns what `f(γ, -)` returns. -/
theorem returns_parametrized (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) (γ : T ⟶ Γ) (x : T ⟶ X)
    (y : T ⟶ Y) : Returns L (parametrized hD f) (lift γ x) y ↔
      lift γ x ≫ f = (y ≫ coprod.inl) ≫ (L (Y ⨿ X)).defined := by
  have hu := coprod_isDisjointUnion ρ Y X
  have hv := coprod_isDisjointUnion ρ Y (Γ ⊗ X)
  have := hv.mono_left
  unfold Returns
  rw [parametrized, ← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨w, hw, hy⟩
    obtain ⟨h₁, h₂⟩ := (PartialMapClassifier.pairWith_value L _ _ _ _).mp hw
    rw [lift_fst] at h₁
    have ew : w = lift γ (w ≫ snd _ _) := by
      rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
    have key : w ≫ snd _ _ = y ≫ coprod.inl := hu.hom_ext_cases (w ≫ snd _ _)
      (fun S e y' hy' => by
        have k := congrArg (e ≫ ·) hy
        simp only [← Category.assoc] at k
        rw [ew, comp_lift, hy', carry, lift_inl_casesOn, lift_snd_assoc, cancel_mono] at k
        rw [hy', ← k, Category.assoc])
      (fun S e x' hx' => by
        have k := congrArg (e ≫ ·) hy
        simp only [← Category.assoc] at k
        rw [ew, comp_lift, hx', carry, lift_inr_casesOn] at k
        exact eq_of_degenerate (hv.disjoint _ _ k) _ _)
    rw [h₂, key]
  · intro h
    refine ⟨lift γ (y ≫ coprod.inl), (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_fst, lift_fst], by rw [lift_snd, h]⟩, ?_⟩
    rw [carry, lift_inl_casesOn, lift_snd_assoc]

/-- At the parameter `γ` the carried family continues as `f(γ, -)` does, with the same
parameter. -/
theorem continues_parametrized (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) (γ : T ⟶ Γ) (x : T ⟶ X)
    (p : T ⟶ Γ ⊗ X) : Continues L (parametrized hD f) (lift γ x) p ↔
      ∃ x' : T ⟶ X, lift γ x ≫ f = (x' ≫ coprod.inr) ≫ (L (Y ⨿ X)).defined ∧
        p = lift γ x' := by
  have hu := coprod_isDisjointUnion ρ Y X
  have hv := coprod_isDisjointUnion ρ Y (Γ ⊗ X)
  have := hv.mono_right
  unfold Continues
  rw [parametrized, ← Category.assoc, Partial.map_value hD]
  constructor
  · rintro ⟨w, hw, hy⟩
    obtain ⟨h₁, h₂⟩ := (PartialMapClassifier.pairWith_value L _ _ _ _).mp hw
    rw [lift_fst] at h₁
    have ew : w = lift γ (w ≫ snd _ _) := by
      rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
    have key : w ≫ snd _ _ = (p ≫ snd _ _) ≫ coprod.inr ∧ p ≫ fst _ _ = γ := by
      constructor
      · refine hu.hom_ext_cases (w ≫ snd _ _) (fun S e y' hy' => ?_) (fun S e x' hx' => ?_)
        · have k := congrArg (e ≫ ·) hy
          simp only [← Category.assoc] at k
          rw [ew, comp_lift, hy', carry, lift_inl_casesOn, lift_snd_assoc] at k
          exact eq_of_degenerate (hv.disjoint _ _ k.symm) _ _
        · have k := congrArg (e ≫ ·) hy
          simp only [← Category.assoc] at k
          rw [ew, comp_lift, hx', carry, lift_inr_casesOn, cancel_mono] at k
          rw [hx', ← Category.assoc, ← Category.assoc, k, lift_snd]
      · refine hu.hom_ext_cases (w ≫ snd _ _) (fun S e y' hy' => ?_) (fun S e x' hx' => ?_)
        · have k := congrArg (e ≫ ·) hy
          simp only [← Category.assoc] at k
          rw [ew, comp_lift, hy', carry, lift_inl_casesOn, lift_snd_assoc] at k
          exact eq_of_degenerate (hv.disjoint _ _ k.symm) _ _
        · have k := congrArg (e ≫ ·) hy
          simp only [← Category.assoc] at k
          rw [ew, comp_lift, hx', carry, lift_inr_casesOn, cancel_mono] at k
          rw [← Category.assoc, k, lift_fst]
    refine ⟨p ≫ snd _ _, by rw [h₂, key.1], ?_⟩
    rw [← key.2, ← comp_lift, lift_fst_snd, Category.comp_id]
  · rintro ⟨x', h, rfl⟩
    refine ⟨lift γ (x' ≫ coprod.inr), (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_fst, lift_fst], by rw [lift_snd, h]⟩, ?_⟩
    rw [carry, lift_inr_casesOn]

/-- **Exact returns commute with parameter substitution.** -/
theorem returnsIn_parametrized_substitute {𝒩 : NumeralObject C} (u : Δ ⟶ Γ)
    (f : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj) (n : T ⟶ 𝒩.N) (δ : T ⟶ Δ) (x : T ⟶ X) (y : T ⟶ Y) :
    ReturnsIn L 𝒩 (parametrized hD f) n (lift (δ ≫ u) x) y ↔
      ReturnsIn L 𝒩 (parametrized hD (u ▷ X ≫ f)) n (lift δ x) y := by
  rw [← lift_whiskerRight]
  exact returnsIn_uniform hD (parametrized_substitute hD u f) n (lift δ x) y

end Substitution

end FiniteReturns

end EffectiveDomainTheory
