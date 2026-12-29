import EffectiveDomainTheory.Foundations.ListObjects
import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraElgot
import EffectiveDomainTheory.PartialFunctions.Recursion.DiscreteFeedback

/-!
# The algebra of partial maps between discrete objects (§36, the guarded term for finite returns)

For objects `X` and `Y` of the topos with their discrete algebra structures, let
`M = [X, L_Σ Y]_Σ` (`FiniteReturns.partialMaps`).

* **Its carrier is `(L_Σ Y)^X`** (`FiniteReturns.partialMapsIso`): every arrow `T ⊗ X → L_Σ Y` is
  the family of values of a unique `T`-element of `M` (`FiniteReturns.exists_partialMap`,
  `FiniteReturns.partialMap_ext`).
* **It is ordered by extension** with equal values on the smaller domain
  (`FiniteReturns.partialMaps_relates`), with the undefined map as its least element
  (`FiniteReturns.partialMaps_least`).
* **Sequential suprema are unions** (`FiniteReturns.isChainSup_partialMaps_iff`): the supremum of an
  increasing sequence `a_n` has the value `y` at `x` exactly when, locally, some `a_n` has.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ X Y : C}

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-- Every arrow out of an algebra with the discrete order is an algebra map. -/
theorem exists_hom_of_discrete {A B : D.Algebra}
    (hA : ∀ ⦃T : C⦄ (a b : T ⟶ A.A.carrier), A.A.relates a b → a = b)
    (g : A.A.carrier ⟶ B.A.carrier) : ∃ f : A ⟶ B, f.f.arrow = g := by
  let f : A.A ⟶ B.A := OmegaFunctor.ofArrow g fun T a b h => by
    rw [hA a b h]
    exact B.A.refl _
  refine ⟨⟨f, (D.preservesSup_iff f).mpr fun T I z => ?_⟩, rfl⟩
  have key : ∀ ⦃U : C⦄ (e : U ⟶ T) (p : U ⟶ A.A.carrier), D.Mem A.A p (e ≫ I) →
      p = e ≫ I ≫ A.a.arrow := fun U e p hp => by
    rw [← Category.assoc]
    exact hA _ _ (D.le_sup A hp)
  constructor
  · intro h U e p hp
    rw [key e p hp, Category.assoc, Category.assoc]
    exact B.A.reindex e h
  · intro h
    obtain ⟨U, e, he, p, hp⟩ := Ideal.inhabited A.A (I ≫ (D.locus A.A).arrow)
    have hp : D.Mem A.A p (e ≫ I) := by
      rw [IdealSubmonad.Mem, Category.assoc]
      exact hp
    have k := h e p hp
    rw [key e p hp, Category.assoc, Category.assoc] at k
    exact B.A.reflect e k

end IdealSubmonad

open Admitted Partial AlgebraIteration DiscreteFeedback

namespace FiniteReturns

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)

/-! ## The supremum of a sequence of values -/

/-- The supremum of an increasing sequence of values in `L_Σ Y` is the value of a term. -/
theorem isChainSup_value_iff {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)
    {b : 𝒩.N ⊗ Γ ⟶ (L Y).obj} {d : Γ ⟶ (L Y).obj}
    (h : 𝒩.IsIncreasing ((algebraMonad hD L).obj (disc ρ σ Y)).A b)
    (hd : 𝒩.IsChainSup ((algebraMonad hD L).obj (disc ρ σ Y)).A b d) (y : Γ ⟶ Y) :
    d = y ≫ (L Y).defined ↔ Locally Γ (fun S e => ∃ n : S ⟶ 𝒩.N,
      lift n e ≫ b = (e ≫ y) ≫ (L Y).defined) := by
  constructor
  · intro hy
    have hs : d = NumeralObject.algebraSup hN h :=
      hd.unique ((submonad ρ σ).algebra_separated _) (NumeralObject.algebraSup_isChainSup hN h)
    rw [hs] at hy
    obtain ⟨⟨S, e, he, y', hy'⟩, -⟩ :=
      (algebraMonad_a_value hD L (disc ρ σ Y) (NumeralObject.admittedChain hN h) y).mp hy
    have hy₀ : y' ≫ (L Y).defined = (e ≫ y) ≫ (L Y).defined := by
      have k := (submonad ρ σ).le_sup ((algebraMonad hD L).obj (disc ρ σ Y)) hy'
      have k' := (relates_iff_extLE hD _ _).mp k (𝟙 S) y' (Category.id_comp _)
      rw [Category.id_comp, Category.assoc] at k'
      rw [← k', Category.assoc]
      exact congrArg (e ≫ ·) hy
    rw [NumeralObject.mem_admittedChain] at hy'
    obtain ⟨V, c, hc, n, hn⟩ := hy'
    refine ⟨V, c ≫ e, inferInstance, n, ?_⟩
    have k := (relates_iff_extLE hD _ _).mp hn (𝟙 V) (c ≫ y')
      ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
    refine (Category.id_comp _).symm.trans (k.trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) hy₀).trans ?_)
    simp only [Category.assoc]
  · rintro ⟨S, e, he, n, hn⟩
    have k := (hd e (e ≫ d)).mp (OmegaCat.refl _ _) (𝟙 S) n
    rw [Category.id_comp, Category.id_comp] at k
    have k' := (relates_iff_extLE hD _ _).mp k (𝟙 S) (e ≫ y) (by rw [Category.id_comp, hn])
    rw [Category.id_comp, Category.assoc] at k'
    exact (cancel_epi e).mp k'

/-! ## The algebra `[X, L_Σ Y]_Σ` -/

/-- **`M = [X, L_Σ Y]_Σ`** for the discrete algebra structures. -/
abbrev partialMaps (X Y : C) : (submonad ρ σ).Algebra := solutions L hD (disc ρ σ X) (disc ρ σ Y)

variable {L}

/-- The value `a(x)`. -/
abbrev valueOf (a : T ⟶ (partialMaps L hD X Y).A.carrier) (x : T ⟶ X) : T ⟶ (L Y).obj :=
  (submonad ρ σ).valueAt (disc ρ σ X) ((algebraMonad hD L).obj (disc ρ σ Y)) a x

theorem comp_valueOf (e : S ⟶ T) (a : T ⟶ (partialMaps L hD X Y).A.carrier) (x : T ⟶ X) :
    e ≫ valueOf hD a x = valueOf hD (e ≫ a) (e ≫ x) := (submonad ρ σ).comp_valueAt _ _ e a x

/-- **`M` is ordered by extension**, with equal values on the smaller domain. -/
theorem partialMaps_relates (a b : T ⟶ (partialMaps L hD X Y).A.carrier) :
    (partialMaps L hD X Y).A.relates a b ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X) (y : S ⟶ Y),
      valueOf hD (e ≫ a) x = y ≫ (L Y).defined → valueOf hD (e ≫ b) x = y ≫ (L Y).defined := by
  refine ((submonad ρ σ).pointwise_iff _ _ a b).trans ?_
  constructor
  · intro h S e x y hy
    have k := (relates_iff_extLE hD _ _).mp (h e x) (𝟙 S) y (by rw [Category.id_comp]; exact hy)
    rwa [Category.id_comp] at k
  · intro h S e x
    refine (relates_iff_extLE hD _ _).mpr fun U c y hy => ?_
    rw [IdealSubmonad.comp_valueAt, ← Category.assoc] at hy ⊢
    exact h (c ≫ e) (c ≫ x) y hy

/-- An element of `M` is determined by its values. -/
theorem partialMap_ext {a b : T ⟶ (partialMaps L hD X Y).A.carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), valueOf hD (e ≫ a) x = valueOf hD (e ≫ b) x) :
    a = b :=
  (submonad ρ σ).algebra_separated (partialMaps L hD X Y)
    ((partialMaps_relates hD a b).mpr fun S e x y hy => by rwa [← h])
    ((partialMaps_relates hD b a).mpr fun S e x y hy => by rwa [h])

/-- Every family of partial maps is a family of elements of `M`. -/
theorem exists_partialMap (g : T ⊗ X ⟶ (L Y).obj) :
    ∃ a : T ⟶ (partialMaps L hD X Y).A.carrier, ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X),
      valueOf hD (e ≫ a) x = lift e x ≫ g := by
  obtain ⟨f, hf⟩ := (submonad ρ σ).exists_hom_of_discrete
    (A := (submonad ρ σ).productAlgebra (disc ρ σ T) (disc ρ σ X))
    (B := (algebraMonad hD L).obj (disc ρ σ Y)) (fun S a b h => by
      obtain ⟨h₁, h₂⟩ := (OmegaCat.product_relates a b).mp h
      exact CartesianMonoidalCategory.hom_ext _ _ ((OmegaCat.discrete_relates ..).mp h₁)
        ((OmegaCat.discrete_relates ..).mp h₂)) g
  refine ⟨((submonad ρ σ).curry (hasProducts σ) f).f.arrow, fun S e x => ?_⟩
  exact ((submonad ρ σ).value_curry (hasProducts σ) f e x).trans (congrArg (lift e x ≫ ·) hf)

variable (L) in
/-- **The carrier of `M` is `(L_Σ Y)^X`.** -/
def partialMapsIso (X Y : C) : (partialMaps L hD X Y).A.carrier ≅ (ihom X).obj (L Y).obj where
  hom := FunctionValue.lam (valueOf hD (snd _ _) (fst _ _))
  inv := (exists_partialMap hD (FunctionValue.app (fst ((ihom X).obj (L Y).obj) X)
    (snd _ _))).choose
  hom_inv_id := partialMap_ext hD fun S e x => by
    rw [← Category.assoc, (exists_partialMap hD (FunctionValue.app (fst ((ihom X).obj (L Y).obj) X)
      (snd _ _))).choose_spec, FunctionValue.comp_app, lift_fst, lift_snd, FunctionValue.app_lam,
      comp_valueOf, lift_fst, lift_snd, Category.comp_id]
  inv_hom_id := FunctionValue.app_ext fun S e x => by
    rw [← Category.assoc, FunctionValue.app_lam, comp_valueOf, lift_fst, lift_snd,
      (exists_partialMap hD (FunctionValue.app (fst ((ihom X).obj (L Y).obj) X)
        (snd _ _))).choose_spec, FunctionValue.comp_app, lift_fst, lift_snd, Category.comp_id]

theorem app_partialMapsIso (a : T ⟶ (partialMaps L hD X Y).A.carrier) (x : T ⟶ X) :
    FunctionValue.app (a ≫ (partialMapsIso L hD X Y).hom) x = valueOf hD a x := by
  rw [partialMapsIso, FunctionValue.app_lam, comp_valueOf, lift_fst, lift_snd]

/-- **The least element is the undefined map.** -/
theorem partialMaps_least (hb : σ.Factors (Truth.bot ρ)) :
    ∃ b : 𝟙_ C ⟶ (partialMaps L hD X Y).A.carrier,
      (∀ ⦃T : C⦄ (a : T ⟶ (partialMaps L hD X Y).A.carrier),
        (partialMaps L hD X Y).A.relates (toUnit T ≫ b) a) ∧
      ∀ ⦃T : C⦄ (x : T ⟶ X), valueOf hD (toUnit T ≫ b) x = toUnit T ≫ undefined L hD hb Y :=
  ⟨undefinedName L hD (disc ρ σ X) (disc ρ σ Y) hb,
    (undefinedPoint L hD (disc ρ σ X) (disc ρ σ Y) hb).le,
    fun T x => value_undefinedName L hD (disc ρ σ X) (disc ρ σ Y) hb (toUnit T) x⟩

/-! ## Sequential suprema are unions -/

variable {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)

include hN in
/-- The values at `x` of an increasing sequence have the value of the supremum as supremum. -/
theorem isChainSup_valueOf {a : 𝒩.N ⊗ Γ ⟶ (partialMaps L hD X Y).A.carrier}
    {d : Γ ⟶ (partialMaps L hD X Y).A.carrier} (h : 𝒩.IsIncreasing (partialMaps L hD X Y).A a)
    (hd : 𝒩.IsChainSup (partialMaps L hD X Y).A a d) (x : Γ ⟶ X) :
    𝒩.IsIncreasing ((algebraMonad hD L).obj (disc ρ σ Y)).A (valueOf hD a (snd _ _ ≫ x)) ∧
      𝒩.IsChainSup ((algebraMonad hD L).obj (disc ρ σ Y)).A (valueOf hD a (snd _ _ ≫ x))
        (valueOf hD d x) := by
  have e₁ : ∀ {S : C} (e : S ⟶ Γ) (n : S ⟶ 𝒩.N),
      lift n e ≫ valueOf hD a (snd _ _ ≫ x) = valueOf hD (lift n e ≫ a) (e ≫ x) :=
    fun e n => by rw [comp_valueOf, lift_snd_assoc]
  constructor
  · intro S n e
    refine (iff_of_eq (congrArg₂ (OmegaCat.relates _) (e₁ e n) (e₁ e _))).mpr ?_
    have k := ((submonad ρ σ).pointwise_iff _ _ _ _).mp (h n e) (𝟙 S) (e ≫ x)
    rwa [Category.id_comp, Category.id_comp] at k
  · have hs : d = NumeralObject.algebraSup hN h :=
      hd.unique ((submonad ρ σ).algebra_separated _) (NumeralObject.algebraSup_isChainSup hN h)
    intro S γ z
    have hv : γ ≫ valueOf hD d x = lift (γ ≫ NumeralObject.admittedChain hN h) (γ ≫ x) ≫
        (submonad ρ σ).pointwiseValue (disc ρ σ X) ((algebraMonad hD L).obj (disc ρ σ Y)) := by
      rw [comp_valueOf, hs, NumeralObject.algebraSup, ← Category.assoc]
      exact (submonad ρ σ).value_functionSup _ _ _ _
    refine (iff_of_eq (congrArg (OmegaCat.relates _ · z) hv)).trans
      (((submonad ρ σ).pointwiseValue_le _ _ _ _ _).trans ?_)
    constructor
    · intro k U e n
      refine (iff_of_eq (congrArg (OmegaCat.relates _ · _) ((e₁ (e ≫ γ) n).trans
        (congrArg (valueOf hD _) (Category.assoc e γ x))))).mpr (k e _ ?_)
      rw [← Category.assoc, NumeralObject.mem_admittedChain]
      exact Locally.here ⟨n, by simpa only [Category.id_comp] using OmegaCat.refl _ _⟩
    · intro k U e f hf
      rw [← Category.assoc, NumeralObject.mem_admittedChain] at hf
      obtain ⟨V, c, hc, n, hn⟩ := hf
      refine OmegaCat.reflect _ c ?_
      have k₁ := ((submonad ρ σ).pointwise_iff _ _ _ _).mp hn (𝟙 V) (c ≫ e ≫ γ ≫ x)
      have k₂ := k (c ≫ e) n
      have k₂ := (iff_of_eq (congrArg (OmegaCat.relates _ · _) (e₁ ((c ≫ e) ≫ γ) n))).mp k₂
      rw [Category.id_comp, Category.id_comp] at k₁
      rw [IdealSubmonad.comp_valueAt]
      simp only [Category.assoc] at k₁ k₂ ⊢
      exact OmegaCat.trans _ k₁ k₂

include hN in
/-- **Sequential suprema in `M` are unions.** -/
theorem isChainSup_partialMaps_iff {a : 𝒩.N ⊗ Γ ⟶ (partialMaps L hD X Y).A.carrier}
    {d : Γ ⟶ (partialMaps L hD X Y).A.carrier} (h : 𝒩.IsIncreasing (partialMaps L hD X Y).A a)
    (hd : 𝒩.IsChainSup (partialMaps L hD X Y).A a d) (x : Γ ⟶ X) (y : Γ ⟶ Y) :
    valueOf hD d x = y ≫ (L Y).defined ↔ Locally Γ (fun S e => ∃ n : S ⟶ 𝒩.N,
      valueOf hD (lift n e ≫ a) (e ≫ x) = (e ≫ y) ≫ (L Y).defined) := by
  obtain ⟨h₁, h₂⟩ := isChainSup_valueOf hD hN h hd x
  refine (isChainSup_value_iff L hD hN h₁ h₂ y).trans ?_
  have e₁ : ∀ {S : C} (e : S ⟶ Γ) (n : S ⟶ 𝒩.N),
      lift n e ≫ valueOf hD a (snd _ _ ≫ x) = valueOf hD (lift n e ≫ a) (e ≫ x) :=
    fun e n => by rw [comp_valueOf, lift_snd_assoc]
  exact iff_of_eq (congrArg (Locally Γ) (funext fun S => funext fun e => propext
    (exists_congr fun n => iff_of_eq (congrArg (· = _) (e₁ e n)))))

end FiniteReturns

end EffectiveDomainTheory
