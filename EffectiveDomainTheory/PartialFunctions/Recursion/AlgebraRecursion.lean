import EffectiveDomainTheory.PartialFunctions.Recursion.PointedRecursion
import EffectiveDomainTheory.DomainTheory.SubmonadExponentials
import EffectiveDomainTheory.DomainTheory.EffectiveLimits
import EffectiveDomainTheory.DomainTheory.RoundedPoints
import EffectiveDomainTheory.DomainTheory.LiftedAlgebras

/-!
# Recursion in computational algebras (§34.2, Proposition 34.8)

Let `A` be a pointed algebra of `JΣ` and let `N` be overt. The powers `fⁿ(⊥)` of `f ∈ [A, A]Σ`
form an increasing sequence (`powers`), whose lower ideal is admitted, so its supremum exists:
`lfp_A(f) = ⋁ₙ fⁿ(⊥)` (`lfpArrow`, `lfpArrow_isChainSup`).

* **Least solution.** `lfp_A(f)` is the least solution of `f(a) = a`, at every generalized element
  (`lfpArrow_isLeast`, `lfp_fixed`, `lfp_least`).
* **`lfp_A : [A, A]Σ → A` is an algebra morphism** (`lfp`). For an admitted ideal `I` of
  `[A, A]Σ` put `g = ⋁ I` and `y = ⋁_{h ∈ I} lfp_A(h)`. Directedness gives
  `f(lfp_A(h)) ≤ k(lfp_A(k)) = lfp_A(k) ≤ y` for `f, h ≤ k ∈ I`, so `f(y) ≤ y` for every `f ∈ I`.
  The supremum `g` is pointwise, so `g(y) ≤ y`, and leastness gives `lfp_A(g) ≤ y`
  (`lfp_preservesSup`).
* **Strict intertwining**: `k(lfp_A(f)) = lfp_B(g)` when `k ⊥ = ⊥` and `k f = g k`
  (`lfp_natural`, `dagger_simulation`).
* **Parameterized Conway iteration.** For `F : X × A → A` put `F† = lfp_A ∘ Λ(F)` (`dagger`). It
  is the least solution of `F(x, a) = a` (`dagger_isLeast`), and it is a Conway operator on
  pointed algebras (`PointedAlgebra.conway`), which gives a trace (`PointedAlgebra.trace`).
* **Comparison.** The comparison `K : EDcpoΣ(E) → AΣ` of Theorem 18.1 preserves products
  (`pointProductIso`) and least elements (`comparisonPoint`), and it carries the operator of
  Theorems 34.2 and 34.4 to this one: `K(F†) = (K F)†` (`comparison_dagger`).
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
variable {S T Γ : C} {𝒩 : NumeralObject C}

namespace AlgebraRecursion

open Admitted IdealSubmonad

/-- A least element of an algebra, as a global point of its carrier. -/
structure LeastPoint (A : (submonad ρ σ).Algebra) where
  /-- The point `⊥`. -/
  point : 𝟙_ C ⟶ A.A.carrier
  /-- `⊥ ≤ a` for every generalized element `a`. -/
  le : ∀ ⦃T : C⦄ (a : T ⟶ A.A.carrier), A.A.relates (toUnit T ≫ point) a

variable {A B X Y : (submonad ρ σ).Algebra}

/-- Algebra morphisms preserve the suprema of increasing sequences. -/
theorem preservesChainSup (hN : Overt ρ σ 𝒩.N) (f : A ⟶ B) : 𝒩.PreservesChainSup f.f := by
  intro Γ a s ha hs
  have h : s = NumeralObject.algebraSup hN ha :=
    hs.unique ((submonad ρ σ).algebra_separated A) (NumeralObject.algebraSup_isChainSup hN ha)
  rw [h, NumeralObject.algebraSup_map hN f ha]
  exact NumeralObject.algebraSup_isChainSup hN (ha.map f.f)

/-! ## The operator `lfp_A` -/

section Lfp

variable (b : LeastPoint A)

variable (𝒩) in
/-- The powers `(n, f) ↦ fⁿ(⊥)`. -/
def powers : 𝒩.N ⊗ ((submonad ρ σ).functionObject A A).carrier ⟶ A.A.carrier :=
  𝒩.iterate (P := (submonad ρ σ).functionObject A A) (Q := A.A)
    ((submonad ρ σ).eval A A).f b.point

/-- `f⁰(⊥) = ⊥`. -/
theorem powers_zero (f : T ⟶ ((submonad ρ σ).functionObject A A).carrier) :
    lift (𝒩.zeroAt T) f ≫ powers 𝒩 b = toUnit T ≫ b.point :=
  NumeralObject.iterate_zero _

/-- `fⁿ⁺¹(⊥) = f(fⁿ(⊥))`. -/
theorem powers_succ (n : T ⟶ 𝒩.N) (f : T ⟶ ((submonad ρ σ).functionObject A A).carrier) :
    lift (n ≫ 𝒩.succ) f ≫ powers 𝒩 b =
      (submonad ρ σ).valueAt A A f (lift n f ≫ powers 𝒩 b) :=
  (NumeralObject.iterate_succ _ _).trans (lift_eval (submonad ρ σ) A A f _)

theorem powers_increasing : 𝒩.IsIncreasing A.A (powers 𝒩 b) :=
  NumeralObject.iterate_increasing b.le

variable (hN : Overt ρ σ 𝒩.N)

/-- `lfp_A(f) = ⋁ₙ fⁿ(⊥)`, as an arrow of carriers. -/
def lfpArrow : ((submonad ρ σ).functionObject A A).carrier ⟶ A.A.carrier :=
  NumeralObject.algebraSup hN (powers_increasing b)

theorem lfpArrow_isChainSup : 𝒩.IsChainSup A.A (powers 𝒩 b) (lfpArrow b hN) :=
  NumeralObject.algebraSup_isChainSup hN (powers_increasing b)

/-- **`lfp_A` selects the least solution.** -/
theorem lfpArrow_isLeast :
    IsLeastSolution (P := (submonad ρ σ).functionObject A A) (Q := A.A)
      ((submonad ρ σ).eval A A).f (lfpArrow b hN) :=
  NumeralObject.isLeastSolution_of_isChainSup ((submonad ρ σ).algebra_separated A) b.le
    (preservesChainSup hN ((submonad ρ σ).eval A A)) (lfpArrow_isChainSup b hN)

/-- The fixed-point equation `f(lfp_A(f)) = lfp_A(f)`. -/
theorem lfp_fixed (f : T ⟶ ((submonad ρ σ).functionObject A A).carrier) :
    (submonad ρ σ).valueAt A A f (f ≫ lfpArrow b hN) = f ≫ lfpArrow b hN :=
  (lift_eval (submonad ρ σ) A A f _).symm.trans ((lfpArrow_isLeast b hN).fixed f)

/-- Leastness: `lfp_A(f) ≤ a` when `f(a) ≤ a`. -/
theorem lfp_least (f : T ⟶ ((submonad ρ σ).functionObject A A).carrier) (a : T ⟶ A.A.carrier)
    (h : A.A.relates ((submonad ρ σ).valueAt A A f a) a) :
    A.A.relates (f ≫ lfpArrow b hN) a :=
  (lfpArrow_isLeast b hN).least f a (by rw [lift_eval]; exact h)

/-- `lfp_A` is monotone, by induction on its iterates. -/
def lfpFunctor : (submonad ρ σ).functionObject A A ⟶ A.A := (lfpArrow_isLeast b hN).functor

@[simp] theorem lfpFunctor_arrow : (lfpFunctor b hN).arrow = lfpArrow b hN := rfl

/-- The algebra equation for `lfp_A`: it preserves the suprema of admitted ideals. -/
theorem lfp_preservesSup : (submonad ρ σ).map (lfpFunctor b hN) ≫ A.a =
    ((submonad ρ σ).functionAlgebra A A).a ≫ lfpFunctor b hN := by
  refine ((submonad ρ σ).preservesSup_iff (X := (submonad ρ σ).functionAlgebra A A) (Y := A)
    (lfpFunctor b hN)).mpr fun T I z => ⟨fun h U e p hp => ?_, fun h => ?_⟩
  · -- `h ≤ g` gives `lfp h ≤ lfp g`
    refine A.A.trans ((lfpFunctor b hN).map_rel
      ((submonad ρ σ).le_sup ((submonad ρ σ).functionAlgebra A A) hp)) ?_
    have h' := A.A.reindex e h
    simpa only [Category.assoc] using h'
  · -- `y = ⋁_{h ∈ I} lfp h`
    let M : T ⟶ ((submonad ρ σ).obj A.A).carrier :=
      I ≫ ((submonad ρ σ).map (lfpFunctor b hN)).arrow
    let y : T ⟶ A.A.carrier := M ≫ A.a.arrow
    have hy : A.A.relates y z := by
      have k := ((submonad ρ σ).push_sup_le A (lfpFunctor b hN) I z).mpr h
      rwa [← Category.assoc] at k
    refine A.A.trans ?_ hy
    rw [← Category.assoc]
    refine lfp_least b hN _ y ?_
    -- `g(y) ≤ y`, because the supremum `g` is pointwise
    rw [(submonad ρ σ).value_functionSup A A I y]
    refine ((submonad ρ σ).pointwiseValue_le A A I y y).mpr fun U e f hf => ?_
    -- `f(y) ≤ y`, because `f` preserves the supremum `y`
    have ey : e ≫ y = (e ≫ M) ≫ A.a.arrow := (Category.assoc _ _ _).symm
    rw [ey]
    refine ((submonad ρ σ).evaluate_sup_le A A (e ≫ M) f _).mpr fun V d p hp => ?_
    rw [← Category.assoc, ← Category.assoc, (submonad ρ σ).mem_map] at hp
    obtain ⟨W, c, hc, q, hq, hpq⟩ := hp
    -- directedness of `I`: an upper bound `k ∈ I` of `f` and `q`
    have hf' : Ideal.Mem ((submonad ρ σ).functionObject A A) (c ≫ d ≫ f) ((c ≫ d ≫ e ≫ I) ≫
        ((submonad ρ σ).locus ((submonad ρ σ).functionObject A A)).arrow) := by
      have k := (submonad ρ σ).mem_reindex hf (c ≫ d)
      simp only [IdealSubmonad.Mem, Category.assoc] at k ⊢
      exact k
    have hq' : Ideal.Mem ((submonad ρ σ).functionObject A A) q ((c ≫ d ≫ e ≫ I) ≫
        ((submonad ρ σ).locus ((submonad ρ σ).functionObject A A)).arrow) := by
      simp only [IdealSubmonad.Mem, Category.assoc] at hq ⊢
      exact hq
    obtain ⟨W', c', hc', k, hk, hfk, hqk⟩ := Ideal.directed _ hf' hq'
    refine A.A.reflect (c' ≫ c) ?_
    have step₁ : A.A.relates ((c' ≫ c) ≫ (submonad ρ σ).valueAt A A (d ≫ f) p)
        ((submonad ρ σ).valueAt A A k (k ≫ lfpArrow b hN)) := by
      rw [comp_valueAt]
      refine (submonad ρ σ).value_relates A A ?_ ?_
      · simpa only [Category.assoc] using hfk
      · have h₁ := A.A.reindex c' hpq
        have h₂ := (lfpFunctor b hN).map_rel hqk
        rw [Category.assoc]
        refine A.A.trans h₁ ?_
        rw [← Category.assoc]
        exact h₂
    refine A.A.trans step₁ ?_
    rw [lfp_fixed]
    -- `lfp k ≤ y`
    have hk' : (submonad ρ σ).Mem A.A (k ≫ (lfpFunctor b hN).arrow)
        ((c' ≫ c ≫ d ≫ e ≫ I) ≫ ((submonad ρ σ).map (lfpFunctor b hN)).arrow) := by
      refine (submonad ρ σ).mem_map_of_mem (lfpFunctor b hN) ?_
      simpa only [IdealSubmonad.Mem, Category.assoc] using hk
    have hle := (submonad ρ σ).le_sup A hk'
    simpa only [M, Category.assoc, lfpFunctor_arrow] using hle

/-- **Proposition 34.8: `lfp_A : [A, A]Σ → A` is an algebra morphism.** -/
def lfp : (submonad ρ σ).functionAlgebra A A ⟶ A where
  f := lfpFunctor b hN
  h := lfp_preservesSup b hN

@[simp] theorem lfp_f_arrow : (lfp b hN).f.arrow = lfpArrow b hN := rfl

/-- **Strict intertwining**: if `k ⊥ = ⊥` and `k(f(a)) = g(k(a))` then `k(lfp_A(f)) = lfp_B(g)`, in
every context. -/
theorem lfp_natural {b' : LeastPoint B} (k : A ⟶ B) (hk : b.point ≫ k.f.arrow = b'.point)
    {f : T ⟶ ((submonad ρ σ).functionObject A A).carrier}
    {g : T ⟶ ((submonad ρ σ).functionObject B B).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.A.carrier),
      (submonad ρ σ).valueAt A A (e ≫ f) a ≫ k.f.arrow =
        (submonad ρ σ).valueAt B B (e ≫ g) (a ≫ k.f.arrow)) :
    (f ≫ lfpArrow b hN) ≫ k.f.arrow = g ≫ lfpArrow b' hN := by
  -- the iterates correspond, by induction
  have seq : (𝒩.N ◁ f ≫ powers 𝒩 b) ≫ k.f.arrow = 𝒩.N ◁ g ≫ powers 𝒩 b' := by
    refine hom_ext_lift fun S n e => ?_
    have key := 𝒩.induction (equalizerSubobject ((𝒩.N ◁ f ≫ powers 𝒩 b) ≫ k.f.arrow)
      (𝒩.N ◁ g ≫ powers 𝒩 b')) (fun S e => ?_) (fun S n e ih => ?_) n e
    · exact (equalizerSubobject_factors_iff _ _ _).mp key
    · rw [equalizerSubobject_factors_iff, ← Category.assoc, ← Category.assoc, lift_whiskerLeft,
        powers_zero, Category.assoc, hk, ← Category.assoc, lift_whiskerLeft, powers_zero]
    · rw [equalizerSubobject_factors_iff, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft] at ih ⊢
      rw [powers_succ, powers_succ, h, ih]
  have h₁ := preservesChainSup hN k (NumeralObject.IsIncreasing.substitute (powers_increasing b) f)
    ((lfpArrow_isChainSup b hN).substitute f)
  rw [seq] at h₁
  exact h₁.unique ((submonad ρ σ).algebra_separated B) ((lfpArrow_isChainSup b' hN).substitute g)

end Lfp

/-! ## Parameterized iteration -/

section Dagger

variable (hN : Overt ρ σ 𝒩.N)

/-- **Parameterized iteration** `F† = lfp_A ∘ Λ(F) : X → A` of `F : X × A → A`. -/
def dagger (F : (submonad ρ σ).productAlgebra X A ⟶ A) (b : LeastPoint A) : X ⟶ A :=
  curry (hasProducts σ) F ≫ lfp b hN

/-- The underlying arrow of `F†`. -/
abbrev daggerArrow (F : (submonad ρ σ).productAlgebra X A ⟶ A) (b : LeastPoint A) :
    X.A.carrier ⟶ A.A.carrier := (dagger hN F b).f.arrow

/-- **`F†` is the least solution** of `F(x, a) = a`. -/
theorem dagger_isLeast (F : (submonad ρ σ).productAlgebra X A ⟶ A) (b : LeastPoint A) :
    IsLeastSolution (P := X.A) (Q := A.A) F.f (daggerArrow hN F b) :=
  (lfpArrow_isLeast b hN).param (curry (hasProducts σ) F).f fun _ x z =>
    ((lift_eval (submonad ρ σ) A A _ z).trans (value_curry (hasProducts σ) F x z)).symm

/-- `F†(x) = ⋁ₙ aₙ(x)` for the iterates `a₀ = ⊥`, `aₙ₊₁(x) = F(x, aₙ(x))`. -/
theorem dagger_isChainSup (F : (submonad ρ σ).productAlgebra X A ⟶ A) (b : LeastPoint A) :
    𝒩.IsChainSup A.A (𝒩.iterate (P := X.A) (Q := A.A) F.f b.point) (daggerArrow hN F b) := by
  have h := (lfpArrow_isChainSup b hN).substitute (curry (hasProducts σ) F).f.arrow
  have e : 𝒩.N ◁ (curry (hasProducts σ) F).f.arrow ≫ powers 𝒩 b =
      𝒩.iterate (P := X.A) (Q := A.A) F.f b.point :=
    NumeralObject.iterate_param (curry (hasProducts σ) F).f fun T x z =>
      ((lift_eval (submonad ρ σ) A A _ z).trans (value_curry (hasProducts σ) F x z)).symm
  rw [e] at h
  exact h

/-- An algebra morphism whose underlying arrow is a least solution is `F†`. -/
theorem eq_dagger (F : (submonad ρ σ).productAlgebra X A ⟶ A) (b : LeastPoint A) {g : X ⟶ A}
    (hg : IsLeastSolution (P := X.A) (Q := A.A) F.f g.f.arrow) : g = dagger hN F b :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext
    (hg.unique ((submonad ρ σ).algebra_separated A) (dagger_isLeast hN F b)))

/-- The map `h × id`. -/
abbrev mapLeft (h : Y ⟶ X) (A : (submonad ρ σ).Algebra) :
    (submonad ρ σ).productAlgebra Y A ⟶ (submonad ρ σ).productAlgebra X A :=
  (submonad ρ σ).productLift ((submonad ρ σ).productFirst Y A ≫ h)
    ((submonad ρ σ).productSecond Y A)

/-- The fixed-point equation `F ∘ ⟨id, F†⟩ = F†`. -/
theorem dagger_fixed (F : (submonad ρ σ).productAlgebra X A ⟶ A) (b : LeastPoint A) :
    (submonad ρ σ).productLift (𝟙 X) (dagger hN F b) ≫ F = dagger hN F b := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  have h := (dagger_isLeast hN F b).fixed (𝟙 _)
  rw [Category.id_comp] at h
  exact h

/-- **The parameter equation** `(F ∘ (h × id))† = F† ∘ h`. -/
theorem dagger_param (h : Y ⟶ X) (F : (submonad ρ σ).productAlgebra X A ⟶ A)
    (b : LeastPoint A) : dagger hN (mapLeft h A ≫ F) b = h ≫ dagger hN F b := by
  refine (eq_dagger hN _ b ((dagger_isLeast hN F b).param h.f fun T y z => ?_)).symm
  change lift y z ≫ lift (fst _ _ ≫ h.f.arrow) (snd _ _) ≫ F.f.arrow = _
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

/-- **Strict simulation**: if `k ⊥ = ⊥` and `k(F(x, a)) = G(x, k(a))` then `k ∘ F† = G†`. -/
theorem dagger_simulation {F : (submonad ρ σ).productAlgebra X A ⟶ A}
    {G : (submonad ρ σ).productAlgebra X B ⟶ B} (b : LeastPoint A) (b' : LeastPoint B)
    (k : A ⟶ B) (hk : b.point ≫ k.f.arrow = b'.point)
    (h : F ≫ k = (submonad ρ σ).productLift ((submonad ρ σ).productFirst X A)
      ((submonad ρ σ).productSecond X A ≫ k) ≫ G) :
    dagger hN F b ≫ k = dagger hN G b' := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  refine (NumeralObject.isChainSup_simulation (P := X.A) (Q := A.A) (Q' := B.A) (F := F.f)
    (H := G.f) k.f b.le hk (preservesChainSup hN k) (fun T x d => ?_)
    (dagger_isChainSup hN F b)).unique ((submonad ρ σ).algebra_separated B)
      (dagger_isChainSup hN G b')
  have h' := congrArg (fun m : (submonad ρ σ).productAlgebra X A ⟶ B => lift x d ≫ m.f.arrow) h
  refine (Category.assoc _ _ _).trans (h'.trans ?_)
  change lift x d ≫ lift (fst _ _) (snd _ _ ≫ k.f.arrow) ≫ G.f.arrow = _
  rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]

/-- **Dinaturality**: `(g ∘ ⟨π_X, f⟩)† = g ∘ ⟨id_X, (f ∘ ⟨π_X, g⟩)†⟩`. -/
theorem dagger_dinatural (b : LeastPoint A) (b' : LeastPoint B)
    (f : (submonad ρ σ).productAlgebra X A ⟶ B) (g : (submonad ρ σ).productAlgebra X B ⟶ A) :
    dagger hN ((submonad ρ σ).productLift ((submonad ρ σ).productFirst X A) f ≫ g) b =
      (submonad ρ σ).productLift (𝟙 X)
        (dagger hN ((submonad ρ σ).productLift ((submonad ρ σ).productFirst X B) g ≫ f) b') ≫
          g := by
  have hc : ∀ {A B : (submonad ρ σ).Algebra} (f : (submonad ρ σ).productAlgebra X A ⟶ B)
      (g : (submonad ρ σ).productAlgebra X B ⟶ A) ⦃T : C⦄
      (x : T ⟶ X.A.carrier) (d : T ⟶ A.A.carrier),
      lift x d ≫ ((submonad ρ σ).productLift ((submonad ρ σ).productFirst X A) f ≫ g).f.arrow =
        lift x (lift x d ≫ f.f.arrow) ≫ g.f.arrow := by
    intro A B f g T x d
    change lift x d ≫ lift (fst _ _) f.f.arrow ≫ g.f.arrow = _
    rw [← Category.assoc, comp_lift, lift_fst]
  have h := IsLeastSolution.dinatural (P := X.A) (Q := A.A) (R := B.A) (f := f.f) (g := g.f)
    ((submonad ρ σ).algebra_separated A) (hc f g) (hc g f) (dagger_isLeast hN _ b)
    (dagger_isLeast hN _ b') (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  exact Monad.Algebra.Hom.ext (OmegaFunctor.ext h)

/-- **The double-dagger equation**: `(h†)† = (h ∘ (id_X × Δ_A))†`. -/
theorem dagger_dagger (b : LeastPoint A)
    (h : (submonad ρ σ).productAlgebra ((submonad ρ σ).productAlgebra X A) A ⟶ A) :
    dagger hN (dagger hN h b) b =
      dagger hN ((submonad ρ σ).productLift (𝟙 _) ((submonad ρ σ).productSecond X A) ≫ h) b := by
  have h' := IsLeastSolution.diagonal (P := X.A) (Q := A.A) (h := h.f)
    (k := ((submonad ρ σ).productLift (𝟙 _) ((submonad ρ σ).productSecond X A) ≫ h).f)
    ((submonad ρ σ).algebra_separated A) (fun T x d => by
      change lift x d ≫ lift (𝟙 _) (snd _ _) ≫ h.f.arrow = _
      rw [← Category.assoc, comp_lift, lift_snd, Category.comp_id])
    (dagger_isLeast hN h b) (dagger_isLeast hN (dagger hN h b) b)
    (dagger_isLeast hN _ b) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h'
  exact Monad.Algebra.Hom.ext (OmegaFunctor.ext h')

end Dagger

/-- The one-point algebra is pointed. -/
def terminalPoint : LeastPoint (submonad ρ σ).terminalAlgebra where
  point := 𝟙 _
  le _ _ := OmegaCat.unitCategory_relates ..

/-- Products of pointed algebras are pointed, with `⊥ = (⊥, ⊥)`. -/
def productPoint (a : LeastPoint A) (b : LeastPoint B) :
    LeastPoint ((submonad ρ σ).productAlgebra A B) where
  point := lift a.point b.point
  le T x := (OmegaCat.product_relates ..).mpr ⟨by
    rw [Category.assoc, lift_fst]
    exact a.le _, by
    rw [Category.assoc, lift_snd]
    exact b.le _⟩

end AlgebraRecursion

open AlgebraRecursion Admitted IdealSubmonad

/-! ## The category of pointed algebras -/

/-- A pointed computational algebra. -/
structure PointedAlgebra (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) where
  /-- The underlying algebra. -/
  obj : (submonad ρ σ).Algebra
  /-- Its least element. -/
  bottom : LeastPoint obj

namespace PointedAlgebra

/-- The full subcategory of pointed algebras. Arrows need not preserve `⊥`. -/
instance : Category (PointedAlgebra ρ σ) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp {X Y Z} f g := (show X.obj ⟶ Y.obj from f) ≫ (show Y.obj ⟶ Z.obj from g)
  id_comp {X Y} f := Category.id_comp (show X.obj ⟶ Y.obj from f)
  comp_id {X Y} f := Category.comp_id (show X.obj ⟶ Y.obj from f)
  assoc {W X Y Z} f g h := Category.assoc (show W.obj ⟶ X.obj from f)
    (show X.obj ⟶ Y.obj from g) (show Y.obj ⟶ Z.obj from h)

/-- The one-point algebra. -/
abbrev one : PointedAlgebra ρ σ := ⟨(submonad ρ σ).terminalAlgebra, terminalPoint⟩

def oneIsTerminal : IsTerminal (one : PointedAlgebra ρ σ) :=
  IsTerminal.ofUniqueHom (fun X => (submonad ρ σ).terminalIsTerminal.from X.obj) fun _ _ =>
    (submonad ρ σ).terminalIsTerminal.hom_ext _ _

/-- The product of pointed algebras. -/
abbrev mul (X Y : PointedAlgebra ρ σ) : PointedAlgebra ρ σ :=
  ⟨(submonad ρ σ).productAlgebra X.obj Y.obj, productPoint X.bottom Y.bottom⟩

abbrev mulFst (X Y : PointedAlgebra ρ σ) : mul X Y ⟶ X := (submonad ρ σ).productFirst X.obj Y.obj

abbrev mulSnd (X Y : PointedAlgebra ρ σ) : mul X Y ⟶ Y := (submonad ρ σ).productSecond X.obj Y.obj

def mulIsLimit (X Y : PointedAlgebra ρ σ) : IsLimit (BinaryFan.mk (mulFst X Y) (mulSnd X Y)) :=
  BinaryFan.IsLimit.mk _
    (fun f g => ((submonad ρ σ).productLift f g : _ ⟶ (submonad ρ σ).productAlgebra X.obj Y.obj))
    (fun f g => (submonad ρ σ).productLift_first f g)
    (fun f g => (submonad ρ σ).productLift_second f g)
    (fun f g _ h₁ h₂ => (submonad ρ σ).product_hom_ext
      (h₁.trans ((submonad ρ σ).productLift_first f g).symm)
      (h₂.trans ((submonad ρ σ).productLift_second f g).symm))

/-- The finite products of pointed algebras. -/
instance cartesian : CartesianMonoidalCategory (PointedAlgebra ρ σ) :=
  .ofChosenFiniteProducts ⟨asEmptyCone one, oneIsTerminal⟩
    (fun X Y => ⟨BinaryFan.mk (mulFst X Y) (mulSnd X Y), mulIsLimit X Y⟩)

/-- `h × id` is the map `(y, a) ↦ (h(y), a)`. -/
theorem whiskerRight_eq {X Y : PointedAlgebra ρ σ} (h : Y ⟶ X) (A : PointedAlgebra ρ σ) :
    h ▷ A = (mapLeft h A.obj : (submonad ρ σ).productAlgebra Y.obj A.obj ⟶
      (submonad ρ σ).productAlgebra X.obj A.obj) := by
  change h ▷ A = lift (fst Y A ≫ h) (snd Y A)
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, lift_fst]
  · rw [whiskerRight_snd, lift_snd]

/-- The symmetry of the cartesian product. -/
instance braided : BraidedCategory (PointedAlgebra ρ σ) := .ofCartesianMonoidalCategory

/-- **Proposition 34.8: parameterized Conway iteration on pointed algebras.** -/
def conway (hN : Overt ρ σ 𝒩.N) : ConwayOperator (PointedAlgebra ρ σ) where
  dagger {X A} F := dagger hN (X := X.obj) (A := A.obj) F A.bottom
  fixed {X A} F := dagger_fixed hN (X := X.obj) (A := A.obj) F A.bottom
  param {X Y A} h F := by
    rw [whiskerRight_eq]
    exact dagger_param hN (X := X.obj) (Y := Y.obj) (A := A.obj) h F A.bottom
  dinatural {X A B} f g :=
    dagger_dinatural hN (X := X.obj) (A := A.obj) (B := B.obj) A.bottom B.bottom f g
  diagonal {X A} h := dagger_dagger hN (X := X.obj) (A := A.obj) A.bottom h

/-- The trace on pointed algebras with their cartesian product. -/
def trace (hN : Overt ρ σ 𝒩.N) : SymmetricTrace (PointedAlgebra ρ σ) := (conway hN).trace

end PointedAlgebra

/-! ## The semantic comparison -/

namespace AlgebraRecursion

open ObservedDcpo Partial

variable (hD : IsDominance ρ σ) (X D : ObservedDcpo ρ σ)

/-- `K(D × E) → K D × K E`. -/
def pointPairing : (pointAlgebra hD).obj (ObservedDcpo.prod X D) ⟶
    (submonad ρ σ).productAlgebra ((pointAlgebra hD).obj X) ((pointAlgebra hD).obj D) :=
  (submonad ρ σ).productLift ((pointAlgebra hD).map (prodFst X D))
    ((pointAlgebra hD).map (prodSnd X D))

/-- The effective point `(x, d)` of `X × D`. -/
def pairPoints : (pts X : C) ⊗ (pts D : C) ⟶ (pts (ObservedDcpo.prod X D) : C) :=
  (pts (ObservedDcpo.prod X D)).factorThru _ (pairPoint_factors hD (fst _ _) (snd _ _))

theorem lift_pairPoints (x : T ⟶ (pts X : C)) (d : T ⟶ (pts D : C)) :
    lift x d ≫ pairPoints hD X D ≫ (pts (ObservedDcpo.prod X D)).arrow =
      lift (x ≫ (pts X).arrow) (d ≫ (pts D).arrow) := by
  rw [pairPoints, Subobject.factorThru_arrow]
  change lift x d ≫ lift (fst _ _ ≫ (pts X).arrow) (snd _ _ ≫ (pts D).arrow) = _
  rw [comp_lift, lift_fst_assoc, lift_snd_assoc]

/-- The comparison preserves products, with their orders. -/
def pointProductOrderIso : ((pointAlgebra hD).obj (ObservedDcpo.prod X D)).A ≅
    ((pointAlgebra hD).obj X).A.product ((pointAlgebra hD).obj D).A where
  hom := (pointPairing hD X D).f
  inv := OmegaFunctor.ofArrow (pairPoints hD X D)
    fun T (x y : T ⟶ (pts X : C) ⊗ (pts D : C)) h => by
    obtain ⟨h₁, h₂⟩ := (OmegaCat.product_relates ..).mp h
    have ex : ∀ z : T ⟶ (pts X : C) ⊗ (pts D : C), (z ≫ pairPoints hD X D) ≫
        (pts (ObservedDcpo.prod X D)).arrow =
          lift ((z ≫ fst _ _) ≫ (pts X).arrow) ((z ≫ snd _ _) ≫ (pts D).arrow) := by
      intro z
      rw [← lift_pairPoints hD X D, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc]
    have k : (ObservedDcpo.prod X D).dcpo.A.relates
        ((x ≫ pairPoints hD X D) ≫ (pts (ObservedDcpo.prod X D)).arrow)
        ((y ≫ pairPoints hD X D) ≫ (pts (ObservedDcpo.prod X D)).arrow) := by
      rw [ex x, ex y]
      refine (OmegaCat.product_relates ..).mpr ⟨?_, ?_⟩
      · rw [lift_fst, lift_fst]
        exact (OmegaCat.induced_relates _ _ _ _).mp h₁
      · rw [lift_snd, lift_snd]
        exact (OmegaCat.induced_relates _ _ _ _).mp h₂
    exact (OmegaCat.induced_relates _ _ _ _).mpr k
  hom_inv_id := OmegaFunctor.ext (by
    apply (cancel_mono (pts (ObservedDcpo.prod X D)).arrow).mp
    change (lift (pointsFunctor.map (prodFst X D)) (pointsFunctor.map (prodSnd X D)) ≫
      pairPoints hD X D) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, lift_pairPoints, pointsFunctor_map_arrow, pointsFunctor_map_arrow,
      Category.id_comp]
    change lift ((pts (ObservedDcpo.prod X D)).arrow ≫ fst _ _)
      ((pts (ObservedDcpo.prod X D)).arrow ≫ snd _ _) = _
    rw [← comp_lift, lift_fst_snd]
    exact Category.comp_id _)
  inv_hom_id := OmegaFunctor.ext (by
    change pairPoints hD X D ≫
      lift (pointsFunctor.map (prodFst X D)) (pointsFunctor.map (prodSnd X D)) = 𝟙 _
    have e := lift_pairPoints hD X D (fst _ _) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at e
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply (cancel_mono (pts X).arrow).mp
      rw [Category.assoc, pointsFunctor_map_arrow, ← Category.assoc, e]
      exact lift_fst _ _
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply (cancel_mono (pts D).arrow).mp
      rw [Category.assoc, pointsFunctor_map_arrow, ← Category.assoc, e]
      exact lift_snd _ _)

/-- **The comparison preserves products**: `K(X × D) ≅ K X × K D`. -/
def pointProductIso : (pointAlgebra hD).obj (ObservedDcpo.prod X D) ≅
    (submonad ρ σ).productAlgebra ((pointAlgebra hD).obj X) ((pointAlgebra hD).obj D) :=
  (submonad ρ σ).algebraIsoOfIso (pointProductOrderIso hD X D)

theorem pointProductIso_hom : (pointProductIso hD X D).hom = pointPairing hD X D :=
  Monad.Algebra.Hom.ext rfl

variable {X D}

include hD in
/-- The least element of an effectively pointed dcpo is an effective point. -/
theorem point_factors (hb : HasEffectiveBottom D) : (pts D).Factors hb.point := by
  have h := (pointsTerminalIsTerminal (ρ := ρ) (σ := σ) hD).from (𝟙_ C)
  have e : hb.point = (h ≫ pointsFunctor.map hb.bot) ≫ (pts D).arrow := by
    rw [Category.assoc, pointsFunctor_map_arrow, ← Category.assoc]
    have u : h ≫ (pts (ObservedDcpo.terminal (ρ := ρ) (σ := σ))).arrow = 𝟙 _ :=
      Subsingleton.elim (α := 𝟙_ C ⟶ 𝟙_ C) _ _
    rw [u, Category.id_comp]
  rw [e]
  exact Subobject.factors_comp_arrow _

/-- The least element of `K D`. -/
def comparisonPoint (hb : HasEffectiveBottom D) : LeastPoint ((pointAlgebra hD).obj D) where
  point := (pts D).factorThru hb.point (point_factors hD hb)
  le T x := by
    have e : (toUnit T ≫ (pts D).factorThru hb.point (point_factors hD hb)) ≫ (pts D).arrow =
        toUnit T ≫ hb.point := by
      rw [Category.assoc, Subobject.factorThru_arrow]
    have k : D.dcpo.A.relates
        ((toUnit T ≫ (pts D).factorThru hb.point (point_factors hD hb)) ≫ (pts D).arrow)
        ((x : T ⟶ (pts D : C)) ≫ (pts D).arrow) := by
      rw [e]
      exact hb.bot_le _
    exact (OmegaCat.induced_relates _ _ _ _).mpr k

/-- The map `K F`, read on `K X × K D`. -/
def comparisonMap (F : ObservedDcpo.prod X D ⟶ D) :
    (submonad ρ σ).productAlgebra ((pointAlgebra hD).obj X) ((pointAlgebra hD).obj D) ⟶
      (pointAlgebra hD).obj D :=
  (pointProductIso hD X D).inv ≫ (pointAlgebra hD).map F

theorem comparisonMap_value (F : ObservedDcpo.prod X D ⟶ D) (x : T ⟶ (pts X : C))
    (d : T ⟶ (pts D : C)) : (lift x d ≫ (comparisonMap hD F).f.arrow) ≫ (pts D).arrow =
      lift (x ≫ (pts X).arrow) (d ≫ (pts D).arrow) ≫ arr F := by
  change (lift x d ≫ pairPoints hD X D ≫ pointsFunctor.map F) ≫ _ = _
  rw [Category.assoc, Category.assoc, pointsFunctor_map_arrow, ← lift_pairPoints hD X D,
    Category.assoc, Category.assoc]

variable (hN : Overt ρ σ 𝒩.N)

/-- **Proposition 34.8, last clause.** Under the semantic comparison, the parameterized iteration
of algebras is the operator of Theorems 34.2 and 34.4: `K(F†) = (K F)†`. -/
theorem comparison_dagger (F : ObservedDcpo.prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    (pointAlgebra hD).map (ObservedDcpo.dagger hN F hb) =
      dagger hN (comparisonMap hD F) (comparisonPoint hD hb) := by
  have hl := ObservedDcpo.dagger_isLeast hN F hb
  have ev : ∀ ⦃T : C⦄ (x : T ⟶ (pts X : C)),
      (x ≫ pointsFunctor.map (ObservedDcpo.dagger hN F hb)) ≫ (pts D).arrow =
        (x ≫ (pts X).arrow) ≫ arr (ObservedDcpo.dagger hN F hb) := fun T x => by
    rw [Category.assoc, pointsFunctor_map_arrow, Category.assoc]
  refine eq_dagger hN _ _ ⟨fun T x => ?_, fun T x z hz => ?_⟩
  · apply (cancel_mono (pts D).arrow).mp
    refine (comparisonMap_value hD F _ _).trans ?_
    refine (congrArg (fun d => lift (x ≫ (pts X).arrow) d ≫ arr F) (ev x)).trans ?_
    exact (hl.fixed _).trans (ev x).symm
  · refine (OmegaCat.induced_relates _ _ _ _).mpr ?_
    have hz' := (OmegaCat.induced_relates _ _ _ _).mp hz
    have hz'' : D.dcpo.A.relates (lift (x ≫ (pts X).arrow) (z ≫ (pts D).arrow) ≫ arr F)
        (z ≫ (pts D).arrow) := by
      rw [← comparisonMap_value hD F]
      exact hz'
    have k := hl.least _ _ hz''
    rw [← ev x] at k
    exact k

end AlgebraRecursion

end EffectiveDomainTheory
