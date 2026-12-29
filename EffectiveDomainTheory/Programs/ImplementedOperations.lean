import EffectiveDomainTheory.Programs.ComputationalOperations

/-!
# Implemented typed operations (Theorem 39.1(2) and §39.1)

Let `I` be an implemented presentation of the computational signature `compSignature`. Its codes
satisfy the equations of the semantic operations **after interpretation**, at every stage `T`, with
equal domains for the partial operations.

* `runAt_adequate`, `runAt_value`: the **evaluation square** of §39.1 in `ParΣ`. The evaluator is
  defined on names exactly when the program is defined on the values they denote.
* `runAt_specAt`, `evalAt_specAt`: the **evaluation–specialization equation** for the compiler.
* `evalAt_constAt`, `evalAt_constAt_name`: evaluation of a name implemented as constant data denotes
  the original name.
* `evalAt_compAt`, `runAt_kcompAt`: composition of programs.
* `evalAt_lfpAt`, `lfpAt_least`, `evalAt_daggerAt`: the least-solution operators.
* `iter_denotes`, `feedback_denotes`: the codes of iteration and feedback denote the algebra maps of
  Theorems 34.11 and 34.13, so the statements of `PresentedIteration` apply to them.
* `observe_value`: a semidecidable observation is defined exactly at the true values.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic
open Admitted IdealSubmonad CoherentSignature
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind liftingFunctor)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace CompModel

/-! ## Arguments -/

section Arguments

variable {S : Type} {X Y : S → C} {T T' Z : C} {a b : S}

/-- A list of one argument. -/
def args₁ (x : T ⟶ X a) : T ⟶ ctx X [a] := lift (toUnit T) x

/-- A list of two arguments. -/
def args₂ (x : T ⟶ X a) (y : T ⟶ X b) : T ⟶ ctx X [a, b] := lift (lift (toUnit T) y) x

theorem args₁_unary (x : T ⟶ X a) (f : X a ⟶ Z) : args₁ x ≫ unary f = x ≫ f :=
  lift_snd_assoc ..

theorem args₂_binary (x : T ⟶ X a) (y : T ⟶ X b) (f : X a ⊗ X b ⟶ Z) :
    args₂ x y ≫ binary f = lift x y ≫ f := by
  change lift (lift (toUnit T) y) x ≫ lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ f = _
  rw [← Category.assoc, comp_lift, lift_snd, lift_fst_assoc, lift_snd]

theorem args₁_ctxMap (h : ∀ s, X s ⟶ Y s) (x : T ⟶ X a) :
    args₁ x ≫ ctxMap h [a] = args₁ (x ≫ h a) := by
  refine ctx_hom_ext fun t v => ?_
  rw [Category.assoc, ctxMap_proj]
  cases v with
  | zero => exact (lift_snd_assoc ..).trans (lift_snd ..).symm
  | succ v => cases v

theorem args₂_ctxMap (h : ∀ s, X s ⟶ Y s) (x : T ⟶ X a) (y : T ⟶ X b) :
    args₂ x y ≫ ctxMap h [a, b] = args₂ (x ≫ h a) (y ≫ h b) := by
  refine ctx_hom_ext fun t v => ?_
  rw [Category.assoc, ctxMap_proj]
  cases v with
  | zero => exact (lift_snd_assoc ..).trans (lift_snd ..).symm
  | succ v =>
    cases v with
    | zero =>
      simp only [args₂, Var.proj_succ, Var.proj_zero, Category.assoc, lift_fst_assoc,
        lift_snd_assoc, lift_snd]
    | succ v => cases v

theorem comp_args₁ (t : T' ⟶ T) (x : T ⟶ X a) : t ≫ args₁ x = args₁ (t ≫ x) := by
  rw [args₁, comp_lift, comp_toUnit]
  rfl

theorem comp_args₂ (t : T' ⟶ T) (x : T ⟶ X a) (y : T ⟶ X b) :
    t ≫ args₂ x y = args₂ (t ≫ x) (t ≫ y) := by
  rw [args₂, comp_lift, comp_lift, comp_toUnit]
  rfl

end Arguments

variable [Regular C] [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {ι κ : Type} {base : ι → Prop} {M : Data ρ σ κ base}
variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {hD : IsDominance ρ σ}
variable {hb : σ.Factors (Truth.bot ρ)} {𝒩 : NumeralObject C} {hN : Overt ρ σ 𝒩.N}
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable (I : ImplementedPresentation hD L (compModel M L hD hb hN))

/-- The names of a sort. -/
abbrev names (a : CompSort ι κ) : C := I.names a

/-- The interpretation of the names of a sort. -/
abbrev cover (a : CompSort ι κ) : names I a ⟶ carrier M L hD a := I.cover a

variable {a b c : CompSort ι κ} {T T' : C}

/-! ### The codes at names -/

/-- Run a program on a name. -/
def runAt (e : T ⟶ names I (.fn a (.lift b))) (x : T ⟶ names I a) : T ⟶ (L (names I b)).obj :=
  args₂ (X := I.names) e x ≫ I.partialOp (.run a b)

/-- Evaluate a total program on a name. -/
def evalAt (e : T ⟶ names I (.fn a b)) (x : T ⟶ names I a) : T ⟶ names I b :=
  args₂ (X := I.names) e x ≫ I.total (.eval a b)

/-- The name of a pair. -/
def pairAt (x : T ⟶ names I a) (y : T ⟶ names I b) : T ⟶ names I (.prod a b) :=
  args₂ (X := I.names) x y ≫ I.total (.pair a b)

/-- The specialization compiler. -/
def specAt (e : T ⟶ names I (.fn (.prod a b) c)) (x : T ⟶ names I a) : T ⟶ names I (.fn b c) :=
  args₂ (X := I.names) e x ≫ I.total (.spec a b c)

/-- The composition compiler. -/
def compAt (e : T ⟶ names I (.fn a b)) (f : T ⟶ names I (.fn b c)) : T ⟶ names I (.fn a c) :=
  args₂ (X := I.names) e f ≫ I.total (.comp a b c)

/-- The composition compiler for partial programs. -/
def kcompAt (e : T ⟶ names I (.fn a (.lift b))) (f : T ⟶ names I (.fn b (.lift c))) :
    T ⟶ names I (.fn a (.lift c)) :=
  args₂ (X := I.names) e f ≫ I.total (.kcomp a b c)

/-- The constant-data compiler. -/
def constAt (x : T ⟶ names I a) : T ⟶ names I (.fn .one a) :=
  args₁ (X := I.names) x ≫ I.total (.const a)

/-- The code of the least fixed point. -/
def lfpAt (p : Pointed base a) (e : T ⟶ names I (.fn a a)) : T ⟶ names I a :=
  args₁ (X := I.names) e ≫ I.total (.lfp p)

/-- The code of the least-solution operator. -/
def daggerAt (p : Pointed base b) (e : T ⟶ names I (.fn (.prod a b) b)) : T ⟶ names I (.fn a b) :=
  args₁ (X := I.names) e ≫ I.total (.dagger a p)

/-! ### Interpretation of the codes -/

/-- The value of a program at an argument. -/
abbrev value (f : T ⟶ carrier M L hD (.fn a b)) (x : T ⟶ carrier M L hD a) :
    T ⟶ carrier M L hD b :=
  (submonad ρ σ).valueAt (algebra M L hD a) (algebra M L hD b) f x

/-- **The evaluation square** of §39.1, an equation in `ParΣ`. -/
theorem runAt_adequate (e : T ⟶ names I (.fn a (.lift b))) (x : T ⟶ names I a) :
    runAt I e x ≫ (liftingFunctor hD L).map (cover I b) =
      value (b := .lift b) (e ≫ cover I _) (x ≫ cover I a) := by
  have h := I.partial_comm (.run a b)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₂_ctxMap I.cover e x)).trans ?_)
  exact (args₂_binary ..).trans (lift_eval ..)

/-- **The evaluation square, read at values**: the evaluator is defined exactly when the program is,
and its result denotes the value. -/
theorem runAt_value (e : T ⟶ names I (.fn a (.lift b))) (x : T ⟶ names I a)
    (z : T ⟶ carrier M L hD b) :
    value (b := .lift b) (e ≫ cover I _) (x ≫ cover I a) = z ≫ (L (carrier M L hD b)).defined ↔
      ∃ n : T ⟶ names I b, runAt I e x = n ≫ (L (names I b)).defined ∧ n ≫ cover I b = z := by
  rw [← runAt_adequate, lifting_map_value]

theorem evalAt_denotes (e : T ⟶ names I (.fn a b)) (x : T ⟶ names I a) :
    evalAt I e x ≫ cover I b = value (e ≫ cover I _) (x ≫ cover I a) := by
  have h := I.total_comm (.eval a b)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₂_ctxMap I.cover e x)).trans ?_)
  exact (args₂_binary ..).trans (lift_eval ..)

theorem pairAt_denotes (x : T ⟶ names I a) (y : T ⟶ names I b) :
    pairAt I x y ≫ cover I (.prod a b) = lift (x ≫ cover I a) (y ≫ cover I b) := by
  have h := I.total_comm (.pair a b)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₂_ctxMap I.cover x y)).trans ?_)
  exact (args₂_binary ..).trans (Category.comp_id _)

theorem specAt_denotes (e : T ⟶ names I (.fn (.prod a b) c)) (x : T ⟶ names I a) :
    specAt I e x ≫ cover I (.fn b c) = lift (e ≫ cover I _) (x ≫ cover I a) ≫
      Operations.specializationArrow (algebra M L hD a) (algebra M L hD b) (algebra M L hD c) := by
  have h := I.total_comm (.spec a b c)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₂_ctxMap I.cover e x)).trans ?_)
  exact args₂_binary ..

theorem constAt_denotes (x : T ⟶ names I a) : constAt I x ≫ cover I (.fn .one a) =
    (x ≫ cover I a) ≫ (Operations.constantMap (algebra M L hD a)).f.arrow := by
  have h := I.total_comm (.const a)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₁_ctxMap I.cover x)).trans ?_)
  exact args₁_unary ..

/-! ### Specialization and constant data -/

/-- The value of a specialized program. -/
theorem value_specAt (e : T ⟶ names I (.fn (.prod a b) c)) (x : T ⟶ names I a)
    (y : T ⟶ names I b) : value (specAt I e x ≫ cover I _) (y ≫ cover I b) =
      value (e ≫ cover I _) (pairAt I x y ≫ cover I _) := by
  rw [specAt_denotes, pairAt_denotes]
  exact Operations.value_specializationArrow ..

/-- **The evaluation–specialization equation** for partial programs: running the specialized program
at `y` and the original one at the pair `(x, y)` have equal domains and equal denotations. -/
theorem runAt_specAt (e : T ⟶ names I (.fn (.prod a b) (.lift c))) (x : T ⟶ names I a)
    (y : T ⟶ names I b) :
    runAt I (specAt I e x) y ≫ (liftingFunctor hD L).map (cover I c) =
      runAt I e (pairAt I x y) ≫ (liftingFunctor hD L).map (cover I c) := by
  rw [runAt_adequate, runAt_adequate]
  exact value_specAt I e x y

/-- The evaluation–specialization equation for total programs. -/
theorem evalAt_specAt (e : T ⟶ names I (.fn (.prod a b) c)) (x : T ⟶ names I a)
    (y : T ⟶ names I b) : evalAt I (specAt I e x) y ≫ cover I c =
      evalAt I e (pairAt I x y) ≫ cover I c := by
  rw [evalAt_denotes, evalAt_denotes]
  exact value_specAt I e x y

/-- **Constant data**: evaluation of the constant program denotes the original datum. -/
theorem evalAt_constAt (x : T ⟶ names I a) (t : T ⟶ names I .one) :
    evalAt I (constAt I x) t ≫ cover I a = x ≫ cover I a := by
  rw [evalAt_denotes, constAt_denotes]
  exact Operations.value_constantMap (X := algebra M L hD a) _ _

/-- **A name as constant data** (§39.1). Let the parameter sort `k` be a name object `C`, as a
discrete algebra. Evaluation of the program compiled from a presented name denotes that name, as an
element of `C` itself. -/
theorem evalAt_constAt_name {k : κ} (x : T ⟶ names I (.par k)) (n : T ⟶ M.param k)
    (hx : x ≫ cover I (.par k) = n) (t : T ⟶ names I .one) :
    evalAt I (constAt I x) t ≫ cover I (.par k) = n := (evalAt_constAt I x t).trans hx

/-! ### Composition -/

/-- The composition compiler: `(g ∘ f) x` and `g (f x)` have the same denotation. -/
theorem evalAt_compAt (e : T ⟶ names I (.fn a b)) (f : T ⟶ names I (.fn b c))
    (x : T ⟶ names I a) :
    evalAt I (compAt I e f) x ≫ cover I c = evalAt I f (evalAt I e x) ≫ cover I c := by
  rw [evalAt_denotes, evalAt_denotes, evalAt_denotes]
  have h := I.total_comm (.comp a b c)
  have k : compAt I e f ≫ cover I (.fn a c) = lift (e ≫ cover I _) (f ≫ cover I _) ≫
      (Operations.composition (algebra M L hD a) (algebra M L hD b)
        (algebra M L hD c)).f.arrow := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (args₂_ctxMap I.cover e f)).trans ?_)
    exact args₂_binary ..
  rw [k]
  exact Operations.value_composition ..

/-- The composition compiler for partial programs, with exact domains. -/
theorem runAt_kcompAt (e : T ⟶ names I (.fn a (.lift b))) (f : T ⟶ names I (.fn b (.lift c)))
    (x : T ⟶ names I a) (z : T ⟶ carrier M L hD c) :
    runAt I (kcompAt I e f) x ≫ (liftingFunctor hD L).map (cover I c) =
        z ≫ (L (carrier M L hD c)).defined ↔
      ∃ n : T ⟶ names I b, runAt I e x = n ≫ (L (names I b)).defined ∧
        runAt I f n ≫ (liftingFunctor hD L).map (cover I c) =
          z ≫ (L (carrier M L hD c)).defined := by
  have h := I.total_comm (.kcomp a b c)
  have k : kcompAt I e f ≫ cover I (.fn a (.lift c)) = lift (e ≫ cover I _) (f ≫ cover I _) ≫
      (Operations.kleisliComposition L hD (algebra M L hD a) (algebra M L hD b)
        (algebra M L hD c)).f.arrow := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (args₂_ctxMap I.cover e f)).trans ?_)
    exact args₂_binary ..
  rw [runAt_adequate, k]
  refine (Operations.value_kleisliComposition hD (X := algebra M L hD a) (Y := algebra M L hD b)
    (Z := algebra M L hD c) _ _ _ z).trans ?_
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨n, hn, rfl⟩ := (runAt_value I e x y).mp hy
    exact ⟨n, hn, (runAt_adequate I f n).trans hz⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨n ≫ cover I b, (runAt_value I e x _).mpr ⟨n, hn, rfl⟩,
      (runAt_adequate I f n).symm.trans hz⟩

/-! ### Least solutions, iteration and feedback -/

theorem lfpAt_denotes (p : Pointed base a) (e : T ⟶ names I (.fn a a)) :
    lfpAt I p e ≫ cover I a =
      (e ≫ cover I _) ≫ AlgebraRecursion.lfpArrow (point M L hD hb p) hN := by
  have h := I.total_comm (.lfp p)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₁_ctxMap I.cover e)).trans ?_)
  exact args₁_unary ..

/-- The code of the least fixed point solves the equation, after interpretation. -/
theorem evalAt_lfpAt (p : Pointed base a) (e : T ⟶ names I (.fn a a)) :
    evalAt I e (lfpAt I p e) ≫ cover I a = lfpAt I p e ≫ cover I a := by
  rw [evalAt_denotes, lfpAt_denotes]
  exact AlgebraRecursion.lfp_fixed _ hN _

/-- It denotes the least solution. -/
theorem lfpAt_least (p : Pointed base a) (e : T ⟶ names I (.fn a a)) (x : T ⟶ carrier M L hD a)
    (hx : (algebra M L hD a).A.relates (value (e ≫ cover I _) x) x) :
    (algebra M L hD a).A.relates (lfpAt I p e ≫ cover I a) x := by
  rw [lfpAt_denotes]
  exact AlgebraRecursion.lfp_least _ hN _ x hx

/-- The code of the least-solution operator: `F (x, F† x)` and `F† x` have the same denotation. -/
theorem evalAt_daggerAt (p : Pointed base b) (e : T ⟶ names I (.fn (.prod a b) b))
    (x : T ⟶ names I a) :
    evalAt I e (pairAt I x (evalAt I (daggerAt I p e) x)) ≫ cover I b =
      evalAt I (daggerAt I p e) x ≫ cover I b := by
  have h := I.total_comm (.dagger a p)
  have k : daggerAt I p e ≫ cover I (.fn a b) = (e ≫ cover I _) ≫
      (Operations.daggerMap hN (algebra M L hD a) (point M L hD hb p)).f.arrow := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (args₁_ctxMap I.cover e)).trans ?_)
    exact args₁_unary ..
  rw [evalAt_denotes, pairAt_denotes, evalAt_denotes, k]
  exact Operations.value_daggerMap_fixed hN _ _ _

/-- The code of iteration. -/
def iterCode (a b : CompSort ι κ) :
    names I (.fn a (.lift (.sum b a))) ⟶ names I (.fn a (.lift b)) :=
  args₁ (X := I.names) (𝟙 (names I (.fn a (.lift (.sum b a))))) ≫ I.total (.iter a b)

/-- **The code of iteration denotes the iteration map of Theorem 34.11.** -/
theorem iter_denotes (a b : CompSort ι κ) :
    Denotes (cover I (.fn a (.lift (.sum b a)))) (cover I (.fn a (.lift b))) (iterCode I a b)
      (AlgebraIteration.iterationMap L hD (algebra M L hD a) (algebra M L hD b) hb hN).f.arrow := by
  have h := I.total_comm (.iter a b)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₁_ctxMap I.cover _)).trans ?_)
  exact (args₁_unary ..).trans (congrArg (· ≫ _) (Category.id_comp _))

/-- The code of feedback. -/
def feedbackCode (a b c : CompSort ι κ) :
    names I (.fn (.sum a c) (.lift (.sum b c))) ⟶ names I (.fn a (.lift b)) :=
  args₁ (X := I.names) (𝟙 (names I (.fn (.sum a c) (.lift (.sum b c))))) ≫
    I.total (.feedback a b c)

/-- **The code of feedback denotes the trace map of Theorem 34.13.** -/
theorem feedback_denotes (a b c : CompSort ι κ) :
    Denotes (cover I (.fn (.sum a c) (.lift (.sum b c)))) (cover I (.fn a (.lift b)))
      (feedbackCode I a b c) (AlgebraTrace.traceMorphism L hD hb hN (algebra M L hD a)
        (algebra M L hD b) (algebra M L hD c)).f.arrow := by
  have h := I.total_comm (.feedback a b c)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (args₁_ctxMap I.cover _)).trans ?_)
  exact (args₁_unary ..).trans (congrArg (· ≫ _) (Category.id_comp _))

/-! ### Semidecidable observations -/

/-- **Observations**: testing the observation named by `e` at `x` is defined exactly when the
observed value is true. -/
theorem observe_value (e : T ⟶ names I (.fn a .sig)) (x : T ⟶ names I a) :
    (∃ n : T ⟶ names I .one, args₂ (X := I.names) e x ≫ I.partialOp (.observe a) =
        n ≫ (L (names I .one)).defined) ↔
      (Operations.trueValues ρ σ).Factors (value (b := .sig) (e ≫ cover I _) (x ≫ cover I a)) := by
  have h := I.partial_comm (.observe a)
  have k : (args₂ (X := I.names) e x ≫ I.partialOp (.observe a)) ≫
      (liftingFunctor hD L).map (cover I .one) =
        value (b := .sig) (e ≫ cover I _) (x ≫ cover I a) ≫ Operations.test L := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (args₂_ctxMap I.cover e x)).trans ?_)
    refine (args₂_binary ..).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact lift_eval ..
  refine Iff.trans ?_ (Operations.test_value L _ (toUnit T))
  rw [← k]
  refine Iff.trans ?_ (lifting_map_value hD L (cover I .one) _ (toUnit T)).symm
  exact exists_congr fun n => ⟨fun h => ⟨h, toUnit_unique _ _⟩, fun h => h.1⟩

end CompModel

end EffectiveDomainTheory
