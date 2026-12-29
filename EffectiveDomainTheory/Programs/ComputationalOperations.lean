import EffectiveDomainTheory.Programs.PresentedIteration
import EffectiveDomainTheory.PartialFunctions.DiscreteDecisions
import EffectiveDomainTheory.DomainTheory.AdmittedUniversal

/-!
# The typed computational operations (Theorem 39.1(2) and §39.1)

The operations of a computational signature, as morphisms of `JΣ`-algebras on the actual function
objects.

* `Operations.composition`, `kleisliComposition`, `specialization`, `constantMap`, `daggerMap`:
  typed composition, **typed specialization**, constant data and the least-solution operator. The
  lemmas `value_*` are their evaluation equations; `value_specialization` is the
  **evaluation–specialization equation**.
* `IdealSubmonad.discreteAlgebra`: a name object `C` as a **discrete algebra**. Every ideal of a
  discrete poset is principal (`discrete_principal`), so the structure is canonical
  (`discrete_structure_unique`), and every arrow out of `C` is an algebra map (`discreteDesc`).
* `Operations.test`: the semidecidable observation `Σ ⇀ 1`, defined exactly on the true values.
* `evaluator_value`, `specialization_code`, `constant_code`: the same operations on names (§39.1).
* `CompSort`, `compSignature`, `compModel`: the computational signature with typed evaluation,
  composition, specialization, observations, least solutions, Elgot iteration and feedback, and its
  semantic model over any family of domains and parameter objects.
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

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Discrete algebras -/

namespace IdealSubmonad

open OmegaCat

variable (D : IdealSubmonad ρ) (N : C) {Γ T : C}

/-- The supremum of a selected ideal of a discrete poset is its unique member. -/
def discreteSup : D.obj (discrete ρ N) ⟶ discrete ρ N :=
  D.incl (discrete ρ N) ≫ DiscreteDcpo.supHom ρ N

/-- The member of a selected ideal of a discrete poset. -/
theorem mem_discreteSup (I : Γ ⟶ (D.obj (discrete ρ N)).carrier) :
    D.Mem (discrete ρ N) (I ≫ (D.discreteSup N).arrow) I := by
  have h := DiscreteDcpo.sup_mem (I ≫ (D.locus (discrete ρ N)).arrow)
  rwa [Category.assoc] at h

theorem discreteSup_adjoint :
    OmegaFunctor.IsAdjoint (D.discreteSup N) (D.unit (discrete ρ N)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I y
  refine (discrete_relates ..).trans ((D.relates_iff ..).trans ?_).symm
  constructor
  · intro h
    have k := h (𝟙 T) (I ≫ (D.discreteSup N).arrow) (by
      rw [Category.id_comp]; exact D.mem_discreteSup N I)
    rw [Category.id_comp, D.mem_unit, discrete_relates] at k
    exact k
  · intro h U e a ha
    rw [← Category.assoc, D.mem_unit, discrete_relates, ← h, ← Category.assoc]
    exact DiscreteDcpo.eq_of_mem ha (D.mem_discreteSup N (e ≫ I))

/-- **A name object as a discrete algebra.** -/
def discreteAlgebra : D.Algebra :=
  D.algebraOfSup (D.discreteSup N) (DiscreteDcpo.discrete_separated ρ N) (D.discreteSup_adjoint N)

@[simp] theorem discreteAlgebra_A : (D.discreteAlgebra N).A = discrete ρ N := rfl

/-- **Every selected ideal of a discrete poset is principal.** -/
theorem discrete_principal (I : Γ ⟶ (D.obj (discrete ρ N)).carrier) :
    (I ≫ (D.discreteSup N).arrow) ≫ (D.unit (discrete ρ N)).arrow = I := by
  refine D.ext fun U e a => ?_
  rw [← Category.assoc, D.mem_unit, discrete_relates, ← Category.assoc]
  have h := D.mem_discreteSup N (e ≫ I)
  exact ⟨fun k => k ▸ h, fun k => DiscreteDcpo.eq_of_mem k h⟩

theorem discreteSup_unit : D.discreteSup N ≫ D.unit (discrete ρ N) = 𝟙 _ := by
  refine OmegaFunctor.ext ?_
  have h := D.discrete_principal N (𝟙 _)
  rwa [Category.id_comp] at h

/-- The algebra structure on a discrete poset is canonical. -/
theorem discrete_structure_unique (a : D.obj (discrete ρ N) ⟶ discrete ρ N)
    (h : D.unit (discrete ρ N) ≫ a = 𝟙 _) : a = D.discreteSup N := by
  rw [← Category.id_comp a, ← D.discreteSup_unit N, Category.assoc, h, Category.comp_id]

variable {N}

/-- Every arrow out of a name object is an algebra map from the discrete algebra. -/
def discreteDesc {X : D.Algebra} (g : N ⟶ X.A.carrier) : D.discreteAlgebra N ⟶ X where
  f := OmegaFunctor.ofArrow g fun T x y h => by
    rw [(discrete_relates ..).mp h]
    exact X.A.refl _
  h := by
    let f : discrete ρ N ⟶ X.A := OmegaFunctor.ofArrow g fun T x y h => by
      rw [(discrete_relates ..).mp h]
      exact X.A.refl _
    change D.map f ≫ X.a = D.discreteSup N ≫ f
    have hn : f ≫ D.unit X.A = D.unit (discrete ρ N) ≫ D.map f := D.monad.η.naturality f
    have hu : D.unit X.A ≫ X.a = 𝟙 _ := X.unit
    rw [← Category.id_comp (D.map f), ← D.discreteSup_unit N, Category.assoc, Category.assoc,
      ← Category.assoc (D.unit _), ← hn, Category.assoc, hu, Category.comp_id]

@[simp] theorem discreteDesc_arrow {X : D.Algebra} (g : N ⟶ X.A.carrier) :
    (D.discreteDesc g).f.arrow = g := rfl

end IdealSubmonad

/-! ## Typed operations -/

open Admitted IdealSubmonad
open Partial (algebraMonad)

namespace Operations

open PartialMapClassifier (bind bind_value unit_bind liftingFunctor)
open AlgebraLift AlgebraRecursion FiniteReturns

variable {T : C} {X Y Z A : (submonad ρ σ).Algebra}

set_option quotPrecheck false in
/-- The function object `[X, Y]Σ`. -/
local notation "⟦" X ", " Y "⟧" => (submonad ρ σ).functionAlgebra X Y

set_option quotPrecheck false in
/-- The product of algebras. -/
local notation:70 X:71 " ⊠ " Y:71 => (submonad ρ σ).productAlgebra X Y

/-- `((f, g), x) ↦ f x`. -/
def firstValue (X Y Z : (submonad ρ σ).Algebra) : ((⟦X, Y⟧ ⊠ Z) ⊠ X) ⟶ Y :=
  (submonad ρ σ).productLift ((submonad ρ σ).productFirst _ X ≫ (submonad ρ σ).productFirst _ _)
    ((submonad ρ σ).productSecond _ X) ≫ (submonad ρ σ).eval X Y

theorem lift_firstValue (f : T ⟶ ⟦X, Y⟧.A.carrier) (g : T ⟶ Z.A.carrier) (x : T ⟶ X.A.carrier) :
    lift (lift f g) x ≫ (firstValue X Y Z).f.arrow = (submonad ρ σ).valueAt X Y f x := by
  change lift (lift f g) x ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ _ = _
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_fst, lift_snd, lift_eval]

/-- **Typed composition** `[X, Y]Σ × [Y, Z]Σ → [X, Z]Σ`. -/
def composition (X Y Z : (submonad ρ σ).Algebra) : (⟦X, Y⟧ ⊠ ⟦Y, Z⟧) ⟶ ⟦X, Z⟧ :=
  curry (hasProducts σ) ((submonad ρ σ).productLift ((submonad ρ σ).productFirst _ X ≫
    (submonad ρ σ).productSecond _ _) (firstValue X Y ⟦Y, Z⟧) ≫ (submonad ρ σ).eval Y Z)

/-- `(g ∘ f) x = g (f x)`. -/
theorem value_composition (f : T ⟶ ⟦X, Y⟧.A.carrier) (g : T ⟶ ⟦Y, Z⟧.A.carrier)
    (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt X Z (lift f g ≫ (composition X Y Z).f.arrow) x =
      (submonad ρ σ).valueAt Y Z g ((submonad ρ σ).valueAt X Y f x) := by
  refine (value_curry (hasProducts σ) (B := ⟦X, Y⟧ ⊠ ⟦Y, Z⟧) _ (lift f g) x).trans ?_
  change lift (lift f g) x ≫ lift (fst _ _ ≫ snd _ _) (firstValue X Y ⟦Y, Z⟧).f.arrow ≫ _ = _
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, lift_firstValue, lift_eval]

/-- **Typed specialization** `[X × Y, Z]Σ × X → [Y, Z]Σ`: curry evaluation with one argument held
fixed. -/
def specialization (X Y Z : (submonad ρ σ).Algebra) : (⟦X ⊠ Y, Z⟧ ⊠ X) ⟶ ⟦Y, Z⟧ :=
  curry (hasProducts σ) ((submonad ρ σ).productLift
    ((submonad ρ σ).productFirst _ Y ≫ (submonad ρ σ).productFirst _ _)
    ((submonad ρ σ).productLift ((submonad ρ σ).productFirst _ Y ≫
      (submonad ρ σ).productSecond _ _) ((submonad ρ σ).productSecond _ Y)) ≫
      (submonad ρ σ).eval (X ⊠ Y) Z)

/-- **The evaluation–specialization equation** `(spec(h, a)) b = h (a, b)`. -/
theorem value_specialization (h : T ⟶ ⟦X ⊠ Y, Z⟧.A.carrier) (a : T ⟶ X.A.carrier)
    (b : T ⟶ Y.A.carrier) :
    (submonad ρ σ).valueAt Y Z (lift h a ≫ (specialization X Y Z).f.arrow) b =
      (submonad ρ σ).valueAt (X ⊠ Y) Z h (lift a b) := by
  refine (value_curry (hasProducts σ) (B := ⟦X ⊠ Y, Z⟧ ⊠ X) _ (lift h a) b).trans ?_
  change lift (lift h a) b ≫ lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ _ = _
  rw [← Category.assoc, comp_lift, comp_lift, lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd,
    lift_snd, lift_eval]

/-- The carrier map of typed specialization. -/
def specializationArrow (X Y Z : (submonad ρ σ).Algebra) :
    ⟦X ⊠ Y, Z⟧.A.carrier ⊗ X.A.carrier ⟶ ⟦Y, Z⟧.A.carrier := (specialization X Y Z).f.arrow

theorem value_specializationArrow (h : T ⟶ ⟦X ⊠ Y, Z⟧.A.carrier) (a : T ⟶ X.A.carrier)
    (b : T ⟶ Y.A.carrier) :
    (submonad ρ σ).valueAt Y Z (lift h a ≫ specializationArrow X Y Z) b =
      (submonad ρ σ).valueAt (X ⊠ Y) Z h (lift a b) := value_specialization h a b

/-- **Constant data** `X → [1, X]Σ`. -/
def constantMap (X : (submonad ρ σ).Algebra) : X ⟶ ⟦(submonad ρ σ).terminalAlgebra, X⟧ :=
  curry (hasProducts σ) ((submonad ρ σ).productFirst X _)

/-- Evaluation of constant data returns the datum. -/
theorem value_constantMap (a : T ⟶ X.A.carrier)
    (t : T ⟶ (submonad ρ σ).terminalAlgebra.A.carrier) :
    (submonad ρ σ).valueAt _ X (a ≫ (constantMap X).f.arrow) t = a :=
  (value_curry (hasProducts σ) _ a t).trans (lift_fst a t)

section Lifted

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)

/-- **Typed composition of partial maps** `[X, L_Σ Y]Σ × [Y, L_Σ Z]Σ → [X, L_Σ Z]Σ`. -/
def kleisliComposition (X Y Z : (submonad ρ σ).Algebra) :
    (⟦X, (algebraMonad hD L).obj Y⟧ ⊠ ⟦Y, (algebraMonad hD L).obj Z⟧) ⟶
      ⟦X, (algebraMonad hD L).obj Z⟧ :=
  curry (hasProducts σ) ((submonad ρ σ).productLift ((submonad ρ σ).productFirst _ X ≫
    (submonad ρ σ).productSecond _ _)
      (firstValue X ((algebraMonad hD L).obj Y) ⟦Y, (algebraMonad hD L).obj Z⟧) ≫
    AlgebraLift.strength L hD _ _ ≫ kleisliExt (algebraMonad hD L)
      ((submonad ρ σ).eval Y ((algebraMonad hD L).obj Z)))

variable {L}

/-- `(g • f) x = z` exactly when `f x = y` and `g y = z` for some `y`. -/
theorem value_kleisliComposition (f : T ⟶ ⟦X, (algebraMonad hD L).obj Y⟧.A.carrier)
    (g : T ⟶ ⟦Y, (algebraMonad hD L).obj Z⟧.A.carrier) (x : T ⟶ X.A.carrier)
    (z : T ⟶ Z.A.carrier) :
    (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Z)
        (lift f g ≫ (kleisliComposition L hD X Y Z).f.arrow) x = z ≫ (L Z.A.carrier).defined ↔
      ∃ y : T ⟶ Y.A.carrier,
        (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Y) f x = y ≫ (L Y.A.carrier).defined ∧
          (submonad ρ σ).valueAt Y ((algebraMonad hD L).obj Z) g y =
            z ≫ (L Z.A.carrier).defined := by
  have e : (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Z)
      (lift f g ≫ (kleisliComposition L hD X Y Z).f.arrow) x =
        (lift g ((submonad ρ σ).valueAt X ((algebraMonad hD L).obj Y) f x) ≫
          PartialMapClassifier.strength L ⟦Y, (algebraMonad hD L).obj Z⟧.A.carrier Y.A.carrier) ≫
            bind hD L ((submonad ρ σ).eval Y ((algebraMonad hD L).obj Z)).f.arrow := by
    refine (value_curry (hasProducts σ)
      (B := ⟦X, (algebraMonad hD L).obj Y⟧ ⊠ ⟦Y, (algebraMonad hD L).obj Z⟧) _
        (lift f g) x).trans ?_
    rw [← kleisliExt_arrow, ← lift_firstValue (Z := ⟦Y, (algebraMonad hD L).obj Z⟧) f g x]
    change lift (lift f g) x ≫ lift (fst _ _ ≫ snd _ _) (firstValue _ _ _).f.arrow ≫ _ ≫ _ = _
    rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.assoc]
    rfl
  rw [e, bind_value]
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value L _ _).mp hw
    have h₁ : g = w ≫ fst _ _ := (lift_fst _ _).symm.trans h₁
    refine ⟨w ≫ snd _ _, (lift_snd _ _).symm.trans h₂, ?_⟩
    rw [← hz, h₁, ← lift_eval, ← comp_lift]
    exact congrArg (· ≫ _) ((congrArg (w ≫ ·) lift_fst_snd).trans (Category.comp_id w))
  · rintro ⟨y, hy, hz⟩
    refine ⟨lift g y, ?_, (lift_eval _ _ _ _ _).trans hz⟩
    refine (Partial.strength_value L _ _).mpr ⟨(lift_fst _ _).trans (lift_fst _ _).symm, ?_⟩
    exact ((lift_snd _ _).trans hy).trans (congrArg (· ≫ _) (lift_snd _ _).symm)

end Lifted

/-! ### Least points and least solutions -/

/-- The constant map at a least point is an algebra map. -/
def leastMap (b : LeastPoint Y) (Z : (submonad ρ σ).Algebra) : Z ⟶ Y where
  f := OmegaFunctor.ofArrow (toUnit _ ≫ b.point) fun T u v _ => by
    rw [← Category.assoc, ← Category.assoc, comp_toUnit, comp_toUnit]
    exact Y.A.refl _
  h := by
    have e : ∀ ⦃S : C⦄ (p : S ⟶ Z.A.carrier) (z : S ⟶ Y.A.carrier),
        Y.A.relates (p ≫ toUnit _ ≫ b.point) z := fun S p z => by
      rw [← Category.assoc, comp_toUnit]
      exact b.le z
    refine ((submonad ρ σ).preservesSup_iff _).mpr fun S I z =>
      ⟨fun _ U d p _ => e p _, fun _ => ?_⟩
    rw [← Category.assoc]
    exact e _ z

/-- A function object into a pointed algebra is pointed. -/
def functionPoint (b : LeastPoint Y) (X : (submonad ρ σ).Algebra) : LeastPoint ⟦X, Y⟧ where
  point := (curry (hasProducts σ) (leastMap b ((submonad ρ σ).terminalAlgebra ⊠ X))).f.arrow
  le T a := ((submonad ρ σ).pointwise_iff X Y _ _).mpr fun S e x => by
    have h := value_curry (hasProducts σ) (leastMap b ((submonad ρ σ).terminalAlgebra ⊠ X))
      (Γ := S) (b := e ≫ toUnit T) (x := x)
    rw [Category.assoc] at h
    rw [h]
    change Y.A.relates (_ ≫ toUnit _ ≫ b.point) _
    rw [← Category.assoc, comp_toUnit]
    exact b.le _

/-- A lifted algebra is pointed by the undefined element. -/
def liftPoint (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)
    (hb : σ.Factors (Truth.bot ρ)) (Y : (submonad ρ σ).Algebra) :
    LeastPoint ((algebraMonad hD L).obj Y) where
  point := undefined L hD hb Y.A.carrier
  le _ a := undefined_le hD hb Y.A a

variable {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)

/-- **The least-solution operator** `[X × A, A]Σ → [X, A]Σ`. -/
def daggerMap (X : (submonad ρ σ).Algebra) (b : LeastPoint A) : ⟦X ⊠ A, A⟧ ⟶ ⟦X, A⟧ :=
  curry (hasProducts σ) (specialization X A A ≫ lfp b hN)

/-- `F† x` is the least fixed point of `F (x, −)`. -/
theorem value_daggerMap (b : LeastPoint A) (F : T ⟶ ⟦X ⊠ A, A⟧.A.carrier) (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt X A (F ≫ (daggerMap hN X b).f.arrow) x =
      (lift F x ≫ (specialization X A A).f.arrow) ≫ lfpArrow b hN :=
  (value_curry (hasProducts σ) _ F x).trans (Category.assoc _ _ _).symm

/-- The least-solution operator solves its equation, `F (x, F† x) = F† x`. -/
theorem value_daggerMap_fixed (b : LeastPoint A) (F : T ⟶ ⟦X ⊠ A, A⟧.A.carrier)
    (x : T ⟶ X.A.carrier) : (submonad ρ σ).valueAt (X ⊠ A) A F
      (lift x ((submonad ρ σ).valueAt X A (F ≫ (daggerMap hN X b).f.arrow) x)) =
        (submonad ρ σ).valueAt X A (F ≫ (daggerMap hN X b).f.arrow) x := by
  rw [value_daggerMap, ← value_specialization]
  exact lfp_fixed b hN _

/-- Its value is the least solution. -/
theorem value_daggerMap_least (b : LeastPoint A) (F : T ⟶ ⟦X ⊠ A, A⟧.A.carrier)
    (x : T ⟶ X.A.carrier) (a : T ⟶ A.A.carrier)
    (h : A.A.relates ((submonad ρ σ).valueAt (X ⊠ A) A F (lift x a)) a) :
    A.A.relates ((submonad ρ σ).valueAt X A (F ≫ (daggerMap hN X b).f.arrow) x) a := by
  rw [value_daggerMap]
  refine lfp_least b hN _ a ?_
  rw [value_specialization]
  exact h

/-! ### Semidecidable observations -/

/-- The subobject of true values of `Σ`. -/
def trueValues (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) : Subobject (σ : C) :=
  ρ.homEquiv σ.arrow

omit [CartesianMonoidalCategory C] in
theorem trueValues_admissible : Admissible ρ σ (trueValues ρ σ) :=
  ⟨𝟙 _, by rw [Category.id_comp]; rfl⟩

/-- **The semidecidable observation `Σ ⇀ 1`**, defined on the true values. -/
def test (L : ∀ A : C, PartialMapClassifier ρ σ A) : (σ : C) ⟶ (L (𝟙_ C)).obj :=
  (L (𝟙_ C)).name (trueValues ρ σ).arrow (toUnit _) (by
    rw [Subobject.mk_arrow]
    exact trueValues_admissible)

omit [MonoidalClosed C] in
/-- The observation is defined exactly on the true values. -/
theorem test_value (L : ∀ A : C, PartialMapClassifier ρ σ A) (s : T ⟶ (σ : C)) (t : T ⟶ 𝟙_ C) :
    s ≫ test L = t ≫ (L (𝟙_ C)).defined ↔ (trueValues ρ σ).Factors s := by
  rw [test, (L _).value_iff ((L _).name_pullback ..)]
  exact ⟨fun ⟨w, hw, _⟩ => hw ▸ Subobject.factors_comp_arrow w,
    fun h => ⟨Subobject.factorThru _ s h, Subobject.factorThru_arrow _ _ _, toUnit_unique _ _⟩⟩

/-! ### Codes for evaluation, specialization and constant data -/

section Codes

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} (hD : IsDominance ρ σ)

variable (L) in
/-- The object `[X, L_Σ Z]Σ` of programs. -/
abbrev programs (X Z : (submonad ρ σ).Algebra) : C :=
  ((submonad ρ σ).functionAlgebra X ((algebraMonad hD L).obj Z)).A.carrier

variable {N D CX CY CZ E : C} {qX : CX ⟶ X.A.carrier} {qY : CY ⟶ Y.A.carrier}
variable {qZ : CZ ⟶ Z.A.carrier}

/-- **The evaluation square** read at names: the evaluator is defined at `(e, a)` exactly when the
program is, and then its result denotes the value. -/
theorem evaluator_value {q : N ⟶ programs L hD X Z}
    {ev : N ⊗ CX ⟶ (L CZ).obj}
    (h : Adequate hD L (q ⊗ₘ qX) qZ ((submonad ρ σ).eval X ((algebraMonad hD L).obj Z)).f.arrow ev)
    (e : T ⟶ N) (a : T ⟶ CX) (z : T ⟶ Z.A.carrier) :
    (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Z) (e ≫ q) (a ≫ qX) =
        z ≫ (L Z.A.carrier).defined ↔
      ∃ c : T ⟶ CZ, lift e a ≫ ev = c ≫ (L CZ).defined ∧ c ≫ qZ = z := by
  have h' : (lift e a ≫ ev) ≫ (liftingFunctor hD L).map qZ =
      (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Z) (e ≫ q) (a ≫ qX) := by
    rw [Category.assoc, h, ← Category.assoc, lift_map, lift_eval]
  rw [← h', lifting_map_value]

/-- **The specialization compiler.** Let `pr` pair names of arguments. Evaluating the specialized
program at `b` and the original one at `(a, b)` give partial results with the same domain and the
same denotation. -/
theorem specialization_code {q : N ⟶ programs L hD ((submonad ρ σ).productAlgebra X Y) Z}
    {r : D ⟶ programs L hD Y Z} {P : C} {qP : P ⟶ (X ⊠ Y).A.carrier} {pr : CX ⊗ CY ⟶ P}
    (hp : pr ≫ qP = (qX ⊗ₘ qY : CX ⊗ CY ⟶ X.A.carrier ⊗ Y.A.carrier))
    {s : N ⊗ CX ⟶ D}
    (hs : Denotes (q ⊗ₘ qX) r s (specializationArrow X Y ((algebraMonad hD L).obj Z)))
    {ev : N ⊗ P ⟶ (L CZ).obj} (h : Adequate hD L (q ⊗ₘ qP) qZ
      ((submonad ρ σ).eval (X ⊠ Y) ((algebraMonad hD L).obj Z)).f.arrow ev)
    {ev' : D ⊗ CY ⟶ (L CZ).obj} (h' : Adequate hD L (r ⊗ₘ qY) qZ
      ((submonad ρ σ).eval Y ((algebraMonad hD L).obj Z)).f.arrow ev')
    (e : T ⟶ N) (a : T ⟶ CX) (b : T ⟶ CY) :
    (lift (lift e a ≫ s) b ≫ ev') ≫ (liftingFunctor hD L).map qZ =
      (lift e (lift a b ≫ pr) ≫ ev) ≫ (liftingFunctor hD L).map qZ := by
  have hs' : (lift e a ≫ s) ≫ r =
      lift (e ≫ q) (a ≫ qX) ≫ specializationArrow X Y ((algebraMonad hD L).obj Z) := by
    rw [Category.assoc, hs, ← Category.assoc, lift_map]
  have k : (lift (lift e a ≫ s) b ≫ ev') ≫ (liftingFunctor hD L).map qZ =
      (submonad ρ σ).valueAt Y ((algebraMonad hD L).obj Z) ((lift e a ≫ s) ≫ r) (b ≫ qY) := by
    rw [Category.assoc, h', ← Category.assoc, lift_map, lift_eval]
  have k' : (lift e (lift a b ≫ pr) ≫ ev) ≫ (liftingFunctor hD L).map qZ =
      (submonad ρ σ).valueAt (X ⊠ Y) ((algebraMonad hD L).obj Z) (e ≫ q)
        ((lift a b ≫ pr) ≫ qP) := by
    rw [Category.assoc, h, ← Category.assoc, lift_map, lift_eval]
  have k₂ : (lift a b ≫ pr) ≫ qP =
      (lift (a ≫ qX) (b ≫ qY) : T ⟶ X.A.carrier ⊗ Y.A.carrier) := by
    rw [Category.assoc, hp]
    exact lift_map ..
  rw [k, k', hs', k₂]
  exact value_specializationArrow _ _ _

/-- **A name as constant data.** The constant-function operation `C → [1, C]Σ` of the discrete
algebra of names is implemented on names, and evaluation of the resulting program denotes the
original name. -/
theorem constant_code {P : C}
    {r : D ⟶ ⟦(submonad ρ σ).terminalAlgebra, (submonad ρ σ).discreteAlgebra P⟧.A.carrier}
    {k : P ⟶ D}
    (hk : k ≫ r = (constantMap ((submonad ρ σ).discreteAlgebra P)).f.arrow)
    {o : CX ⟶ (submonad ρ σ).terminalAlgebra.A.carrier} {qP : E ⟶ P} {ev : D ⊗ CX ⟶ E}
    (h : Denotes (r ⊗ₘ o) qP ev
      ((submonad ρ σ).eval _ ((submonad ρ σ).discreteAlgebra P)).f.arrow)
    (c : T ⟶ P) (u : T ⟶ CX) : (lift (c ≫ k) u ≫ ev) ≫ qP = c := by
  rw [Category.assoc, h, ← Category.assoc, lift_map, Category.assoc, hk]
  exact (lift_eval ..).trans (value_constantMap (X := (submonad ρ σ).discreteAlgebra P) c _)

end Codes

end Operations

/-! ## The computational signature -/

/-- **Sorts**: domain sorts `dom i`, parameter sorts `par k`, and the types generated from them. The
domains in `base` have an effective least element. -/
inductive CompSort (ι κ : Type) : Type
  | dom (i : ι)
  | par (k : κ)
  | one
  | sig
  | prod (a b : CompSort ι κ)
  | sum (a b : CompSort ι κ)
  | lift (a : CompSort ι κ)
  | fn (a b : CompSort ι κ)

/-- The sorts with a least element, with the reason. -/
inductive Pointed {ι κ : Type} (base : ι → Prop) : CompSort ι κ → Type
  | dom (i : ι) (h : base i) : Pointed base (.dom i)
  | one : Pointed base .one
  | prod {a b : CompSort ι κ} (p : Pointed base a) (q : Pointed base b) : Pointed base (.prod a b)
  | lift (a : CompSort ι κ) : Pointed base (.lift a)
  | fn (a : CompSort ι κ) {b : CompSort ι κ} (p : Pointed base b) : Pointed base (.fn a b)

/-- **The total operations**: finite products and sums, lifting, typed evaluation, composition,
specialization, abstraction, constant data, least solutions, iteration and feedback. -/
inductive TotalOp {ι κ : Type} (base : ι → Prop) : Type
  | pt
  | pair (a b : CompSort ι κ)
  | fst (a b : CompSort ι κ)
  | snd (a b : CompSort ι κ)
  | inl (a b : CompSort ι κ)
  | inr (a b : CompSort ι κ)
  | ret (a : CompSort ι κ)
  | eval (a b : CompSort ι κ)
  | comp (a b c : CompSort ι κ)
  | kcomp (a b c : CompSort ι κ)
  | spec (a b c : CompSort ι κ)
  | abs (a b c : CompSort ι κ)
  | const (a : CompSort ι κ)
  | lfp {a : CompSort ι κ} (p : Pointed base a)
  | dagger (x : CompSort ι κ) {a : CompSort ι κ} (p : Pointed base a)
  | iter (x y : CompSort ι κ)
  | feedback (x y u : CompSort ι κ)

/-- **The partial operations**: running a partial map at an argument, forcing a suspended value,
and testing a semidecidable observation. -/
inductive PartialOp (ι κ : Type) : Type
  | run (a b : CompSort ι κ)
  | force (a : CompSort ι κ)
  | observe (a : CompSort ι κ)

open CompSort in
/-- **The computational signature** of Theorem 39.1(2). -/
def compSignature {ι κ : Type} (base : ι → Prop) : ComputationalSignature where
  Sorts := CompSort ι κ
  Total := TotalOp (κ := κ) base
  Partial := PartialOp ι κ
  totalArgs
    | .pt => []
    | .pair a b => [a, b]
    | .fst a b => [prod a b]
    | .snd a b => [prod a b]
    | .inl a _ => [a]
    | .inr _ b => [b]
    | .ret a => [a]
    | .eval a b => [fn a b, a]
    | .comp a b c => [fn a b, fn b c]
    | .kcomp a b c => [fn a (lift b), fn b (lift c)]
    | .spec a b c => [fn (prod a b) c, a]
    | .abs a b c => [fn (prod a b) c]
    | .const a => [a]
    | .lfp (a := a) _ => [fn a a]
    | .dagger x (a := a) _ => [fn (prod x a) a]
    | .iter x y => [fn x (lift (sum y x))]
    | .feedback x y u => [fn (sum x u) (lift (sum y u))]
  totalRes
    | .pt => one
    | .pair a b => prod a b
    | .fst a _ => a
    | .snd _ b => b
    | .inl a b => sum a b
    | .inr a b => sum a b
    | .ret a => lift a
    | .eval _ b => b
    | .comp a _ c => fn a c
    | .kcomp a _ c => fn a (lift c)
    | .spec _ b c => fn b c
    | .abs a b c => fn a (fn b c)
    | .const a => fn one a
    | .lfp (a := a) _ => a
    | .dagger x (a := a) _ => fn x a
    | .iter x y => fn x (lift y)
    | .feedback x y _ => fn x (lift y)
  partialArgs
    | .run a b => [fn a (lift b), a]
    | .force a => [lift a]
    | .observe a => [fn a sig, a]
  partialRes
    | .run _ b => b
    | .force a => a
    | .observe _ => one

namespace CompModel

open AlgebraRecursion AlgebraLift CoherentSignature

/-- The data interpreting the signature: the domains, with the least elements of those in `base`,
and the parameter objects. -/
structure Data (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) {ι : Type} (κ : Type)
    (base : ι → Prop) where
  /-- The domains. -/
  domain : ι → (submonad ρ σ).Algebra
  /-- Their least elements. -/
  bottom : ∀ i, base i → LeastPoint (domain i)
  /-- The parameter objects. -/
  param : κ → C

variable {ι κ : Type} {base : ι → Prop} (M : Data ρ σ κ base)
variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)
variable (hb : σ.Factors (Truth.bot ρ)) {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]

omit [HasFiniteCoproducts C] in
/-- The interpretation of a sort. -/
def algebra : CompSort ι κ → (submonad ρ σ).Algebra
  | .dom i => M.domain i
  | .par k => (submonad ρ σ).discreteAlgebra (M.param k)
  | .one => (submonad ρ σ).terminalAlgebra
  | .sig => sigmaAlgebra σ ρ
  | .prod a b => (submonad ρ σ).productAlgebra (algebra a) (algebra b)
  | .sum a b => algebra a ⨿ algebra b
  | .lift a => (algebraMonad hD L).obj (algebra a)
  | .fn a b => (submonad ρ σ).functionAlgebra (algebra a) (algebra b)

/-- The least element of a pointed sort. -/
def point : ∀ {a : CompSort ι κ}, Pointed base a → LeastPoint (algebra M L hD a)
  | _, .dom i h => M.bottom i h
  | _, .one => terminalPoint
  | _, .prod p q => productPoint (point p) (point q)
  | _, .lift _ => Operations.liftPoint L hD hb _
  | _, .fn a p => Operations.functionPoint (point p) (algebra M L hD a)

/-- The carrier of a sort. -/
abbrev carrier (a : CompSort ι κ) : C := (algebra M L hD a).A.carrier

/-- An operation of one argument. -/
abbrev unary {S : Type} {X : S → C} {a : S} {Z : C} (f : X a ⟶ Z) : ctx X [a] ⟶ Z :=
  snd _ _ ≫ f

/-- An operation of two arguments. -/
abbrev binary {S : Type} {X : S → C} {a b : S} {Z : C} (f : X a ⊗ X b ⟶ Z) : ctx X [a, b] ⟶ Z :=
  lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ f

/-- The interpretation of the total operations. -/
def total : ∀ ω : TotalOp (κ := κ) base,
    ctx (carrier M L hD) ((compSignature (κ := κ) base).totalArgs ω) ⟶
      carrier M L hD ((compSignature (κ := κ) base).totalRes ω)
  | .pt => 𝟙 _
  | .pair a b => binary (X := carrier M L hD) (a := a) (b := b) (𝟙 _)
  | .fst a b => unary (X := carrier M L hD) (a := .prod a b) (fst _ _)
  | .snd a b => unary (X := carrier M L hD) (a := .prod a b) (snd _ _)
  | .inl a b => unary (X := carrier M L hD) (a := a)
      (coprod.inl : algebra M L hD a ⟶ algebra M L hD a ⨿ algebra M L hD b).f.arrow
  | .inr a b => unary (X := carrier M L hD) (a := b)
      (coprod.inr : algebra M L hD b ⟶ algebra M L hD a ⨿ algebra M L hD b).f.arrow
  | .ret a => unary (X := carrier M L hD) (a := a) (L (carrier M L hD a)).defined
  | .eval a b => binary (X := carrier M L hD) (a := .fn a b) (b := a)
      ((submonad ρ σ).eval (algebra M L hD a) (algebra M L hD b)).f.arrow
  | .comp a b c => binary (X := carrier M L hD) (a := .fn a b) (b := .fn b c)
      (Operations.composition (algebra M L hD a) (algebra M L hD b) (algebra M L hD c)).f.arrow
  | .kcomp a b c => binary (X := carrier M L hD) (a := .fn a (.lift b)) (b := .fn b (.lift c))
      (Operations.kleisliComposition L hD (algebra M L hD a) (algebra M L hD b)
        (algebra M L hD c)).f.arrow
  | .spec a b c => binary (X := carrier M L hD) (a := .fn (.prod a b) c) (b := a)
      (Operations.specialization (algebra M L hD a) (algebra M L hD b)
        (algebra M L hD c)).f.arrow
  | .abs a b c => unary (X := carrier M L hD) (a := .fn (.prod a b) c)
      (curry (hasProducts σ) (Operations.specialization (algebra M L hD a) (algebra M L hD b)
        (algebra M L hD c))).f.arrow
  | .const a => unary (X := carrier M L hD) (a := a)
      (Operations.constantMap (algebra M L hD a)).f.arrow
  | .lfp (a := a) p => unary (X := carrier M L hD) (a := .fn a a)
      (lfp (point M L hD hb p) hN).f.arrow
  | .dagger x (a := a) p => unary (X := carrier M L hD) (a := .fn (.prod x a) a)
      (Operations.daggerMap hN (algebra M L hD x) (point M L hD hb p)).f.arrow
  | .iter x y => unary (X := carrier M L hD) (a := .fn x (.lift (.sum y x)))
      (AlgebraIteration.iterationMap L hD (algebra M L hD x) (algebra M L hD y) hb hN).f.arrow
  | .feedback x y u => unary (X := carrier M L hD) (a := .fn (.sum x u) (.lift (.sum y u)))
      (AlgebraTrace.traceMorphism L hD hb hN (algebra M L hD x) (algebra M L hD y)
        (algebra M L hD u)).f.arrow

/-- The interpretation of the partial operations. -/
def partialOp : ∀ ω : PartialOp ι κ,
    ctx (carrier M L hD) ((compSignature (κ := κ) base).partialArgs ω) ⟶
      (L (carrier M L hD ((compSignature (κ := κ) base).partialRes ω))).obj
  | .run a b => binary (X := carrier M L hD) (a := .fn a (.lift b)) (b := a)
      ((submonad ρ σ).eval (algebra M L hD a) ((algebraMonad hD L).obj (algebra M L hD b))).f.arrow
  | .force a => unary (X := carrier M L hD) (a := .lift a) (𝟙 _)
  | .observe a => binary (X := carrier M L hD) (a := .fn a .sig) (b := a)
      (((submonad ρ σ).eval (algebra M L hD a) (sigmaAlgebra σ ρ)).f.arrow ≫ Operations.test L)

end CompModel

open CompModel in
/-- **The semantic model of the computational signature**: every sort is the actual object of the
corresponding algebra, and every operation the actual one. -/
def compModel {ι κ : Type} {base : ι → Prop} (M : CompModel.Data ρ σ κ base)
    (L : ∀ A : C, PartialMapClassifier ρ σ A) (hD : IsDominance ρ σ)
    (hb : σ.Factors (Truth.bot ρ)) {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N)
    [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] :
    SemanticModel L (compSignature (κ := κ) base) where
  carrier := carrier M L hD
  total := total M L hD hb hN
  partialOp := partialOp M L hD

end EffectiveDomainTheory
