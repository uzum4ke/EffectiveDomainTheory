import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraStrength
import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraRecursion

/-!
# Complete Elgot iteration in computational algebras (Theorem 34.11 on `AΣ`)

For algebras `X` and `Y` put `E = [X, L_Σ(Y + X)]Σ` and `S = [X, L_Σ Y]Σ`.

* **The algebra morphism `Φ`** (`step`): `Φ : E × S → S` with `Φ(f, a) = [η_Y, a]⋆ f`
  (`value_step`). It is formed from evaluation, the strength of `L_Σ`, Kleisli extension and the
  copairing of Lemma 34.7. The algebra `S` is pointed by the everywhere undefined map
  (`undefinedPoint`).
* **The iteration morphism** `(−)‡ : E → S` (`iterationMap`) is the operator of Proposition 34.8
  applied to `Φ`, so it is an algebra morphism and the least solution of `Φ(f, a) = a`
  (`iterationMap_isLeast`, `iterationMap_eq_lfp`).
* **Its `n`th approximant is `a_n`** (`value_iterates`), with `a₀ = ⊥` and
  `a_{n+1} = [η_Y, a_n]⋆ f` as in (34.4). Evaluation preserves the supremum of the approximants,
  which is therefore the union of their extents with the corresponding values. So `f‡` is the
  iteration by exact finite returns of the underlying arrow (`value_iterationMap`).
* **Parameters.** For `f : P × X → L_Σ(Y + X)` the iteration `iterateWith f` has the underlying
  arrow of the family iteration on `E` (`iterateWith_arrow`) and commutes with substitution
  (`iterateWith_substitute`).
* **The Elgot laws** (34.5)–(34.8) follow from those of underlying arrows, so the lift of `L_Σ` to
  `AΣ` is a complete Elgot monad (`completeElgot`). Iteration is compatible with the strength
  (`strength_iterateHom`).
* **Remark 34.12.** An equation which only continues is solved by every map, and its iteration is
  the undefined map (`continue_solution`, `iterateHom_continue`).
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
variable {S T Γ : C}

namespace FiniteReturns

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))

/-- The undefined element is the least partial element. -/
theorem undefined_le (P : OmegaCat ρ) (t : Γ ⟶ (L P.carrier).obj) :
    (Partial.obj L P).relates (toUnit Γ ≫ undefined L hD hb P.carrier) t :=
  (Partial.relates_iff _ _).mpr fun T e x hx => by
    have h : Truth.Degenerate ρ T := (undefined_value hD hb (e ≫ toUnit Γ) x).mp (by
      rw [Category.assoc]
      exact hx)
    obtain ⟨y⟩ := FiniteSums.exists_hom_of_degenerate h P.carrier
    refine ⟨y, FiniteSums.eq_of_degenerate h _ _, ?_⟩
    rw [FiniteSums.eq_of_degenerate h x y]
    exact P.refl _

/-- The undefined map is below every map in the extension order. -/
theorem undefined_extLE {X Y : C} (b : X ⟶ (L Y).obj) :
    ExtLE (toUnit X ≫ undefined L hD hb Y) b := fun T x y hy =>
  FiniteSums.eq_of_degenerate ((undefined_value hD hb (x ≫ toUnit X) y).mp (by
    rw [Category.assoc]
    exact hy)) _ _

end FiniteReturns

namespace AlgebraIteration

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion FiniteReturns
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor pairWith_value)

variable {𝒩 : NumeralObject C} (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable (hD : IsDominance ρ σ)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable (X Y : (submonad ρ σ).Algebra)

/-! ## The algebra morphism `Φ` -/

/-- The algebra `[X, L_Σ(Y + X)]Σ` of equations. -/
abbrev equations : (submonad ρ σ).Algebra :=
  (submonad ρ σ).functionAlgebra X ((algebraMonad hD L).obj (Y ⨿ X))

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- The algebra `[X, L_Σ Y]Σ` of solutions. -/
abbrev solutions : (submonad ρ σ).Algebra :=
  (submonad ρ σ).functionAlgebra X ((algebraMonad hD L).obj Y)

/-- The copairing `[η_Y, a] : Y + X → L_Σ Y`, with `a` as a parameter. -/
def copair : (submonad ρ σ).productAlgebra (solutions L hD X Y) (Y ⨿ X) ⟶
    (algebraMonad hD L).obj Y :=
  AlgebraLift.cases ((submonad ρ σ).productSecond (solutions L hD X Y) Y ≫
    (algebraMonad hD L).η.app Y) ((submonad ρ σ).eval X ((algebraMonad hD L).obj Y))

/-- `((f, a), x) ↦ [η_Y, a]⋆ (f x)`. -/
def stepValue : (submonad ρ σ).productAlgebra
    ((submonad ρ σ).productAlgebra (equations L hD X Y) (solutions L hD X Y)) X ⟶
      (algebraMonad hD L).obj Y :=
  (submonad ρ σ).productLift
    ((submonad ρ σ).productFirst _ X ≫
      (submonad ρ σ).productSecond (equations L hD X Y) (solutions L hD X Y))
    ((submonad ρ σ).productLift ((submonad ρ σ).productFirst _ X ≫
        (submonad ρ σ).productFirst (equations L hD X Y) (solutions L hD X Y))
      ((submonad ρ σ).productSecond _ X) ≫
        (submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ X))) ≫
    AlgebraLift.strength L hD (solutions L hD X Y) (Y ⨿ X) ≫
      kleisliExt (algebraMonad hD L) (copair L hD X Y)

/-- **Theorem 34.11, proof: `Φ : [X, L_Σ(Y + X)]Σ × [X, L_Σ Y]Σ → [X, L_Σ Y]Σ`**,
`Φ(f, a) = [η_Y, a]⋆ f`, as an algebra morphism. -/
def step : (submonad ρ σ).productAlgebra (equations L hD X Y) (solutions L hD X Y) ⟶
    solutions L hD X Y :=
  curry (hasProducts σ) (stepValue L hD X Y)

variable {L X Y}

/-- The value of `f ∈ [X, L_Σ(Y + X)]Σ`. -/
abbrev eqValue (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    T ⟶ (L (Y ⨿ X).A.carrier).obj :=
  (submonad ρ σ).valueAt X ((algebraMonad hD L).obj (Y ⨿ X)) f x

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- The value of `a ∈ [X, L_Σ Y]Σ`. -/
abbrev solValue (a : T ⟶ (solutions L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    T ⟶ (L Y.A.carrier).obj :=
  (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Y) a x

omit [HasFiniteCoproducts C] in
/-- `Φ(f, a)(x) = [η_Y, a]⋆ (f x)`. -/
theorem value_step (f : T ⟶ (equations L hD X Y).A.carrier)
    (a : T ⟶ (solutions L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    solValue hD (lift f a ≫ (step L hD X Y).f.arrow) x =
      lift a (eqValue hD f x) ≫ PartialMapClassifier.strength L _ _ ≫
        bind hD L (copair L hD X Y).f.arrow := by
  refine (value_curry (hasProducts σ) (stepValue L hD X Y) (lift f a) x).trans ?_
  have e : lift (lift f a) x ≫ lift (fst _ _ ≫ snd _ _)
      (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
        ((submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ X))).f.arrow) =
      lift a (eqValue hD f x) := by
    rw [comp_lift, lift_fst_assoc, lift_snd, ← Category.assoc, comp_lift, lift_fst_assoc,
      lift_fst, lift_snd, lift_eval]
  rw [← kleisliExt_arrow, ← e, Category.assoc]
  rfl

omit [HasFiniteCoproducts C] in
/-- `Φ(f, a)(x) = [η_Y, a](w)` when `f x = η(w)`. -/
theorem value_step_of_value {f : T ⟶ (equations L hD X Y).A.carrier}
    (a : T ⟶ (solutions L hD X Y).A.carrier) {x : T ⟶ X.A.carrier}
    {w : T ⟶ (Y ⨿ X).A.carrier} (h : eqValue hD f x = w ≫ (L (Y ⨿ X).A.carrier).defined) :
    solValue hD (lift f a ≫ (step L hD X Y).f.arrow) x =
      lift a w ≫ (copair L hD X Y).f.arrow := by
  have e : lift a (w ≫ (L (Y ⨿ X).A.carrier).defined) ≫
      PartialMapClassifier.strength L (solutions L hD X Y).A.carrier (Y ⨿ X).A.carrier =
        lift a w ≫ (L _).defined := by
    rw [Partial.strength_value, lift_fst, lift_snd, lift_fst, lift_snd]
    exact ⟨rfl, rfl⟩
  rw [value_step, h, ← Category.assoc, e, Category.assoc, unit_bind]

omit [HasFiniteCoproducts C] in
/-- Where `Φ(f, a)` is defined, so is `f`. -/
theorem exists_value_of_step {f : T ⟶ (equations L hD X Y).A.carrier}
    {a : T ⟶ (solutions L hD X Y).A.carrier} {x : T ⟶ X.A.carrier} {y : T ⟶ Y.A.carrier}
    (h : solValue hD (lift f a ≫ (step L hD X Y).f.arrow) x = y ≫ (L Y.A.carrier).defined) :
    ∃ w : T ⟶ (Y ⨿ X).A.carrier, eqValue hD f x = w ≫ (L (Y ⨿ X).A.carrier).defined := by
  rw [value_step, ← Category.assoc, bind_value] at h
  obtain ⟨p, hp, -⟩ := h
  rw [Partial.strength_value, lift_snd] at hp
  exact ⟨_, hp.2⟩

omit [HasFiniteCoproducts C] in
theorem lift_inl_copair (a : T ⟶ (solutions L hD X Y).A.carrier) (y : T ⟶ Y.A.carrier) :
    lift a (y ≫ (coprod.inl : Y ⟶ Y ⨿ X).f.arrow) ≫ (copair L hD X Y).f.arrow =
      y ≫ (L Y.A.carrier).defined := by
  refine (lift_inl_cases _ _ a y).trans ?_
  change lift a y ≫ snd _ _ ≫ (L Y.A.carrier).defined = _
  rw [lift_snd_assoc]

omit [HasFiniteCoproducts C] in
theorem lift_inr_copair (a : T ⟶ (solutions L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    lift a (x ≫ (coprod.inr : X ⟶ Y ⨿ X).f.arrow) ≫ (copair L hD X Y).f.arrow =
      solValue hD a x :=
  (lift_inr_cases _ _ a x).trans ((submonad ρ σ).lift_eval X _ a x)

variable (hb : σ.Factors (Truth.bot ρ))

include hb in
/-- The partial element `Φ(f, a)(x)` is determined by its extent, its returns and its
continuations. -/
theorem value_step_eq {f : T ⟶ (equations L hD X Y).A.carrier}
    {a : T ⟶ (solutions L hD X Y).A.carrier} {x : T ⟶ X.A.carrier}
    {R : T ⟶ (L Y.A.carrier).obj}
    (hdef : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y.A.carrier),
      e ≫ R = y ≫ (L Y.A.carrier).defined → ∃ w : S ⟶ (Y ⨿ X).A.carrier,
        eqValue hD (e ≫ f) (e ≫ x) = w ≫ (L (Y ⨿ X).A.carrier).defined)
    (hret : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y.A.carrier), eqValue hD (e ≫ f) (e ≫ x) =
      (y ≫ (coprod.inl : Y ⟶ Y ⨿ X).f.arrow) ≫ (L (Y ⨿ X).A.carrier).defined →
        e ≫ R = y ≫ (L Y.A.carrier).defined)
    (hcon : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X.A.carrier), eqValue hD (e ≫ f) (e ≫ x) =
      (x' ≫ (coprod.inr : X ⟶ Y ⨿ X).f.arrow) ≫ (L (Y ⨿ X).A.carrier).defined →
        e ≫ R = solValue hD (e ≫ a) x') :
    solValue hD (lift f a ≫ (step L hD X Y).f.arrow) x = R := by
  have sub : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ solValue hD (lift f a ≫ (step L hD X Y).f.arrow) x =
      solValue hD (lift (e ≫ f) (e ≫ a) ≫ (step L hD X Y).f.arrow) (e ≫ x) := by
    intro S e
    rw [solValue, comp_valueAt, ← Category.assoc, comp_lift]
  have main : ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ (Y ⨿ X).A.carrier),
      eqValue hD (e ≫ f) (e ≫ x) = w ≫ (L (Y ⨿ X).A.carrier).defined →
      e ≫ solValue hD (lift f a ≫ (step L hD X Y).f.arrow) x = e ≫ R := by
    intro S e w hw
    rw [sub, value_step_of_value hD _ hw]
    refine (AlgebraLift.coprod_isDisjointUnion hb Y X).hom_ext_cases w ?_ ?_
    · intro U d y hy
      have hw' : eqValue hD ((d ≫ e) ≫ f) ((d ≫ e) ≫ x) =
          (y ≫ (coprod.inl : Y ⟶ Y ⨿ X).f.arrow) ≫ (L (Y ⨿ X).A.carrier).defined := by
        rw [Category.assoc, Category.assoc]
        refine (comp_valueAt _ _ _ d (e ≫ f) (e ≫ x)).symm.trans
          ((congrArg (fun t => d ≫ t) hw).trans ?_)
        rw [← Category.assoc, hy]
      rw [← Category.assoc, comp_lift, hy, lift_inl_copair, ← Category.assoc, hret (d ≫ e) y hw']
    · intro U d x' hx'
      have hw' : eqValue hD ((d ≫ e) ≫ f) ((d ≫ e) ≫ x) =
          (x' ≫ (coprod.inr : X ⟶ Y ⨿ X).f.arrow) ≫ (L (Y ⨿ X).A.carrier).defined := by
        rw [Category.assoc, Category.assoc]
        refine (comp_valueAt _ _ _ d (e ≫ f) (e ≫ x)).symm.trans
          ((congrArg (fun t => d ≫ t) hw).trans ?_)
        rw [← Category.assoc, hx']
      rw [← Category.assoc, comp_lift, hx', lift_inr_copair, ← Category.assoc d e R,
        hcon (d ≫ e) x' hw', Category.assoc]
  refine PartialMapClassifier.hom_ext _ fun e y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := exists_value_of_step hD ((sub e).symm.trans h)
    rw [← main e w hw, h]
  · obtain ⟨w, hw⟩ := hdef e y h
    rw [main e w hw, h]

/-! ## The undefined map -/

variable (L X Y)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem undefined_preservesSup (Z : (submonad ρ σ).Algebra)
    (f : Z.A ⟶ ((algebraMonad hD L).obj Y).A)
    (hf : f.arrow = toUnit _ ≫ undefined L hD hb Y.A.carrier) :
    (submonad ρ σ).map f ≫ ((algebraMonad hD L).obj Y).a = Z.a ≫ f := by
  have e : ∀ ⦃T : C⦄ (p : T ⟶ Z.A.carrier) (z : T ⟶ (L Y.A.carrier).obj),
      (Partial.obj L Y.A).relates (p ≫ f.arrow) z := by
    intro T p z
    rw [hf, ← Category.assoc, comp_toUnit]
    exact undefined_le hD hb Y.A z
  refine ((submonad ρ σ).preservesSup_iff f).mpr fun T I z => ⟨fun _ U d p _ => e p _, fun _ => ?_⟩
  rw [← Category.assoc]
  exact e _ z

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- The everywhere undefined map, as an algebra morphism. -/
def undefinedMap (Z : (submonad ρ σ).Algebra) : Z ⟶ (algebraMonad hD L).obj Y where
  f := OmegaFunctor.ofArrow (toUnit _ ≫ undefined L hD hb Y.A.carrier) (fun T u v _ => by
    rw [← Category.assoc, ← Category.assoc, comp_toUnit, comp_toUnit]
    exact ((algebraMonad hD L).obj Y).A.refl _)
  h := undefined_preservesSup L hD Y hb Z _ rfl

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem undefinedMap_arrow (Z : (submonad ρ σ).Algebra) :
    (undefinedMap L hD Y hb Z).f.arrow = toUnit _ ≫ undefined L hD hb Y.A.carrier := rfl

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- The undefined map, as a point of `[X, L_Σ Y]Σ`. -/
def undefinedName : 𝟙_ C ⟶ (solutions L hD X Y).A.carrier :=
  (curry (hasProducts σ) (undefinedMap L hD Y hb
    ((submonad ρ σ).productAlgebra (submonad ρ σ).terminalAlgebra X))).f.arrow

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem value_undefinedName (t : T ⟶ 𝟙_ C) (x : T ⟶ X.A.carrier) :
    solValue hD (t ≫ undefinedName L hD X Y hb) x =
      toUnit T ≫ undefined L hD hb Y.A.carrier := by
  refine (value_curry (hasProducts σ) (undefinedMap L hD Y hb
    ((submonad ρ σ).productAlgebra (submonad ρ σ).terminalAlgebra X))
      (Γ := T) (b := t) (x := x)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun t => t ≫ undefined L hD hb Y.A.carrier) (toUnit_unique _ _))

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- **`[X, L_Σ Y]Σ` is pointed by the everywhere undefined map.** -/
def undefinedPoint : LeastPoint (solutions L hD X Y) where
  point := undefinedName L hD X Y hb
  le T a := ((submonad ρ σ).pointwise_iff X ((algebraMonad hD L).obj Y) _ _).mpr
    fun S e x => by
      have h := value_undefinedName L hD X Y hb (e ≫ toUnit T) x
      rw [Category.assoc] at h
      rw [show (submonad ρ σ).valueAt X ((algebraMonad hD L).obj Y)
        (e ≫ toUnit T ≫ undefinedName L hD X Y hb) x = _ from h]
      exact undefined_le hD hb Y.A _

/-! ## The iteration morphism -/

variable (hN : Overt ρ σ 𝒩.N)

/-- **Theorem 34.11: iteration `(−)‡ : [X, L_Σ(Y + X)]Σ → [X, L_Σ Y]Σ` is an algebra morphism**,
the operator of Proposition 34.8 applied to `Φ`. -/
def iterationMap : equations L hD X Y ⟶ solutions L hD X Y :=
  dagger hN (step L hD X Y) (undefinedPoint L hD X Y hb)

omit [HasFiniteCoproducts C] in
/-- **Iteration is the intrinsic least-fixed-point iteration** of Proposition 34.8. -/
theorem iterationMap_eq_lfp : iterationMap L hD X Y hb hN =
    curry (hasProducts σ) (step L hD X Y) ≫ lfp (undefinedPoint L hD X Y hb) hN := rfl

omit [HasFiniteCoproducts C] in
/-- `f‡` is the least solution of `[η_Y, a]⋆ f = a` in `[X, L_Σ Y]Σ`. -/
theorem iterationMap_isLeast : IsLeastSolution (P := (equations L hD X Y).A)
    (Q := (solutions L hD X Y).A) (step L hD X Y).f (iterationMap L hD X Y hb hN).f.arrow :=
  dagger_isLeast hN _ _

/-- The universal equation `(f, x) ↦ f x`, with values in the sum of the carriers. -/
def family : (equations L hD X Y).A.carrier ⊗ X.A.carrier ⟶
    (L (Y.A.carrier ⨿ X.A.carrier)).obj :=
  ((submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ X))).f.arrow ≫
    (liftingFunctor hD L).map (split hb Y X)

variable {L X Y}

theorem lift_family (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    lift f x ≫ family L hD X Y hb =
      eqValue hD f x ≫ (liftingFunctor hD L).map (split hb Y X) := by
  rw [family, ← Category.assoc]
  exact congrArg (fun t => t ≫ (liftingFunctor hD L).map (split hb Y X))
    ((submonad ρ σ).lift_eval X ((algebraMonad hD L).obj (Y ⨿ X)) f x)

theorem returns_family {f : T ⟶ (equations L hD X Y).A.carrier} {x : T ⟶ X.A.carrier}
    {y : T ⟶ Y.A.carrier} (h : eqValue hD f x =
      (y ≫ (coprod.inl : Y ⟶ Y ⨿ X).f.arrow) ≫ (L (Y ⨿ X).A.carrier).defined) :
    Returns L (parametrized hD (family L hD X Y hb)) (lift f x) y := by
  refine (returns_parametrized hD _ f x y).mpr ?_
  rw [lift_family, h, Category.assoc, Partial.defined_map, ← Category.assoc, Category.assoc y,
    inl_split]

theorem continues_family {f : T ⟶ (equations L hD X Y).A.carrier} {x x' : T ⟶ X.A.carrier}
    (h : eqValue hD f x =
      (x' ≫ (coprod.inr : X ⟶ Y ⨿ X).f.arrow) ≫ (L (Y ⨿ X).A.carrier).defined) :
    Continues L (parametrized hD (family L hD X Y hb)) (lift f x) (lift f x') := by
  refine (continues_parametrized hD _ f x _).mpr ⟨x', ?_, rfl⟩
  rw [lift_family, h, Category.assoc, Partial.defined_map, ← Category.assoc, Category.assoc x',
    inr_split]

theorem exists_value_of_family {f : T ⟶ (equations L hD X Y).A.carrier} {x : T ⟶ X.A.carrier}
    {w : T ⟶ Y.A.carrier ⨿ ((equations L hD X Y).A.carrier ⊗ X.A.carrier)}
    (h : lift f x ≫ parametrized hD (family L hD X Y hb) = w ≫ (L _).defined) :
    ∃ w : T ⟶ (Y ⨿ X).A.carrier, eqValue hD f x = w ≫ (L (Y ⨿ X).A.carrier).defined := by
  rw [parametrized, ← Category.assoc, Partial.map_value hD] at h
  obtain ⟨u, hu, -⟩ := h
  have k := ((pairWith_value L _ _ _ _).mp hu).2
  rw [lift_family, Partial.map_value hD] at k
  obtain ⟨w', hw', -⟩ := k
  exact ⟨w', hw'⟩

/-- **The `n`th approximant of Proposition 34.8 is the `a_n` of (34.4).** -/
theorem value_iterates (n : T ⟶ 𝒩.N) (f : T ⟶ (equations L hD X Y).A.carrier)
    (x : T ⟶ X.A.carrier) :
    solValue hD (lift n f ≫ 𝒩.iterate (P := (equations L hD X Y).A)
      (Q := (solutions L hD X Y).A) (step L hD X Y).f (undefinedName L hD X Y hb)) x =
        lift n (lift f x) ≫ approx 𝒩 hD hb (parametrized hD (family L hD X Y hb)) := by
  set I : 𝒩.N ⊗ (equations L hD X Y).A.carrier ⟶ (solutions L hD X Y).A.carrier :=
    𝒩.iterate (P := (equations L hD X Y).A) (Q := (solutions L hD X Y).A)
      (step L hD X Y).f (undefinedName L hD X Y hb) with hI
  let Q : Subobject (𝒩.N ⊗ ((equations L hD X Y).A.carrier ⊗ X.A.carrier)) :=
    equalizerSubobject
      (solValue hD (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ I) (snd _ _ ≫ snd _ _))
      (approx 𝒩 hD hb (parametrized hD (family L hD X Y hb)))
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (f : T ⟶ (equations L hD X Y).A.carrier)
      (x : T ⟶ X.A.carrier), Q.Factors (lift n (lift f x)) ↔
        solValue hD (lift n f ≫ I) x =
          lift n (lift f x) ≫ approx 𝒩 hD hb (parametrized hD (family L hD X Y hb)) := by
    intro T n f x
    rw [equalizerSubobject_factors_iff, solValue, comp_valueAt, ← Category.assoc, comp_lift,
      lift_fst, lift_snd_assoc, lift_snd_assoc, lift_fst, lift_snd]
  refine (hQ n f x).mp (NumeralObject.induction_all ρ 𝒩 Q ?_ ?_ n (lift f x))
  · intro T q
    obtain ⟨f, x, rfl⟩ : ∃ f x, q = lift f x := ⟨q ≫ fst _ _, q ≫ snd _ _, by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [hQ, hI, NumeralObject.iterate_zero, value_undefinedName, approx_zero]
  · intro T n ih q
    obtain ⟨f, x, rfl⟩ : ∃ f x, q = lift f x := ⟨q ≫ fst _ _, q ≫ snd _ _, by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [hQ, hI, NumeralObject.iterate_succ, ← hI]
    have sub : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ lift (n ≫ 𝒩.succ) (lift f x) ≫
        approx 𝒩 hD hb (parametrized hD (family L hD X Y hb)) =
          lift ((e ≫ n) ≫ 𝒩.succ) (lift (e ≫ f) (e ≫ x)) ≫
            approx 𝒩 hD hb (parametrized hD (family L hD X Y hb)) := by
      intro S e
      rw [← Category.assoc, comp_lift, comp_lift, Category.assoc]
    refine value_step_eq hD hb ?_ ?_ ?_
    · intro S e y h
      rw [sub] at h
      obtain ⟨w, hw⟩ := exists_step_of_approx 𝒩 hD hb h
      exact exists_value_of_family hD hb hw
    · intro S e y h
      rw [sub, (returns_family hD hb h).approx_succ 𝒩 hD hb]
    · intro S e x' h
      rw [sub, (continues_family hD hb h).approx_succ 𝒩 hD hb, ← (hQ _ _ _).mp (ih e _),
        ← Category.assoc e, comp_lift]

/-- **Theorem 34.11: the iteration morphism is the iteration by exact finite returns.** The
supremum of the approximants is computed by the union of their extents and the corresponding
values. -/
theorem value_iterationMap (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier) :
    solValue hD (f ≫ (iterationMap L hD X Y hb hN).f.arrow) x =
      lift f x ≫ iterateFamily hD hb hN (family L hD X Y hb) := by
  set s : (equations L hD X Y).A.carrier ⟶ (solutions L hD X Y).A.carrier :=
    (iterationMap L hD X Y hb hN).f.arrow with hs
  let V : (equations L hD X Y).A.carrier ⊗ X.A.carrier ⟶ (L Y.A.carrier).obj :=
    solValue hD (fst _ _ ≫ s) (snd _ _)
  have hV : ∀ {T : C} (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier),
      lift f x ≫ V = solValue hD (f ≫ s) x := by
    intro T f x
    rw [show V = solValue hD (fst _ _ ≫ s) (snd _ _) from rfl, solValue, comp_valueAt,
      lift_fst_assoc, lift_snd]
  have pairs : ∀ {T : C} (e : T ⟶ (equations L hD X Y).A.carrier ⊗ X.A.carrier),
      lift (e ≫ fst _ _) (e ≫ snd _ _) = e := fun e => by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  -- `V` solves the equation in `E`
  have sol : parametrized hD (family L hD X Y hb) ≫
      bind hD L (coprod.desc (L Y.A.carrier).defined V) = V := by
    have fixed := (iterationMap_isLeast L hD X Y hb hN).fixed (fst _ X.A.carrier)
    have k : V = solValue hD (lift (fst _ _) (fst _ _ ≫ s) ≫ (step L hD X Y).f.arrow)
        (snd _ _) := congrArg (fun t => solValue hD t (snd _ X.A.carrier)) fixed.symm
    refine Eq.trans ?_ k.symm
    refine (value_step_eq hD hb ?_ ?_ ?_).symm
    · intro S e y h
      rw [← Category.assoc, bind_value] at h
      obtain ⟨u, hu, -⟩ := h
      rw [← pairs e] at hu
      exact exists_value_of_family hD hb hu
    · intro S e y h
      have h' := (returns_family hD hb h).bind hD (coprod.desc (L Y.A.carrier).defined V)
      rw [pairs e, coprod.inl_desc] at h'
      exact h'
    · intro S e x' h
      have h' := (continues_family hD hb h).bind hD (coprod.desc (L Y.A.carrier).defined V)
      rw [pairs e, coprod.inr_desc, hV, Category.assoc] at h'
      exact h'
  have h₂ : (Partial.obj L Y.A).relates (iterateFamily hD hb hN (family L hD X Y hb)) V :=
    (Partial.relates_iff _ _).mpr fun T e y hy =>
      ⟨y, iterate_least hD hb hN _ (ExtLE.of_eq sol) e y hy, Y.A.refl _⟩
  -- evaluation preserves the supremum of the approximants
  have h₁ : (Partial.obj L Y.A).relates V (iterateFamily hD hb hN (family L hD X Y hb)) := by
    have hc := (dagger_isChainSup hN (step L hD X Y) (undefinedPoint L hD X Y hb)).substitute
      (fst (equations L hD X Y).A.carrier X.A.carrier)
    have hi := (NumeralObject.iterate_increasing (𝒩 := 𝒩) (P := (equations L hD X Y).A)
      (Q := (solutions L hD X Y).A) (F := (step L hD X Y).f)
      (undefinedPoint L hD X Y hb).le).substitute
        (fst (equations L hD X Y).A.carrier X.A.carrier)
    have hp := NumeralObject.isChainSup_pair (P := X.A) hc
      (snd (equations L hD X Y).A.carrier X.A.carrier)
    have hk := preservesChainSup hN (AlgebraLift.swap X (solutions L hD X Y) ≫
      (submonad ρ σ).eval X ((algebraMonad hD L).obj Y))
      (fun T n q => (OmegaCat.product_relates _ _).mpr ⟨by
        rw [Category.assoc, Category.assoc, lift_fst, lift_snd_assoc, lift_snd_assoc]
        exact X.A.refl _, by
        rw [Category.assoc, Category.assoc, lift_snd]
        exact hi n q⟩) hp
    have ev : ∀ {T : C} (x : T ⟶ X.A.carrier) (a : T ⟶ (solutions L hD X Y).A.carrier),
        lift x a ≫ (AlgebraLift.swap X (solutions L hD X Y) ≫
          (submonad ρ σ).eval X ((algebraMonad hD L).obj Y)).f.arrow = solValue hD a x := by
      intro T x a
      rw [comp_f_arrow, ← Category.assoc, lift_swap]
      exact (submonad ρ σ).lift_eval X ((algebraMonad hD L).obj Y) a x
    have k := (hk (𝟙 _) (iterateFamily hD hb hN (family L hD X Y hb))).mpr fun S e n => by
      rw [Category.comp_id, ← Category.assoc, comp_lift, lift_snd_assoc, ← Category.assoc,
        lift_whiskerLeft, ev]
      refine (Partial.relates_iff _ _).mpr fun U d y hy => ⟨y, ?_, Y.A.refl _⟩
      have hy' : d ≫ lift n (lift (e ≫ fst _ _) (e ≫ snd _ _)) ≫
          approx 𝒩 hD hb (parametrized hD (family L hD X Y hb)) =
            y ≫ (L Y.A.carrier).defined :=
        (congrArg (fun t => d ≫ t) (value_iterates hD hb n _ _)).symm.trans hy
      rw [pairs e, ← Category.assoc, comp_lift] at hy'
      rw [← Category.assoc]
      exact (iterate_eq_union 𝒩 hD hb _ hN (d ≫ e) y).mpr ⟨d ≫ n, hy'⟩
    rw [Category.id_comp, ev] at k
    exact k
  have e : V = iterateFamily hD hb hN (family L hD X Y hb) :=
    (submonad ρ σ).algebra_separated ((algebraMonad hD L).obj Y) h₁ h₂
  rw [← hV, e]

/-! ## Iteration with parameters, and of morphisms -/

variable {P Q Z : (submonad ρ σ).Algebra}

/-- **Iteration with a parameter**: `f : P × X → L_Σ(Y + X)` gives `P × X → L_Σ Y`. -/
def iterateWith (f : (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj Y :=
  uncurry (curry (hasProducts σ) f ≫ iterationMap L hD X Y hb hN)

/-- The underlying arrow is the iteration of the underlying family on `E`. -/
theorem iterateWith_arrow
    (f : (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    (iterateWith hD hb hN f).f.arrow = iterateFamily hD hb hN
      (Γ := P.A.carrier) (X := X.A.carrier) (Y := Y.A.carrier)
        (f.f.arrow ≫ (liftingFunctor hD L).map (split hb Y X)) := by
  let c : P.A.carrier ⟶ (equations L hD X Y).A.carrier := (curry (hasProducts σ) f).f.arrow
  have hc : ∀ {T : C} (p : T ⟶ P.A.carrier) (x : T ⟶ X.A.carrier),
      eqValue hD (p ≫ c) x = lift p x ≫ f.f.arrow := fun p x =>
    value_curry (hasProducts σ) f p x
  have hf : c ▷ X.A.carrier ≫ family L hD X Y hb =
      f.f.arrow ≫ (liftingFunctor hD L).map (split hb Y X) := by
    have k := lift_family hD hb (fst P.A.carrier X.A.carrier ≫ c) (snd P.A.carrier X.A.carrier)
    rw [hc, lift_fst_snd, Category.id_comp] at k
    rw [← k]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [whiskerRight_fst, lift_fst])
      (by rw [whiskerRight_snd, lift_snd])
  have key : ∀ {T : C} (p : T ⟶ P.A.carrier) (x : T ⟶ X.A.carrier),
      lift p x ≫ (iterateWith hD hb hN f).f.arrow = lift p x ≫ iterateFamily hD hb hN
        (Γ := P.A.carrier) (X := X.A.carrier) (Y := Y.A.carrier)
          (f.f.arrow ≫ (liftingFunctor hD L).map (split hb Y X)) := by
    intro T p x
    refine (value_uncurry (curry (hasProducts σ) f ≫ iterationMap L hD X Y hb hN) p x).trans ?_
    have e : p ≫ (curry (hasProducts σ) f ≫ iterationMap L hD X Y hb hN).f.arrow =
        (p ≫ c) ≫ (iterationMap L hD X Y hb hN).f.arrow := (Category.assoc _ _ _).symm
    rw [← hf, ← iterateFamily_substitute, ← Category.assoc, lift_whiskerRight]
    exact (congrArg (fun t => solValue hD t x) e).trans (value_iterationMap hD hb hN _ _)
  have k := key (fst P.A.carrier X.A.carrier) (snd P.A.carrier X.A.carrier)
  rw [lift_fst_snd] at k
  exact (Category.id_comp _).symm.trans (k.trans (Category.id_comp _))

/-- **Iteration commutes with parameter substitution**: `(f ∘ (h × X))‡ = f‡ ∘ (h × X)`. -/
theorem iterateWith_substitute (h : Q ⟶ P)
    (f : (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    iterateWith hD hb hN (mapLeft h X ≫ f) = mapLeft h X ≫ iterateWith hD hb hN f := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  have e : (mapLeft h X).f.arrow = h.f.arrow ▷ X.A.carrier := by
    change lift (fst _ _ ≫ h.f.arrow) (snd _ _) = _
    exact CartesianMonoidalCategory.hom_ext _ _ (by rw [whiskerRight_fst, lift_fst])
      (by rw [whiskerRight_snd, lift_snd])
  rw [iterateWith_arrow, comp_f_arrow, comp_f_arrow, iterateWith_arrow, e, Category.assoc]
  exact (iterateFamily_substitute hD hb hN h.f.arrow _).symm

/-- The underlying equation `X → L_Σ(Y + X)` in `E`. -/
abbrev equationArrow (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    X.A.carrier ⟶ (L (Y.A.carrier ⨿ X.A.carrier)).obj :=
  f.f.arrow ≫ (liftingFunctor hD L).map (split hb Y X)

/-- **The iteration `f‡ : X → L_Σ Y`** of a morphism of algebras `f : X → L_Σ(Y + X)`. -/
def iterateHom (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) : X ⟶ (algebraMonad hD L).obj Y :=
  (submonad ρ σ).productLift ((submonad ρ σ).terminalIsTerminal.from X) (𝟙 X) ≫
    iterateWith hD hb hN ((submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra X ≫ f)

/-- **The same finite-return operation supplies both structures**: the underlying arrow of `f‡` is
the iteration in `E` of the underlying arrow of `f`. -/
theorem iterateHom_arrow (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    (iterateHom hD hb hN f).f.arrow = iterate hD hb hN (equationArrow hD hb f) := by
  have e : ((submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra X ≫ f).f.arrow ≫
      (liftingFunctor hD L).map (split hb Y X) =
        snd (𝟙_ C) X.A.carrier ≫ equationArrow hD hb f := Category.assoc _ _ _
  rw [iterateHom, comp_f_arrow, iterateWith_arrow, e]
  refine (congrArg (fun t => ((submonad ρ σ).productLift
    ((submonad ρ σ).terminalIsTerminal.from X) (𝟙 X)).f.arrow ≫ t)
      (iterateFamily_const hD hb hN (equationArrow hD hb f))).trans ?_
  change lift (toUnit _) (𝟙 _) ≫ snd _ _ ≫ iterate hD hb hN (equationArrow hD hb f) = _
  rw [lift_snd_assoc, Category.id_comp]

/-! ## The complete Elgot laws -/

/-- The underlying arrow of `[η_Z, b]⋆ f`. -/
theorem bind_desc_arrow (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X))
    (a : Y ⟶ (algebraMonad hD L).obj Z) (b : X ⟶ (algebraMonad hD L).obj Z) :
    (f ≫ kleisliExt (algebraMonad hD L) (coprod.desc a b)).f.arrow =
      equationArrow hD hb f ≫ bind hD L (coprod.desc a.f.arrow b.f.arrow) := by
  rw [comp_f_arrow, kleisliExt_arrow, desc_arrow hb, ← FiniteReturns.map_bind]
  exact (Category.assoc _ _ _).symm

/-- (34.5) on `AΣ`. -/
theorem iterateHom_fixed (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    f ≫ kleisliExt (algebraMonad hD L) (coprod.desc ((algebraMonad hD L).η.app Y)
      (iterateHom hD hb hN f)) = iterateHom hD hb hN f := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [bind_desc_arrow hD hb, iterateHom_arrow, eta_f_arrow]
  exact iterate_fixed hD hb hN _

/-- (34.6) on `AΣ`. -/
theorem iterateHom_naturality (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X))
    (g : Y ⟶ (algebraMonad hD L).obj Z) :
    iterateHom hD hb hN f ≫ kleisliExt (algebraMonad hD L) g =
      iterateHom hD hb hN (f ≫ kleisliExt (algebraMonad hD L)
        (coprod.desc (g ≫ (algebraMonad hD L).map coprod.inl)
          (coprod.inr ≫ (algebraMonad hD L).η.app (Z ⨿ X)))) := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [iterateHom_arrow, comp_f_arrow, iterateHom_arrow, kleisliExt_arrow,
    iterate_naturality hD hb hN]
  congr 1
  have k : ∀ (k : Y.A.carrier ⨿ X.A.carrier ⟶ (L (Z ⨿ X).A.carrier).obj),
      bind hD L k ≫ (liftingFunctor hD L).map (split hb Z X) =
        bind hD L (k ≫ (liftingFunctor hD L).map (split hb Z X)) := fun k => by
    rw [← kleisliExt_lifting hD, ← kleisliExt_lifting hD]
    exact kleisliExt_map (PartialMapClassifier.liftingMonad hD L) k (split hb Z X)
  have e : coprod.desc (g ≫ (algebraMonad hD L).map (coprod.inl : Z ⟶ Z ⨿ X)).f.arrow
      ((coprod.inr : X ⟶ Z ⨿ X) ≫ (algebraMonad hD L).η.app (Z ⨿ X)).f.arrow ≫
        (liftingFunctor hD L).map (split hb Z X) =
      coprod.desc (g.f.arrow ≫ (liftingFunctor hD L).map coprod.inl)
        (coprod.inr ≫ (L (Z.A.carrier ⨿ X.A.carrier)).defined) := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc, ← Category.assoc, coprod.inl_desc, comp_f_arrow, map_f_arrow,
        ← inl_split hb Z X, Functor.map_comp]
      exact Category.assoc _ _ _
    · rw [coprod.inr_desc, ← Category.assoc, coprod.inr_desc, comp_f_arrow, eta_f_arrow,
        Category.assoc, Partial.defined_map, ← Category.assoc, inr_split]
  refine Eq.trans ?_ (congrArg (fun t => t ≫ (liftingFunctor hD L).map (split hb Z X))
    (bind_desc_arrow hD hb f _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun t => equationArrow hD hb f ≫ t) ((k _).trans (congrArg _ e)).symm

/-- (34.7) on `AΣ`. -/
theorem iterateHom_codiagonal (h : X ⟶ (algebraMonad hD L).obj ((Y ⨿ X) ⨿ X)) :
    iterateHom hD hb hN (iterateHom hD hb hN h) =
      iterateHom hD hb hN (h ≫ (algebraMonad hD L).map
        (coprod.desc (𝟙 (Y ⨿ X)) coprod.inr)) := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [iterateHom_arrow, iterateHom_arrow, equationArrow, iterateHom_arrow]
  -- move the identification of the carrier of `Y + X` inside the inner iteration
  have e₁ : iterate hD hb hN (equationArrow hD hb h) ≫ (liftingFunctor hD L).map (split hb Y X) =
      iterate hD hb hN (equationArrow hD hb h ≫ (liftingFunctor hD L).map
        (coprod.map (split hb Y X) (𝟙 X.A.carrier))) := by
    have m : (liftingFunctor hD L).map (split hb Y X) =
        bind hD L (split hb Y X ≫ (L (Y.A.carrier ⨿ X.A.carrier)).defined) := rfl
    rw [m, iterate_naturality hD hb hN]
    congr 2
    change bind hD L _ = bind hD L (coprod.map (split hb Y X) (𝟙 X.A.carrier) ≫ (L _).defined)
    congr 1
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc, ← Category.assoc, coprod.inl_map, Category.assoc, Category.assoc,
        Partial.defined_map]
    · rw [coprod.inr_desc, ← Category.assoc, coprod.inr_map, Category.id_comp]
  rw [e₁, iterate_codiagonal hD hb hN]
  congr 1
  rw [equationArrow, equationArrow, comp_f_arrow, map_f_arrow, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  refine (AlgebraLift.coprod_isDisjointUnion hb (Y ⨿ X) X).hom_ext ?_ ?_
  · rw [← Category.assoc, inl_split, ← Category.assoc, coprod.inl_map, Category.assoc,
      coprod.inl_desc, Category.comp_id, ← Category.assoc, ← comp_f_arrow, coprod.inl_desc]
    exact (Category.id_comp _).symm
  · rw [← Category.assoc, inr_split, ← Category.assoc, coprod.inr_map, Category.id_comp,
      coprod.inr_desc, ← Category.assoc, ← comp_f_arrow, coprod.inr_desc, inr_split]

/-- (34.8) on `AΣ`. -/
theorem iterateHom_uniform (r : Z ⟶ X) (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X))
    (k : Z ⟶ (algebraMonad hD L).obj (Y ⨿ Z))
    (h : r ≫ f = k ≫ (algebraMonad hD L).map (coprod.map (𝟙 Y) r)) :
    r ≫ iterateHom hD hb hN f = iterateHom hD hb hN k := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [comp_f_arrow, iterateHom_arrow, iterateHom_arrow]
  refine iterate_uniform hD hb hN ?_
  have h' := congrArg (fun m => m.f.arrow ≫ (liftingFunctor hD L).map (split hb Y X)) h
  rw [comp_f_arrow, comp_f_arrow, map_f_arrow, Category.assoc, Category.assoc,
    ← Functor.map_comp, map_split hb, Functor.map_comp] at h'
  rw [equationArrow, equationArrow, h', Category.assoc]
  rfl

variable (L) in
/-- **Theorem 34.11 on `AΣ`: the lift of `L_Σ` to computational algebras is a complete Elgot
monad**, with the iteration by exact finite returns. -/
def completeElgot : CompleteElgotMonad (algebraMonad hD L) where
  iterate f := iterateHom hD hb hN f
  fixpoint f := iterateHom_fixed hD hb hN f
  naturality f g := iterateHom_naturality hD hb hN f g
  codiagonal h := iterateHom_codiagonal hD hb hN h
  uniformity r f k h := iterateHom_uniform hD hb hN r f k h

/-! ## Compatibility with the strength -/

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- The map `id × g`. -/
abbrev mapRight (P : (submonad ρ σ).Algebra) (g : X ⟶ Y) :
    (submonad ρ σ).productAlgebra P X ⟶ (submonad ρ σ).productAlgebra P Y :=
  (submonad ρ σ).productLift ((submonad ρ σ).productFirst P X)
    ((submonad ρ σ).productSecond P X ≫ g)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem mapRight_arrow (P : (submonad ρ σ).Algebra) (g : X ⟶ Y) :
    (mapRight P g).f.arrow = P.A.carrier ◁ g.f.arrow := by
  change lift (fst _ _) (snd _ _ ≫ g.f.arrow) = _
  exact CartesianMonoidalCategory.hom_ext _ _ (by rw [whiskerLeft_fst, lift_fst])
    (by rw [whiskerLeft_snd, lift_snd])

/-- The distribution `P × (Y + X) → P × Y + P × X` in `AΣ`. -/
def distributeHom (P Y X : (submonad ρ σ).Algebra) :
    (submonad ρ σ).productAlgebra P (Y ⨿ X) ⟶
      (submonad ρ σ).productAlgebra P Y ⨿ (submonad ρ σ).productAlgebra P X :=
  AlgebraLift.cases coprod.inl coprod.inr

theorem distributeHom_split (P Y X : (submonad ρ σ).Algebra) :
    (distributeHom P Y X).f.arrow ≫ split hb ((submonad ρ σ).productAlgebra P Y)
        ((submonad ρ σ).productAlgebra P X) =
      P.A.carrier ◁ split hb Y X ≫ distribute P.A.carrier Y.A.carrier X.A.carrier := by
  have key : ∀ {T : C} (p : T ⟶ P.A.carrier) (w : T ⟶ (Y ⨿ X).A.carrier),
      lift p w ≫ (distributeHom P Y X).f.arrow ≫ split hb ((submonad ρ σ).productAlgebra P Y)
          ((submonad ρ σ).productAlgebra P X) =
        lift p (w ≫ split hb Y X) ≫ distribute P.A.carrier Y.A.carrier X.A.carrier := by
    intro T p w
    refine (AlgebraLift.coprod_isDisjointUnion hb Y X).hom_ext_cases w ?_ ?_
    · intro S e y hy
      have h := inl_split hb ((submonad ρ σ).productAlgebra P Y)
        ((submonad ρ σ).productAlgebra P X)
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift,
        ← Category.assoc e w, hy, Category.assoc y, inl_split, distribute, lift_inl_casesOn]
      refine (congrArg (fun t => t ≫ split hb ((submonad ρ σ).productAlgebra P Y)
        ((submonad ρ σ).productAlgebra P X)) (lift_inl_cases _ _ (e ≫ p) y)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (fun t => lift (e ≫ p) y ≫ t) h)
    · intro S e x hx
      have h := inr_split hb ((submonad ρ σ).productAlgebra P Y)
        ((submonad ρ σ).productAlgebra P X)
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift,
        ← Category.assoc e w, hx, Category.assoc x, inr_split, distribute, lift_inr_casesOn]
      refine (congrArg (fun t => t ≫ split hb ((submonad ρ σ).productAlgebra P Y)
        ((submonad ρ σ).productAlgebra P X)) (lift_inr_cases _ _ (e ≫ p) x)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (fun t => lift (e ≫ p) x ≫ t) h)
  have k := key (fst P.A.carrier (Y ⨿ X).A.carrier) (snd P.A.carrier (Y ⨿ X).A.carrier)
  rw [lift_fst_snd] at k
  refine (Category.id_comp _).symm.trans (k.trans ?_)
  congr 1
  exact CartesianMonoidalCategory.hom_ext _ _ (by rw [whiskerLeft_fst, lift_fst])
    (by rw [whiskerLeft_snd, lift_snd])

/-- The equation `(p, x) ↦ (p, f x)`, with the parameter attached to returns and states. -/
def strengthenedHom (P : (submonad ρ σ).Algebra) (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj
      ((submonad ρ σ).productAlgebra P Y ⨿ (submonad ρ σ).productAlgebra P X) :=
  mapRight P f ≫ AlgebraLift.strength L hD P (Y ⨿ X) ≫
    (algebraMonad hD L).map (distributeHom P Y X)

/-- **Iteration is compatible with the strength of `L_Σ`**: `st(p, f‡ x) = (st ∘ (P × f))‡(p, x)`,
after distributing the parameter over the sum. -/
theorem strength_iterateHom (P : (submonad ρ σ).Algebra)
    (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)) :
    mapRight P (iterateHom hD hb hN f) ≫ AlgebraLift.strength L hD P Y =
      iterateHom hD hb hN (strengthenedHom hD P f) := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [comp_f_arrow, mapRight_arrow, iterateHom_arrow, iterateHom_arrow, strength_f_arrow]
  refine (strength_iterate hD hb hN (equationArrow hD hb f)).trans ?_
  congr 1
  have n : P.A.carrier ◁ (liftingFunctor hD L).map (split hb Y X) ≫
      PartialMapClassifier.strength L P.A.carrier (Y.A.carrier ⨿ X.A.carrier) =
        PartialMapClassifier.strength L P.A.carrier (Y ⨿ X).A.carrier ≫
          (liftingFunctor hD L).map (P.A.carrier ◁ split hb Y X) := by
    have k := (PartialMapClassifier.liftingStrength hD L).natural (𝟙 P.A.carrier) (split hb Y X)
    rw [id_tensorHom, id_tensorHom] at k
    exact k.symm
  have e : (strengthenedHom hD P f).f.arrow = P.A.carrier ◁ f.f.arrow ≫
      PartialMapClassifier.strength L P.A.carrier (Y ⨿ X).A.carrier ≫
        (liftingFunctor hD L).map (distributeHom P Y X).f.arrow := by
    rw [← mapRight_arrow]
    rfl
  rw [strengthened, equationArrow, equationArrow, e, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, distributeHom_split,
    Functor.map_comp, ← Category.assoc (P.A.carrier ◁ (liftingFunctor hD L).map (split hb Y X)),
    n, Category.assoc]
  rfl

/-! ## Remark 34.12 -/

omit [HasFiniteCoproducts C] in
/-- **Remark 34.12.** Every map solves the equation `ι_X : X → L_Σ(Y + X)` which only continues. -/
theorem continue_solution (b : X ⟶ (algebraMonad hD L).obj Y) :
    ((coprod.inr : X ⟶ Y ⨿ X) ≫ (algebraMonad hD L).η.app (Y ⨿ X)) ≫
      kleisliExt (algebraMonad hD L) (coprod.desc ((algebraMonad hD L).η.app Y) b) = b := by
  rw [Category.assoc, unit_kleisliExt, coprod.inr_desc]

/-- **Remark 34.12.** The iteration of the equation which only continues is everywhere
undefined. -/
theorem iterateHom_continue :
    iterateHom hD hb hN ((coprod.inr : X ⟶ Y ⨿ X) ≫ (algebraMonad hD L).η.app (Y ⨿ X)) =
      undefinedMap L hD Y hb X := by
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  rw [iterateHom_arrow, undefinedMap_arrow]
  refine (iterate_least hD hb hN _ (ExtLE.of_eq ?_)).antisymm (undefined_extLE hD hb _)
  have h := congrArg (fun m => m.f.arrow) (continue_solution hD (Y := Y) (undefinedMap L hD Y hb X))
  rw [bind_desc_arrow hD hb, eta_f_arrow, undefinedMap_arrow] at h
  exact h

end AlgebraIteration

end EffectiveDomainTheory
