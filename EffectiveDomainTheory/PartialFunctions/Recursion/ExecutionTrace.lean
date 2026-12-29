import EffectiveDomainTheory.PartialFunctions.Recursion.FinitePaths
import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraElgot

/-!
# Coproduct feedback and the execution formula (§34.5, Theorem 34.13)

`KΣ = Kl(L_Σ | AΣ)` is the Kleisli category of the lifted monad on computational algebras. Its
finite coproducts are those of `AΣ`, with the injections followed by the monad unit
(`kleisliCoproducts`).

* **The trace.** `(KΣ, +, 0)` has a symmetric trace (`AlgebraTrace.executionTrace`), given by
  (34.9): `Tr^U(f) = [η_Y, (f ι_U)‡]⋆ f ι_X` (`AlgebraTrace.executionTrace_of`). It comes from the
  Conway–trace correspondence applied to the complete Elgot operation of Theorem 34.11.
* **The execution formula.** For `f : X + U → L_Σ(Y + U)` in `E` let `d, a, b, c` be the branches
  `X ⇀ Y`, `X ⇀ U`, `U ⇀ U` and `U ⇀ Y`. The trace is the supremum (34.10)
  `Tr^U(f) = d ∨ ⋁ₙ c ∘ bⁿ ∘ a` in the extension order (`FiniteReturns.traceMap_extLE_iff`), where
  the domain is the union of the domains (`FiniteReturns.extent_traceMap`) and the value on each
  summand is the value of that summand. The summands have disjoint domains
  (`FiniteReturns.direct_loop_disjoint`, `FiniteReturns.loop_length_unique`). No union of the
  powers `bⁿ` alone is used. The formula holds for the underlying partial maps of the trace on
  `KΣ` (`AlgebraTrace.traceHom_arrow`, `AlgebraTrace.traceHom_extLE_iff`).
* **The trace is an algebra morphism** `[X + U, L_Σ(Y + U)]Σ → [X, L_Σ Y]Σ`
  (`AlgebraTrace.traceMorphism`, `AlgebraTrace.name_traceMorphism`), and it commutes with
  substitution in parameters (`AlgebraTrace.traceWith_substitute`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## The execution formula in `E` -/

namespace FiniteReturns

open PartialMapClassifier (bind bind_value unit_bind bind_unit pairWith pairWith_value)

variable {S T U W X Y Z : C} {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (hN : Overt ρ σ 𝒩.N) [HasFiniteCoproducts C]
variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- (34.9) in `E`: `Tr^U(f) = [η_Y, (f ι_U)‡]⋆ f ι_X`. -/
def traceMap : X ⟶ (L Y).obj :=
  (coprod.inl ≫ f) ≫ bind hD L (coprod.desc (L Y).defined (iterate hD hb hN (coprod.inr ≫ f)))

/-- The branch `d : X ⇀ Y`. -/
abbrev branchD : X ⟶ (L Y).obj := exitMap hD hb (coprod.inl ≫ f)

/-- The branch `a : X ⇀ U`. -/
abbrev branchA : X ⟶ (L U).obj := nextMap hD hb (coprod.inl ≫ f)

/-- The branch `b : U ⇀ U`. -/
abbrev branchB : U ⟶ (L U).obj := nextMap hD hb (coprod.inr ≫ f)

/-- The branch `c : U ⇀ Y`. -/
abbrev branchC : U ⟶ (L Y).obj := exitMap hD hb (coprod.inr ≫ f)

variable (𝒩) in
/-- The partial maps `c ∘ bⁿ ∘ a : X ⇀ Y`, indexed by `n`. -/
def loopMap : 𝒩.N ⊗ X ⟶ (L Y).obj :=
  (pairWith L (fst 𝒩.N X) (snd 𝒩.N X ≫ branchA hD hb f) ≫
    bind hD L (power 𝒩 hD (branchB hD hb f))) ≫ bind hD L (branchC hD hb f)

/-- `c(bⁿ(a(x))) = y` exactly when `a(x) = u` and `f ι_U` returns `y` from `u` after `n` steps. -/
theorem loopMap_value (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    lift n x ≫ loopMap 𝒩 hD hb f = y ≫ (L Y).defined ↔
      ∃ u : T ⟶ U, x ≫ branchA hD hb f = u ≫ (L U).defined ∧
        ReturnsIn L 𝒩 (coprod.inr ≫ f) n u y := by
  have e : lift n x ≫ pairWith L (fst 𝒩.N X) (snd 𝒩.N X ≫ branchA hD hb f) =
      pairWith L n (x ≫ branchA hD hb f) := by
    rw [pairWith, pairWith, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
  rw [loopMap, ← Category.assoc, ← Category.assoc, e, bind_value]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨u, hu, hp⟩ := (pairWith_bind_value hD _ _ _ _).mp hv
    exact ⟨u, hu, (returnsIn_iff_power hD hb _ n u y).mpr
      ((bind_value hD L _ _ _).mpr ⟨v, hp, h⟩)⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨v, hp, h'⟩ := (bind_value hD L _ _ _).mp ((returnsIn_iff_power hD hb _ n u y).mp h)
    exact ⟨v, (pairWith_bind_value hD _ _ _ _).mpr ⟨u, hu, hp⟩, h'⟩

/-- A direct exit is a value of the trace. -/
theorem traceMap_of_direct {x : T ⟶ X} {y : T ⟶ Y}
    (h : x ≫ branchD hD hb f = y ≫ (L Y).defined) :
    x ≫ traceMap hD hb hN f = y ≫ (L Y).defined := by
  rw [exitMap_value] at h
  rw [traceMap, ← Category.assoc, h, Category.assoc, unit_bind, Category.assoc, coprod.inl_desc]

/-- After entering the interface at `u` the trace is the iteration of the `U`-branch. -/
theorem traceMap_of_enter {x : T ⟶ X} {u : T ⟶ U}
    (h : x ≫ branchA hD hb f = u ≫ (L U).defined) :
    x ≫ traceMap hD hb hN f = u ≫ iterate hD hb hN (coprod.inr ≫ f) := by
  rw [nextMap_value] at h
  rw [traceMap, ← Category.assoc, h, Category.assoc, unit_bind, Category.assoc, coprod.inr_desc]

/-- A complete entry–loop–exit path gives a value of the trace. -/
theorem traceMap_of_loop {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y : T ⟶ Y}
    (h : lift n x ≫ loopMap 𝒩 hD hb f = y ≫ (L Y).defined) :
    x ≫ traceMap hD hb hN f = y ≫ (L Y).defined := by
  obtain ⟨u, hu, hr⟩ := (loopMap_value hD hb f n x y).mp h
  rw [traceMap_of_enter hD hb hN f hu]
  exact (iterate_value hD hb hN _ u y).mpr ⟨n, hr⟩

/-- A value of the trace comes from a direct exit or from a complete path. -/
theorem traceMap_cases {x : T ⟶ X} {y : T ⟶ Y}
    (h : x ≫ traceMap hD hb hN f = y ≫ (L Y).defined) {Γ : C} {R : Subobject Γ} {q : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T),
      (e ≫ x) ≫ branchD hD hb f = (e ≫ y) ≫ (L Y).defined → R.Factors (e ≫ q))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      lift n (e ≫ x) ≫ loopMap 𝒩 hD hb f = (e ≫ y) ≫ (L Y).defined → R.Factors (e ≫ q)) :
    R.Factors q := by
  have h' := h
  rw [traceMap, ← Category.assoc, bind_value] at h'
  obtain ⟨w, hw, -⟩ := h'
  refine exit_or_next hD hb (coprod.inl ≫ f) hw (fun S e y' hy' => h₁ e ?_)
    (fun S e u hu => ?_)
  · have k := traceMap_of_direct hD hb hN f hy'
    rw [Category.assoc, h, ← Category.assoc] at k
    rw [hy', (cancel_mono _).mp k]
  · have k := traceMap_of_enter hD hb hN f hu
    rw [Category.assoc, h, ← Category.assoc] at k
    obtain ⟨n, hn⟩ := (iterate_value hD hb hN _ u (e ≫ y)).mp k.symm
    exact h₂ e n ((loopMap_value hD hb f n (e ≫ x) (e ≫ y)).mpr ⟨u, hu, hn⟩)

/-- **The execution formula (34.10), domains**: the domain of the trace is the union of the domain
of `d` and of the domains of the composites `c ∘ bⁿ ∘ a`. -/
theorem extent_traceMap : Partial.extent (traceMap hD hb hN f) =
    Truth.disj ρ (Partial.extent (branchD hD hb f))
      (existsOn 𝒩.N (Partial.extent (loopMap 𝒩 hD hb f))) := by
  refine le_antisymm (le_iff_holds.mpr fun T x hx => ?_) (le_iff_holds.mpr fun T x hx => ?_)
  · obtain ⟨y, hy⟩ := (Partial.factors_extent _ x).mp hx
    refine traceMap_cases hD hb hN f hy (fun S e h => Truth.disj_inl _ ?_)
      (fun S e n h => Truth.disj_inr _ ?_)
    · exact (Partial.factors_extent _ _).mpr ⟨_, h⟩
    · refine (holds_existsOn _ _).mpr (Locally.here ⟨n, (Partial.factors_extent _ _).mpr
        ⟨e ≫ y, ?_⟩⟩)
      rw [Category.id_comp]
      exact h
  · refine FiniteSums.disj_cases hx (fun S e h => ?_) (fun S e h => ?_)
    · obtain ⟨y, hy⟩ := (Partial.factors_extent _ _).mp h
      exact (Partial.factors_extent _ _).mpr ⟨y, traceMap_of_direct hD hb hN f hy⟩
    · refine (locally_holds_iff _ _).mp (((holds_existsOn _ _).mp h).map fun S' e' ⟨n, hn⟩ => ?_)
      obtain ⟨y, hy⟩ := (Partial.factors_extent _ _).mp hn
      exact (Partial.factors_extent _ _).mpr ⟨y, traceMap_of_loop hD hb hN f hy⟩

/-- **The execution formula (34.10)**: `Tr^U(f) = d ∨ ⋁ₙ c ∘ bⁿ ∘ a` is the supremum in the
extension order of partial maps. -/
theorem traceMap_extLE_iff (t : X ⟶ (L Y).obj) :
    ExtLE (traceMap hD hb hN f) t ↔
      ExtLE (branchD hD hb f) t ∧ ExtLE (loopMap 𝒩 hD hb f) (snd 𝒩.N X ≫ t) := by
  constructor
  · refine fun h => ⟨fun T x y hy => h x y (traceMap_of_direct hD hb hN f hy),
      fun T z y hy => ?_⟩
    have ez : z = lift (z ≫ fst _ _) (z ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [ez] at hy
    rw [← Category.assoc]
    exact h _ y (traceMap_of_loop hD hb hN f hy)
  · rintro ⟨h₁, h₂⟩ T x y hy
    let R : Subobject (X ⊗ Y) := equalizerSubobject (fst _ _ ≫ t) (snd _ _ ≫ (L Y).defined)
    have hR : ∀ {T : C} (x : T ⟶ X) (y : T ⟶ Y), R.Factors (lift x y) ↔
        x ≫ t = y ≫ (L Y).defined := fun x y => by
      rw [equalizerSubobject_factors_iff, lift_fst_assoc, lift_snd_assoc]
    refine (hR x y).mp (traceMap_cases hD hb hN f hy (fun S e h => ?_) (fun S e n h => ?_))
    · rw [comp_lift, hR]
      exact h₁ _ _ h
    · rw [comp_lift, hR]
      have k := h₂ _ _ h
      rwa [lift_snd_assoc] at k

/-- **The summands of (34.10) are disjoint**: a direct exit excludes a path through the
interface. -/
theorem direct_loop_disjoint {n : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y}
    (h : x ≫ branchD hD hb f = y ≫ (L Y).defined)
    (h' : lift n x ≫ loopMap 𝒩 hD hb f = y' ≫ (L Y).defined) : Truth.Degenerate ρ T := by
  obtain ⟨u, hu, -⟩ := (loopMap_value hD hb f n x y').mp h'
  exact exit_next_disjoint hD hb _ h hu

/-- **The summands of (34.10) are disjoint**: the length of a path is determined by its start. -/
theorem loop_length_unique {n m : T ⟶ 𝒩.N} {x : T ⟶ X} {y y' : T ⟶ Y}
    (h : lift n x ≫ loopMap 𝒩 hD hb f = y ≫ (L Y).defined)
    (h' : lift m x ≫ loopMap 𝒩 hD hb f = y' ≫ (L Y).defined) : n = m := by
  obtain ⟨u, hu, hr⟩ := (loopMap_value hD hb f n x y).mp h
  obtain ⟨u', hu', hr'⟩ := (loopMap_value hD hb f m x y').mp h'
  obtain rfl : u = u' := (cancel_mono (L U).defined).mp (hu.symm.trans hu')
  exact returnsIn_length_unique hr hr'

/-- **The trace on `Kl(L_Σ)` over `E`**, for all objects of the ambient topos. -/
def ambientTrace : letI := (kleisliCoproducts (PartialMapClassifier.liftingMonad hD L)).monoidal
    letI := (kleisliCoproducts (PartialMapClassifier.liftingMonad hD L)).symmetric
    SymmetricTrace (Kleisli (PartialMapClassifier.liftingMonad hD L)) :=
  (completeElgot hD hb hN).kleisliTrace

theorem ambientTrace_of :
    (letI := (kleisliCoproducts (PartialMapClassifier.liftingMonad hD L)).monoidal;
      letI := (kleisliCoproducts (PartialMapClassifier.liftingMonad hD L)).symmetric;
      (ambientTrace (L := L) hD hb hN).trace (X := .mk _ X) (Y := .mk _ Y) (.mk _ U)
        (.mk f)).of = traceMap hD hb hN f := by
  refine ((completeElgot hD hb hN).kleisliTrace_of f).trans ?_
  rw [kleisliExt_lifting, traceMap, Category.assoc]
  rfl

end FiniteReturns

/-! ## The trace on `KΣ` -/

namespace AlgebraTrace

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion AlgebraIteration FiniteReturns
open Partial (algebraMonad)
open PartialMapClassifier (bind bind_value unit_bind bind_unit liftingFunctor)

variable {T : C} {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable {X Y Z U P Q X' : (submonad ρ σ).Algebra}

variable (L) in
/-- **Theorem 34.13: the execution trace of `(KΣ, +, 0)`.** -/
def executionTrace : letI := (kleisliCoproducts (algebraMonad hD L)).monoidal
    letI := (kleisliCoproducts (algebraMonad hD L)).symmetric
    SymmetricTrace (Kleisli (algebraMonad hD L)) :=
  (AlgebraIteration.completeElgot L hD hb hN).kleisliTrace

/-- The right side of (34.9), as a morphism of algebras. -/
def traceHom (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) : X ⟶ (algebraMonad hD L).obj Y :=
  coprod.inl ≫ f ≫ kleisliExt (algebraMonad hD L) (coprod.desc ((algebraMonad hD L).η.app Y)
    (iterateHom hD hb hN (coprod.inr ≫ f)))

/-- (34.9): `Tr^U(f) = [η_Y, (f ι_U)‡]⋆ f ι_X`. -/
theorem executionTrace_of (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    (letI := (kleisliCoproducts (algebraMonad hD L)).monoidal;
      letI := (kleisliCoproducts (algebraMonad hD L)).symmetric;
      (executionTrace L hD hb hN).trace (X := .mk _ X) (Y := .mk _ Y) (.mk _ U)
        (.mk f)).of = traceHom hD hb hN f :=
  (AlgebraIteration.completeElgot L hD hb hN).kleisliTrace_of f

/-! ### The underlying partial maps -/

/-- The underlying arrow `|X| + |U| → L_Σ(|Y| + |U|)` in `E`. -/
def carrierMap (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    X.A.carrier ⨿ U.A.carrier ⟶ (L (Y.A.carrier ⨿ U.A.carrier)).obj :=
  (splitIso hb X U).inv ≫ f.f.arrow ≫ (liftingFunctor hD L).map (split hb Y U)

theorem inl_carrierMap (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    coprod.inl ≫ carrierMap hD hb f = (coprod.inl ≫ f : X ⟶ _).f.arrow ≫
      (liftingFunctor hD L).map (split hb Y U) := by
  have h : coprod.inl ≫ (splitIso hb X U).inv = (coprod.inl : X ⟶ X ⨿ U).f.arrow :=
    coprod.inl_desc _ _
  rw [carrierMap, ← Category.assoc, h, comp_f_arrow]
  exact (Category.assoc _ _ _).symm

theorem inr_carrierMap (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    coprod.inr ≫ carrierMap hD hb f = equationArrow hD hb (coprod.inr ≫ f : U ⟶ _) := by
  have h : coprod.inr ≫ (splitIso hb X U).inv = (coprod.inr : U ⟶ X ⨿ U).f.arrow :=
    coprod.inr_desc _ _
  rw [carrierMap, ← Category.assoc, h, equationArrow, comp_f_arrow]
  exact (Category.assoc _ _ _).symm

/-- The underlying arrow of `[a, b]⋆ f`, for `f : X → L_Σ(Y + U)`. -/
theorem bind_desc_arrow' (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ U))
    (a : Y ⟶ (algebraMonad hD L).obj Z) (b : U ⟶ (algebraMonad hD L).obj Z) :
    (f ≫ kleisliExt (algebraMonad hD L) (coprod.desc a b)).f.arrow =
      (f.f.arrow ≫ (liftingFunctor hD L).map (split hb Y U)) ≫
        bind hD L (coprod.desc a.f.arrow b.f.arrow) := by
  rw [comp_f_arrow, kleisliExt_arrow, desc_arrow hb, ← FiniteReturns.map_bind]
  exact (Category.assoc _ _ _).symm

/-- **The trace on `KΣ` is the trace of the underlying partial maps.** -/
theorem traceHom_arrow (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    (traceHom hD hb hN f).f.arrow = traceMap hD hb hN (carrierMap hD hb f) := by
  have e : traceHom hD hb hN f = (coprod.inl ≫ f : X ⟶ _) ≫ kleisliExt (algebraMonad hD L)
      (coprod.desc ((algebraMonad hD L).η.app Y) (iterateHom hD hb hN (coprod.inr ≫ f))) :=
    (Category.assoc _ _ _).symm
  rw [e, bind_desc_arrow' hD hb, eta_f_arrow, iterateHom_arrow, traceMap, inl_carrierMap,
    inr_carrierMap]

/-- **The execution formula (34.10) on `KΣ`**: on the underlying partial maps the trace is the
supremum `d ∨ ⋁ₙ c ∘ bⁿ ∘ a`. -/
theorem traceHom_extLE_iff (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U))
    (t : X.A.carrier ⟶ (L Y.A.carrier).obj) : ExtLE (traceHom hD hb hN f).f.arrow t ↔
      ExtLE (branchD hD hb (carrierMap hD hb f)) t ∧
        ExtLE (loopMap 𝒩 hD hb (carrierMap hD hb f)) (snd 𝒩.N X.A.carrier ≫ t) := by
  rw [traceHom_arrow]
  exact traceMap_extLE_iff hD hb hN _ t

/-- The domain of the trace on `KΣ` is the union of the disjoint domains of (34.10). -/
theorem extent_traceHom (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    Partial.extent (traceHom hD hb hN f).f.arrow =
      Truth.disj ρ (Partial.extent (branchD hD hb (carrierMap hD hb f)))
        (existsOn 𝒩.N (Partial.extent (loopMap 𝒩 hD hb (carrierMap hD hb f)))) := by
  rw [traceHom_arrow]
  exact extent_traceMap hD hb hN _

/-! ### The trace as an algebra morphism -/

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- Restriction `[X', Z]Σ → [X, Z]Σ` along `g : X → X'`. -/
def restrict (g : X ⟶ X') (Z : (submonad ρ σ).Algebra) :
    (submonad ρ σ).functionAlgebra X' Z ⟶ (submonad ρ σ).functionAlgebra X Z :=
  curry (hasProducts σ) (mapRight ((submonad ρ σ).functionAlgebra X' Z) g ≫
    (submonad ρ σ).eval X' Z)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem value_restrict (g : X ⟶ X') (Z : (submonad ρ σ).Algebra)
    (f : T ⟶ ((submonad ρ σ).functionAlgebra X' Z).A.carrier) (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt X Z (f ≫ (restrict g Z).f.arrow) x =
      (submonad ρ σ).valueAt X' Z f (x ≫ g.f.arrow) := by
  refine (value_curry (hasProducts σ) _ f x).trans ?_
  change lift f x ≫ lift (fst _ _) (snd _ _ ≫ g.f.arrow) ≫
    ((submonad ρ σ).eval X' Z).f.arrow = _
  rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, lift_eval]

variable (L X Y U)

/-- The algebra `[X, L_Σ(Y + U)]Σ`. -/
abbrev entries : (submonad ρ σ).Algebra :=
  (submonad ρ σ).functionAlgebra X ((algebraMonad hD L).obj (Y ⨿ U))

/-- `((f, a), x) ↦ [η_Y, a]⋆ (f x)`, for `f ∈ [X, L_Σ(Y + U)]Σ` and `a ∈ [U, L_Σ Y]Σ`. -/
def enterValue : (submonad ρ σ).productAlgebra
    ((submonad ρ σ).productAlgebra (entries L hD X Y U) (solutions L hD U Y)) X ⟶
      (algebraMonad hD L).obj Y :=
  (submonad ρ σ).productLift
    ((submonad ρ σ).productFirst _ X ≫
      (submonad ρ σ).productSecond (entries L hD X Y U) (solutions L hD U Y))
    ((submonad ρ σ).productLift ((submonad ρ σ).productFirst _ X ≫
        (submonad ρ σ).productFirst (entries L hD X Y U) (solutions L hD U Y))
      ((submonad ρ σ).productSecond _ X) ≫
        (submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ U))) ≫
    AlgebraLift.strength L hD (solutions L hD U Y) (Y ⨿ U) ≫
      kleisliExt (algebraMonad hD L) (copair L hD U Y)

/-- `(f, a) ↦ [η_Y, a]⋆ f`, as an algebra morphism. -/
def enter : (submonad ρ σ).productAlgebra (entries L hD X Y U) (solutions L hD U Y) ⟶
    solutions L hD X Y :=
  curry (hasProducts σ) (enterValue L hD X Y U)

/-- **Theorem 34.13: the trace is an algebra morphism**
`[X + U, L_Σ(Y + U)]Σ → [X, L_Σ Y]Σ`, by (34.9). -/
def traceMorphism : entries L hD (X ⨿ U) Y U ⟶ solutions L hD X Y :=
  (submonad ρ σ).productLift (restrict coprod.inl ((algebraMonad hD L).obj (Y ⨿ U)))
    (restrict coprod.inr ((algebraMonad hD L).obj (Y ⨿ U)) ≫ iterationMap L hD U Y hb hN) ≫
      enter L hD X Y U

variable {L X Y U}

omit [HasFiniteCoproducts C] in
theorem value_enter (f : T ⟶ (entries L hD X Y U).A.carrier)
    (a : T ⟶ (solutions L hD U Y).A.carrier) (x : T ⟶ X.A.carrier) :
    solValue hD (lift f a ≫ (enter L hD X Y U).f.arrow) x =
      lift a ((submonad ρ σ).valueAt X ((algebraMonad hD L).obj (Y ⨿ U)) f x) ≫
        PartialMapClassifier.strength L _ _ ≫ bind hD L (copair L hD U Y).f.arrow := by
  refine (value_curry (hasProducts σ) (enterValue L hD X Y U) (lift f a) x).trans ?_
  have e : lift (lift f a) x ≫ lift (fst _ _ ≫ snd _ _)
      (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
        ((submonad ρ σ).eval X ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow) =
      lift a ((submonad ρ σ).valueAt X ((algebraMonad hD L).obj (Y ⨿ U)) f x) := by
    rw [comp_lift, lift_fst_assoc, lift_snd, ← Category.assoc, comp_lift, lift_fst_assoc,
      lift_fst, lift_snd, lift_eval]
  rw [← kleisliExt_arrow, ← e, Category.assoc]
  rfl

omit [HasFiniteCoproducts C] in
/-- (34.9) at generalized elements: `Tr(f)(x) = [η_Y, (f ι_U)‡]⋆ (f (ι_X x))`. -/
theorem value_traceMorphism (f : T ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
    (x : T ⟶ X.A.carrier) :
    solValue hD (f ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x =
      lift ((f ≫ (restrict (coprod.inr : U ⟶ X ⨿ U)
          ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow) ≫ (iterationMap L hD U Y hb hN).f.arrow)
        ((submonad ρ σ).valueAt (X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) f
          (x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow)) ≫
        PartialMapClassifier.strength L _ _ ≫ bind hD L (copair L hD U Y).f.arrow := by
  have e : f ≫ (traceMorphism L hD hb hN X Y U).f.arrow =
      lift (f ≫ (restrict (coprod.inl : X ⟶ X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow)
        ((f ≫ (restrict (coprod.inr : U ⟶ X ⨿ U)
          ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow) ≫
            (iterationMap L hD U Y hb hN).f.arrow) ≫ (enter L hD X Y U).f.arrow := by
    change f ≫ lift _ (_ ≫ _) ≫ (enter L hD X Y U).f.arrow = _
    rw [← Category.assoc, comp_lift, ← Category.assoc]
  refine (congrArg (fun t => solValue hD t x) e).trans ((value_enter hD _ _ x).trans ?_)
  rw [value_restrict]

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
/-- The name `1 → [X, Z]Σ` of a morphism of algebras. -/
def name (g : X ⟶ Z) : (submonad ρ σ).terminalAlgebra ⟶ (submonad ρ σ).functionAlgebra X Z :=
  curry (hasProducts σ) ((submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra X ≫ g)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem value_name (g : X ⟶ Z) (t : T ⟶ (submonad ρ σ).terminalAlgebra.A.carrier)
    (x : T ⟶ X.A.carrier) :
    (submonad ρ σ).valueAt X Z (t ≫ (name g).f.arrow) x = x ≫ g.f.arrow := by
  refine (value_curry (hasProducts σ) _ t x).trans ?_
  change lift t x ≫ snd _ _ ≫ g.f.arrow = _
  rw [lift_snd_assoc]

include hb in
/-- If `a` names `k : U → L_Σ Y` then `[η_Y, a]⋆ v = [η_Y, k]⋆ v`. -/
theorem bind_copair_eq (a : T ⟶ (solutions L hD U Y).A.carrier)
    (k : U ⟶ (algebraMonad hD L).obj Y)
    (ha : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ U.A.carrier), solValue hD (e ≫ a) u = u ≫ k.f.arrow)
    (v : T ⟶ (L (Y ⨿ U).A.carrier).obj) :
    lift a v ≫ PartialMapClassifier.strength L _ _ ≫ bind hD L (copair L hD U Y).f.arrow =
      v ≫ bind hD L (coprod.desc ((algebraMonad hD L).η.app Y) k).f.arrow := by
  have key : ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ (Y ⨿ U).A.carrier),
      lift (e ≫ a) w ≫ (copair L hD U Y).f.arrow =
        w ≫ (coprod.desc ((algebraMonad hD L).η.app Y) k).f.arrow := by
    intro S e w
    refine (AlgebraLift.coprod_isDisjointUnion hb Y U).hom_ext_cases w ?_ ?_
    · intro S' e' y hy
      have h := congrArg (fun m => y ≫ m.f.arrow)
        (coprod.inl_desc ((algebraMonad hD L).η.app Y) k)
      rw [← Category.assoc, comp_lift, hy, lift_inl_copair, ← Category.assoc e', hy,
        Category.assoc]
      exact h.symm
    · intro S' e' u hu
      have h := congrArg (fun m => u ≫ m.f.arrow)
        (coprod.inr_desc ((algebraMonad hD L).η.app Y) k)
      rw [← Category.assoc, comp_lift, hu, lift_inr_copair, ← Category.assoc e' e, ha,
        ← Category.assoc e' w, hu, Category.assoc]
      exact h.symm
  refine PartialMapClassifier.hom_ext _ fun {S} e y => ?_
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, bind_value, bind_value]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [Partial.strength_value, comp_lift, lift_fst, lift_snd] at hp
    obtain ⟨hp₁, hp₂⟩ := hp
    refine ⟨p ≫ snd _ _, hp₂, ?_⟩
    rw [← key e, hp₁, ← comp_lift, lift_fst_snd, Category.comp_id, h]
  · rintro ⟨w, hw, h⟩
    refine ⟨lift (e ≫ a) w, ?_, ?_⟩
    · rw [Partial.strength_value, comp_lift, lift_fst, lift_snd, lift_fst, lift_snd]
      exact ⟨rfl, hw⟩
    · rw [key e, h]

/-- **The trace morphism computes the trace on `KΣ`**: it sends the name of `f` to the name of
`Tr^U(f)`. -/
theorem name_traceMorphism (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    name f ≫ traceMorphism L hD hb hN X Y U = name (traceHom hD hb hN f) := by
  refine function_hom_ext fun T t x => ?_
  have e : t ≫ (name f ≫ traceMorphism L hD hb hN X Y U).f.arrow =
      (t ≫ (name f).f.arrow) ≫ (traceMorphism L hD hb hN X Y U).f.arrow :=
    (Category.assoc _ _ _).symm
  refine (congrArg (fun s => solValue hD s x) e).trans
    ((value_traceMorphism hD hb hN _ x).trans ?_)
  rw [value_name, value_name]
  have hk : ∀ ⦃S : C⦄ (d : S ⟶ T) (u : S ⟶ U.A.carrier), solValue hD
      (d ≫ ((t ≫ (name f).f.arrow) ≫ (restrict (coprod.inr : U ⟶ X ⨿ U)
        ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow) ≫ (iterationMap L hD U Y hb hN).f.arrow) u =
        u ≫ (iterateHom hD hb hN (coprod.inr ≫ f : U ⟶ _)).f.arrow := by
    intro S d u
    let g : S ⟶ (equations L hD U Y).A.carrier := (d ≫ t) ≫ (name (coprod.inr ≫ f : U ⟶ _)).f.arrow
    have eg : d ≫ ((t ≫ (name f).f.arrow) ≫ (restrict (coprod.inr : U ⟶ X ⨿ U)
        ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow) = g := by
      have hg : name f ≫ restrict (coprod.inr : U ⟶ X ⨿ U) ((algebraMonad hD L).obj (Y ⨿ U)) =
          name (coprod.inr ≫ f : U ⟶ _) := by
        refine function_hom_ext fun T t x => ?_
        have e' : t ≫ (name f ≫ restrict (coprod.inr : U ⟶ X ⨿ U)
            ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow = (t ≫ (name f).f.arrow) ≫
              (restrict (coprod.inr : U ⟶ X ⨿ U)
                ((algebraMonad hD L).obj (Y ⨿ U))).f.arrow := (Category.assoc _ _ _).symm
        rw [e', value_restrict, value_name, value_name]
        exact Category.assoc _ _ _
      have h := congrArg (fun m => (d ≫ t) ≫ m.f.arrow) hg
      refine Eq.trans ?_ h
      change d ≫ (t ≫ (name f).f.arrow) ≫ _ = (d ≫ t) ≫ (name f).f.arrow ≫ _
      simp only [Category.assoc]
    have h₁ := value_iterationMap hD hb hN g u
    rw [← eg, Category.assoc d] at h₁
    refine h₁.trans ?_
    have h₂ := congrArg (fun m => lift (d ≫ t) u ≫ m) (iterateWith_arrow hD hb hN
      ((submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra U ≫ (coprod.inr ≫ f : U ⟶ _)))
    have h₃ : lift (d ≫ t) u ≫ (iterateWith hD hb hN ((submonad ρ σ).productSecond
        (submonad ρ σ).terminalAlgebra U ≫ (coprod.inr ≫ f : U ⟶ _))).f.arrow =
          solValue hD (g ≫ (iterationMap L hD U Y hb hN).f.arrow) u := by
      refine (value_uncurry _ (d ≫ t) u).trans ?_
      exact congrArg (fun s => solValue hD s u) (Category.assoc _ _ _).symm
    rw [eg, ← value_iterationMap, ← h₃, iterateHom_arrow, h₂]
    have h₄ : ((submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra U ≫
        (coprod.inr ≫ f : U ⟶ _)).f.arrow ≫ (liftingFunctor hD L).map (split hb Y U) =
          snd (submonad ρ σ).terminalAlgebra.A.carrier U.A.carrier ≫
            equationArrow hD hb (coprod.inr ≫ f : U ⟶ _) := Category.assoc _ _ _
    refine (congrArg (fun m => lift (d ≫ t) u ≫ iterateFamily hD hb hN m) h₄).trans ?_
    refine (congrArg (fun m => lift (d ≫ t) u ≫ m)
      (iterateFamily_const hD hb hN (equationArrow hD hb (coprod.inr ≫ f : U ⟶ _)))).trans ?_
    rw [lift_snd_assoc]
  refine (bind_copair_eq hD hb _ _ hk _).trans ?_
  rw [← kleisliExt_arrow]
  change _ = x ≫ (coprod.inl : X ⟶ X ⨿ U).f.arrow ≫ f.f.arrow ≫ _
  simp only [Category.assoc]
  rfl

/-! ### Parameters -/

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem curry_mapLeft (h : Q ⟶ P) (f : (submonad ρ σ).productAlgebra P X ⟶ Z) :
    curry (hasProducts σ) (mapLeft h X ≫ f) = h ≫ curry (hasProducts σ) f := by
  refine function_hom_ext fun T q x => ?_
  have e : q ≫ (h ≫ curry (hasProducts σ) f).f.arrow =
      (q ≫ h.f.arrow) ≫ (curry (hasProducts σ) f).f.arrow := (Category.assoc _ _ _).symm
  rw [value_curry, e, value_curry]
  change lift q x ≫ lift (fst _ _ ≫ h.f.arrow) (snd _ _) ≫ f.f.arrow = _
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

omit [HasFiniteCoproducts C] [HasFiniteCoproducts (submonad ρ σ).Algebra] in
theorem uncurry_comp (h : Q ⟶ P) (g : P ⟶ (submonad ρ σ).functionAlgebra X Z) :
    uncurry (h ≫ g) = mapLeft h X ≫ uncurry g := by
  rw [← uncurry_curry (hasProducts σ) (mapLeft h X ≫ uncurry g), curry_mapLeft, curry_uncurry]

/-- **The trace with a parameter**, of `f : P × (X + U) → L_Σ(Y + U)`. -/
def traceWith (f : (submonad ρ σ).productAlgebra P (X ⨿ U) ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    (submonad ρ σ).productAlgebra P X ⟶ (algebraMonad hD L).obj Y :=
  uncurry (curry (hasProducts σ) f ≫ traceMorphism L hD hb hN X Y U)

omit [HasFiniteCoproducts C] in
/-- **Theorem 34.13: the trace is stable under substitution in parameters.** -/
theorem traceWith_substitute (h : Q ⟶ P)
    (f : (submonad ρ σ).productAlgebra P (X ⨿ U) ⟶ (algebraMonad hD L).obj (Y ⨿ U)) :
    traceWith hD hb hN (mapLeft h (X ⨿ U) ≫ f) = mapLeft h X ≫ traceWith hD hb hN f := by
  rw [traceWith, curry_mapLeft, Category.assoc, uncurry_comp, traceWith]

/-- At each point of the parameter object the trace with a parameter is the trace of the
instance. -/
theorem traceWith_point (p : (submonad ρ σ).terminalAlgebra ⟶ P)
    (f : (submonad ρ σ).productAlgebra P (X ⨿ U) ⟶ (algebraMonad hD L).obj (Y ⨿ U))
    (g : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U))
    (h : mapLeft p (X ⨿ U) ≫ f =
      (submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra (X ⨿ U) ≫ g) :
    mapLeft p X ≫ traceWith hD hb hN f =
      (submonad ρ σ).productSecond (submonad ρ σ).terminalAlgebra X ≫ traceHom hD hb hN g := by
  rw [← traceWith_substitute, h, traceWith]
  have k := name_traceMorphism hD hb hN g
  rw [name] at k
  rw [k, name, uncurry_curry]

end AlgebraTrace

end EffectiveDomainTheory
