import EffectiveDomainTheory.PartialFunctions.Guarded.ExtensionalClocks
import EffectiveDomainTheory.PartialFunctions.Guarded.CountedReturns
import EffectiveDomainTheory.PartialFunctions.IntrinsicHalting

/-!
# Clocks for evaluation (Corollary 36.16)

On `V = {(f, i) : P × N | f(i)↓}` every extensional clock `t : V → N` factors uniquely as

`t(f, i) = c(i, f(i))`, `c : N × N → N`   (36.4).

In particular this holds for the number `ℓ_h` of passages through the interface of any `h` whose
execution trace is evaluation, and every such `c` occurs in this way.

* `ModelPrinciples.evaluate`: evaluation `P × N ⇀ N`. `ModelPrinciples.singleton`: the singleton
  graph `[i ↦ y]`, which lies below `f` exactly when `f(i) = y`
  (`ModelPrinciples.singleton_relates`).
* **The factorization** `ModelPrinciples.existsUnique_evaluation_clock`, with parameters. With `i`
  as parameter, comparable partial functions have the same time (Theorem 36.15), and
  `c(i, y) = t([i ↦ y], i)`.
* **The number of passages** `ModelPrinciples.existsUnique_passages`: the return strata of the
  execution of `h` supply such a clock (`FiniteReturns.passages`).
* **Every `c` occurs.** `ModelPrinciples.programs` is the algebra `P`,
  `ModelPrinciples.programsOrderIso` identifies it with `[N, LΣ N]_Σ`, and so evaluation is an
  algebra morphism (`ModelPrinciples.evaluateHom`, `ModelPrinciples.evaluateHom_arrow`).
  `ModelPrinciples.exists_passages_eq`: there is an algebra morphism
  `h : (P × N) + U' → LΣ(N + U')`, with the interface `U' = N × N` and the countdown of
  `FiniteReturns.countStep`, whose trace is evaluation and whose number of passages is `c(i, f(i))`.
* **The first successful stage is not a clock.** `ModelPrinciples.stageTests`: the test at the stage
  zero requires both `f(i)` and `f(i + 1)` to be defined, and every subsequent test requires just
  `f(i)` to be defined. These observations increase to the termination predicate
  (`ModelPrinciples.stageTests_admissible`, `ModelPrinciples.stageTests_mono`,
  `ModelPrinciples.stageTests_union`). A clock selecting the first successful stage would take the
  value `1` on `[i ↦ y]` and `0` on its extension by `[i + 1 ↦ 0]`
  (`ModelPrinciples.SelectsFirstStage.values`), which contradicts (36.4)
  (`ModelPrinciples.not_selectsFirstStage`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic AbstractBasis OmegaFunctor
open ObservedDcpo (pts)
open NumeralObject (admissible_of_holds_iff)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {S T U Γ : C} {𝒩 : NumeralObject C}

namespace ModelPrinciples

open FunctionObject

variable (hM : ModelPrinciples ρ σ 𝒩) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-! ## Singleton graphs -/

/-- Evaluation `P × N ⇀ N` (the semantic partial evaluator of §30). -/
abbrev evaluate : (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N ⟶ (L 𝒩.N).obj :=
  usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L

/-- The partial function of a finite graph. -/
def ofGraph : (FiniteGraph.obj ρ 𝒩).carrier ⟶ (pts (observed σ 𝒩 hM.dominance) : C) :=
  (ComputationBasis.ofShape hM .graphs).basic.arrow

omit [HasFiniteCoproducts C] in
/-- `g ≤ f` exactly when every pair of `g` belongs to the graph of `f`. -/
theorem ofGraph_relates (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (f : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) :
    (computation σ 𝒩 hM.dominance).relates (g ≫ hM.ofGraph) f ↔
      (pres ρ 𝒩).Mem g (f ≫ (pts (observed σ 𝒩 hM.dominance)).arrow) := by
  refine ((ComputationBasis.ofShape hM .graphs).basic_relates g f).trans ?_
  have h : (ComputationBasis.ofShape hM .graphs).incl.arrow =
      (pts (observed σ 𝒩 hM.dominance)).arrow ≫ (pres ρ 𝒩).incl.arrow :=
    algebraicPointsIso_hom_arrow hM.dominance
      (FiniteGraph.isSemidecidableBasis 𝒩 hM.dominance hM.bot_mem hM.overt)
  rw [h, ← Category.assoc]
  rfl

omit [HasFiniteCoproducts C] in
/-- The value of a finite graph at `n` is `m` when `(n, m)` belongs to it. -/
theorem ofGraph_value (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) (n m : T ⟶ 𝒩.N)
    (h : FinitePower.Mem ρ (lift n m) (g ≫ FiniteGraph.code ρ 𝒩)) :
    lift (g ≫ hM.ofGraph) n ≫ hM.evaluate L = m ≫ (L 𝒩.N).defined :=
  (usem_value 𝒩 hM.dominance hM.bot_mem hM.overt L _ n m).mpr (mem_graph_of_mem 𝒩
    ((hM.ofGraph_relates g _).mp ((computation σ 𝒩 hM.dominance).refl _)) h)

/-- The singleton graph `[i ↦ y]` as a partial function. -/
def singleton : 𝒩.N ⊗ 𝒩.N ⟶ (pts (observed σ 𝒩 hM.dominance) : C) :=
  FiniteGraph.single 𝒩 ≫ hM.ofGraph

omit [HasFiniteCoproducts C] in
/-- **If `f(i) = y`, the singleton graph `[i ↦ y]` lies below `f`**, and conversely. -/
theorem singleton_relates (i y : T ⟶ 𝒩.N) (f : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) :
    (computation σ 𝒩 hM.dominance).relates (lift i y ≫ hM.singleton) f ↔
      lift f i ≫ hM.evaluate L = y ≫ (L 𝒩.N).defined := by
  rw [singleton, ← Category.assoc, ofGraph_relates, single_mem_iff, evaluate, usem_value]

omit [HasFiniteCoproducts C] in
/-- `[i ↦ y](n) = m` exactly when `n = i` and `m = y`. -/
theorem singleton_value (i y n m : T ⟶ 𝒩.N) :
    lift (lift i y ≫ hM.singleton) n ≫ hM.evaluate L = m ≫ (L 𝒩.N).defined ↔
      n = i ∧ m = y := by
  rw [← singleton_relates]
  refine Iff.trans (by rw [singleton, ← Category.assoc, ← Category.assoc]; exact Iff.rfl)
    (((ComputationBasis.ofShape hM .graphs).basic_fullyFaithful (lift n m ≫ FiniteGraph.single 𝒩)
      (lift i y ≫ FiniteGraph.single 𝒩)).trans ?_)
  refine (FiniteGraph.single_le_iff 𝒩 _ _).trans ?_
  rw [Category.assoc, FiniteGraph.mem_single_iff]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· ≫ fst _ _) h, by simpa using congrArg (· ≫ snd _ _) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [HasFiniteCoproducts C] in
/-- The point `([i ↦ y], i)` lies in the domain of evaluation. -/
theorem singleton_mem (e : (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N ⟶ (L 𝒩.N).obj)
    (he : e = hM.evaluate L) :
    (Partial.extent e).Factors (lift hM.singleton (fst 𝒩.N 𝒩.N)) := by
  subst he
  refine (Partial.factors_extent _ _).mpr ⟨snd _ _, ?_⟩
  have h := (hM.singleton_value L (fst 𝒩.N 𝒩.N) (snd 𝒩.N 𝒩.N) (fst _ _) (snd _ _)).mpr
    ⟨rfl, rfl⟩
  rwa [lift_fst_snd, Category.id_comp] at h

/-! ## The factorization of a clock -/

/-- The domain of evaluation, with its parameters `(i, γ)` collected. -/
private abbrev clockDomain (V : Subobject ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N)) (Γ : C) :
    (V : C) ⊗ Γ ⟶ (computation σ 𝒩 hM.dominance).carrier ⊗ (𝒩.N ⊗ Γ) :=
  V.arrow ▷ Γ ≫ (α_ _ _ _).hom

omit [HasFiniteCoproducts C] in
private theorem clockDomain_admissible
    (V : Subobject ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N)) (hV : Admissible ρ σ V) (Γ : C) :
    Admissible ρ σ (Subobject.mk (hM.clockDomain V Γ)) := by
  refine admissible_of_holds_iff (admissible_pullback ρ σ
    (α_ (pts (observed σ 𝒩 hM.dominance) : C) 𝒩.N Γ).inv
      (ComputationBasis.admissible_whisker V hV Γ)) fun T x => ?_
  refine (holds_pull _ _ _).trans ?_
  rw [Subobject.mk_factors_iff, Subobject.mk_factors_iff]
  refine exists_congr fun a => ?_
  change a ≫ V.arrow ▷ Γ = x ≫ (α_ _ _ _).inv ↔ a ≫ V.arrow ▷ Γ ≫ (α_ _ _ _).hom = x
  rw [Iso.eq_comp_inv, Category.assoc]

omit [HasFiniteCoproducts C] in
/-- **Corollary 36.16, the factorization.** Let `V = {(f, i) : P × N | f(i)↓}`. Every clock
`t : V → N`, with parameters, factors uniquely as `t(f, i) = c(i, f(i))`. The domain is written as
the domain of any description `e` of the evaluation `P × N ⇀ N`. -/
theorem existsUnique_evaluation_clock
    {e : (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N ⟶ (L 𝒩.N).obj} (he : e = hM.evaluate L)
    (t : (Partial.extent e : C) ⊗ Γ ⟶ 𝒩.N) :
    ∃! c : (𝒩.N ⊗ 𝒩.N) ⊗ Γ ⟶ 𝒩.N, ∀ ⦃T : C⦄ (v : T ⟶ (Partial.extent e : C)) (γ : T ⟶ Γ)
      (y : T ⟶ 𝒩.N), (v ≫ (Partial.extent e).arrow) ≫ e = y ≫ (L 𝒩.N).defined →
        lift v γ ≫ t = lift (lift ((v ≫ (Partial.extent e).arrow) ≫ snd _ _) y) γ ≫ c := by
  have hs := hM.singleton_mem L e he
  subst he
  let V := Partial.extent (hM.evaluate L)
  let s : 𝒩.N ⊗ 𝒩.N ⟶ (V : C) := V.factorThru _ hs
  have hsV : s ≫ V.arrow = lift hM.singleton (fst 𝒩.N 𝒩.N) := V.factorThru_arrow _ hs
  have hm := hM.clockDomain_admissible V
    (usem_extent_admissible 𝒩 hM.dominance hM.bot_mem hM.overt L) Γ
  have h₁ : ∀ {T : C} (v : T ⟶ (V : C)) (γ : T ⟶ Γ),
      lift v γ ≫ hM.clockDomain V Γ ≫ fst _ _ = (v ≫ V.arrow) ≫ fst _ _ := fun v γ => by
    simp [clockDomain]
  have h₂ : ∀ {T : C} (v : T ⟶ (V : C)) (γ : T ⟶ Γ),
      lift v γ ≫ hM.clockDomain V Γ ≫ snd _ _ = lift ((v ≫ V.arrow) ≫ snd _ _) γ := fun v γ => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [clockDomain]
  refine ⟨s ▷ Γ ≫ t, fun T v γ y hy => ?_, fun c' hc' => ?_⟩
  · let i : T ⟶ 𝒩.N := (v ≫ V.arrow) ≫ snd _ _
    have hsi : (lift i y ≫ s) ≫ V.arrow = lift (lift i y ≫ hM.singleton) i := by
      rw [Category.assoc, hsV, comp_lift, lift_fst]
    have rel : (computation σ 𝒩 hM.dominance).relates
        (lift (lift i y ≫ s) γ ≫ hM.clockDomain V Γ ≫ fst _ _)
        (lift v γ ≫ hM.clockDomain V Γ ≫ fst _ _) := by
      rw [h₁, h₁, hsi, lift_fst]
      refine (hM.singleton_relates L i y ((v ≫ V.arrow) ≫ fst _ _)).mpr ?_
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
      exact hy
    have par : lift (lift i y ≫ s) γ ≫ hM.clockDomain V Γ ≫ snd _ _ =
        lift v γ ≫ hM.clockDomain V Γ ≫ snd _ _ := by
      rw [h₂, h₂, hsi, lift_snd]
    rw [← Category.assoc, lift_whiskerRight]
    exact ((ComputationBasis.ofShape hM .graphs).clock_eq_of_relates hM hm t rel par).symm
  · have e₁ : (fst (𝒩.N ⊗ 𝒩.N) Γ ≫ s) ≫ (Partial.extent (hM.evaluate L)).arrow =
        fst _ _ ≫ lift hM.singleton (fst 𝒩.N 𝒩.N) := by rw [Category.assoc, hsV]
    have k := hc' (fst _ _ ≫ s) (snd _ _) (fst (𝒩.N ⊗ 𝒩.N) Γ ≫ snd _ _) (by
      rw [e₁, comp_lift]
      have h := (hM.singleton_value L (fst (𝒩.N ⊗ 𝒩.N) Γ ≫ fst _ _)
        (fst (𝒩.N ⊗ 𝒩.N) Γ ≫ snd _ _) _ _).mpr ⟨rfl, rfl⟩
      rwa [← comp_lift, lift_fst_snd, Category.comp_id] at h)
    rw [e₁, Category.assoc, lift_snd, ← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd,
      Category.id_comp] at k
    rw [← k]
    exact congrArg (· ≫ t) (CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (whiskerRight_fst s Γ).symm)
      ((lift_snd _ _).trans (whiskerRight_snd s Γ).symm))

/-- **The number of passages of any execution whose trace is evaluation.** For every feedback map
`h : (P × N) + U → LΣ(N + U)` with `Tr_U(h)` the evaluation, the number `ℓ_h` of passages through
the interface factors uniquely as `ℓ_h(f, i) = c(i, f(i))`. The number is read off the disjoint
return strata of the execution (`FiniteReturns.passages`). -/
theorem existsUnique_passages
    (h : ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) ⨿ U ⟶ (L (𝒩.N ⨿ U)).obj)
    (hh : FiniteReturns.traceMap hM.dominance hM.bot_mem hM.overt h = hM.evaluate L) :
    ∃! c : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N, ∀ ⦃T : C⦄
      (v : T ⟶ (Partial.extent (FiniteReturns.traceMap hM.dominance hM.bot_mem hM.overt h) : C))
      (y : T ⟶ 𝒩.N), (v ≫ Subobject.arrow _) ≫
          FiniteReturns.traceMap hM.dominance hM.bot_mem hM.overt h = y ≫ (L 𝒩.N).defined →
        v ≫ FiniteReturns.passages hM.dominance hM.bot_mem hM.overt h =
          lift ((v ≫ Subobject.arrow _) ≫ snd _ _) y ≫ c := by
  obtain ⟨c, hc, hu⟩ := hM.existsUnique_evaluation_clock L hh
    (fst _ (𝟙_ C) ≫ FiniteReturns.passages hM.dominance hM.bot_mem hM.overt h)
  refine ⟨lift (𝟙 _) (toUnit _) ≫ c, fun T v y hy => ?_, fun c' hc' => ?_⟩
  · have k := hc v (toUnit T) y hy
    rw [lift_fst_assoc] at k
    rw [k, comp_lift_assoc, Category.comp_id, comp_toUnit]
  · rw [← hu (fst _ _ ≫ c') fun T v γ y hy => by
      rw [lift_fst_assoc, lift_fst_assoc]; exact hc' v y hy, lift_fst_assoc, Category.id_comp]

/-! ## Every such `c` occurs -/

section Realization

open Admitted IdealSubmonad DiscreteFeedback AlgebraTrace
open Partial (algebraMonad)

/-- An algebra structure transported along an isomorphism of ordered objects. -/
def _root_.EffectiveDomainTheory.IdealSubmonad.algebraOfIso (D : IdealSubmonad ρ) {P : OmegaCat ρ}
    {X : D.Algebra} (φ : P ≅ X.A) : D.Algebra :=
  D.algebraOfSup ((D.map φ.hom ≫ X.a) ≫ φ.inv) (fun T x y h h' => by
      have e : φ.hom.arrow ≫ φ.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow φ.hom_inv_id
      have k := congrArg (· ≫ φ.inv.arrow) (D.algebra_separated X (φ.hom.map_rel h)
        (φ.hom.map_rel h'))
      have hx : ∀ z : T ⟶ P.carrier, (z ≫ φ.hom.arrow) ≫ φ.inv.arrow = z := fun z =>
        (Category.assoc ..).trans ((congrArg (z ≫ ·) e).trans (Category.comp_id z))
      exact (hx x).symm.trans (k.trans (hx y)))
    (by
      have h₁ : IsAdjoint (D.map φ.hom ≫ X.a) (D.unit X.A ≫ D.map φ.inv) :=
        Ideal.adjoint_comp (D.adjoint_map (OmegaFunctor.isAdjoint_of_iso φ))
          (D.algebra_sup_adjoint X)
      have h₂ := Ideal.adjoint_comp h₁ (OmegaFunctor.isAdjoint_of_iso φ.symm)
      have e : φ.hom ≫ D.unit X.A ≫ D.map φ.inv = D.unit P := by
        have hn : φ.inv ≫ D.unit P = D.unit X.A ≫ D.map φ.inv := D.monad.η.naturality φ.inv
        rw [← hn, Iso.hom_inv_id_assoc]
      rw [← e]
      exact h₂)

/-- **The algebra `P`**: the partial functions with their inclusion order and the suprema of
admitted ideals. -/
def programs : (submonad ρ σ).Algebra :=
  (submonad ρ σ).algebraOfIso (P := computation σ 𝒩 hM.dominance)
    (X := (submonad ρ σ).monad.free.obj (FiniteGraph.obj ρ 𝒩))
    (computationIso 𝒩 hM.dominance hM.bot_mem hM.overt)

omit [HasFiniteCoproducts C] in
theorem programs_A : (hM.programs).A = computation σ 𝒩 hM.dominance := rfl

omit [HasFiniteCoproducts C] in
/-- The order of `P` is the extension order of the evaluation. -/
theorem computation_relates_iff (I J : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) :
    (computation σ 𝒩 hM.dominance).relates I J ↔ ∀ ⦃S : C⦄ (d : S ⟶ T) (n m : S ⟶ 𝒩.N),
      lift (d ≫ I) n ≫ hM.evaluate L = m ≫ (L 𝒩.N).defined →
        lift (d ≫ J) n ≫ hM.evaluate L = m ≫ (L 𝒩.N).defined := by
  refine (OmegaCat.induced_relates ..).trans
    ((FunctionObject.rounded_relates_iff_graph 𝒩 _ _).trans ?_)
  constructor
  · intro h S d n m k
    rw [evaluate, usem_value] at k ⊢
    simpa only [Category.assoc] using h d (lift n m) (by simpa only [Category.assoc] using k)
  · intro h S d p k
    have k' := h d (p ≫ fst _ _) (p ≫ snd _ _)
    rw [evaluate, usem_value, usem_value, ← comp_lift, lift_fst_snd, Category.comp_id] at k'
    simpa only [Category.assoc] using k' (by simpa only [Category.assoc] using k)

/-- The transpose of the evaluation, `P → [N, LΣ N]_Σ`. -/
def toPartialMaps : (pts (observed σ 𝒩 hM.dominance) : C) ⟶
    (FiniteReturns.partialMaps L hM.dominance 𝒩.N 𝒩.N).A.carrier :=
  (FiniteReturns.exists_partialMap hM.dominance (hM.evaluate L)).choose

omit [HasFiniteCoproducts C] in
theorem valueOf_toPartialMaps (I : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) (n : T ⟶ 𝒩.N) :
    FiniteReturns.valueOf hM.dominance (I ≫ hM.toPartialMaps L) n = lift I n ≫ hM.evaluate L :=
  (FiniteReturns.exists_partialMap hM.dominance (hM.evaluate L)).choose_spec I n

/-- The inverse of the transpose. -/
def ofPartialMaps : (FiniteReturns.partialMaps L hM.dominance 𝒩.N 𝒩.N).A.carrier ⟶
    (pts (observed σ 𝒩 hM.dominance) : C) :=
  (FiniteReturns.partialMapsIso L hM.dominance 𝒩.N 𝒩.N).hom ≫
    (pointsIso σ 𝒩 hM.dominance L hM.bot_mem hM.overt).inv

omit [HasFiniteCoproducts C] in
theorem evaluate_ofPartialMaps
    (a : T ⟶ (FiniteReturns.partialMaps L hM.dominance 𝒩.N 𝒩.N).A.carrier) (n : T ⟶ 𝒩.N) :
    lift (a ≫ hM.ofPartialMaps L) n ≫ hM.evaluate L =
      FiniteReturns.valueOf hM.dominance a n := by
  have h : ∀ x : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C), lift x n ≫ hM.evaluate L =
      FunctionValue.app (x ≫ (pointsIso σ 𝒩 hM.dominance L hM.bot_mem hM.overt).hom) n :=
    fun x => by
    refine Eq.trans ?_ (FunctionValue.app_lam _ x n).symm
    rw [comp_lift_assoc, lift_snd, lift_fst]
  rw [h, ofPartialMaps, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    FiniteReturns.app_partialMapsIso]

/-- **`P ≅ [N, LΣ N]_Σ` as ordered objects** (Lemma 34.14 and Proposition 30.3): the latter has all
maps `N → LΣ N`, and its order is graph inclusion. -/
def programsOrderIso : computation σ 𝒩 hM.dominance ≅
    (FiniteReturns.partialMaps L hM.dominance 𝒩.N 𝒩.N).A where
  hom := OmegaFunctor.ofArrow (hM.toPartialMaps L) fun T I J h => by
    refine (FiniteReturns.partialMaps_relates hM.dominance _ _).mpr fun S d n m k => ?_
    rw [← Category.assoc, valueOf_toPartialMaps] at k ⊢
    exact (hM.computation_relates_iff L I J).mp h d n m k
  inv := OmegaFunctor.ofArrow (hM.ofPartialMaps L) fun T a b h => by
    refine (hM.computation_relates_iff L _ _).mpr fun S d n m k => ?_
    rw [← Category.assoc, evaluate_ofPartialMaps] at k ⊢
    exact (FiniteReturns.partialMaps_relates hM.dominance _ _).mp h d n m k
  hom_inv_id := OmegaFunctor.ext (by
    have h : ∀ ⦃S : C⦄ (d : S ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) (n : S ⟶ 𝒩.N),
        lift (d ≫ hM.toPartialMaps L ≫ hM.ofPartialMaps L) n ≫ hM.evaluate L =
          lift d n ≫ hM.evaluate L := fun S d n => by
      rw [← Category.assoc, evaluate_ofPartialMaps, valueOf_toPartialMaps]
    refine (submonad ρ σ).algebra_separated hM.programs
      ((hM.computation_relates_iff L _ _).mpr fun S d n m k => ?_)
      ((hM.computation_relates_iff L _ _).mpr fun S d n m k => ?_)
    · refine Eq.trans ?_ ((h d n).symm.trans k)
      exact congrArg (fun z => lift z n ≫ hM.evaluate L) (Category.comp_id d)
    · refine (h d n).trans (Eq.trans ?_ k)
      exact congrArg (fun z => lift z n ≫ hM.evaluate L) (Category.comp_id d).symm)
  inv_hom_id := OmegaFunctor.ext (FiniteReturns.partialMap_ext hM.dominance fun S d n => by
    refine (congrArg (FiniteReturns.valueOf hM.dominance · n) (Category.assoc d _ _).symm).trans ?_
    refine (hM.valueOf_toPartialMaps L _ n).trans ((hM.evaluate_ofPartialMaps L d n).trans ?_)
    exact congrArg (FiniteReturns.valueOf hM.dominance · n) (Category.comp_id d).symm)

/-- **Evaluation is an algebra morphism** `P × disc N → LΣ(disc N)`: the transpose is an isomorphism
of ordered objects, hence of algebras, and the evaluation of `[N, LΣ N]_Σ` belongs to `AΣ`. -/
def evaluateHom : (submonad ρ σ).productAlgebra hM.programs (disc ρ σ 𝒩.N) ⟶
    (algebraMonad hM.dominance L).obj (disc ρ σ 𝒩.N) :=
  uncurry ((submonad ρ σ).algebraIsoOfIso (X := hM.programs) (hM.programsOrderIso L)).hom

omit [HasFiniteCoproducts C] in
theorem evaluateHom_arrow : (hM.evaluateHom L).f.arrow = hM.evaluate L := by
  have h := value_uncurry
    ((submonad ρ σ).algebraIsoOfIso (X := hM.programs) (hM.programsOrderIso L)).hom
    (fst (pts (observed σ 𝒩 hM.dominance) : C) 𝒩.N) (snd _ _)
  have h' := h.trans (hM.valueOf_toPartialMaps L (fst _ 𝒩.N) (snd _ _))
  rw [lift_fst_snd, Category.id_comp] at h'
  refine Eq.trans ?_ h'
  exact ((congrArg (· ≫ (hM.evaluateHom L).f.arrow) lift_fst_snd).trans (Category.id_comp _)).symm

variable [HasFiniteCoproducts (submonad ρ σ).Algebra]

/-- **Corollary 36.16, the converse: every `c : N × N → N` occurs.** There is a morphism of algebras
`h : (P × N) + U' → LΣ(N + U')`, with the interface `U' = N × N`, whose trace is evaluation and
whose number of passages at `(f, i)` is `c(i, f(i))`. -/
theorem exists_passages_eq (c : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N) :
    ∃ h : (submonad ρ σ).productAlgebra hM.programs (disc ρ σ 𝒩.N) ⨿ disc ρ σ (𝒩.N ⊗ 𝒩.N) ⟶
        (algebraMonad hM.dominance L).obj (disc ρ σ 𝒩.N ⨿ disc ρ σ (𝒩.N ⊗ 𝒩.N)),
      traceHom hM.dominance hM.bot_mem hM.overt h = hM.evaluateHom L ∧
      ∀ ⦃T : C⦄ (v : T ⟶ (Partial.extent (FiniteReturns.traceMap hM.dominance hM.bot_mem hM.overt
          (carrierMap hM.dominance hM.bot_mem h)) : C)) (y : T ⟶ 𝒩.N),
        (v ≫ Subobject.arrow _) ≫ hM.evaluate L = y ≫ (L 𝒩.N).defined →
          v ≫ FiniteReturns.passages hM.dominance hM.bot_mem hM.overt
              (carrierMap hM.dominance hM.bot_mem h) =
            lift ((v ≫ Subobject.arrow _) ≫ snd _ _) y ≫ c := by
  obtain ⟨h, hh⟩ := exists_routeStep hM.dominance hM.bot_mem
    ((submonad ρ σ).productSecond hM.programs (disc ρ σ 𝒩.N)) (hM.evaluateHom L) c
  have key : ∀ g, g = FiniteReturns.routeStep hM.dominance
        ((submonad ρ σ).productSecond hM.programs (disc ρ σ 𝒩.N)).f.arrow
        (hM.evaluateHom L).f.arrow c →
      FiniteReturns.traceMap hM.dominance hM.bot_mem hM.overt g = (hM.evaluateHom L).f.arrow ∧
      ∀ ⦃T : C⦄ (v : T ⟶ (Partial.extent
          (FiniteReturns.traceMap hM.dominance hM.bot_mem hM.overt g) : C)) (y : T ⟶ 𝒩.N),
        (v ≫ Subobject.arrow _) ≫ hM.evaluate L = y ≫ (L 𝒩.N).defined →
          v ≫ FiniteReturns.passages hM.dominance hM.bot_mem hM.overt g =
            lift ((v ≫ Subobject.arrow _) ≫ snd _ _) y ≫ c := by
    rintro _ rfl
    refine ⟨FiniteReturns.routeStep_trace hM.dominance _ _ c hM.bot_mem hM.overt,
      fun T v y hy => ?_⟩
    refine FiniteReturns.routeStep_passages hM.dominance _ _ c hM.bot_mem hM.overt v y ?_
    exact (congrArg ((v ≫ Subobject.arrow _) ≫ ·) (hM.evaluateHom_arrow L)).trans hy
  exact ⟨h, Monad.Algebra.Hom.ext (OmegaFunctor.ext
    ((traceHom_arrow hM.dominance hM.bot_mem hM.overt h).trans (key _ hh).1)), (key _ hh).2⟩

end Realization

/-! ## The first successful stage is not a clock -/

/-- **Increasing observations of termination.** The test at the stage zero requires both `f(i)` and
`f(i + 1)` to be defined, and every subsequent test requires just `f(i)` to be defined. In the
variables `(n, (f, i))`. -/
def stageTests : Subobject (𝒩.N ⊗ ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N)) :=
  pull (snd _ _) (Partial.extent (hM.evaluate L)) ⊓
    Truth.disj ρ (pull (snd _ _ ≫ _ ◁ 𝒩.succ) (Partial.extent (hM.evaluate L)))
      (pull (lift (𝒩.zeroAt _ ≫ 𝒩.succ) (fst _ _)) 𝒩.le)

omit [HasFiniteCoproducts C] in
/-- The test at the stage zero. -/
theorem stageTests_zero (f : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C)) (i : T ⟶ 𝒩.N) :
    (hM.stageTests L).Factors (lift (𝒩.zeroAt T) (lift f i)) ↔
      (Partial.extent (hM.evaluate L)).Factors (lift f i) ∧
        (Partial.extent (hM.evaluate L)).Factors (lift f (i ≫ 𝒩.succ)) := by
  have e₁ : ∀ {S : C} (d : S ⟶ T), (d ≫ lift (𝒩.zeroAt T) (lift f i)) ≫
      snd _ _ ≫ (pts (observed σ 𝒩 hM.dominance) : C) ◁ 𝒩.succ = d ≫ lift f (i ≫ 𝒩.succ) :=
    fun d => by rw [Category.assoc, lift_snd_assoc, lift_whiskerLeft]
  refine (holds_inf ..).trans (and_congr ?_ ⟨fun h => FiniteSums.disj_cases h
    (fun S d hd => ?_) (fun S d hd => ?_), fun h => Truth.disj_inl _ ?_⟩)
  · rw [holds_pull, lift_snd]
  · rwa [holds_pull, e₁] at hd
  · rw [holds_pull, comp_lift, comp_lift, comp_lift, lift_fst, 𝒩.comp_zeroAt,
      ← Category.assoc, 𝒩.comp_zeroAt, 𝒩.factors_le_iff_lt] at hd
    exact (𝒩.degenerate_of_lt_self ρ hd).factors _ _
  · have k := e₁ (𝟙 T)
    rw [Category.id_comp, Category.id_comp] at k
    rwa [holds_pull, k]

omit [HasFiniteCoproducts C] in
/-- The test at every later stage is termination. -/
theorem stageTests_succ (n : T ⟶ 𝒩.N) (x : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) :
    (hM.stageTests L).Factors (lift (n ≫ 𝒩.succ) x) ↔
      (Partial.extent (hM.evaluate L)).Factors x := by
  refine (holds_inf ..).trans ?_
  rw [holds_pull, lift_snd]
  refine and_iff_left (Truth.disj_inr _ ?_)
  rw [holds_pull, comp_lift, lift_fst, ← Category.assoc, 𝒩.comp_zeroAt, 𝒩.succ_le_succ_iff]
  exact 𝒩.zero_le n

omit [HasFiniteCoproducts C] in
/-- **The tests are observations**: they are classified by `Σ`, uniformly in the stage. -/
theorem stageTests_admissible : Admissible ρ σ (hM.stageTests L) := by
  have hV := usem_extent_admissible 𝒩 hM.dominance hM.bot_mem hM.overt L
  exact admissible_inf hM.dominance (admissible_pullback ρ σ _ hV)
    (hM.admissible_disj (admissible_pullback ρ σ _ hV)
      (admissible_pullback ρ σ _ (hM.admissible_of_decidable (𝒩.isDecidable_le ρ))))

omit [HasFiniteCoproducts C] in
/-- **The observations increase.** -/
theorem stageTests_mono {n m : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift n m))
    {x : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N}
    (hx : (hM.stageTests L).Factors (lift n x)) : (hM.stageTests L).Factors (lift m x) := by
  have hV : (Partial.extent (hM.evaluate L)).Factors x := by
    have k := ((holds_inf ..).mp hx).1
    rwa [holds_pull, lift_snd] at k
  refine 𝒩.cases_on ρ m (fun S d hd => ?_) (fun S d k hd => ?_)
  · have h' := 𝒩.le_precomp h d
    rw [hd] at h'
    have hn : d ≫ n = d ≫ m := (𝒩.le_antisymm ρ h' (𝒩.zero_le _)).trans hd.symm
    rw [comp_lift, ← hn, ← comp_lift]
    exact holds_precomp hx d
  · rw [comp_lift, hd, stageTests_succ]
    exact holds_precomp hV d

omit [HasFiniteCoproducts C] in
/-- **Their union is the termination predicate.** -/
theorem stageTests_union : existsOn 𝒩.N (hM.stageTests L) = Partial.extent (hM.evaluate L) :=
  eq_of_holds fun T x => by
    refine (holds_existsOn ..).trans ⟨?_, fun h => Locally.here ⟨𝒩.zeroAt T ≫ 𝒩.succ, ?_⟩⟩
    · rintro ⟨S, d, hd, n, hn⟩
      have := hd
      have k := ((holds_inf ..).mp hn).1
      rw [holds_pull, lift_snd] at k
      exact holds_of_cover d k
    · rw [Category.id_comp, stageTests_succ]
      exact h

/-- A clock **selects the first successful stage** when `t(f, i)` is the least stage at which the
test succeeds. -/
structure SelectsFirstStage (t : (Partial.extent (hM.evaluate L) : C) ⊗ Γ ⟶ 𝒩.N) : Prop where
  /-- The test succeeds at the stage `t(f, i)`. -/
  succeeds : ∀ ⦃T : C⦄ (v : T ⟶ (Partial.extent (hM.evaluate L) : C)) (γ : T ⟶ Γ),
    (hM.stageTests L).Factors (lift (lift v γ ≫ t) (v ≫ Subobject.arrow _))
  /-- It succeeds at no earlier stage. -/
  least : ∀ ⦃T : C⦄ (v : T ⟶ (Partial.extent (hM.evaluate L) : C)) (γ : T ⟶ Γ) (n : T ⟶ 𝒩.N),
    (hM.stageTests L).Factors (lift n (v ≫ Subobject.arrow _)) →
      𝒩.le.Factors (lift (lift v γ ≫ t) n)

omit [HasFiniteCoproducts C] in
/-- The union of `[i ↦ y]` and `[i + 1 ↦ 0]` is a partial graph. -/
private theorem extended_functional (i y : T ⟶ 𝒩.N) : FiniteGraph.IsFunctional ρ 𝒩
    (lift ((lift i y ≫ FiniteGraph.single 𝒩) ≫ FiniteGraph.code ρ 𝒩)
      ((lift (i ≫ 𝒩.succ) (𝒩.zeroAt T) ≫ FiniteGraph.single 𝒩) ≫ FiniteGraph.code ρ 𝒩) ≫
        FinitePower.union ρ _) := by
  have mem : ∀ {S : C} (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N), FinitePower.Mem ρ p
      (e ≫ lift ((lift i y ≫ FiniteGraph.single 𝒩) ≫ FiniteGraph.code ρ 𝒩)
        ((lift (i ≫ 𝒩.succ) (𝒩.zeroAt T) ≫ FiniteGraph.single 𝒩) ≫ FiniteGraph.code ρ 𝒩) ≫
          FinitePower.union ρ _) → ∀ R : Subobject S,
      (∀ ⦃V : C⦄ (d : V ⟶ S), d ≫ p = lift ((d ≫ e) ≫ i) ((d ≫ e) ≫ y) → R.Factors d) →
      (∀ ⦃V : C⦄ (d : V ⟶ S), d ≫ p = lift (((d ≫ e) ≫ i) ≫ 𝒩.succ) (𝒩.zeroAt V) →
        R.Factors d) → R.Factors (𝟙 S) := fun e p hp R h₁ h₂ => by
    rw [FinitePower.comp_union] at hp
    refine FinitePower.mem_union_cases hp R (fun V d hd => h₁ d ?_) (fun V d hd => h₂ d ?_)
    · rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hd
      simp only [Category.assoc] at hd
      rw [← Category.assoc d e, ← Category.assoc (d ≫ e), FiniteGraph.mem_single_iff,
        comp_lift] at hd
      exact hd
    · simp only [Category.assoc] at hd
      rw [← Category.assoc d e, ← Category.assoc (d ≫ e), FiniteGraph.mem_single_iff,
        comp_lift, 𝒩.comp_zeroAt, ← Category.assoc _ i] at hd
      exact hd
  intro S e p q hp hq h
  have hc : ∀ ⦃V : C⦄ (d : V ⟶ S), d ≫ q ≫ fst _ _ = d ≫ p ≫ fst _ _ := fun V d => by rw [h]
  have k := mem e p hp (equalizerSubobject (q ≫ snd _ _) (p ≫ snd _ _)) (fun V d hd => ?_)
    (fun V d hd => ?_)
  · rw [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at k
    exact k
  all_goals
    refine (equalizerSubobject_factors_iff ..).mpr ?_
    have hq' := holds_precomp hq d
    rw [comp_lift, ← Category.assoc d e] at hq'
    have hd₁ := congrArg (· ≫ fst _ _) hd
    have hd₂ := congrArg (· ≫ snd _ _) hd
    simp only [Category.assoc, lift_fst, lift_snd] at hd₁ hd₂
    have k := mem (d ≫ e) (d ≫ q) hq' (equalizerSubobject (d ≫ q ≫ snd _ _) (d ≫ p ≫ snd _ _))
      (fun W c hw => ?_) (fun W c hw => ?_)
    · rw [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at k
      exact k
  all_goals
    refine (equalizerSubobject_factors_iff ..).mpr ?_
    have hw₁ := congrArg (· ≫ fst _ _) hw
    have hw₂ := congrArg (· ≫ snd _ _) hw
    simp only [Category.assoc, lift_fst, lift_snd] at hw₁ hw₂
    rw [hc, hd₁] at hw₁
  · rw [hw₂, hd₂]
  · refine FiniteSums.eq_of_degenerate (𝒩.degenerate_of_lt_self ρ (k := c ≫ d ≫ e ≫ i) ?_) _ _
    have k := 𝒩.lt_succ_self (c ≫ d ≫ e ≫ i)
    simp only [Category.assoc] at k
    rwa [← hw₁] at k
  · refine FiniteSums.eq_of_degenerate (𝒩.degenerate_of_lt_self ρ (k := c ≫ d ≫ e ≫ i) ?_) _ _
    have k := 𝒩.lt_succ_self (c ≫ d ≫ e ≫ i)
    simp only [Category.assoc] at k
    rwa [hw₁] at k
  · rw [hw₂, hd₂, 𝒩.comp_zeroAt]

/-- The graph `[i ↦ y, i + 1 ↦ 0]`, the extension of `[i ↦ y]` by `[i + 1 ↦ 0]`. -/
def extendedGraph : 𝒩.N ⊗ 𝒩.N ⟶ (FiniteGraph.obj ρ 𝒩).carrier :=
  FiniteGraph.unionBelow 𝒩 (lift (fst _ _) (snd _ _) ≫ FiniteGraph.single 𝒩)
    (lift (fst _ _ ≫ 𝒩.succ) (𝒩.zeroAt _) ≫ FiniteGraph.single 𝒩)
    (extended_functional (fst _ _) (snd _ _))
    (fun _ _ _ hp => by rw [FinitePower.comp_union]; exact FinitePower.mem_union_left _ hp)
    (fun _ _ _ hp => by rw [FinitePower.comp_union]; exact FinitePower.mem_union_right _ hp)

omit [HasFiniteCoproducts C] in
/-- `[i ↦ y, i + 1 ↦ 0]` has the value `y` at `i` and the value `0` at `i + 1`. -/
theorem extendedGraph_value (i y : T ⟶ 𝒩.N) :
    lift ((lift i y ≫ extendedGraph (ρ := ρ)) ≫ hM.ofGraph) i ≫ hM.evaluate L =
        y ≫ (L 𝒩.N).defined ∧
      lift ((lift i y ≫ extendedGraph (ρ := ρ)) ≫ hM.ofGraph) (i ≫ 𝒩.succ) ≫ hM.evaluate L =
        𝒩.zeroAt T ≫ (L 𝒩.N).defined := by
  constructor
  · refine hM.ofGraph_value L _ _ _ ?_
    rw [extendedGraph, Category.assoc, FiniteGraph.unionBelow_code, FinitePower.comp_union]
    refine FinitePower.mem_union_left _ ?_
    rw [lift_fst_snd, Category.id_comp, FiniteGraph.mem_single_iff]
  · refine hM.ofGraph_value L _ _ _ ?_
    rw [extendedGraph, Category.assoc, FiniteGraph.unionBelow_code, FinitePower.comp_union]
    refine FinitePower.mem_union_right _ ?_
    rw [Category.assoc, ← Category.assoc, FiniteGraph.mem_single_iff, comp_lift, lift_fst_assoc,
      𝒩.comp_zeroAt]

omit [HasFiniteCoproducts C] in
/-- **The values of the first successful stage**: `1` on `[i ↦ y]` and `0` on its extension by
`[i + 1 ↦ 0]`. -/
theorem SelectsFirstStage.values {t : (Partial.extent (hM.evaluate L) : C) ⊗ Γ ⟶ 𝒩.N}
    (h : hM.SelectsFirstStage L t) (i y : T ⟶ 𝒩.N) (γ : T ⟶ Γ)
    (v w : T ⟶ (Partial.extent (hM.evaluate L) : C))
    (hv : v ≫ Subobject.arrow _ = lift (lift i y ≫ hM.singleton) i)
    (hw : w ≫ Subobject.arrow _ = lift ((lift i y ≫ extendedGraph (ρ := ρ)) ≫ hM.ofGraph) i) :
    lift v γ ≫ t = 𝒩.zeroAt T ≫ 𝒩.succ ∧ lift w γ ≫ t = 𝒩.zeroAt T := by
  constructor
  · have h₁ := h.least v γ (𝒩.zeroAt T ≫ 𝒩.succ)
      ((hM.stageTests_succ L _ _).mpr (Subobject.factors_comp_arrow v))
    refine 𝒩.hom_ext_on ρ (lift v γ ≫ t) (fun S d hd => ?_) (fun S d k hd => ?_)
    · -- the test at the stage zero fails on `[i ↦ y]`
      have k := holds_precomp (h.succeeds v γ) d
      rw [comp_lift, hd, hv, comp_lift, stageTests_zero] at k
      obtain ⟨m, hm⟩ := (Partial.factors_extent _ _).mp k.2
      rw [← Category.assoc, comp_lift, singleton_value] at hm
      refine FiniteSums.eq_of_degenerate (𝒩.degenerate_of_lt_self ρ (k := d ≫ i) ?_) _ _
      have k' := 𝒩.lt_succ_self (d ≫ i)
      rwa [hm.1] at k'
    · have k' := 𝒩.le_precomp h₁ d
      rw [hd, ← Category.assoc, 𝒩.comp_zeroAt, 𝒩.succ_le_succ_iff] at k'
      rw [hd, ← Category.assoc, 𝒩.comp_zeroAt, 𝒩.le_antisymm ρ k' (𝒩.zero_le _)]
  · refine 𝒩.le_antisymm ρ (h.least w γ (𝒩.zeroAt T) ?_) (𝒩.zero_le _)
    rw [hw, stageTests_zero]
    exact ⟨(Partial.factors_extent _ _).mpr ⟨_, (hM.extendedGraph_value L i y).1⟩,
      (Partial.factors_extent _ _).mpr ⟨_, (hM.extendedGraph_value L i y).2⟩⟩

omit [HasFiniteCoproducts C] in
/-- **No clock selects the first successful stage.** Its values on `[i ↦ y]` and on the extension by
`[i + 1 ↦ 0]` would both be `c(i, y)` by (36.4). So a family of increasing observations alone does
not supply a count. A context which has such a clock is degenerate. -/
theorem not_selectsFirstStage {t : (Partial.extent (hM.evaluate L) : C) ⊗ Γ ⟶ 𝒩.N}
    (h : hM.SelectsFirstStage L t) : Truth.Degenerate ρ Γ := by
  obtain ⟨c, hc, -⟩ := hM.existsUnique_evaluation_clock L rfl t
  let i : Γ ⟶ 𝒩.N := 𝒩.zeroAt Γ
  have h₁ := (hM.singleton_value L i i i i).mpr ⟨rfl, rfl⟩
  have h₂ := (hM.extendedGraph_value L i i).1
  let v := (Partial.extent (hM.evaluate L)).factorThru _
    ((Partial.factors_extent _ _).mpr ⟨i, h₁⟩)
  let w := (Partial.extent (hM.evaluate L)).factorThru _
    ((Partial.factors_extent _ _).mpr ⟨i, h₂⟩)
  have hv : v ≫ Subobject.arrow _ = lift (lift i i ≫ hM.singleton) i :=
    Subobject.factorThru_arrow _ _ _
  have hw : w ≫ Subobject.arrow _ =
      lift ((lift i i ≫ extendedGraph (ρ := ρ)) ≫ hM.ofGraph) i :=
    Subobject.factorThru_arrow _ _ _
  obtain ⟨k₁, k₂⟩ := h.values hM L i i (𝟙 Γ) v w hv hw
  have c₁ := hc v (𝟙 Γ) i (by rw [hv]; exact h₁)
  have c₂ := hc w (𝟙 Γ) i (by rw [hw]; exact h₂)
  rw [hv, lift_snd, k₁] at c₁
  rw [hw, lift_snd, k₂] at c₂
  have k := 𝒩.lt_succ_self (𝒩.zeroAt Γ)
  rw [c₁, ← c₂] at k
  exact 𝒩.degenerate_of_lt_self ρ k

end ModelPrinciples

end EffectiveDomainTheory
