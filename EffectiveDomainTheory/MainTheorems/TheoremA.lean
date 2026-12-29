import EffectiveDomainTheory.DomainTheory.AdmittedUniversal
import EffectiveDomainTheory.DomainTheory.SubmonadExponentials
import EffectiveDomainTheory.DomainTheory.FreeAlgebras
import EffectiveDomainTheory.DomainTheory.LiftedAlgebras
import EffectiveDomainTheory.PartialFunctions.Recursion.SemanticIteration
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedExecution
import EffectiveDomainTheory.PartialFunctions.Guarded.MarkedExecution
import EffectiveDomainTheory.PartialFunctions.Recursion.RecursionWitnesses
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels

/-!
# Theorem A (admitted completion and execution)

The manuscript, *Synthetic Computability via Effective Domain Theory*, constructs the
completion of Theorem A in Theorem 10.3 and proves its algebra and execution clauses in
Propositions 10.5 and 11.2 and Theorems 12.2, 23.1, 34.11, 34.13 and 34.24. This file collects
those results. Each conjunct restates a declaration proved earlier. Nothing new is constructed
here. The theorem itself, stated in `Eff` part by part, is `TheoremAEff`.

* `theoremA`. This holds for any dominance `Σ`.
  * The admitted ideals define a locally monotone KZ monad `JΣ` whose values are posets, with a
    monad morphism `j : JΣ ↪ Idl` that is monic in each component (Theorem 10.3).
  * `JΣ` is the largest internal submonad of ideal completion for which `Σ` has the admitted
    suprema computed through `i`. It is terminal among them over `Idl` (Proposition 10.5).
  * `AΣ = Alg(JΣ)` is cartesian closed (Theorem 12.2).
  * Free algebras on posets are algebraic (Definition 11.1, `isAlgebraic_free`).
  * Continuous algebras are those with `t_A ⊣ a_A`, and `a_A ⊣ η_A` always holds. The adjoint
    satisfies the equations of Proposition 11.2. `Spl(AΣ) ≃ Kar Kl(JΣ)` as locally ordered
    categories (Proposition 11.2).
  * There is a distributive law `JΣ LΣ ⇒ LΣ JΣ`. The monad it induces on `AΣ` lies over `LΣ`
    (Theorem 23.1, Corollary 23.2).
* `TheoremARecursion`. These are the clauses that hold in the recursion setting of §34, a
  Rosolini-dominant topos with overt `N`. `theoremA_recursion` proves them there.
  * Complete Elgot iteration on `LΣ` over `E` and on its lift to `AΣ` is given by exact finite
    returns. The same operation supplies both structures (Theorem 34.11).
  * Iteration is the least solution. On the function algebras it is the intrinsic
    least-fixed-point operator of Proposition 34.8, and it agrees with semantic lifting
    (Theorem 34.11).
  * The Kleisli category `KΣ` carries the coproduct execution trace (34.9) (Theorem 34.13).
  * The finite returns are the completed strata of `Run(f)`, and the guarded entering process
    has its normal form (Proposition 34.22). Finite completion gives `f‡` and the trace
    (Theorem 34.24), also when the returned values are read from the return tags
    (Definition 34.23). For algebra morphisms the completions are the operations of `AΣ`.
* `Relative.theoremA_realizability`. The clauses of `TheoremARecursion` hold in every relative
  realizability model `RT(B, A)`. There `Σ` is a dominance containing `⊥` and `N` is overt
  (Theorem 4.15). `L` is the constructed partial-map classifier, and the finite coproducts of `E`
  and of `AΣ` are those constructed in `FiniteSums` and `AlgebraSums`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- **Theorem A, the completion clauses.**
* `JΣ` is a locally monotone KZ monad on internal posets. The inclusions `j_P : JΣ P ↪ Idl P`
  form a monad morphism (Theorem 10.3).
* It is the largest submonad of ideal completion for which `Σ` has the admitted suprema
  computed through `i`, and it is terminal among them (Proposition 10.5).
* `AΣ` is cartesian closed (Theorem 12.2). Free algebras are algebraic.
* Continuous algebras are characterized by `t_A ⊣ a_A ⊣ η_A`, and
  `Spl(AΣ) ≃ Kar Kl(JΣ)` as locally ordered categories (Proposition 11.2): the comparison
  functor `karoubiToSplit` is an equivalence and preserves and reflects the order on arrows.
* There is a distributive law `JΣ LΣ ⇒ LΣ JΣ`, which lifts partiality to `AΣ`
  (Theorem 23.1, Corollary 23.2). -/
theorem theoremA (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A) :
    (∀ {P Q : OmegaCat ρ} {f g : P ⟶ Q}, f ≤ g →
      (Admitted.monad ρ σ).map f ≤ (Admitted.monad ρ σ).map g) ∧
    (∀ P : OmegaCat ρ, (Admitted.monad ρ σ).map ((Admitted.monad ρ σ).η.app P) ≤
      (Admitted.monad ρ σ).η.app ((Admitted.monad ρ σ).obj P)) ∧
    (∀ P : OmegaCat ρ, ((Admitted.monad ρ σ).obj P).IsSeparated) ∧
    (∀ P : OmegaCat ρ, Mono ((Admitted.inclusion ρ σ).app P)) ∧
    (Admitted.submonad ρ σ).AdmitsSigmaSups σ ∧
    (∀ D : IdealSubmonad ρ, D.AdmitsSigmaSups σ ↔ ∀ P, D.locus P ≤ Admitted.locus σ P) ∧
    (∀ D : IdealSubmonad ρ, D.AdmitsSigmaSups σ →
      ∃! φ : MonadHom D.monad (Admitted.monad ρ σ),
        ∀ P, φ.app P ≫ (Admitted.inclusion ρ σ).app P = D.inclusion.app P) ∧
    HasFiniteProducts (Admitted.submonad ρ σ).Algebra ∧
    Nonempty (@MonoidalClosed (Admitted.submonad ρ σ).Algebra _
      (Admitted.algebraCartesian ρ σ).toMonoidalCategory) ∧
    (∀ P : OmegaCat ρ, P.IsSeparated →
      (Admitted.submonad ρ σ).IsAlgebraic ((Admitted.monad ρ σ).free.obj P)) ∧
    (∀ X : (Admitted.submonad ρ σ).Algebra, (Admitted.submonad ρ σ).IsSplit X ↔
      ∃ t : X.A ⟶ (Admitted.submonad ρ σ).obj X.A, OmegaFunctor.IsAdjoint t X.a) ∧
    (∀ X : (Admitted.submonad ρ σ).Algebra,
      OmegaFunctor.IsAdjoint X.a ((Admitted.submonad ρ σ).unit X.A)) ∧
    (∀ (X : (Admitted.submonad ρ σ).Algebra) {t : X.A ⟶ (Admitted.submonad ρ σ).obj X.A},
      OmegaFunctor.IsAdjoint t X.a →
        t ≫ X.a = 𝟙 X.A ∧ X.a ≫ t ≤ 𝟙 ((Admitted.submonad ρ σ).obj X.A) ∧
          t ≤ (Admitted.submonad ρ σ).unit X.A ∧
          (Admitted.submonad ρ σ).map t ≫ (Admitted.submonad ρ σ).mult X.A = X.a ≫ t ∧
          t ≫ (Admitted.submonad ρ σ).map t ≫ (Admitted.submonad ρ σ).mult X.A = t) ∧
    (Admitted.submonad ρ σ).karoubiToSplit.IsEquivalence ∧
    (∀ {A B : (Admitted.submonad ρ σ).KaroubiKleisli} (f g : A ⟶ B),
      (Admitted.submonad ρ σ).karoubiToSplit.map f ≤
          (Admitted.submonad ρ σ).karoubiToSplit.map g ↔ f ≤ g) ∧
    Nonempty (MonadDistributiveLaw (Admitted.monad ρ σ) (Partial.monad hD L)) ∧
    (Partial.algebraMonad hD L).toFunctor ⋙ Monad.forget (Admitted.monad ρ σ) =
      Monad.forget (Admitted.monad ρ σ) ⋙ (Partial.monad hD L).toFunctor ∧
    (∀ X : (Admitted.monad ρ σ).Algebra,
      ((Partial.algebraMonad hD L).η.app X).f = (Partial.monad hD L).η.app X.A ∧
        ((Partial.algebraMonad hD L).μ.app X).f = (Partial.monad hD L).μ.app X.A) :=
  ⟨fun h => Admitted.map_monotone (σ := σ) h, fun P => Admitted.kockZoeberlein (σ := σ) P,
    fun P => Admitted.separated (σ := σ) P,
    fun P => ⟨fun _ _ h => (Admitted.submonad ρ σ).hom_ext h⟩,
    IdealSubmonad.admitted_admitsSigmaSups (ρ := ρ) σ, fun _ => IdealSubmonad.admitsSigmaSups_iff,
    fun _ h => ⟨IdealSubmonad.toAdmitted h, IdealSubmonad.toAdmitted_incl h,
      fun φ hφ => IdealSubmonad.toAdmitted_unique h φ hφ⟩,
    by let _ := Admitted.algebraCartesian ρ σ; infer_instance,
    ⟨Admitted.algebraMonoidalClosed ρ σ⟩,
    fun _ sep => (Admitted.submonad ρ σ).isAlgebraic_free sep,
    fun X => (Admitted.submonad ρ σ).isSplit_iff_adjoint X,
    fun X => (Admitted.submonad ρ σ).algebra_sup_adjoint X,
    fun X _ h => (Admitted.submonad ρ σ).adjoint_triple X h,
    ⟨(Admitted.submonad ρ σ).karoubiToSplit_fullyFaithful.faithful,
      (Admitted.submonad ρ σ).karoubiToSplit_fullyFaithful.full, inferInstance⟩,
    fun f g => (Admitted.submonad ρ σ).karoubiToSplit_order f g,
    ⟨Partial.distributiveLaw hD L⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩

section Recursion

open FiniteReturns AlgebraIteration AlgebraTrace AlgebraRecursion
open Partial (algebraMonad)

variable [HasFiniteCoproducts C] [HasFiniteCoproducts (Admitted.submonad ρ σ).Algebra]

/-- **Theorem A, the recursion clauses**, for a dominance `Σ` with `⊥ ∈ Σ`, overt numerals `N`
and partial-map classifiers `L`.
* `LΣ` is a complete Elgot monad on `E` whose iteration is the classifying map of the exact
  finite returns (Theorem 34.11, (34.5)–(34.8)). It is the least solution of `[η, b]⋆ f ≤ b`.
* The lift of `LΣ` to `AΣ` is a complete Elgot monad whose iteration has the iteration in `E` as
  underlying arrow (Theorem 34.11: the same finite-return operation supplies both structures).
* On the function algebras, `(−)‡ : [X, LΣ(Y + X)]Σ → [X, LΣ Y]Σ` is the algebra morphism given
  by the least-fixed-point operator of Proposition 34.8. It is the least solution, and its values
  are the iteration by finite returns (Theorem 34.11).
* Iteration agrees with semantic lifting through `K(D⊥) ≅ LΣ(K D)` (Theorem 34.11).
* `KΣ = Kl(LΣ on AΣ)` carries a trace for `+`, given by (34.9) (Theorem 34.13).
* The running object is the guarded fixed object `Run(f) ≅ ▷_X Ψ_f(Run(f))`, unique up to the
  unique isomorphism of fixed objects (Proposition 34.22). The finite returns are the completed
  strata of `Run(f)`, and the eventual result of `Run(f)` is `f‡`. The guarded entering
  process `GExec_U(h)` has its normal form, and its eventual result is `Tr^U(h)`
  (Proposition 34.22, Theorem 34.24, (34.12)).
* For algebra morphisms these eventual results are the underlying arrows of `f‡` and of the
  trace of `KΣ` (Theorem 34.24).
* The finite returns with their outputs are the pullbacks of the return tags along the observations
  of `Run(f)` and of `GExec_U(h)`. The eventual results read from these tags are `f‡` and `Tr^U(h)`
  (Definition 34.23, Theorem 34.24). -/
def TheoremARecursion (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
    {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N) (L : ∀ A : C, PartialMapClassifier ρ σ A) :
    Prop :=
  (∃ E : CompleteElgotMonad (PartialMapClassifier.liftingMonad hD L),
    ∀ {X Y : C} (f : X ⟶ (L (Y ⨿ X)).obj), E.iterate f = iterate hD hb hN f) ∧
  (∀ {T X Y : C} (f : X ⟶ (L (Y ⨿ X)).obj) (x : T ⟶ X) (y : T ⟶ Y),
    x ≫ iterate hD hb hN f = y ≫ (L Y).defined ↔ ∃ n : T ⟶ 𝒩.N, ReturnsIn L 𝒩 f n x y) ∧
  (∀ {X Y : C} (f : X ⟶ (L (Y ⨿ X)).obj) {b : X ⟶ (L Y).obj},
    ExtLE (f ≫ PartialMapClassifier.bind hD L (coprod.desc (L Y).defined b)) b →
      ExtLE (iterate hD hb hN f) b) ∧
  (∃ E : CompleteElgotMonad (algebraMonad hD L),
    ∀ {X Y : (Admitted.submonad ρ σ).Algebra} (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)),
      (E.iterate f).f.arrow = iterate hD hb hN (equationArrow hD hb f)) ∧
  (∀ X Y : (Admitted.submonad ρ σ).Algebra, iterationMap L hD X Y hb hN =
    IdealSubmonad.curry (Admitted.hasProducts σ) (step L hD X Y) ≫
      lfp (undefinedPoint L hD X Y hb) hN) ∧
  (∀ X Y : (Admitted.submonad ρ σ).Algebra,
    IsLeastSolution (P := (equations L hD X Y).A) (Q := (solutions L hD X Y).A)
      (step L hD X Y).f (iterationMap L hD X Y hb hN).f.arrow) ∧
  (∀ {T : C} {X Y : (Admitted.submonad ρ σ).Algebra}
    (f : T ⟶ (equations L hD X Y).A.carrier) (x : T ⟶ X.A.carrier),
    solValue hD (f ≫ (iterationMap L hD X Y hb hN).f.arrow) x =
      lift f x ≫ iterateFamily hD hb hN (family L hD X Y hb)) ∧
  (∀ {X Y : ObservedDcpo ρ σ} (f : X ⟶ Partial.observed (ObservedDcpo.sum Y X)),
    (Partial.pointAlgebra hD).map (ObservedDcpo.elgot hb hN f) ≫
        (Partial.comparisonIso hD L Y).hom =
      iterateHom hD hb hN (Partial.pointEquation hD L hb f)) ∧
  (letI := (kleisliCoproducts (algebraMonad hD L)).monoidal;
    letI := (kleisliCoproducts (algebraMonad hD L)).symmetric;
    ∃ Tr : SymmetricTrace (Kleisli (algebraMonad hD L)),
      ∀ {X Y U : (Admitted.submonad ρ σ).Algebra}
        (f : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)),
        (Tr.trace (X := .mk _ X) (Y := .mk _ Y) (.mk _ U) (.mk f)).of =
          traceHom hD hb hN f) ∧
  (∀ {X Y : C} (f : X ⟶ (L (Y ⨿ X)).obj),
    (runFamily 𝒩 hD hb f).IsNormalForm (Run L 𝒩 f) (survive 𝒩 hD hb f) ∧
      (runFamily 𝒩 hD hb f).eventualResult L hN = iterate hD hb hN f) ∧
  (∀ {X Y : C} (f : X ⟶ (L (Y ⨿ X)).obj),
    Nonempty (Run L 𝒩 f ≅ InverseDiagram.later ρ (stepDiagram L 𝒩 f (Run L 𝒩 f))) ∧
    ∀ {E : InverseDiagram 𝒩 X} (e : E ≅ InverseDiagram.later ρ (stepDiagram L 𝒩 f E)),
      ∃! φ : Run L 𝒩 f ≅ E, φ.hom ≫ e.hom =
        (runFixed L 𝒩 f).hom ≫ InverseDiagram.laterMap ρ (stepDiagramMap L 𝒩 f φ.hom)) ∧
  (∀ {X Y U : C} (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj),
    (execFamily 𝒩 hD hb h).IsNormalForm (guardedExec 𝒩 hD hb h) (execUnfinished 𝒩 hD hb h) ∧
      (execFamily 𝒩 hD hb h).eventualResult L hN = traceMap hD hb hN h) ∧
  (∀ {X Y : (Admitted.submonad ρ σ).Algebra} (f : X ⟶ (algebraMonad hD L).obj (Y ⨿ X)),
    (runFamily 𝒩 hD hb (equationArrow hD hb f)).eventualResult L hN =
      (iterateHom hD hb hN f).f.arrow) ∧
  (∀ {X Y U : (Admitted.submonad ρ σ).Algebra} (h : X ⨿ U ⟶ (algebraMonad hD L).obj (Y ⨿ U)),
    (execFamily 𝒩 hD hb (carrierMap hD hb h)).eventualResult L hN = (traceHom hD hb hN h).f.arrow) ∧
  (∀ {X Y : C} (f : X ⟶ (L (Y ⨿ X)).obj),
    (runFamily 𝒩 hD hb f).Marks (Run L 𝒩 f) (returnObservation L 𝒩 f) ∧
      ∀ h : InverseDiagram.IsMarked σ (Run L 𝒩 f) (returnObservation L 𝒩 f),
        InverseDiagram.res L hN h = iterate hD hb hN f) ∧
  (∀ {X Y U : C} (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj),
    (execFamily 𝒩 hD hb h).Marks (guardedExec 𝒩 hD hb h) (execObservation 𝒩 hD hb h) ∧
      ∀ m : InverseDiagram.IsMarked σ (guardedExec 𝒩 hD hb h) (execObservation 𝒩 hD hb h),
        InverseDiagram.res L hN m = traceMap hD hb hN h)

/-- **Theorem A, the recursion clauses** hold in the recursion setting of §34 (Theorems 34.11,
34.13 and 34.24, Proposition 34.22). -/
theorem theoremA_recursion (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
    {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N) (L : ∀ A : C, PartialMapClassifier ρ σ A) :
    TheoremARecursion hD hb hN L :=
  ⟨⟨FiniteReturns.completeElgot hD hb hN, fun _ => rfl⟩,
    fun f x y => iterate_value hD hb hN f x y,
    fun f _ h => iterate_least hD hb hN f h,
    ⟨AlgebraIteration.completeElgot L hD hb hN, fun f => iterateHom_arrow hD hb hN f⟩,
    fun X Y => iterationMap_eq_lfp L hD X Y hb hN,
    fun X Y => iterationMap_isLeast L hD X Y hb hN,
    fun f x => value_iterationMap hD hb hN f x,
    fun f => Partial.comparison_elgot hD L hb hN f,
    ⟨executionTrace L hD hb hN, fun f => executionTrace_of hD hb hN f⟩,
    fun f => ⟨run_isNormalForm 𝒩 hD hb f, eventualResult_run 𝒩 hD hb hN f⟩,
    fun f => ⟨⟨runFixed L 𝒩 f⟩, fun e => existsUnique_fixed_iso e⟩,
    fun h => ⟨guardedExec_isNormalForm 𝒩 hD hb h, eventualResult_exec 𝒩 hD hb hN h⟩,
    fun f => AlgebraTrace.eventualResult_iterateHom 𝒩 hD hb hN f,
    fun h => AlgebraTrace.eventualResult_traceHom 𝒩 hD hb hN h,
    fun f => ⟨runFamily_marks 𝒩 hD hb f, fun _ => res_run 𝒩 hD hb hN f⟩,
    fun h => ⟨execFamily_marks 𝒩 hD hb h, fun _ => res_exec hD hb hN h⟩⟩

end Recursion

end EffectiveDomainTheory

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits

variable {A : Type u} (p : RelativePCA A)

/-- **Theorem A, the recursion clauses in `RT(B, A)`.** In every relative realizability model
`Σ` is a dominance with `⊥ ∈ Σ` and `N` is overt (Theorem 4.15), so the complete Elgot
structure, the execution trace and eventual result of guarded running processes of
`TheoremARecursion` exist there. `L` is the constructed partial-map classifier. -/
theorem theoremA_realizability :
    haveI := Admitted.algebra_hasFiniteCoproducts (bot_mem_sigma.{u, v} (p := p))
    TheoremARecursion (rosoliniDominance.{u, v} (p := p)) (bot_mem_sigma.{u, v} (p := p))
      (modelNumerals_overt.{u, v} (p := p))
      (PartialSingleton.classifier (rosoliniDominance.{u, v} (p := p))) :=
  haveI := Admitted.algebra_hasFiniteCoproducts (bot_mem_sigma.{u, v} (p := p))
  theoremA_recursion _ _ _ _

end EffectiveDomainTheory.Relative
